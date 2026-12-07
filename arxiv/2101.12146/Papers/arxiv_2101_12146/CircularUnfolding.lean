module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navneet Garg, Tharmalingam Ratnarajah,
   "Low-complexity Rank-Efficient Tensor Completion For Prediction And Online Wireless Edge
   Caching", arXiv:2101.12146 (v3), https://arxiv.org/abs/2101.12146. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.LinearAlgebra.TensorProduct.OuterProduct

/-!
# Circular Unfolding, TR-Latent Nuclear Norm, and Masked Tensor Completion

This module formalizes the tensor coordinate notations, circular (cyclic) tensor unfolding and
folding, the Tensor-Ring (TR) latent nuclear norm, the masked tensor completion objective and
Frank-Wolfe constraint formulation, and the relative square error metric from Navneet Garg and
Tharmalingam Ratnarajah, *"Low-complexity Rank-Efficient Tensor Completion For Prediction And
Online Wireless Edge Caching"* (`arXiv:2101.12146v3`). All results are proved under standard Lean
axioms on canonical `PaperLib` matrix and multiway Frobenius/nuclear-norm carriers.

## Main declarations

* `Papers.arxiv_2101_12146.TensorIndex`, `Papers.arxiv_2101_12146.OrderTensor`,
  `Papers.arxiv_2101_12146.tensorFiber1`, `Papers.arxiv_2101_12146.tensorSlice12`,
  `Papers.arxiv_2101_12146.sq_frobeniusNorm_sub`: order-$N$ tensor carrier, mode-1 fibers,
  mode-(1, 2) slices, and quadratic Frobenius norm expansion.
* `Papers.arxiv_2101_12146.circularStartMode1Based`,
  `Papers.arxiv_2101_12146.circularStartMode`, `Papers.arxiv_2101_12146.circularRowMode`,
  `Papers.arxiv_2101_12146.circularColMode`, `Papers.arxiv_2101_12146.circularRowDim`,
  `Papers.arxiv_2101_12146.circularColDim`, `Papers.arxiv_2101_12146.circularTupleEquiv`,
  `Papers.arxiv_2101_12146.circularFlatIndexEquiv`, `Papers.arxiv_2101_12146.circularUnfold`,
  `Papers.arxiv_2101_12146.circularFold`, `Papers.arxiv_2101_12146.circularUnfoldLinearEquiv`:
  cyclic mode indexing, dimensions $\bar{I}_k \times \bar{J}_k$, and circular unfolding/folding.
* `Papers.arxiv_2101_12146.IsTensorSumDecomposition`,
  `Papers.arxiv_2101_12146.trDecompositionCost`,
  `Papers.arxiv_2101_12146.trLatentNuclearNorm`: TR-latent nuclear norm $\|\mathcal{X}\|_{TR}$
  built on `Matrix.nuclearNorm`, with homogeneity, Frobenius lower bound, and subadditivity.
* `Papers.arxiv_2101_12146.IsBinaryIndicatorTensor`,
  `Papers.arxiv_2101_12146.observedIndicatorTensor`,
  `Papers.arxiv_2101_12146.indicatorNonzeroCount`, `Papers.arxiv_2101_12146.maskedTensor`,
  `Papers.arxiv_2101_12146.IsExactCompletionFeasible`,
  `Papers.arxiv_2101_12146.completionObjective`, `Papers.arxiv_2101_12146.completionGradient`,
  `Papers.arxiv_2101_12146.IsFWConstraintFeasible`,
  `Papers.arxiv_2101_12146.relativeSquareError`: masked completion objective, gradient, step
  expansion, and relative square error (RSE).

## Source correspondence

* Section I (lines 249–322, Table I): `TensorIndex`, `OrderTensor`, `sq_frobeniusNorm_sub`,
  `tensorFiber1`, `tensorSlice12`.
* Section II.D (lines 482–506, Eqs. (5)–(6)): `circularStartMode1Based`–
  `frobeniusBilin_self_circularUnfold`.
* Section II.E & III.A (lines 507–516, 573–575, Eqs. (7), (10)): `IsTensorSumDecomposition`–
  `trLatentNuclearNorm_add_le`.
* Section II.F, III.A, & IV (lines 518–586, 866–871, Eqs. (8a)–(9b), (11), (19)):
  `IsBinaryIndicatorTensor`–`sq_relativeSquareError_mul_eq_two_mul_completionObjective`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_12146

open scoped BigOperators Matrix

/-! ### Section I: Tensor Carrier, Fibers, Slices, and Frobenius Expansion -/

/-- Multi-index type $(i_1, \dots, i_N) \in \prod_{k=1}^N \{0, \dots, I_k - 1\}$ for an order-$N$
tensor with mode dimensions `I : Fin N → ℕ`. -/
abbrev TensorIndex {N : ℕ} (I : Fin N → ℕ) : Type := (k : Fin N) → Fin (I k)

/-- Order-$N$ real tensor $\mathcal{X} \in \mathbb{R}^{I_1 \times \dots \times I_N}$ as a function
on `TensorIndex I`. -/
abbrev OrderTensor {N : ℕ} (I : Fin N → ℕ) : Type := TensorIndex I → ℝ

/-- Quadratic expansion of the squared Frobenius norm of a tensor difference. -/
theorem sq_frobeniusNorm_sub {N : ℕ} {I : Fin N → ℕ} (X Y : OrderTensor I) :
    Matrix.frobeniusNorm (X - Y) ^ 2 =
      Matrix.frobeniusNorm X ^ 2 - 2 * Matrix.frobeniusInner X Y + Matrix.frobeniusNorm Y ^ 2 := by
  rw [Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_sub_left, Matrix.frobeniusInner_sub_right,
    Matrix.frobeniusInner_sub_right, Matrix.frobeniusInner_comm Y X, ← Matrix.sq_frobeniusNorm,
    ← Matrix.sq_frobeniusNorm]
  ring

/-- Mode-1 fiber $\mathcal{X}(:, i_2, \dots, i_{N+1}) \in \mathbb{R}^{I_1}$ of an order-$(N+1)$
tensor `X`. -/
def tensorFiber1 {N : ℕ} {I : Fin (N + 1) → ℕ} (X : OrderTensor I)
    (rest : TensorIndex (Fin.tail I)) : Fin (I 0) → ℝ := fun i₁ ↦ X (Fin.cases i₁ rest)
theorem tensorFiber1_def {N : ℕ} {I : Fin (N + 1) → ℕ} (X : OrderTensor I)
    (rest : TensorIndex (Fin.tail I)) :
    tensorFiber1 X rest = fun i₁ ↦ X (Fin.cases i₁ rest) := by rfl
@[simp, grind =] theorem tensorFiber1_apply {N : ℕ} {I : Fin (N + 1) → ℕ} (X : OrderTensor I)
    (rest : TensorIndex (Fin.tail I)) (i₁ : Fin (I 0)) :
    tensorFiber1 X rest i₁ = X (Fin.cases i₁ rest) := by rfl

/-- Mode-(1, 2) slice $\mathcal{X}(:, :, i_3, \dots, i_{N+2}) \in \mathbb{R}^{I_1 \times I_2}$ of
an order-$(N+2)$ tensor `X`. -/
def tensorSlice12 {N : ℕ} {I : Fin (N + 2) → ℕ} (X : OrderTensor I)
    (rest : TensorIndex (Fin.tail (Fin.tail I))) : Matrix (Fin (I 0)) (Fin (I 1)) ℝ :=
  Matrix.of fun i₁ i₂ ↦ X (Fin.cases i₁ (Fin.cases i₂ rest))
theorem tensorSlice12_def {N : ℕ} {I : Fin (N + 2) → ℕ} (X : OrderTensor I)
    (rest : TensorIndex (Fin.tail (Fin.tail I))) :
    tensorSlice12 X rest = Matrix.of fun i₁ i₂ ↦ X (Fin.cases i₁ (Fin.cases i₂ rest)) := by rfl
@[simp, grind =] theorem tensorSlice12_apply {N : ℕ} {I : Fin (N + 2) → ℕ} (X : OrderTensor I)
    (rest : TensorIndex (Fin.tail (Fin.tail I))) (i₁ : Fin (I 0)) (i₂ : Fin (I 1)) :
    tensorSlice12 X rest i₁ i₂ = X (Fin.cases i₁ (Fin.cases i₂ rest)) := by rfl

/-! ### Section II.D: Circular Unfolding and Folding -/

/-- One-based cyclic start mode index $a \in \{1, \dots, N\}$ for mode $k$ and shift $d$. -/
def circularStartMode1Based (N k d : ℕ) : ℕ := if d ≤ k then k - d + 1 else k + N - d + 1
theorem circularStartMode1Based_def (N k d : ℕ) :
    circularStartMode1Based N k d = if d ≤ k then k - d + 1 else k + N - d + 1 := by rfl
@[simp, grind =] theorem circularStartMode1Based_of_le {N k d : ℕ} (h : d ≤ k) :
    circularStartMode1Based N k d = k - d + 1 := by simp [circularStartMode1Based_def, h]
@[simp, grind =] theorem circularStartMode1Based_of_gt {N k d : ℕ} (h : k < d) :
    circularStartMode1Based N k d = k + N - d + 1 := by
  rw [circularStartMode1Based_def]; split_ifs <;> omega

/-- Integer cast formula for `circularStartMode1Based N k d` when $d \le N$. -/
theorem circularStartMode1Based_coe_int {N k d : ℕ} (hd : d ≤ N) :
    ((circularStartMode1Based N k d : ℕ) : ℤ) =
      if d ≤ k then (k : ℤ) - d + 1 else (k : ℤ) - d + 1 + N := by
  rw [circularStartMode1Based_def]; split_ifs <;> omega

/-- For $1 \le k \le N$ and $1 \le d \le N$, the cyclic start mode $a$ lies in $\{1, \dots, N\}$. -/
theorem circularStartMode1Based_mem_Icc {N k d : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hd1 : 1 ≤ d) (hdN : d ≤ N) :
    1 ≤ circularStartMode1Based N k d ∧ circularStartMode1Based N k d ≤ N := by
  rw [circularStartMode1Based_def]; split_ifs <;> omega

/-- Zero-based cyclic start mode $a_0 \in \mathrm{Fin}\, N$ for mode `k : Fin N` and shift `d`. -/
def circularStartMode {N : ℕ} (k : Fin N) (d : ℕ) : Fin N :=
  ⟨(k.val + N - d % N + 1) % N, Nat.mod_lt _ k.pos⟩
theorem circularStartMode_def {N : ℕ} (k : Fin N) (d : ℕ) :
    circularStartMode k d = ⟨(k.val + N - d % N + 1) % N, Nat.mod_lt _ k.pos⟩ := by rfl
@[simp, grind =] theorem circularStartMode_val {N : ℕ} (k : Fin N) (d : ℕ) :
    (circularStartMode k d).val = (k.val + N - d % N + 1) % N := by rfl

/-- Converting `circularStartMode k d` to one-based indexing recovers
`circularStartMode1Based N (k.val + 1) d` whenever $1 \le d \le N$. -/
theorem circularStartMode_val_add_one {N : ℕ} (k : Fin N) {d : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ N) :
    (circularStartMode k d).val + 1 = circularStartMode1Based N (k.val + 1) d := by
  have hk : k.val < N := k.isLt
  rw [circularStartMode_val, circularStartMode1Based_def]
  rcases eq_or_lt_of_le hdN with hd_eq | hd_lt
  · rw [hd_eq, Nat.mod_self, Nat.sub_zero]
    split_ifs with h
    · have hmod : (k.val + N + 1) % N = 0 := by
        rw [show k.val + N + 1 = 2 * N by omega, Nat.mul_mod_left]
      omega
    · have hmod : (k.val + N + 1) % N = k.val + 1 := by
        rw [show k.val + N + 1 = (k.val + 1) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      omega
  · rw [Nat.mod_eq_of_lt hd_lt]
    split_ifs with h
    · have hmod : (k.val + N - d + 1) % N = k.val + 1 - d := by
        rw [show k.val + N - d + 1 = (k.val + 1 - d) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      omega
    · have hmod : (k.val + N - d + 1) % N = k.val + 1 + N - d := by
        rw [show k.val + N - d + 1 = k.val + 1 + N - d by omega, Nat.mod_eq_of_lt (by omega)]
      omega

/-- Row mode map sending $r \in \mathrm{Fin}\, d$ to the $r$-th cyclic row mode in
$(a, a+1, \dots, k)$ for $d \le N$. -/
@[expose] def circularRowMode {N : ℕ} (k : Fin N) {d : ℕ} (hd : d ≤ N) (r : Fin d) : Fin N :=
  let _ : NeZero N := ⟨Nat.ne_of_gt k.pos⟩
  circularStartMode k d + ⟨r.val, lt_of_lt_of_le r.isLt hd⟩
theorem circularRowMode_def {N : ℕ} (k : Fin N) {d : ℕ} (hd : d ≤ N) (r : Fin d) :
    circularRowMode k hd r =
      let _ : NeZero N := ⟨Nat.ne_of_gt k.pos⟩
      circularStartMode k d + ⟨r.val, lt_of_lt_of_le r.isLt hd⟩ := by rfl
@[simp, grind =] theorem circularRowMode_val {N : ℕ} (k : Fin N) {d : ℕ} (hd : d ≤ N) (r : Fin d) :
    (circularRowMode k hd r).val = ((circularStartMode k d).val + r.val) % N := by rfl
theorem circularRowMode_zero {N : ℕ} (k : Fin N) {d : ℕ} (hd : d ≤ N) (hd0 : 0 < d) :
    circularRowMode k hd ⟨0, hd0⟩ = circularStartMode k d := by ext; simp

/-- The final row mode $r = d'$ when $d = d' + 1 \le N$ equals $k$. -/
theorem circularRowMode_last {N d' : ℕ} (k : Fin N) (hd : d' + 1 ≤ N) :
    circularRowMode k hd (Fin.last d') = k := by
  ext; rw [circularRowMode_val, circularStartMode_val, Fin.val_last, Nat.mod_add_mod]
  rcases eq_or_lt_of_le hd with hd_eq | hd_lt
  · rw [hd_eq, Nat.mod_self, Nat.sub_zero,
      show k.val + N + 1 + d' = k.val + 2 * N by omega, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt k.isLt]
  · rw [Nat.mod_eq_of_lt hd_lt, show k.val + N - (d' + 1) + 1 + d' = k.val + N by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]

/-- Column mode map sending $c \in \mathrm{Fin}(N - d)$ to the $c$-th cyclic column mode in
$(k+1, \dots, a-1)$ for $d \le N$. -/
@[expose] def circularColMode {N : ℕ} (k : Fin N) {d : ℕ} (hd : d ≤ N) (c : Fin (N - d)) : Fin N :=
  let _ : NeZero N := ⟨Nat.ne_of_gt k.pos⟩
  circularStartMode k d + ⟨d + c.val, by omega⟩
theorem circularColMode_def {N : ℕ} (k : Fin N) {d : ℕ} (hd : d ≤ N) (c : Fin (N - d)) :
    circularColMode k hd c =
      let _ : NeZero N := ⟨Nat.ne_of_gt k.pos⟩
      circularStartMode k d + ⟨d + c.val, by omega⟩ := by rfl
@[simp, grind =] theorem circularColMode_val {N : ℕ} (k : Fin N) {d : ℕ} (hd : d ≤ N)
    (c : Fin (N - d)) :
    (circularColMode k hd c).val = ((circularStartMode k d).val + (d + c.val)) % N := by rfl

private def circularModeSumEquiv {N : ℕ} (k : Fin N) {d : ℕ} (hd : d ≤ N) :
    Fin d ⊕ Fin (N - d) ≃ Fin N :=
  let _ : NeZero N := ⟨Nat.ne_of_gt k.pos⟩
  (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hd))).trans
    (Equiv.addLeft (circularStartMode k d))

/-- Row dimension $\bar{I}_k = \prod_{r < d} I_{a+r}$ of $\mathcal{X}_{(k,d)}$. -/
@[expose] def circularRowDim {N : ℕ} (I : Fin N → ℕ) (k : Fin N) {d : ℕ} (hd : d ≤ N) : ℕ :=
  ∏ r : Fin d, I (circularRowMode k hd r)
theorem circularRowDim_def {N : ℕ} (I : Fin N → ℕ) (k : Fin N) {d : ℕ} (hd : d ≤ N) :
    circularRowDim I k hd = ∏ r : Fin d, I (circularRowMode k hd r) := by rfl
@[simp] theorem circularRowDim_const {N : ℕ} (I₀ : ℕ) (k : Fin N) {d : ℕ} (hd : d ≤ N) :
    circularRowDim (fun _ : Fin N ↦ I₀) k hd = I₀ ^ d := by simp [circularRowDim_def]

/-- Column dimension $\bar{J}_k = \prod_{c < N - d} I_{k+1+c}$ of $\mathcal{X}_{(k,d)}$. -/
@[expose] def circularColDim {N : ℕ} (I : Fin N → ℕ) (k : Fin N) {d : ℕ} (hd : d ≤ N) : ℕ :=
  ∏ c : Fin (N - d), I (circularColMode k hd c)
theorem circularColDim_def {N : ℕ} (I : Fin N → ℕ) (k : Fin N) {d : ℕ} (hd : d ≤ N) :
    circularColDim I k hd = ∏ c : Fin (N - d), I (circularColMode k hd c) := by rfl
@[simp] theorem circularColDim_const {N : ℕ} (I₀ : ℕ) (k : Fin N) {d : ℕ} (hd : d ≤ N) :
    circularColDim (fun _ : Fin N ↦ I₀) k hd = I₀ ^ (N - d) := by simp [circularColDim_def]

/-- Product identity $\bar{I}_k \bar{J}_k = \prod_{m=1}^N I_m$ for circular unfolding dimensions. -/
theorem circularRowDim_mul_circularColDim {N : ℕ} (I : Fin N → ℕ) (k : Fin N) {d : ℕ}
    (hd : d ≤ N) : circularRowDim I k hd * circularColDim I k hd = ∏ m : Fin N, I m := by
  let f : Fin d ⊕ Fin (N - d) → ℕ :=
    Sum.elim (fun r ↦ I (circularRowMode k hd r)) (fun c ↦ I (circularColMode k hd c))
  change (∏ r : Fin d, f (Sum.inl r)) * (∏ c : Fin (N - d), f (Sum.inr c)) = ∏ m : Fin N, I m
  rw [← Fintype.prod_sum_type]
  exact Fintype.prod_equiv (circularModeSumEquiv k hd) f I (by rintro (r | c) <;> rfl)

/-- Row multi-index tuple $(i_a, i_{a+1}, \dots, i_k)$ for circular unfolding. -/
abbrev CircularRowTuple {N : ℕ} (I : Fin N → ℕ) (k : Fin N) {d : ℕ} (hd : d ≤ N) : Type :=
  (r : Fin d) → Fin (I (circularRowMode k hd r))

/-- Column multi-index tuple $(i_{k+1}, \dots, i_{a-1})$ for circular unfolding. -/
abbrev CircularColTuple {N : ℕ} (I : Fin N → ℕ) (k : Fin N) {d : ℕ} (hd : d ≤ N) : Type :=
  (c : Fin (N - d)) → Fin (I (circularColMode k hd c))

/-- Constructive equivalence splitting a tensor multi-index into cyclic row and column tuples. -/
def circularTupleEquiv {N : ℕ} (I : Fin N → ℕ) (k : Fin N) {d : ℕ} (hd : d ≤ N) :
    TensorIndex I ≃ CircularRowTuple I k hd × CircularColTuple I k hd :=
  let _ : NeZero N := ⟨Nat.ne_of_gt k.pos⟩
  let σ : Fin d ⊕ Fin (N - d) ≃ Fin N :=
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hd))).trans
      (Equiv.addLeft (circularStartMode k d))
  (Equiv.piCongrLeft (fun m : Fin N ↦ Fin (I m)) σ).symm.trans
    (Equiv.sumPiEquivProdPi (fun s : Fin d ⊕ Fin (N - d) ↦ Fin (I (σ s))))
theorem circularTupleEquiv_def {N : ℕ} (I : Fin N → ℕ) (k : Fin N) {d : ℕ} (hd : d ≤ N) :
    circularTupleEquiv I k hd =
      let _ : NeZero N := ⟨Nat.ne_of_gt k.pos⟩
      let σ : Fin d ⊕ Fin (N - d) ≃ Fin N :=
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hd))).trans
          (Equiv.addLeft (circularStartMode k d))
      (Equiv.piCongrLeft (fun m : Fin N ↦ Fin (I m)) σ).symm.trans
        (Equiv.sumPiEquivProdPi (fun s : Fin d ⊕ Fin (N - d) ↦ Fin (I (σ s)))) := by rfl
@[simp, grind =] theorem circularTupleEquiv_fst_apply {N : ℕ} (I : Fin N → ℕ) (k : Fin N) {d : ℕ}
    (hd : d ≤ N) (idx : TensorIndex I) (r : Fin d) :
    (circularTupleEquiv I k hd idx).1 r = idx (circularRowMode k hd r) := by rfl
@[simp, grind =] theorem circularTupleEquiv_snd_apply {N : ℕ} (I : Fin N → ℕ) (k : Fin N) {d : ℕ}
    (hd : d ≤ N) (idx : TensorIndex I) (c : Fin (N - d)) :
    (circularTupleEquiv I k hd idx).2 c = idx (circularColMode k hd c) := by rfl

/-- Flattened equivalence between `TensorIndex I` and
`Fin (circularRowDim I k hd) × Fin (circularColDim I k hd)` via `finPiFinEquiv`. -/
def circularFlatIndexEquiv {N : ℕ} (I : Fin N → ℕ) (k : Fin N) {d : ℕ} (hd : d ≤ N) :
    TensorIndex I ≃ Fin (circularRowDim I k hd) × Fin (circularColDim I k hd) :=
  (circularTupleEquiv I k hd).trans (Equiv.prodCongr finPiFinEquiv finPiFinEquiv)
theorem circularFlatIndexEquiv_def {N : ℕ} (I : Fin N → ℕ) (k : Fin N) {d : ℕ} (hd : d ≤ N) :
    circularFlatIndexEquiv I k hd =
      (circularTupleEquiv I k hd).trans (Equiv.prodCongr finPiFinEquiv finPiFinEquiv) := by rfl
theorem circularFlatIndexEquiv_apply {N : ℕ} (I : Fin N → ℕ) (k : Fin N) {d : ℕ} (hd : d ≤ N)
    (idx : TensorIndex I) :
    circularFlatIndexEquiv I k hd idx =
      (finPiFinEquiv (circularTupleEquiv I k hd idx).1,
        finPiFinEquiv (circularTupleEquiv I k hd idx).2) := by rfl

/-- Circular unfolding $\mathcal{X}_{(k,d)} \in \mathbb{R}^{\bar{I}_k \times \bar{J}_k}$ of an
order-$N$ tensor `X` along mode `k` with shift `d ≤ N`. -/
def circularUnfold {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N) (k : Fin N) (X : OrderTensor I) :
    Matrix (Fin (circularRowDim I k hd)) (Fin (circularColDim I k hd)) ℝ :=
  Matrix.of fun r c ↦ X ((circularFlatIndexEquiv I k hd).symm (r, c))
theorem circularUnfold_def {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N) (k : Fin N)
    (X : OrderTensor I) :
    circularUnfold hd k X =
      Matrix.of fun r c ↦ X ((circularFlatIndexEquiv I k hd).symm (r, c)) := by rfl
@[simp, grind =] theorem circularUnfold_apply {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N)
    (k : Fin N) (X : OrderTensor I) (r : Fin (circularRowDim I k hd))
    (c : Fin (circularColDim I k hd)) :
    circularUnfold hd k X r c = X ((circularFlatIndexEquiv I k hd).symm (r, c)) := by rfl
@[simp, grind =] theorem circularUnfold_zero {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N)
    (k : Fin N) : circularUnfold hd k (0 : OrderTensor I) = 0 := by ext; simp
theorem circularUnfold_add {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N) (k : Fin N)
    (X Y : OrderTensor I) :
    circularUnfold hd k (X + Y) = circularUnfold hd k X + circularUnfold hd k Y := by ext; simp
theorem circularUnfold_sub {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N) (k : Fin N)
    (X Y : OrderTensor I) :
    circularUnfold hd k (X - Y) = circularUnfold hd k X - circularUnfold hd k Y := by ext; simp
theorem circularUnfold_neg {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N) (k : Fin N)
    (X : OrderTensor I) : circularUnfold hd k (-X) = -circularUnfold hd k X := by ext; simp
theorem circularUnfold_smul {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N) (k : Fin N) (c : ℝ)
    (X : OrderTensor I) : circularUnfold hd k (c • X) = c • circularUnfold hd k X := by ext; simp

/-- Circular folding $\llbracket \mathbf{M} \rrbracket_{(k,d)}$ of an $\bar{I}_k \times \bar{J}_k$
matrix `M` along mode `k` and shift `d ≤ N` into an order-$N$ tensor. -/
def circularFold {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N) (k : Fin N)
    (M : Matrix (Fin (circularRowDim I k hd)) (Fin (circularColDim I k hd)) ℝ) : OrderTensor I :=
  fun idx ↦ M (circularFlatIndexEquiv I k hd idx).1 (circularFlatIndexEquiv I k hd idx).2
theorem circularFold_def {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N) (k : Fin N)
    (M : Matrix (Fin (circularRowDim I k hd)) (Fin (circularColDim I k hd)) ℝ) :
    circularFold hd k M =
      fun idx ↦ M (circularFlatIndexEquiv I k hd idx).1 (circularFlatIndexEquiv I k hd idx).2 := by
  rfl
@[simp, grind =] theorem circularFold_apply {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N)
    (k : Fin N) (M : Matrix (Fin (circularRowDim I k hd)) (Fin (circularColDim I k hd)) ℝ)
    (idx : TensorIndex I) :
    circularFold hd k M idx =
      M (circularFlatIndexEquiv I k hd idx).1 (circularFlatIndexEquiv I k hd idx).2 := by rfl
@[simp, grind =] theorem circularFold_zero {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N)
    (k : Fin N) : circularFold hd k
      (0 : Matrix (Fin (circularRowDim I k hd)) (Fin (circularColDim I k hd)) ℝ) = 0 := by ext; simp
theorem circularFold_add {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N) (k : Fin N)
    (M₁ M₂ : Matrix (Fin (circularRowDim I k hd)) (Fin (circularColDim I k hd)) ℝ) :
    circularFold hd k (M₁ + M₂) = circularFold hd k M₁ + circularFold hd k M₂ := by ext; simp
theorem circularFold_sub {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N) (k : Fin N)
    (M₁ M₂ : Matrix (Fin (circularRowDim I k hd)) (Fin (circularColDim I k hd)) ℝ) :
    circularFold hd k (M₁ - M₂) = circularFold hd k M₁ - circularFold hd k M₂ := by ext; simp
theorem circularFold_neg {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N) (k : Fin N)
    (M : Matrix (Fin (circularRowDim I k hd)) (Fin (circularColDim I k hd)) ℝ) :
    circularFold hd k (-M) = -circularFold hd k M := by ext; simp
theorem circularFold_smul {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N) (k : Fin N) (c : ℝ)
    (M : Matrix (Fin (circularRowDim I k hd)) (Fin (circularColDim I k hd)) ℝ) :
    circularFold hd k (c • M) = c • circularFold hd k M := by ext; simp
theorem circularFold_sum {N : ℕ} {I : Fin N → ℕ} {ι : Type*} (s : Finset ι) {d : ℕ} (hd : d ≤ N)
    (k : Fin N) (M : ι → Matrix (Fin (circularRowDim I k hd)) (Fin (circularColDim I k hd)) ℝ) :
    circularFold hd k (∑ i ∈ s, M i) = ∑ i ∈ s, circularFold hd k (M i) := by
  ext idx; simp [Matrix.sum_apply]

/-- Multi-index evaluation identity for circular unfolding at flattened cyclic row and column
tuples. -/
theorem circularUnfold_finPiFinEquiv {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N) (k : Fin N)
    (X : OrderTensor I) (idx : TensorIndex I) :
    circularUnfold hd k X
      (finPiFinEquiv (circularTupleEquiv I k hd idx).1)
      (finPiFinEquiv (circularTupleEquiv I k hd idx).2) = X idx :=
  congrArg X ((circularFlatIndexEquiv I k hd).symm_apply_apply idx)

@[simp, grind =] theorem circularFold_circularUnfold {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N)
    (k : Fin N) (X : OrderTensor I) : circularFold hd k (circularUnfold hd k X) = X := by ext; simp
@[simp, grind =] theorem circularUnfold_circularFold {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N)
    (k : Fin N) (M : Matrix (Fin (circularRowDim I k hd)) (Fin (circularColDim I k hd)) ℝ) :
    circularUnfold hd k (circularFold hd k M) = M := by ext; simp

/-- Bundled $\mathbb{R}$-linear equivalence between `OrderTensor I` and its mode-`k`, shift-`d`
circular unfolding matrix. -/
def circularUnfoldLinearEquiv {N : ℕ} (I : Fin N → ℕ) {d : ℕ} (hd : d ≤ N) (k : Fin N) :
    OrderTensor I ≃ₗ[ℝ] Matrix (Fin (circularRowDim I k hd)) (Fin (circularColDim I k hd)) ℝ where
  toFun := circularUnfold hd k
  invFun := circularFold hd k
  map_add' := circularUnfold_add hd k
  map_smul' := circularUnfold_smul hd k
  left_inv := circularFold_circularUnfold hd k
  right_inv := circularUnfold_circularFold hd k
theorem circularUnfoldLinearEquiv_def {N : ℕ} (I : Fin N → ℕ) {d : ℕ} (hd : d ≤ N) (k : Fin N) :
    circularUnfoldLinearEquiv I hd k =
      { toFun := circularUnfold hd k, invFun := circularFold hd k,
        map_add' := circularUnfold_add hd k, map_smul' := circularUnfold_smul hd k,
        left_inv := circularFold_circularUnfold hd k,
        right_inv := circularUnfold_circularFold hd k } := by rfl
@[simp, grind =] theorem circularUnfoldLinearEquiv_apply {N : ℕ} (I : Fin N → ℕ) {d : ℕ}
    (hd : d ≤ N) (k : Fin N) (X : OrderTensor I) :
    circularUnfoldLinearEquiv I hd k X = circularUnfold hd k X := by rfl
@[simp, grind =] theorem circularUnfoldLinearEquiv_symm_apply {N : ℕ} (I : Fin N → ℕ) {d : ℕ}
    (hd : d ≤ N) (k : Fin N)
    (M : Matrix (Fin (circularRowDim I k hd)) (Fin (circularColDim I k hd)) ℝ) :
    (circularUnfoldLinearEquiv I hd k).symm M = circularFold hd k M := by rfl

/-- Circular unfolding preserves the Frobenius inner product and squared Frobenius norm. -/
@[grind =] theorem frobeniusBilin_circularUnfold {N : ℕ} {I : Fin N → ℕ} {d : ℕ}
    (hd : d ≤ N) (k : Fin N) (X Y : OrderTensor I) :
    Matrix.frobeniusBilin (Fin (circularRowDim I k hd)) (Fin (circularColDim I k hd))
      (circularUnfold hd k X) (circularUnfold hd k Y) = Matrix.frobeniusInner X Y := by
  rw [Matrix.frobeniusBilin_apply, Matrix.frobeniusInner_def, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (circularFlatIndexEquiv I k hd).symm _ _ fun _ ↦ by simp
theorem frobeniusBilin_self_circularUnfold {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N) (k : Fin N)
    (X : OrderTensor I) :
    Matrix.frobeniusBilin (Fin (circularRowDim I k hd)) (Fin (circularColDim I k hd))
      (circularUnfold hd k X) (circularUnfold hd k X) = Matrix.frobeniusNorm X ^ 2 := by
  rw [frobeniusBilin_circularUnfold, Matrix.sq_frobeniusNorm]

/-! ### Section II.E: TR-Latent Nuclear Norm -/

/-- Predicate asserting that `Xcomp : Fin N → OrderTensor I` sums to `X`. -/
def IsTensorSumDecomposition {N : ℕ} {I : Fin N → ℕ} (X : OrderTensor I)
    (Xcomp : Fin N → OrderTensor I) : Prop := (∑ k : Fin N, Xcomp k) = X
theorem isTensorSumDecomposition_def {N : ℕ} {I : Fin N → ℕ} (X : OrderTensor I)
    (Xcomp : Fin N → OrderTensor I) :
    IsTensorSumDecomposition X Xcomp = ((∑ k : Fin N, Xcomp k) = X) := by rfl
@[simp, grind =] theorem isTensorSumDecomposition_iff {N : ℕ} {I : Fin N → ℕ} (X : OrderTensor I)
    (Xcomp : Fin N → OrderTensor I) :
    IsTensorSumDecomposition X Xcomp ↔ (∑ k : Fin N, Xcomp k) = X := Iff.rfl
theorem isTensorSumDecomposition_zero {N : ℕ} {I : Fin N → ℕ} :
    IsTensorSumDecomposition (0 : OrderTensor I) (0 : Fin N → OrderTensor I) := by simp
theorem isTensorSumDecomposition_single {N : ℕ} {I : Fin N → ℕ} (k : Fin N) (X : OrderTensor I) :
    IsTensorSumDecomposition X (Pi.single k X) := by simp
theorem IsTensorSumDecomposition.add {N : ℕ} {I : Fin N → ℕ} {X Y : OrderTensor I}
    {Xcomp Ycomp : Fin N → OrderTensor I}
    (hX : IsTensorSumDecomposition X Xcomp) (hY : IsTensorSumDecomposition Y Ycomp) :
    IsTensorSumDecomposition (X + Y) (Xcomp + Ycomp) := by
  rw [isTensorSumDecomposition_iff] at hX hY ⊢; simp [Pi.add_apply, Finset.sum_add_distrib, hX, hY]
theorem IsTensorSumDecomposition.smul {N : ℕ} {I : Fin N → ℕ} {X : OrderTensor I}
    {Xcomp : Fin N → OrderTensor I} (hX : IsTensorSumDecomposition X Xcomp) (c : ℝ) :
    IsTensorSumDecomposition (c • X) (c • Xcomp) := by
  rw [isTensorSumDecomposition_iff] at hX ⊢; rw [← hX, Finset.smul_sum]; rfl
theorem sum_circularFold_circularUnfold_of_isTensorSumDecomposition {N : ℕ} {I : Fin N → ℕ}
    {X : OrderTensor I} {Xcomp : Fin N → OrderTensor I}
    (h : IsTensorSumDecomposition X Xcomp) {d : ℕ} (hd : d ≤ N) :
    (∑ k : Fin N, circularFold hd k (circularUnfold hd k (Xcomp k))) = X := by simpa using h

/-- Sum of cyclic-unfolding matrix nuclear norms $\sum_{k=1}^N \|\mathcal{X}_{k,(k,d)}\|_*$. -/
noncomputable def trDecompositionCost {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N)
    (Xcomp : Fin N → OrderTensor I) : ℝ :=
  ∑ k : Fin N, Matrix.nuclearNorm (circularUnfold hd k (Xcomp k))
theorem trDecompositionCost_def {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N)
    (Xcomp : Fin N → OrderTensor I) : trDecompositionCost hd Xcomp =
      ∑ k : Fin N, Matrix.nuclearNorm (circularUnfold hd k (Xcomp k)) := by rfl
theorem trDecompositionCost_nonneg {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N)
    (Xcomp : Fin N → OrderTensor I) : 0 ≤ trDecompositionCost hd Xcomp :=
  Finset.sum_nonneg fun k _ ↦ Matrix.nuclearNorm_nonneg (circularUnfold hd k (Xcomp k))
@[simp, grind =] theorem trDecompositionCost_zero {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N) :
    trDecompositionCost hd (0 : Fin N → OrderTensor I) = 0 := by simp [trDecompositionCost_def]
@[simp, grind =] theorem trDecompositionCost_single {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N)
    (k : Fin N) (X : OrderTensor I) :
    trDecompositionCost hd (Pi.single k X) = Matrix.nuclearNorm (circularUnfold hd k X) := by
  rw [trDecompositionCost_def, Finset.sum_eq_single k]
  · simp
  · intro m _ hmk; simp [Pi.single_eq_of_ne hmk]
  · intro hk; exact (hk (Finset.mem_univ k)).elim
theorem trDecompositionCost_smul {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N) (c : ℝ)
    (Xcomp : Fin N → OrderTensor I) :
    trDecompositionCost hd (c • Xcomp) = |c| * trDecompositionCost hd Xcomp := by
  rw [trDecompositionCost_def, trDecompositionCost_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Pi.smul_apply, circularUnfold_smul, Matrix.nuclearNorm_smul]
theorem trDecompositionCost_add_le {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N)
    (Xcomp Ycomp : Fin N → OrderTensor I) :
    trDecompositionCost hd (Xcomp + Ycomp) ≤
      trDecompositionCost hd Xcomp + trDecompositionCost hd Ycomp := by
  rw [trDecompositionCost_def, trDecompositionCost_def, trDecompositionCost_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Pi.add_apply, circularUnfold_add]; exact Matrix.nuclearNorm_add_le _ _

/-- Cyclic-unfolding Tensor-Ring (TR) latent nuclear norm $\|\mathcal{X}\|_{TR}$. -/
noncomputable def trLatentNuclearNorm {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N)
    (X : OrderTensor I) : ℝ :=
  sInf {v : ℝ | ∃ Xcomp : Fin N → OrderTensor I,
    IsTensorSumDecomposition X Xcomp ∧ v = trDecompositionCost hd Xcomp}
theorem trLatentNuclearNorm_def {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N) (X : OrderTensor I) :
    trLatentNuclearNorm hd X = sInf {v : ℝ | ∃ Xcomp : Fin N → OrderTensor I,
      IsTensorSumDecomposition X Xcomp ∧ v = trDecompositionCost hd Xcomp} := by rfl
theorem bddBelow_trDecompositionCost_set {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N)
    (X : OrderTensor I) : BddBelow {v : ℝ | ∃ Xcomp : Fin N → OrderTensor I,
      IsTensorSumDecomposition X Xcomp ∧ v = trDecompositionCost hd Xcomp} :=
  ⟨0, by rintro v ⟨Xcomp, -, rfl⟩; exact trDecompositionCost_nonneg hd Xcomp⟩
theorem nonempty_trDecompositionCost_set {N : ℕ} [NeZero N] {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N)
    (X : OrderTensor I) : {v : ℝ | ∃ Xcomp : Fin N → OrderTensor I,
      IsTensorSumDecomposition X Xcomp ∧ v = trDecompositionCost hd Xcomp}.Nonempty :=
  ⟨trDecompositionCost hd (Pi.single 0 X), Pi.single 0 X, isTensorSumDecomposition_single 0 X, rfl⟩
theorem trLatentNuclearNorm_nonneg {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N)
    (X : OrderTensor I) : 0 ≤ trLatentNuclearNorm hd X :=
  trLatentNuclearNorm_def hd X ▸ Real.sInf_nonneg
    (by rintro v ⟨Xcomp, -, rfl⟩; exact trDecompositionCost_nonneg hd Xcomp)
@[simp, grind =] theorem trLatentNuclearNorm_zero {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N) :
    trLatentNuclearNorm hd (0 : OrderTensor I) = 0 :=
  le_antisymm
    (trLatentNuclearNorm_def hd 0 ▸ csInf_le (bddBelow_trDecompositionCost_set hd 0)
      ⟨0, isTensorSumDecomposition_zero, (trDecompositionCost_zero hd).symm⟩)
    (trLatentNuclearNorm_nonneg hd 0)
theorem trLatentNuclearNorm_le_of_isTensorSumDecomposition {N : ℕ} {I : Fin N → ℕ} {d : ℕ}
    {hd : d ≤ N} {X : OrderTensor I} {Xcomp : Fin N → OrderTensor I}
    (h : IsTensorSumDecomposition X Xcomp) :
    trLatentNuclearNorm hd X ≤ trDecompositionCost hd Xcomp :=
  csInf_le (bddBelow_trDecompositionCost_set hd X) ⟨Xcomp, h, rfl⟩
theorem trLatentNuclearNorm_le_nuclearNorm_circularUnfold {N : ℕ} {I : Fin N → ℕ} {d : ℕ}
    (hd : d ≤ N) (k : Fin N) (X : OrderTensor I) :
    trLatentNuclearNorm hd X ≤ Matrix.nuclearNorm (circularUnfold hd k X) := by
  simpa only [trDecompositionCost_single] using
    trLatentNuclearNorm_le_of_isTensorSumDecomposition (hd := hd)
      (isTensorSumDecomposition_single k X)

private lemma trLatentNuclearNorm_smul_le {N : ℕ} [NeZero N] {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N)
    (c : ℝ) (X : OrderTensor I) :
    trLatentNuclearNorm hd (c • X) ≤ |c| * trLatentNuclearNorm hd X := by
  by_cases hc : c = 0
  · simp [hc]
  · have hpos : 0 < |c| := abs_pos.mpr hc
    rw [← div_le_iff₀' hpos, trLatentNuclearNorm_def hd X]
    refine le_csInf (nonempty_trDecompositionCost_set hd X) ?_
    rintro v ⟨Xcomp, hX, rfl⟩; rw [div_le_iff₀' hpos, ← trDecompositionCost_smul]
    exact trLatentNuclearNorm_le_of_isTensorSumDecomposition (hX.smul c)

/-- Absolute homogeneity and negation invariance of `trLatentNuclearNorm`. -/
theorem trLatentNuclearNorm_smul {N : ℕ} [NeZero N] {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N) (c : ℝ)
    (X : OrderTensor I) :
    trLatentNuclearNorm hd (c • X) = |c| * trLatentNuclearNorm hd X := by
  by_cases hc : c = 0
  · simp [hc]
  · apply le_antisymm (trLatentNuclearNorm_smul_le hd c X)
    have hinv := trLatentNuclearNorm_smul_le hd c⁻¹ (c • X)
    rw [inv_smul_smul₀ hc, abs_inv] at hinv
    exact (le_inv_mul_iff₀ (abs_pos.mpr hc)).mp hinv
theorem trLatentNuclearNorm_neg {N : ℕ} [NeZero N] {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N)
    (X : OrderTensor I) : trLatentNuclearNorm hd (-X) = trLatentNuclearNorm hd X := by
  simpa using trLatentNuclearNorm_smul hd (-1 : ℝ) X

private lemma frobeniusNorm_sum_le {N : ℕ} {I : Fin N → ℕ} {α : Type*} (s : Finset α)
    (f : α → OrderTensor I) :
    Matrix.frobeniusNorm (∑ a ∈ s, f a) ≤ ∑ a ∈ s, Matrix.frobeniusNorm (f a) := by
  rw [Matrix.frobeniusNorm_eq_norm, map_sum]
  exact (norm_sum_le s _).trans_eq
    (Finset.sum_congr rfl fun _ _ ↦ Matrix.norm_tensorEuclideanEquiv _)

private lemma frobeniusNorm_le_nuclearNorm_circularUnfold {N : ℕ} {I : Fin N → ℕ} {d : ℕ}
    (hd : d ≤ N) (k : Fin N) (X : OrderTensor I) :
    Matrix.frobeniusNorm X ≤ Matrix.nuclearNorm (circularUnfold hd k X) := by
  open scoped Matrix.Norms.Frobenius in
  have hnorm : Matrix.frobeniusNorm X = ‖circularUnfold hd k X‖ := by
    refine (sq_eq_sq₀ (Matrix.frobeniusNorm_nonneg X) (norm_nonneg _)).mp ?_
    rw [← Matrix.frobeniusBilin_self_eq_norm_sq, frobeniusBilin_circularUnfold,
      Matrix.sq_frobeniusNorm]
  open scoped Matrix.Norms.Frobenius in
  exact hnorm ▸ Matrix.frobenius_norm_le_nuclearNorm (circularUnfold hd k X)

/-- The tensor Frobenius norm is bounded above by the TR-latent nuclear norm. -/
theorem frobeniusNorm_le_trLatentNuclearNorm {N : ℕ} [NeZero N] {I : Fin N → ℕ} {d : ℕ}
    (hd : d ≤ N) (X : OrderTensor I) : Matrix.frobeniusNorm X ≤ trLatentNuclearNorm hd X := by
  rw [trLatentNuclearNorm_def]
  refine le_csInf (nonempty_trDecompositionCost_set hd X) ?_
  rintro v ⟨Xcomp, hX, rfl⟩; rw [isTensorSumDecomposition_iff] at hX
  calc Matrix.frobeniusNorm X
      = Matrix.frobeniusNorm (∑ k : Fin N, Xcomp k) := by rw [← hX]
    _ ≤ ∑ k : Fin N, Matrix.frobeniusNorm (Xcomp k) := frobeniusNorm_sum_le _ _
    _ ≤ ∑ k : Fin N, Matrix.nuclearNorm (circularUnfold hd k (Xcomp k)) :=
        Finset.sum_le_sum fun k _ ↦ frobeniusNorm_le_nuclearNorm_circularUnfold hd k (Xcomp k)
    _ = trDecompositionCost hd Xcomp := rfl

/-- Subadditivity (triangle inequality) for `trLatentNuclearNorm`. -/
theorem trLatentNuclearNorm_add_le {N : ℕ} [NeZero N] {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N)
    (X Y : OrderTensor I) :
    trLatentNuclearNorm hd (X + Y) ≤ trLatentNuclearNorm hd X + trLatentNuclearNorm hd Y := by
  rw [← sub_le_iff_le_add', trLatentNuclearNorm_def hd Y]
  refine le_csInf (nonempty_trDecompositionCost_set hd Y) ?_
  rintro v ⟨Ycomp, hY, rfl⟩; rw [sub_le_comm, trLatentNuclearNorm_def hd X]
  refine le_csInf (nonempty_trDecompositionCost_set hd X) ?_
  rintro u ⟨Xcomp, hX, rfl⟩; rw [sub_le_iff_le_add]
  exact (trLatentNuclearNorm_le_of_isTensorSumDecomposition (hX.add hY)).trans
    (trDecompositionCost_add_le hd Xcomp Ycomp)

/-! ### Section II.F, Section III.A, and Section IV: Masked Completion Objective and RSE -/

/-- Predicate asserting that `mask : OrderTensor I` is a binary (`0` or `1` valued) tensor. -/
def IsBinaryIndicatorTensor {N : ℕ} {I : Fin N → ℕ} (mask : OrderTensor I) : Prop :=
  ∀ idx : TensorIndex I, mask idx = 0 ∨ mask idx = 1
theorem isBinaryIndicatorTensor_def {N : ℕ} {I : Fin N → ℕ} (mask : OrderTensor I) :
    IsBinaryIndicatorTensor mask = ∀ idx : TensorIndex I, mask idx = 0 ∨ mask idx = 1 := by rfl
@[simp, grind =] theorem isBinaryIndicatorTensor_iff {N : ℕ} {I : Fin N → ℕ}
    (mask : OrderTensor I) :
    IsBinaryIndicatorTensor mask ↔ ∀ idx : TensorIndex I, mask idx = 0 ∨ mask idx = 1 := Iff.rfl
theorem IsBinaryIndicatorTensor.mul_self {N : ℕ} {I : Fin N → ℕ} {mask : OrderTensor I}
    (hmask : IsBinaryIndicatorTensor mask) (idx : TensorIndex I) :
    mask idx * mask idx = mask idx := by rcases hmask idx with h | h <;> simp [h]

/-- Canonical binary indicator tensor taking value `1` where `T idx ≠ 0` and `0` otherwise. -/
noncomputable def observedIndicatorTensor {N : ℕ} {I : Fin N → ℕ} (T : OrderTensor I) :
    OrderTensor I := fun idx ↦ by classical exact if T idx ≠ 0 then 1 else 0
theorem observedIndicatorTensor_def {N : ℕ} {I : Fin N → ℕ} (T : OrderTensor I) :
    observedIndicatorTensor T = fun idx ↦ by classical exact if T idx ≠ 0 then 1 else 0 := by rfl
@[simp, grind =] theorem observedIndicatorTensor_apply {N : ℕ} {I : Fin N → ℕ} (T : OrderTensor I)
    (idx : TensorIndex I) :
    observedIndicatorTensor T idx = by classical exact if T idx ≠ 0 then 1 else 0 := by rfl
theorem isBinaryIndicatorTensor_observedIndicatorTensor {N : ℕ} {I : Fin N → ℕ}
    (T : OrderTensor I) : IsBinaryIndicatorTensor (observedIndicatorTensor T) := by
  intro idx; classical rw [observedIndicatorTensor_apply]; split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Number of nonzero entries $|\mathcal{I}|$ in an indicator tensor `mask`. -/
noncomputable def indicatorNonzeroCount {N : ℕ} {I : Fin N → ℕ} (mask : OrderTensor I) : ℕ :=
  by classical exact (Finset.univ.filter (fun idx : TensorIndex I ↦ mask idx ≠ 0)).card
theorem indicatorNonzeroCount_def {N : ℕ} {I : Fin N → ℕ} (mask : OrderTensor I) :
    indicatorNonzeroCount mask =
      by classical exact (Finset.univ.filter (fun idx : TensorIndex I ↦ mask idx ≠ 0)).card := by
  rfl
@[simp, grind =] theorem indicatorNonzeroCount_zero {N : ℕ} {I : Fin N → ℕ} :
    indicatorNonzeroCount (0 : OrderTensor I) = 0 := by classical simp [indicatorNonzeroCount_def]
theorem indicatorNonzeroCount_le_prod {N : ℕ} {I : Fin N → ℕ} (mask : OrderTensor I) :
    indicatorNonzeroCount mask ≤ ∏ k : Fin N, I k := by
  classical rw [indicatorNonzeroCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (by simp [TensorIndex])

/-- Masked entrywise tensor projection $\mathcal{X}(\mathcal{I})$. -/
def maskedTensor {N : ℕ} {I : Fin N → ℕ} (mask X : OrderTensor I) : OrderTensor I :=
  fun idx ↦ mask idx * X idx
theorem maskedTensor_def {N : ℕ} {I : Fin N → ℕ} (mask X : OrderTensor I) :
    maskedTensor mask X = fun idx ↦ mask idx * X idx := by rfl
@[simp, grind =] theorem maskedTensor_apply {N : ℕ} {I : Fin N → ℕ} (mask X : OrderTensor I)
    (idx : TensorIndex I) : maskedTensor mask X idx = mask idx * X idx := by rfl
@[simp, grind =] theorem maskedTensor_zero {N : ℕ} {I : Fin N → ℕ} (mask : OrderTensor I) :
    maskedTensor mask 0 = 0 := by ext; simp
@[simp, grind =] theorem maskedTensor_zero_left {N : ℕ} {I : Fin N → ℕ} (X : OrderTensor I) :
    maskedTensor 0 X = 0 := by ext; simp
theorem maskedTensor_add {N : ℕ} {I : Fin N → ℕ} (mask X Y : OrderTensor I) :
    maskedTensor mask (X + Y) = maskedTensor mask X + maskedTensor mask Y := by ext; simp [mul_add]
theorem maskedTensor_sub {N : ℕ} {I : Fin N → ℕ} (mask X Y : OrderTensor I) :
    maskedTensor mask (X - Y) = maskedTensor mask X - maskedTensor mask Y := by ext; simp [mul_sub]
theorem maskedTensor_neg {N : ℕ} {I : Fin N → ℕ} (mask X : OrderTensor I) :
    maskedTensor mask (-X) = -maskedTensor mask X := by ext; simp
theorem maskedTensor_smul {N : ℕ} {I : Fin N → ℕ} (mask : OrderTensor I) (c : ℝ)
    (X : OrderTensor I) :
    maskedTensor mask (c • X) = c • maskedTensor mask X := by ext; simp [mul_left_comm]
theorem maskedTensor_idem {N : ℕ} {I : Fin N → ℕ} {mask : OrderTensor I}
    (hmask : IsBinaryIndicatorTensor mask) (X : OrderTensor I) :
    maskedTensor mask (maskedTensor mask X) = maskedTensor mask X := by
  ext idx; rw [maskedTensor_apply, maskedTensor_apply, ← mul_assoc, hmask.mul_self idx]
theorem frobeniusInner_maskedTensor_left {N : ℕ} {I : Fin N → ℕ} (mask X Y : OrderTensor I) :
    Matrix.frobeniusInner (maskedTensor mask X) Y =
      Matrix.frobeniusInner X (maskedTensor mask Y) := by
  simp only [Matrix.frobeniusInner_def, maskedTensor_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem frobeniusInner_maskedTensor_right {N : ℕ} {I : Fin N → ℕ} (mask X Y : OrderTensor I) :
    Matrix.frobeniusInner X (maskedTensor mask Y) =
      Matrix.frobeniusInner (maskedTensor mask X) Y :=
  (frobeniusInner_maskedTensor_left mask X Y).symm
theorem frobeniusInner_maskedTensor_self {N : ℕ} {I : Fin N → ℕ} {mask : OrderTensor I}
    (hmask : IsBinaryIndicatorTensor mask) (X Y : OrderTensor I) :
    Matrix.frobeniusInner (maskedTensor mask X) (maskedTensor mask Y) =
      Matrix.frobeniusInner (maskedTensor mask X) Y := by
  rw [frobeniusInner_maskedTensor_right, maskedTensor_idem hmask]
@[simp, grind =] theorem maskedTensor_observedIndicatorTensor_self {N : ℕ} {I : Fin N → ℕ}
    (T : OrderTensor I) : maskedTensor (observedIndicatorTensor T) T = T := by
  ext idx; classical rw [maskedTensor_apply, observedIndicatorTensor_apply]
  split_ifs with h
  · exact one_mul (T idx)
  · push Not at h; simp [h]

/-- Feasibility predicate for exact TR-latent tensor completion. -/
def IsExactCompletionFeasible {N : ℕ} {I : Fin N → ℕ} (mask T X : OrderTensor I)
    (Xcomp : Fin N → OrderTensor I) : Prop :=
  IsTensorSumDecomposition X Xcomp ∧ maskedTensor mask X = maskedTensor mask T
theorem isExactCompletionFeasible_def {N : ℕ} {I : Fin N → ℕ} (mask T X : OrderTensor I)
    (Xcomp : Fin N → OrderTensor I) : IsExactCompletionFeasible mask T X Xcomp =
      (IsTensorSumDecomposition X Xcomp ∧ maskedTensor mask X = maskedTensor mask T) := by rfl
@[simp, grind =] theorem isExactCompletionFeasible_iff {N : ℕ} {I : Fin N → ℕ}
    (mask T X : OrderTensor I) (Xcomp : Fin N → OrderTensor I) :
    IsExactCompletionFeasible mask T X Xcomp ↔
      IsTensorSumDecomposition X Xcomp ∧ maskedTensor mask X = maskedTensor mask T := Iff.rfl

/-- Frank-Wolfe tensor completion objective
$F(\mathcal{X}) = \frac{1}{2}\|\mathcal{X}(\mathcal{I}) - \mathcal{T}(\mathcal{I})\|_F^2$. -/
noncomputable def completionObjective {N : ℕ} {I : Fin N → ℕ} (mask T X : OrderTensor I) : ℝ :=
  (1 / 2 : ℝ) * Matrix.frobeniusNorm (maskedTensor mask X - maskedTensor mask T) ^ 2
theorem completionObjective_def {N : ℕ} {I : Fin N → ℕ} (mask T X : OrderTensor I) :
    completionObjective mask T X =
      (1 / 2 : ℝ) * Matrix.frobeniusNorm (maskedTensor mask X - maskedTensor mask T) ^ 2 := by rfl
theorem completionObjective_nonneg {N : ℕ} {I : Fin N → ℕ} (mask T X : OrderTensor I) :
    0 ≤ completionObjective mask T X := mul_nonneg (by norm_num) (sq_nonneg _)
@[simp] theorem completionObjective_self {N : ℕ} {I : Fin N → ℕ} (mask T : OrderTensor I) :
    completionObjective mask T T = 0 := by simp [completionObjective_def]

/-- Gradient $\nabla F(\mathcal{X}) = \mathcal{X}(\mathcal{I}) - \mathcal{T}(\mathcal{I})$ of the
tensor completion objective. -/
def completionGradient {N : ℕ} {I : Fin N → ℕ} (mask T X : OrderTensor I) : OrderTensor I :=
  maskedTensor mask X - maskedTensor mask T
theorem completionGradient_def {N : ℕ} {I : Fin N → ℕ} (mask T X : OrderTensor I) :
    completionGradient mask T X = maskedTensor mask X - maskedTensor mask T := by rfl
@[simp, grind =] theorem completionGradient_apply {N : ℕ} {I : Fin N → ℕ}
    (mask T X : OrderTensor I) (idx : TensorIndex I) :
    completionGradient mask T X idx = maskedTensor mask X idx - maskedTensor mask T idx := by rfl
theorem maskedTensor_completionGradient {N : ℕ} {I : Fin N → ℕ} {mask : OrderTensor I}
    (hmask : IsBinaryIndicatorTensor mask) (T X : OrderTensor I) :
    maskedTensor mask (completionGradient mask T X) = completionGradient mask T X := by
  rw [completionGradient_def, maskedTensor_sub, maskedTensor_idem hmask, maskedTensor_idem hmask]

/-- Frank-Wolfe TR-latent nuclear norm constraint predicate $\|\mathcal{X}\|_{TR} \le \beta$. -/
def IsFWConstraintFeasible {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N) (β : ℝ)
    (X : OrderTensor I) : Prop := trLatentNuclearNorm hd X ≤ β
theorem isFWConstraintFeasible_def {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N) (β : ℝ)
    (X : OrderTensor I) : IsFWConstraintFeasible hd β X = (trLatentNuclearNorm hd X ≤ β) := by rfl
@[simp, grind =] theorem isFWConstraintFeasible_iff {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N)
    (β : ℝ) (X : OrderTensor I) :
    IsFWConstraintFeasible hd β X ↔ trLatentNuclearNorm hd X ≤ β := Iff.rfl
theorem isFWConstraintFeasible_zero {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N) {β : ℝ}
    (hβ : 0 ≤ β) : IsFWConstraintFeasible hd β (0 : OrderTensor I) := by simpa using hβ

/-- Exact quadratic expansion of `completionObjective` along an update `X - γ • S`. -/
theorem completionObjective_step_eq {N : ℕ} {I : Fin N → ℕ} (mask T X S : OrderTensor I) (γ : ℝ) :
    completionObjective mask T (X - γ • S) =
      completionObjective mask T X -
        γ * Matrix.frobeniusInner (completionGradient mask T X) (maskedTensor mask S) +
        (1 / 2 : ℝ) * γ ^ 2 * Matrix.frobeniusNorm (maskedTensor mask S) ^ 2 := by
  have hdiff : maskedTensor mask (X - γ • S) - maskedTensor mask T =
      completionGradient mask T X - γ • maskedTensor mask S := by
    rw [maskedTensor_sub, maskedTensor_smul, completionGradient_def, sub_right_comm]
  rw [completionObjective_def, hdiff, sq_frobeniusNorm_sub, Matrix.frobeniusInner_smul_right,
    Matrix.frobeniusNorm_smul, mul_pow, sq_abs, completionObjective_def, ← completionGradient_def]
  ring

/-- Normalized relative square error
$\mathrm{RSE} = \|\mathcal{X}(\mathcal{I}) - \mathcal{T}(\mathcal{I})\|_F /
\|\mathcal{T}(\mathcal{I})\|_F$. -/
noncomputable def relativeSquareError {N : ℕ} {I : Fin N → ℕ} (mask T X : OrderTensor I) : ℝ :=
  Matrix.frobeniusNorm (maskedTensor mask X - maskedTensor mask T) /
    Matrix.frobeniusNorm (maskedTensor mask T)
theorem relativeSquareError_def {N : ℕ} {I : Fin N → ℕ} (mask T X : OrderTensor I) :
    relativeSquareError mask T X =
      Matrix.frobeniusNorm (maskedTensor mask X - maskedTensor mask T) /
        Matrix.frobeniusNorm (maskedTensor mask T) := by rfl
theorem relativeSquareError_nonneg {N : ℕ} {I : Fin N → ℕ} (mask T X : OrderTensor I) :
    0 ≤ relativeSquareError mask T X :=
  div_nonneg (Matrix.frobeniusNorm_nonneg _) (Matrix.frobeniusNorm_nonneg _)
@[simp] theorem relativeSquareError_self {N : ℕ} {I : Fin N → ℕ} (mask T : OrderTensor I) :
    relativeSquareError mask T T = 0 := by simp [relativeSquareError_def]
theorem relativeSquareError_zero {N : ℕ} {I : Fin N → ℕ} {mask T : OrderTensor I}
    (hT : maskedTensor mask T ≠ 0) : relativeSquareError mask T 0 = 1 := by
  have hnorm : Matrix.frobeniusNorm (maskedTensor mask T) ≠ 0 :=
    (Matrix.frobeniusNorm_eq_zero _).not.mpr hT
  rw [relativeSquareError_def, maskedTensor_zero, zero_sub, Matrix.frobeniusNorm_neg,
    div_self hnorm]
theorem sq_relativeSquareError_mul_eq_two_mul_completionObjective {N : ℕ} {I : Fin N → ℕ}
    {mask T : OrderTensor I} (hT : maskedTensor mask T ≠ 0) (X : OrderTensor I) :
    relativeSquareError mask T X ^ 2 * Matrix.frobeniusNorm (maskedTensor mask T) ^ 2 =
      2 * completionObjective mask T X := by
  have hnorm : Matrix.frobeniusNorm (maskedTensor mask T) ≠ 0 :=
    (Matrix.frobeniusNorm_eq_zero _).not.mpr hT
  rw [relativeSquareError_def, completionObjective_def, div_pow,
    div_mul_cancel₀ _ (pow_ne_zero 2 hnorm)]
  ring

end Papers.arxiv_2101_12146
