module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Guo, Felix Dietrich, Tom Bertalan,
   Danimir T. Doncevic, Manuel Dahmen, Ioannis G. Kevrekidis, Qianxiao Li, "Personalized
   Algorithm Generation: A Case Study in Learning ODE Integrators", arXiv:2105.01303 (v3),
   https://arxiv.org/abs/2105.01303, DOI: https://doi.org/10.1137/21M1418629. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Papers.arxiv_2105_01303.Formulation

/-!
# RK-NN Parameter Space, Softmax Simplex, and Butcher Tableau Realization (`arXiv:2105.01303v3`)

Formalization under standard Lean axioms of the Runge–Kutta neural network (`RKNNWeights`)
parameter space, dimension $m(m+1)/2$, softmax readout simplex, linear submodel/readout layers, and
induced explicit Butcher tableau from Section 3.1 (*NN Architectures Parameterizing RK-like
Integrators*, Figure 1) of *Personalized Algorithm Generation: A Case Study in Learning ODE
Integrators* by Yue Guo, Felix Dietrich, Tom Bertalan, Danimir T. Doncevic, Manuel Dahmen,
Ioannis G. Kevrekidis, and Qianxiao Li (`method.tex`,
`arXiv:2105.01303v3`).

## Main declarations

- **Parameter space and dimension** (`namespace Papers.arxiv_2105_01303`):
  - `RKNNWeights`, `RKNNWeights.linearEquivProd`, `RKNNWeights.linearEquivFun`,
    `RKNNWeights.stdBasis`, `rknn_param_count_eq`, `card_rknnParamIndex`, `finrank_rknnWeights`.
- **Softmax readout simplex and exponential boundary approach**:
  - `RKNNWeights.readoutWeights`, `RKNNWeights.readoutWeights_pos`,
    `RKNNWeights.sum_readoutWeights`, `RKNNWeights.isSimplexWeightOn_readoutWeights`,
    `softmax_lt_one_of_two_le`, `RKNNWeights.readoutWeights_lt_one`,
    `RKNNWeights.readoutWeights_mem_Ioo`, `RKNNWeights.readoutWeights_eq_one_of_one`,
    `softmax_log_eq_self`, `mem_range_softmax_iff`, `RKNNWeights.exists_readoutWeights_eq_iff`,
    `spikeLogits`, `softmax_spikeLogits_le_exp_neg`, `one_sub_mul_exp_neg_le_softmax_spikeLogits`,
    `tendsto_softmax_spikeLogits_of_ne`, `tendsto_softmax_spikeLogits_self`.
- **Linear layers, induced Butcher tableau, and classical RK inference equivalence**:
  - `RKNNWeights.submodelLayer`, `RKNNWeights.submodelLinearMap`, `RKNNWeights.combinedLayer`,
    `RKNNWeights.combinedLinearMap`, `RKNNWeights.toButcherTableau`,
    `RKNNWeights.toButcherTableau_isExplicit`, `RKNNWeights.toButcherTableau_isNodeConsistent`,
    `RKNNWeights.toButcherTableau_isOrderOne`, `exists_rknnWeights_with_tableau_iff`,
    `exists_rknnWeights_kuttaRK3Tableau`, `exists_explicit_orderTwo_not_in_rknn_range`,
    `RKNNWeights.stageIncrements`, `RKNNWeights.step`,
    `RKNNWeights.explicitStages_toButcherTableau_eq_submodelLayer`,
    `RKNNWeights.stageIncrements_eq_smul_submodelLayer`, `RKNNWeights.step_eq_combinedLayer`,
    `RKNNWeights.step_iterate_eq_explicitRollout`.

## Source correspondence

- `method.tex` (Section 3.1, Figure 1, `method.tex:12–53, 381–386`): `RKNNWeights`,
  `rknn_param_count_eq`, `finrank_rknnWeights`, `RKNNWeights.readoutWeights`,
  `RKNNWeights.sum_readoutWeights`, `mem_range_softmax_iff`, `spikeLogits`,
  `tendsto_softmax_spikeLogits_self`, `RKNNWeights.submodelLayer`, `RKNNWeights.combinedLayer`,
  `RKNNWeights.toButcherTableau`, `exists_rknnWeights_with_tableau_iff`,
  `RKNNWeights.stageIncrements`, `RKNNWeights.step`.

## Formalization Notes

- **Missing step-size factor `h` in the first stage of `method.tex:12`**: `method.tex:12` writes
  $\mathbf{k}_1 = \mathbf{f}(\mathrm{id}(\hat{\mathbf{y}}_n))$ without $h$, whereas
  `method.tex:79`, `results.tex:182`, and `supplementary_materials.tex:115` use the intended
  $h$-scaled stage $\mathbf{k}_1 = h \mathbf{f}(\hat{\mathbf{y}}_n)$. `RKNNWeights.stageIncrements`
  and `RKNNWeights.step` formalize the $h$-scaled definition; the unscaled variant is formalized and
  shown to fail consistency in `Papers/arxiv_2105_01303/Architecture.lean` (see
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2105_01303

open Filter Set Topology MeasureTheory
open scoped Asymptotics ContDiff NNReal
open ButcherTableau (kuttaRK3Tableau kuttaRK3Tableau_def kuttaRK3Tableau_matrix_apply
  kuttaRK3Tableau_weights_apply kuttaRK3Tableau_nodes_apply kuttaRK3Tableau_isExplicit
  kuttaRK3Tableau_isNodeConsistent kuttaRK3Tableau_isOrderThree
  kuttaRK3Tableau_isLinearAutonomousOrder_three not_kuttaRK3Tableau_isLinearAutonomousOrder_four
  kuttaRK3Tableau_rowSumNorm kuttaRK3Tableau_weightNorm)

/-! ### Section 3.1: RK-NN Parameter Space, Dimension, and Softmax Simplex -/

section RKNNParameterSpace

/-- Trainable parameter vector `(stageCoeff, logits)` of an `m`-stage Runge–Kutta neural network,
combining strict lower-triangular submodel coefficients and unconstrained readout logits. -/
@[ext]
structure RKNNWeights (m : ℕ) where
  /-- Strict lower-triangular stage coefficients `θ_{i, j}` (`j < i`) of submodels
  `N_1, …, N_{m - 1}`. -/
  stageCoeff : (i : Fin m) → {j : Fin m // j < i} → ℝ
  /-- Unconstrained readout logits `z ∈ ℝ^m` mapped through `Finset.softmax` in layer `N_c`. -/
  logits : Fin m → ℝ

namespace RKNNWeights
variable {m : ℕ}

/-- Zero parameter vector with vanishing stage coefficients and zero readout logits. -/
instance instZero : Zero (RKNNWeights m) := ⟨⟨0, 0⟩⟩
/-- Default `RKNNWeights m` inhabitant given by `0`. -/
instance instInhabited : Inhabited (RKNNWeights m) := ⟨0⟩
/-- Coordinatewise addition on `RKNNWeights m`. -/
instance instAdd : Add (RKNNWeights m) :=
  ⟨fun θ₁ θ₂ ↦ ⟨θ₁.stageCoeff + θ₂.stageCoeff, θ₁.logits + θ₂.logits⟩⟩
/-- Coordinatewise negation on `RKNNWeights m`. -/
instance instNeg : Neg (RKNNWeights m) := ⟨fun θ ↦ ⟨-θ.stageCoeff, -θ.logits⟩⟩
/-- Coordinatewise subtraction on `RKNNWeights m`. -/
instance instSub : Sub (RKNNWeights m) :=
  ⟨fun θ₁ θ₂ ↦ ⟨θ₁.stageCoeff - θ₂.stageCoeff, θ₁.logits - θ₂.logits⟩⟩
/-- Coordinatewise `ℕ`-scalar multiplication on `RKNNWeights m`. -/
instance instSMulNat : SMul ℕ (RKNNWeights m) := ⟨fun n θ ↦ ⟨n • θ.stageCoeff, n • θ.logits⟩⟩
/-- Coordinatewise `ℤ`-scalar multiplication on `RKNNWeights m`. -/
instance instSMulInt : SMul ℤ (RKNNWeights m) := ⟨fun z θ ↦ ⟨z • θ.stageCoeff, z • θ.logits⟩⟩
/-- Coordinatewise `ℝ`-scalar multiplication on `RKNNWeights m`. -/
instance instSMulReal : SMul ℝ (RKNNWeights m) := ⟨fun c θ ↦ ⟨c • θ.stageCoeff, c • θ.logits⟩⟩

@[simp, grind =] lemma zero_stageCoeff : (0 : RKNNWeights m).stageCoeff = 0 := by rfl
@[simp, grind =] lemma zero_logits : (0 : RKNNWeights m).logits = 0 := by rfl
@[simp, grind =] lemma add_stageCoeff (θ₁ θ₂ : RKNNWeights m) :
    (θ₁ + θ₂).stageCoeff = θ₁.stageCoeff + θ₂.stageCoeff := by rfl
@[simp, grind =] lemma add_logits (θ₁ θ₂ : RKNNWeights m) :
    (θ₁ + θ₂).logits = θ₁.logits + θ₂.logits := by rfl
@[simp, grind =] lemma neg_stageCoeff (θ : RKNNWeights m) : (-θ).stageCoeff = -θ.stageCoeff := by
  rfl
@[simp, grind =] lemma neg_logits (θ : RKNNWeights m) : (-θ).logits = -θ.logits := by rfl
@[simp, grind =] lemma sub_stageCoeff (θ₁ θ₂ : RKNNWeights m) :
    (θ₁ - θ₂).stageCoeff = θ₁.stageCoeff - θ₂.stageCoeff := by rfl
@[simp, grind =] lemma sub_logits (θ₁ θ₂ : RKNNWeights m) :
    (θ₁ - θ₂).logits = θ₁.logits - θ₂.logits := by rfl
@[simp, grind =] lemma nsmul_stageCoeff (n : ℕ) (θ : RKNNWeights m) :
    (n • θ).stageCoeff = n • θ.stageCoeff := by rfl
@[simp, grind =] lemma nsmul_logits (n : ℕ) (θ : RKNNWeights m) :
    (n • θ).logits = n • θ.logits := by rfl
@[simp, grind =] lemma zsmul_stageCoeff (z : ℤ) (θ : RKNNWeights m) :
    (z • θ).stageCoeff = z • θ.stageCoeff := by rfl
@[simp, grind =] lemma zsmul_logits (z : ℤ) (θ : RKNNWeights m) :
    (z • θ).logits = z • θ.logits := by rfl
@[simp, grind =] lemma smul_stageCoeff (c : ℝ) (θ : RKNNWeights m) :
    (c • θ).stageCoeff = c • θ.stageCoeff := by rfl
@[simp, grind =] lemma smul_logits (c : ℝ) (θ : RKNNWeights m) :
    (c • θ).logits = c • θ.logits := by rfl

/-- Coordinatewise additive commutative group structure on `RKNNWeights m`. -/
instance instAddCommGroup : AddCommGroup (RKNNWeights m) where
  add_assoc θ₁ θ₂ θ₃ := by ext <;> simp [add_assoc]
  zero_add θ := by ext <;> simp
  add_zero θ := by ext <;> simp
  nsmul n θ := n • θ
  nsmul_zero θ := by ext <;> simp
  nsmul_succ n θ := by ext <;> simp <;> ring
  neg_add_cancel θ := by ext <;> simp
  sub_eq_add_neg θ₁ θ₂ := by ext <;> simp [sub_eq_add_neg]
  zsmul z θ := z • θ
  zsmul_zero' θ := by ext <;> simp
  zsmul_succ' n θ := by ext <;> simp <;> ring
  zsmul_neg' n θ := by ext <;> simp <;> ring
  add_comm θ₁ θ₂ := by ext <;> simp [add_comm]

/-- Real vector space structure on `RKNNWeights m`. -/
instance instModuleReal : Module ℝ (RKNNWeights m) where
  one_smul θ := by ext <;> simp
  mul_smul a b θ := by ext <;> simp <;> ring
  smul_zero a := by ext <;> simp
  smul_add a θ₁ θ₂ := by ext <;> simp <;> ring
  add_smul a b θ := by ext <;> simp <;> ring
  zero_smul θ := by ext <;> simp

/-- `ℝ`-linear isomorphism identifying `RKNNWeights m` with
`((Σ i : Fin m, {j : Fin m // j < i}) → ℝ) × (Fin m → ℝ)`. -/
def linearEquivProd (m : ℕ) :
    RKNNWeights m ≃ₗ[ℝ] ((Σ i : Fin m, {j : Fin m // j < i}) → ℝ) × (Fin m → ℝ) where
  toFun θ := (fun p ↦ θ.stageCoeff p.1 p.2, θ.logits)
  invFun q := ⟨fun i j ↦ q.1 ⟨i, j⟩, q.2⟩
  left_inv θ := by ext <;> rfl
  right_inv q := by ext <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp, grind =] lemma linearEquivProd_apply (θ : RKNNWeights m) :
    linearEquivProd m θ = (fun p ↦ θ.stageCoeff p.1 p.2, θ.logits) := by rfl
@[simp, grind =] lemma linearEquivProd_symm_apply
    (q : ((Σ i : Fin m, {j : Fin m // j < i}) → ℝ) × (Fin m → ℝ)) :
    (linearEquivProd m).symm q = ⟨fun i j ↦ q.1 ⟨i, j⟩, q.2⟩ := by rfl

/-- `ℝ`-linear coordinate isomorphism between `RKNNWeights m` and scalar functions on
`(Σ i : Fin m, {j : Fin m // j < i}) ⊕ Fin m`. -/
def linearEquivFun (m : ℕ) :
    RKNNWeights m ≃ₗ[ℝ] (((Σ i : Fin m, {j : Fin m // j < i}) ⊕ Fin m) → ℝ) :=
  (linearEquivProd m).trans (LinearEquiv.sumArrowLequivProdArrow
    (Σ i : Fin m, {j : Fin m // j < i}) (Fin m) ℝ ℝ).symm

/-- Standard coordinate `ℝ`-basis of `RKNNWeights m`. -/
noncomputable def stdBasis (m : ℕ) :
    Module.Basis ((Σ i : Fin m, {j : Fin m // j < i}) ⊕ Fin m) ℝ (RKNNWeights m) :=
  Module.Basis.ofEquivFun (linearEquivFun m)
/-- `RKNNWeights m` is a free `ℝ`-module. -/
instance instModuleFree : Module.Free ℝ (RKNNWeights m) := Module.Free.of_basis (stdBasis m)
/-- `RKNNWeights m` is a finite-dimensional `ℝ`-module. -/
instance instModuleFinite : Module.Finite ℝ (RKNNWeights m) := Module.Finite.of_basis (stdBasis m)

end RKNNWeights

private lemma two_mul_rknn_param_count (m : ℕ) :
    2 * (m + ∑ i ∈ Finset.Icc 1 (m - 1), i) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rcases k with _ | n
    · simp
    · change 2 * (n + 2 + ∑ i ∈ Finset.Icc 1 (n + 1), i) = (n + 2) * (n + 3)
      change 2 * (n + 1 + ∑ i ∈ Finset.Icc 1 n, i) = (n + 1) * (n + 2) at ih
      have hins : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp only [Finset.mem_Icc]; omega
      rw [hins, Finset.sum_insert hnotmem]; linarith

/-- Closed-form count `m + ∑_{i = 1}^{m - 1} i = m * (m + 1) / 2` of trainable scalar parameters in
an `m`-stage Runge–Kutta neural network. -/
theorem rknn_param_count_eq (m : ℕ) : m + ∑ i ∈ Finset.Icc 1 (m - 1), i = m * (m + 1) / 2 := by
  have h2 := two_mul_rknn_param_count m; omega

private def subtypeLtEquivFin {m : ℕ} (i : Fin m) : {j : Fin m // j < i} ≃ Fin i.1 where
  toFun j := ⟨j.1.1, j.2⟩
  invFun k := ⟨⟨k.1, k.2.trans i.2⟩, k.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The disjoint parameter index type of an `m`-stage RK-NN has cardinality `m * (m + 1) / 2`. -/
theorem card_rknnParamIndex (m : ℕ) :
    Fintype.card ((Σ i : Fin m, {j : Fin m // j < i}) ⊕ Fin m) = m * (m + 1) / 2 := by
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  have hcard_sub : ∀ i : Fin m, Fintype.card {j : Fin m // j < i} = i.1 := fun i ↦ by
    rw [Fintype.card_congr (subtypeLtEquivFin i), Fintype.card_fin]
  simp_rw [hcard_sub]
  have hsum_fin : (∑ i : Fin m, i.1) = ∑ k ∈ Finset.Icc 1 (m - 1), k := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ k)]
    rcases m with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]
      have hrange : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrange, Finset.sum_insert (by simp)]; simp
  rw [hsum_fin, add_comm, rknn_param_count_eq]

/-- `RKNNWeights m` has `Module.finrank` equal to `m * (m + 1) / 2`, independent of the state space
dimension of the integrated ODE. -/
theorem finrank_rknnWeights (m : ℕ) : Module.finrank ℝ (RKNNWeights m) = m * (m + 1) / 2 := by
  rw [Module.finrank_eq_card_basis (RKNNWeights.stdBasis m), card_rknnParamIndex]

end RKNNParameterSpace

/-! ### Softmax Readout Weights, Open-Simplex Surjectivity, and Rapid Boundary Approach -/

section SoftmaxSimplex

namespace RKNNWeights
variable {m : ℕ}

/-- Softmax readout weights `θ_{ci} = exp(z_i) / ∑_{j = 1}^m exp(z_j)` from `θ.logits`. -/
noncomputable def readoutWeights (θ : RKNNWeights m) : Fin m → ℝ :=
  (Finset.univ : Finset (Fin m)).softmax θ.logits
lemma readoutWeights_def (θ : RKNNWeights m) :
    θ.readoutWeights = (Finset.univ : Finset (Fin m)).softmax θ.logits := by rfl
@[simp, grind =] lemma readoutWeights_apply (θ : RKNNWeights m) (i : Fin m) :
    θ.readoutWeights i = (Finset.univ : Finset (Fin m)).softmax θ.logits i := by rfl
/-- Explicit exponential ratio formula for `RKNNWeights.readoutWeights`. -/
theorem readoutWeights_eq_exp_div (θ : RKNNWeights m) (i : Fin m) :
    θ.readoutWeights i = Real.exp (θ.logits i) / ∑ j : Fin m, Real.exp (θ.logits j) :=
  Finset.softmax_apply Finset.univ θ.logits i
/-- Every softmax readout weight `θ.readoutWeights i` (`[NeZero m]`) is strictly positive. -/
theorem readoutWeights_pos [NeZero m] (θ : RKNNWeights m) (i : Fin m) : 0 < θ.readoutWeights i :=
  Finset.softmax_pos Finset.univ_nonempty θ.logits i
/-- Every softmax readout weight `θ.readoutWeights i` (`[NeZero m]`) is nonzero. -/
theorem readoutWeights_ne_zero [NeZero m] (θ : RKNNWeights m) (i : Fin m) :
    θ.readoutWeights i ≠ 0 := (θ.readoutWeights_pos i).ne'
/-- The softmax readout weights of any `θ : RKNNWeights m` (`[NeZero m]`) sum to `1`. -/
theorem sum_readoutWeights [NeZero m] (θ : RKNNWeights m) : ∑ i : Fin m, θ.readoutWeights i = 1 :=
  Finset.sum_softmax Finset.univ_nonempty θ.logits
/-- For `[NeZero m]`, `θ.readoutWeights` is a probability simplex weight on `Finset.univ`. -/
theorem isSimplexWeightOn_readoutWeights [NeZero m] (θ : RKNNWeights m) :
    (Finset.univ : Finset (Fin m)).IsSimplexWeightOn θ.readoutWeights :=
  Finset.isSimplexWeightOn_softmax Finset.univ_nonempty θ.logits
/-- At stage count `m = 1`, the unique softmax readout weight equals `1` identically. -/
theorem readoutWeights_eq_one_of_one (θ : RKNNWeights 1) (i : Fin 1) : θ.readoutWeights i = 1 := by
  obtain rfl : i = 0 := Subsingleton.elim i 0
  have hsum := θ.sum_readoutWeights; rw [Fin.sum_univ_one] at hsum; exact hsum

end RKNNWeights

/-- When `2 ≤ m`, every coordinate of `(Finset.univ : Finset (Fin m)).softmax z` is `< 1`. -/
theorem softmax_lt_one_of_two_le {m : ℕ} (hm : 2 ≤ m) (z : Fin m → ℝ) (i : Fin m) :
    (Finset.univ : Finset (Fin m)).softmax z i < 1 := by
  have hj_exists : ∃ j : Fin m, j ≠ i := by
    by_cases hi0 : i.1 = 0
    · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff, hi0] at h⟩
    · exact ⟨⟨0, by omega⟩, fun h ↦ hi0 (congrArg Fin.val h).symm⟩
  obtain ⟨j, hji⟩ := hj_exists
  rw [Finset.softmax_apply, div_lt_one (Finset.sum_exp_pos ⟨i, Finset.mem_univ i⟩ z)]
  have hpair_eq : ∑ k ∈ ({i, j} : Finset (Fin m)), Real.exp (z k) =
      Real.exp (z i) + Real.exp (z j) := Finset.sum_pair hji.symm
  have hpair_le : Real.exp (z i) + Real.exp (z j) ≤ ∑ k : Fin m, Real.exp (z k) := by
    rw [← hpair_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ Real.exp_nonneg _
  linarith [Real.exp_pos (z j)]

namespace RKNNWeights
/-- For `2 ≤ m`, every softmax readout weight `θ.readoutWeights i` is strictly less than `1`. -/
theorem readoutWeights_lt_one {m : ℕ} (hm : 2 ≤ m) (θ : RKNNWeights m) (i : Fin m) :
    θ.readoutWeights i < 1 := softmax_lt_one_of_two_le hm θ.logits i
/-- For `2 ≤ m`, every softmax readout weight lies strictly inside `(0, 1)`. -/
theorem readoutWeights_mem_Ioo {m : ℕ} (hm : 2 ≤ m) (θ : RKNNWeights m) (i : Fin m) :
    θ.readoutWeights i ∈ Set.Ioo 0 1 := by
  have : NeZero m := ⟨by omega⟩
  exact ⟨θ.readoutWeights_pos i, θ.readoutWeights_lt_one hm i⟩
/-- For `2 ≤ m`, no softmax readout weight can equal `1`. -/
theorem readoutWeights_ne_one {m : ℕ} (hm : 2 ≤ m) (θ : RKNNWeights m) (i : Fin m) :
    θ.readoutWeights i ≠ 1 := (θ.readoutWeights_lt_one hm i).ne
end RKNNWeights

/-- Explicit right inverse of `Finset.softmax` on the open probability simplex via `Real.log`. -/
theorem softmax_log_eq_self {m : ℕ} {w : Fin m → ℝ}
    (hw_pos : ∀ i : Fin m, 0 < w i) (hw_sum : ∑ i : Fin m, w i = 1) :
    (Finset.univ : Finset (Fin m)).softmax (fun i ↦ Real.log (w i)) = w := by
  ext i
  rw [Finset.softmax_apply, Real.exp_log (hw_pos i)]
  have hden : ∑ j : Fin m, Real.exp (Real.log (w j)) = 1 := by
    rw [Finset.sum_congr rfl fun j _ ↦ Real.exp_log (hw_pos j), hw_sum]
  rw [hden, div_one]

/-- Open-simplex surjectivity of `Finset.softmax` (`[NeZero m]`): `w` lies in the range of `softmax`
if and only if `∀ i, 0 < w i` and `∑ i, w i = 1`. -/
theorem mem_range_softmax_iff {m : ℕ} [NeZero m] {w : Fin m → ℝ} :
    (∃ z : Fin m → ℝ, (Finset.univ : Finset (Fin m)).softmax z = w) ↔
      (∀ i : Fin m, 0 < w i) ∧ ∑ i : Fin m, w i = 1 := by
  refine ⟨?_, fun ⟨hw_pos, hw_sum⟩ ↦ ⟨fun i ↦ Real.log (w i), softmax_log_eq_self hw_pos hw_sum⟩⟩
  rintro ⟨z, rfl⟩
  exact ⟨Finset.softmax_pos Finset.univ_nonempty z, Finset.sum_softmax Finset.univ_nonempty z⟩

/-- `w : Fin m → ℝ` (`[NeZero m]`) arises as `θ.readoutWeights` iff `∀ i, 0 < w i` and
`∑ i, w i = 1`. -/
theorem RKNNWeights.exists_readoutWeights_eq_iff {m : ℕ} [NeZero m] {w : Fin m → ℝ} :
    (∃ θ : RKNNWeights m, θ.readoutWeights = w) ↔
      (∀ i : Fin m, 0 < w i) ∧ ∑ i : Fin m, w i = 1 := by
  refine ⟨fun ⟨θ, hθ⟩ ↦ hθ ▸ ⟨θ.readoutWeights_pos, θ.sum_readoutWeights⟩, fun hw ↦ ?_⟩
  obtain ⟨z, hz⟩ := mem_range_softmax_iff.mpr hw; exact ⟨⟨0, z⟩, hz⟩

/-- Spike logit family `spikeLogits i₀ t j = if j = i₀ then t else 0` concentrating softmax mass on
stage `i₀` as `t → +∞`. -/
def spikeLogits {m : ℕ} (i₀ : Fin m) (t : ℝ) (j : Fin m) : ℝ := if j = i₀ then t else 0
lemma spikeLogits_def {m : ℕ} (i₀ : Fin m) (t : ℝ) :
    spikeLogits i₀ t = fun j ↦ if j = i₀ then t else 0 := by rfl
@[simp, grind =] lemma spikeLogits_apply {m : ℕ} (i₀ : Fin m) (t : ℝ) (j : Fin m) :
    spikeLogits i₀ t j = if j = i₀ then t else 0 := by rfl

/-- Exponential tail bound `softmax (spikeLogits i₀ t) j ≤ exp (-t)` for every `j ≠ i₀`. -/
theorem softmax_spikeLogits_le_exp_neg {m : ℕ} (i₀ : Fin m) (t : ℝ) {j : Fin m} (hj : j ≠ i₀) :
    (Finset.univ : Finset (Fin m)).softmax (spikeLogits i₀ t) j ≤ Real.exp (-t) := by
  rw [Finset.softmax_apply, spikeLogits_apply, ite_eq_right hj, Real.exp_zero, Real.exp_neg,
    one_div]
  have hsingle := Finset.single_le_sum (fun k _ ↦ Real.exp_nonneg (spikeLogits i₀ t k))
    (Finset.mem_univ i₀)
  exact inv_anti₀ (Real.exp_pos t) (by simpa [spikeLogits_apply] using hsingle)

/-- Exponential lower bound `1 - (m - 1) * exp (-t) ≤ softmax (spikeLogits i₀ t) i₀`. -/
theorem one_sub_mul_exp_neg_le_softmax_spikeLogits {m : ℕ} (i₀ : Fin m) (t : ℝ) :
    1 - ((m - 1 : ℕ) : ℝ) * Real.exp (-t) ≤
      (Finset.univ : Finset (Fin m)).softmax (spikeLogits i₀ t) i₀ := by
  have hsum := Finset.sum_softmax ⟨i₀, Finset.mem_univ i₀⟩ (spikeLogits i₀ t)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at hsum
  have herase_le : ∑ j ∈ Finset.univ.erase i₀,
      (Finset.univ : Finset (Fin m)).softmax (spikeLogits i₀ t) j ≤
        ((m - 1 : ℕ) : ℝ) * Real.exp (-t) := by
    calc ∑ j ∈ Finset.univ.erase i₀, (Finset.univ : Finset (Fin m)).softmax (spikeLogits i₀ t) j
        ≤ ∑ _ ∈ Finset.univ.erase i₀, Real.exp (-t) :=
          Finset.sum_le_sum fun j hj ↦
            softmax_spikeLogits_le_exp_neg i₀ t (Finset.ne_of_mem_erase hj)
      _ = ((m - 1 : ℕ) : ℝ) * Real.exp (-t) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- Rapid decay to `0` at off-spike coordinates: `softmax (spikeLogits i₀ t) j → 0` as `t → +∞` for
`j ≠ i₀`. -/
theorem tendsto_softmax_spikeLogits_of_ne {m : ℕ} (i₀ : Fin m) {j : Fin m} (hj : j ≠ i₀) :
    Tendsto (fun t : ℝ ↦ (Finset.univ : Finset (Fin m)).softmax (spikeLogits i₀ t) j)
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    (fun t ↦ Finset.univ.softmax_nonneg (spikeLogits i₀ t) j)
    (fun t ↦ softmax_spikeLogits_le_exp_neg i₀ t hj)

/-- Rapid concentration to `1` at the target stage: `softmax (spikeLogits i₀ t) i₀ → 1` as
`t → +∞`. -/
theorem tendsto_softmax_spikeLogits_self {m : ℕ} (i₀ : Fin m) :
    Tendsto (fun t : ℝ ↦ (Finset.univ : Finset (Fin m)).softmax (spikeLogits i₀ t) i₀)
      atTop (𝓝 1) := by
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hlow : Tendsto (fun t : ℝ ↦ 1 - ((m - 1 : ℕ) : ℝ) * Real.exp (-t)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hexp0.const_mul ((m - 1 : ℕ) : ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (one_sub_mul_exp_neg_le_softmax_spikeLogits i₀)
    (fun t ↦ Finset.univ.softmax_le_one (spikeLogits i₀ t) (Finset.mem_univ i₀))

end SoftmaxSimplex

/-! ### Linear Layers, Induced Butcher Tableau, and Classical RK Inference Equivalence -/

section LayersAndButcherTableau

private lemma sum_subtype_lt_eq_sum_dite {m : ℕ} {M : Type*} [AddCommMonoid M] (i : Fin m)
    (g : {j : Fin m // j < i} → M) :
    (∑ j : {j : Fin m // j < i}, g j) =
      ∑ j : Fin m, if hji : j < i then g ⟨j, hji⟩ else 0 := by
  have hbij : (∑ j : {j : Fin m // j < i}, g j) =
      ∑ j ∈ Finset.univ.filter (· < i), (if hji : j < i then g ⟨j, hji⟩ else 0) :=
    Finset.sum_bij (fun j _ ↦ j.1)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j.1, j.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ ↦ by simp [j.2])
  rw [hbij]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj_not ↦ ?_
  have hnot : ¬ (j < i) := fun hji ↦ hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩)
  simp [hnot]

namespace RKNNWeights
variable {m : ℕ}

section ModuleLayers
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Stage submodel linear combination `N_i(y_n, k; θ_i) = y_n + ∑_{j < i} θ_{i, j} • k_j`. -/
def submodelLayer (θ : RKNNWeights m) (i : Fin m) (y_n : E) (k : Fin m → E) : E :=
  y_n + ∑ j : {j : Fin m // j < i}, θ.stageCoeff i j • k j.1
lemma submodelLayer_def (θ : RKNNWeights m) (i : Fin m) :
    θ.submodelLayer (E := E) i =
      fun y_n k ↦ y_n + ∑ j : {j : Fin m // j < i}, θ.stageCoeff i j • k j.1 := by rfl
@[simp, grind =] lemma submodelLayer_apply (θ : RKNNWeights m) (i : Fin m) (y_n : E)
    (k : Fin m → E) :
    θ.submodelLayer i y_n k = y_n + ∑ j : {j : Fin m // j < i}, θ.stageCoeff i j • k j.1 := by rfl
/-- At stage `0` (`[NeZero m]`), `submodelLayer` reduces to `y_n`. -/
theorem submodelLayer_zero [NeZero m] (θ : RKNNWeights m) (y_n : E) (k : Fin m → E) :
    θ.submodelLayer 0 y_n k = y_n := by
  have hempty : IsEmpty {j : Fin m // j < (0 : Fin m)} := ⟨fun j ↦ Fin.not_lt_zero j.1 j.2⟩
  rw [submodelLayer_apply, Fintype.sum_empty, add_zero]

/-- Bundled `ℝ`-linear map `(y_n, k) ↦ θ.submodelLayer i y_n k` on `E × (Fin m → E)`. -/
def submodelLinearMap (θ : RKNNWeights m) (i : Fin m) : (E × (Fin m → E)) →ₗ[ℝ] E where
  toFun p := θ.submodelLayer i p.1 p.2
  map_add' p q := by
    simp only [submodelLayer_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add,
      Finset.sum_add_distrib]
    exact add_add_add_comm _ _ _ _
  map_smul' c p := by
    simp only [submodelLayer_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply,
      smul_add, Finset.smul_sum]
    exact congrArg (c • p.1 + ·) (Finset.sum_congr rfl fun j _ ↦ smul_comm _ c _)
@[simp, grind =] lemma submodelLinearMap_apply (θ : RKNNWeights m) (i : Fin m)
    (p : E × (Fin m → E)) : θ.submodelLinearMap i p = θ.submodelLayer i p.1 p.2 := by rfl

/-- Final combination layer `N_c(y_n, k; θ_c) = y_n + ∑_{i = 1}^m θ_{ci} • k_i`. -/
noncomputable def combinedLayer (θ : RKNNWeights m) (y_n : E) (k : Fin m → E) : E :=
  y_n + ∑ i : Fin m, θ.readoutWeights i • k i
lemma combinedLayer_def (θ : RKNNWeights m) :
    θ.combinedLayer (E := E) = fun y_n k ↦ y_n + ∑ i : Fin m, θ.readoutWeights i • k i := by rfl
@[simp, grind =] lemma combinedLayer_apply (θ : RKNNWeights m) (y_n : E) (k : Fin m → E) :
    θ.combinedLayer y_n k = y_n + ∑ i : Fin m, θ.readoutWeights i • k i := by rfl

/-- Bundled `ℝ`-linear map `(y_n, k) ↦ θ.combinedLayer p.1 p.2` on `E × (Fin m → E)`. -/
noncomputable def combinedLinearMap (θ : RKNNWeights m) : (E × (Fin m → E)) →ₗ[ℝ] E where
  toFun p := θ.combinedLayer p.1 p.2
  map_add' p q := by
    simp only [combinedLayer_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add,
      Finset.sum_add_distrib]
    exact add_add_add_comm _ _ _ _
  map_smul' c p := by
    simp only [combinedLayer_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply,
      smul_add, Finset.smul_sum]
    exact congrArg (c • p.1 + ·) (Finset.sum_congr rfl fun i _ ↦ smul_comm _ c _)
@[simp, grind =] lemma combinedLinearMap_apply (θ : RKNNWeights m) (p : E × (Fin m → E)) :
    θ.combinedLinearMap p = θ.combinedLayer p.1 p.2 := by rfl

end ModuleLayers

/-- Canonical `m`-stage explicit Runge–Kutta `ButcherTableau` induced by `θ : RKNNWeights m`. -/
noncomputable def toButcherTableau (θ : RKNNWeights m) : ButcherTableau m where
  matrix := Matrix.of fun i j ↦ if hji : j < i then θ.stageCoeff i ⟨j, hji⟩ else 0
  weights := θ.readoutWeights
  nodes i := ∑ j : Fin m, if hji : j < i then θ.stageCoeff i ⟨j, hji⟩ else 0
lemma toButcherTableau_def (θ : RKNNWeights m) :
    θ.toButcherTableau =
      { matrix := Matrix.of fun i j ↦ if hji : j < i then θ.stageCoeff i ⟨j, hji⟩ else 0
        weights := θ.readoutWeights
        nodes := fun i ↦ ∑ j : Fin m, if hji : j < i then θ.stageCoeff i ⟨j, hji⟩ else 0 } := by rfl
@[simp, grind =] lemma toButcherTableau_matrix_apply (θ : RKNNWeights m) (i j : Fin m) :
    θ.toButcherTableau.matrix i j = if hji : j < i then θ.stageCoeff i ⟨j, hji⟩ else 0 := by rfl
lemma toButcherTableau_weights (θ : RKNNWeights m) :
    θ.toButcherTableau.weights = θ.readoutWeights := by rfl
@[simp, grind =] lemma toButcherTableau_weights_apply (θ : RKNNWeights m) (i : Fin m) :
    θ.toButcherTableau.weights i = (Finset.univ : Finset (Fin m)).softmax θ.logits i := by rfl
@[simp, grind =] lemma toButcherTableau_nodes_apply (θ : RKNNWeights m) (i : Fin m) :
    θ.toButcherTableau.nodes i =
      ∑ j : Fin m, if hji : j < i then θ.stageCoeff i ⟨j, hji⟩ else 0 := by rfl
/-- Node vector `c_i` of `θ.toButcherTableau` expressed as a sum over `{j : Fin m // j < i}`. -/
theorem toButcherTableau_nodes_eq_sum_subtype (θ : RKNNWeights m) (i : Fin m) :
    θ.toButcherTableau.nodes i = ∑ j : {j : Fin m // j < i}, θ.stageCoeff i j :=
  (sum_subtype_lt_eq_sum_dite i (θ.stageCoeff i)).symm
/-- Every `ButcherTableau` induced by `RKNNWeights m` is strictly lower-triangular
(`IsExplicit`). -/
theorem toButcherTableau_isExplicit (θ : RKNNWeights m) : θ.toButcherTableau.IsExplicit := by
  rw [ButcherTableau.isExplicit_iff]; intro i j hij; simp [not_lt_of_ge hij]
/-- Every `ButcherTableau` induced by `RKNNWeights m` is node-consistent (`c_i = ∑_j a_{i, j}`). -/
theorem toButcherTableau_isNodeConsistent (θ : RKNNWeights m) :
    θ.toButcherTableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]; intro _; rfl
/-- For `[NeZero m]`, `θ.toButcherTableau` satisfies `IsOrderOne` (`∑_i b_i = 1`). -/
theorem toButcherTableau_isOrderOne [NeZero m] (θ : RKNNWeights m) :
    θ.toButcherTableau.IsOrderOne :=
  ButcherTableau.isOrderOne_iff.mpr (Finset.sum_softmax Finset.univ_nonempty θ.logits)

section InferenceEquivalence
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Scaled Runge–Kutta stage increments `k_i = h • f(ξ_i)` of `θ : RKNNWeights m`. -/
noncomputable def stageIncrements (θ : RKNNWeights m) (f : E → E) (h : ℝ) (y_n : E)
    (i : Fin m) : E :=
  h • f (θ.toButcherTableau.explicitStages f h y_n i)
lemma stageIncrements_def (θ : RKNNWeights m) (f : E → E) (h : ℝ) (y_n : E) :
    θ.stageIncrements f h y_n =
      fun i ↦ h • f (θ.toButcherTableau.explicitStages f h y_n i) := by rfl
@[simp, grind =] lemma stageIncrements_apply (θ : RKNNWeights m) (f : E → E) (h : ℝ) (y_n : E)
    (i : Fin m) :
    θ.stageIncrements f h y_n i = h • f (θ.toButcherTableau.explicitStages f h y_n i) := by rfl

/-- One-step RK-NN integrator `ŷ_{n + 1} = θ.toButcherTableau.explicitStep f h y_n`. -/
noncomputable def step (θ : RKNNWeights m) (f : E → E) (h : ℝ) (y_n : E) : E :=
  θ.toButcherTableau.explicitStep f h y_n
lemma step_def (θ : RKNNWeights m) (f : E → E) (h : ℝ) :
    θ.step f h = θ.toButcherTableau.explicitStep f h := by rfl
@[grind =] lemma step_apply (θ : RKNNWeights m) (f : E → E) (h : ℝ) (y_n : E) :
    θ.step f h y_n = θ.toButcherTableau.explicitStep f h y_n := by rfl
@[simp, grind =] lemma step_zero_step (θ : RKNNWeights m) (f : E → E) (y_n : E) :
    θ.step f 0 y_n = y_n := θ.toButcherTableau.explicitStep_zero_step f y_n

/-- First stage increment identity `k_0 = h • f(y_n)` for `[NeZero m]`. -/
theorem stageIncrements_zero [NeZero m] (θ : RKNNWeights m) (f : E → E) (h : ℝ) (y_n : E) :
    θ.stageIncrements f h y_n 0 = h • f y_n := by
  rw [stageIncrements_apply, θ.toButcherTableau.explicitStages_zero]

/-- Each explicit Runge–Kutta internal stage `ξ_i` of `θ.toButcherTableau` equals
`θ.submodelLayer i y_n (θ.stageIncrements f h y_n)`. -/
theorem explicitStages_toButcherTableau_eq_submodelLayer (θ : RKNNWeights m) (f : E → E) (h : ℝ)
    (y_n : E) (i : Fin m) :
    θ.toButcherTableau.explicitStages f h y_n i =
      θ.submodelLayer i y_n (θ.stageIncrements f h y_n) := by
  rw [θ.toButcherTableau.explicitStages_apply, submodelLayer_apply, Finset.smul_sum,
    sum_subtype_lt_eq_sum_dite]
  refine congrArg (y_n + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  by_cases hji : j < i
  · have hj_val : j.1 < i.1 := hji
    simp only [hj_val, hji, ↓reduceIte, ↓reduceDIte, toButcherTableau_matrix_apply,
      stageIncrements_apply]
    exact smul_comm h (θ.stageCoeff i ⟨j, hji⟩) _
  · have hj_val : ¬ (j.1 < i.1) := hji
    simp [hj_val, hji]

/-- Skip-connected stage recursion `k_i = h • f(N_i(y_n, k; θ_i))` for `stageIncrements`. -/
theorem stageIncrements_eq_smul_submodelLayer (θ : RKNNWeights m) (f : E → E) (h : ℝ) (y_n : E)
    (i : Fin m) :
    θ.stageIncrements f h y_n i =
      h • f (θ.submodelLayer i y_n (θ.stageIncrements f h y_n)) := by
  rw [stageIncrements_apply, explicitStages_toButcherTableau_eq_submodelLayer]

/-- Inference equivalence between `θ.step f h y_n` and
`θ.combinedLayer y_n (θ.stageIncrements f h y_n)`. -/
theorem step_eq_combinedLayer (θ : RKNNWeights m) (f : E → E) (h : ℝ) (y_n : E) :
    θ.step f h y_n = θ.combinedLayer y_n (θ.stageIncrements f h y_n) := by
  rw [step_apply, θ.toButcherTableau.explicitStep_eq_add_smul, combinedLayer_apply,
    Finset.smul_sum]
  refine congrArg (y_n + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [toButcherTableau_weights_apply, readoutWeights_apply, stageIncrements_apply, smul_comm]

/-- Multi-step rollout equivalence `(θ.step f h)^[n] y₀ = explicitRollout f (fun _ ↦ h) y₀ n`. -/
theorem step_iterate_eq_explicitRollout (θ : RKNNWeights m) (f : E → E) (h : ℝ) (y₀ : E) (n : ℕ) :
    (θ.step f h)^[n] y₀ = θ.toButcherTableau.explicitRollout f (fun _ ↦ h) y₀ n :=
  (θ.toButcherTableau.explicitRollout_const_step f h y₀ n).symm

end InferenceEquivalence
end RKNNWeights

/-- Exact characterization of `m`-stage `ButcherTableau`s (`[NeZero m]`) realizable by
`RKNNWeights m`: `T` lies in `Set.range RKNNWeights.toButcherTableau` iff `T` is explicit,
node-consistent, has strictly positive weights `0 < T.weights i`, and satisfies `T.IsOrderOne`. -/
theorem exists_rknnWeights_with_tableau_iff {m : ℕ} [NeZero m] (T : ButcherTableau m) :
    (∃ θ : RKNNWeights m, θ.toButcherTableau = T) ↔
      T.IsExplicit ∧ T.IsNodeConsistent ∧ (∀ i : Fin m, 0 < T.weights i) ∧ T.IsOrderOne := by
  refine ⟨?_, fun ⟨hexp, hnc, hw_pos, hord1⟩ ↦ ?_⟩
  · rintro ⟨θ, rfl⟩
    exact ⟨θ.toButcherTableau_isExplicit, θ.toButcherTableau_isNodeConsistent,
      fun i ↦ θ.readoutWeights_pos i, θ.toButcherTableau_isOrderOne⟩
  · let θ : RKNNWeights m := ⟨fun i j ↦ T.matrix i j.1, fun i ↦ Real.log (T.weights i)⟩
    have hmat : ∀ i j : Fin m, θ.toButcherTableau.matrix i j = T.matrix i j := fun i j ↦ by
      rw [RKNNWeights.toButcherTableau_matrix_apply]
      by_cases hji : j < i
      · simp [hji, θ]
      · simp only [hji, ↓reduceDIte]; exact (T.isExplicit_iff.mp hexp i j (le_of_not_gt hji)).symm
    have hw : θ.toButcherTableau.weights = T.weights :=
      softmax_log_eq_self hw_pos (T.isOrderOne_iff.mp hord1)
    refine ⟨θ, ?_⟩
    ext i j
    · exact hmat i j
    · exact congrFun hw i
    · rw [RKNNWeights.toButcherTableau_nodes_apply, T.isNodeConsistent_iff.mp hnc i]
      exact Finset.sum_congr rfl fun k _ ↦ hmat i k

/-- Kutta's classical 3-stage third-order explicit tableau `kuttaRK3Tableau` lies in the exact
image of `RKNNWeights.toButcherTableau`. -/
theorem exists_rknnWeights_kuttaRK3Tableau :
    ∃ θ : RKNNWeights 3, θ.toButcherTableau = kuttaRK3Tableau := by
  rw [exists_rknnWeights_with_tableau_iff]
  refine ⟨kuttaRK3Tableau_isExplicit, kuttaRK3Tableau_isNodeConsistent, fun i ↦ ?_,
    kuttaRK3Tableau_isOrderThree.1.1⟩
  fin_cases i <;> simp [kuttaRK3Tableau_weights_apply]

/-- Separation witness at `m = 2`: `heunTableau` lies in `Set.range RKNNWeights.toButcherTableau`,
whereas the classical 2-stage explicit midpoint tableau (`weights = (0, 1)`) does not. -/
theorem exists_explicit_orderTwo_not_in_rknn_range :
    (∃ θ : RKNNWeights 2, θ.toButcherTableau = heunTableau) ∧
      ∃ T : ButcherTableau 2, T.IsExplicit ∧ T.IsNodeConsistent ∧ T.IsOrderTwo ∧
        ¬ ∃ θ : RKNNWeights 2, θ.toButcherTableau = T := by
  refine ⟨?_, ?_⟩
  · rw [exists_rknnWeights_with_tableau_iff]
    refine ⟨heunTableau_isExplicit, heunTableau_isNodeConsistent, fun i ↦ ?_,
      heunTableau_isOrderOne⟩
    fin_cases i <;> simp
  · let Tmid : ButcherTableau 2 :=
      { matrix := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then (1 / 2 : ℝ) else 0
        weights := fun i ↦ if i = 0 then 0 else 1
        nodes := fun i ↦ if i = 0 then 0 else 1 / 2 }
    refine ⟨Tmid, ?_, ?_, ?_, ?_⟩
    · rw [ButcherTableau.isExplicit_iff]; intro i j hij
      fin_cases i <;> fin_cases j <;> simp [Tmid] at hij ⊢
    · rw [ButcherTableau.isNodeConsistent_iff]; intro i; fin_cases i <;> simp [Tmid]
    · rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
      simp [Tmid, Fin.sum_univ_two]
    · rw [exists_rknnWeights_with_tableau_iff]
      rintro ⟨_, _, hw_pos, _⟩; have h0 := hw_pos 0; simp [Tmid] at h0

end LayersAndButcherTableau

end Papers.arxiv_2105_01303
