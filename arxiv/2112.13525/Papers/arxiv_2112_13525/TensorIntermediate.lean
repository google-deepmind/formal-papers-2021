module

public import PaperLib.Algebra.Virasoro.IntermediateSeries
public import Papers.arxiv_2112_13525.VermaModule
public import Mathlib.Algebra.Lie.TensorProduct

/-!
# Evaluation Modules and Tensor Products of Highest Weight and Intermediate Modules

Constructs the evaluation Lie algebra homomorphism `evalLieHom ψ : LoopVirasoro B →ₗ⁅ℂ⁆ Virasoro ℂ`
for any `ℂ`-algebra homomorphism `ψ : B →ₐ[ℂ] ℂ`, pulls back the Virasoro intermediate series
modules `V_{α, β}` and their canonical irreducible subquotients `V'_{α, β}` along `evalLieHom ψ` to
obtain `LoopIntermediate B α β ψ` (`V_{α,β,ψ}`) and `LoopIrreducibleIntermediate B α β ψ`
(`V'_{α,β,ψ}`), records the Virasoro intermediate-series classification and duality properties, and
defines the tensor product module `TensorIrreducibleModule B φ α β ψ` (`V^φ_{α,β,ψ}`) together
with its weight-space decomposition, finite-sum weight-vector expansion, and shift/duality
equivalences.

## Main declarations

* `Papers.arxiv_2112_13525.evalLieHom`: evaluation Lie homomorphism `b ⊗ₜ x ↦ ψ b • x`.
* `Papers.arxiv_2112_13525.intermediateShiftEquiv`,
  `Papers.arxiv_2112_13525.intermediate_isIrreducible_iff`,
  `Papers.arxiv_2112_13525.intermediate_zeroLine`,
  `Papers.arxiv_2112_13525.intermediate_codimOneSubmodule`,
  `Papers.arxiv_2112_13525.irreducibleIntermediateZeroEquivOne`: Virasoro intermediate series
  preliminaries (Lemma 2.1).
* `Papers.arxiv_2112_13525.LoopIntermediate`,
  `Papers.arxiv_2112_13525.LoopIrreducibleIntermediate`,
  `Papers.arxiv_2112_13525.loopV`, `Papers.arxiv_2112_13525.lie_d_loopV`,
  `Papers.arxiv_2112_13525.lie_d_loopV_of_ne_one`,
  `Papers.arxiv_2112_13525.lie_d_zero_loopV`, `Papers.arxiv_2112_13525.lie_c_loopV`,
  `Papers.arxiv_2112_13525.isIrreducible_loopIrreducibleIntermediate`,
  `Papers.arxiv_2112_13525.loopIrreducibleShiftEquiv`,
  `Papers.arxiv_2112_13525.loopIrreducibleZeroEquivOne`: evaluation intermediate modules.
* `Papers.arxiv_2112_13525.TensorIrreducibleModule`,
  `Papers.arxiv_2112_13525.isWeightModule_tensorIrreducibleModule`,
  `Papers.arxiv_2112_13525.weightSpace_tensorIrreducibleModule_eq_iSup`,
  `Papers.arxiv_2112_13525.exists_sum_tmul_loopV_of_mem_weightSpace`,
  `Papers.arxiv_2112_13525.not_finite_weightSpace_tensorIrreducibleModule`,
  `Papers.arxiv_2112_13525.finrank_irreducibleHighestWeight_zero`,
  `Papers.arxiv_2112_13525.finite_weightSpace_tensorIrreducibleModule_zero`,
  `Papers.arxiv_2112_13525.tensorShiftEquiv`,
  `Papers.arxiv_2112_13525.tensorZeroEquivOne`: tensor product `V^φ_{α,β,ψ}` and weight spaces.

## Source correspondence

In `main.tex` (`arXiv:2112.13525`, Section 2):
* Section 2(3), Lemma 2.1: `intermediateShiftEquiv`,
  `intermediate_isIrreducible_iff`, `intermediate_zeroLine`, `intermediate_codimOneSubmodule`,
  `irreducibleIntermediateZeroEquivOne`.
* Section 2(4): `evalLieHom`, `LoopIntermediate`, `LoopIrreducibleIntermediate`, `loopV`,
  `lie_d_loopV`, `lie_c_loopV`, `isIrreducible_loopIrreducibleIntermediate`.
* Section 2(5): `TensorIrreducibleModule`, `isWeightModule_tensorIrreducibleModule`,
  `weightSpace_tensorIrreducibleModule_eq_iSup`, `exists_sum_tmul_loopV_of_mem_weightSpace`,
  `not_finite_weightSpace_tensorIrreducibleModule`, `tensorShiftEquiv`, `tensorZeroEquivOne`.

## Formalization Notes

See `README.md#formalization-notes`:
* Lemma 2.1, item 2 (line 115): `intermediate_isIrreducible_iff` proves the sharp criterion
  `(∀ m : ℤ, α ≠ m) ∨ (β ≠ 0 ∧ β ≠ 1)` (`α ∉ ℤ` or `β ∉ {0, 1}`), rather than the paper's
  literal conjunction `"and"`.
* Section 2(5) (line 152) and Remark 4.1 (lines 350–352): every weight space of
  $V^\phi_{\alpha, \beta, \psi}$ is infinite-dimensional whenever $\phi \neq 0$
  (`not_finite_weightSpace_tensorIrreducibleModule`), whereas at $\phi = 0$, $V(0)$ is
  1-dimensional (`finrank_irreducibleHighestWeight_zero`) and every weight space of
  $V^0_{\alpha, \beta, \psi}$ has dimension at most $1$
  (`finite_weightSpace_tensorIrreducibleModule_zero`).
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2112_13525

open LieAlgebra

/-! ### 1. Lemma 2.1: Virasoro Intermediate Series Preliminaries -/

section Lemma21

/-- Shift isomorphism `V_{α, β} ≃ V_{α + m, β}` for `LieAlgebra.Virasoro ℂ`. -/
noncomputable def intermediateShiftEquiv (α β : ℂ) (m : ℤ) :
    Virasoro.IntermediateSeries ℂ α β ≃ₗ⁅ℂ,Virasoro ℂ⁆
      Virasoro.IntermediateSeries ℂ (α + m) β :=
  Virasoro.IntermediateSeries.shiftEquiv α β m

/-- Shift isomorphism on standard basis vectors: `v_k ↦ v_{k - m}`. -/
@[simp] theorem intermediateShiftEquiv_v (α β : ℂ) (m k : ℤ) :
    intermediateShiftEquiv α β m (Virasoro.IntermediateSeries.v ℂ α β k) =
      Virasoro.IntermediateSeries.v ℂ (α + m) β (k - m) :=
  Virasoro.IntermediateSeries.shiftEquiv_v α β m k

/-- Sharp irreducibility criterion for `V_{α, β}`: irreducible iff `α ∉ ℤ` or `β ∉ {0, 1}`. -/
theorem intermediate_isIrreducible_iff (α β : ℂ) :
    LieModule.IsIrreducible ℂ (Virasoro ℂ) (Virasoro.IntermediateSeries ℂ α β) ↔
      (∀ m : ℤ, α ≠ (m : ℂ)) ∨ (β ≠ 0 ∧ β ≠ 1) :=
  Virasoro.IntermediateSeries.isIrreducible_iff α β

/-- Unique nontrivial proper submodule `ℂ v_0` of `V_{0, 0}` and irreducibility of
`V_{0, 0}/ℂ v_0`. -/
theorem intermediate_zeroLine :
    (Virasoro.IntermediateSeries.zeroLine ℂ ≠ ⊥ ∧
      Virasoro.IntermediateSeries.zeroLine ℂ ≠ ⊤) ∧
      (∀ N : LieSubmodule ℂ (Virasoro ℂ) (Virasoro.IntermediateSeries ℂ 0 0),
        N ≠ ⊥ → N ≠ ⊤ → N = Virasoro.IntermediateSeries.zeroLine ℂ) ∧
      LieModule.IsIrreducible ℂ (Virasoro ℂ)
        (Virasoro.IntermediateSeries ℂ 0 0 ⧸ Virasoro.IntermediateSeries.zeroLine ℂ) :=
  ⟨⟨Virasoro.IntermediateSeries.zeroLine_ne_bot (K := ℂ),
      Virasoro.IntermediateSeries.zeroLine_ne_top (K := ℂ)⟩,
    fun _ hbot htop ↦ Virasoro.IntermediateSeries.eq_zeroLine_of_ne_bot_of_ne_top hbot htop,
    Virasoro.IntermediateSeries.isIrreducible_quotient_zeroLine⟩

/-- Unique nonzero proper submodule `⨁_{i ≠ 0} ℂ v_i` of `V_{0, 1}` and its irreducibility. -/
theorem intermediate_codimOneSubmodule :
    (Virasoro.IntermediateSeries.codimOneSubmodule ℂ ≠ ⊥ ∧
      Virasoro.IntermediateSeries.codimOneSubmodule ℂ ≠ ⊤) ∧
      (∀ N : LieSubmodule ℂ (Virasoro ℂ) (Virasoro.IntermediateSeries ℂ 0 1),
        N ≠ ⊥ → N ≠ ⊤ → N = Virasoro.IntermediateSeries.codimOneSubmodule ℂ) ∧
      LieModule.IsIrreducible ℂ (Virasoro ℂ) (Virasoro.IntermediateSeries.codimOneSubmodule ℂ) :=
  ⟨⟨Virasoro.IntermediateSeries.codimOneSubmodule_ne_bot (K := ℂ),
      Virasoro.IntermediateSeries.codimOneSubmodule_ne_top (K := ℂ)⟩,
    fun _ hbot htop ↦
      Virasoro.IntermediateSeries.eq_codimOneSubmodule_of_ne_bot_of_ne_top hbot htop,
    Virasoro.IntermediateSeries.isIrreducible_codimOneSubmodule⟩

/-- Duality isomorphism `V'_{α, 0} ≃ V'_{α, 1}` for all `α : ℂ`. -/
noncomputable def irreducibleIntermediateZeroEquivOne (α : ℂ) :
    Virasoro.IrreducibleIntermediate ℂ α 0 ≃ₗ⁅ℂ,Virasoro ℂ⁆
      Virasoro.IrreducibleIntermediate ℂ α 1 :=
  Virasoro.IrreducibleIntermediate.zeroEquivOne α

/-- Duality map sends `v_k` to `(α + k) • v_k`. -/
@[simp] theorem irreducibleIntermediate_zeroEquivOne_v (α : ℂ) (k : ℤ) :
    irreducibleIntermediateZeroEquivOne α (Virasoro.IrreducibleIntermediate.v ℂ α 0 k) =
      (α + k) • Virasoro.IrreducibleIntermediate.v ℂ α 1 k :=
  Virasoro.IrreducibleIntermediate.zeroEquivOne_v α k

end Lemma21

/-! ### 2. Evaluation Homomorphism and Loop Intermediate Modules -/

section Evaluation

variable {B : Type*} [CommRing B] [Algebra ℂ B]

/-- The evaluation Lie algebra homomorphism `LoopVirasoro B →ₗ⁅ℂ⁆ Virasoro ℂ` induced by
`ψ : B →ₐ[ℂ] ℂ`, sending `b ⊗ₜ x ↦ ψ b • x`. -/
noncomputable def evalLieHom (ψ : B →ₐ[ℂ] ℂ) :
    LoopVirasoro B →ₗ⁅ℂ⁆ LieAlgebra.Virasoro ℂ where
  __ := (TensorProduct.lid ℂ (Virasoro ℂ)).toLinearMap.comp
    (LinearMap.rTensor (Virasoro ℂ) ψ.toLinearMap)
  map_lie' {x y} := by
    let f : LoopVirasoro B →ₗ[ℂ] Virasoro ℂ :=
      (TensorProduct.lid ℂ (Virasoro ℂ)).toLinearMap.comp
        (LinearMap.rTensor (Virasoro ℂ) ψ.toLinearMap)
    change f ⁅x, y⁆ = ⁅f x, f y⁆
    refine x.inductionOn ?_ ?_
    · intro b₁ v₁
      refine y.inductionOn ?_ ?_
      · intro b₂ v₂
        simp only [f, LinearMap.comp_apply, LieAlgebra.ExtendScalars.bracket_tmul,
          LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, LinearEquiv.coe_coe,
          TensorProduct.lid_tmul, map_mul, smul_lie, lie_smul, mul_smul]
        exact smul_comm (ψ b₁) (ψ b₂) ⁅v₁, v₂⁆
      · intro y₁ y₂ hy₁ hy₂
        rw [lie_add, map_add, map_add, lie_add, hy₁, hy₂]
    · intro x₁ x₂ hx₁ hx₂
      rw [add_lie, map_add, map_add, add_lie, hx₁, hx₂]

@[simp, grind =] theorem evalLieHom_tmul (ψ : B →ₐ[ℂ] ℂ) (b : B) (v : Virasoro ℂ) :
    evalLieHom ψ (b ⊗ₜ[ℂ] v) = ψ b • v := by rfl

@[simp, grind =] theorem evalLieHom_d (ψ : B →ₐ[ℂ] ℂ) (n : ℤ) (b : B) :
    evalLieHom ψ (d n b) = ψ b • Virasoro.d ℂ n := by
  rw [d_def, evalLieHom_tmul]

@[simp, grind =] theorem evalLieHom_c (ψ : B →ₐ[ℂ] ℂ) (b : B) :
    evalLieHom ψ (c b) = ψ b • Virasoro.c ℂ := by
  rw [c_def, evalLieHom_tmul]

@[simp, grind =] theorem evalLieHom_d₁ (ψ : B →ₐ[ℂ] ℂ) (n : ℤ) :
    evalLieHom ψ (d₁ B n) = Virasoro.d ℂ n := by
  rw [d₁_def, evalLieHom_d, map_one, one_smul]

@[simp, grind =] theorem evalLieHom_c₁ (ψ : B →ₐ[ℂ] ℂ) :
    evalLieHom ψ (c₁ B) = Virasoro.c ℂ := by
  rw [c₁_def, evalLieHom_c, map_one, one_smul]

variable (B) in
/-- Pullback `LoopVirasoro B`-module `V_{α, β, ψ}` of `Virasoro.IntermediateSeries ℂ α β`
along `evalLieHom ψ`. -/
structure LoopIntermediate (α β : ℂ) (ψ : B →ₐ[ℂ] ℂ) where
  /-- Underlying vector in `Virasoro.IntermediateSeries ℂ α β`. -/
  toVirasoro : Virasoro.IntermediateSeries ℂ α β

@[ext] theorem LoopIntermediate.ext {α β : ℂ} {ψ : B →ₐ[ℂ] ℂ}
    {x y : LoopIntermediate B α β ψ} (h : x.toVirasoro = y.toVirasoro) : x = y := by
  cases x; cases y; congr

noncomputable instance (α β : ℂ) (ψ : B →ₐ[ℂ] ℂ) :
    AddCommGroup (LoopIntermediate B α β ψ) where
  zero := ⟨0⟩
  add x y := ⟨x.toVirasoro + y.toVirasoro⟩
  neg x := ⟨-x.toVirasoro⟩
  sub x y := ⟨x.toVirasoro - y.toVirasoro⟩
  nsmul n x := ⟨n • x.toVirasoro⟩
  zsmul z x := ⟨z • x.toVirasoro⟩
  add_assoc _ _ _ := LoopIntermediate.ext (add_assoc _ _ _)
  zero_add _ := LoopIntermediate.ext (zero_add _)
  add_zero _ := LoopIntermediate.ext (add_zero _)
  nsmul_zero _ := LoopIntermediate.ext (zero_nsmul _)
  nsmul_succ _ _ := LoopIntermediate.ext (succ_nsmul _ _)
  zsmul_zero' _ := LoopIntermediate.ext (zero_zsmul _)
  zsmul_succ' _ _ := LoopIntermediate.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := LoopIntermediate.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := LoopIntermediate.ext (neg_add_cancel _)
  add_comm _ _ := LoopIntermediate.ext (add_comm _ _)
  sub_eq_add_neg _ _ := LoopIntermediate.ext (sub_eq_add_neg _ _)

noncomputable instance (α β : ℂ) (ψ : B →ₐ[ℂ] ℂ) :
    Module ℂ (LoopIntermediate B α β ψ) where
  smul r x := ⟨r • x.toVirasoro⟩
  one_smul _ := LoopIntermediate.ext (one_smul _ _)
  mul_smul _ _ _ := LoopIntermediate.ext (mul_smul _ _ _)
  smul_zero _ := LoopIntermediate.ext (smul_zero _)
  smul_add _ _ _ := LoopIntermediate.ext (smul_add _ _ _)
  add_smul _ _ _ := LoopIntermediate.ext (add_smul _ _ _)
  zero_smul _ := LoopIntermediate.ext (zero_smul ℂ _)

noncomputable instance (α β : ℂ) (ψ : B →ₐ[ℂ] ℂ) :
    LieRingModule (LoopVirasoro B) (LoopIntermediate B α β ψ) where
  bracket x m := ⟨⁅evalLieHom ψ x, m.toVirasoro⁆⟩
  add_lie _ _ _ := LoopIntermediate.ext (by rw [map_add, add_lie]; rfl)
  lie_add _ _ _ := LoopIntermediate.ext (lie_add _ _ _)
  leibniz_lie _ _ _ := LoopIntermediate.ext (by rw [LieHom.map_lie, leibniz_lie]; rfl)

noncomputable instance (α β : ℂ) (ψ : B →ₐ[ℂ] ℂ) :
    LieModule ℂ (LoopVirasoro B) (LoopIntermediate B α β ψ) where
  smul_lie c x m := LoopIntermediate.ext (by
    change ⁅evalLieHom ψ (c • x), m.toVirasoro⁆ = c • ⁅evalLieHom ψ x, m.toVirasoro⁆
    rw [map_smul, smul_lie])
  lie_smul _ _ _ := LoopIntermediate.ext (lie_smul _ _ _)

variable (B) in
/-- Pullback `LoopVirasoro B`-module `V'_{α, β, ψ}` of `Virasoro.IrreducibleIntermediate ℂ α β`
along `evalLieHom ψ`. -/
structure LoopIrreducibleIntermediate (α β : ℂ) (ψ : B →ₐ[ℂ] ℂ) where
  /-- Underlying vector in `Virasoro.IrreducibleIntermediate ℂ α β`. -/
  toVirasoro : Virasoro.IrreducibleIntermediate ℂ α β

@[ext] theorem LoopIrreducibleIntermediate.ext {α β : ℂ} {ψ : B →ₐ[ℂ] ℂ}
    {x y : LoopIrreducibleIntermediate B α β ψ} (h : x.toVirasoro = y.toVirasoro) : x = y := by
  cases x; cases y; congr

noncomputable instance (α β : ℂ) (ψ : B →ₐ[ℂ] ℂ) :
    AddCommGroup (LoopIrreducibleIntermediate B α β ψ) where
  zero := ⟨0⟩
  add x y := ⟨x.toVirasoro + y.toVirasoro⟩
  neg x := ⟨-x.toVirasoro⟩
  sub x y := ⟨x.toVirasoro - y.toVirasoro⟩
  nsmul n x := ⟨n • x.toVirasoro⟩
  zsmul z x := ⟨z • x.toVirasoro⟩
  add_assoc _ _ _ := LoopIrreducibleIntermediate.ext (add_assoc _ _ _)
  zero_add _ := LoopIrreducibleIntermediate.ext (zero_add _)
  add_zero _ := LoopIrreducibleIntermediate.ext (add_zero _)
  nsmul_zero _ := LoopIrreducibleIntermediate.ext (zero_nsmul _)
  nsmul_succ _ _ := LoopIrreducibleIntermediate.ext (succ_nsmul _ _)
  zsmul_zero' _ := LoopIrreducibleIntermediate.ext (zero_zsmul _)
  zsmul_succ' _ _ := LoopIrreducibleIntermediate.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := LoopIrreducibleIntermediate.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := LoopIrreducibleIntermediate.ext (neg_add_cancel _)
  add_comm _ _ := LoopIrreducibleIntermediate.ext (add_comm _ _)
  sub_eq_add_neg _ _ := LoopIrreducibleIntermediate.ext (sub_eq_add_neg _ _)

noncomputable instance (α β : ℂ) (ψ : B →ₐ[ℂ] ℂ) :
    Module ℂ (LoopIrreducibleIntermediate B α β ψ) where
  smul r x := ⟨r • x.toVirasoro⟩
  one_smul _ := LoopIrreducibleIntermediate.ext (one_smul _ _)
  mul_smul _ _ _ := LoopIrreducibleIntermediate.ext (mul_smul _ _ _)
  smul_zero _ := LoopIrreducibleIntermediate.ext (smul_zero _)
  smul_add _ _ _ := LoopIrreducibleIntermediate.ext (smul_add _ _ _)
  add_smul _ _ _ := LoopIrreducibleIntermediate.ext (add_smul _ _ _)
  zero_smul _ := LoopIrreducibleIntermediate.ext (zero_smul ℂ _)

noncomputable instance (α β : ℂ) (ψ : B →ₐ[ℂ] ℂ) :
    LieRingModule (LoopVirasoro B) (LoopIrreducibleIntermediate B α β ψ) where
  bracket x m := ⟨⁅evalLieHom ψ x, m.toVirasoro⁆⟩
  add_lie _ _ _ := LoopIrreducibleIntermediate.ext (by rw [map_add, add_lie]; rfl)
  lie_add _ _ _ := LoopIrreducibleIntermediate.ext (lie_add _ _ _)
  leibniz_lie _ _ _ :=
    LoopIrreducibleIntermediate.ext (by rw [LieHom.map_lie, leibniz_lie]; rfl)

noncomputable instance (α β : ℂ) (ψ : B →ₐ[ℂ] ℂ) :
    LieModule ℂ (LoopVirasoro B) (LoopIrreducibleIntermediate B α β ψ) where
  smul_lie c x m := LoopIrreducibleIntermediate.ext (by
    change ⁅evalLieHom ψ (c • x), m.toVirasoro⁆ = c • ⁅evalLieHom ψ x, m.toVirasoro⁆
    rw [map_smul, smul_lie])
  lie_smul _ _ _ := LoopIrreducibleIntermediate.ext (lie_smul _ _ _)

/-- Canonical `ℂ`-linear equivalence between `LoopIrreducibleIntermediate B α β ψ` and
`Virasoro.IrreducibleIntermediate ℂ α β` intertwining `evalLieHom ψ`. -/
noncomputable def loopIrreducibleToVirasoro (α β : ℂ) (ψ : B →ₐ[ℂ] ℂ) :
    LoopIrreducibleIntermediate B α β ψ ≃ₗ[ℂ] Virasoro.IrreducibleIntermediate ℂ α β where
  toFun := LoopIrreducibleIntermediate.toVirasoro
  invFun := LoopIrreducibleIntermediate.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem loopIrreducibleToVirasoro_lie (α β : ℂ) (ψ : B →ₐ[ℂ] ℂ)
    (x : LoopVirasoro B) (v : LoopIrreducibleIntermediate B α β ψ) :
    loopIrreducibleToVirasoro α β ψ ⁅x, v⁆ =
      ⁅evalLieHom ψ x, loopIrreducibleToVirasoro α β ψ v⁆ := by
  simp [loopIrreducibleToVirasoro]; rfl

variable (B) in
/-- Canonical generator / basis element `v_k` (`k ∈ ℤ`) of `LoopIrreducibleIntermediate B α β ψ`
(zero when `α + k = 0` and `β ∈ {0, 1}`). -/
noncomputable def loopV (α β : ℂ) (ψ : B →ₐ[ℂ] ℂ) (k : ℤ) :
    LoopIrreducibleIntermediate B α β ψ :=
  (loopIrreducibleToVirasoro α β ψ).symm (Virasoro.IrreducibleIntermediate.v ℂ α β k)

/-- Definitional formula relating `loopV` to `Virasoro.IrreducibleIntermediate.v`. -/
@[simp] theorem loopV_def (α β : ℂ) (ψ : B →ₐ[ℂ] ℂ) (k : ℤ) :
    loopIrreducibleToVirasoro α β ψ (loopV B α β ψ k) =
      Virasoro.IrreducibleIntermediate.v ℂ α β k := by
  simp [loopV]

/-- `loopV B α β ψ k ≠ 0` iff `¬(α + k = 0 ∧ (β = 0 ∨ β = 1))`. -/
theorem loopV_ne_zero_iff (α β : ℂ) (ψ : B →ₐ[ℂ] ℂ) (k : ℤ) :
    loopV B α β ψ k ≠ 0 ↔ ¬(α + k = 0 ∧ (β = 0 ∨ β = 1)) := by
  rw [← (loopIrreducibleToVirasoro α β ψ).map_ne_zero_iff, loopV_def]
  exact Virasoro.IrreducibleIntermediate.v_ne_zero_iff α β k

@[simp, grind =] theorem loopV_eq_zero_of_zero_zero (ψ : B →ₐ[ℂ] ℂ) :
    loopV B 0 0 ψ 0 = 0 := by
  apply (loopIrreducibleToVirasoro 0 0 ψ).injective
  rw [loopV_def, map_zero, Virasoro.IrreducibleIntermediate.v_eq_zero_of_zero_zero]

@[simp, grind =] theorem loopV_eq_zero_of_zero_one (ψ : B →ₐ[ℂ] ℂ) :
    loopV B 0 1 ψ 0 = 0 := by
  apply (loopIrreducibleToVirasoro 0 1 ψ).injective
  rw [loopV_def, map_zero, Virasoro.IrreducibleIntermediate.v_eq_zero_of_zero_one]

theorem loopV_ne_zero_of_ne_one {α β : ℂ} (ψ : B →ₐ[ℂ] ℂ) {k : ℤ}
    (hβ : β ≠ 1) (h : α + k ≠ 0 ∨ β ≠ 0) :
    loopV B α β ψ k ≠ 0 := by
  rw [loopV_ne_zero_iff]
  intro ⟨hk, h01⟩
  exact h01.elim (fun h0 ↦ h.elim (· hk) (· h0)) hβ

/-- Canonical `ℂ`-basis of `LoopIrreducibleIntermediate B α β ψ` indexed by
`{k : ℤ // ¬(α + k = 0 ∧ (β = 0 ∨ β = 1))}`, sending `k ↦ loopV B α β ψ k`. -/
noncomputable def loopBasis (α β : ℂ) (ψ : B →ₐ[ℂ] ℂ) :
    Module.Basis {k : ℤ // ¬(α + k = 0 ∧ (β = 0 ∨ β = 1))} ℂ
      (LoopIrreducibleIntermediate B α β ψ) :=
  (Virasoro.IrreducibleIntermediate.basis ℂ α β).map (loopIrreducibleToVirasoro α β ψ).symm

@[simp] theorem loopBasis_apply (α β : ℂ) (ψ : B →ₐ[ℂ] ℂ)
    (i : {k : ℤ // ¬(α + k = 0 ∧ (β = 0 ∨ β = 1))}) :
    loopBasis α β ψ i = loopV B α β ψ i.1 := by
  simp [loopBasis, loopV]

noncomputable instance (α β : ℂ) (ψ : B →ₐ[ℂ] ℂ) :
    Module.Free ℂ (LoopIrreducibleIntermediate B α β ψ) :=
  Module.Free.of_basis (loopBasis α β ψ)

instance (α β : ℂ) (ψ : B →ₐ[ℂ] ℂ) : Nontrivial (LoopIrreducibleIntermediate B α β ψ) :=
  (loopIrreducibleToVirasoro α β ψ).symm.injective.nontrivial

/-- Central elements `c b` annihilate `LoopIrreducibleIntermediate B α β ψ`. -/
@[simp, grind =] theorem lie_c_loopV (α β : ℂ) (ψ : B →ₐ[ℂ] ℂ) (b : B)
    (v : LoopIrreducibleIntermediate B α β ψ) : ⁅c b, v⁆ = 0 := by
  apply (loopIrreducibleToVirasoro α β ψ).injective
  rw [map_zero, loopIrreducibleToVirasoro_lie, evalLieHom_c, smul_lie,
    Virasoro.IrreducibleIntermediate.lie_c, smul_zero]

/-- Action of `d n b` on `loopV B α β ψ k` when `¬(β = 1 ∧ α + k = 0)`. -/
theorem lie_d_loopV {α β : ℂ} (ψ : B →ₐ[ℂ] ℂ) {n k : ℤ} (b : B)
    (hk : ¬(β = 1 ∧ α + k = 0)) :
    ⁅d n b, loopV B α β ψ k⁆ =
      (ψ b * (α + k + n * β)) • loopV B α β ψ (k + n) := by
  apply (loopIrreducibleToVirasoro α β ψ).injective
  rw [loopIrreducibleToVirasoro_lie, evalLieHom_d, loopV_def, smul_lie,
    Virasoro.IrreducibleIntermediate.lie_d_v hk, smul_smul, map_smul, loopV_def]

/-- Action of `d n b` on `loopV B α β ψ k` when `β ≠ 1`. -/
theorem lie_d_loopV_of_ne_one {α β : ℂ} (ψ : B →ₐ[ℂ] ℂ) (hβ : β ≠ 1) (n k : ℤ) (b : B) :
    ⁅d n b, loopV B α β ψ k⁆ =
      (ψ b * (α + k + n * β)) • loopV B α β ψ (k + n) :=
  lie_d_loopV ψ b fun h ↦ hβ h.1

/-- Unconditional action of `d 0 b` on `loopV B α β ψ k`. -/
theorem lie_d_zero_loopV (α β : ℂ) (ψ : B →ₐ[ℂ] ℂ) (k : ℤ) (b : B) :
    ⁅d 0 b, loopV B α β ψ k⁆ = (ψ b * (α + k)) • loopV B α β ψ k := by
  apply (loopIrreducibleToVirasoro α β ψ).injective
  rw [loopIrreducibleToVirasoro_lie, evalLieHom_d, loopV_def, smul_lie,
    Virasoro.IrreducibleIntermediate.lie_d_zero_v, smul_smul, map_smul, loopV_def]

/-- Unconditional action of `d₁ B 0` on `loopV B α β ψ k`. -/
theorem lie_d₁_zero_loopV (α β : ℂ) (ψ : B →ₐ[ℂ] ℂ) (k : ℤ) :
    ⁅d₁ B 0, loopV B α β ψ k⁆ = (α + k) • loopV B α β ψ k := by
  rw [d₁_def, lie_d_zero_loopV, map_one, one_mul]

/-- `loopV B α β ψ k` lies in the `(α + k)`-weight space of `LoopIrreducibleIntermediate`. -/
theorem loopV_mem_weightSpace (α β : ℂ) (ψ : B →ₐ[ℂ] ℂ) (k : ℤ) :
    loopV B α β ψ k ∈ weightSpace B (LoopIrreducibleIntermediate B α β ψ) (α + k) := by
  rw [mem_weightSpace_iff, lie_d₁_zero_loopV]

/-- Weight spaces of `LoopIrreducibleIntermediate B α β ψ` at `α + k` equal `ℂ · v_k`. -/
theorem weightSpace_loopIrreducibleIntermediate_eq (α β : ℂ) (ψ : B →ₐ[ℂ] ℂ) (k : ℤ) :
    weightSpace B (LoopIrreducibleIntermediate B α β ψ) (α + k) =
      Submodule.span ℂ {loopV B α β ψ k} := by
  ext v; rw [mem_weightSpace_iff, Submodule.mem_span_singleton]
  have hmem : (loopIrreducibleToVirasoro α β ψ v ∈
      (LieModule.toEnd ℂ (Virasoro ℂ) (Virasoro.IrreducibleIntermediate ℂ α β)
        (Virasoro.d ℂ 0)).eigenspace (α + k)) ↔
      ⁅d₁ B 0, v⁆ = (α + k) • v := by
    rw [Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply]
    refine ⟨fun h ↦ (loopIrreducibleToVirasoro α β ψ).injective ?_, fun h ↦ ?_⟩
    · rw [loopIrreducibleToVirasoro_lie, evalLieHom_d₁, map_smul]; exact h
    · rw [← evalLieHom_d₁ (B := B) ψ 0, ← loopIrreducibleToVirasoro_lie, h, map_smul]
  rw [← hmem, Virasoro.IrreducibleIntermediate.eigenspace_d_zero k, Submodule.mem_span_singleton]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r, (loopIrreducibleToVirasoro α β ψ).injective ?_⟩,
    fun ⟨r, hr⟩ ↦ ⟨r, ?_⟩⟩
  · rw [map_smul, loopV_def]; exact hr
  · rw [← hr, map_smul, loopV_def]

/-- Weight spaces of `LoopIrreducibleIntermediate B α β ψ` at scalars not of the form `α + k`
(`k : ℤ`) vanish. -/
theorem weightSpace_loopIrreducibleIntermediate_eq_bot_of_not_add_int {α β : ℂ} (ψ : B →ₐ[ℂ] ℂ)
    {μ : ℂ} (h : ∀ k : ℤ, μ ≠ α + k) :
    weightSpace B (LoopIrreducibleIntermediate B α β ψ) μ = ⊥ := by
  classical
  have hspan : ⨆ k : ℤ, weightSpace B (LoopIrreducibleIntermediate B α β ψ) (α + k) = ⊤ := by
    rw [eq_top_iff]; intro x _
    rw [← (loopBasis α β ψ).linearCombination_repr x, Finsupp.linearCombination_apply,
      Finsupp.sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    exact Submodule.mem_iSup_of_mem i.1
      (Submodule.smul_mem _ _ (by rw [loopBasis_apply]; exact loopV_mem_weightSpace α β ψ i.1))
  have hle : (⊤ : Submodule ℂ (LoopIrreducibleIntermediate B α β ψ)) ≤
      ⨆ ρ ≠ μ, weightSpace B (LoopIrreducibleIntermediate B α β ψ) ρ :=
    hspan.symm.le.trans <| iSup_le fun k ↦
      le_iSup₂ (f := fun ρ (_ : ρ ≠ μ) ↦ weightSpace B (LoopIrreducibleIntermediate B α β ψ) ρ)
        (α + k) (h k).symm
  exact eq_bot_iff.mpr <|
    le_trans (le_inf le_rfl (le_top.trans hle))
      (disjoint_iff.mp (iSupIndep_weightSpace B (LoopIrreducibleIntermediate B α β ψ) μ)).le

/-- `LoopIrreducibleIntermediate B α β ψ` is an irreducible `LoopVirasoro B`-module. -/
theorem isIrreducible_loopIrreducibleIntermediate (α β : ℂ) (ψ : B →ₐ[ℂ] ℂ) :
    LieModule.IsIrreducible ℂ (LoopVirasoro B) (LoopIrreducibleIntermediate B α β ψ) := by
  have hirr := Virasoro.IrreducibleIntermediate.isIrreducible (K := ℂ) α β
  refine ⟨fun N ↦ ?_⟩
  let Nv : LieSubmodule ℂ (Virasoro ℂ) (Virasoro.IrreducibleIntermediate ℂ α β) :=
    { toSubmodule := (N.toSubmodule).map (loopIrreducibleToVirasoro α β ψ).toLinearMap
      lie_mem := fun {x m} hm ↦ by
        obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hm
        have h : ⁅ofVirasoro B x, y⁆ ∈ N := N.lie_mem hy
        refine Submodule.mem_map.mpr ⟨⁅ofVirasoro B x, y⁆, h, ?_⟩
        change loopIrreducibleToVirasoro α β ψ ⁅ofVirasoro B x, y⁆ =
          ⁅x, loopIrreducibleToVirasoro α β ψ y⁆
        rw [loopIrreducibleToVirasoro_lie, ofVirasoro_apply, evalLieHom_tmul, map_one, one_smul] }
  rcases hirr.eq_bot_or_eq_top Nv with hbot | htop
  · left; rw [← LieSubmodule.toSubmodule_inj]
    have hm : (N.toSubmodule).map (loopIrreducibleToVirasoro α β ψ).toLinearMap = ⊥ :=
      congrArg LieSubmodule.toSubmodule hbot
    ext y
    change y ∈ N.toSubmodule ↔ y ∈ (⊥ : LieSubmodule ℂ (LoopVirasoro B) _).toSubmodule
    rw [LieSubmodule.bot_toSubmodule, Submodule.mem_bot]
    refine ⟨fun hy ↦ ?_, fun hy ↦ by rw [hy]; exact N.zero_mem⟩
    have hym : loopIrreducibleToVirasoro α β ψ y ∈ (⊥ : Submodule ℂ _) := by
      rw [← hm]; exact Submodule.mem_map_of_mem hy
    exact (loopIrreducibleToVirasoro α β ψ).map_eq_zero_iff.mp ((Submodule.mem_bot ℂ).mp hym)
  · right; rw [← LieSubmodule.toSubmodule_inj]
    have hm : (N.toSubmodule).map (loopIrreducibleToVirasoro α β ψ).toLinearMap = ⊤ :=
      congrArg LieSubmodule.toSubmodule htop
    ext y
    change y ∈ N.toSubmodule ↔ y ∈ (⊤ : LieSubmodule ℂ (LoopVirasoro B) _).toSubmodule
    rw [LieSubmodule.top_toSubmodule]
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have hym : loopIrreducibleToVirasoro α β ψ y ∈
        (N.toSubmodule).map (loopIrreducibleToVirasoro α β ψ).toLinearMap := by
      rw [hm]; trivial
    obtain ⟨z, hz, hzy⟩ := Submodule.mem_map.mp hym
    rwa [← (loopIrreducibleToVirasoro α β ψ).injective hzy]

instance (α β : ℂ) (ψ : B →ₐ[ℂ] ℂ) :
    LieModule.IsIrreducible ℂ (LoopVirasoro B) (LoopIrreducibleIntermediate B α β ψ) :=
  isIrreducible_loopIrreducibleIntermediate α β ψ

/-- Pullback of any `Virasoro ℂ`-module equivalence on `IrreducibleIntermediate` along
`evalLieHom ψ` is a `LoopVirasoro B`-module equivalence. -/
private noncomputable def compEvalLieEquiv {α₁ β₁ α₂ β₂ : ℂ} (ψ : B →ₐ[ℂ] ℂ)
    (e : Virasoro.IrreducibleIntermediate ℂ α₁ β₁ ≃ₗ⁅ℂ,Virasoro ℂ⁆
      Virasoro.IrreducibleIntermediate ℂ α₂ β₂) :
    LoopIrreducibleIntermediate B α₁ β₁ ψ ≃ₗ⁅ℂ,LoopVirasoro B⁆
      LoopIrreducibleIntermediate B α₂ β₂ ψ where
  __ := (loopIrreducibleToVirasoro α₁ β₁ ψ).trans
    (e.toLinearEquiv.trans (loopIrreducibleToVirasoro α₂ β₂ ψ).symm)
  map_lie' {x m} := by
    apply (loopIrreducibleToVirasoro α₂ β₂ ψ).injective
    change e (loopIrreducibleToVirasoro α₁ β₁ ψ ⁅x, m⁆) =
      loopIrreducibleToVirasoro α₂ β₂ ψ
        ⁅x, (loopIrreducibleToVirasoro α₂ β₂ ψ).symm (e (loopIrreducibleToVirasoro α₁ β₁ ψ m))⁆
    rw [loopIrreducibleToVirasoro_lie, loopIrreducibleToVirasoro_lie,
      LinearEquiv.apply_symm_apply]
    exact e.toLieModuleHom.map_lie (evalLieHom ψ x) (loopIrreducibleToVirasoro α₁ β₁ ψ m)

/-- Shift isomorphism `V'_{α, β, ψ} ≃ V'_{α + m, β, ψ}` of `LoopVirasoro B`-modules. -/
noncomputable def loopIrreducibleShiftEquiv (α β : ℂ) (ψ : B →ₐ[ℂ] ℂ) (m : ℤ) :
    LoopIrreducibleIntermediate B α β ψ ≃ₗ⁅ℂ,LoopVirasoro B⁆
      LoopIrreducibleIntermediate B (α + m) β ψ :=
  compEvalLieEquiv ψ (Virasoro.IrreducibleIntermediate.shiftEquiv α β m)

@[simp] theorem loopIrreducible_shiftEquiv_loopV (α β : ℂ) (ψ : B →ₐ[ℂ] ℂ) (m k : ℤ) :
    loopIrreducibleShiftEquiv α β ψ m (loopV B α β ψ k) =
      loopV B (α + m) β ψ (k - m) := by
  apply (loopIrreducibleToVirasoro (α + m) β ψ).injective
  rw [loopV_def]
  change (Virasoro.IrreducibleIntermediate.shiftEquiv α β m)
    (loopIrreducibleToVirasoro α β ψ (loopV B α β ψ k)) = _
  rw [loopV_def, Virasoro.IrreducibleIntermediate.shiftEquiv_v]

/-- Duality isomorphism `V'_{α, 0, ψ} ≃ V'_{α, 1, ψ}` of `LoopVirasoro B`-modules. -/
noncomputable def loopIrreducibleZeroEquivOne (α : ℂ) (ψ : B →ₐ[ℂ] ℂ) :
    LoopIrreducibleIntermediate B α 0 ψ ≃ₗ⁅ℂ,LoopVirasoro B⁆
      LoopIrreducibleIntermediate B α 1 ψ :=
  compEvalLieEquiv ψ (Virasoro.IrreducibleIntermediate.zeroEquivOne α)

@[simp] theorem loopIrreducible_zeroEquivOne_loopV (α : ℂ) (ψ : B →ₐ[ℂ] ℂ) (k : ℤ) :
    loopIrreducibleZeroEquivOne α ψ (loopV B α 0 ψ k) =
      (α + k) • loopV B α 1 ψ k := by
  apply (loopIrreducibleToVirasoro α 1 ψ).injective
  rw [map_smul, loopV_def]
  change (Virasoro.IrreducibleIntermediate.zeroEquivOne α)
    (loopIrreducibleToVirasoro α 0 ψ (loopV B α 0 ψ k)) = _
  rw [loopV_def, Virasoro.IrreducibleIntermediate.zeroEquivOne_v]

end Evaluation

/-! ### 3. Tensor Product Module V^φ_{α,β,ψ} and Weight-Space Decomposition -/

section TensorModule

variable {B : Type*} [CommRing B] [Algebra ℂ B]

variable (B) in
/-- The tensor product `LoopVirasoro B`-module `V^φ_{α, β, ψ} = V(φ) ⊗[ℂ] V'_{α, β, ψ}` of
the irreducible highest weight module `V(φ)` and the evaluation intermediate module
`V'_{α, β, ψ}`. -/
abbrev TensorIrreducibleModule (φ : Module.Dual ℂ (zeroSubalgebra B)) (α β : ℂ)
    (ψ : B →ₐ[ℂ] ℂ) : Type _ :=
  IrreducibleHighestWeight φ ⊗[ℂ] LoopIrreducibleIntermediate B α β ψ

variable {φ : Module.Dual ℂ (zeroSubalgebra B)} {α β : ℂ} {ψ : B →ₐ[ℂ] ℂ}

/-- Acting by `d₁ B 0` on `x ⊗ₜ y` when `x` has weight `μ` and `y` has weight `ν` scales by
`μ + ν`. -/
theorem tmul_mem_weightSpace {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule (LoopVirasoro B) M] [LieModule ℂ (LoopVirasoro B) M]
    [AddCommGroup N] [Module ℂ N]
    [LieRingModule (LoopVirasoro B) N] [LieModule ℂ (LoopVirasoro B) N]
    {μ ν : ℂ} {x : M} {y : N} (hx : x ∈ weightSpace B M μ) (hy : y ∈ weightSpace B N ν) :
    x ⊗ₜ[ℂ] y ∈ weightSpace B (M ⊗[ℂ] N) (μ + ν) := by
  rw [mem_weightSpace_iff] at hx hy ⊢
  rw [TensorProduct.LieModule.lie_tmul_right, hx, hy, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul', TensorProduct.smul_tmul', ← TensorProduct.add_tmul, ← add_smul]

/-- For every `i : ℕ` and `k : ℤ`, `V(φ)_{φ(d_0) - i} ⊗ loopV(k)` lies in the
`(phiD0 φ + α + (k - i))`-weight space of `V^φ_{α, β, ψ}`. -/
theorem tmul_loopV_mem_weightSpace {i : ℕ} {k : ℤ}
    {x : IrreducibleHighestWeight φ}
    (hx : x ∈ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - i)) :
    x ⊗ₜ[ℂ] loopV B α β ψ k ∈
      weightSpace B (TensorIrreducibleModule B φ α β ψ) (phiD0 φ + α + ((k - i : ℤ) : ℂ)) := by
  have hwt := tmul_mem_weightSpace hx (loopV_mem_weightSpace α β ψ k)
  have heq : (phiD0 φ - (i : ℂ)) + (α + (k : ℂ)) = phiD0 φ + α + ((k - i : ℤ) : ℂ) := by
    push_cast; ring
  rwa [heq] at hwt

private lemma sub_add_int_inj {α : ℂ} {m n : ℤ} (h : α + m = α + n) : m = n :=
  Int.cast_injective (add_left_cancel h)

/-- Weight-space spanning of `V^φ_{α, β, ψ}` by `⨆ n : ℤ, (V^φ_{α, β, ψ})_{φ(d_0) + α + n}`. -/
theorem iSup_weightSpace_tensorIrreducibleModule :
    ⨆ n : ℤ, weightSpace B (TensorIrreducibleModule B φ α β ψ) (phiD0 φ + α + n) = ⊤ := by
  rw [eq_top_iff]; intro t _
  refine TensorProduct.inductionOn t (fun x y ↦ ?_) (fun _ _ hx hy ↦ add_mem hx hy)
  have hx : x ∈ ⨆ i : ℕ, weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - i) := by
    rw [iSup_weightSpace_irreducibleHighestWeight]; trivial
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp hx
  obtain ⟨gx, hgx⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hs
  rw [← hgx, TensorProduct.sum_tmul]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [← (loopBasis α β ψ).linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum,
    TensorProduct.tmul_sum]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [TensorProduct.tmul_smul, loopBasis_apply]
  exact Submodule.smul_mem _ _ <|
    Submodule.mem_iSup_of_mem (j.1 - (i : ℤ)) (tmul_loopV_mem_weightSpace (gx i).2)

/-- Every `V^φ_{α, β, ψ}` is a weight module for `LoopVirasoro B`. -/
theorem isWeightModule_tensorIrreducibleModule :
    IsWeightModule B (TensorIrreducibleModule B φ α β ψ) :=
  isWeightModule_iff.mpr <| eq_top_iff.mpr <|
    iSup_weightSpace_tensorIrreducibleModule.ge.trans
      (iSup_le fun n ↦
        le_iSup (weightSpace B (TensorIrreducibleModule B φ α β ψ)) (phiD0 φ + α + n))

/-- The weight spaces of `V^φ_{α, β, ψ}` at `φ(d_0) + α + n` (`n ∈ ℤ`) form an internal direct
sum. -/
theorem isInternal_weightSpace_tensorIrreducibleModule_int :
    DirectSum.IsInternal
      (fun n : ℤ ↦ weightSpace B (TensorIrreducibleModule B φ α β ψ) (phiD0 φ + α + n)) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_
    iSup_weightSpace_tensorIrreducibleModule
  refine (iSupIndep_weightSpace B (TensorIrreducibleModule B φ α β ψ)).comp fun m n h ↦ ?_
  exact sub_add_int_inj h

/-- Level-`i` subspace `V(φ)_{φ(d_0) - i} ⊗ ℂ v_{n + i}` inside the
`(φ(d_0) + α + n)`-weight space of `V^φ_{α, β, ψ}`. -/
noncomputable def levelPiece (φ : Module.Dual ℂ (zeroSubalgebra B)) (α β : ℂ)
    (ψ : B →ₐ[ℂ] ℂ) (n : ℤ) (i : ℕ) :
    Submodule ℂ (TensorIrreducibleModule B φ α β ψ) :=
  Submodule.span ℂ
    {x ⊗ₜ[ℂ] loopV B α β ψ (n + i) |
      x ∈ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - i)}

private lemma levelPiece_le_weightSpace (n : ℤ) (i : ℕ) :
    levelPiece φ α β ψ n i ≤
      weightSpace B (TensorIrreducibleModule B φ α β ψ) (phiD0 φ + α + n) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  have hwt := tmul_loopV_mem_weightSpace (α := α) (β := β) (ψ := ψ) (k := n + i) hx
  have heq : phiD0 φ + α + ((n + (i : ℤ) - (i : ℤ) : ℤ) : ℂ) = phiD0 φ + α + n := by
    push_cast; ring
  rwa [heq] at hwt

private lemma eq_of_mem_levelPiece {n : ℤ} {i : ℕ} {w : TensorIrreducibleModule B φ α β ψ}
    (hw : w ∈ levelPiece φ α β ψ n i) :
    ∃ x ∈ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - i),
      w = x ⊗ₜ[ℂ] loopV B α β ψ (n + i) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  · exact ⟨0, zero_mem _, by simp⟩
  · rintro _ _ _ _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
    exact ⟨x₁ + x₂, add_mem hx₁ hx₂, (TensorProduct.add_tmul _ _ _).symm⟩
  · rintro r _ _ ⟨x, hx, rfl⟩
    exact ⟨r • x, Submodule.smul_mem _ r hx, (TensorProduct.smul_tmul' _ _ _).symm⟩

/-- Every weight space `(V^φ_{α, β, ψ})_{φ(d_0) + α + n}` decomposes as the supremum over
`i : ℕ` of `V(φ)_{φ(d_0) - i} ⊗ ℂ v_{n + i}`. -/
theorem weightSpace_tensorIrreducibleModule_eq_iSup (n : ℤ) :
    weightSpace B (TensorIrreducibleModule B φ α β ψ) (phiD0 φ + α + n) =
      ⨆ i : ℕ, levelPiece φ α β ψ n i := by
  classical
  refine le_antisymm ?_ (iSup_le (levelPiece_le_weightSpace n))
  have htop : (⊤ : Submodule ℂ (TensorIrreducibleModule B φ α β ψ)) ≤
      ⨆ m : ℤ, ⨆ i : ℕ, levelPiece φ α β ψ m i := by
    intro t _
    refine TensorProduct.inductionOn t (fun u v ↦ ?_) (fun _ _ ha hb ↦ add_mem ha hb)
    have hu : u ∈ ⨆ i : ℕ, weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - i) := by
      rw [iSup_weightSpace_irreducibleHighestWeight]; trivial
    obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp hu
    obtain ⟨gu, hgu⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hs
    rw [← hgu, TensorProduct.sum_tmul]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [← (loopBasis α β ψ).linearCombination_repr v, Finsupp.linearCombination_apply,
      Finsupp.sum, TensorProduct.tmul_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [TensorProduct.tmul_smul, loopBasis_apply]
    refine Submodule.smul_mem _ _ <| Submodule.mem_iSup_of_mem (j.1 - i) <|
      Submodule.mem_iSup_of_mem i <| Submodule.subset_span ⟨(gu i).1, (gu i).2, ?_⟩
    rw [sub_add_cancel]
  intro w hw
  have hw' : w ∈ ⨆ m : ℤ, ⨆ i : ℕ, levelPiece φ α β ψ m i := htop trivial
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp hw'
  obtain ⟨gm, hgm⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hs
  have hwt_m : ∀ m : ℤ,
      (gm m : TensorIrreducibleModule B φ α β ψ) ∈
        weightSpace B (TensorIrreducibleModule B φ α β ψ) (phiD0 φ + α + m) := fun m ↦
    (iSup_le (levelPiece_le_weightSpace m)) (gm m).2
  have hmem_m : ∀ m ∈ insert n s,
      (if m = n then (if m ∈ s then (gm m : TensorIrreducibleModule B φ α β ψ) - w else -w)
        else (gm m : TensorIrreducibleModule B φ α β ψ)) ∈
        weightSpace B (TensorIrreducibleModule B φ α β ψ) (phiD0 φ + α + m) := by
    intro m hm
    split_ifs with hmn hms
    · subst hmn; exact sub_mem (hwt_m m) hw
    · subst hmn; exact neg_mem hw
    · exact hwt_m m
  have hsum0 : ∑ m ∈ insert n s,
      (if m = n then (if m ∈ s then (gm m : TensorIrreducibleModule B φ α β ψ) - w else -w)
        else (gm m : TensorIrreducibleModule B φ α β ψ)) = 0 := by
    by_cases hns : n ∈ s
    · rw [Finset.insert_eq_of_mem hns, Finset.sum_ite, Finset.filter_eq' s n]
      simp only [hns, ↓reduceIte, Finset.sum_singleton]
      have hne : ∑ m ∈ Finset.filter (· ≠ n) s, (gm m : TensorIrreducibleModule B φ α β ψ) =
          w - gm n := by
        rw [← Finset.sum_sdiff (Finset.singleton_subset_iff.mpr hns), Finset.sum_singleton] at hgm
        have hsub_eq : ∑ m ∈ Finset.filter (· ≠ n) s, (gm m : TensorIrreducibleModule B φ α β ψ) =
            ∑ m ∈ s \ {n}, (gm m : TensorIrreducibleModule B φ α β ψ) :=
          Finset.sum_congr (by ext m; simp) fun _ _ ↦ rfl
        rw [hsub_eq]
        exact eq_sub_of_add_eq hgm
      rw [hne]; abel
    · rw [Finset.sum_insert hns]
      simp only [hns, ↓reduceIte]
      have hsub : ∑ m ∈ s,
          (if m = n then (if m ∈ s then (gm m : TensorIrreducibleModule B φ α β ψ) - w else -w)
            else (gm m : TensorIrreducibleModule B φ α β ψ)) =
          ∑ m ∈ s, (gm m : TensorIrreducibleModule B φ α β ψ) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmn : m ≠ n := fun h ↦ hns (h ▸ hm)
        simp only [hmn, ↓reduceIte]
      rw [hsub, hgm, neg_add_cancel]
  have hzero := mem_weightSpace_component_of_mem_lieSubmodule
    (⊥ : LieSubmodule ℂ (LoopVirasoro B) (TensorIrreducibleModule B φ α β ψ))
    (s := (insert n s).image fun m : ℤ ↦ phiD0 φ + α + m)
    (f := fun μ ↦ ∑ m ∈ insert n s, if phiD0 φ + α + (m : ℂ) = μ then
      (if m = n then (if m ∈ s then (gm m : TensorIrreducibleModule B φ α β ψ) - w else -w)
        else (gm m : TensorIrreducibleModule B φ α β ψ)) else 0)
    (fun μ hμ ↦ by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hμ
      have hsing : (∑ m' ∈ insert n s,
          if phiD0 φ + α + (m' : ℂ) = phiD0 φ + α + m then
            (if m' = n then (if m' ∈ s then (gm m' : TensorIrreducibleModule B φ α β ψ) - w
              else -w) else (gm m' : TensorIrreducibleModule B φ α β ψ)) else 0) =
          (if m = n then (if m ∈ s then (gm m : TensorIrreducibleModule B φ α β ψ) - w else -w)
            else (gm m : TensorIrreducibleModule B φ α β ψ)) := by
        rw [Finset.sum_eq_single m
          (fun m' _ hm' ↦ by
            have hne : phiD0 φ + α + (m' : ℂ) ≠ phiD0 φ + α + m :=
              fun heq ↦ hm' (sub_add_int_inj heq)
            simp only [hne, ↓reduceIte])
          (fun hni ↦ absurd hm hni)]
        simp only [↓reduceIte]
      rw [hsing]; exact hmem_m m hm)
    (by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ sub_add_int_inj h)]
      have htot : (∑ m ∈ insert n s, ∑ m' ∈ insert n s,
          if phiD0 φ + α + (m' : ℂ) = phiD0 φ + α + m then
            (if m' = n then (if m' ∈ s then (gm m' : TensorIrreducibleModule B φ α β ψ) - w
              else -w) else (gm m' : TensorIrreducibleModule B φ α β ψ)) else 0) =
          ∑ m ∈ insert n s,
            (if m = n then (if m ∈ s then (gm m : TensorIrreducibleModule B φ α β ψ) - w else -w)
              else (gm m : TensorIrreducibleModule B φ α β ψ)) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.sum_eq_single m
          (fun m' _ hm' ↦ by
            have hne : phiD0 φ + α + (m' : ℂ) ≠ phiD0 φ + α + m :=
              fun heq ↦ hm' (sub_add_int_inj heq)
            simp only [hne, ↓reduceIte])
          (fun hni ↦ absurd hm hni)]
        simp only [↓reduceIte]
      rw [htot, hsum0]; exact zero_mem _)
    (phiD0 φ + α + n) (Finset.mem_image.mpr ⟨n, Finset.mem_insert_self n s, rfl⟩)
  have hsing_n : (∑ m' ∈ insert n s,
      if phiD0 φ + α + (m' : ℂ) = phiD0 φ + α + n then
        (if m' = n then (if m' ∈ s then (gm m' : TensorIrreducibleModule B φ α β ψ) - w else -w)
          else (gm m' : TensorIrreducibleModule B φ α β ψ)) else 0) =
      (if n ∈ s then (gm n : TensorIrreducibleModule B φ α β ψ) - w else -w) := by
    rw [Finset.sum_eq_single n
      (fun m' _ hm' ↦ by
        have hne : phiD0 φ + α + (m' : ℂ) ≠ phiD0 φ + α + n :=
          fun heq ↦ hm' (sub_add_int_inj heq)
        simp only [hne, ↓reduceIte])
      (fun hni ↦ absurd (Finset.mem_insert_self n s) hni)]
    simp only [↓reduceIte]
  rw [hsing_n, LieSubmodule.mem_bot] at hzero
  by_cases hns : n ∈ s
  · simp only [hns, ↓reduceIte, sub_eq_zero] at hzero
    rw [← hzero]; exact (gm n).2
  · simp only [hns, ↓reduceIte, neg_eq_zero] at hzero
    rw [hzero]; exact zero_mem _

/-- Every weight vector `w` in `(V^φ_{α, β, ψ})_{φ(d_0) + α + n}` can be written as a finite sum
`∑ i ∈ Finset.range (k + 1), x i ⊗ₜ loopV B α β ψ (n + i)` with `x i ∈ V(φ)_{φ(d_0) - i}`. -/
theorem exists_sum_tmul_loopV_of_mem_weightSpace (n : ℤ)
    {w : TensorIrreducibleModule B φ α β ψ}
    (hw : w ∈ weightSpace B (TensorIrreducibleModule B φ α β ψ) (phiD0 φ + α + n)) :
    ∃ (k : ℕ) (x : ℕ → IrreducibleHighestWeight φ),
      (∀ i : ℕ, x i ∈ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - i)) ∧
        w = ∑ i ∈ Finset.range (k + 1), x i ⊗ₜ[ℂ] loopV B α β ψ (n + i) := by
  classical
  rw [weightSpace_tensorIrreducibleModule_eq_iSup] at hw
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp hw
  obtain ⟨g, hgw⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hs
  let k : ℕ := s.sup id
  have hmem : ∀ i : ℕ, ∃ y ∈ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - i),
      (if i ∈ s then (g i : TensorIrreducibleModule B φ α β ψ) else 0) =
        y ⊗ₜ[ℂ] loopV B α β ψ (n + i) := fun i ↦ by
    by_cases hi : i ∈ s
    · simp only [hi, ↓reduceIte]; exact eq_of_mem_levelPiece (g i).2
    · simp only [hi, ↓reduceIte]; exact ⟨0, zero_mem _, by simp⟩
  choose x hx hxeq using hmem
  refine ⟨k, x, hx, ?_⟩
  have hsub : s ⊆ Finset.range (k + 1) := fun i hi ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  rw [← hgw, ← Finset.sum_subset hsub fun i _ his ↦ by
    have h0 := hxeq i
    simp only [his, ↓reduceIte] at h0
    exact h0.symm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hxeq_i := hxeq i
  simp only [hi, ↓reduceIte] at hxeq_i
  exact hxeq_i

/-- Any weight vector `w` at weight `φ(d_0) + α + n` equals a single level-indexed sum where any
term `x i ⊗ₜ loopV (n + i)` determines `x i` uniquely when `loopV (n + i) ≠ 0`. -/
theorem sum_tmul_loopV_eq_zero_iff (k : ℕ) (m : ℤ)
    (x : ℕ → IrreducibleHighestWeight φ) :
    (∑ i ∈ Finset.range (k + 1), x i ⊗ₜ[ℂ] loopV B α β ψ (m + i)) = 0 ↔
      ∀ i ∈ Finset.range (k + 1),
        (¬(α + ((m + (i : ℤ) : ℤ) : ℂ) = 0 ∧ (β = 0 ∨ β = 1))) → x i = 0 := by
  classical
  constructor
  · intro hsum i hi hnz
    set j : {r : ℤ // ¬(α + r = 0 ∧ (β = 0 ∨ β = 1))} := ⟨m + (i : ℤ), hnz⟩
    have hcoord := congrArg
      (LinearMap.rTensor (IrreducibleHighestWeight φ) ((loopBasis α β ψ).coord j) ∘ₗ
        (TensorProduct.comm ℂ (IrreducibleHighestWeight φ)
          (LoopIrreducibleIntermediate B α β ψ)).toLinearMap) hsum
    have hkill : ∀ r ∈ Finset.range (k + 1),
        (LinearMap.rTensor (IrreducibleHighestWeight φ) ((loopBasis α β ψ).coord j))
          (loopV B α β ψ (m + r) ⊗ₜ[ℂ] x r) = if r = i then (1 : ℂ) ⊗ₜ[ℂ] x i else 0 := by
      intro r hr
      by_cases hri : r = i
      · subst hri
        simp only [↓reduceIte, LinearMap.rTensor_tmul, Module.Basis.coord_apply]
        rw [← loopBasis_apply α β ψ j, Module.Basis.repr_self, Finsupp.single_eq_same]
      · simp only [hri, ↓reduceIte, LinearMap.rTensor_tmul]
        by_cases hrnz : ¬(α + ((m + (r : ℤ) : ℤ) : ℂ) = 0 ∧ (β = 0 ∨ β = 1))
        · set jr : {q : ℤ // ¬(α + q = 0 ∧ (β = 0 ∨ β = 1))} := ⟨m + (r : ℤ), hrnz⟩
          have hne : jr ≠ j := fun h ↦ hri (by
            have := congrArg Subtype.val h
            dsimp [jr, j] at this; omega)
          rw [← loopBasis_apply α β ψ jr, Module.Basis.coord_apply, Module.Basis.repr_self,
            Finsupp.single_eq_of_ne hne.symm, TensorProduct.zero_tmul]
        · push Not at hrnz
          have hv0 : loopV B α β ψ (m + r) = 0 := by
            by_contra hne0
            exact (loopV_ne_zero_iff α β ψ (m + r)).mp hne0 hrnz
          rw [hv0, map_zero, TensorProduct.zero_tmul]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_sum, map_zero,
      TensorProduct.comm_tmul] at hcoord
    rw [Finset.sum_congr rfl hkill, Finset.sum_ite_eq'] at hcoord
    simp only [hi, ↓reduceIte] at hcoord
    have h1 := congrArg (TensorProduct.lid ℂ (IrreducibleHighestWeight φ)) hcoord
    simpa [TensorProduct.lid_tmul] using h1
  · intro h
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    by_cases hnz : ¬(α + ((m + (i : ℤ) : ℤ) : ℂ) = 0 ∧ (β = 0 ∨ β = 1))
    · rw [h i hi hnz, TensorProduct.zero_tmul]
    · push Not at hnz
      have hv0 : loopV B α β ψ (m + i) = 0 := by
        by_contra hne0
        exact (loopV_ne_zero_iff α β ψ (m + i)).mp hne0 hnz
      rw [hv0, TensorProduct.tmul_zero]

private lemma lie_d_neg_highestWeightVec_zero (b : B) (k : ℕ) :
    1 ≤ k → ⁅d (-(k : ℤ)) b, highestWeightVec (0 : Module.Dual ℂ (zeroSubalgebra B))⁆ = 0 := by
  induction k using Nat.strong_induction_on generalizing b with
  | ind k ih =>
    intro hk1
    let φ0 : Module.Dual ℂ (zeroSubalgebra B) := 0
    have hwt : ⁅d (-(k : ℤ)) b, highestWeightVec φ0⁆ ∈
        weightSpace B (IrreducibleHighestWeight φ0) (phiD0 φ0 - (k : ℂ)) := by
      simpa [sub_eq_add_neg] using
        lie_d_mem_weightSpace (n := -(k : ℤ)) (b := b) (highestWeightVec_mem_weightSpace φ0)
    refine eq_zero_of_mem_weightSpace_of_pos_eq_zero φ0 (by omega : k ≠ 0) hwt fun a ↦ ⟨?_, ?_⟩
    · rw [leibniz_lie, lie_pos_highestWeightVec φ0 (d_mem_posSubalgebra (by omega) a),
        lie_zero, add_zero, lie_d]
      by_cases hk1_eq : k = 1
      · subst hk1_eq
        simp [φ0, smul_lie, lie_d_zero_highestWeightVec]
      · have hne : (1 : ℤ) + -(k : ℤ) ≠ 0 := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), add_zero, zsmul_lie]
        have hkm : 1 ≤ k - 1 ∧ k - 1 < k := ⟨by omega, by omega⟩
        have heq : (1 : ℤ) + -(k : ℤ) = -((k - 1 : ℕ) : ℤ) := by omega
        rw [heq, ih (k - 1) hkm.2 (a * b) hkm.1, smul_zero]
    · rw [leibniz_lie, lie_pos_highestWeightVec φ0 (d_mem_posSubalgebra (by omega) a),
        lie_zero, add_zero, lie_d]
      by_cases hk1_eq : k = 1
      · subst hk1_eq
        have hne : (2 : ℤ) + -(1 : ℕ) ≠ 0 := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), add_zero, zsmul_lie]
        rw [show (2 : ℤ) + -((1 : ℕ) : ℤ) = 1 by omega,
          lie_pos_highestWeightVec φ0 (d_mem_posSubalgebra (by omega) (a * b)), smul_zero]
      · by_cases hk2_eq : k = 2
        · subst hk2_eq
          simp [φ0, add_lie, smul_lie, lie_d_zero_highestWeightVec,
            lie_c_highestWeightVec]
        · have hne : (2 : ℤ) + -(k : ℤ) ≠ 0 := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), add_zero, zsmul_lie]
          have hkm : 1 ≤ k - 2 ∧ k - 2 < k := ⟨by omega, by omega⟩
          have heq : (2 : ℤ) + -(k : ℤ) = -((k - 2 : ℕ) : ℤ) := by omega
          rw [heq, ih (k - 2) hkm.2 (a * b) hkm.1, smul_zero]

private lemma span_highestWeightVec_zero_eq_top :
    Submodule.span ℂ {highestWeightVec (0 : Module.Dual ℂ (zeroSubalgebra B))} = ⊤ := by
  let φ0 : Module.Dual ℂ (zeroSubalgebra B) := 0
  have hlie_d : ∀ (n : ℤ) (b : B), ⁅d n b, highestWeightVec φ0⁆ = 0 := by
    intro n b
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · have hk : 1 ≤ (-n).toNat := by omega
      have hneg : -(((-n).toNat : ℕ) : ℤ) = n := by omega
      have h0 := lie_d_neg_highestWeightVec_zero b (-n).toNat hk
      rwa [hneg] at h0
    · simp [φ0, lie_d_zero_highestWeightVec]
    · exact lie_pos_highestWeightVec φ0 (d_mem_posSubalgebra hn b)
  have hlie_all : ∀ z : LoopVirasoro B, ⁅z, highestWeightVec φ0⁆ = 0 := by
    intro z
    rw [eq_sum_d_add_c z, add_lie, Finsupp.sum, sum_lie, lie_c_highestWeightVec]
    have hsum :
        ∑ i ∈ (toFinsupp z).1.support, ⁅d i ((toFinsupp z).1 i), highestWeightVec φ0⁆ = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hlie_d i ((toFinsupp z).1 i)
    simp [φ0, hsum]
  let L : LieSubmodule ℂ (LoopVirasoro B) (IrreducibleHighestWeight φ0) :=
    { Submodule.span ℂ {highestWeightVec φ0} with
      lie_mem := fun {z v} hv ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
        rw [lie_smul, hlie_all z, smul_zero]
        exact Submodule.zero_mem _ }
  have htop : L = ⊤ := by
    rw [eq_top_iff, ← lieSpan_highestWeightVec_eq_top φ0, LieSubmodule.lieSpan_le]
    rintro _ rfl
    exact Submodule.subset_span rfl
  exact congrArg (fun M : LieSubmodule ℂ (LoopVirasoro B) (IrreducibleHighestWeight φ0) ↦
    (M : Submodule ℂ (IrreducibleHighestWeight φ0))) htop

variable (B) in
/-- At `φ = 0`, the irreducible highest weight module `V(0)` is 1-dimensional (spanned by
`highestWeightVec 0`). -/
theorem finrank_irreducibleHighestWeight_zero :
    Module.finrank ℂ (IrreducibleHighestWeight (0 : Module.Dual ℂ (zeroSubalgebra B))) = 1 := by
  rw [← finrank_top ℂ (IrreducibleHighestWeight (0 : Module.Dual ℂ (zeroSubalgebra B))),
    ← span_highestWeightVec_zero_eq_top (B := B)]
  exact finrank_span_singleton (highestWeightVec_ne_zero _)

variable (B) in
/-- At `φ = 0`, every weight space of `V^0_{α, β, ψ}` is finite-dimensional of dimension at most
`1`. -/
theorem finite_weightSpace_tensorIrreducibleModule_zero
    (α β : ℂ) (ψ : B →ₐ[ℂ] ℂ) (μ : ℂ) :
    Module.Finite ℂ
        (weightSpace B (TensorIrreducibleModule B
          (0 : Module.Dual ℂ (zeroSubalgebra B)) α β ψ) μ) ∧
      Module.finrank ℂ
        (weightSpace B (TensorIrreducibleModule B
          (0 : Module.Dual ℂ (zeroSubalgebra B)) α β ψ) μ) ≤ 1 := by
  let φ0 : Module.Dual ℂ (zeroSubalgebra B) := 0
  have hle : ∃ y : TensorIrreducibleModule B φ0 α β ψ,
      weightSpace B (TensorIrreducibleModule B φ0 α β ψ) μ ≤ Submodule.span ℂ {y} := by
    by_cases hμ : ∃ n : ℤ, μ = phiD0 φ0 + α + n
    · obtain ⟨n, rfl⟩ := hμ
      refine ⟨highestWeightVec φ0 ⊗ₜ[ℂ] loopV B α β ψ n, ?_⟩
      rw [weightSpace_tensorIrreducibleModule_eq_iSup]
      refine iSup_le fun i ↦ ?_
      by_cases hi : i = 0
      · subst hi
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨x, _, rfl⟩
        have hx : x ∈ Submodule.span ℂ {highestWeightVec φ0} := by
          rw [span_highestWeightVec_zero_eq_top (B := B)]; trivial
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        rw [Nat.cast_zero, add_zero, ← TensorProduct.smul_tmul']
        exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨x, hx, rfl⟩
        have hx0 : x ∈ Submodule.span ℂ {highestWeightVec φ0} := by
          rw [span_highestWeightVec_zero_eq_top (B := B)]; trivial
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx0
        have hc0 : c = 0 := by
          by_contra hc
          have heq : phiD0 φ0 - (i : ℂ) = phiD0 φ0 := by
            have h1 := mem_weightSpace_iff.mp hx
            have h2 := mem_weightSpace_iff.mp
              (Submodule.smul_mem _ c (highestWeightVec_mem_weightSpace φ0))
            rw [h1] at h2
            exact smul_left_injective ℂ
              (smul_ne_zero hc (highestWeightVec_ne_zero φ0)) h2
          have hi0 : (i : ℂ) = ((0 : ℕ) : ℂ) := by simpa using sub_eq_self.mp heq
          exact hi (Nat.cast_injective hi0)
        simp [hc0]
    · push Not at hμ
      refine ⟨0, ?_⟩
      have hbot : weightSpace B (TensorIrreducibleModule B φ0 α β ψ) μ = ⊥ := by
        rw [eq_bot_iff]
        intro w hw
        have hdisj : Disjoint (weightSpace B (TensorIrreducibleModule B φ0 α β ψ) μ)
            (⨆ ν ∈ Set.range (fun n : ℤ ↦ phiD0 φ0 + α + n),
              weightSpace B (TensorIrreducibleModule B φ0 α β ψ) ν) :=
          (iSupIndep_weightSpace B (TensorIrreducibleModule B φ0 α β ψ)).disjoint_biSup
            (by rintro ⟨n, hn⟩; exact hμ n hn.symm)
        rw [iSup_range, iSup_weightSpace_tensorIrreducibleModule] at hdisj
        exact (Submodule.disjoint_def.mp hdisj) w hw trivial
      rw [hbot]
      exact bot_le
  obtain ⟨y, hy⟩ := hle
  have hfin : Module.Finite ℂ (Submodule.span ℂ {y}) := inferInstance
  have hfinW : Module.Finite ℂ (weightSpace B (TensorIrreducibleModule B φ0 α β ψ) μ) :=
    Module.Finite.of_injective (Submodule.inclusion hy) (Submodule.inclusion_injective hy)
  have hrank_span : Module.finrank ℂ (Submodule.span ℂ {y}) ≤ 1 := by
    by_cases hy0 : y = 0
    · subst hy0; rw [Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
    · rw [finrank_span_singleton hy0]
  have hrank : Module.finrank ℂ (weightSpace B (TensorIrreducibleModule B φ0 α β ψ) μ) ≤ 1 :=
    (Submodule.finrank_mono hy).trans hrank_span
  exact ⟨hfinW, hrank⟩

private lemma exists_nat_cubic_add_linear_ne_zero {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ N : ℕ, ∀ i : ℕ, N ≤ i → a * (i : ℂ) ^ 3 + b * (i : ℂ) ≠ 0 := by
  have hlt_eq : ∀ {i j : ℕ}, i < j →
      1 ≤ i ∧ a * (i : ℂ) ^ 2 + b = 0 →
      1 ≤ j ∧ a * (j : ℂ) ^ 2 + b = 0 → False := by
    intro i j hlt hi hj
    have hdiff : a * ((j : ℂ) ^ 2 - (i : ℂ) ^ 2) = 0 := by
      have hcalc : a * ((j : ℂ) ^ 2 - (i : ℂ) ^ 2) =
          (a * (j : ℂ) ^ 2 + b) - (a * (i : ℂ) ^ 2 + b) := by ring
      rw [hcalc, hi.2, hj.2, sub_self]
    have hne0 : (j : ℂ) ^ 2 - (i : ℂ) ^ 2 ≠ 0 := by
      have : (j : ℂ) ^ 2 - (i : ℂ) ^ 2 = (((j - i : ℕ) : ℂ) * ((j + i : ℕ) : ℂ)) := by
        push_cast [Nat.cast_sub (le_of_lt hlt)]; ring
      rw [this]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
    have ha0 : a = 0 := (mul_eq_zero.mp hdiff).resolve_right hne0
    have hb0 : b = 0 := by simpa [ha0] using hi.2
    exact h.elim (· ha0) (· hb0)
  have hsub : Set.Subsingleton {i : ℕ | 1 ≤ i ∧ a * (i : ℂ) ^ 2 + b = 0} := by
    intro i hi j hj
    by_contra hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hlt_eq hlt hi hj
    · exact hlt_eq hgt hj hi
  by_cases hex : ∃ i₀ : ℕ, 1 ≤ i₀ ∧ a * (i₀ : ℂ) ^ 2 + b = 0
  · obtain ⟨i₀, hi₀⟩ := hex
    refine ⟨i₀ + 1, fun i hi h0 ↦ ?_⟩
    have hi1 : 1 ≤ i := by omega
    have hfac : a * (i : ℂ) ^ 3 + b * (i : ℂ) = (i : ℂ) * (a * (i : ℂ) ^ 2 + b) := by ring
    rw [hfac, mul_eq_zero] at h0
    have hquad : a * (i : ℂ) ^ 2 + b = 0 := h0.resolve_left (Nat.cast_ne_zero.mpr (by omega))
    have heq := hsub ⟨hi1, hquad⟩ hi₀
    omega
  · push Not at hex
    refine ⟨1, fun i hi h0 ↦ ?_⟩
    have hfac : a * (i : ℂ) ^ 3 + b * (i : ℂ) = (i : ℂ) * (a * (i : ℂ) ^ 2 + b) := by ring
    rw [hfac, mul_eq_zero] at h0
    exact hex i hi (h0.resolve_left (Nat.cast_ne_zero.mpr (by omega)))

/-- For `φ ≠ 0`, every `(φ(d_0) + α + n)`-weight space (`n ∈ ℤ`) of `V^φ_{α, β, ψ}` is
infinite-dimensional over `ℂ`. -/
theorem not_finite_weightSpace_tensorIrreducibleModule
    {φ : Module.Dual ℂ (zeroSubalgebra B)} (hφ : φ ≠ 0) (α β : ℂ) (ψ : B →ₐ[ℂ] ℂ)
    (n : ℤ) :
    ¬ Module.Finite ℂ
      (weightSpace B (TensorIrreducibleModule B φ α β ψ) (phiD0 φ + α + n)) := by
  have hex_b : ∃ b : B,
      φ ⟨d 0 b, d_zero_mem_zeroSubalgebra b⟩ ≠ 0 ∨
        φ ⟨c b, c_mem_zeroSubalgebra b⟩ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hφ
    ext ⟨z, hz⟩
    have hz_eq : z = d 0 (modeCoeff 0 z) + c (centralCoeff z) := by
      apply ext
      · intro k
        by_cases hk : k = 0
        · subst hk; simp
        · rw [mem_zeroSubalgebra] at hz
          simp [hk, hz k hk]
      · simp
    have hsub : (⟨z, hz⟩ : zeroSubalgebra B) =
        ⟨d 0 (modeCoeff 0 z), d_zero_mem_zeroSubalgebra _⟩ +
          ⟨c (centralCoeff z), c_mem_zeroSubalgebra _⟩ :=
      Subtype.ext hz_eq
    rw [hsub, map_add, (hnone (modeCoeff 0 z)).1, (hnone (centralCoeff z)).2, add_zero,
      LinearMap.zero_apply]
  obtain ⟨b, hb⟩ := hex_b
  let u : ℂ := φ ⟨d 0 b, d_zero_mem_zeroSubalgebra b⟩
  let w : ℂ := φ ⟨c b, c_mem_zeroSubalgebra b⟩
  have huw : w / 12 ≠ 0 ∨ (-2 * u - w / 12) ≠ 0 := by
    rcases hb with hu | hw
    · by_cases hw0 : w = 0
      · right; simpa [u, hw0] using hu
      · left; exact div_ne_zero hw0 (by norm_num)
    · left; exact div_ne_zero hw (by norm_num)
  obtain ⟨N₁, hN₁⟩ := exists_nat_cubic_add_linear_ne_zero huw
  have hN₂_ex : ∃ N₂ : ℕ, ∀ i : ℕ, N₂ ≤ i → α + ((n + (i : ℤ) : ℤ) : ℂ) ≠ 0 := by
    by_cases hhit : ∃ i₀ : ℕ, α + ((n + (i₀ : ℤ) : ℤ) : ℂ) = 0
    · obtain ⟨i₀, hi₀⟩ := hhit
      refine ⟨i₀ + 1, fun i hi h0 ↦ ?_⟩
      have hcast : ((n + (i : ℤ) : ℤ) : ℂ) = ((n + (i₀ : ℤ) : ℤ) : ℂ) := by
        have hsub : ((n + (i : ℤ) : ℤ) : ℂ) - ((n + (i₀ : ℤ) : ℤ) : ℂ) = 0 := by
          have : ((n + (i : ℤ) : ℤ) : ℂ) - ((n + (i₀ : ℤ) : ℤ) : ℂ) =
              (α + ((n + (i : ℤ) : ℤ) : ℂ)) - (α + ((n + (i₀ : ℤ) : ℤ) : ℂ)) := by ring
          rw [this, h0, hi₀, sub_self]
        exact sub_eq_zero.mp hsub
      have heq : n + (i : ℤ) = n + (i₀ : ℤ) := Int.cast_injective hcast
      omega
    · push Not at hhit
      exact ⟨0, fun i _ ↦ hhit i⟩
  obtain ⟨N₂, hN₂⟩ := hN₂_ex
  let N : ℕ := max (max N₁ N₂) 2
  let x : ℕ → IrreducibleHighestWeight φ := fun i ↦
    ⁅d (-(i : ℤ)) b, highestWeightVec φ⁆
  have hx_wt : ∀ i : ℕ,
      x i ∈ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - (i : ℂ)) := fun i ↦ by
    have h := lie_d_mem_weightSpace (n := -(i : ℤ)) (b := b) (highestWeightVec_mem_weightSpace φ)
    simpa [sub_eq_add_neg] using h
  have hx_ne : ∀ i : ℕ, N ≤ i → x i ≠ 0 := fun i hi hx0 ↦ by
    have hi1 : (0 : ℤ) < (i : ℤ) := by omega
    have hpos : ⁅d₁ B (i : ℤ), highestWeightVec φ⁆ = 0 := by
      rw [d₁_def]
      exact lie_pos_highestWeightVec φ (d_mem_posSubalgebra hi1 (1 : B))
    have hcalc : ⁅d₁ B (i : ℤ), x i⁆ =
        ((w / 12) * (i : ℂ) ^ 3 + (-2 * u - w / 12) * (i : ℂ)) • highestWeightVec φ := by
      dsimp [x]
      rw [leibniz_lie, hpos, lie_zero, add_zero, lie_d₁_d]
      simp only [add_neg_cancel, ↓reduceIte, smul_lie, add_lie]
      have hcc : (algebraMap ℚ ℂ (Virasoro.centralCoeff (i : ℤ))) =
          ((i : ℂ) ^ 3 - (i : ℂ)) / 12 := by
        rw [Virasoro.centralCoeff_def]
        simp only [map_div₀, map_sub, map_pow, map_ofNat, Int.cast_natCast, map_natCast]
      rw [hcc, lie_d_zero_highestWeightVec, lie_c_highestWeightVec,
        ← Int.cast_smul_eq_zsmul ℂ, smul_smul, smul_smul, ← add_smul]
      congr 1
      change (((-(i : ℤ) - (i : ℤ) : ℤ) : ℂ)) * u + (((i : ℂ) ^ 3 - (i : ℂ)) / 12) * w =
        (w / 12) * (i : ℂ) ^ 3 + (-2 * u - w / 12) * (i : ℂ)
      push_cast; ring
    rw [hx0, lie_zero] at hcalc
    have hcoeff0 : (w / 12) * (i : ℂ) ^ 3 + (-2 * u - w / 12) * (i : ℂ) = 0 :=
      smul_left_injective ℂ (highestWeightVec_ne_zero φ) (by simpa using hcalc.symm)
    exact hN₁ i (le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ _)) hi) hcoeff0
  have hv_ne : ∀ i : ℕ, N ≤ i → loopV B α β ψ (n + i) ≠ 0 := fun i hi ↦
    (loopV_ne_zero_iff α β ψ (n + i)).mpr fun ⟨hα, _⟩ ↦
      hN₂ i (le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ _)) hi) hα
  let W := weightSpace B (TensorIrreducibleModule B φ α β ψ) (phiD0 φ + α + n)
  let y : ℕ → W := fun k ↦
    ⟨x (N + k) ⊗ₜ[ℂ] loopV B α β ψ (n + (N + k : ℕ)), by
      have hwt := tmul_loopV_mem_weightSpace (α := α) (β := β) (ψ := ψ)
        (k := n + (N + k : ℕ)) (hx_wt (N + k))
      have heq : phiD0 φ + α + ((n + ((N + k : ℕ) : ℤ) - ((N + k : ℕ) : ℤ) : ℤ) : ℂ) =
          phiD0 φ + α + n := by
        push_cast; ring
      rwa [heq] at hwt⟩
  have hli : LinearIndependent ℂ y := by
    rw [linearIndependent_iff']
    intro s c hc k hk
    let M : ℕ := s.sup id
    let z : ℕ → IrreducibleHighestWeight φ := fun i ↦
      if _ : N ≤ i ∧ i - N ∈ s then c (i - N) • x i else 0
    have hsum_eq : ∑ i ∈ Finset.range (N + M + 1), z i ⊗ₜ[ℂ] loopV B α β ψ (n + i) = 0 := by
      have himg : (∑ m ∈ s.image (N + ·), z m ⊗ₜ[ℂ] loopV B α β ψ (n + m)) =
          ∑ k ∈ s, c k • (x (N + k) ⊗ₜ[ℂ] loopV B α β ψ (n + (N + k : ℕ))) := by
        rw [Finset.sum_image (fun a _ b _ h ↦ by omega)]
        refine Finset.sum_congr rfl fun k hk' ↦ ?_
        simp [z, hk', TensorProduct.smul_tmul']
      have hsub : (∑ i ∈ Finset.range (N + M + 1), z i ⊗ₜ[ℂ] loopV B α β ψ (n + i)) =
          ∑ k ∈ s, c k • (x (N + k) ⊗ₜ[ℂ] loopV B α β ψ (n + (N + k : ℕ))) := by
        rw [← himg]
        refine (Finset.sum_subset (fun m hm ↦ ?_) (fun i _ hi ↦ ?_)).symm
        · obtain ⟨k, hk', rfl⟩ := Finset.mem_image.mp hm
          exact Finset.mem_range.mpr (by
            have hle : k ≤ M := Finset.le_sup (f := id) hk'
            omega)
        · have hnot : ¬(N ≤ i ∧ i - N ∈ s) := fun ⟨hNi, hiN⟩ ↦
            hi (Finset.mem_image.mpr ⟨i - N, hiN, by omega⟩)
          simp [z, hnot]
      have hcoe : (∑ k ∈ s, c k • (x (N + k) ⊗ₜ[ℂ] loopV B α β ψ (n + (N + k : ℕ)))) =
          ((∑ k ∈ s, c k • y k : W) : TensorIrreducibleModule B φ α β ψ) := by
        simp [y]
      rw [hsub, hcoe, hc, Submodule.coe_zero]
    have hzero := (sum_tmul_loopV_eq_zero_iff (N + M) n z).mp hsum_eq (N + k)
      (Finset.mem_range.mpr (by
        have hle : k ≤ M := Finset.le_sup (f := id) hk
        omega))
      ((loopV_ne_zero_iff α β ψ (n + (N + k : ℕ))).mp (hv_ne (N + k) (by omega)))
    have hz_eq : z (N + k) = c k • x (N + k) := by simp [z, hk]
    rw [hz_eq] at hzero
    exact smul_left_injective ℂ (hx_ne (N + k) (by omega)) (by simpa using hzero)
  intro hfin
  exact Module.Finite.not_linearIndependent_of_infinite y hli

/-- Parameter shift isomorphism `V^φ_{α, β, ψ} ≃ V^φ_{α + m, β, ψ}` as `LoopVirasoro B`-modules. -/
noncomputable def tensorShiftEquiv (φ : Module.Dual ℂ (zeroSubalgebra B)) (α β : ℂ)
    (ψ : B →ₐ[ℂ] ℂ) (m : ℤ) :
    TensorIrreducibleModule B φ α β ψ ≃ₗ⁅ℂ,LoopVirasoro B⁆
      TensorIrreducibleModule B φ (α + m) β ψ where
  __ := LinearEquiv.lTensor (IrreducibleHighestWeight φ)
    (loopIrreducibleShiftEquiv α β ψ m).toLinearEquiv
  map_lie' {z t} := by
    let e := LinearEquiv.lTensor (IrreducibleHighestWeight φ)
      (loopIrreducibleShiftEquiv α β ψ m).toLinearEquiv
    change e ⁅z, t⁆ = ⁅z, e t⁆
    refine TensorProduct.inductionOn t (fun x y ↦ ?_) (fun t₁ t₂ h₁ h₂ ↦ by
      rw [lie_add, map_add, map_add, lie_add, h₁, h₂])
    simp only [e, TensorProduct.LieModule.lie_tmul_right, map_add, LinearEquiv.lTensor_tmul]
    congr 1
    exact congrArg (x ⊗ₜ[ℂ] ·)
      ((loopIrreducibleShiftEquiv α β ψ m).toLieModuleHom.map_lie z y)

@[simp] theorem tensorShiftEquiv_tmul (φ : Module.Dual ℂ (zeroSubalgebra B)) (α β : ℂ)
    (ψ : B →ₐ[ℂ] ℂ) (m : ℤ) (x : IrreducibleHighestWeight φ) (k : ℤ) :
    tensorShiftEquiv φ α β ψ m (x ⊗ₜ[ℂ] loopV B α β ψ k) =
      x ⊗ₜ[ℂ] loopV B (α + m) β ψ (k - m) := by
  change x ⊗ₜ[ℂ] loopIrreducibleShiftEquiv α β ψ m (loopV B α β ψ k) = _
  rw [loopIrreducible_shiftEquiv_loopV]

/-- Parameter duality isomorphism `V^φ_{α, 0, ψ} ≃ V^φ_{α, 1, ψ}` as `LoopVirasoro B`-modules. -/
noncomputable def tensorZeroEquivOne (φ : Module.Dual ℂ (zeroSubalgebra B)) (α : ℂ)
    (ψ : B →ₐ[ℂ] ℂ) :
    TensorIrreducibleModule B φ α 0 ψ ≃ₗ⁅ℂ,LoopVirasoro B⁆
      TensorIrreducibleModule B φ α 1 ψ where
  __ := LinearEquiv.lTensor (IrreducibleHighestWeight φ)
    (loopIrreducibleZeroEquivOne α ψ).toLinearEquiv
  map_lie' {z t} := by
    let e := LinearEquiv.lTensor (IrreducibleHighestWeight φ)
      (loopIrreducibleZeroEquivOne α ψ).toLinearEquiv
    change e ⁅z, t⁆ = ⁅z, e t⁆
    refine TensorProduct.inductionOn t (fun x y ↦ ?_) (fun t₁ t₂ h₁ h₂ ↦ by
      rw [lie_add, map_add, map_add, lie_add, h₁, h₂])
    simp only [e, TensorProduct.LieModule.lie_tmul_right, map_add, LinearEquiv.lTensor_tmul]
    congr 1
    exact congrArg (x ⊗ₜ[ℂ] ·)
      ((loopIrreducibleZeroEquivOne α ψ).toLieModuleHom.map_lie z y)

@[simp] theorem tensorZeroEquivOne_tmul (φ : Module.Dual ℂ (zeroSubalgebra B)) (α : ℂ)
    (ψ : B →ₐ[ℂ] ℂ) (x : IrreducibleHighestWeight φ) (k : ℤ) :
    tensorZeroEquivOne φ α ψ (x ⊗ₜ[ℂ] loopV B α 0 ψ k) =
      (α + k) • (x ⊗ₜ[ℂ] loopV B α 1 ψ k) := by
  change x ⊗ₜ[ℂ] loopIrreducibleZeroEquivOne α ψ (loopV B α 0 ψ k) = _
  rw [loopIrreducible_zeroEquivOne_loopV, TensorProduct.tmul_smul]

end TensorModule

end Papers.arxiv_2112_13525
