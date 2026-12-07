module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Sembach, Jan Pablo Burgard, Volker H.
   Schulz, "A Riemannian Newton Trust-Region Method for Fitting Gaussian Mixture Models",
   arXiv:2104.14957 (v2), https://arxiv.org/abs/2104.14957, DOI:
   https://doi.org/10.1007/s11222-021-10071-1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14957.LocalStrongConvexity
public import Papers.arxiv_2104_14957.TCg

/-!
# Tangent Space Inner Product, Finite-Step tCG Termination, and RTR Coupling

Equips $T_{(S, \eta)}\mathcal{M}$ (`RiemTangent`) with its intrinsic Riemannian inner product space
structure, constructs the self-adjoint negated Hessian operator `riemHessNegOp` matching
`riemHessOpNorm`, proves finite-step termination (`tcgRun_halted_of_finrank_le`), quadratic energy
(`tcgRun_inner_quad_le`), and boundary truncation (`tcgRun_truncated_imp_norm_eq`) invariants of
Algorithm 2 (`tcgRun`), and connects Algorithm 1 (`IsRTRSequence`) to unpreconditioned `tcgRun`
solves via `isRTRSequence_of_tcgRun`.
-/

@[expose] public section

namespace Papers.arxiv_2104_14957

open Filter Topology Matrix
open scoped Matrix Matrix.Norms.Operator

/-! ### Tangent Space Inner Product Structure and Self-Adjoint Hessian Operator -/

section RiemTangentSpace

/-- Tangent vector $\xi = (\xi_S, \xi_\eta) \in T_{(S, \eta)}\mathcal{M}$ at a point
$(S, \eta)$ with $S_j \succ 0$ for all $j \in \mathrm{Fin}\,K$. -/
structure RiemTangent {d K : ℕ} {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hS : IsReformulatedParam S) where
  /-- Underlying ambient pair $(\xi_S, \xi_\eta)$. -/
  val : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)
  /-- Symmetry of every matrix tangent component $\xi_{S_j} \in \mathbb{S}^{d+1}$. -/
  htan : IsTangentVec val.1

@[ext]
theorem RiemTangent.ext {d K : ℕ} {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {hS : IsReformulatedParam S} {u v : RiemTangent hS} (h : u.val = v.val) : u = v := by
  cases u; cases v; cases h; rfl

/-- Additive commutative group structure on `RiemTangent hS`. -/
@[instance_reducible]
def addCommGroupRiemTangent {d K : ℕ}
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hS : IsReformulatedParam S) : AddCommGroup (RiemTangent hS) where
  add u v := ⟨u.val + v.val, fun j ↦ (u.htan j).add (v.htan j)⟩
  zero := ⟨0, fun _ ↦ Matrix.isSymm_zero⟩
  neg u := ⟨-u.val, fun j ↦ (u.htan j).neg⟩
  sub u v := ⟨u.val - v.val, fun j ↦ (u.htan j).sub (v.htan j)⟩
  nsmul n u := ⟨n • u.val, fun j ↦ by
    ext a b
    simp only [Matrix.transpose_apply, Prod.smul_fst, Pi.smul_apply, Matrix.smul_apply]
    exact congrArg (n • ·) (congrFun (congrFun (u.htan j).eq b) a).symm⟩
  zsmul z u := ⟨z • u.val, fun j ↦ by
    ext a b
    simp only [Matrix.transpose_apply, Prod.smul_fst, Pi.smul_apply, Matrix.smul_apply]
    exact congrArg (z • ·) (congrFun (congrFun (u.htan j).eq b) a).symm⟩
  add_assoc _ _ _ := RiemTangent.ext (add_assoc _ _ _)
  zero_add _ := RiemTangent.ext (zero_add _)
  add_zero _ := RiemTangent.ext (add_zero _)
  neg_add_cancel _ := RiemTangent.ext (neg_add_cancel _)
  add_comm _ _ := RiemTangent.ext (add_comm _ _)
  sub_eq_add_neg _ _ := RiemTangent.ext (sub_eq_add_neg _ _)
  nsmul_zero := fun u ↦ RiemTangent.ext (zero_nsmul u.val)
  nsmul_succ := fun n u ↦ RiemTangent.ext (succ_nsmul u.val n)
  zsmul_zero' := fun u ↦ RiemTangent.ext (zero_zsmul u.val)
  zsmul_succ' := fun n u ↦ RiemTangent.ext (SubNegMonoid.zsmul_succ' n u.val)
  zsmul_neg' := fun n u ↦ RiemTangent.ext (SubNegMonoid.zsmul_neg' n u.val)

section RiemTangentModuleBuild

attribute [local instance] addCommGroupRiemTangent

/-- Real vector space structure on `RiemTangent hS`. -/
@[instance_reducible]
def moduleRiemTangent {d K : ℕ}
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hS : IsReformulatedParam S) :
    Module ℝ (RiemTangent hS) where
  smul c u := ⟨c • u.val, fun j ↦ (u.htan j).smul c⟩
  one_smul u := RiemTangent.ext (one_smul ℝ u.val)
  mul_smul a b u := RiemTangent.ext (mul_smul a b u.val)
  smul_zero c := RiemTangent.ext (smul_zero c)
  smul_add c u v := RiemTangent.ext (smul_add c u.val v.val)
  add_smul a b u := RiemTangent.ext (add_smul a b u.val)
  zero_smul u := RiemTangent.ext (zero_smul ℝ u.val)

end RiemTangentModuleBuild

section RiemTangentCoreBuild

attribute [local instance] addCommGroupRiemTangent moduleRiemTangent

/-- Inner product core on $T_{(S,\eta)}\mathcal{M}$ induced by the intrinsic Riemannian metric
`riemInner S`. -/
@[instance_reducible]
noncomputable def riemTangentCore {d K : ℕ}
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hS : IsReformulatedParam S) : InnerProductSpace.Core ℝ (RiemTangent hS) where
  inner u v := riemInner S u.val.1 v.val.1 u.val.2 v.val.2
  conj_inner_symm u v := by
    simpa only [starRingEnd_apply, star_trivial] using
      riemInner_symm hS v.htan u.htan v.val.2 u.val.2
  re_inner_nonneg u := riemInner_nonneg hS u.htan u.val.2
  definite u hu := RiemTangent.ext
    (Prod.ext ((riemInner_eq_zero_iff hS u.htan u.val.2).mp hu).1
      ((riemInner_eq_zero_iff hS u.htan u.val.2).mp hu).2)
  add_left u v w := by
    change riemInner S (u.val.1 + v.val.1) w.val.1 (u.val.2 + v.val.2) w.val.2 = _
    simp only [riemInner_def, spdInner_def, Pi.add_apply, Matrix.mul_add, trace_add, add_mul,
      Finset.sum_add_distrib]
    ring
  smul_left u v r := by
    change riemInner S (r • u.val.1) v.val.1 (r • u.val.2) v.val.2 = _
    simp only [riemInner_def, spdInner_def, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
      trace_smul, smul_eq_mul, RCLike.conj_to_real, mul_add, Finset.mul_sum, mul_assoc]

attribute [local instance] riemTangentCore

@[instance_reducible]
noncomputable instance instNormedAddCommGroupRiemTangent {d K : ℕ}
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hS : IsReformulatedParam S) : NormedAddCommGroup (RiemTangent hS) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (RiemTangent hS) _ _ _ (riemTangentCore hS)

@[instance_reducible]
noncomputable instance instInnerProductSpaceRiemTangent {d K : ℕ}
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hS : IsReformulatedParam S) : InnerProductSpace ℝ (RiemTangent hS) :=
  InnerProductSpace.ofCore (riemTangentCore hS).toCore

end RiemTangentCoreBuild

@[simp]
theorem riemTangent_add_val {d K : ℕ}
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {hS : IsReformulatedParam S}
    (u v : RiemTangent hS) : (u + v).val = u.val + v.val := rfl

@[simp]
theorem riemTangent_zero_val {d K : ℕ}
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {hS : IsReformulatedParam S} :
    (0 : RiemTangent hS).val = 0 := rfl

@[simp]
theorem riemTangent_neg_val {d K : ℕ}
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {hS : IsReformulatedParam S}
    (u : RiemTangent hS) : (-u).val = -u.val := rfl

@[simp]
theorem riemTangent_sub_val {d K : ℕ}
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {hS : IsReformulatedParam S}
    (u v : RiemTangent hS) : (u - v).val = u.val - v.val := rfl

@[simp]
theorem riemTangent_smul_val {d K : ℕ}
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {hS : IsReformulatedParam S}
    (c : ℝ) (u : RiemTangent hS) : (c • u).val = c • u.val := rfl

@[simp]
theorem riemTangent_inner_eq {d K : ℕ}
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {hS : IsReformulatedParam S}
    (u v : RiemTangent hS) :
    @inner ℝ (RiemTangent hS) _ u v = riemInner S u.val.1 v.val.1 u.val.2 v.val.2 := rfl

/-- The induced norm on `RiemTangent hS` equals `riemNorm S`. -/
theorem riemTangent_norm_eq {d K : ℕ} {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {hS : IsReformulatedParam S} (u : RiemTangent hS) :
    ‖u‖ = riemNorm S u.val.1 u.val.2 := by
  rw [← Real.sqrt_sq (norm_nonneg u), ← real_inner_self_eq_norm_sq, riemTangent_inner_eq]
  rfl

/-- Linear equivalence between `RiemTangent hS` and `tangentSubmodule d K`. -/
def riemTangentEquivSubmodule {d K : ℕ} {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hS : IsReformulatedParam S) : RiemTangent hS ≃ₗ[ℝ] tangentSubmodule d K where
  toFun u := ⟨u.val, u.htan⟩
  map_add' u v := by ext <;> simp
  map_smul' c u := by ext <;> simp
  invFun v := ⟨v.1, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFiniteDimensionalRiemTangent {d K : ℕ}
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hS : IsReformulatedParam S) : FiniteDimensional ℝ (RiemTangent hS) :=
  Module.Finite.equiv (riemTangentEquivSubmodule hS).symm

/-- Dimension of `RiemTangent hS` is independent of the base point $(S, \eta)$. -/
theorem finrank_riemTangent {d K : ℕ} {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hS : IsReformulatedParam S) :
    Module.finrank ℝ (RiemTangent hS) = Module.finrank ℝ (tangentSubmodule d K) :=
  (riemTangentEquivSubmodule hS).finrank_eq

/-- Whenever `1 ≤ K`, the tangent space `tangentSubmodule d K` has dimension at least `1`. -/
theorem finrank_tangentSubmodule_pos {d K : ℕ} (hK : 1 ≤ K) :
    1 ≤ Module.finrank ℝ (tangentSubmodule d K) := by
  have : NeZero K := ⟨by omega⟩
  let v : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) :=
    (fun j ↦ if j = 0 then 1 else 0, 0)
  have hv_mem : v ∈ tangentSubmodule d K := by
    intro j
    by_cases hj : j = 0
    · simp [v, hj, Matrix.isSymm_one]
    · simp [v, hj, Matrix.isSymm_zero]
  have hv_ne : (⟨v, hv_mem⟩ : tangentSubmodule d K) ≠ 0 := by
    intro h0
    have hval := congrArg Subtype.val h0
    have h00 := congrFun (congrFun (congrFun (congrArg Prod.fst hval) 0) 0) 0
    simp [v] at h00
  have : Nontrivial (tangentSubmodule d K) := ⟨⟨⟨v, hv_mem⟩, 0, hv_ne⟩⟩
  exact Module.finrank_pos

/-- The Riemannian gradient $\mathrm{grad}\,\hat{\mathcal{L}}_{\mathrm{pen}}(S, \eta)$
viewed as an element of `RiemTangent hS`. -/
noncomputable def riemGradVec {d K m : ℕ} (ρ β ζ : ℝ)
    {Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hΨ : Ψ.PosDef)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ) : RiemTangent hS :=
  ⟨riemGradPenalized ρ β ζ Ψ x S η,
   isTangentVec_riemGradPenalized ρ β ζ hΨ.isHermitian.eq x hS η⟩

@[simp]
theorem riemGradVec_val {d K m : ℕ} (ρ β ζ : ℝ)
    {Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hΨ : Ψ.PosDef)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ) :
    (riemGradVec ρ β ζ hΨ x hS η).val = riemGradPenalized ρ β ζ Ψ x S η := rfl

/-- Additivity of `riemHessPenalized` in the tangent vector argument. -/
theorem riemHessPenalized_add {d K m : ℕ} (hK : 1 ≤ K) (β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ)
    (ξS χS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (ξη χη : Fin (K - 1) → ℝ) :
    riemHessPenalized β ζ Ψ x S η (ξS + χS) (ξη + χη) =
      (fun l ↦ (riemHessPenalized β ζ Ψ x S η ξS ξη).1 l +
               (riemHessPenalized β ζ Ψ x S η χS χη).1 l,
       fun r ↦ (riemHessPenalized β ζ Ψ x S η ξS ξη).2 r +
               (riemHessPenalized β ζ Ψ x S η χS χη).2 r) := by
  have h1 := riemHessPenalized_eq_leviCivita hK (1 : ℝ) β ζ Ψ x hS η (ξS + χS) (ξη + χη)
  have h2 := riemHessPenalized_eq_leviCivita hK (1 : ℝ) β ζ Ψ x hS η ξS ξη
  have h3 := riemHessPenalized_eq_leviCivita hK (1 : ℝ) β ζ Ψ x hS η χS χη
  have hp : ((ξS + χS, ξη + χη) :
      (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) =
      (ξS, ξη) + (χS, χη) := rfl
  refine Prod.ext (funext fun l ↦ ?_) (funext fun r ↦ ?_)
  · dsimp only
    rw [h1.1 l, h2.1 l, h3.1 l, hp, map_add]
    ext a b
    simp only [Pi.add_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, add_mul, mul_add]
    ring
  · dsimp only
    rw [h1.2 r, h2.2 r, h3.2 r, hp, map_add]

theorem isTangentVec_neg_riemHess {d K m : ℕ} (β ζ : ℝ)
    {Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hΨ : Ψ.IsSymm)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ) (u : RiemTangent hS) :
    IsTangentVec (fun l ↦ -(riemHessPenalized β ζ Ψ x S η u.val.1 u.val.2).1 l) :=
  fun j ↦ (isTangentVec_riemHessPenalized β ζ hΨ x hS η u.htan u.val.2 j).neg

/-- Negated Riemannian Hessian operator
$H_\theta = -\mathrm{Hess}\,\hat{\mathcal{L}}_{\mathrm{pen}}(\theta)$
as a symmetric linear endomorphism on `RiemTangent hS`. -/
noncomputable def riemHessNegOp {d K m : ℕ} (hK : 1 ≤ K) (β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (hΨ : Ψ.IsSymm)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ) : RiemTangent hS →ₗ[ℝ] RiemTangent hS where
  toFun u :=
    ⟨let h := riemHessPenalized β ζ Ψ x S η u.val.1 u.val.2
     (fun l ↦ -h.1 l, fun r ↦ -h.2 r),
     isTangentVec_neg_riemHess β ζ hΨ x hS η u⟩
  map_add' u v := by
    refine RiemTangent.ext (Prod.ext (funext fun l ↦ ?_) (funext fun r ↦ ?_))
    · dsimp only
      rw [riemTangent_add_val, Prod.fst_add, Prod.snd_add, riemHessPenalized_add hK β ζ Ψ x hS η,
        riemTangent_add_val]
      ext a b
      simp only [Prod.fst_add, Pi.add_apply, Matrix.add_apply, Matrix.neg_apply]
      ring
    · dsimp only
      rw [riemTangent_add_val, Prod.fst_add, Prod.snd_add, riemHessPenalized_add hK β ζ Ψ x hS η,
        riemTangent_add_val]
      simp only [Prod.snd_add, Pi.add_apply]
      ring
  map_smul' c u := by
    refine RiemTangent.ext (Prod.ext (funext fun l ↦ ?_) (funext fun r ↦ ?_))
    · dsimp only [RingHom.id_apply]
      rw [riemTangent_smul_val, Prod.smul_fst, Prod.smul_snd, riemHessPenalized_smul,
        riemTangent_smul_val]
      ext a b
      simp only [Prod.smul_fst, Pi.smul_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
      ring
    · dsimp only [RingHom.id_apply]
      rw [riemTangent_smul_val, Prod.smul_fst, Prod.smul_snd, riemHessPenalized_smul,
        riemTangent_smul_val]
      simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      ring

@[simp]
theorem riemHessNegOp_val {d K m : ℕ} (hK : 1 ≤ K) (β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (hΨ : Ψ.IsSymm)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ) (u : RiemTangent hS) :
    (riemHessNegOp hK β ζ Ψ hΨ x hS η u).val =
      let h := riemHessPenalized β ζ Ψ x S η u.val.1 u.val.2
      (fun l ↦ -h.1 l, fun r ↦ -h.2 r) := rfl

/-- Self-adjointness of `riemHessNegOp` with respect to the Riemannian inner product. -/
theorem riemHessNegOp_symm {d K m : ℕ} (hK : 1 ≤ K) (β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (hΨ : Ψ.IsSymm)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ) (u v : RiemTangent hS) :
    @inner ℝ (RiemTangent hS) _ (riemHessNegOp hK β ζ Ψ hΨ x hS η u) v =
      @inner ℝ (RiemTangent hS) _ u (riemHessNegOp hK β ζ Ψ hΨ x hS η v) := by
  have hsym := riemInner_riemHessPenalized_symm hK β ζ Ψ x hS η u.val.1 v.val.1 u.val.2 v.val.2
  rw [riemTangent_inner_eq, riemTangent_inner_eq, riemHessNegOp_val, riemHessNegOp_val]
  dsimp only
  simp only [riemInner_def, spdInner_def, trace_neg, neg_mul, mul_neg, Finset.sum_neg_distrib]
    at hsym ⊢
  linarith

/-- The operator norm of `riemHessNegOp` as a continuous linear endomorphism on `RiemTangent hS`
equals `riemHessOpNorm β ζ Ψ x S η`. -/
theorem opNorm_riemHessNegOp_eq {d K m : ℕ} (hK : 1 ≤ K) (β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (hΨ : Ψ.IsSymm)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ) :
    ‖(riemHessNegOp hK β ζ Ψ hΨ x hS η).toContinuousLinearMap‖ = riemHessOpNorm β ζ Ψ x S η := by
  set H := (riemHessNegOp hK β ζ Ψ hΨ x hS η).toContinuousLinearMap
  let Vset : Set ℝ := { v : ℝ | ∃ ξS ξη, IsTangentVec ξS ∧ riemNorm S ξS ξη ≤ 1 ∧
    let h := riemHessPenalized β ζ Ψ x S η ξS ξη
    v = riemNorm S h.1 h.2 }
  have hH_norm : ∀ u : RiemTangent hS,
      ‖H u‖ = riemNorm S (riemHessPenalized β ζ Ψ x S η u.val.1 u.val.2).1
        (riemHessPenalized β ζ Ψ x S η u.val.1 u.val.2).2 := by
    intro u
    rw [riemTangent_norm_eq]
    simp only [H, LinearMap.coe_toContinuousLinearMap', riemHessNegOp_val, riemNorm_def,
      riemInner_def, spdInner_def, neg_neg, neg_mul, mul_neg]
  have hV_nonempty : Vset.Nonempty := ⟨0, 0, 0, fun _ ↦ Matrix.isSymm_zero, by
    simp [riemNorm_def, riemInner_def, spdInner_def], by
    simp [riemHessPenalized_def, riemHessReformulated_def, riemHessPen_def, hessCoeffA_def,
      hessTermC_def, fullEta_def, riemNorm_def, riemInner_def, spdInner_def]⟩
  have hV_bdd : ∀ v ∈ Vset, v ≤ ‖H‖ := by
    rintro v ⟨ξS, ξη, htan, hle1, rfl⟩
    let u : RiemTangent hS := ⟨(ξS, ξη), htan⟩
    have hu_le : ‖u‖ ≤ 1 := by rwa [riemTangent_norm_eq]
    have h1 := H.le_opNorm u
    have h2 : ‖H‖ * ‖u‖ ≤ ‖H‖ := mul_le_of_le_one_right (norm_nonneg H) hu_le
    rw [← hH_norm u]
    exact le_trans h1 h2
  have hsup_le : riemHessOpNorm β ζ Ψ x S η ≤ ‖H‖ := by
    rw [riemHessOpNorm_def]
    exact csSup_le hV_nonempty hV_bdd
  have hle_sup : ‖H‖ ≤ riemHessOpNorm β ζ Ψ x S η := by
    refine ContinuousLinearMap.opNorm_le_bound H (riemHessOpNorm_nonneg β ζ Ψ x S η) fun u ↦ ?_
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let w : RiemTangent hS := ‖u‖⁻¹ • u
      have hw_norm : ‖w‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
      have hw_mem : ‖H w‖ ∈ Vset := by
        refine ⟨w.val.1, w.val.2, w.htan, ?_, hH_norm w⟩
        rw [← riemTangent_norm_eq]
        exact hw_norm.le
      have hV_bdd' : BddAbove Vset := ⟨‖H‖, hV_bdd⟩
      have hHw_le : ‖H w‖ ≤ riemHessOpNorm β ζ Ψ x S η := by
        rw [riemHessOpNorm_def]; exact le_csSup hV_bdd' hw_mem
      have hHw_eq : ‖H w‖ = ‖u‖⁻¹ * ‖H u‖ := by
        simp only [w, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le)]
      rw [hHw_eq, inv_mul_le_iff₀ hu_pos] at hHw_le
      simpa [mul_comm] using hHw_le
  exact le_antisymm hle_sup hsup_le

end RiemTangentSpace

/-! ### Finite-Step Termination and Quadratic Energy Bound for tCG -/

section TCgTerminationAndEnergy

/-- Any family of nonzero vectors that are pairwise orthogonal with respect to a positive-definite
symmetric linear operator `M` is linearly independent. -/
theorem linearIndependent_of_inner_map_eq_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {M : V →ₗ[ℝ] V}
    (hM_pos : ∀ u : V, u ≠ 0 → 0 < @inner ℝ V _ u (M u))
    {n : ℕ} (r : Fin n → V)
    (hr_ne : ∀ i : Fin n, r i ≠ 0)
    (hr_orth : ∀ i j : Fin n, i ≠ j → @inner ℝ V _ (r i) (M (r j)) = 0) :
    LinearIndependent ℝ r := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hinner0 : @inner ℝ V _ (∑ j : Fin n, c j • r j) (M (r i)) = 0 := by
    rw [hc, inner_zero_left]
  rw [sum_inner] at hinner0
  have hsum_eq : (∑ j : Fin n, @inner ℝ V _ (c j • r j) (M (r i))) =
      c i * @inner ℝ V _ (r i) (M (r i)) := by
    rw [Finset.sum_eq_single i]
    · simp only [inner_smul_left, RCLike.conj_to_real]
    · intro j _ hji
      simp only [inner_smul_left, RCLike.conj_to_real, hr_orth j i hji, mul_zero]
    · intro hi_not
      exact absurd (Finset.mem_univ i) hi_not
  rw [hsum_eq] at hinner0
  exact (mul_eq_zero.mp hinner0).resolve_right (hM_pos (r i) (hr_ne i)).ne'

private structure TCgTraceInv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (prm : TCgParams) (H M : V →ₗ[ℝ] V) (g : V) (k : ℕ) : Prop where
  norm_s_le : ‖(tcgRun prm H M g k).s‖ ≤ prm.delta
  res_eq : (tcgRun prm H M g k).halted = false →
    (tcgRun prm H M g k).r = g + H (tcgRun prm H M g k).s
  z_eq : (tcgRun prm H M g k).halted = false →
    (tcgRun prm H M g k).z = M (tcgRun prm H M g k).r
  inner_rp : (tcgRun prm H M g k).halted = false →
    @inner ℝ V _ (tcgRun prm H M g k).r (tcgRun prm H M g k).p =
      -@inner ℝ V _ (tcgRun prm H M g k).r (tcgRun prm H M g k).z
  r_ne : (tcgRun prm H M g k).halted = false → (tcgRun prm H M g k).r ≠ 0
  r_orth_p : (tcgRun prm H M g k).halted = false → ∀ i < k,
    @inner ℝ V _ (tcgRun prm H M g k).r (tcgRun prm H M g i).p = 0
  r_orth : (tcgRun prm H M g k).halted = false → ∀ j < k,
    @inner ℝ V _ (tcgRun prm H M g k).r (M (tcgRun prm H M g j).r) = 0
  p_conj : (tcgRun prm H M g k).halted = false → ∀ j < k,
    @inner ℝ V _ (tcgRun prm H M g k).p (H (tcgRun prm H M g j).p) = 0
  inner_pHs : (tcgRun prm H M g k).halted = false →
    @inner ℝ V _ (tcgRun prm H M g k).p (H (tcgRun prm H M g k).s) = 0
  inner_rs : (tcgRun prm H M g k).halted = false →
    @inner ℝ V _ (tcgRun prm H M g k).r (tcgRun prm H M g k).s = 0
  quad_le : @inner ℝ V _ (tcgRun prm H M g k).s (H (tcgRun prm H M g k).s) ≤
    -@inner ℝ V _ g (tcgRun prm H M g k).s
  trunc_norm : (tcgRun prm H M g k).truncated = true →
    ‖(tcgRun prm H M g k).s‖ = prm.delta
  halted_step : (tcgRun prm H M g k).halted = true →
    tcgRun prm H M g (k + 1) = tcgRun prm H M g k

private lemma tcgRun_succ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (prm : TCgParams) (H M : V →ₗ[ℝ] V) (g : V) (n : ℕ) :
    tcgRun prm H M g (n + 1) = tcgStep prm H M ‖g‖ (tcgRun prm H M g n) := rfl

private lemma tcgRun_halted_step {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (prm : TCgParams) (H M : V →ₗ[ℝ] V) (g : V) {k : ℕ}
    (hk : (tcgRun prm H M g k).halted = true) :
    tcgRun prm H M g (k + 1) = tcgRun prm H M g k := by
  rw [tcgRun_succ, tcgStep_def]
  simp only [hk, ↓reduceIte]

private lemma tcgRun_halted_add {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (prm : TCgParams) (H M : V →ₗ[ℝ] V) (g : V) {k : ℕ}
    (hk : (tcgRun prm H M g k).halted = true) (d : ℕ) :
    (tcgRun prm H M g (k + d)).halted = true := by
  induction d with
  | zero => exact hk
  | succ d ih =>
    rw [← Nat.add_assoc, tcgRun_halted_step prm H M g ih]
    exact ih

private theorem tcgStep_relations {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (prm : TCgParams) {H M : V →ₗ[ℝ] V}
    (hH_pos : ∀ u : V, u ≠ 0 → 0 < @inner ℝ V _ u (H u))
    (hM_pos : ∀ u : V, u ≠ 0 → 0 < @inner ℝ V _ u (M u))
    (g : V) (m : ℕ)
    (hm_halt : (tcgRun prm H M g m).halted = false)
    (hm_r : (tcgRun prm H M g m).r ≠ 0)
    (hm_z : (tcgRun prm H M g m).z = M (tcgRun prm H M g m).r)
    (hm_rp : @inner ℝ V _ (tcgRun prm H M g m).r (tcgRun prm H M g m).p =
      -@inner ℝ V _ (tcgRun prm H M g m).r (tcgRun prm H M g m).z)
    (hm1_halt : (tcgRun prm H M g (m + 1)).halted = false) :
    ∃ (α β : ℝ), 0 < α ∧
      (tcgRun prm H M g (m + 1)).r = (tcgRun prm H M g m).r + α • H (tcgRun prm H M g m).p ∧
      (tcgRun prm H M g (m + 1)).p =
        -M (tcgRun prm H M g (m + 1)).r + β • (tcgRun prm H M g m).p := by
  set st := tcgRun prm H M g m
  have hrz_pos : 0 < @inner ℝ V _ st.r st.z := by rw [hm_z]; exact hM_pos st.r hm_r
  have hp_ne : st.p ≠ 0 := by
    intro hp0; rw [hp0, inner_zero_right] at hm_rp; linarith
  have hcurv_pos : 0 < @inner ℝ V _ st.p (H st.p) := hH_pos st.p hp_ne
  have hnot_curv : ¬ (@inner ℝ V _ st.p (H st.p) ≤ 0) := not_le.mpr hcurv_pos
  have hstep : tcgRun prm H M g (m + 1) = tcgStep prm H M ‖g‖ st := tcgRun_succ prm H M g m
  set alpha := @inner ℝ V _ st.r st.z / @inner ℝ V _ st.p (H st.p)
  have hnot_curv' : ¬ (@inner ℝ V _ st.p (H st.p) ≤ 0) := hnot_curv
  by_cases hbound : prm.delta < ‖st.s + alpha • st.p‖
  · have hbound' : prm.delta <
        ‖st.s + (@inner ℝ V _ st.r st.z / @inner ℝ V _ st.p (H st.p)) • st.p‖ := hbound
    exfalso
    rw [hstep, tcgStep_def] at hm1_halt
    simp only [hm_halt, Bool.false_eq_true, ↓reduceIte, hnot_curv', hbound'] at hm1_halt
    cases hm1_halt
  · have hbound' : ¬ prm.delta <
        ‖st.s + (@inner ℝ V _ st.r st.z / @inner ℝ V _ st.p (H st.p)) • st.p‖ := hbound
    refine ⟨alpha, @inner ℝ V _ (st.r + alpha • H st.p) (M (st.r + alpha • H st.p)) /
        @inner ℝ V _ st.r st.z, div_pos hrz_pos hcurv_pos, ?_, ?_⟩
    · rw [hstep, tcgStep_def]
      simp only [hm_halt, Bool.false_eq_true, ↓reduceIte, hnot_curv', hbound']
      rfl
    · rw [hstep, tcgStep_def]
      simp only [hm_halt, Bool.false_eq_true, ↓reduceIte, hnot_curv', hbound']
      rfl

private theorem tcgTraceInv_run {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (prm : TCgParams) {H M : V →ₗ[ℝ] V}
    (hH_symm : ∀ u v : V, @inner ℝ V _ (H u) v = @inner ℝ V _ u (H v))
    (hH_pos : ∀ u : V, u ≠ 0 → 0 < @inner ℝ V _ u (H u))
    (hM_symm : ∀ u v : V, @inner ℝ V _ (M u) v = @inner ℝ V _ u (M v))
    (hM_pos : ∀ u : V, u ≠ 0 → 0 < @inner ℝ V _ u (M u))
    (g : V) (N : ℕ) : ∀ k ≤ N, TCgTraceInv prm H M g k := by
  induction N with
  | zero =>
    intro k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    refine ⟨by simp only [tcgRun_def, Nat.repeat, norm_zero]; exact prm.hdelta.le,
      fun _ ↦ by simp [tcgRun_def, Nat.repeat],
      fun _ ↦ by simp [tcgRun_def, Nat.repeat],
      fun _ ↦ by simp [tcgRun_def, Nat.repeat],
      fun hh ↦ by simpa [tcgRun_def, Nat.repeat] using hh,
      fun _ i hi ↦ by omega,
      fun _ j hj ↦ by omega, fun _ j hj ↦ by omega,
      fun _ ↦ by simp [tcgRun_def, Nat.repeat],
      fun _ ↦ by simp [tcgRun_def, Nat.repeat],
      by simp only [tcgRun_def, Nat.repeat, inner_zero_left, inner_zero_right, neg_zero, le_refl],
      fun ht ↦ by simp [tcgRun_def, Nat.repeat] at ht,
      fun hh ↦ tcgRun_halted_step prm H M g hh⟩
  | succ N ih =>
    intro k hk
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · exact ih k (Nat.lt_succ_iff.mp hlt)
    · have ihk := ih N le_rfl
      have hstep_eq : tcgRun prm H M g (N + 1) =
          tcgStep prm H M ‖g‖ (tcgRun prm H M g N) := tcgRun_succ prm H M g N
      set st := tcgRun prm H M g N
      by_cases hhalt : st.halted = true
      · have hsame : tcgRun prm H M g (N + 1) = st := tcgRun_halted_step prm H M g hhalt
        refine ⟨hsame ▸ ihk.norm_s_le, fun h0 ↦ absurd h0 (by simp [hsame, hhalt]),
          fun h0 ↦ absurd h0 (by simp [hsame, hhalt]),
          fun h0 ↦ absurd h0 (by simp [hsame, hhalt]),
          fun h0 ↦ absurd h0 (by simp [hsame, hhalt]),
          fun h0 ↦ absurd h0 (by simp [hsame, hhalt]),
          fun h0 ↦ absurd h0 (by simp [hsame, hhalt]),
          fun h0 ↦ absurd h0 (by simp [hsame, hhalt]),
          fun h0 ↦ absurd h0 (by simp [hsame, hhalt]),
          fun h0 ↦ absurd h0 (by simp [hsame, hhalt]),
          hsame ▸ ihk.quad_le, hsame ▸ ihk.trunc_norm,
          fun h0 ↦ tcgRun_halted_step prm H M g h0⟩
      · have hhalt_f : st.halted = false := Bool.eq_false_iff.mpr hhalt
        have hr_ne : st.r ≠ 0 := ihk.r_ne hhalt_f
        have hz_eq : st.z = M st.r := ihk.z_eq hhalt_f
        have hrz_pos : 0 < @inner ℝ V _ st.r st.z := by
          rw [hz_eq]; exact hM_pos st.r hr_ne
        have hp_ne : st.p ≠ 0 := by
          intro hp0
          have h1 := ihk.inner_rp hhalt_f
          rw [hp0, inner_zero_right] at h1
          linarith
        have hcurv_pos : 0 < @inner ℝ V _ st.p (H st.p) := hH_pos st.p hp_ne
        set curv := @inner ℝ V _ st.p (H st.p)
        set rz := @inner ℝ V _ st.r st.z
        set alpha := rz / curv
        have halpha_pos : 0 < alpha := div_pos hrz_pos hcurv_pos
        have hnot_curv : ¬ (curv ≤ 0) := not_le.mpr hcurv_pos
        have hnot_curv' : ¬ (@inner ℝ V _ st.p (H st.p) ≤ 0) := hnot_curv
        have hr_eq : st.r = g + H st.s := ihk.res_eq hhalt_f
        have hinner_rp : @inner ℝ V _ st.r st.p = -rz := ihk.inner_rp hhalt_f
        have hinner_pHs : @inner ℝ V _ st.p (H st.s) = 0 := ihk.inner_pHs hhalt_f
        have hinner_rs : @inner ℝ V _ st.r st.s = 0 := ihk.inner_rs hhalt_f
        have hquad_line : ∀ t : ℝ, 0 ≤ t → t ≤ alpha →
            @inner ℝ V _ (st.s + t • st.p) (H (st.s + t • st.p)) ≤
              -@inner ℝ V _ g (st.s + t • st.p) := by
          intro t ht0 hta
          have h1 : @inner ℝ V _ (st.s + t • st.p) (H (st.s + t • st.p)) =
              @inner ℝ V _ st.s (H st.s) + 2 * t * @inner ℝ V _ st.p (H st.s) +
                t ^ 2 * curv := by
            simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
              inner_smul_right, RCLike.conj_to_real]
            rw [← hH_symm st.p st.s, real_inner_comm (H st.p) st.s]
            ring
          have h2 : @inner ℝ V _ g (st.s + t • st.p) =
              @inner ℝ V _ g st.s +
                t * (@inner ℝ V _ st.r st.p - @inner ℝ V _ st.p (H st.s)) := by
            have hg_eq : g = st.r - H st.s := eq_sub_of_add_eq hr_eq.symm
            rw [inner_add_right, inner_smul_right]
            congr 1
            rw [hg_eq, inner_sub_left, real_inner_comm (H st.s) st.p]
          rw [h1, h2, hinner_pHs, hinner_rp]
          have hrz_eq : alpha * curv = rz := div_mul_cancel₀ _ hcurv_pos.ne'
          have hrem : t ^ 2 * curv ≤ t * rz := by
            calc t ^ 2 * curv = t * (t * curv) := by ring
              _ ≤ t * (alpha * curv) := mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hta hcurv_pos.le) ht0
              _ = t * rz := by rw [hrz_eq]
          linarith [ihk.quad_le]
        by_cases hbound : prm.delta < ‖st.s + alpha • st.p‖
        · have hbound' : prm.delta <
              ‖st.s + (@inner ℝ V _ st.r st.z / @inner ℝ V _ st.p (H st.p)) • st.p‖ := hbound
          have hst1 : tcgRun prm H M g (N + 1) =
              { st with s := st.s + trBoundaryStep st.s st.p prm.delta • st.p,
                        halted := true, truncated := true } := by
            rw [hstep_eq, tcgStep_def]
            simp only [hhalt_f, Bool.false_eq_true, ↓reduceIte, hnot_curv', hbound']
          set tau := trBoundaryStep st.s st.p prm.delta
          have htau_nonneg : 0 ≤ tau := trBoundaryStep_nonneg ihk.norm_s_le prm.hdelta.le hp_ne
          have hnorm_eq : ‖st.s + tau • st.p‖ = prm.delta :=
            norm_add_trBoundaryStep_smul ihk.norm_s_le prm.hdelta.le hp_ne
          have htau_lt : tau < alpha := by
            by_contra hge
            have hle : alpha ≤ tau := not_lt.mp hge
            have hpos_ratio : 0 < alpha / tau := div_pos halpha_pos (lt_of_lt_of_le halpha_pos hle)
            have hratio_le : alpha / tau ≤ 1 := (div_le_one (lt_of_lt_of_le halpha_pos hle)).mpr hle
            have hs_conv : st.s + alpha • st.p =
                (1 - alpha / tau) • st.s + (alpha / tau) • (st.s + tau • st.p) := by
              have htau_ne : tau ≠ 0 := (lt_of_lt_of_le halpha_pos hle).ne'
              rw [smul_add, smul_smul, div_mul_cancel₀ _ htau_ne, ← add_assoc, ← add_smul,
                sub_add_cancel, one_smul]
            have hnorm_le : ‖st.s + alpha • st.p‖ ≤ prm.delta := by
              calc ‖st.s + alpha • st.p‖
                  ≤ ‖(1 - alpha / tau) • st.s‖ + ‖(alpha / tau) • (st.s + tau • st.p)‖ := by
                    rw [hs_conv]; exact norm_add_le _ _
                _ = (1 - alpha / tau) * ‖st.s‖ + (alpha / tau) * ‖st.s + tau • st.p‖ := by
                    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hratio_le),
                      Real.norm_of_nonneg hpos_ratio.le]
                _ ≤ (1 - alpha / tau) * prm.delta + (alpha / tau) * prm.delta := by
                    rw [hnorm_eq]
                    exact add_le_add (mul_le_mul_of_nonneg_left ihk.norm_s_le
                      (sub_nonneg.mpr hratio_le)) le_rfl
                _ = prm.delta := by ring
            linarith
          refine ⟨by rw [hst1]; exact hnorm_eq.le, fun h0 ↦ by simp [hst1] at h0,
            fun h0 ↦ by simp [hst1] at h0, fun h0 ↦ by simp [hst1] at h0,
            fun h0 ↦ by simp [hst1] at h0, fun h0 ↦ by simp [hst1] at h0,
            fun h0 ↦ by simp [hst1] at h0, fun h0 ↦ by simp [hst1] at h0,
            fun h0 ↦ by simp [hst1] at h0, fun h0 ↦ by simp [hst1] at h0,
            by rw [hst1]; exact hquad_line tau htau_nonneg htau_lt.le,
            fun _ ↦ by rw [hst1]; exact hnorm_eq,
            fun h0 ↦ tcgRun_halted_step prm H M g h0⟩
        · have hbound' : ¬ prm.delta <
              ‖st.s + (@inner ℝ V _ st.r st.z / @inner ℝ V _ st.p (H st.p)) • st.p‖ := hbound
          set sNext := st.s + alpha • st.p
          set rNext := st.r + alpha • H st.p
          set zNext := M rNext
          set rzNext := @inner ℝ V _ rNext zNext
          set beta := rzNext / rz
          set pNext := -zNext + beta • st.p
          set stop := decide (‖rNext‖ ≤ ‖g‖ * min (‖g‖ ^ prm.exponent) prm.kappa)
          have hst1 : tcgRun prm H M g (N + 1) =
              { s := sNext, r := rNext, z := zNext, p := pNext,
                halted := stop, truncated := false } := by
            rw [hstep_eq, tcgStep_def]
            simp only [hhalt_f, Bool.false_eq_true, ↓reduceIte, hnot_curv']
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbound']
          have hrNext_orth_p : @inner ℝ V _ rNext st.p = 0 := by
            dsimp only [rNext]
            rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hinner_rp, real_inner_comm]
            have hrz_eq : alpha * curv = rz := div_mul_cancel₀ _ hcurv_pos.ne'
            linarith
          have hrNext_orth_p_all : ∀ i ≤ N,
              @inner ℝ V _ rNext (tcgRun prm H M g i).p = 0 := by
            intro i hi
            rcases Nat.eq_or_lt_of_le hi with heq | hlt
            · rw [heq]; exact hrNext_orth_p
            · dsimp only [rNext]
              rw [inner_add_left, inner_smul_left, RCLike.conj_to_real,
                ihk.r_orth_p hhalt_f i hlt, hH_symm, ihk.p_conj hhalt_f i hlt, mul_zero, add_zero]
          have hnot_halt_le : ∀ m ≤ N, (tcgRun prm H M g m).halted = false := by
            intro m hm
            by_contra hmh
            have hmh_t : (tcgRun prm H M g m).halted = true := Bool.eq_true_of_not_eq_false hmh
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
            rw [tcgRun_halted_add prm H M g hmh_t d] at hhalt_f
            cases hhalt_f
          have hrNext_orth_r_all : ∀ j ≤ N,
              @inner ℝ V _ rNext (M (tcgRun prm H M g j).r) = 0 := by
            intro j hj
            rcases j with _ | j'
            · have hp0 : M (tcgRun prm H M g 0).r = -(tcgRun prm H M g 0).p := by
                simp [tcgRun_def, Nat.repeat]
              rw [hp0, inner_neg_right, hrNext_orth_p_all 0 (Nat.zero_le N), neg_zero]
            · have hj'_ih := ih j' (by omega)
              have hj'_halt := hnot_halt_le j' (by omega)
              have hj1_halt := hnot_halt_le (j' + 1) hj
              obtain ⟨_, βj, _, _, hp_rel⟩ := tcgStep_relations prm hH_pos hM_pos g j'
                hj'_halt (hj'_ih.r_ne hj'_halt) (hj'_ih.z_eq hj'_halt) (hj'_ih.inner_rp hj'_halt)
                hj1_halt
              have hMr : M (tcgRun prm H M g (j' + 1)).r =
                  -(tcgRun prm H M g (j' + 1)).p + βj • (tcgRun prm H M g j').p := by
                rw [hp_rel]; abel
              rw [hMr, inner_add_right, inner_neg_right, inner_smul_right,
                hrNext_orth_p_all (j' + 1) hj, hrNext_orth_p_all j' (by omega),
                neg_zero, mul_zero, add_zero]
          have hpNext_conj_all : ∀ j ≤ N,
              @inner ℝ V _ pNext (H (tcgRun prm H M g j).p) = 0 := by
            intro j hj
            dsimp only [pNext]
            rw [inner_add_left, inner_neg_left, inner_smul_left, RCLike.conj_to_real]
            rcases Nat.eq_or_lt_of_le hj with heq | hlt
            · rw [heq]
              have h1 : @inner ℝ V _ zNext (H st.p) =
                  @inner ℝ V _ rNext (M (H st.p)) := hM_symm rNext (H st.p)
              have hHp : H st.p = alpha⁻¹ • (rNext - st.r) := by
                dsimp only [rNext]
                rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ halpha_pos.ne', one_smul]
              have h2 : @inner ℝ V _ rNext (M (H st.p)) = alpha⁻¹ * rzNext := by
                rw [hHp, map_smul, map_sub, inner_smul_right, inner_sub_right,
                  hrNext_orth_r_all N le_rfl, sub_zero]
              have h3 : beta * curv = alpha⁻¹ * rzNext := by
                dsimp only [beta, alpha, curv, rz]
                field_simp [hrz_pos.ne', hcurv_pos.ne']
              rw [h1, h2, h3]; ring
            · have hj_ih := ih j (by omega)
              have hj_halt := hnot_halt_le j (by omega)
              have hj1_halt := hnot_halt_le (j + 1) (by omega)
              obtain ⟨αj, _, hαj_pos, hr_rel, _⟩ := tcgStep_relations prm hH_pos hM_pos g j
                hj_halt (hj_ih.r_ne hj_halt) (hj_ih.z_eq hj_halt) (hj_ih.inner_rp hj_halt)
                hj1_halt
              have hHp : H (tcgRun prm H M g j).p =
                  αj⁻¹ • ((tcgRun prm H M g (j + 1)).r - (tcgRun prm H M g j).r) := by
                rw [hr_rel, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hαj_pos.ne', one_smul]
              have h1 : @inner ℝ V _ zNext (H (tcgRun prm H M g j).p) = 0 := by
                rw [hM_symm, hHp, map_smul, map_sub, inner_smul_right, inner_sub_right,
                  hrNext_orth_r_all (j + 1) (by omega), hrNext_orth_r_all j (by omega),
                  sub_self, mul_zero]
              rw [h1, ihk.p_conj hhalt_f j hlt, neg_zero, mul_zero, add_zero]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hst1]; exact not_lt.mp hbound
          · intro _; rw [hst1]; dsimp only [sNext, rNext]; rw [hr_eq, map_add, map_smul]; abel
          · intro _; rw [hst1]
          · intro _; rw [hst1]; dsimp only [pNext]
            rw [inner_add_right, inner_neg_right, inner_smul_right, hrNext_orth_p,
              mul_zero, add_zero]
          · intro hstop
            rw [hst1] at hstop
            dsimp only [stop] at hstop
            rw [decide_eq_false_iff_not] at hstop
            intro hr0
            apply hstop
            have hr0' : rNext = 0 := by rwa [hst1] at hr0
            rw [hr0', norm_zero]
            exact mul_nonneg (norm_nonneg g)
              (le_min (Real.rpow_nonneg (norm_nonneg g) _) prm.hkappa.le)
          · intro _ i hi; rw [hst1]; exact hrNext_orth_p_all i (Nat.lt_succ_iff.mp hi)
          · intro _ j hj; rw [hst1]; exact hrNext_orth_r_all j (Nat.lt_succ_iff.mp hj)
          · intro _ j hj; rw [hst1]; exact hpNext_conj_all j (Nat.lt_succ_iff.mp hj)
          · intro _; rw [hst1]; dsimp only [sNext]
            rw [map_add, map_smul, inner_add_right, inner_smul_right,
              hpNext_conj_all N le_rfl, mul_zero, add_zero]
            dsimp only [pNext]
            rw [inner_add_left, inner_neg_left, inner_smul_left, RCLike.conj_to_real,
              ihk.inner_pHs hhalt_f, mul_zero, add_zero, hM_symm]
            have hHs : H st.s = st.r - (tcgRun prm H M g 0).r := by
              have hg0 : (tcgRun prm H M g 0).r = g := by simp [tcgRun_def, Nat.repeat]
              rw [hg0]; exact eq_sub_of_add_eq' hr_eq.symm
            rw [hHs, map_sub, inner_sub_right, hrNext_orth_r_all N le_rfl,
              hrNext_orth_r_all 0 (Nat.zero_le N), sub_self, neg_zero]
          · intro _; rw [hst1]; dsimp only [sNext]
            rw [inner_add_right, inner_smul_right, hrNext_orth_p, mul_zero, add_zero]
            dsimp only [rNext]
            rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hinner_rs,
              hH_symm, hinner_pHs, mul_zero, add_zero]
          · rw [hst1]; exact hquad_line alpha halpha_pos.le le_rfl
          · intro ht; rw [hst1] at ht; cases ht
          · intro hstop; exact tcgRun_halted_step prm H M g hstop

/-- Finite-step termination of preconditioned tCG in a finite-dimensional real inner product
space: for any symmetric positive-definite `H, M` and `n ≥ Module.finrank ℝ V`,
`(tcgRun prm H M g n).halted = true`. -/
theorem tcgRun_halted_of_finrank_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (prm : TCgParams) {H M : V →ₗ[ℝ] V}
    (hH_symm : ∀ u v : V, @inner ℝ V _ (H u) v = @inner ℝ V _ u (H v))
    (hH_pos : ∀ u : V, u ≠ 0 → 0 < @inner ℝ V _ u (H u))
    (hM_symm : ∀ u v : V, @inner ℝ V _ (M u) v = @inner ℝ V _ u (M v))
    (hM_pos : ∀ u : V, u ≠ 0 → 0 < @inner ℝ V _ u (M u))
    (g : V) {n : ℕ} (hn : Module.finrank ℝ V ≤ n) :
    (tcgRun prm H M g n).halted = true := by
  by_contra hnot
  have hhalt_n : (tcgRun prm H M g n).halted = false := Bool.eq_false_iff.mpr hnot
  have hinv := tcgTraceInv_run prm hH_symm hH_pos hM_symm hM_pos g n
  have hhalt_all : ∀ k ≤ n, (tcgRun prm H M g k).halted = false := by
    intro k hk
    by_contra hkh
    have hkh_t : (tcgRun prm H M g k).halted = true := Bool.eq_true_of_not_eq_false hkh
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [tcgRun_halted_add prm H M g hkh_t d] at hhalt_n
    cases hhalt_n
  let rFam : Fin (n + 1) → V := fun i ↦ (tcgRun prm H M g i.1).r
  have hr_ne : ∀ i : Fin (n + 1), rFam i ≠ 0 :=
    fun i ↦ (hinv i.1 (Nat.lt_succ_iff.mp i.2)).r_ne (hhalt_all i.1 (Nat.lt_succ_iff.mp i.2))
  have hr_orth : ∀ i j : Fin (n + 1), i ≠ j → @inner ℝ V _ (rFam i) (M (rFam j)) = 0 := by
    intro i j hij
    rcases Nat.lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · rw [← hM_symm, real_inner_comm]
      exact (hinv j.1 (Nat.lt_succ_iff.mp j.2)).r_orth
        (hhalt_all j.1 (Nat.lt_succ_iff.mp j.2)) i.1 hlt
    · exact absurd (Fin.ext heq) hij
    · exact (hinv i.1 (Nat.lt_succ_iff.mp i.2)).r_orth
        (hhalt_all i.1 (Nat.lt_succ_iff.mp i.2)) j.1 hgt
  have hli : LinearIndependent ℝ rFam :=
    linearIndependent_of_inner_map_eq_zero hM_pos rFam hr_ne hr_orth
  have hcard := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hcard
  omega

/-- Quadratic energy bound for `tcgRun`: the step `s = (tcgRun prm H M g n).s` satisfies
$\langle s, H s \rangle \le -\langle g, s \rangle$, so the predicted model decrease satisfies
$m(0) - m(s) \ge \frac{1}{2} \langle s, H s \rangle$. -/
theorem tcgRun_inner_quad_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (prm : TCgParams) {H M : V →ₗ[ℝ] V}
    (hH_symm : ∀ u v : V, @inner ℝ V _ (H u) v = @inner ℝ V _ u (H v))
    (hH_pos : ∀ u : V, u ≠ 0 → 0 < @inner ℝ V _ u (H u))
    (hM_symm : ∀ u v : V, @inner ℝ V _ (M u) v = @inner ℝ V _ u (M v))
    (hM_pos : ∀ u : V, u ≠ 0 → 0 < @inner ℝ V _ u (M u))
    (g : V) (n : ℕ) :
    (1 / 2 : ℝ) * @inner ℝ V _ (tcgRun prm H M g n).s (H (tcgRun prm H M g n).s) ≤
      tcgQuadModel g H 0 - tcgQuadModel g H (tcgRun prm H M g n).s := by
  have hquad := (tcgTraceInv_run prm hH_symm hH_pos hM_symm hM_pos g n n le_rfl).quad_le
  have hm0 : tcgQuadModel g H 0 = 0 := by simp [tcgQuadModel_def]
  rw [hm0, zero_sub]
  simp only [tcgQuadModel_def]
  linarith

/-- Whenever `tcgRun` sets `truncated = true` with positive-definite `H, M`, the step lands
strictly on the trust-region boundary `‖s‖ = prm.delta`. -/
theorem tcgRun_truncated_imp_norm_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (prm : TCgParams) {H M : V →ₗ[ℝ] V}
    (hH_symm : ∀ u v : V, @inner ℝ V _ (H u) v = @inner ℝ V _ u (H v))
    (hH_pos : ∀ u : V, u ≠ 0 → 0 < @inner ℝ V _ u (H u))
    (hM_symm : ∀ u v : V, @inner ℝ V _ (M u) v = @inner ℝ V _ u (M v))
    (hM_pos : ∀ u : V, u ≠ 0 → 0 < @inner ℝ V _ u (M u))
    (g : V) (n : ℕ) (htrunc : (tcgRun prm H M g n).truncated = true) :
    ‖(tcgRun prm H M g n).s‖ = prm.delta :=
  (tcgTraceInv_run prm hH_symm hH_pos hM_symm hM_pos g n n le_rfl).trunc_norm htrunc

/-- An Algorithm 1 trajectory whose subproblem steps `(sSSeq t, sηSeq t)` are generated by `n ≥ 1`
steps of unpreconditioned `tcgRun` satisfies `IsRTRSequence` with Cauchy constant
`cCauchy = 1 / 2`. -/
theorem isRTRSequence_of_tcgRun {d K m : ℕ} (hK : 1 ≤ K) (p : RTRParams)
    (ρ β ζ : ℝ) {Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hΨ : Ψ.PosDef)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    (SSeq : ℕ → Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (ηSeq : ℕ → Fin (K - 1) → ℝ) (deltaSeq : ℕ → ℝ)
    (sSSeq : ℕ → Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (sηSeq : ℕ → Fin (K - 1) → ℝ)
    (hdelta0 : deltaSeq 0 = p.delta0) (hS0 : IsReformulatedParam (SSeq 0))
    (tcgPrm : ℕ → TCgParams) (htcg_delta : ∀ t : ℕ, (tcgPrm t).delta = deltaSeq t)
    (nSteps : ℕ → ℕ) (hnSteps : ∀ t : ℕ, 1 ≤ nSteps t)
    (htcg_step : ∀ (t : ℕ) (hS_t : IsReformulatedParam (SSeq t)),
      let gNeg : RiemTangent hS_t := -riemGradVec ρ β ζ hΨ x hS_t (ηSeq t)
      let st := tcgRun (tcgPrm t)
        (riemHessNegOp hK β ζ Ψ hΨ.isHermitian.eq x hS_t (ηSeq t))
        LinearMap.id gNeg (nSteps t)
      (sSSeq t, sηSeq t) = st.s.val)
    (hupd : ∀ t : ℕ,
      let g := riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)
      let negGS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun l ↦ -g.1 l
      let negGη : Fin (K - 1) → ℝ := fun r ↦ -g.2 r
      let h := riemHessPenalized β ζ Ψ x (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t)
      let negHS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun l ↦ -h.1 l
      let negHη : Fin (K - 1) → ℝ := fun r ↦ -h.2 r
      let fCur := -penalizedLogLik ρ β ζ Ψ x (SSeq t) (ηSeq t)
      let ms := rtrQuadModel fCur (SSeq t) negGS negHS (sSSeq t) negGη negHη (sηSeq t)
      let predRed := fCur - ms
      let nextCand := expRetraction (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t)
      let fNext := -penalizedLogLik ρ β ζ Ψ x nextCand.1 nextCand.2
      let rhoT := if predRed = 0 then 0 else (fCur - fNext) / predRed
      (deltaSeq (t + 1) =
        if rhoT < p.omega1 then p.tau1 * deltaSeq t
        else if p.omega2 < rhoT ∧ riemNorm (SSeq t) (sSSeq t) (sηSeq t) = deltaSeq t then
          min (p.tau2 * deltaSeq t) p.deltaBar
        else deltaSeq t) ∧
      ((SSeq (t + 1), ηSeq (t + 1)) =
        if p.rhoPrime < rhoT then nextCand else (SSeq t, ηSeq t))) :
    IsRTRSequence p ρ β ζ Ψ x (1 / 2) SSeq ηSeq deltaSeq sSSeq sηSeq := by
  let hΨ_symm : Ψ.IsSymm := hΨ.isHermitian.eq
  have hS_all : ∀ t : ℕ, IsReformulatedParam (SSeq t) := by
    intro t
    induction t with
    | zero => exact hS0
    | succ k ih =>
      have hs_eq := htcg_step k ih
      set st := tcgRun (tcgPrm k)
        (riemHessNegOp hK β ζ Ψ hΨ_symm x ih (ηSeq k))
        LinearMap.id (-riemGradVec ρ β ζ hΨ x ih (ηSeq k)) (nSteps k)
      have htan : IsTangentVec (sSSeq k) := by
        have h1 : sSSeq k = st.s.val.1 := congrArg Prod.fst hs_eq
        rw [h1]; exact st.s.htan
      have hnext := (hupd k).2
      by_cases hacc : p.rhoPrime <
        (let g := riemGradPenalized ρ β ζ Ψ x (SSeq k) (ηSeq k)
         let h := riemHessPenalized β ζ Ψ x (SSeq k) (ηSeq k) (sSSeq k) (sηSeq k)
         let fCur := -penalizedLogLik ρ β ζ Ψ x (SSeq k) (ηSeq k)
         let ms := rtrQuadModel fCur (SSeq k) (fun l ↦ -g.1 l) (fun l ↦ -h.1 l) (sSSeq k)
           (fun r ↦ -g.2 r) (fun r ↦ -h.2 r) (sηSeq k)
         let predRed := fCur - ms
         let nextCand := expRetraction (SSeq k) (ηSeq k) (sSSeq k) (sηSeq k)
         let fNext := -penalizedLogLik ρ β ζ Ψ x nextCand.1 nextCand.2
         if predRed = 0 then 0 else (fCur - fNext) / predRed)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hacc h] at hnext
        have hS1 : SSeq (k + 1) = (expRetraction (SSeq k) (ηSeq k) (sSSeq k) (sηSeq k)).1 :=
          congrArg Prod.fst hnext
        rw [hS1]
        exact posDef_expRetraction ih (ηSeq k) htan (sηSeq k)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hacc] at hnext
        have hS1 : SSeq (k + 1) = SSeq k := congrArg Prod.fst hnext
        rwa [hS1]
  refine ⟨by norm_num, hdelta0, fun t ↦ ?_⟩
  have hS_t := hS_all t
  let gVec : RiemTangent hS_t := riemGradVec ρ β ζ hΨ x hS_t (ηSeq t)
  let gNeg : RiemTangent hS_t := -gVec
  let H_t := (riemHessNegOp hK β ζ Ψ hΨ_symm x hS_t (ηSeq t)).toContinuousLinearMap
  let st := tcgRun (tcgPrm t) H_t.toLinearMap LinearMap.id gNeg (nSteps t)
  have hs_eq : (sSSeq t, sηSeq t) = st.s.val := htcg_step t hS_t
  have hsS_eq : sSSeq t = st.s.val.1 := congrArg Prod.fst hs_eq
  have hsη_eq : sηSeq t = st.s.val.2 := congrArg Prod.snd hs_eq
  have htan : IsTangentVec (sSSeq t) := by rw [hsS_eq]; exact st.s.htan
  have hM_pos : ∀ u : RiemTangent hS_t,
      u ≠ 0 → 0 < @inner ℝ (RiemTangent hS_t) _ u ((LinearMap.id (R := ℝ)) u) :=
    fun u hu ↦ real_inner_self_pos.mpr hu
  have hnorm_le : riemNorm (SSeq t) (sSSeq t) (sηSeq t) ≤ deltaSeq t := by
    have h1 := tcgRun_norm_le (tcgPrm t) (H := H_t.toLinearMap) hM_pos gNeg (nSteps t)
    rwa [riemTangent_norm_eq, ← hsS_eq, ← hsη_eq, htcg_delta t] at h1
  have hcauchy := tcgRun_cauchy_decrease (tcgPrm t) H_t
    (riemHessNegOp_symm hK β ζ Ψ hΨ_symm x hS_t (ηSeq t)) gNeg (hnSteps t)
  have hgNeg_norm : ‖gNeg‖ =
      riemNorm (SSeq t) (fun l ↦ -(riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)).1 l)
        (fun r ↦ -(riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)).2 r) := by
    rw [riemTangent_norm_eq]
    simp only [gNeg, gVec, riemTangent_neg_val, riemGradVec_val]
    rfl
  have hop_eq : ‖H_t‖ = riemHessOpNorm β ζ Ψ x (SSeq t) (ηSeq t) :=
    opNorm_riemHessNegOp_eq hK β ζ Ψ hΨ_symm x hS_t (ηSeq t)
  have hpred_eq :
      tcgQuadModel gNeg H_t.toLinearMap 0 - tcgQuadModel gNeg H_t.toLinearMap st.s =
      -penalizedLogLik ρ β ζ Ψ x (SSeq t) (ηSeq t) -
        rtrQuadModel (-penalizedLogLik ρ β ζ Ψ x (SSeq t) (ηSeq t)) (SSeq t)
          (fun l ↦ -(riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)).1 l)
          (fun l ↦ -(riemHessPenalized β ζ Ψ x (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t)).1 l)
          (sSSeq t) (fun r ↦ -(riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)).2 r)
          (fun r ↦ -(riemHessPenalized β ζ Ψ x (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t)).2 r)
          (sηSeq t) := by
    simp only [tcgQuadModel_def, inner_zero_right, inner_zero_left, rtrQuadModel_def]
    have hg_in : @inner ℝ (RiemTangent hS_t) _ gNeg st.s =
        riemInner (SSeq t) (fun l ↦ -(riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)).1 l)
          (sSSeq t) (fun r ↦ -(riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)).2 r) (sηSeq t) := by
      rw [riemTangent_inner_eq, hsS_eq, hsη_eq]
      simp only [gNeg, gVec, riemTangent_neg_val, riemGradVec_val]
      rfl
    have hH_in : @inner ℝ (RiemTangent hS_t) _ st.s (H_t.toLinearMap st.s) =
        riemInner (SSeq t)
          (fun l ↦ -(riemHessPenalized β ζ Ψ x (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t)).1 l)
          (sSSeq t)
          (fun r ↦ -(riemHessPenalized β ζ Ψ x (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t)).2 r)
          (sηSeq t) := by
      rw [riemTangent_inner_eq,
        show H_t.toLinearMap st.s = riemHessNegOp hK β ζ Ψ hΨ_symm x hS_t (ηSeq t) st.s from rfl,
        riemHessNegOp_val]
      dsimp only
      rw [hsS_eq, hsη_eq]
      exact riemInner_symm hS_t st.s.htan
        (isTangentVec_neg_riemHess β ζ hΨ_symm x hS_t (ηSeq t) st.s)
        st.s.val.2 _
    rw [hg_in, hH_in]; ring
  rw [htcg_delta t, hgNeg_norm, hop_eq, hpred_eq] at hcauchy
  exact ⟨hS_t, htan, hnorm_le, hcauchy, (hupd t).1, (hupd t).2⟩

end TCgTerminationAndEnergy

end Papers.arxiv_2104_14957
