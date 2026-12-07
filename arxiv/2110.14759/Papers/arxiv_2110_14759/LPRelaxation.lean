module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Đ. Khuê Lê-Huu, Karteek Alahari,
   "Regularized Frank-Wolfe for Dense CRFs: Generalizing Mean Field and Beyond",
   arXiv:2110.14759 (v2), https://arxiv.org/abs/2110.14759. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_14759.Instantiations

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# MAP LP Relaxation, Local Polytope, and Entropic Frank-Wolfe Special Cases

Formalization of the MAP LP relaxation from Lê-Huu and Alahari (`arXiv:2110.14759v2`, Section 3.4,
Appendix A.2, and Appendix A.4 Table 4 Rows 8–11), including Meshi et al.'s local-consistency
quadratic regularizer, Bethe and tree-reweighted (TRW) entropy approximations (both interior
smoothness and boundary non-differentiability at discrete vertices of a connected 2-node, 1-edge
CRF), and Tang et al.'s globally `C^1` semi-concave smoothed entropy `H̃_η^ρ`. All results hold
under standard Lean axioms.

## Main declarations

- **LP relaxation & local polytope**: `LPRelaxSpace`, `lpPotentialVec`, `lpEnergy`,
  `lpPairwiseLift`, `lpConsistencyMap`, `localPolytope`, `lpPairwiseLift_mem_localPolytope`,
  `lpEnergy_lpPairwiseLift_eq`, `isCompact_localPolytope`.
- **Local-consistency regularization**: `meshiReg`, `meshiGrad`, `meshi_assumptions`.
- **Bethe & TRW entropy approximations**: `singletonEntropy`, `pairwiseEntropy`,
  `pairwiseMutualInfo`, `betheApproxEntropy`, `trwApproxEntropy`,
  `trw_interior_isGFWAssumptions`, `not_hasFDerivAt_lpTRW_at_discreteVertex`,
  `not_isGFWAssumptions_lpTRW_on_localPolytope`, `not_isGFWAssumptions_lpBethe_on_localPolytope`.
- **Smoothed `ρ`-reweighted entropy**: `tangScalarEntropy`, `tangScalarEntropyDeriv`,
  `hasDerivAt_tangScalarEntropy`, `abs_tangScalarEntropyDeriv_sub_le`,
  `concaveOn_tangScalarEntropy`, `tangRhoApproxEntropy`, `tangCoordWeight`,
  `hasFDerivAt_tangRhoApproxEntropy`, `tangLipschitzConst`, `tang_add_assumptions`,
  `tang_sub_assumptions`.

## Source correspondence

- `arXiv:2110.14759v2`, Section 3.4 (`sec:special-cases`) and Appendix A.2 (`eq:energy-xi-lp`,
  `eq:set-X-lp`, `eq:map-LP`): MAP LP relaxation, local polytope, Meshi et al. local-consistency
  quadratic regularizer, Bethe and TRW entropic regularizations, and Tang et al. `ρ`-reweighted
  quadratically smoothed entropy.
- `arXiv:2110.14759v2`, Appendix A.4 (`tab:summary-special-cases`, Table 4, Rows 8–11): summary
  special-case composite splittings on the local polytope.

## Formalization notes

- In `arXiv:2110.14759v2`, Appendix A.2 and Appendix A.4 (Table 4, Rows 9–10) list Bethe and TRW
  LP Frank-Wolfe as special cases on `X_LP`, whereas `t * log t` has infinite one-sided slope at
  `0⁺` so `E_LP ± H̃` fails Fréchet differentiability at discrete vertices of `localPolytope`
  (`not_hasFDerivAt_lpTRW_at_discreteVertex`, `not_isGFWAssumptions_lpTRW_on_localPolytope`,
  `not_isGFWAssumptions_lpBethe_on_localPolytope`); Assumption 1 holds on strictly positive
  interior slices `localPolytopePos` (`trw_interior_isGFWAssumptions`) and globally on `Set.univ`
  for Tang et al.'s `0 < η` smoothing (`tang_add_assumptions`, `tang_sub_assumptions`). Both the
  `+ H̃` sign in Table 4 and the `r = -H̃` sign in Appendix A.2 are formalized.
-/

public section

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2110_14759

/-- `VariationalAnalysis.charIndicator C` coincides with `TauCeti.domainErealRegularizer 0 C`. -/
theorem charIndicator_eq_domainErealRegularizer_zero {E : Type*} (C : Set E) :
    VariationalAnalysis.charIndicator C =
      TauCeti.domainErealRegularizer (fun _ ↦ (0 : ℝ)) C := by
  ext x
  classical
  rw [VariationalAnalysis.charIndicator_def, TauCeti.domainErealRegularizer_def]
  simp only [EReal.coe_zero]

/-- Strong-convexity regularizer assumption `IsStrongConvexRegAssumption` holds with `σg = 0` for
`VariationalAnalysis.charIndicator` on any nonempty compact convex subset `C ⊆ domf`. -/
theorem isStrongConvexRegAssumption_charIndicator {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {domf C : Set E} (hne : C.Nonempty) (hcomp : IsCompact C)
    (hconv : Convex ℝ C) (hsub : C ⊆ domf) :
    IsStrongConvexRegAssumption domf 0 (VariationalAnalysis.charIndicator C) := by
  rw [charIndicator_eq_domainErealRegularizer_zero]
  exact isStrongConvexRegAssumption_domainErealRegularizer le_rfl hne hcomp hconv hsub
    continuousOn_const (strongConvexOn_zero.2 (convexOn_const 0 hconv))

/-! ### 1. LP Relaxation, Local Polytope, Meshi, Bethe/TRW, and Tang Smooth Entropy -/

section LPRelaxation

/-- Ambient Euclidean space `ℝ^{nd + md²}` for the MAP LP relaxation over node set `V`, edge set
`ℰ`, and label set `S`. -/
abbrev LPRelaxSpace (V ℰ S : Type*) := EuclideanSpace ℝ ((V × S) ⊕ (ℰ × S × S))

section CoreLP

variable {V ℰ S : Type*} [Fintype V] [Fintype ℰ] [Fintype S]

/-- Potential vector `θ = (θ_i, θ_{ij})` in `LPRelaxSpace V ℰ S`. -/
@[expose]
def lpPotentialVec (θ₁ : V → S → ℝ) (θ₂e : ℰ → S → S → ℝ) : LPRelaxSpace V ℰ S :=
  WithLp.toLp 2 (Sum.elim (fun p ↦ θ₁ p.1 p.2) (fun q ↦ θ₂e q.1 q.2.1 q.2.2))

omit [Fintype V] [Fintype ℰ] [Fintype S] in
/-- Definitional unfolding of `lpPotentialVec`. -/
theorem lpPotentialVec_def (θ₁ : V → S → ℝ) (θ₂e : ℰ → S → S → ℝ) :
    lpPotentialVec θ₁ θ₂e =
      WithLp.toLp 2 (Sum.elim (fun p ↦ θ₁ p.1 p.2) (fun q ↦ θ₂e q.1 q.2.1 q.2.2)) := rfl

/-- Linear LP energy `E_LP(x; θ) = ⟪θ, x⟫`. -/
@[expose]
def lpEnergy (θ x : LPRelaxSpace V ℰ S) : ℝ := ⟪θ, x⟫

/-- Definitional unfolding of `lpEnergy`. -/
theorem lpEnergy_def (θ x : LPRelaxSpace V ℰ S) : lpEnergy θ x = ⟪θ, x⟫ := rfl

/-- Fréchet derivative of `lpEnergy θ` at any `x` is `innerSL ℝ θ`. -/
theorem hasFDerivAt_lpEnergy (θ x : LPRelaxSpace V ℰ S) :
    HasFDerivAt (lpEnergy θ) (innerSL ℝ θ) x :=
  (innerSL ℝ θ).hasFDerivAt

/-- Lift of a discrete labeling `σ : V → S` into the LP relaxation vector
`(x_{is}, x_{ijst}) = (𝟙_{σ(i)=s}, 𝟙_{σ(i)=s ∧ σ(j)=t})`. -/
@[expose]
def lpPairwiseLift [DecidableEq S] (src dst : ℰ → V) (σ : V → S) : LPRelaxSpace V ℰ S :=
  WithLp.toLp 2 (Sum.elim (fun p ↦ if σ p.1 = p.2 then 1 else 0)
    (fun q ↦ if σ (src q.1) = q.2.1 ∧ σ (dst q.1) = q.2.2 then 1 else 0))

omit [Fintype V] [Fintype ℰ] [Fintype S] in
/-- Definitional unfolding of `lpPairwiseLift`. -/
theorem lpPairwiseLift_def [DecidableEq S] (src dst : ℰ → V) (σ : V → S) :
    lpPairwiseLift src dst σ =
      WithLp.toLp 2 (Sum.elim (fun p ↦ if σ p.1 = p.2 then 1 else 0)
        (fun q ↦ if σ (src q.1) = q.2.1 ∧ σ (dst q.1) = q.2.2 then 1 else 0)) := rfl

/-- Local consistency continuous linear operator `A : ℝ^{nd + md²} →L[ℝ] ℝ^{2md}` measuring
`(∑_t x_{est} - x_{src(e), s}, ∑_s x_{est} - x_{dst(e), t})`. -/
@[expose]
def lpConsistencyMap (src dst : ℰ → V) :
    LPRelaxSpace V ℰ S →L[ℝ] EuclideanSpace ℝ ((ℰ × S) ⊕ (ℰ × S)) where
  toFun x := WithLp.toLp 2 (Sum.elim
    (fun q ↦ (∑ t : S, x (Sum.inr (q.1, q.2, t))) - x (Sum.inl (src q.1, q.2)))
    (fun q ↦ (∑ s : S, x (Sum.inr (q.1, s, q.2))) - x (Sum.inl (dst q.1, q.2))))
  map_add' x y := by
    ext r
    rcases r with ⟨e, s⟩ | ⟨e, t⟩ <;>
      simp [Finset.sum_add_distrib] <;> ring
  map_smul' a x := by
    ext r
    rcases r with ⟨e, s⟩ | ⟨e, t⟩ <;>
      simp [← Finset.mul_sum, mul_sub]
  cont := by
    have hc : Continuous (fun x : LPRelaxSpace V ℰ S ↦ Sum.elim
        (fun q : ℰ × S ↦ (∑ t : S, x (Sum.inr (q.1, q.2, t))) - x (Sum.inl (src q.1, q.2)))
        (fun q : ℰ × S ↦ (∑ s : S, x (Sum.inr (q.1, s, q.2))) - x (Sum.inl (dst q.1, q.2)))) := by
      rw [continuous_pi_iff]
      rintro (⟨e, s⟩ | ⟨e, t⟩)
      · exact (continuous_finsetSum Finset.univ fun t _ ↦
          PiLp.continuous_apply 2 _ (Sum.inr (e, s, t))).sub (PiLp.continuous_apply 2 _ _)
      · exact (continuous_finsetSum Finset.univ fun s _ ↦
          PiLp.continuous_apply 2 _ (Sum.inr (e, s, t))).sub (PiLp.continuous_apply 2 _ _)
    exact (PiLp.continuous_toLp 2 _).comp hc

omit [Fintype V] [Fintype ℰ] in
/-- Definitional evaluation unfolding of `lpConsistencyMap`. -/
theorem lpConsistencyMap_def (src dst : ℰ → V) (x : LPRelaxSpace V ℰ S) :
    lpConsistencyMap src dst x =
      WithLp.toLp 2 (Sum.elim
        (fun q ↦ (∑ t : S, x (Sum.inr (q.1, q.2, t))) - x (Sum.inl (src q.1, q.2)))
        (fun q ↦ (∑ s : S, x (Sum.inr (q.1, s, q.2))) - x (Sum.inl (dst q.1, q.2)))) := rfl

/-- Local marginal polytope `X_LP` of nonnegative node and pairwise pseudo-marginals satisfying
unit node normalization and pairwise-to-unary marginalization consistency. -/
@[expose]
def localPolytope (src dst : ℰ → V) :
    Set (LPRelaxSpace V ℰ S) :=
  {x | (∀ p, 0 ≤ x p) ∧ (∀ i : V, ∑ s : S, x (Sum.inl (i, s)) = 1) ∧
    lpConsistencyMap src dst x = 0}

omit [Fintype V] [Fintype ℰ] in
/-- Definitional unfolding of `localPolytope`. -/
theorem localPolytope_def (src dst : ℰ → V) :
    localPolytope (S := S) src dst =
      {x | (∀ p, 0 ≤ x p) ∧ (∀ i : V, ∑ s : S, x (Sum.inl (i, s)) = 1) ∧
        lpConsistencyMap src dst x = 0} := rfl

omit [Fintype V] [Fintype ℰ] in
/-- `localPolytope src dst` is convex. -/
theorem convex_localPolytope (src dst : ℰ → V) :
    Convex ℝ (localPolytope (S := S) src dst) := by
  rintro x ⟨hx0, hx1, hxA⟩ y ⟨hy0, hy1, hyA⟩ a b ha hb hab
  refine ⟨fun p ↦ ?_, fun i ↦ ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx0 p)) (mul_nonneg hb (hy0 p))
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx1 i, hy1 i, mul_one, hab]
  · simp only [map_add, map_smul, hxA, hyA, smul_zero, add_zero]

omit [Fintype V] [Fintype ℰ] in
/-- Every lifted discrete labeling `lpPairwiseLift src dst σ` belongs to `localPolytope`. -/
theorem lpPairwiseLift_mem_localPolytope [DecidableEq S]
    (src dst : ℰ → V) (σ : V → S) :
    lpPairwiseLift src dst σ ∈ localPolytope (S := S) src dst := by
  refine ⟨fun p ↦ ?_, fun i ↦ ?_, ?_⟩
  · rcases p with ⟨i, s⟩ | ⟨e, s, t⟩
    · simp only [lpPairwiseLift_def, PiLp.toLp_apply, Sum.elim_inl]
      split_ifs <;> norm_num
    · simp only [lpPairwiseLift_def, PiLp.toLp_apply, Sum.elim_inr]
      split_ifs <;> norm_num
  · simp [lpPairwiseLift_def]
  · ext r
    rcases r with ⟨e, s⟩ | ⟨e, t⟩
    · change (∑ t : S, (if σ (src e) = s ∧ σ (dst e) = t then (1 : ℝ) else 0)) -
          (if σ (src e) = s then (1 : ℝ) else 0) = 0
      by_cases hs : σ (src e) = s
      · rw [Fintype.sum_eq_single (σ (dst e))]
        · simp [hs]
        · intro t ht; simp [ht.symm]
      · simp [hs]
    · change (∑ s : S, (if σ (src e) = s ∧ σ (dst e) = t then (1 : ℝ) else 0)) -
          (if σ (dst e) = t then (1 : ℝ) else 0) = 0
      by_cases ht : σ (dst e) = t
      · rw [Fintype.sum_eq_single (σ (src e))]
        · simp [ht]
        · intro s hs; simp [hs.symm]
      · simp [ht]

/-- On `lpPairwiseLift`, `lpEnergy` matches the discrete unary plus edgewise pairwise energy. -/
theorem lpEnergy_lpPairwiseLift_eq [DecidableEq S] (src dst : ℰ → V)
    (θ₁ : V → S → ℝ) (θ₂e : ℰ → S → S → ℝ) (σ : V → S) :
    lpEnergy (lpPotentialVec θ₁ θ₂e) (lpPairwiseLift src dst σ) =
      ∑ i : V, θ₁ i (σ i) + ∑ e : ℰ, θ₂e e (σ (src e)) (σ (dst e)) := by
  simp only [lpEnergy_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fintype.sum_sum_type, Fintype.sum_prod_type, lpPotentialVec_def, lpPairwiseLift_def,
    Sum.elim_inl, Sum.elim_inr]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_eq_single (σ i)]
    · simp
    · intro s hs; simp [hs.symm]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Fintype.sum_eq_single (σ (src e))]
    · rw [Fintype.sum_eq_single (σ (dst e))]
      · simp
      · intro t ht; simp [ht.symm]
    · intro s hs
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      simp [hs.symm]

omit [Fintype V] [Fintype ℰ] in
/-- `localPolytope src dst` is nonempty whenever `[Nonempty (V → S)]`. -/
theorem localPolytope_nonempty [Nonempty (V → S)]
    (src dst : ℰ → V) : (localPolytope (S := S) src dst).Nonempty := by
  classical
  let ⟨σ⟩ := ‹Nonempty (V → S)›
  exact ⟨lpPairwiseLift src dst σ, lpPairwiseLift_mem_localPolytope src dst σ⟩

omit [Fintype V] [Fintype ℰ] in
/-- `localPolytope src dst` is compact in `LPRelaxSpace V ℰ S`. -/
theorem isCompact_localPolytope [Finite V] [Finite ℰ]
    (src dst : ℰ → V) :
    IsCompact (localPolytope (S := S) src dst) := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype ℰ := Fintype.ofFinite ℰ
  have hclosed : IsClosed (localPolytope (S := S) src dst) := by
    have heq : localPolytope (S := S) src dst =
        (⋂ p, {x : LPRelaxSpace V ℰ S | 0 ≤ x p}) ∩
          (⋂ i : V, {x : LPRelaxSpace V ℰ S | ∑ s : S, x (Sum.inl (i, s)) = 1}) ∩
          {x : LPRelaxSpace V ℰ S | lpConsistencyMap src dst x = 0} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, localPolytope_def]
      tauto
    rw [heq]
    refine ((isClosed_iInter fun p ↦ isClosed_le continuous_const
      (PiLp.continuous_apply 2 _ p)).inter (isClosed_iInter fun i ↦ isClosed_eq
      (continuous_finsetSum Finset.univ fun s _ ↦ PiLp.continuous_apply 2 _ (Sum.inl (i, s)))
      continuous_const)).inter
      (isClosed_eq (lpConsistencyMap src dst).continuous continuous_const)
  have hbd : Bornology.IsBounded (localPolytope (S := S) src dst) := by
    refine isBounded_iff_forall_norm_le.2 ⟨Real.sqrt ((Fintype.card V : ℝ) +
        (Fintype.card ℰ : ℝ)), fun x ⟨hx0, hx1, hxA⟩ ↦ ?_⟩
    have hcoord_node : ∀ i : V, ∑ s : S, x (Sum.inl (i, s)) ^ 2 ≤ 1 := fun i ↦
      (Finset.sum_sq_le_sq_sum_of_nonneg fun s _ ↦ hx0 (Sum.inl (i, s))).trans_eq
        (by rw [hx1 i, one_pow])
    have hcons_sum : ∀ e : ℰ, ∑ s : S, ∑ t : S, x (Sum.inr (e, s, t)) = 1 := fun e ↦ by
      have hvec : ∀ s : S, ∑ t : S, x (Sum.inr (e, s, t)) = x (Sum.inl (src e, s)) := fun s ↦ by
        have h0 := congrFun (congrArg WithLp.ofLp hxA) (Sum.inl (e, s))
        simpa [lpConsistencyMap_def, sub_eq_zero] using h0
      simp_rw [hvec, hx1 (src e)]
    have hcoord_edge : ∀ e : ℰ, ∑ s : S, ∑ t : S, x (Sum.inr (e, s, t)) ^ 2 ≤ 1 := fun e ↦ by
      have hsq : ∑ p : S × S, x (Sum.inr (e, p.1, p.2)) ^ 2 ≤
          (∑ p : S × S, x (Sum.inr (e, p.1, p.2))) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun p _ ↦ hx0 _
      simp_rw [Fintype.sum_prod_type] at hsq ⊢
      rw [hcons_sum e, one_pow] at hsq
      exact hsq
    have hnorm_sq : ‖x‖ ^ 2 ≤ (Fintype.card V : ℝ) + (Fintype.card ℰ : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have h1 : ∑ i : V, ∑ s : S, x (Sum.inl (i, s)) ^ 2 ≤ (Fintype.card V : ℝ) := by
        calc ∑ i : V, ∑ s : S, x (Sum.inl (i, s)) ^ 2
            ≤ ∑ _i : V, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hcoord_node i
          _ = (Fintype.card V : ℝ) := by simp
      have h2 : ∑ e : ℰ, ∑ s : S, ∑ t : S, x (Sum.inr (e, s, t)) ^ 2 ≤ (Fintype.card ℰ : ℝ) := by
        calc ∑ e : ℰ, ∑ s : S, ∑ t : S, x (Sum.inr (e, s, t)) ^ 2
            ≤ ∑ _e : ℰ, (1 : ℝ) := Finset.sum_le_sum fun e _ ↦ hcoord_edge e
          _ = (Fintype.card ℰ : ℝ) := by simp
      linarith
    exact Real.le_sqrt_of_sq_le hnorm_sq
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbd

/-- Local-consistency quadratic regularizer `(λ / 2) * ‖A x‖ ^ 2` penalizing marginal-consistency
residuals `A x = lpConsistencyMap src dst x`. -/
@[expose]
def meshiReg (src dst : ℰ → V) (lam : ℝ)
    (x : LPRelaxSpace V ℰ S) : ℝ :=
  (lam / 2) * ‖lpConsistencyMap src dst x‖ ^ 2

omit [Fintype V] in
/-- Definitional unfolding of `meshiReg`. -/
theorem meshiReg_def (src dst : ℰ → V) (lam : ℝ) (x : LPRelaxSpace V ℰ S) :
    meshiReg src dst lam x = (lam / 2) * ‖lpConsistencyMap src dst x‖ ^ 2 := rfl

/-- Gradient `λ • A†(A x)` of `meshiReg`. -/
@[expose]
def meshiGrad (src dst : ℰ → V) (lam : ℝ)
    (x : LPRelaxSpace V ℰ S) : LPRelaxSpace V ℰ S :=
  lam • (lpConsistencyMap src dst).adjoint (lpConsistencyMap src dst x)

/-- Definitional unfolding of `meshiGrad`. -/
theorem meshiGrad_def (src dst : ℰ → V) (lam : ℝ) (x : LPRelaxSpace V ℰ S) :
    meshiGrad src dst lam x =
      lam • (lpConsistencyMap src dst).adjoint (lpConsistencyMap src dst x) := rfl

/-- Exact Fréchet derivative of `meshiReg`. -/
theorem hasFDerivAt_meshiReg (src dst : ℰ → V) (lam : ℝ)
    (x : LPRelaxSpace V ℰ S) :
    HasFDerivAt (meshiReg (S := S) src dst lam) (innerSL ℝ (meshiGrad src dst lam x)) x := by
  let A := lpConsistencyMap (V := V) (ℰ := ℰ) (S := S) src dst
  have hfn : meshiReg (V := V) (S := S) src dst lam =
      fun z ↦ (lam / 2) * ⟪A z, A z⟫ := by
    ext z
    simp only [meshiReg_def, real_inner_self_eq_norm_sq, A]
  rw [hfn]
  have hcomp : HasFDerivAt (fun z ↦ (lam / 2) * ⟪A z, A z⟫) _ x :=
    ((A.hasFDerivAt (x := x)).inner ℝ (A.hasFDerivAt (x := x))).const_mul (lam / 2)
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, innerSL_apply_apply, smul_eq_mul, meshiGrad_def,
    real_inner_smul_left]
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm (A x) (A v)]
  ring

/-- Composite generalized Frank-Wolfe assumptions `IsGFWAssumptions` for local-consistency
regularized LP energy: for `0 ≤ lam`, `f = E_LP + (λ / 2) * ‖A x‖ ^ 2` is
`(lam * ‖A‖ ^ 2)`-semi-concave with `g = charIndicator (localPolytope src dst)`. -/
theorem meshi_assumptions [Nonempty (V → S)]
    (src dst : ℰ → V) (θ : LPRelaxSpace V ℰ S) {lam : ℝ} (hlam : 0 ≤ lam) :
    let A := lpConsistencyMap (V := V) (ℰ := ℰ) (S := S) src dst
    IsGFWAssumptions (Set.univ : Set (LPRelaxSpace V ℰ S)) (lam * ‖A‖ ^ 2) 0
      (fun x ↦ lpEnergy θ x + meshiReg src dst lam x)
      (fun x ↦ θ + meshiGrad src dst lam x)
      (VariationalAnalysis.charIndicator (localPolytope src dst)) := by
  intro A
  have hdiff : ∀ x ∈ (Set.univ : Set (LPRelaxSpace V ℰ S)),
      HasFDerivAt (fun x ↦ lpEnergy θ x + meshiReg src dst lam x)
        (innerSL ℝ (θ + meshiGrad src dst lam x)) x := fun x _ ↦ by
    have h := (hasFDerivAt_lpEnergy θ x).add (hasFDerivAt_meshiReg src dst lam x)
    rwa [← map_add (innerSL ℝ)] at h
  have hconv : ConvexOn ℝ (Set.univ : Set (LPRelaxSpace V ℰ S))
      (fun x ↦ -(lpEnergy θ x + meshiReg src dst lam x - (lam * ‖A‖ ^ 2 / 2) * ‖x‖ ^ 2)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hquad_nn : 0 ≤ (lam * ‖A‖ ^ 2 / 2) * ‖x - y‖ ^ 2 - (lam / 2) * ‖A (x - y)‖ ^ 2 := by
      have hnorm := A.le_opNorm (x - y)
      have hsq : ‖A (x - y)‖ ^ 2 ≤ (‖A‖ * ‖x - y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      nlinarith
    have hid_A : ∀ u v : LPRelaxSpace V ℰ S,
        a * ‖A u‖ ^ 2 + b * ‖A v‖ ^ 2 - ‖A (a • u + b • v)‖ ^ 2 =
          a * b * ‖A (u - v)‖ ^ 2 := fun u v ↦ by
      simp only [map_add, map_sub, map_smul, norm_add_sq_real, norm_sub_sq_real, norm_smul,
        Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, mul_pow, real_inner_smul_left,
        real_inner_smul_right]
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq]
      ring
    have hid_X : ∀ u v : LPRelaxSpace V ℰ S,
        a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 = a * b * ‖u - v‖ ^ 2 := fun u v ↦ by
      simp only [norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb, mul_pow, real_inner_smul_left, real_inner_smul_right]
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq]
      ring
    have hlin : a * lpEnergy θ x + b * lpEnergy θ y = lpEnergy θ (a • x + b • y) := by
      simp only [lpEnergy_def, inner_add_right, real_inner_smul_right]
    dsimp only
    simp only [smul_eq_mul, meshiReg_def]
    have hgap :
        a * (-(lpEnergy θ x + (lam / 2) * ‖A x‖ ^ 2 - lam * ‖A‖ ^ 2 / 2 * ‖x‖ ^ 2)) +
          b * (-(lpEnergy θ y + (lam / 2) * ‖A y‖ ^ 2 - lam * ‖A‖ ^ 2 / 2 * ‖y‖ ^ 2)) -
          (-(lpEnergy θ (a • x + b • y) + (lam / 2) * ‖A (a • x + b • y)‖ ^ 2 -
            lam * ‖A‖ ^ 2 / 2 * ‖a • x + b • y‖ ^ 2)) =
          a * b * ((lam * ‖A‖ ^ 2 / 2) * ‖x - y‖ ^ 2 - (lam / 2) * ‖A (x - y)‖ ^ 2) := by
      have hA := hid_A x y
      have hX := hid_X x y
      rw [← hlin]
      linear_combination -(lam / 2) * hA + (lam * ‖A‖ ^ 2 / 2) * hX
    have hdiff_nn : 0 ≤ a * b *
        ((lam * ‖A‖ ^ 2 / 2) * ‖x - y‖ ^ 2 - (lam / 2) * ‖A (x - y)‖ ^ 2) :=
      mul_nonneg (mul_nonneg ha hb) hquad_nn
    linarith
  have hf : IsSemiConcaveAssumption (Set.univ : Set (LPRelaxSpace V ℰ S)) (lam * ‖A‖ ^ 2)
      (fun x ↦ lpEnergy θ x + meshiReg src dst lam x) (fun x ↦ θ + meshiGrad src dst lam x) :=
    ⟨by positivity, isOpen_univ, convex_univ, hdiff, hconv.neg.congr fun x _ ↦ neg_neg _⟩
  exact ⟨hf, isStrongConvexRegAssumption_charIndicator (localPolytope_nonempty src dst)
    (isCompact_localPolytope src dst) (convex_localPolytope src dst) (Set.subset_univ _)⟩

/-- Singleton entropy `H(x_i) = -∑ s, x_{is} log x_{is}`. -/
@[expose]
def singletonEntropy (x : LPRelaxSpace V ℰ S) (i : V) : ℝ :=
  -∑ s : S, x (Sum.inl (i, s)) * Real.log (x (Sum.inl (i, s)))

omit [Fintype V] [Fintype ℰ] in
/-- Definitional unfolding of `singletonEntropy`. -/
theorem singletonEntropy_def (x : LPRelaxSpace V ℰ S) (i : V) :
    singletonEntropy x i = -∑ s : S, x (Sum.inl (i, s)) * Real.log (x (Sum.inl (i, s))) := rfl

/-- Pairwise joint entropy `H(x_e) = -∑ s t, x_{est} log x_{est}`. -/
@[expose]
def pairwiseEntropy (x : LPRelaxSpace V ℰ S) (e : ℰ) : ℝ :=
  -∑ s : S, ∑ t : S, x (Sum.inr (e, s, t)) * Real.log (x (Sum.inr (e, s, t)))

omit [Fintype V] [Fintype ℰ] in
/-- Definitional unfolding of `pairwiseEntropy`. -/
theorem pairwiseEntropy_def (x : LPRelaxSpace V ℰ S) (e : ℰ) :
    pairwiseEntropy x e =
      -∑ s : S, ∑ t : S, x (Sum.inr (e, s, t)) * Real.log (x (Sum.inr (e, s, t))) := rfl

/-- Pairwise mutual information `I(x_e) = -H(x_e) + H(x_{src e}) + H(x_{dst e})`. -/
@[expose]
def pairwiseMutualInfo (src dst : ℰ → V) (x : LPRelaxSpace V ℰ S) (e : ℰ) : ℝ :=
  -pairwiseEntropy x e + singletonEntropy x (src e) + singletonEntropy x (dst e)

omit [Fintype V] [Fintype ℰ] in
/-- Definitional unfolding of `pairwiseMutualInfo`. -/
theorem pairwiseMutualInfo_def (src dst : ℰ → V) (x : LPRelaxSpace V ℰ S) (e : ℰ) :
    pairwiseMutualInfo src dst x e =
      -pairwiseEntropy x e + singletonEntropy x (src e) + singletonEntropy x (dst e) := rfl

/-- Bethe entropy approximation `H̃_Bethe(x) = ∑ i, H(x_i) - ∑ e, I(x_e)`. -/
@[expose]
def betheApproxEntropy (src dst : ℰ → V) (x : LPRelaxSpace V ℰ S) : ℝ :=
  ∑ i : V, singletonEntropy x i - ∑ e : ℰ, pairwiseMutualInfo src dst x e

/-- Definitional unfolding of `betheApproxEntropy`. -/
theorem betheApproxEntropy_def (src dst : ℰ → V) (x : LPRelaxSpace V ℰ S) :
    betheApproxEntropy src dst x =
      ∑ i : V, singletonEntropy x i - ∑ e : ℰ, pairwiseMutualInfo src dst x e := rfl

/-- Tree-reweighted (TRW) entropy approximation `H̃_TRW(x) = ∑ i, H(x_i) - ∑ e, ρ_e I(x_e)`. -/
@[expose]
def trwApproxEntropy (src dst : ℰ → V) (ρ : ℰ → ℝ) (x : LPRelaxSpace V ℰ S) : ℝ :=
  ∑ i : V, singletonEntropy x i - ∑ e : ℰ, ρ e * pairwiseMutualInfo src dst x e

/-- Definitional unfolding of `trwApproxEntropy`. -/
theorem trwApproxEntropy_def (src dst : ℰ → V) (ρ : ℰ → ℝ) (x : LPRelaxSpace V ℰ S) :
    trwApproxEntropy src dst ρ x =
      ∑ i : V, singletonEntropy x i - ∑ e : ℰ, ρ e * pairwiseMutualInfo src dst x e := rfl

/-- Setting all edge appearance weights `ρ e = 1` in `trwApproxEntropy` recovers
`betheApproxEntropy`. -/
theorem trwApproxEntropy_one_eq_betheApproxEntropy (src dst : ℰ → V)
    (x : LPRelaxSpace V ℰ S) :
    trwApproxEntropy src dst (fun _ ↦ 1) x = betheApproxEntropy src dst x := by
  simp [trwApproxEntropy_def, betheApproxEntropy_def]

end CoreLP

section TangSmoothEntropy

/-- Quadratic-smoothed scalar entropy `H_η(z)`: `-z log z` for `z ≥ η`, and
`-η log η - (1 + log η)(z - η) - (z - η)^2 / (2η)` for `z < η`. -/
@[expose]
def tangScalarEntropy (η z : ℝ) : ℝ :=
  if η ≤ z then -z * Real.log z
  else -η * Real.log η - (1 + Real.log η) * (z - η) - (z - η) ^ 2 / (2 * η)

/-- Definitional unfolding of `tangScalarEntropy`. -/
theorem tangScalarEntropy_def (η z : ℝ) :
    tangScalarEntropy η z =
      if η ≤ z then -z * Real.log z
      else -η * Real.log η - (1 + Real.log η) * (z - η) - (z - η) ^ 2 / (2 * η) := rfl

/-- Derivative `H_η'(z)` of `tangScalarEntropy η`. -/
@[expose]
def tangScalarEntropyDeriv (η z : ℝ) : ℝ :=
  if η ≤ z then -(1 + Real.log z) else -(1 + Real.log η) - (z - η) / η

/-- Definitional unfolding of `tangScalarEntropyDeriv`. -/
theorem tangScalarEntropyDeriv_def (η z : ℝ) :
    tangScalarEntropyDeriv η z =
      if η ≤ z then -(1 + Real.log z) else -(1 + Real.log η) - (z - η) / η := rfl

/-- `tangScalarEntropy η` agrees with `-z log z` on `[η, ∞)`. -/
theorem tangScalarEntropy_of_le {η z : ℝ} (hz : η ≤ z) :
    tangScalarEntropy η z = -z * Real.log z := by
  simp [tangScalarEntropy_def, hz]

/-- Exact `C^1` derivative of `tangScalarEntropy η` everywhere on `ℝ` when `0 < η`. -/
theorem hasDerivAt_tangScalarEntropy {η : ℝ} (hη : 0 < η) (z : ℝ) :
    HasDerivAt (tangScalarEntropy η) (tangScalarEntropyDeriv η z) z := by
  have hquad : ∀ w : ℝ, HasDerivAt
      (fun t ↦ -η * Real.log η - (1 + Real.log η) * (t - η) - (t - η) ^ 2 / (2 * η))
      (-(1 + Real.log η) - (w - η) / η) w := fun w ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 + Real.log η) * (t - η)) (1 + Real.log η) w := by
      simpa using ((hasDerivAt_id w).sub_const η).const_mul (1 + Real.log η)
    have h2 : HasDerivAt (fun t : ℝ ↦ (t - η) ^ 2 / (2 * η)) ((w - η) / η) w := by
      have hp := ((hasDerivAt_pow 2 (w - η)).comp w ((hasDerivAt_id w).sub_const η)).div_const
        (2 * η)
      refine hp.congr_deriv ?_
      field_simp [hη.ne']
      ring
    exact (((hasDerivAt_const w (-η * Real.log η)).fun_sub h1).fun_sub h2).congr_deriv (by ring)
  have hlog : ∀ {w : ℝ}, 0 < w →
      HasDerivAt (fun t : ℝ ↦ -t * Real.log t) (-(1 + Real.log w)) w := fun {w} hw ↦ by
    have hd := (Real.hasDerivAt_mul_log hw.ne').fun_neg
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by ring) |>.congr_deriv ?_
    ring
  rcases lt_trichotomy z η with hz | heq | hz
  · have hev : tangScalarEntropy η =ᶠ[𝓝 z]
        fun t ↦ -η * Real.log η - (1 + Real.log η) * (t - η) - (t - η) ^ 2 / (2 * η) :=
      Filter.eventually_of_mem (Iio_mem_nhds hz) fun t ht ↦ by
        simp [tangScalarEntropy_def, not_le.2 ht]
    have hpt := (hquad z).congr_of_eventuallyEq hev
    simpa [tangScalarEntropyDeriv_def, not_le.2 hz] using hpt
  · have hleft : HasDerivWithinAt (tangScalarEntropy η) (-(1 + Real.log η)) (Set.Iic η) η := by
      have hev : Set.EqOn (tangScalarEntropy η)
          (fun t ↦ -η * Real.log η - (1 + Real.log η) * (t - η) - (t - η) ^ 2 / (2 * η))
          (Set.Iic η) := fun t ht ↦ by
        rcases eq_or_lt_of_le (Set.mem_Iic.mp ht) with hteq | hlt
        · subst hteq; simp [tangScalarEntropy_def]
        · simp [tangScalarEntropy_def, not_le.2 hlt]
      exact ((hquad η).hasDerivWithinAt.congr (fun t ht ↦ hev ht)
        (by simp [tangScalarEntropy_def])).congr_deriv (by simp)
    have hright : HasDerivWithinAt (tangScalarEntropy η) (-(1 + Real.log η)) (Set.Ici η) η := by
      have hev : Set.EqOn (tangScalarEntropy η) (fun t ↦ -t * Real.log t) (Set.Ici η) :=
        fun t ht ↦ by simp [tangScalarEntropy_def, Set.mem_Ici.mp ht]
      exact (hlog hη).hasDerivWithinAt.congr (fun t ht ↦ hev ht) (by simp [tangScalarEntropy_def])
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici] at hunion
    have hpt : HasDerivAt (tangScalarEntropy η) (tangScalarEntropyDeriv η η) η := by
      simpa [tangScalarEntropyDeriv_def] using hunion.hasDerivAt Filter.univ_mem
    rwa [heq]
  · have hev : tangScalarEntropy η =ᶠ[𝓝 z] fun t ↦ -t * Real.log t :=
      Filter.eventually_of_mem (Ioi_mem_nhds hz) fun t ht ↦ by
        simp [tangScalarEntropy_def, le_of_lt ht]
    have hpt := (hlog (hη.trans hz)).congr_of_eventuallyEq hev
    simpa [tangScalarEntropyDeriv_def, hz.le] using hpt

/-- `tangScalarEntropyDeriv η` is antitone on `ℝ` when `0 < η`. -/
theorem antitone_tangScalarEntropyDeriv {η : ℝ} (hη : 0 < η) :
    Antitone (tangScalarEntropyDeriv η) := by
  intro x y hxy
  simp only [tangScalarEntropyDeriv_def]
  split_ifs with hy hx hx
  · exact neg_le_neg (add_le_add_right (Real.log_le_log (hη.trans_le hx) hxy) 1)
  · have h1 : -(1 + Real.log y) ≤ -(1 + Real.log η) :=
      neg_le_neg (add_le_add_right (Real.log_le_log hη hy) 1)
    have h2 : -(1 + Real.log η) ≤ -(1 + Real.log η) - (x - η) / η := by
      have hxle : x ≤ η := le_of_not_ge hx
      have hnonpos : (x - η) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hxle) hη.le
      linarith
    exact h1.trans h2
  · exact absurd (hx.trans hxy) hy
  · have hle : (x - η) / η ≤ (y - η) / η :=
      div_le_div_of_nonneg_right (sub_le_sub_right hxy η) hη.le
    linarith

/-- Global concavity of `tangScalarEntropy η` on `ℝ` when `0 < η`. -/
theorem concaveOn_tangScalarEntropy {η : ℝ} (hη : 0 < η) :
    ConcaveOn ℝ Set.univ (tangScalarEntropy η) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t ↦ -tangScalarEntropy η t)
      (-tangScalarEntropyDeriv η x) x := fun x ↦ (hasDerivAt_tangScalarEntropy hη x).neg
  have hcont : Continuous (fun t ↦ -tangScalarEntropy η t) :=
    continuous_iff_continuousAt.2 fun x ↦ (hderiv x).continuousAt
  have hdiff : DifferentiableOn ℝ (fun t ↦ -tangScalarEntropy η t) (interior Set.univ) :=
    fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn (deriv (fun t ↦ -tangScalarEntropy η t)) (interior Set.univ) := by
    intro x _ y _ hxy
    rw [(hderiv x).deriv, (hderiv y).deriv]
    exact neg_le_neg (antitone_tangScalarEntropyDeriv hη hxy)
  have hconv : ConvexOn ℝ Set.univ (fun t ↦ -tangScalarEntropy η t) :=
    MonotoneOn.convexOn_of_deriv convex_univ hcont.continuousOn hdiff hmono
  exact hconv.neg.congr fun x _ ↦ neg_neg _

/-- `(1 / η)`-Lipschitz continuity of `tangScalarEntropyDeriv η` on `ℝ` for `0 < η`. -/
theorem abs_tangScalarEntropyDeriv_sub_le {η : ℝ} (hη : 0 < η) (x y : ℝ) :
    |tangScalarEntropyDeriv η x - tangScalarEntropyDeriv η y| ≤ (1 / η) * |x - y| := by
  have hordered : ∀ {a b : ℝ}, a ≤ b →
      tangScalarEntropyDeriv η a - tangScalarEntropyDeriv η b ≤ (1 / η) * (b - a) := by
    intro a b hab
    have hsplit : ∀ {u v : ℝ}, u ≤ v → (η ≤ u ∨ v ≤ η) →
        tangScalarEntropyDeriv η u - tangScalarEntropyDeriv η v ≤ (1 / η) * (v - u) := by
      intro u v huv hcase
      simp only [tangScalarEntropyDeriv_def]
      rcases hcase with hu | hv
      · have hv' : η ≤ v := hu.trans huv
        simp only [hu, hv', ↓reduceIte]
        have hu_pos : 0 < u := hη.trans_le hu
        have hv_pos : 0 < v := hη.trans_le hv'
        have hlog : Real.log v - Real.log u ≤ (v - u) / u := by
          rw [← Real.log_div hv_pos.ne' hu_pos.ne']
          have h1 := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
          have h2 : v / u - 1 = (v - u) / u := by field_simp [hu_pos.ne']
          linarith
        have hdiv : (v - u) / u ≤ (1 / η) * (v - u) := by
          rw [one_div, inv_mul_eq_div]
          exact div_le_div_of_nonneg_left (sub_nonneg.2 huv) hη hu
        linarith
      · have hu' : u ≤ η := huv.trans hv
        by_cases hveq : v = η
        · subst hveq
          by_cases hueq : u = v
          · subst hueq; simp
          · have hnu : ¬ v ≤ u := not_le.2 (lt_of_le_of_ne hu' hueq)
            simp only [le_rfl, ↓reduceIte, hnu]
            field_simp [hη.ne']; ring_nf; exact le_rfl
        · have hnv : ¬ η ≤ v := not_le.2 (lt_of_le_of_ne hv hveq)
          have hnu : ¬ η ≤ u :=
            not_le.2 (lt_of_le_of_ne hu' (fun h ↦ hveq (le_antisymm hv (h ▸ huv))))
          simp only [hnv, hnu, ↓reduceIte]
          field_simp [hη.ne']; ring_nf; exact le_rfl
    rcases le_total η a with ha | ha
    · exact hsplit hab (Or.inl ha)
    · rcases le_total b η with hb | hb
      · exact hsplit hab (Or.inr hb)
      · have h1 := hsplit ha (Or.inr le_rfl)
        have h2 := hsplit hb (Or.inl le_rfl)
        linarith
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.2 (antitone_tangScalarEntropyDeriv hη hxy)),
      abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hxy)]
    exact hordered hxy
  · rw [abs_sub_comm (tangScalarEntropyDeriv η x),
      abs_of_nonneg (sub_nonneg.2 (antitone_tangScalarEntropyDeriv hη hyx)),
      abs_of_nonneg (sub_nonneg.2 hyx)]
    exact hordered hyx

/-- Global `(|w| / η)`-semi-concavity of `t ↦ w * tangScalarEntropy η t` on `ℝ` for `0 < η`. -/
theorem concaveOn_mul_tangScalarEntropy_sub_sq {η : ℝ} (hη : 0 < η) (w : ℝ) :
    ConcaveOn ℝ Set.univ (fun t ↦ w * tangScalarEntropy η t - ((|w| / η) / 2) * t ^ 2) := by
  let g : ℝ → ℝ := fun t ↦ ((|w| / η) / 2) * t ^ 2 - w * tangScalarEntropy η t
  let g' : ℝ → ℝ := fun t ↦ (|w| / η) * t - w * tangScalarEntropyDeriv η t
  have hderiv : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ ((|w| / η) / 2) * t ^ 2) ((|w| / η) * x) x := by
      have hp := (hasDerivAt_pow 2 x).const_mul ((|w| / η) / 2)
      refine hp.congr_deriv ?_
      simp only [Nat.cast_ofNat]; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ w * tangScalarEntropy η t)
        (w * tangScalarEntropyDeriv η x) x :=
      (hasDerivAt_tangScalarEntropy hη x).const_mul w
    exact h1.sub h2
  have hmono : MonotoneOn (deriv g) (interior Set.univ) := by
    intro x _ y _ hxy
    rw [(hderiv x).deriv, (hderiv y).deriv]
    dsimp only [g']
    have hlip := abs_tangScalarEntropyDeriv_sub_le hη x y
    have habs : |w * (tangScalarEntropyDeriv η y - tangScalarEntropyDeriv η x)| ≤
        (|w| / η) * (y - x) := by
      rw [abs_sub_comm (tangScalarEntropyDeriv η x), abs_sub_comm x y,
        abs_of_nonneg (sub_nonneg.2 hxy)] at hlip
      rw [abs_mul]
      calc |w| * |tangScalarEntropyDeriv η y - tangScalarEntropyDeriv η x|
          ≤ |w| * ((1 / η) * (y - x)) := mul_le_mul_of_nonneg_left hlip (abs_nonneg w)
        _ = (|w| / η) * (y - x) := by ring
    linarith [(abs_le.1 habs).2]
  have hconv : ConvexOn ℝ Set.univ g :=
    MonotoneOn.convexOn_of_deriv convex_univ
      (continuous_iff_continuousAt.2 fun x ↦ (hderiv x).continuousAt).continuousOn
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) hmono
  exact hconv.neg.congr fun x _ ↦ by simp only [Pi.neg_apply]; dsimp only [g]; ring

/-- `ρ`-reweighted quadratically smoothed entropy approximation `H̃_η^ρ(x)` on
`LPRelaxSpace V ℰ S`. -/
@[expose]
def tangRhoApproxEntropy {V ℰ S : Type*} [Fintype V] [Fintype ℰ] [Fintype S]
    (src dst : ℰ → V) (η : ℝ) (ρ : ℰ → ℝ) (x : LPRelaxSpace V ℰ S) : ℝ :=
  ∑ i : V, (∑ s : S, tangScalarEntropy η (x (Sum.inl (i, s)))) -
    ∑ e : ℰ, ρ e *
      (-(∑ s : S, ∑ t : S, tangScalarEntropy η (x (Sum.inr (e, s, t)))) +
        (∑ s : S, tangScalarEntropy η (x (Sum.inl (src e, s)))) +
        (∑ t : S, tangScalarEntropy η (x (Sum.inl (dst e, t)))))

/-- Definitional unfolding of `tangRhoApproxEntropy`. -/
theorem tangRhoApproxEntropy_def {V ℰ S : Type*} [Fintype V] [Fintype ℰ] [Fintype S]
    (src dst : ℰ → V) (η : ℝ) (ρ : ℰ → ℝ) (x : LPRelaxSpace V ℰ S) :
    tangRhoApproxEntropy src dst η ρ x =
      ∑ i : V, (∑ s : S, tangScalarEntropy η (x (Sum.inl (i, s)))) -
        ∑ e : ℰ, ρ e *
          (-(∑ s : S, ∑ t : S, tangScalarEntropy η (x (Sum.inr (e, s, t)))) +
            (∑ s : S, tangScalarEntropy η (x (Sum.inl (src e, s)))) +
            (∑ t : S, tangScalarEntropy η (x (Sum.inl (dst e, t))))) := rfl

/-- Coordinate weight of `tangRhoApproxEntropy` on `(V × S) ⊕ (ℰ × S × S)`. -/
@[expose]
def tangCoordWeight {V ℰ S : Type*} [Fintype ℰ] [DecidableEq V]
    (src dst : ℰ → V) (ρ : ℰ → ℝ) : (V × S) ⊕ (ℰ × S × S) → ℝ
  | Sum.inl (i, _) =>
      1 - ∑ e : ℰ, ρ e * ((if src e = i then (1 : ℝ) else 0) + (if dst e = i then 1 else 0))
  | Sum.inr (e, _, _) => ρ e

/-- Definitional unfolding of `tangCoordWeight`. -/
theorem tangCoordWeight_def {V ℰ S : Type*} [Fintype ℰ] [DecidableEq V]
    (src dst : ℰ → V) (ρ : ℰ → ℝ) (k : (V × S) ⊕ (ℰ × S × S)) :
    tangCoordWeight src dst ρ k =
      match k with
      | Sum.inl (i, _) =>
          1 - ∑ e : ℰ, ρ e * ((if src e = i then (1 : ℝ) else 0) + (if dst e = i then 1 else 0))
      | Sum.inr (e, _, _) => ρ e := rfl

/-- Coordinatewise weighted expansion of `tangRhoApproxEntropy`. -/
theorem tangRhoApproxEntropy_eq_sum {V ℰ S : Type*} [Fintype V] [Fintype ℰ] [Fintype S]
    [DecidableEq V] (src dst : ℰ → V) (η : ℝ) (ρ : ℰ → ℝ) (x : LPRelaxSpace V ℰ S) :
    tangRhoApproxEntropy src dst η ρ x =
      ∑ k : (V × S) ⊕ (ℰ × S × S), tangCoordWeight src dst ρ k * tangScalarEntropy η (x k) := by
  simp only [tangRhoApproxEntropy_def, Fintype.sum_sum_type, Fintype.sum_prod_type,
    tangCoordWeight_def]
  have hsrc : ∀ e : ℰ, ∑ i : V, (if src e = i then (1 : ℝ) else 0) *
      (∑ s : S, tangScalarEntropy η (x (Sum.inl (i, s)))) =
      ∑ s : S, tangScalarEntropy η (x (Sum.inl (src e, s))) := fun e ↦ by
    rw [Fintype.sum_eq_single (src e)]
    · simp
    · intro i hi; simp [hi.symm]
  have hdst : ∀ e : ℰ, ∑ i : V, (if dst e = i then (1 : ℝ) else 0) *
      (∑ s : S, tangScalarEntropy η (x (Sum.inl (i, s)))) =
      ∑ t : S, tangScalarEntropy η (x (Sum.inl (dst e, t))) := fun e ↦ by
    rw [Fintype.sum_eq_single (dst e)]
    · simp
    · intro i hi; simp [hi.symm]
  have hnode :
      ∑ i : V, ∑ s : S,
        (1 - ∑ e : ℰ, ρ e * ((if src e = i then (1 : ℝ) else 0) + (if dst e = i then 1 else 0))) *
          tangScalarEntropy η (x (Sum.inl (i, s))) =
      (∑ i : V, ∑ s : S, tangScalarEntropy η (x (Sum.inl (i, s)))) -
        ∑ e : ℰ, ρ e * ((∑ s : S, tangScalarEntropy η (x (Sum.inl (src e, s)))) +
          (∑ t : S, tangScalarEntropy η (x (Sum.inl (dst e, t))))) := by
    simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    congr 1
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset S)) (t := (Finset.univ : Finset ℰ))]
    rw [Finset.sum_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset ℰ))]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp_rw [mul_add, add_mul, Finset.sum_add_distrib, mul_assoc]
    simp_rw [← Finset.mul_sum, hsrc e, hdst e]
  rw [hnode]
  have hedge :
      ∑ e : ℰ, ∑ s : S, ∑ t : S, ρ e * tangScalarEntropy η (x (Sum.inr (e, s, t))) =
      ∑ e : ℰ, ρ e * ∑ s : S, ∑ t : S, tangScalarEntropy η (x (Sum.inr (e, s, t))) := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp_rw [← Finset.mul_sum]
  rw [hedge]
  simp_rw [mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

/-- Exact gradient of `tangRhoApproxEntropy src dst η ρ` (`0 < η`). -/
@[expose]
def tangRhoApproxEntropyGrad {V ℰ S : Type*} [Fintype ℰ] [DecidableEq V]
    (src dst : ℰ → V) (η : ℝ) (ρ : ℰ → ℝ) (x : LPRelaxSpace V ℰ S) : LPRelaxSpace V ℰ S :=
  WithLp.toLp 2 (fun k ↦ tangCoordWeight src dst ρ k * tangScalarEntropyDeriv η (x k))

/-- Definitional unfolding of `tangRhoApproxEntropyGrad`. -/
theorem tangRhoApproxEntropyGrad_def {V ℰ S : Type*} [Fintype ℰ] [DecidableEq V]
    (src dst : ℰ → V) (η : ℝ) (ρ : ℰ → ℝ) (x : LPRelaxSpace V ℰ S) :
    tangRhoApproxEntropyGrad src dst η ρ x =
      WithLp.toLp 2 (fun k ↦ tangCoordWeight src dst ρ k * tangScalarEntropyDeriv η (x k)) := rfl

/-- Global Fréchet differentiability of `tangRhoApproxEntropy src dst η ρ` for `0 < η`. -/
theorem hasFDerivAt_tangRhoApproxEntropy {V ℰ S : Type*} [Fintype V] [Fintype ℰ] [Fintype S]
    [DecidableEq V] (src dst : ℰ → V) {η : ℝ} (hη : 0 < η) (ρ : ℰ → ℝ)
    (x : LPRelaxSpace V ℰ S) :
    HasFDerivAt (tangRhoApproxEntropy (S := S) src dst η ρ)
      (innerSL ℝ (tangRhoApproxEntropyGrad src dst η ρ x)) x := by
  have heq : tangRhoApproxEntropy (V := V) (S := S) src dst η ρ = fun z ↦
      ∑ k : (V × S) ⊕ (ℰ × S × S), tangCoordWeight src dst ρ k * tangScalarEntropy η (z k) :=
    funext (tangRhoApproxEntropy_eq_sum src dst η ρ)
  rw [heq]
  classical
  let coordCLM (k : (V × S) ⊕ (ℰ × S × S)) : LPRelaxSpace V ℰ S →L[ℝ] ℝ :=
    innerSL ℝ (EuclideanSpace.single k (1 : ℝ))
  have hcoord : ∀ (k : (V × S) ⊕ (ℰ × S × S)) (z : LPRelaxSpace V ℰ S),
      coordCLM k z = z k := fun k z ↦ by
    simp [coordCLM, EuclideanSpace.inner_single_left]
  have hterm : ∀ k : (V × S) ⊕ (ℰ × S × S),
      HasFDerivAt (fun z : LPRelaxSpace V ℰ S ↦
        tangCoordWeight src dst ρ k * tangScalarEntropy η (z k))
        ((tangCoordWeight (S := S) src dst ρ k * tangScalarEntropyDeriv η (x k)) •
          coordCLM k) x := fun k ↦ by
    have hproj : HasFDerivAt (fun z : LPRelaxSpace V ℰ S ↦ z k) (coordCLM k) x :=
      (coordCLM k).hasFDerivAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ (hcoord k z).symm)
    have h1 := ((hasDerivAt_tangScalarEntropy hη (x k)).comp_hasFDerivAt x hproj).const_mul
      (tangCoordWeight (S := S) src dst ρ k)
    rwa [← mul_smul] at h1
  have hsum_finset : ∀ U : Finset ((V × S) ⊕ (ℰ × S × S)),
      HasFDerivAt (fun z : LPRelaxSpace V ℰ S ↦
        ∑ k ∈ U, tangCoordWeight src dst ρ k * tangScalarEntropy η (z k))
        (∑ k ∈ U, (tangCoordWeight (S := S) src dst ρ k * tangScalarEntropyDeriv η (x k)) •
          coordCLM k) x := fun U ↦ by
    induction U using Finset.induction_on with
    | empty =>
      simpa using hasFDerivAt_const (0 : ℝ) x
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hterm a).add ih
  refine (hsum_finset Finset.univ).congr_fderiv ?_
  ext v
  simp only [sum_apply, smul_apply, smul_eq_mul, hcoord,
    innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    tangRhoApproxEntropyGrad_def]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Global Lipschitz / semi-concavity constant `∑_k |w_k| / η` for `tangRhoApproxEntropy`. -/
@[expose]
def tangLipschitzConst {V ℰ S : Type*} [Fintype V] [Fintype ℰ] [Fintype S] [DecidableEq V]
    (src dst : ℰ → V) (η : ℝ) (ρ : ℰ → ℝ) : ℝ :=
  (∑ k : (V × S) ⊕ (ℰ × S × S), |tangCoordWeight (S := S) src dst ρ k|) / η

/-- Definitional unfolding of `tangLipschitzConst`. -/
theorem tangLipschitzConst_def {V ℰ S : Type*} [Fintype V] [Fintype ℰ] [Fintype S] [DecidableEq V]
    (src dst : ℰ → V) (η : ℝ) (ρ : ℰ → ℝ) :
    tangLipschitzConst (S := S) src dst η ρ =
      (∑ k : (V × S) ⊕ (ℰ × S × S), |tangCoordWeight (S := S) src dst ρ k|) / η := rfl

/-- `± tangRhoApproxEntropy src dst η ρ` is `(tangLipschitzConst src dst η ρ)`-semi-concave on
`Set.univ` for `0 < η`. -/
theorem concaveOn_tangRhoApproxEntropy_sub_sq {V ℰ S : Type*} [Fintype V] [Fintype ℰ] [Fintype S]
    [DecidableEq V] (src dst : ℰ → V) {η : ℝ} (hη : 0 < η) (ρ : ℰ → ℝ) (sgn : ℝ)
    (hsgn : |sgn| = 1) :
    ConcaveOn ℝ Set.univ (fun x : LPRelaxSpace V ℰ S ↦
      sgn * tangRhoApproxEntropy src dst η ρ x -
        (tangLipschitzConst (S := S) src dst η ρ / 2) * ‖x‖ ^ 2) := by
  let L : ℝ := tangLipschitzConst (S := S) src dst η ρ
  have hid : ∀ z : LPRelaxSpace V ℰ S,
      sgn * tangRhoApproxEntropy src dst η ρ z - (L / 2) * ‖z‖ ^ 2 =
      ∑ k : (V × S) ⊕ (ℰ × S × S),
        ((sgn * tangCoordWeight src dst ρ k) * tangScalarEntropy η (z k) -
          (L / 2) * z k ^ 2) := fun z ↦ by
    rw [tangRhoApproxEntropy_eq_sum, EuclideanSpace.real_norm_sq_eq,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only
  simp only [smul_eq_mul]
  rw [hid x, hid y, hid (a • x + b • y), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  let wk : ℝ := sgn * tangCoordWeight src dst ρ k
  have hwk_le : |wk| / η ≤ L := by
    have habs : |wk| = |tangCoordWeight (S := S) src dst ρ k| := by
      dsimp only [wk]; rw [abs_mul, hsgn, one_mul]
    rw [habs]
    exact div_le_div_of_nonneg_right
      (Finset.single_le_sum
        (f := fun j : (V × S) ⊕ (ℰ × S × S) ↦ |tangCoordWeight (S := S) src dst ρ j|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)) hη.le
  have hrem : 0 ≤ (L - |wk| / η) / 2 := by linarith
  have hc1 := (concaveOn_mul_tangScalarEntropy_sub_sq hη wk).2
    (Set.mem_univ (x k)) (Set.mem_univ (y k)) ha hb hab
  have hsq_conv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ ((L - |wk| / η) / 2) * t ^ 2) :=
    ⟨convex_univ, fun u _ v _ c d hc hd hcd ↦ by
      dsimp only; simp only [smul_eq_mul]
      have hquad : (c * u + d * v) ^ 2 ≤ c * u ^ 2 + d * v ^ 2 := by
        have hd_eq : d = 1 - c := by linarith
        rw [hd_eq]
        nlinarith [sq_nonneg (u - v), mul_nonneg hc (show 0 ≤ 1 - c by linarith)]
      nlinarith⟩
  have hc2 := hsq_conv.neg.2 (Set.mem_univ (x k)) (Set.mem_univ (y k)) ha hb hab
  simp only [Pi.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hc1 hc2 ⊢
  linarith

/-- Semi-concavity assumption `IsSemiConcaveAssumption` for `E_LP + H̃_η^ρ` when `0 < η`. -/
theorem isSemiConcaveAssumption_tang_add {V ℰ S : Type*} [Fintype V] [Fintype ℰ] [Fintype S]
    [DecidableEq V] (src dst : ℰ → V) {η : ℝ} (hη : 0 < η) (ρ : ℰ → ℝ)
    (θ : LPRelaxSpace V ℰ S) :
    IsSemiConcaveAssumption (Set.univ : Set (LPRelaxSpace V ℰ S))
      (tangLipschitzConst (S := S) src dst η ρ)
      (fun x ↦ lpEnergy θ x + tangRhoApproxEntropy src dst η ρ x)
      (fun x ↦ θ + tangRhoApproxEntropyGrad src dst η ρ x) := by
  have hL : 0 ≤ tangLipschitzConst (S := S) src dst η ρ := by
    rw [tangLipschitzConst_def]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hη.le
  have hdiff : ∀ x ∈ (Set.univ : Set (LPRelaxSpace V ℰ S)),
      HasFDerivAt (fun x ↦ lpEnergy θ x + tangRhoApproxEntropy src dst η ρ x)
        (innerSL ℝ (θ + tangRhoApproxEntropyGrad src dst η ρ x)) x := fun x _ ↦ by
    have h := (hasFDerivAt_lpEnergy θ x).add (hasFDerivAt_tangRhoApproxEntropy src dst hη ρ x)
    rwa [← map_add (innerSL ℝ)] at h
  have hconc : ConcaveOn ℝ (Set.univ : Set (LPRelaxSpace V ℰ S))
      (fun x ↦ lpEnergy θ x + tangRhoApproxEntropy src dst η ρ x -
        (tangLipschitzConst (S := S) src dst η ρ / 2) * ‖x‖ ^ 2) := by
    have h1 : ConcaveOn ℝ (Set.univ : Set (LPRelaxSpace V ℰ S))
        (fun x ↦ tangRhoApproxEntropy src dst η ρ x -
          (tangLipschitzConst (S := S) src dst η ρ / 2) * ‖x‖ ^ 2) :=
      (concaveOn_tangRhoApproxEntropy_sub_sq (S := S) src dst hη ρ 1 abs_one).congr
        fun x _ ↦ by simp only [one_mul]
    have hlin : ConcaveOn ℝ (Set.univ : Set (LPRelaxSpace V ℰ S)) (lpEnergy θ) :=
      ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by
        simp only [lpEnergy_def, inner_add_right, real_inner_smul_right, smul_eq_mul]; rfl⟩
    exact (hlin.add h1).congr fun x _ ↦ by simp only [Pi.add_apply]; ring
  exact ⟨hL, isOpen_univ, convex_univ, hdiff, hconc⟩

/-- Semi-concavity assumption `IsSemiConcaveAssumption` for `E_LP - H̃_η^ρ` when `0 < η`. -/
theorem isSemiConcaveAssumption_tang_sub {V ℰ S : Type*} [Fintype V] [Fintype ℰ] [Fintype S]
    [DecidableEq V] (src dst : ℰ → V) {η : ℝ} (hη : 0 < η) (ρ : ℰ → ℝ)
    (θ : LPRelaxSpace V ℰ S) :
    IsSemiConcaveAssumption (Set.univ : Set (LPRelaxSpace V ℰ S))
      (tangLipschitzConst (S := S) src dst η ρ)
      (fun x ↦ lpEnergy θ x - tangRhoApproxEntropy src dst η ρ x)
      (fun x ↦ θ - tangRhoApproxEntropyGrad src dst η ρ x) := by
  have hL : 0 ≤ tangLipschitzConst (S := S) src dst η ρ := by
    rw [tangLipschitzConst_def]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hη.le
  have hdiff : ∀ x ∈ (Set.univ : Set (LPRelaxSpace V ℰ S)),
      HasFDerivAt (fun x ↦ lpEnergy θ x - tangRhoApproxEntropy src dst η ρ x)
        (innerSL ℝ (θ - tangRhoApproxEntropyGrad src dst η ρ x)) x := fun x _ ↦ by
    have h := (hasFDerivAt_lpEnergy θ x).sub (hasFDerivAt_tangRhoApproxEntropy src dst hη ρ x)
    rwa [← map_sub (innerSL ℝ)] at h
  have hconc : ConcaveOn ℝ (Set.univ : Set (LPRelaxSpace V ℰ S))
      (fun x ↦ lpEnergy θ x - tangRhoApproxEntropy src dst η ρ x -
        (tangLipschitzConst (S := S) src dst η ρ / 2) * ‖x‖ ^ 2) := by
    have h1 : ConcaveOn ℝ (Set.univ : Set (LPRelaxSpace V ℰ S))
        (fun x ↦ -tangRhoApproxEntropy src dst η ρ x -
          (tangLipschitzConst (S := S) src dst η ρ / 2) * ‖x‖ ^ 2) :=
      (concaveOn_tangRhoApproxEntropy_sub_sq (S := S) src dst hη ρ (-1)
        (by norm_num)).congr fun x _ ↦ by simp only [neg_one_mul]
    have hlin : ConcaveOn ℝ (Set.univ : Set (LPRelaxSpace V ℰ S)) (lpEnergy θ) :=
      ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by
        simp only [lpEnergy_def, inner_add_right, real_inner_smul_right, smul_eq_mul]; rfl⟩
    exact (hlin.add h1).congr fun x _ ↦ by simp only [Pi.add_apply]; ring
  exact ⟨hL, isOpen_univ, convex_univ, hdiff, hconc⟩

/-- Composite generalized Frank-Wolfe assumptions `IsGFWAssumptions` for `E_LP + H̃_η^ρ` over
`localPolytope` when `0 < η`. -/
theorem tang_add_assumptions {V ℰ S : Type*} [Fintype V] [Fintype ℰ] [Fintype S] [DecidableEq V]
    [Nonempty (V → S)] (src dst : ℰ → V) {η : ℝ} (hη : 0 < η) (ρ : ℰ → ℝ)
    (θ : LPRelaxSpace V ℰ S) :
    IsGFWAssumptions (Set.univ : Set (LPRelaxSpace V ℰ S))
      (tangLipschitzConst (S := S) src dst η ρ) 0
      (fun x ↦ lpEnergy θ x + tangRhoApproxEntropy src dst η ρ x)
      (fun x ↦ θ + tangRhoApproxEntropyGrad src dst η ρ x)
      (VariationalAnalysis.charIndicator (localPolytope src dst)) :=
  ⟨isSemiConcaveAssumption_tang_add src dst hη ρ θ,
    isStrongConvexRegAssumption_charIndicator (localPolytope_nonempty src dst)
      (isCompact_localPolytope src dst) (convex_localPolytope src dst) (Set.subset_univ _)⟩

/-- Composite generalized Frank-Wolfe assumptions `IsGFWAssumptions` for `E_LP - H̃_η^ρ` over
`localPolytope` when `0 < η`. -/
theorem tang_sub_assumptions {V ℰ S : Type*} [Fintype V] [Fintype ℰ] [Fintype S] [DecidableEq V]
    [Nonempty (V → S)] (src dst : ℰ → V) {η : ℝ} (hη : 0 < η) (ρ : ℰ → ℝ)
    (θ : LPRelaxSpace V ℰ S) :
    IsGFWAssumptions (Set.univ : Set (LPRelaxSpace V ℰ S))
      (tangLipschitzConst (S := S) src dst η ρ) 0
      (fun x ↦ lpEnergy θ x - tangRhoApproxEntropy src dst η ρ x)
      (fun x ↦ θ - tangRhoApproxEntropyGrad src dst η ρ x)
      (VariationalAnalysis.charIndicator (localPolytope src dst)) :=
  ⟨isSemiConcaveAssumption_tang_sub src dst hη ρ θ,
    isStrongConvexRegAssumption_charIndicator (localPolytope_nonempty src dst)
      (isCompact_localPolytope src dst) (convex_localPolytope src dst) (Set.subset_univ _)⟩

/-- Strictly positive open orthant `{x | ∀ p, η < x p}` in `LPRelaxSpace V ℰ S`. -/
@[expose]
def lpPositiveOrthant {V ℰ S : Type*} (η : ℝ) : Set (LPRelaxSpace V ℰ S) :=
  {x | ∀ p, η < x p}

/-- Definitional unfolding of `lpPositiveOrthant`. -/
theorem lpPositiveOrthant_def {V ℰ S : Type*} (η : ℝ) :
    lpPositiveOrthant (V := V) (ℰ := ℰ) (S := S) η = {x | ∀ p, η < x p} := rfl

/-- Compact interior slice `localPolytope ∩ {x | ∀ p, 2 * η ≤ x p}` where Bethe and TRW entropies
are smooth and semi-concave for `0 < η`. -/
@[expose]
def localPolytopePos {V ℰ S : Type*} [Fintype S]
    (src dst : ℰ → V) (η : ℝ) : Set (LPRelaxSpace V ℰ S) :=
  localPolytope src dst ∩ {x | ∀ p, 2 * η ≤ x p}

/-- Definitional unfolding of `localPolytopePos`. -/
theorem localPolytopePos_def {V ℰ S : Type*} [Fintype S]
    (src dst : ℰ → V) (η : ℝ) :
    localPolytopePos (S := S) src dst η =
      localPolytope src dst ∩ {x | ∀ p, 2 * η ≤ x p} := rfl

/-- On `{x | ∀ p, η ≤ x p}`, `trwApproxEntropy` agrees identically with `tangRhoApproxEntropy`. -/
theorem trwApproxEntropy_eq_tangRhoApproxEntropy_of_le {V ℰ S : Type*} [Fintype V] [Fintype ℰ]
    [Fintype S] (src dst : ℰ → V) {η : ℝ} (ρ : ℰ → ℝ) {x : LPRelaxSpace V ℰ S}
    (hx : ∀ p, η ≤ x p) :
    trwApproxEntropy src dst ρ x = tangRhoApproxEntropy src dst η ρ x := by
  simp only [trwApproxEntropy_def, tangRhoApproxEntropy_def, singletonEntropy_def,
    pairwiseEntropy_def, pairwiseMutualInfo_def]
  have h1 : ∀ i : V, -∑ s : S, x (Sum.inl (i, s)) * Real.log (x (Sum.inl (i, s))) =
      ∑ s : S, tangScalarEntropy η (x (Sum.inl (i, s))) := fun i ↦ by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [tangScalarEntropy_of_le (hx _)]; ring
  have h2 : ∀ e : ℰ, -∑ s : S, ∑ t : S, x (Sum.inr (e, s, t)) * Real.log (x (Sum.inr (e, s, t))) =
      ∑ s : S, ∑ t : S, tangScalarEntropy η (x (Sum.inr (e, s, t))) := fun e ↦ by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [tangScalarEntropy_of_le (hx _)]; ring
  simp_rw [h1, h2]

/-- Interior `IsGFWAssumptions` for TRW LP Frank-Wolfe (`± trwApproxEntropy`) on `localPolytopePos`
for `0 < η`. -/
theorem trw_interior_isGFWAssumptions {V ℰ S : Type*} [Fintype V] [Fintype ℰ] [Fintype S]
    [DecidableEq V] (src dst : ℰ → V) {η : ℝ} (hη : 0 < η) (ρ : ℰ → ℝ)
    (θ : LPRelaxSpace V ℰ S) (hne : (localPolytopePos (S := S) src dst η).Nonempty) :
    IsGFWAssumptions (lpPositiveOrthant η) (tangLipschitzConst (S := S) src dst η ρ) 0
        (fun x ↦ lpEnergy θ x + trwApproxEntropy src dst ρ x)
        (fun x ↦ θ + tangRhoApproxEntropyGrad src dst η ρ x)
        (VariationalAnalysis.charIndicator (localPolytopePos src dst η)) ∧
      IsGFWAssumptions (lpPositiveOrthant η) (tangLipschitzConst (S := S) src dst η ρ) 0
        (fun x ↦ lpEnergy θ x - trwApproxEntropy src dst ρ x)
        (fun x ↦ θ - tangRhoApproxEntropyGrad src dst η ρ x)
        (VariationalAnalysis.charIndicator (localPolytopePos src dst η)) := by
  have hopen : IsOpen (lpPositiveOrthant (V := V) (ℰ := ℰ) (S := S) η) := by
    have heq : lpPositiveOrthant (V := V) (ℰ := ℰ) (S := S) η =
        ⋂ p : (V × S) ⊕ (ℰ × S × S), {x : LPRelaxSpace V ℰ S | η < x p} := by
      ext x; simp [lpPositiveOrthant_def]
    rw [heq]
    exact isOpen_iInter_of_finite fun p ↦ isOpen_lt continuous_const (PiLp.continuous_apply 2 _ p)
  have hconv : Convex ℝ (lpPositiveOrthant (V := V) (ℰ := ℰ) (S := S) η) := by
    intro x hx y hy a b ha hb hab p
    simp only [lpPositiveOrthant_def, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at hx hy ⊢
    by_cases ha0 : a = 0
    · subst ha0; simp only [zero_add] at hab; subst hab; simpa using hy p
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith [hx p, hy p]
  have hcomp : IsCompact (localPolytopePos (S := S) src dst η) := by
    have hcl : IsClosed {x : LPRelaxSpace V ℰ S | ∀ p, 2 * η ≤ x p} := by
      have heq : {x : LPRelaxSpace V ℰ S | ∀ p, 2 * η ≤ x p} =
          ⋂ p : (V × S) ⊕ (ℰ × S × S), {x : LPRelaxSpace V ℰ S | 2 * η ≤ x p} := by
        ext x; simp
      rw [heq]
      exact isClosed_iInter fun p ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ p)
    rw [localPolytopePos_def]
    exact (isCompact_localPolytope src dst).inter_right hcl
  have hconv_pos : Convex ℝ (localPolytopePos (S := S) src dst η) := by
    rw [localPolytopePos_def]
    exact (convex_localPolytope src dst).inter fun x hx y hy a b ha hb hab p ↦ by
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      nlinarith [hx p, hy p]
  have hsub : localPolytopePos (S := S) src dst η ⊆ lpPositiveOrthant η := fun x hx p ↦ by
    rw [localPolytopePos_def] at hx
    have h2 := hx.2 p
    linarith
  have hg := isStrongConvexRegAssumption_charIndicator hne hcomp hconv_pos hsub
  have hev : ∀ x ∈ lpPositiveOrthant (V := V) (ℰ := ℰ) (S := S) η,
      trwApproxEntropy src dst ρ =ᶠ[𝓝 x] tangRhoApproxEntropy src dst η ρ := fun x hx ↦
    Filter.eventually_of_mem (hopen.mem_nhds hx) fun z hz ↦
      trwApproxEntropy_eq_tangRhoApproxEntropy_of_le src dst ρ fun p ↦ (hz p).le
  have htang_add := isSemiConcaveAssumption_tang_add (S := S) src dst hη ρ θ
  have htang_sub := isSemiConcaveAssumption_tang_sub (S := S) src dst hη ρ θ
  refine ⟨⟨⟨htang_add.nonneg, hopen, hconv, fun x hx ↦ ?_, ?_⟩, hg⟩,
    ⟨⟨htang_sub.nonneg, hopen, hconv, fun x hx ↦ ?_, ?_⟩, hg⟩⟩
  · exact (htang_add.hasFDerivAt (Set.mem_univ x)).congr_of_eventuallyEq
      (Filter.EventuallyEq.rfl.add (hev x hx))
  · exact (htang_add.concaveOn.subset (Set.subset_univ _) hconv).congr fun x hx ↦ by
      dsimp only
      rw [trwApproxEntropy_eq_tangRhoApproxEntropy_of_le src dst ρ fun p ↦ (hx p).le]
  · exact (htang_sub.hasFDerivAt (Set.mem_univ x)).congr_of_eventuallyEq
      (Filter.EventuallyEq.rfl.sub (hev x hx))
  · exact (htang_sub.concaveOn.subset (Set.subset_univ _) hconv).congr fun x hx ↦ by
      dsimp only
      rw [trwApproxEntropy_eq_tangRhoApproxEntropy_of_le src dst ρ fun p ↦ (hx p).le]

/-- Boundary non-differentiability of TRW LP Frank-Wolfe on the connected 2-node, 1-edge, 2-label
CRF `LPRelaxSpace (Fin 2) (Fin 1) (Fin 2)` (`src = fun _ ↦ 0`, `dst = fun _ ↦ 1`): for any positive
edge weight `0 < ρ 0` and sign `|sgn| = 1`, at the lifted discrete vertex
`x₀ = lpPairwiseLift (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) ∈ localPolytope`, the objective
`E_LP ± H̃_TRW` fails `HasFDerivAt` due to the infinite slope of `t * log t` at `t = 0⁺`. -/
theorem not_hasFDerivAt_lpTRW_at_discreteVertex
    (θ : LPRelaxSpace (Fin 2) (Fin 1) (Fin 2))
    (ρ : Fin 1 → ℝ) (hρ : 0 < ρ 0) (sgn : ℝ) (hsgn : |sgn| = 1)
    (L : LPRelaxSpace (Fin 2) (Fin 1) (Fin 2) →L[ℝ] ℝ) :
    let x₀ : LPRelaxSpace (Fin 2) (Fin 1) (Fin 2) :=
      lpPairwiseLift (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ (1 : Fin 2))
        (fun _ : Fin 2 ↦ (0 : Fin 2))
    ¬ HasFDerivAt
        (fun z ↦ lpEnergy θ z +
          sgn * trwApproxEntropy (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ (1 : Fin 2)) ρ z)
        L x₀ := by
  intro x₀ hfd
  let src : Fin 1 → Fin 2 := fun _ ↦ 0
  let dst : Fin 1 → Fin 2 := fun _ ↦ 1
  let k₁ : (Fin 2 × Fin 2) ⊕ (Fin 1 × Fin 2 × Fin 2) :=
    Sum.inr ((0 : Fin 1), (1 : Fin 2), (1 : Fin 2))
  let e : LPRelaxSpace (Fin 2) (Fin 1) (Fin 2) := EuclideanSpace.single k₁ (1 : ℝ)
  have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x₀
  have hfd0 : HasFDerivAt (fun z ↦ lpEnergy θ z + sgn * trwApproxEntropy src dst ρ z)
      L (x₀ + (0 : ℝ) • e) := by
    simpa [src, dst] using hfd
  have hd : HasDerivAt
      ((fun z ↦ lpEnergy θ z + sgn * trwApproxEntropy src dst ρ z) ∘
        fun t : ℝ ↦ x₀ + t • e)
      (L e) 0 :=
    hfd0.comp_hasDerivAt (0 : ℝ) hline
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  have hslope_gt : Tendsto
      (fun t : ℝ ↦ t⁻¹ •
        (lpEnergy θ (x₀ + (0 + t) • e) + sgn * trwApproxEntropy src dst ρ (x₀ + (0 + t) • e) -
          (lpEnergy θ (x₀ + (0 : ℝ) • e) + sgn * trwApproxEntropy src dst ρ (x₀ + (0 : ℝ) • e))))
      (𝓝[>] (0 : ℝ)) (𝓝 (L e)) :=
    hd.mono_left (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt (Set.mem_Ioi.1 ht))
  have hx0_sing : ∀ i : Fin 2, singletonEntropy x₀ i = 0 := fun i ↦ by
    simp [singletonEntropy_def, x₀, lpPairwiseLift_def]
  have hx0_pair : pairwiseEntropy x₀ 0 = 0 := by
    simp [pairwiseEntropy_def, Fin.sum_univ_two, x₀, lpPairwiseLift_def]
  have hx0_trw : trwApproxEntropy src dst ρ x₀ = 0 := by
    simp [trwApproxEntropy_def, pairwiseMutualInfo_def, hx0_sing, hx0_pair]
  have hform : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t⁻¹ •
        (lpEnergy θ (x₀ + (0 + t) • e) + sgn * trwApproxEntropy src dst ρ (x₀ + (0 + t) • e) -
          (lpEnergy θ (x₀ + (0 : ℝ) • e) + sgn * trwApproxEntropy src dst ρ (x₀ + (0 : ℝ) • e))) =
      ⟪θ, e⟫ - sgn * ρ 0 * Real.log t := by
    refine Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_
    have hxt_sing : ∀ i : Fin 2, singletonEntropy (x₀ + t • e) i = 0 := fun i ↦ by
      simp [singletonEntropy_def, x₀, lpPairwiseLift_def, e, k₁, EuclideanSpace.single]
    have hxt_pair : pairwiseEntropy (x₀ + t • e) 0 = -(t * Real.log t) := by
      simp [pairwiseEntropy_def, Fin.sum_univ_two, x₀, lpPairwiseLift_def, e, k₁,
        EuclideanSpace.single, PiLp.single_apply]
    have hxt_trw : trwApproxEntropy src dst ρ (x₀ + t • e) = -(ρ 0 * (t * Real.log t)) := by
      simp [trwApproxEntropy_def, pairwiseMutualInfo_def, hxt_sing, hxt_pair]
    have hxt_en : lpEnergy θ (x₀ + t • e) = lpEnergy θ x₀ + t * ⟪θ, e⟫ := by
      simp [lpEnergy_def, inner_add_right, real_inner_smul_right]
    rw [zero_add, zero_smul, add_zero, smul_eq_mul, hxt_en, hxt_trw, hx0_trw]
    field_simp [ht.ne']
    ring
  have hlim_log : Tendsto (fun t : ℝ ↦ ⟪θ, e⟫ - sgn * ρ 0 * Real.log t)
      (𝓝[>] (0 : ℝ)) (𝓝 (L e)) :=
    hslope_gt.congr' hform
  rcases abs_eq (zero_le_one (α := ℝ)) |>.1 hsgn with rfl | rfl
  · have htop : Tendsto (fun t : ℝ ↦ ⟪θ, e⟫ - 1 * ρ 0 * Real.log t) (𝓝[>] (0 : ℝ)) atTop := by
      have hneg : Tendsto (fun t : ℝ ↦ -Real.log t) (𝓝[>] (0 : ℝ)) atTop :=
        Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
      have hmul : Tendsto (fun t : ℝ ↦ ρ 0 * (-Real.log t)) (𝓝[>] (0 : ℝ)) atTop :=
        Filter.Tendsto.const_mul_atTop hρ hneg
      have hsum := hmul.atTop_add (tendsto_const_nhds (x := ⟪θ, e⟫))
      exact hsum.congr fun t ↦ by ring
    exact not_tendsto_atTop_of_tendsto_nhds hlim_log htop
  · have hbot : Tendsto (fun t : ℝ ↦ ⟪θ, e⟫ - (-1 : ℝ) * ρ 0 * Real.log t)
        (𝓝[>] (0 : ℝ)) atBot := by
      have hmul : Tendsto (fun t : ℝ ↦ ρ 0 * Real.log t) (𝓝[>] (0 : ℝ)) atBot :=
        Filter.Tendsto.const_mul_atBot hρ Real.tendsto_log_nhdsGT_zero
      have hsum := hmul.atBot_add (tendsto_const_nhds (x := ⟪θ, e⟫))
      exact hsum.congr fun t ↦ by ring
    exact not_tendsto_atBot_of_tendsto_nhds hlim_log hbot

/-- On the connected 2-node, 1-edge, 2-label CRF (`src = fun _ ↦ 0`, `dst = fun _ ↦ 1`) with
`0 < ρ 0` and `|sgn| = 1`, TRW LP Frank-Wolfe (`E_LP ± H̃_TRW`) cannot satisfy `IsGFWAssumptions`
on any open domain containing `localPolytope`. -/
theorem not_isGFWAssumptions_lpTRW_on_localPolytope
    (domf : Set (LPRelaxSpace (Fin 2) (Fin 1) (Fin 2)))
    (Lf σg : ℝ) (θ : LPRelaxSpace (Fin 2) (Fin 1) (Fin 2))
    (ρ : Fin 1 → ℝ) (hρ : 0 < ρ 0)
    (gradf : LPRelaxSpace (Fin 2) (Fin 1) (Fin 2) → LPRelaxSpace (Fin 2) (Fin 1) (Fin 2))
    (sgn : ℝ) (hsgn : |sgn| = 1) :
    ¬ IsGFWAssumptions domf Lf σg
      (fun z ↦ lpEnergy θ z +
        sgn * trwApproxEntropy (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ (1 : Fin 2)) ρ z)
      gradf
      (VariationalAnalysis.charIndicator
        (localPolytope (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ (1 : Fin 2)))) := by
  intro hasm
  let x₀ : LPRelaxSpace (Fin 2) (Fin 1) (Fin 2) :=
    lpPairwiseLift (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ (1 : Fin 2))
      (fun _ : Fin 2 ↦ (0 : Fin 2))
  have hx0_mem : x₀ ∈ localPolytope (S := Fin 2)
      (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ (1 : Fin 2)) :=
    lpPairwiseLift_mem_localPolytope _ _ _
  have hx0_dom : x₀ ∈ {z | VariationalAnalysis.charIndicator
      (localPolytope (S := Fin 2) (fun _ : Fin 1 ↦ (0 : Fin 2))
        (fun _ : Fin 1 ↦ (1 : Fin 2))) z ≠ ⊤} := by
    rw [VariationalAnalysis.setOf_charIndicator_ne_top]
    exact hx0_mem
  exact not_hasFDerivAt_lpTRW_at_discreteVertex θ ρ hρ sgn hsgn (innerSL ℝ (gradf x₀))
    (hasm.semiConcave.hasFDerivAt (hasm.strongConvex.dom_subset hx0_dom))

/-- On the connected 2-node, 1-edge, 2-label CRF (`src = fun _ ↦ 0`, `dst = fun _ ↦ 1`) with
`|sgn| = 1`, Bethe LP Frank-Wolfe (`E_LP ± H̃_Bethe`) cannot satisfy `IsGFWAssumptions` on any open
domain containing `localPolytope`. -/
theorem not_isGFWAssumptions_lpBethe_on_localPolytope
    (domf : Set (LPRelaxSpace (Fin 2) (Fin 1) (Fin 2))) (Lf σg : ℝ)
    (θ : LPRelaxSpace (Fin 2) (Fin 1) (Fin 2))
    (gradf : LPRelaxSpace (Fin 2) (Fin 1) (Fin 2) → LPRelaxSpace (Fin 2) (Fin 1) (Fin 2))
    (sgn : ℝ) (hsgn : |sgn| = 1) :
    ¬ IsGFWAssumptions domf Lf σg
      (fun z ↦ lpEnergy θ z +
        sgn * betheApproxEntropy (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ (1 : Fin 2)) z)
      gradf
      (VariationalAnalysis.charIndicator
        (localPolytope (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ (1 : Fin 2)))) := by
  have heq : betheApproxEntropy (V := Fin 2) (ℰ := Fin 1) (S := Fin 2)
      (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ (1 : Fin 2)) =
      trwApproxEntropy (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ (1 : Fin 2))
        (fun _ ↦ 1) :=
    funext fun z ↦ (trwApproxEntropy_one_eq_betheApproxEntropy _ _ z).symm
  rw [heq]
  exact not_isGFWAssumptions_lpTRW_on_localPolytope domf Lf σg θ (fun _ ↦ 1) zero_lt_one gradf sgn
    hsgn

end TangSmoothEntropy

end LPRelaxation


end Papers.arxiv_2110_14759

end
