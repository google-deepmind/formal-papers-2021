module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bartosz Regula, "Tight constraints on probabilistic convertibility of quantum states",
arXiv:2112.11321 (v4), https://arxiv.org/abs/2112.11321 (Quantum 6, 817 (2022),
DOI: 10.22331/q-2022-09-22-817). Original paper copyright (c) 2021 Bartosz Regula, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import Mathlib.Basic.ENNReal.Basic
public import Papers.arxiv_2112_11321.Monotones
public import Papers.arxiv_2112_11321.Operations
public import TauCeti.Analysis.Matrix.Order

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.EReal.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Topology.Instances.Matrix

/-!
# Conic Strong Duality for Projective Robustness (`arXiv:2112.11321v4`)

Conic strong duality for projective robustness `Ω_F(ρ)`, free projective robustness `Ω_F^F(ρ)`,
their ratio formulations, the reciprocal dual `Ω_F(ρ)⁻¹`, and equality-constrained duals in
affine resource theories from Bartosz Regula, *"Tight constraints on probabilistic convertibility
of quantum states"* (`arXiv:2112.11321v4`), proved under standard Lean axioms.

## Main declarations (`namespace Papers.arxiv_2112_11321`)

- `freeProjRobustness_eq_sInf_freeCone`, `projRobustness_eq_sSup_dual`,
  `projRobustness_eq_sSup_ratio`, `freeProjRobustness_eq_sSup_dual`,
  `freeProjRobustness_eq_sSup_ratio` (Theorem 1(iii), Eqs. `\label{eq:thm_convex_progB}`;
  Corollary 3(ii), Eqs. `\label{eq:thm_convex_progAfree}`, lines 573–583, 629–633,
  701–707).
- `inv_projRobustness_eq_sInf_dual` (Theorem 7(ii) proof, lines 973–976).
- `projRobustness_eq_sSup_affine_dual`, `inv_projRobustness_eq_sInf_affine_dual`
  (Lemma 6, lines 829–870).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ComplexOrder ENNReal MatrixOrder Topology

namespace Papers.arxiv_2112_11321

/-! ### 1. Private Helpers for `EReal`/`ℝ≥0∞` Bridges and Cones -/

section Helpers

private lemma toENNReal_sInf_real_eq_sInf_ofReal {S : Set ℝ} (hS : ∀ x ∈ S, 0 ≤ x) :
    (sInf ((fun x : ℝ ↦ (x : EReal)) '' S)).toENNReal =
      sInf {r : ℝ≥0∞ | ∃ x ∈ S, r = ENNReal.ofReal x} := by
  have hp : ((sInf ((fun x : ℝ ↦ (x : EReal)) '' S)).toENNReal : EReal) =
      sInf ((fun x : ℝ ↦ (x : EReal)) '' S) :=
    EReal.coe_toENNReal (le_sInf <| by rintro _ ⟨x, hx, rfl⟩; exact EReal.coe_nonneg.mpr (hS x hx))
  refine le_antisymm (le_sInf <| by
    rintro _ ⟨x, hx, rfl⟩
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, hp, EReal.coe_ennreal_ofReal, max_eq_left (hS x hx)]
    exact sInf_le ⟨x, hx, rfl⟩) (by
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, hp]; refine le_sInf ?_; rintro _ ⟨x, hx, rfl⟩
    have h1 := EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (sInf_le (s := {r | ∃ x ∈ S, r = ENNReal.ofReal x}) ⟨x, hx, rfl⟩)
    rwa [EReal.coe_ennreal_ofReal, max_eq_left (hS x hx)] at h1)

private lemma toENNReal_sSup_real_eq_sSup_ofReal {T : Set ℝ} (hT : ∃ x₀ ∈ T, 0 ≤ x₀) :
    (sSup ((fun x : ℝ ↦ (x : EReal)) '' T)).toENNReal =
      sSup {r : ℝ≥0∞ | ∃ x ∈ T, r = ENNReal.ofReal x} := by
  let r : ℝ≥0∞ := sSup {r : ℝ≥0∞ | ∃ x ∈ T, r = ENNReal.ofReal x}
  change (sSup ((fun x : ℝ ↦ (x : EReal)) '' T)).toENNReal = r
  have hd : ((sSup ((fun x : ℝ ↦ (x : EReal)) '' T)).toENNReal : EReal) =
      sSup ((fun x : ℝ ↦ (x : EReal)) '' T) := EReal.coe_toENNReal (by
    obtain ⟨x₀, hx₀, hx₀_nn⟩ := hT
    exact (EReal.coe_nonneg.mpr hx₀_nn).trans (le_sSup ⟨x₀, hx₀, rfl⟩))
  refine le_antisymm (by
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, hd]; refine sSup_le ?_; rintro _ ⟨x, hx, rfl⟩
    calc (x : EReal) ≤ ((max x 0 : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (le_max_left x 0)
      _ = (ENNReal.ofReal x : EReal) := EReal.coe_ennreal_ofReal.symm
      _ ≤ (r : EReal) := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_sSup ⟨x, hx, rfl⟩))
    (sSup_le <| by
      rintro _ ⟨x, hx, rfl⟩
      rw [← EReal.real_coe_toENNReal x]; exact EReal.toENNReal_le_toENNReal (le_sSup ⟨x, hx, rfl⟩))

private lemma sSup_eq_top_of_forall_ofReal_le {S : Set ℝ≥0∞}
    (h : ∀ t : ℝ, 0 < t → ∃ x ∈ S, ENNReal.ofReal t ≤ x) : sSup S = ⊤ := by
  by_contra hne
  let t : ℝ := (sSup S).toReal + 1
  have ht : 0 < t := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  obtain ⟨x, hx, htx⟩ := h t ht
  exact not_lt_of_ge (htx.trans (le_sSup hx))
    ((ENNReal.ofReal_toReal hne) ▸ (ENNReal.ofReal_lt_ofReal_iff ht).mpr (lt_add_one _))

private def nonnegRealCone : ProperCone ℝ ℝ where
  carrier := Set.Ici 0
  add_mem' hx hy := add_nonneg hx hy
  zero_mem' := le_rfl
  smul_mem' c {_} hx := by change 0 ≤ (c : ℝ) * _; exact mul_nonneg c.2 hx
  isClosed' := isClosed_Ici

private lemma innerDual_nonnegRealCone :
    ProperCone.innerDual (nonnegRealCone : Set ℝ) = nonnegRealCone := by
  ext x; rw [ProperCone.mem_innerDual]
  change (∀ ⦃y : ℝ⦄, 0 ≤ y → 0 ≤ inner ℝ y x) ↔ 0 ≤ x
  exact ⟨fun h ↦ by simpa only [RCLike.inner_apply, conj_trivial, mul_one] using h zero_le_one,
    fun hx y hy ↦ mul_nonneg hx hy⟩

private lemma mem_interior_nonnegRealCone_iff {x : ℝ} :
    x ∈ interior (nonnegRealCone : Set ℝ) ↔ 0 < x := by
  change x ∈ interior (Set.Ici (0 : ℝ)) ↔ 0 < x; rw [interior_Ici]; rfl

private def freeProperCone {m : Type*} [Fintype m] {F : Set (Matrix m m ℂ)}
    (hF : IsConvexResourceSet F) (hne : F.Nonempty) :
    ProperCone ℝ (Matrix.HermFrobenius m) where
  carrier := {X | X.toMatrix ∈ freeCone F}
  add_mem' hX hY := add_mem_freeCone hF.convex hX hY
  zero_mem' := zero_mem_freeCone hne
  smul_mem' c _ hX := smul_mem_freeCone c.2 hX
  isClosed' := (isClosed_freeCone hF.toIsResourceSet.1 hF.toIsResourceSet.2).preimage
    Matrix.HermFrobenius.continuous_toMatrix

private lemma mem_innerDual_freeProperCone_iff {m : Type*} [Fintype m]
    {F : Set (Matrix m m ℂ)} (hF : IsConvexResourceSet F) (hne : F.Nonempty)
    {Y : Matrix.HermFrobenius m} :
    Y ∈ ProperCone.innerDual (freeProperCone hF hne : Set (Matrix.HermFrobenius m)) ↔
      Y.toMatrix ∈ freeDualCone F := by
  rw [ProperCone.mem_innerDual, mem_freeDualCone_iff]
  refine ⟨fun h ↦ ⟨Y.isHermitian_toMatrix, fun σ hσ ↦ ?_⟩, fun ⟨_, h⟩ X hX ↦ ?_⟩
  · have h0 : 0 ≤ inner ℝ (Matrix.HermFrobenius.ofIsHermitian σ
        (hF.toIsResourceSet.1 σ hσ).isHermitian) Y := h (subset_freeCone F hσ)
    rwa [Matrix.HermFrobenius.inner_eq_re_trace_mul, ← Matrix.hermTraceInner_def,
      Matrix.hermTraceInner_comm, Matrix.HermFrobenius.toMatrix_ofIsHermitian] at h0
  · obtain ⟨c, hc, σ, hσ, hX_eq⟩ := mem_freeCone_iff.mp hX
    rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, ← Matrix.hermTraceInner_def,
      Matrix.hermTraceInner_comm, hX_eq, Matrix.hermTraceInner_smul_right]
    exact mul_nonneg hc (h σ hσ)

private lemma hermTraceInner_one_density {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    Matrix.hermTraceInner (1 : Matrix m m ℂ) ρ = 1 := by
  have hre : ρ.trace.re = 1 := hρ.re_trace; rw [Matrix.hermTraceInner_def, Matrix.one_mul, hre]

private lemma add_mem_freeDualCone {m : Type*} [Fintype m] {F : Set (Matrix m m ℂ)}
    {X Y : Matrix m m ℂ} (hX : X ∈ freeDualCone F) (hY : Y ∈ freeDualCone F) :
    X + Y ∈ freeDualCone F :=
  ⟨hX.1.add hY.1, fun σ hσ ↦ by
    rw [Matrix.hermTraceInner_add_left]; exact add_nonneg (hX.2 σ hσ) (hY.2 σ hσ)⟩

private lemma smul_mem_freeDualCone {m : Type*} [Fintype m] {F : Set (Matrix m m ℂ)}
    {X : Matrix m m ℂ} {c : ℝ} (hc : 0 ≤ c) (hX : X ∈ freeDualCone F) :
    c • X ∈ freeDualCone F :=
  ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hX.1.eq], fun σ hσ ↦ by
    rw [Matrix.hermTraceInner_smul_left]; exact mul_nonneg hc (hX.2 σ hσ)⟩

end Helpers

/-! ### 2. Unified Conic Slater Strong Duality Engine -/

section ConicCore

/-- Unified Slater strong duality core for sandwich conic programs over `Matrix.HermFrobenius m`. -/
private lemma conic_duality_sandwich_core {m : Type*} [Fintype m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix)
    (K_X K₁ : ProperCone ℝ (Matrix.HermFrobenius m))
    (hK_X_le : ∀ X ∈ K_X, X.toMatrix.PosSemidef)
    (hK₁_le : ∀ S ∈ K₁, S.toMatrix.PosSemidef)
    (P : Matrix.HermFrobenius m →L[ℝ] Matrix.HermFrobenius m)
    (hP_symm : ∀ X W : Matrix.HermFrobenius m, inner ℝ (P X) W = inner ℝ X (P W)) :
    sInf {r : ℝ≥0∞ | ∃ γ : ℝ, 0 ≤ γ ∧ r = ENNReal.ofReal γ ∧
        ∃ X ∈ K_X, P X = 0 ∧ (∃ S₁ ∈ K₁, X.toMatrix - ρ = S₁.toMatrix) ∧
          X.toMatrix ≤ γ • ρ} =
      sSup {r : ℝ≥0∞ | ∃ A_H B_H W : Matrix.HermFrobenius m,
        A_H ∈ ProperCone.innerDual (K₁ : Set (Matrix.HermFrobenius m)) ∧
        B_H.toMatrix.PosSemidef ∧ Matrix.hermTraceInner B_H.toMatrix ρ ≤ 1 ∧
        B_H - A_H - P W ∈ ProperCone.innerDual (K_X : Set (Matrix.HermFrobenius m)) ∧
        r = ENNReal.ofReal (Matrix.hermTraceInner A_H.toMatrix ρ)} := by
  classical
  let H := Matrix.HermFrobenius m
  let E₁ := WithLp 2 (ℝ × H); let E₂ := WithLp 2 (H × H); let E := WithLp 2 (E₁ × E₂)
  let G₁ := WithLp 2 (H × H); let G := WithLp 2 (G₁ × H)
  let K : ProperCone ℝ E :=
    (nonnegRealCone.prodLp K_X).prodLp (K₁.prodLp (ProperCone.hermPsdCone m))
  let I_H : H := Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one
  let ρ_H : H := Matrix.HermFrobenius.ofIsHermitian ρ hρ.isHermitian
  let pγ := (WithLp.fstL 2 ℝ ℝ H).comp (WithLp.fstL 2 ℝ E₁ E₂)
  let pX := (WithLp.sndL 2 ℝ ℝ H).comp (WithLp.fstL 2 ℝ E₁ E₂)
  let pS₁ := (WithLp.fstL 2 ℝ H H).comp (WithLp.sndL 2 ℝ E₁ E₂)
  let pS₂ := (WithLp.sndL 2 ℝ H H).comp (WithLp.sndL 2 ℝ E₁ E₂)
  let toG₁ := (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap
  let toG := (WithLp.prodContinuousLinearEquiv 2 ℝ G₁ H).symm.toContinuousLinearMap
  let A_op : E →L[ℝ] G :=
    toG.comp ((toG₁.comp ((pX - pS₁).prod (pγ.smulRight ρ_H - pX - pS₂))).prod (P.comp pX))
  let b_vec : G := WithLp.toLp 2 (WithLp.toLp 2 (ρ_H, 0), 0)
  let c_vec : E := WithLp.toLp 2 (WithLp.toLp 2 ((1 : ℝ), (0 : H)), WithLp.toLp 2 (0, 0))
  have hslack : ∀ y : G, c_vec - A_op.adjoint y =
      WithLp.toLp 2 (WithLp.toLp 2 (1 - inner ℝ ρ_H y.fst.snd,
        y.fst.snd - y.fst.fst - P y.snd), WithLp.toLp 2 (y.fst.fst, y.fst.snd)) := fun y ↦ by
    have hadj : A_op.adjoint y =
        WithLp.toLp 2 (WithLp.toLp 2 (inner ℝ ρ_H y.fst.snd, y.fst.fst - y.fst.snd + P y.snd),
          WithLp.toLp 2 (-y.fst.fst, -y.fst.snd)) := by
      apply ext_inner_left ℝ; intro z; rw [ContinuousLinearMap.adjoint_inner_right]
      have hl : inner ℝ (A_op z) y = inner ℝ (z.fst.snd - z.snd.fst) y.fst.fst +
          inner ℝ (z.fst.fst • ρ_H - z.fst.snd - z.snd.snd) y.fst.snd +
          inner ℝ (P z.fst.snd) y.snd := by
        change inner ℝ (WithLp.toLp 2 (WithLp.toLp 2 (z.fst.snd - z.snd.fst,
          z.fst.fst • ρ_H - z.fst.snd - z.snd.snd), P z.fst.snd)) y = _
        rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]; rfl
      have hr : inner ℝ z (WithLp.toLp 2 (WithLp.toLp 2 (inner ℝ ρ_H y.fst.snd,
            y.fst.fst - y.fst.snd + P y.snd), WithLp.toLp 2 (-y.fst.fst, -y.fst.snd))) =
          inner ℝ z.fst.fst (inner ℝ ρ_H y.fst.snd) +
            inner ℝ z.fst.snd (y.fst.fst - y.fst.snd + P y.snd) +
            (inner ℝ z.snd.fst (-y.fst.fst) + inner ℝ z.snd.snd (-y.fst.snd)) := by
        rw [WithLp.prod_inner_apply]
        change inner ℝ z.fst (WithLp.toLp 2 (inner ℝ ρ_H y.fst.snd,
            y.fst.fst - y.fst.snd + P y.snd)) +
          inner ℝ z.snd (WithLp.toLp 2 (-y.fst.fst, -y.fst.snd)) = _
        rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]; rfl
      have hP_zy : inner ℝ (P z.fst.snd) y.snd = inner ℝ z.fst.snd (P y.snd) := hP_symm _ _
      rw [hl, hr, hP_zy]
      simp only [inner_sub_left, inner_smul_left, inner_add_right, inner_sub_right, inner_neg_right,
        RCLike.inner_apply, conj_trivial]; ring
    rw [hadj]
    exact (WithLp.equiv 2 (E₁ × E₂)).injective (Prod.ext
      ((WithLp.equiv 2 (ℝ × H)).injective (Prod.ext rfl (by
        change (0 : H) - (y.fst.fst - y.fst.snd + P y.snd) = y.fst.snd - y.fst.fst - P y.snd
        abel)))
      ((WithLp.equiv 2 (H × H)).injective (Prod.ext
        (by change (0 : H) - -y.fst.fst = y.fst.fst; abel)
        (by change (0 : H) - -y.fst.snd = y.fst.snd; abel))))
  have hSlater : K.HasDualSlater A_op c_vec := by
    refine ⟨WithLp.toLp 2 (WithLp.toLp 2 ((1 / 4 : ℝ) • I_H, (1 / 2 : ℝ) • I_H), 0), ?_⟩
    rw [hslack, ProperCone.innerDual_prodLp, ProperCone.innerDual_prodLp,
      ProperCone.innerDual_prodLp, ProperCone.mem_interior_prodLp_iff,
      ProperCone.mem_interior_prodLp_iff, ProperCone.mem_interior_prodLp_iff,
      innerDual_nonnegRealCone, ProperCone.innerDual_hermPsdCone, mem_interior_nonnegRealCone_iff]
    have hρ_half : inner ℝ ρ_H ((1 / 2 : ℝ) • I_H) = 1 / 2 := by
      have hre : ρ.trace.re = 1 := hρ.re_trace
      rw [inner_smul_right, Matrix.HermFrobenius.inner_eq_re_trace_mul]
      change (1 / 2 : ℝ) * (ρ * 1).trace.re = 1 / 2; rw [Matrix.mul_one, hre, mul_one]
    have hq_int : (1 / 4 : ℝ) • I_H ∈ interior (ProperCone.hermPsdCone m : Set H) :=
      ProperCone.mem_interior_hermPsdCone_iff.mpr (Matrix.PosDef.one.smul (by norm_num))
    have hh_int : (1 / 2 : ℝ) • I_H ∈ interior (ProperCone.hermPsdCone m : Set H) :=
      ProperCone.mem_interior_hermPsdCone_iff.mpr (Matrix.PosDef.one.smul (by norm_num))
    refine ⟨⟨by change 0 < 1 - inner ℝ ρ_H ((1 / 2 : ℝ) • I_H); linarith, ?_⟩, ?_, hh_int⟩
    · change (1 / 2 : ℝ) • I_H - (1 / 4 : ℝ) • I_H - P 0 ∈
        interior (ProperCone.innerDual (K_X : Set H) : Set H)
      rw [show (1 / 2 : ℝ) • I_H - (1 / 4 : ℝ) • I_H - P 0 = (1 / 4 : ℝ) • I_H by
        rw [map_zero, sub_zero, ← sub_smul]; norm_num]
      exact interior_mono (t := (ProperCone.innerDual (K_X : Set H) : Set H))
        (fun Y hY X hX ↦ ProperCone.inner_nonneg_of_mem_hermPsdCone (hK_X_le X hX) hY) hq_int
    · exact interior_mono (t := (ProperCone.innerDual (K₁ : Set H) : Set H))
        (fun Y hY S hS ↦ ProperCone.inner_nonneg_of_mem_hermPsdCone (hK₁_le S hS) hY) hq_int
  have hinner_c : ∀ z : E, inner ℝ c_vec z = z.fst.fst := fun z ↦ by
    change inner ℝ (WithLp.toLp 2 (WithLp.toLp 2 ((1 : ℝ), (0 : H)),
      WithLp.toLp 2 ((0 : H), (0 : H)))) z = z.fst.fst
    simp only [WithLp.prod_inner_apply, inner_zero_left, add_zero, RCLike.inner_apply,
      conj_trivial, mul_one]; rfl
  have hinner_b : ∀ y : G, inner ℝ b_vec y = Matrix.hermTraceInner y.fst.fst.toMatrix ρ :=
    fun y ↦ by
      change inner ℝ (WithLp.toLp 2 (WithLp.toLp 2 (ρ_H, (0 : H)), (0 : H))) y = _
      rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp, WithLp.prod_inner_apply, WithLp.ofLp_toLp,
        inner_zero_left, inner_zero_left, add_zero, add_zero,
        Matrix.HermFrobenius.inner_eq_re_trace_mul, ← Matrix.hermTraceInner_def,
        Matrix.hermTraceInner_comm]; rfl
  let P_set : Set ℝ := {γ : ℝ | 0 ≤ γ ∧ ∃ X ∈ K_X, P X = 0 ∧
    (∃ S₁ ∈ K₁, X.toMatrix - ρ = S₁.toMatrix) ∧ X.toMatrix ≤ γ • ρ}
  have hP_img : (fun x : E ↦ (inner ℝ c_vec x : EReal)) '' K.primalFeasible A_op b_vec =
      (fun γ : ℝ ↦ (γ : EReal)) '' P_set := by
    ext v; simp only [Set.mem_image]
    refine ⟨fun ⟨z, ⟨hzK, hzA⟩, hv⟩ ↦ ?_,
      fun ⟨γ, ⟨hγ, X, hX, hPX, ⟨S₁, hS₁, hsub⟩, hle⟩, hv⟩ ↦ ?_⟩
    · have h1 := congrArg (fun g : G ↦ g.fst.fst.toMatrix) hzA
      have h2 := congrArg (fun g : G ↦ g.fst.snd.toMatrix) hzA
      change z.fst.snd.toMatrix - z.snd.fst.toMatrix = ρ at h1
      change z.fst.fst • ρ - z.fst.snd.toMatrix - z.snd.snd.toMatrix = 0 at h2
      refine ⟨z.fst.fst, ⟨hzK.1.1, z.fst.snd, hzK.1.2, congrArg (fun g : G ↦ g.snd) hzA,
        ⟨z.snd.fst, hzK.2.1, by rw [← h1]; abel⟩, ?_⟩,
        (congrArg ((↑) : ℝ → EReal) (hinner_c z).symm).trans hv⟩
      rw [Matrix.le_iff, show z.fst.fst • ρ - z.fst.snd.toMatrix = z.snd.snd.toMatrix by
        rw [← sub_eq_zero]; exact h2]
      exact hzK.2.2
    · let z : E := WithLp.toLp 2 (WithLp.toLp 2 (γ, X), WithLp.toLp 2 (S₁,
        Matrix.HermFrobenius.ofIsHermitian (γ • ρ - X.toMatrix) (Matrix.le_iff.mp hle).isHermitian))
      refine ⟨z, ⟨⟨⟨hγ, hX⟩, ⟨hS₁, Matrix.le_iff.mp hle⟩⟩, ?_⟩,
        (congrArg ((↑) : ℝ → EReal) (hinner_c z)).trans hv⟩
      exact (WithLp.equiv 2 (G₁ × H)).injective (Prod.ext
        ((WithLp.equiv 2 (H × H)).injective (Prod.ext
          (Matrix.HermFrobenius.toMatrix_injective (by
            change X.toMatrix - S₁.toMatrix = ρ; rw [← hsub]; abel))
          (Matrix.HermFrobenius.toMatrix_injective (by
            change γ • ρ - X.toMatrix - (γ • ρ - X.toMatrix) = 0; abel)))) hPX)
  let T_set : Set ℝ := {x : ℝ | ∃ A_H B_H W : H, A_H ∈ ProperCone.innerDual (K₁ : Set H) ∧
    B_H.toMatrix.PosSemidef ∧ Matrix.hermTraceInner B_H.toMatrix ρ ≤ 1 ∧
    B_H - A_H - P W ∈ ProperCone.innerDual (K_X : Set H) ∧
    x = Matrix.hermTraceInner A_H.toMatrix ρ}
  have hT_img : (fun y : G ↦ (inner ℝ b_vec y : EReal)) '' K.dualFeasible A_op c_vec =
      (fun x : ℝ ↦ (x : EReal)) '' T_set := by
    have hdm : ∀ y : G, y ∈ K.dualFeasible A_op c_vec ↔
        y.fst.fst ∈ ProperCone.innerDual (K₁ : Set H) ∧ y.fst.snd.toMatrix.PosSemidef ∧
        Matrix.hermTraceInner y.fst.snd.toMatrix ρ ≤ 1 ∧
        y.fst.snd - y.fst.fst - P y.snd ∈ ProperCone.innerDual (K_X : Set H) := fun y ↦ by
      rw [ProperCone.mem_dualFeasible_iff, hslack, ProperCone.innerDual_prodLp,
        ProperCone.innerDual_prodLp, ProperCone.innerDual_prodLp, ProperCone.mem_prodLp_iff,
        ProperCone.mem_prodLp_iff, ProperCone.mem_prodLp_iff, innerDual_nonnegRealCone,
        ProperCone.innerDual_hermPsdCone, ProperCone.mem_hermPsdCone_iff]
      change (0 ≤ 1 - inner ℝ ρ_H y.fst.snd ∧
          y.fst.snd - y.fst.fst - P y.snd ∈ ProperCone.innerDual (K_X : Set H)) ∧
        y.fst.fst ∈ ProperCone.innerDual (K₁ : Set H) ∧ y.fst.snd.toMatrix.PosSemidef ↔ _
      have hρy : inner ℝ ρ_H y.fst.snd = Matrix.hermTraceInner y.fst.snd.toMatrix ρ := by
        rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, ← Matrix.hermTraceInner_def,
          Matrix.hermTraceInner_comm]; rfl
      rw [hρy, sub_nonneg]; tauto
    ext v; simp only [Set.mem_image]
    refine ⟨fun ⟨y, hy, hv⟩ ↦ let ⟨h1, h2, h3, h4⟩ := (hdm y).mp hy
        ⟨Matrix.hermTraceInner y.fst.fst.toMatrix ρ, ⟨y.fst.fst, y.fst.snd, y.snd, h1, h2, h3, h4,
          rfl⟩, (congrArg ((↑) : ℝ → EReal) (hinner_b y).symm).trans hv⟩,
      fun ⟨x, ⟨A_H, B_H, W, h1, h2, h3, h4, hx⟩, hv⟩ ↦
        let y : G := WithLp.toLp 2 (WithLp.toLp 2 (A_H, B_H), W)
        ⟨y, (hdm y).mpr ⟨h1, h2, h3, h4⟩,
          (congrArg ((↑) : ℝ → EReal) ((hinner_b y).trans hx.symm)).trans hv⟩⟩
  calc _ = (K.primalOptVal A_op b_vec c_vec).toENNReal := by
        rw [ProperCone.primalOptVal_def, hP_img,
          toENNReal_sInf_real_eq_sInf_ofReal (S := P_set) (fun _ h ↦ h.1)]
        congr 1; ext r; simp only [Set.mem_ofPred_eq, P_set]
        exact exists_congr fun γ ↦
          ⟨fun ⟨hγ, hr, hX⟩ ↦ ⟨⟨hγ, hX⟩, hr⟩, fun ⟨⟨hγ, hX⟩, hr⟩ ↦ ⟨hγ, hr, hX⟩⟩
    _ = (K.dualOptVal A_op b_vec c_vec).toENNReal :=
        congrArg EReal.toENNReal hSlater.dualOptVal_eq_primalOptVal.symm
    _ = _ := by
        rw [ProperCone.dualOptVal_def, hT_img,
          toENNReal_sSup_real_eq_sSup_ofReal (T := T_set)
            ⟨0, ⟨0, 0, 0, zero_mem _, Matrix.PosSemidef.zero, by simp,
              by rw [map_zero, sub_zero, sub_zero]; exact zero_mem _, by simp⟩, le_rfl⟩]
        congr 1; ext r; simp only [Set.mem_ofPred_eq, T_set]
        exact ⟨fun ⟨_, ⟨A_H, B_H, W, h1, h2, h3, h4, rfl⟩, hr⟩ ↦ ⟨A_H, B_H, W, h1, h2, h3, h4, hr⟩,
          fun ⟨A_H, B_H, W, h1, h2, h3, h4, hr⟩ ↦ ⟨_, ⟨A_H, B_H, W, h1, h2, h3, h4, rfl⟩, hr⟩⟩

end ConicCore

/-! ### 3. Conic Duals for `projRobustness` and `freeProjRobustness` -/

section ConvexDuality

/-- Unnormalized cone-sandwich infimum formulation of `freeProjRobustness F ρ`. -/
theorem freeProjRobustness_eq_sInf_freeCone {m : Type*} [Fintype m]
    {F : Set (Matrix m m ℂ)} (hF : ∀ σ ∈ F, σ.IsDensityMatrix)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    freeProjRobustness F ρ =
      sInf {r : ℝ≥0∞ | ∃ γ : ℝ, 0 ≤ γ ∧ r = ENNReal.ofReal γ ∧
        ∃ X ∈ freeCone F, X - ρ ∈ freeCone F ∧ X ≤ γ • ρ} := by
  rw [freeProjRobustness_eq_sInf hF hρ]; congr 1; ext r; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨σ, hσ, lam, mu, hlam, hmu, hr, h1, h2⟩ ↦
      ⟨lam * mu, mul_nonneg hlam hmu, hr, lam • σ, ⟨lam, hlam, σ, hσ, rfl⟩, h1, by
        have h' := (Matrix.le_iff.mp h2).smul hlam
        rw [smul_sub, smul_smul] at h'; exact Matrix.le_iff.mpr h'⟩,
    fun ⟨γ, hγ, hr, _, ⟨lam, hlam, σ, hσ, rfl⟩, h1, h2⟩ ↦ ?_⟩
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · exfalso; rw [zero_smul] at h1
    have htr : 0 ≤ RCLike.re ((0 : Matrix m m ℂ) - ρ).trace :=
      (RCLike.nonneg_iff.mp (freeCone_posSemidef hF h1).trace_nonneg).1
    rw [zero_sub, Matrix.trace_neg, map_neg, hρ.re_trace] at htr; linarith
  · refine ⟨σ, hσ, lam, lam⁻¹ * γ, hlam_pos.le, mul_nonneg (inv_nonneg.mpr hlam_pos.le) hγ,
      by rw [← mul_assoc, mul_inv_cancel₀ hlam_pos.ne', one_mul]; exact hr, h1, ?_⟩
    have h' := (Matrix.le_iff.mp h2).smul (inv_nonneg.mpr hlam_pos.le)
    rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul] at h'
    exact Matrix.le_iff.mpr h'

private lemma sSup_dual_empty {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) {P : Matrix m m ℂ → Prop}
    (hP_one : ∀ t : ℝ, 0 < t → P (t • 1)) :
    sSup {r : ℝ≥0∞ | ∃ A B : Matrix m m ℂ, P A ∧ B.PosSemidef ∧
      Matrix.hermTraceInner B ρ = 1 ∧ B - A ∈ freeDualCone (∅ : Set (Matrix m m ℂ)) ∧
      r = ENNReal.ofReal (Matrix.hermTraceInner A ρ)} = ⊤ :=
  sSup_eq_top_of_forall_ofReal_le fun t ht ↦ ⟨ENNReal.ofReal t, ⟨t • 1, 1, hP_one t ht,
    Matrix.PosSemidef.one, hermTraceInner_one_density hρ,
    ⟨Matrix.isHermitian_one.sub (Matrix.PosSemidef.one.smul ht.le).isHermitian,
      fun _ h ↦ False.elim h⟩,
    congrArg ENNReal.ofReal (by
      rw [Matrix.hermTraceInner_smul_left, hermTraceInner_one_density hρ, mul_one])⟩, le_rfl⟩

private lemma conic_duality_convex_dual {m : Type*} [Fintype m] [DecidableEq m]
    {F : Set (Matrix m m ℂ)} (hF : IsConvexResourceSet F) (hne : F.Nonempty)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix)
    (K₁ : ProperCone ℝ (Matrix.HermFrobenius m))
    (hK₁_le : ∀ S ∈ K₁, S.toMatrix.PosSemidef) {P : Matrix m m ℂ → Prop}
    (hP_iff : ∀ A_H : Matrix.HermFrobenius m,
      A_H ∈ ProperCone.innerDual (K₁ : Set (Matrix.HermFrobenius m)) ↔ P A_H.toMatrix)
    (hP_herm : ∀ {A : Matrix m m ℂ}, P A → A.IsHermitian)
    (hP_add : ∀ {A : Matrix m m ℂ} {t : ℝ}, 0 ≤ t → P A → P (A + t • 1)) :
    sInf {r : ℝ≥0∞ | ∃ γ : ℝ, 0 ≤ γ ∧ r = ENNReal.ofReal γ ∧
        ∃ X ∈ freeCone F, (∃ S₁ ∈ K₁, X - ρ = S₁.toMatrix) ∧ X ≤ γ • ρ} =
      sSup {r : ℝ≥0∞ | ∃ A B : Matrix m m ℂ, P A ∧ B.PosSemidef ∧
        Matrix.hermTraceInner B ρ = 1 ∧ B - A ∈ freeDualCone F ∧
        r = ENNReal.ofReal (Matrix.hermTraceInner A ρ)} := by
  have hF_dm : ∀ σ ∈ F, σ.IsDensityMatrix := hF.toIsResourceSet.1
  let P0 : Matrix.HermFrobenius m →L[ℝ] Matrix.HermFrobenius m := 0
  have hcore := conic_duality_sandwich_core hρ (freeProperCone hF hne) K₁
    (fun _ h ↦ freeCone_posSemidef hF_dm h) hK₁_le P0 (fun _ _ ↦ by simp [P0])
  have hprimal : sInf {r : ℝ≥0∞ | ∃ γ : ℝ, 0 ≤ γ ∧ r = ENNReal.ofReal γ ∧
        ∃ X ∈ freeCone F, (∃ S₁ ∈ K₁, X - ρ = S₁.toMatrix) ∧ X ≤ γ • ρ} =
      sInf {r : ℝ≥0∞ | ∃ γ : ℝ, 0 ≤ γ ∧ r = ENNReal.ofReal γ ∧
        ∃ X ∈ freeProperCone hF hne, P0 X = 0 ∧
          (∃ S₁ ∈ K₁, X.toMatrix - ρ = S₁.toMatrix) ∧ X.toMatrix ≤ γ • ρ} := by
    congr 1; ext r; simp only [Set.mem_ofPred_eq]
    refine exists_congr fun γ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun ⟨X, hX, hS₁, hXγ⟩ ↦ ⟨Matrix.HermFrobenius.ofIsHermitian X
          (freeCone_posSemidef hF_dm hX).isHermitian, hX, rfl, hS₁, hXγ⟩,
      fun ⟨X, hX, _, hS₁, hXγ⟩ ↦ ⟨X.toMatrix, hX, hS₁, hXγ⟩⟩
  rw [hprimal, hcore]; refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨A_H, B_H, _, hA_H, hB_psd, hBρ, hBA, rfl⟩
    rw [hP_iff] at hA_H
    rw [show P0 _ = 0 from rfl, sub_zero, mem_innerDual_freeProperCone_iff, map_sub] at hBA
    let t : ℝ := 1 - Matrix.hermTraceInner B_H.toMatrix ρ; have ht : 0 ≤ t := sub_nonneg.mpr hBρ
    have hle_obj : Matrix.hermTraceInner A_H.toMatrix ρ ≤
        Matrix.hermTraceInner (A_H.toMatrix + t • 1) ρ := by
      rw [Matrix.hermTraceInner_add_left, Matrix.hermTraceInner_smul_left,
        hermTraceInner_one_density hρ, mul_one]; linarith
    exact (ENNReal.ofReal_le_ofReal hle_obj).trans (le_sSup ⟨A_H.toMatrix + t • 1,
      B_H.toMatrix + t • 1, hP_add ht hA_H, hB_psd.add (Matrix.PosSemidef.one.smul ht), by
        rw [Matrix.hermTraceInner_add_left, Matrix.hermTraceInner_smul_left,
          hermTraceInner_one_density hρ, mul_one]; dsimp only [t]; ring,
      by rwa [show B_H.toMatrix + t • 1 - (A_H.toMatrix + t • 1) =
        B_H.toMatrix - A_H.toMatrix by abel], rfl⟩)
  · rintro _ ⟨A, B, hA, hB, hBρ, hBA, rfl⟩
    refine le_sSup ⟨Matrix.HermFrobenius.ofIsHermitian A (hP_herm hA),
      Matrix.HermFrobenius.ofIsHermitian B hB.isHermitian, 0,
      (hP_iff _).mpr hA, hB, hBρ.le, ?_, rfl⟩
    rw [show P0 0 = 0 from rfl, sub_zero, mem_innerDual_freeProperCone_iff, map_sub,
      Matrix.HermFrobenius.toMatrix_ofIsHermitian, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
    exact hBA

/-- Conic dual representation of `projRobustness F ρ` for any convex resource set `F` and density
matrix `ρ`. -/
theorem projRobustness_eq_sSup_dual {m : Type*} [Fintype m]
    {F : Set (Matrix m m ℂ)} (hF : IsConvexResourceSet F)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    projRobustness F ρ =
      sSup {r : ℝ≥0∞ | ∃ A B : Matrix m m ℂ, A.PosSemidef ∧ B.PosSemidef ∧
        Matrix.hermTraceInner B ρ = 1 ∧ B - A ∈ freeDualCone F ∧
        r = ENNReal.ofReal (Matrix.hermTraceInner A ρ)} := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | hne
  · rw [show projRobustness (∅ : Set (Matrix m m ℂ)) ρ = ⊤ by simp [projRobustness_def],
      sSup_dual_empty hρ (fun _ ht ↦ Matrix.PosSemidef.one.smul ht.le)]
  · rw [← conic_duality_convex_dual hF hne hρ (ProperCone.hermPsdCone m) (fun _ h ↦ h)
      (P := Matrix.PosSemidef)
      (fun _ ↦ by rw [ProperCone.innerDual_hermPsdCone, ProperCone.mem_hermPsdCone_iff])
      (fun hA ↦ hA.isHermitian) (fun ht hA ↦ hA.add (Matrix.PosSemidef.one.smul ht)),
      projRobustness_eq_sInf_freeCone hF.toIsResourceSet.1 hρ]
    congr 1; ext r; simp only [Set.mem_ofPred_eq]
    refine exists_congr fun γ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      exists_congr fun X ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
        ⟨fun hle ↦ ⟨Matrix.HermFrobenius.ofIsHermitian (X - ρ) (Matrix.le_iff.mp hle).isHermitian,
          Matrix.le_iff.mp hle, rfl⟩, fun ⟨_, hS₁, hEq⟩ ↦ Matrix.le_iff.mpr (hEq ▸ hS₁)⟩

/-- Conic dual representation of `freeProjRobustness F ρ` for any convex resource set `F` and
density matrix `ρ`. -/
theorem freeProjRobustness_eq_sSup_dual {m : Type*} [Fintype m]
    {F : Set (Matrix m m ℂ)} (hF : IsConvexResourceSet F)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    freeProjRobustness F ρ =
      sSup {r : ℝ≥0∞ | ∃ A B : Matrix m m ℂ, A ∈ freeDualCone F ∧ B.PosSemidef ∧
        Matrix.hermTraceInner B ρ = 1 ∧ B - A ∈ freeDualCone F ∧
        r = ENNReal.ofReal (Matrix.hermTraceInner A ρ)} := by
  classical
  have hF_dm : ∀ σ ∈ F, σ.IsDensityMatrix := hF.toIsResourceSet.1
  rcases F.eq_empty_or_nonempty with rfl | hne
  · rw [show freeProjRobustness (∅ : Set (Matrix m m ℂ)) ρ = ⊤ by simp [freeProjRobustness_def],
      sSup_dual_empty hρ (fun _ ht ↦ ⟨(Matrix.PosSemidef.one.smul ht.le).isHermitian,
        fun _ h ↦ False.elim h⟩)]
  · rw [← conic_duality_convex_dual hF hne hρ (freeProperCone hF hne)
      (fun _ h ↦ freeCone_posSemidef hF_dm h) (P := fun A ↦ A ∈ freeDualCone F)
      (fun _ ↦ mem_innerDual_freeProperCone_iff hF hne) (fun hA ↦ hA.1)
      (fun ht hA ↦ add_mem_freeDualCone hA
        (posSemidef_subset_freeDualCone hF_dm (Matrix.PosSemidef.one.smul ht))),
      freeProjRobustness_eq_sInf_freeCone hF_dm hρ]
    congr 1; ext r; simp only [Set.mem_ofPred_eq]
    refine exists_congr fun γ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      exists_congr fun X ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
        ⟨fun hmem ↦ ⟨Matrix.HermFrobenius.ofIsHermitian (X - ρ)
          (freeCone_posSemidef hF_dm hmem).isHermitian, hmem, rfl⟩,
          fun ⟨_, hS₁, hEq⟩ ↦ hEq ▸ hS₁⟩

end ConvexDuality

/-! ### 4. Ratio Formulations of `projRobustness` and `freeProjRobustness` -/

section RatioFormulations

private lemma sSup_dual_eq_sSup_ratio {m : Type*} [Fintype m] [DecidableEq m]
    {F : Set (Matrix m m ℂ)} (hF_dm : ∀ σ ∈ F, σ.IsDensityMatrix)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) {P : Matrix m m ℂ → Prop}
    (hP_smul : ∀ {A : Matrix m m ℂ} {c : ℝ}, 0 < c → P A → P (c • A))
    (hP_add_one : ∀ {A : Matrix m m ℂ} {δ : ℝ}, 0 < δ → P A → P (A + δ • 1))
    (hP_herm : ∀ {A : Matrix m m ℂ}, P A → A.IsHermitian) :
    sSup {r : ℝ≥0∞ | ∃ A B : Matrix m m ℂ, P A ∧ B.PosSemidef ∧
        Matrix.hermTraceInner B ρ = 1 ∧ B - A ∈ freeDualCone F ∧
        r = ENNReal.ofReal (Matrix.hermTraceInner A ρ)} =
      sSup {r : ℝ≥0∞ | ∃ A B : Matrix m m ℂ, P A ∧ B.PosSemidef ∧
        0 < Matrix.hermTraceInner B ρ ∧
        (∀ σ ∈ F, 0 < Matrix.hermTraceInner B σ ∧
          Matrix.hermTraceInner A σ / Matrix.hermTraceInner B σ ≤ 1) ∧
        r = ENNReal.ofReal (Matrix.hermTraceInner A ρ / Matrix.hermTraceInner B ρ)} := by
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨A, B, hA, hB, hBρ, hBA, rfl⟩
    have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hlim : Filter.Tendsto
        (fun n : ℕ ↦ (Matrix.hermTraceInner A ρ + 1 / (n + 1 : ℝ)) / (1 + 1 / (n + 1 : ℝ)))
        Filter.atTop (𝓝 (Matrix.hermTraceInner A ρ)) := by
      have h2 : Filter.Tendsto
          (fun n : ℕ ↦ (Matrix.hermTraceInner A ρ + 1 / (n + 1 : ℝ)) / (1 + 1 / (n + 1 : ℝ)))
          Filter.atTop (𝓝 ((Matrix.hermTraceInner A ρ + 0) / (1 + 0))) :=
        (((tendsto_const_nhds (x := Matrix.hermTraceInner A ρ)).add h0).div
          ((tendsto_const_nhds (x := (1 : ℝ))).add h0) (by norm_num)).congr fun _ ↦ rfl
      simpa only [add_zero, div_one] using h2
    refine le_of_tendsto' (ENNReal.tendsto_ofReal hlim) fun n ↦ ?_
    let δ : ℝ := 1 / (n + 1 : ℝ); have hδ : 0 < δ := by positivity
    let Aδ := A + δ • 1; let Bδ := B + δ • 1
    have hBδρ : Matrix.hermTraceInner Bδ ρ = 1 + δ := by
      rw [Matrix.hermTraceInner_add_left, Matrix.hermTraceInner_smul_left,
        hBρ, hermTraceInner_one_density hρ, mul_one]
    have hAδρ : Matrix.hermTraceInner Aδ ρ = Matrix.hermTraceInner A ρ + δ := by
      rw [Matrix.hermTraceInner_add_left, Matrix.hermTraceInner_smul_left,
        hermTraceInner_one_density hρ, mul_one]
    refine le_sSup ⟨Aδ, Bδ, hP_add_one hδ hA, hB.add (Matrix.PosSemidef.one.smul hδ.le),
      by linarith, fun σ hσ ↦ ?_, by rw [hAδρ, hBδρ]⟩
    have hBδσ : Matrix.hermTraceInner Bδ σ = Matrix.hermTraceInner B σ + δ := by
      rw [Matrix.hermTraceInner_add_left, Matrix.hermTraceInner_smul_left,
        hermTraceInner_one_density (hF_dm σ hσ), mul_one]
    have hBδσ_pos : 0 < Matrix.hermTraceInner Bδ σ := by
      have hnn := hB.hermTraceInner_nonneg (hF_dm σ hσ).posSemidef; linarith
    refine ⟨hBδσ_pos, (div_le_one hBδσ_pos).mpr ?_⟩
    have hsub : 0 ≤ Matrix.hermTraceInner (Bδ - Aδ) σ := by
      rw [show Bδ - Aδ = B - A by dsimp only [Aδ, Bδ]; abel]; exact hBA.2 σ hσ
    rw [Matrix.hermTraceInner_sub_left] at hsub; linarith
  · rintro _ ⟨A, B, hA, hB, hBρ, hF_rat, rfl⟩
    let c : ℝ := (Matrix.hermTraceInner B ρ)⁻¹; have hc : 0 < c := inv_pos.mpr hBρ
    refine le_sSup ⟨c • A, c • B, hP_smul hc hA, hB.smul hc.le,
      by rw [Matrix.hermTraceInner_smul_left, inv_mul_cancel₀ hBρ.ne'],
      ⟨(hB.smul hc.le).isHermitian.sub (hP_herm (hP_smul hc hA)), fun σ hσ ↦ ?_⟩,
      by rw [Matrix.hermTraceInner_smul_left, div_eq_inv_mul]⟩
    obtain ⟨hBσ_pos, hdiv⟩ := hF_rat σ hσ
    rw [Matrix.hermTraceInner_sub_left, Matrix.hermTraceInner_smul_left,
      Matrix.hermTraceInner_smul_left, ← mul_sub]
    exact mul_nonneg hc.le (sub_nonneg.mpr ((div_le_one hBσ_pos).mp hdiv))

/-- Ratio-form conic dual representation of `projRobustness F ρ` for any convex resource set `F`
and density matrix `ρ`. -/
theorem projRobustness_eq_sSup_ratio {m : Type*} [Fintype m]
    {F : Set (Matrix m m ℂ)} (hF : IsConvexResourceSet F)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    projRobustness F ρ =
      sSup {r : ℝ≥0∞ | ∃ A B : Matrix m m ℂ, A.PosSemidef ∧ B.PosSemidef ∧
        0 < Matrix.hermTraceInner B ρ ∧
        (∀ σ ∈ F, 0 < Matrix.hermTraceInner B σ ∧
          Matrix.hermTraceInner A σ / Matrix.hermTraceInner B σ ≤ 1) ∧
        r = ENNReal.ofReal (Matrix.hermTraceInner A ρ / Matrix.hermTraceInner B ρ)} := by
  classical
  rw [projRobustness_eq_sSup_dual hF hρ]
  exact sSup_dual_eq_sSup_ratio hF.toIsResourceSet.1 hρ (fun hc hA ↦ hA.smul hc.le)
    (fun hδ hA ↦ hA.add (Matrix.PosSemidef.one.smul hδ.le)) (fun hA ↦ hA.isHermitian)

/-- Ratio-form conic dual representation of `freeProjRobustness F ρ` for any convex resource set
`F` and density matrix `ρ`. -/
theorem freeProjRobustness_eq_sSup_ratio {m : Type*} [Fintype m]
    {F : Set (Matrix m m ℂ)} (hF : IsConvexResourceSet F)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    freeProjRobustness F ρ =
      sSup {r : ℝ≥0∞ | ∃ A B : Matrix m m ℂ, A ∈ freeDualCone F ∧ B.PosSemidef ∧
        0 < Matrix.hermTraceInner B ρ ∧
        (∀ σ ∈ F, 0 < Matrix.hermTraceInner B σ ∧
          Matrix.hermTraceInner A σ / Matrix.hermTraceInner B σ ≤ 1) ∧
        r = ENNReal.ofReal (Matrix.hermTraceInner A ρ / Matrix.hermTraceInner B ρ)} := by
  classical
  rw [freeProjRobustness_eq_sSup_dual hF hρ]
  exact sSup_dual_eq_sSup_ratio hF.toIsResourceSet.1 hρ (fun hc hA ↦ smul_mem_freeDualCone hc.le hA)
    (fun hδ hA ↦ add_mem_freeDualCone hA
      (posSemidef_subset_freeDualCone hF.toIsResourceSet.1 (Matrix.PosSemidef.one.smul hδ.le)))
    (fun hA ↦ hA.1)

end RatioFormulations

/-! ### 5. Reciprocal Dual of `projRobustness` -/

section ReciprocalDuality

private lemma inv_projRobustness_eq_sInf_of_sSup_dual {m : Type*} [Fintype m]
    {F : Set (Matrix m m ℂ)} (hF_dm : ∀ σ ∈ F, σ.IsDensityMatrix)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) {Q : Matrix m m ℂ → Prop}
    (hQ_smul : ∀ {X : Matrix m m ℂ} {c : ℝ}, 0 < c → Q X → Q (c • X))
    (hQ_dual : ∀ {X : Matrix m m ℂ}, Q X → ∀ σ ∈ F, 0 ≤ Matrix.hermTraceInner X σ)
    (hdual : projRobustness F ρ =
      sSup {r : ℝ≥0∞ | ∃ A B : Matrix m m ℂ, A.PosSemidef ∧ B.PosSemidef ∧
        Matrix.hermTraceInner B ρ = 1 ∧ Q (B - A) ∧
        r = ENNReal.ofReal (Matrix.hermTraceInner A ρ)}) :
    (projRobustness F ρ)⁻¹ =
      sInf {r : ℝ≥0∞ | ∃ A B : Matrix m m ℂ, A.PosSemidef ∧ B.PosSemidef ∧
        Matrix.hermTraceInner B ρ = 1 ∧ Q (A - B) ∧
        r = ENNReal.ofReal (Matrix.hermTraceInner A ρ)} := by
  refine le_antisymm (le_sInf ?_) ?_
  · rintro _ ⟨A, B, hA, hB, hBρ, hQ, rfl⟩
    rw [ENNReal.inv_le_iff_inv_le, projRobustness_eq_sInf_freeCone hF_dm hρ]; refine le_sInf ?_
    rintro _ ⟨γ, hγ, rfl, X, ⟨c, hc, σ, hσ, rfl⟩, hρX, hXγ⟩
    have h1 : 1 ≤ Matrix.hermTraceInner B (c • σ) := by
      have hsub := hB.hermTraceInner_nonneg (Matrix.le_iff.mp hρX)
      rw [Matrix.hermTraceInner_sub_right, hBρ] at hsub; linarith
    have h2 : Matrix.hermTraceInner B (c • σ) ≤ Matrix.hermTraceInner A (c • σ) := by
      have hQσ := hQ_dual hQ σ hσ; rw [Matrix.hermTraceInner_sub_left] at hQσ
      rw [Matrix.hermTraceInner_smul_right, Matrix.hermTraceInner_smul_right]
      exact mul_le_mul_of_nonneg_left (by linarith) hc
    have h3 : Matrix.hermTraceInner A (c • σ) ≤ γ * Matrix.hermTraceInner A ρ := by
      have hsub := hA.hermTraceInner_nonneg (Matrix.le_iff.mp hXγ)
      rw [Matrix.hermTraceInner_sub_right, Matrix.hermTraceInner_smul_right] at hsub; linarith
    have hAρ_pos : 0 < Matrix.hermTraceInner A ρ := by
      have := hA.hermTraceInner_nonneg hρ.posSemidef; nlinarith
    rw [← ENNReal.ofReal_inv_of_pos hAρ_pos]
    exact ENNReal.ofReal_le_ofReal ((inv_le_iff_one_le_mul₀ hAρ_pos).mpr (by linarith))
  · conv_lhs => rw [← inv_inv (sInf _)]
    refine ENNReal.inv_le_inv.mpr ?_; rw [hdual]
    refine sSup_le ?_; rintro _ ⟨A', B', hA', hB', hB'ρ, hQ, rfl⟩
    rcases le_or_gt (Matrix.hermTraceInner A' ρ) 0 with hle | hpos
    · rw [ENNReal.ofReal_eq_zero.mpr hle]; exact bot_le
    · let c : ℝ := (Matrix.hermTraceInner A' ρ)⁻¹; have hc : 0 < c := inv_pos.mpr hpos
      calc ENNReal.ofReal (Matrix.hermTraceInner A' ρ)
          = ((ENNReal.ofReal (Matrix.hermTraceInner A' ρ))⁻¹)⁻¹ := (inv_inv _).symm
        _ ≤ _ := ENNReal.inv_le_inv.mpr <| by
            rw [← ENNReal.ofReal_inv_of_pos hpos]
            exact sInf_le ⟨c • B', c • A', hB'.smul hc.le, hA'.smul hc.le,
              by rw [Matrix.hermTraceInner_smul_left, inv_mul_cancel₀ hpos.ne'],
              by rw [← smul_sub]; exact hQ_smul hc hQ,
              by rw [Matrix.hermTraceInner_smul_left, hB'ρ, mul_one]⟩

/-- Conic dual infimum representation of the reciprocal projective robustness
`(projRobustness F ρ)⁻¹` for any convex resource set `F` and density matrix `ρ`. -/
theorem inv_projRobustness_eq_sInf_dual {m : Type*} [Fintype m]
    {F : Set (Matrix m m ℂ)} (hF : IsConvexResourceSet F)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    (projRobustness F ρ)⁻¹ =
      sInf {r : ℝ≥0∞ | ∃ A B : Matrix m m ℂ, A.PosSemidef ∧ B.PosSemidef ∧
        Matrix.hermTraceInner B ρ = 1 ∧ A - B ∈ freeDualCone F ∧
        r = ENNReal.ofReal (Matrix.hermTraceInner A ρ)} :=
  inv_projRobustness_eq_sInf_of_sSup_dual hF.toIsResourceSet.1 hρ
    (Q := fun X ↦ X ∈ freeDualCone F) (fun hc hX ↦ smul_mem_freeDualCone hc.le hX)
    (fun hX σ hσ ↦ hX.2 σ hσ) (projRobustness_eq_sSup_dual hF hρ)

end ReciprocalDuality

/-! ### 6. Equality-Constrained Duals for Affine Resource Theories -/

section AffineDuality

/-- Equality-constrained conic dual representation of `projRobustness F ρ` for any affine
resource set `F` and density matrix `ρ`. -/
theorem projRobustness_eq_sSup_affine_dual {m : Type*} [Fintype m]
    {F : Set (Matrix m m ℂ)} (hF : IsAffineResourceSet F)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    projRobustness F ρ =
      sSup {r : ℝ≥0∞ | ∃ A B : Matrix m m ℂ, A.PosSemidef ∧ B.PosSemidef ∧
        Matrix.hermTraceInner B ρ = 1 ∧
        (∀ σ ∈ F, Matrix.hermTraceInner (B - A) σ = 0) ∧
        r = ENNReal.ofReal (Matrix.hermTraceInner A ρ)} := by
  classical
  have hF_dm : ∀ σ ∈ F, σ.IsDensityMatrix := hF.toIsConvexResourceSet.toIsResourceSet.1
  let H := Matrix.HermFrobenius m
  let V : Submodule ℝ H := Submodule.span ℝ {X : H | X.toMatrix ∈ F}
  have : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
  have : Vᗮ.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace Vᗮ
  let P : H →L[ℝ] H := Vᗮ.starProjection
  have hP_zero : ∀ X : H, P X = 0 ↔ X ∈ V := fun X ↦ by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
  have hP_orth : ∀ (W : H), ∀ σ ∈ F, Matrix.hermTraceInner (P W).toMatrix σ = 0 := fun W σ hσ ↦ by
    let Xσ := Matrix.HermFrobenius.ofIsHermitian σ (hF_dm σ hσ).isHermitian
    have h0 : inner ℝ (P W) Xσ = 0 := Submodule.inner_left_of_mem_orthogonal
      (Submodule.subset_span (by simpa [Xσ] using hσ)) (Submodule.starProjection_apply_mem Vᗮ W)
    rwa [Matrix.HermFrobenius.inner_eq_re_trace_mul, ← Matrix.hermTraceInner_def,
      Matrix.HermFrobenius.toMatrix_ofIsHermitian] at h0
  have hcore := conic_duality_sandwich_core hρ (ProperCone.hermPsdCone m)
    (ProperCone.hermPsdCone m) (fun _ h ↦ h) (fun _ h ↦ h) P
    (fun X W ↦ Submodule.starProjection_isSymmetric Vᗮ X W)
  have hprimal : projRobustness F ρ =
      sInf {r : ℝ≥0∞ | ∃ γ : ℝ, 0 ≤ γ ∧ r = ENNReal.ofReal γ ∧
        ∃ X ∈ ProperCone.hermPsdCone m, P X = 0 ∧
          (∃ S₁ ∈ ProperCone.hermPsdCone m, X.toMatrix - ρ = S₁.toMatrix) ∧
          X.toMatrix ≤ γ • ρ} := by
    rw [projRobustness_eq_sInf_freeCone hF_dm hρ]; congr 1; ext r; simp only [Set.mem_ofPred_eq]
    refine exists_congr fun γ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨_, ⟨c, hc, σ, hσ, rfl⟩, hρX, hXγ⟩
      have hX_psd : (c • σ).PosSemidef := (hF_dm σ hσ).posSemidef.smul hc
      let X_H : H := Matrix.HermFrobenius.ofIsHermitian (c • σ) hX_psd.isHermitian
      have hX_V : X_H ∈ V := by
        rw [show X_H = c • Matrix.HermFrobenius.ofIsHermitian σ (hF_dm σ hσ).isHermitian from
          Matrix.HermFrobenius.toMatrix_injective rfl]
        exact Submodule.smul_mem V c (Submodule.subset_span (by simpa using hσ))
      exact ⟨X_H, hX_psd, (hP_zero X_H).mpr hX_V, ⟨Matrix.HermFrobenius.ofIsHermitian (c • σ - ρ)
        (Matrix.le_iff.mp hρX).isHermitian, Matrix.le_iff.mp hρX, rfl⟩, hXγ⟩
    · rintro ⟨X, hX_psd, hPX, ⟨_, hS₁, hEq⟩, hXγ⟩
      have hρX : ρ ≤ X.toMatrix := Matrix.le_iff.mpr (hEq ▸ hS₁)
      have hX_span : X.toMatrix ∈ Submodule.span ℝ F := by
        have hmap := Submodule.mem_map_of_mem (f := Matrix.HermFrobenius.toMatrix)
          ((hP_zero X).mp hPX)
        rw [Submodule.map_span] at hmap
        exact Submodule.span_mono (fun M hM ↦ by rcases hM with ⟨Y, hY, rfl⟩; exact hY) hmap
      let t : ℝ := X.toMatrix.trace.re
      have ht_pos : 0 < t := by
        have htr : 0 ≤ (X.toMatrix - ρ).trace.re :=
          (RCLike.nonneg_iff.mp (Matrix.le_iff.mp hρX).trace_nonneg).1
        have hre : ρ.trace.re = 1 := hρ.re_trace
        rw [Matrix.trace_sub, Complex.sub_re, hre] at htr; linarith
      have htr_eq : X.toMatrix.trace = (t : ℂ) :=
        Complex.ext rfl (RCLike.nonneg_iff.mp hX_psd.trace_nonneg).2
      have hσ_mem : t⁻¹ • X.toMatrix ∈ F := (isAffineResourceSet_iff_span hF _).mpr
        ⟨Submodule.smul_mem _ t⁻¹ hX_span, hX_psd.smul (inv_nonneg.mpr ht_pos.le), by
          rw [Matrix.trace_smul, Complex.real_smul, htr_eq, ← Complex.ofReal_mul,
            inv_mul_cancel₀ ht_pos.ne', Complex.ofReal_one]⟩
      exact ⟨X.toMatrix, ⟨t, ht_pos.le, t⁻¹ • X.toMatrix, hσ_mem, by
        rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]⟩, hρX, hXγ⟩
  refine le_antisymm ?_ (sSup_le ?_)
  · rw [hprimal, hcore]; refine sSup_le ?_
    rintro _ ⟨A_H, B_H, W, hA_H, hB_psd, hBρ, hC_psd, rfl⟩
    rw [ProperCone.innerDual_hermPsdCone, ProperCone.mem_hermPsdCone_iff] at hA_H hC_psd
    let C : H := B_H - A_H - P W; let t : ℝ := 1 - Matrix.hermTraceInner B_H.toMatrix ρ
    have ht : 0 ≤ t := sub_nonneg.mpr hBρ
    let A' := A_H.toMatrix + C.toMatrix + t • 1; let B' := B_H.toMatrix + t • 1
    have hle_obj : Matrix.hermTraceInner A_H.toMatrix ρ ≤ Matrix.hermTraceInner A' ρ := by
      dsimp only [A']; rw [Matrix.hermTraceInner_add_left, Matrix.hermTraceInner_add_left,
        Matrix.hermTraceInner_smul_left, hermTraceInner_one_density hρ, mul_one]
      have hCρ := hC_psd.hermTraceInner_nonneg hρ.posSemidef; linarith
    exact (ENNReal.ofReal_le_ofReal hle_obj).trans (le_sSup ⟨A', B',
      (hA_H.add hC_psd).add (Matrix.PosSemidef.one.smul ht),
      hB_psd.add (Matrix.PosSemidef.one.smul ht),
      by dsimp only [B']; rw [Matrix.hermTraceInner_add_left, Matrix.hermTraceInner_smul_left,
           hermTraceInner_one_density hρ, mul_one]; dsimp only [t]; ring,
      fun σ hσ ↦ by
        rw [show B' - A' = (P W).toMatrix by dsimp only [A', B', C]; rw [map_sub, map_sub]; abel]
        exact hP_orth W σ hσ, rfl⟩)
  · rintro _ ⟨A, B, hA, hB, hBρ, hBA, rfl⟩
    rw [projRobustness_eq_sInf_freeCone hF_dm hρ]; refine le_sInf ?_
    rintro _ ⟨γ, _, rfl, _, ⟨c, _, σ, hσ, rfl⟩, hρX, hXγ⟩
    have h1 : Matrix.hermTraceInner A ρ ≤ Matrix.hermTraceInner A (c • σ) := by
      have hsub := hA.hermTraceInner_nonneg (Matrix.le_iff.mp hρX)
      rw [Matrix.hermTraceInner_sub_right] at hsub; linarith
    have h2 : Matrix.hermTraceInner A (c • σ) = Matrix.hermTraceInner B (c • σ) := by
      have h0 := hBA σ hσ; rw [Matrix.hermTraceInner_sub_left] at h0
      rw [Matrix.hermTraceInner_smul_right, Matrix.hermTraceInner_smul_right, sub_eq_zero.mp h0]
    have h3 : Matrix.hermTraceInner B (c • σ) ≤ γ := by
      have hsub := hB.hermTraceInner_nonneg (Matrix.le_iff.mp hXγ)
      rw [Matrix.hermTraceInner_sub_right, Matrix.hermTraceInner_smul_right, hBρ, mul_one] at hsub
      linarith
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Equality-constrained conic dual infimum representation of the reciprocal projective robustness
`(projRobustness F ρ)⁻¹` for any affine resource set `F` and density matrix `ρ`. -/
theorem inv_projRobustness_eq_sInf_affine_dual {m : Type*} [Fintype m]
    {F : Set (Matrix m m ℂ)} (hF : IsAffineResourceSet F)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    (projRobustness F ρ)⁻¹ =
      sInf {r : ℝ≥0∞ | ∃ A B : Matrix m m ℂ, A.PosSemidef ∧ B.PosSemidef ∧
        Matrix.hermTraceInner B ρ = 1 ∧
        (∀ σ ∈ F, Matrix.hermTraceInner (A - B) σ = 0) ∧
        r = ENNReal.ofReal (Matrix.hermTraceInner A ρ)} :=
  inv_projRobustness_eq_sInf_of_sSup_dual hF.toIsConvexResourceSet.toIsResourceSet.1 hρ
    (Q := fun X ↦ ∀ σ ∈ F, Matrix.hermTraceInner X σ = 0)
    (fun {X c} _ hX σ hσ ↦ by rw [Matrix.hermTraceInner_smul_left, hX σ hσ, mul_zero])
    (fun hX σ hσ ↦ (hX σ hσ).ge) (projRobustness_eq_sSup_affine_dual hF hρ)

end AffineDuality

end Papers.arxiv_2112_11321
