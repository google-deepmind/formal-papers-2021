module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Evan Schwartz, "A Textbook Case of
   Pentagram Rigidity", arXiv:2108.07604 (v3), https://arxiv.org/abs/2108.07604. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Instances.AddCircle.Real
public import Papers.arxiv_2108_07604.RealCubicEmbedding

import Mathlib.Data.Int.GCD
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Algebra.Projectivization
import Mathlib.Topology.DenseEmbedding
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Topology
import TauCeti.Topology.Algebra.Projectivization

/-!
# Conjugation Automorphism, Torus Endomorphisms, and Integral Involutions

Promotes complex conjugation on `W_λ(ℂ)` to a continuous additive involution
`conjPointContinuousAddEquiv`, classifies all continuous additive endomorphisms of
`UnitAddCircle` and `UnitAddTorus (Fin 2)` via integer matrices, and diagonalizes involutions
in `GL₂(ℤ)` (`det = -1`, `tr = 0`) up to conjugacy (`2back.tex:199-210`).

## Main declarations

* `Papers.arxiv_2108_07604.conjPointContinuousAddEquiv`: continuous additive conjugation
  automorphism on `W_λ(ℂ)`.
* `Papers.arxiv_2108_07604.continuous_addMonoidHom_unitAddCircle`: every continuous additive
  endomorphism of `UnitAddCircle` is `θ ↦ k • θ` for some `k : ℤ`.
* `Papers.arxiv_2108_07604.torusMatrixAction`, `torusMatrixEquiv`,
  `exists_matrix_of_continuous_addEquiv`: classification of continuous additive automorphisms of
  `UnitAddTorus (Fin 2)` by matrices in `M₂(ℤ)`.
* `Papers.arxiv_2108_07604.int_involution_cases`, `int_involution_diag`: classification and
  upper-triangularization of involutions `M^2 = 1` in `GL₂(ℤ)`.

## Source correspondence

* `2back.tex` lines 186–210 (``).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_07604

open Complex WeierstrassCurve
open scoped LinearAlgebra.Projectivization Topology

/-! ### 1. Continuity of Complex Conjugation on `W_λ(ℂ)` -/

private noncomputable def conjVec : (Fin 3 → ℂ) →ₛₗ[starRingEnd ℂ] (Fin 3 → ℂ) where
  toFun v i := star (v i)
  map_add' u v := by ext i; simp
  map_smul' r v := by ext i; simp

private lemma conjVec_injective : Function.Injective conjVec := by
  intro u v h
  ext i
  exact star_injective (congr_fun h i)

private lemma continuous_conjVec : Continuous conjVec :=
  continuous_pi fun i ↦ Complex.continuous_conj.comp (continuous_apply i)

private noncomputable def conjProj : ℙ ℂ (Fin 3 → ℂ) → ℙ ℂ (Fin 3 → ℂ) :=
  Projectivization.map conjVec conjVec_injective

private lemma continuous_conjProj : Continuous conjProj := by
  rw [(Projectivization.isOpenQuotientMap_mk'
    (K := ℂ) (V := Fin 3 → ℂ)).isQuotientMap.continuous_iff]
  have hcomp : conjProj ∘ Projectivization.mk' ℂ =
      fun v : {v : Fin 3 → ℂ // v ≠ 0} ↦ Projectivization.mk ℂ (conjVec v.1)
        (fun h ↦ v.2 (conjVec_injective (by simpa using h))) := by
    ext v
    exact Projectivization.map_mk conjVec conjVec_injective v.1 v.2
  rw [hcomp]
  exact Projectivization.continuous_mk (continuous_conjVec.comp continuous_subtype_val) _

private lemma conjPoint_toProjectivization {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) (Q : (octaWeierstrass (lam : ℂ)).toProjective.Point) :
    (conjPoint h0 h2 hm2 Q).toProjectivization = conjProj Q.toProjectivization := by
  set A := Q.toAffineLift
  have hQA : Q = WeierstrassCurve.Projective.Point.fromAffine A :=
    (fromAffine_toAffineLift_eq (octaWeierstrass (lam : ℂ)) Q).symm
  rw [hQA]
  cases A with
  | zero =>
    rw [← WeierstrassCurve.Affine.Point.zero_def,
      WeierstrassCurve.Projective.Point.fromAffine_zero, map_zero,
      WeierstrassCurve.Projective.Point.toProjectivization_zero]
    simp only [conjProj, Projectivization.map_mk]
    congr 1; ext i; fin_cases i <;> simp [conjVec]
  | some X Y hXY =>
    have hXY' := octaWeierstrass_real_nonsingular_star h0 h2 hm2 hXY
    rw [conjPoint_fromAffine_some h0 h2 hm2 hXY hXY',
      WeierstrassCurve.Projective.Point.toProjectivization_fromAffine_some,
      WeierstrassCurve.Projective.Point.toProjectivization_fromAffine_some]
    simp only [conjProj, Projectivization.map_mk]
    congr 1; ext i; fin_cases i <;> simp [conjVec]

/-- Continuous additive complex conjugation involution on `W_λ(ℂ)` for real `λ`. -/
@[expose] noncomputable def conjPointContinuousAddEquiv {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) :
    (octaWeierstrass (lam : ℂ)).toProjective.Point ≃ₜ+
      (octaWeierstrass (lam : ℂ)).toProjective.Point :=
  let _ : (octaWeierstrass (lam : ℂ)).IsElliptic := octaWeierstrass_real_isElliptic h0 h2 hm2
  have hcont : Continuous (conjPoint h0 h2 hm2) := by
    rw [WeierstrassCurve.Projective.Point.continuous_iff_continuous_toProjectivization_comp]
    have hcomp : WeierstrassCurve.Projective.Point.toProjectivization ∘ conjPoint h0 h2 hm2 =
        conjProj ∘ WeierstrassCurve.Projective.Point.toProjectivization := by
      ext Q
      exact conjPoint_toProjectivization h0 h2 hm2 Q
    rw [hcomp]
    exact continuous_conjProj.comp
      WeierstrassCurve.Projective.Point.continuous_toProjectivization
  { toFun := conjPoint h0 h2 hm2
    invFun := conjPoint h0 h2 hm2
    left_inv := conjPoint_conjPoint h0 h2 hm2
    right_inv := conjPoint_conjPoint h0 h2 hm2
    map_add' := (conjPoint h0 h2 hm2).map_add
    continuous_toFun := hcont
    continuous_invFun := hcont }

@[simp]
theorem coe_conjPointContinuousAddEquiv {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) (Q : (octaWeierstrass (lam : ℂ)).toProjective.Point) :
    conjPointContinuousAddEquiv h0 h2 hm2 Q = conjPoint h0 h2 hm2 Q := rfl

/-! ### 2. Continuous Additive Endomorphisms of `UnitAddCircle` and `UnitAddTorus (Fin 2)` -/

/-- Every continuous additive endomorphism of `UnitAddCircle` is `θ ↦ k • θ` for some `k : ℤ`. -/
theorem continuous_addMonoidHom_unitAddCircle (φ : UnitAddCircle →+ UnitAddCircle)
    (hφ : Continuous φ) : ∃ k : ℤ, ∀ θ : UnitAddCircle, φ θ = k • θ := by
  let g : ℝ → ℝ := fun t ↦ (AddCircle.equivIco (1 : ℝ) (-1 / 2) (φ (t : UnitAddCircle)) : ℝ)
  have hg_mem : ∀ t : ℝ, g t ∈ Set.Ico (-1 / 2 : ℝ) (-1 / 2 + 1) :=
    fun t ↦ (AddCircle.equivIco (1 : ℝ) (-1 / 2) (φ (t : UnitAddCircle))).2
  have hg_coe : ∀ t : ℝ, ((g t : ℝ) : UnitAddCircle) = φ (t : UnitAddCircle) :=
    fun t ↦ AddCircle.coe_equivIco
  have hg0 : g 0 = 0 := by
    have h0 : ((0 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_zero (1 : ℝ)
    change (AddCircle.equivIco (1 : ℝ) (-1 / 2) (φ ((0 : ℝ) : UnitAddCircle)) : ℝ) = 0
    rw [h0, map_zero, ← h0,
      AddCircle.equivIco_coe_of_mem (by norm_num : (0 : ℝ) ∈ Set.Ico (-1 / 2) (-1 / 2 + 1))]
  have hne_half : (0 : UnitAddCircle) ≠ ((-1 / 2 : ℝ) : UnitAddCircle) := by
    intro h0
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0.symm
    have h2 : (2 * n : ℤ) = (-1 : ℤ) := by
      rw [zsmul_eq_mul, mul_one] at hn
      exact_mod_cast (by linarith : (2 * (n : ℝ)) = (-1 : ℝ))
    omega
  have hg_cont : ContinuousAt g 0 := by
    have h1 :
        ContinuousAt (AddCircle.equivIco (1 : ℝ) (-1 / 2)) (φ ((0 : ℝ) : UnitAddCircle)) := by
      rw [AddCircle.coe_zero, map_zero]
      exact AddCircle.continuousAt_equivIco (1 : ℝ) (-1 / 2) hne_half
    have h2 : ContinuousAt (fun t : ℝ ↦ φ (t : UnitAddCircle)) 0 :=
      hφ.continuousAt.comp (AddCircle.continuous_mk' (1 : ℝ)).continuousAt
    exact continuous_subtype_val.continuousAt.comp
      (ContinuousAt.comp (g := AddCircle.equivIco (1 : ℝ) (-1 / 2))
        (f := fun t : ℝ ↦ φ (t : UnitAddCircle)) (x := (0 : ℝ)) h1 h2)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont (1 / 4) (by norm_num)
  have hg_small : ∀ t : ℝ, |t| < δ → |g t| < 1 / 4 := by
    intro t ht
    have h := hδ (by simpa [Real.dist_eq] using ht)
    simpa [Real.dist_eq, hg0] using h
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hδ_pos
  set N : ℕ := n₀ + 1
  have hN_pos : 0 < N := Nat.succ_pos n₀
  have hN_cast_pos : (0 : ℝ) < N := by positivity
  have hN_lt : 1 / (N : ℝ) < δ := by simpa [N] using hn₀
  have hg_add_of_small : ∀ {x y : ℝ},
      |g x| < 1 / 4 → |g y| < 1 / 4 → |g (x + y)| < 1 / 4 → g (x + y) = g x + g y := by
    intro x y hx hy hxy
    have hx' := abs_lt.mp hx
    have hy' := abs_lt.mp hy
    have hsum_mem : g x + g y ∈ Set.Ico (-1 / 2 : ℝ) (-1 / 2 + 1) :=
      ⟨by linarith, by linarith⟩
    have hcoe_eq :
        ((g (x + y) : ℝ) : UnitAddCircle) = ((g x + g y : ℝ) : UnitAddCircle) := by
      rw [hg_coe (x + y), AddCircle.coe_add, map_add, ← hg_coe x, ← hg_coe y, AddCircle.coe_add]
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (hg_mem (x + y)) hsum_mem).mp hcoe_eq
  have hg_nsmul_of_le : ∀ (t : ℝ), 0 ≤ t → ∀ j : ℕ, (j : ℝ) * t ≤ 1 / (N : ℝ) →
      g ((j : ℝ) * t) = (j : ℝ) * g t := by
    intro t ht0 j
    induction j with
    | zero => intro _; simp [hg0]
    | succ j ih =>
      intro hj1
      have hj_cast_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hj0 : (j : ℝ) * t ≤ 1 / (N : ℝ) := by
        have hinc : (j : ℝ) * t ≤ ((j + 1 : ℕ) : ℝ) * t := by
          push_cast
          nlinarith
        exact hinc.trans hj1
      have ht_le : t ≤ 1 / (N : ℝ) := by
        have hinc : t ≤ ((j + 1 : ℕ) : ℝ) * t := by
          push_cast
          nlinarith
        exact hinc.trans hj1
      have hgx : |g ((j : ℝ) * t)| < 1 / 4 :=
        hg_small _ (by rw [abs_of_nonneg (mul_nonneg hj_cast_nn ht0)]; exact hj0.trans_lt hN_lt)
      have hgt : |g t| < 1 / 4 :=
        hg_small _ (by rw [abs_of_nonneg ht0]; exact ht_le.trans_lt hN_lt)
      have hgxy : |g ((j : ℝ) * t + t)| < 1 / 4 := by
        have hid : (j : ℝ) * t + t = ((j + 1 : ℕ) : ℝ) * t := by push_cast; ring
        rw [hid]
        exact hg_small _ (by
          rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) ht0)]
          exact hj1.trans_lt hN_lt)
      have hid : ((j + 1 : ℕ) : ℝ) * t = (j : ℝ) * t + t := by push_cast; ring
      rw [hid, hg_add_of_small hgx hgt hgxy, ih hj0]
      push_cast
      ring
  have hN_tor : (((N : ℝ) * g (1 / (N : ℝ)) : ℝ) : UnitAddCircle) = 0 := by
    rw [← nsmul_eq_mul, AddCircle.coe_nsmul, hg_coe, ← map_nsmul, ← AddCircle.coe_nsmul,
      nsmul_eq_mul, mul_one_div_cancel hN_cast_pos.ne', AddCircle.coe_period, map_zero]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hN_tor
  have hg_one_div_N : g (1 / (N : ℝ)) = (k : ℝ) / (N : ℝ) := by
    rw [zsmul_eq_mul, mul_one] at hk
    rw [eq_div_iff hN_cast_pos.ne']
    linarith
  have hphi_recip : ∀ m : ℕ, 0 < m →
      φ ((1 / ((N : ℝ) * m) : ℝ) : UnitAddCircle) =
        k • ((1 / ((N : ℝ) * m) : ℝ) : UnitAddCircle) := by
    intro m hm
    have hm_cast_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hm_le : (m : ℝ) * (1 / ((N : ℝ) * m)) ≤ 1 / (N : ℝ) := by
      have hid : (m : ℝ) * (1 / ((N : ℝ) * m)) = 1 / (N : ℝ) := by
        field_simp [hN_cast_pos.ne', hm_cast_pos.ne']
      exact hid.le
    have hstep := hg_nsmul_of_le (1 / ((N : ℝ) * m)) (by positivity) m hm_le
    have hid : (m : ℝ) * (1 / ((N : ℝ) * m)) = 1 / (N : ℝ) := by
      field_simp [hN_cast_pos.ne', hm_cast_pos.ne']
    rw [hid, hg_one_div_N] at hstep
    have hg_m : g (1 / ((N : ℝ) * m)) = (k : ℝ) * (1 / ((N : ℝ) * m)) := by
      have hdiv : (m : ℝ) * g (1 / ((N : ℝ) * m)) =
          (m : ℝ) * ((k : ℝ) * (1 / ((N : ℝ) * m))) := by
        rw [← hstep]
        field_simp [hN_cast_pos.ne', hm_cast_pos.ne']
      exact mul_left_cancel₀ hm_cast_pos.ne' hdiv
    rw [← hg_coe, hg_m, ← zsmul_eq_mul, AddCircle.coe_zsmul]
  have hphi_rat : ∀ q : ℚ, φ ((q : ℝ) : UnitAddCircle) = k • ((q : ℝ) : UnitAddCircle) := by
    intro q
    have hden_pos : 0 < q.den := q.pos
    have hq_eq : (q : ℝ) = ((q.num * (N : ℤ) : ℤ) : ℝ) * (1 / ((N : ℝ) * q.den)) := by
      rw [Rat.cast_def]
      push_cast
      have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
      field_simp [hN_cast_pos.ne', hden_ne]
    rw [hq_eq, ← zsmul_eq_mul, AddCircle.coe_zsmul, map_zsmul, hphi_recip q.den hden_pos,
      zsmul_comm]
  have hdense : DenseRange (fun q : ℚ ↦ ((q : ℝ) : UnitAddCircle)) :=
    (QuotientAddGroup.mk_surjective.denseRange).comp
      (Rat.denseRange_cast (𝕜 := ℝ)) (AddCircle.continuous_mk' (1 : ℝ))
  refine ⟨k, fun θ ↦ congrFun (hdense.equalizer hφ (continuous_zsmul k) ?_) θ⟩
  ext q
  exact hphi_rat q

/-- Linear action of an integer `2 × 2` matrix on `UnitAddTorus (Fin 2)`. -/
@[expose] def torusMatrixAction (M : Matrix (Fin 2) (Fin 2) ℤ) (x : UnitAddTorus (Fin 2)) :
    UnitAddTorus (Fin 2) :=
  fun i ↦ M i 0 • x 0 + M i 1 • x 1

theorem torusMatrixAction_def (M : Matrix (Fin 2) (Fin 2) ℤ) (x : UnitAddTorus (Fin 2)) :
    torusMatrixAction M x = fun i ↦ M i 0 • x 0 + M i 1 • x 1 := rfl

@[simp]
theorem torusMatrixAction_apply (M : Matrix (Fin 2) (Fin 2) ℤ) (x : UnitAddTorus (Fin 2))
    (i : Fin 2) : torusMatrixAction M x i = M i 0 • x 0 + M i 1 • x 1 := rfl

@[simp]
theorem torusMatrixAction_one (x : UnitAddTorus (Fin 2)) :
    torusMatrixAction 1 x = x := by
  ext i
  fin_cases i <;> simp [torusMatrixAction, Matrix.one_apply]

theorem torusMatrixAction_mul (M N : Matrix (Fin 2) (Fin 2) ℤ) (x : UnitAddTorus (Fin 2)) :
    torusMatrixAction (M * N) x = torusMatrixAction M (torusMatrixAction N x) := by
  ext i
  simp only [torusMatrixAction, Matrix.mul_apply, Fin.sum_univ_two, smul_add, add_smul, mul_smul]
  abel

theorem continuous_torusMatrixAction (M : Matrix (Fin 2) (Fin 2) ℤ) :
    Continuous (torusMatrixAction M) := by
  refine continuous_pi fun i ↦ Continuous.add ?_ ?_
  · exact (continuous_zsmul (M i 0)).comp (continuous_apply 0)
  · exact (continuous_zsmul (M i 1)).comp (continuous_apply 1)

/-- Topological additive automorphism of `UnitAddTorus (Fin 2)` induced by `M ∈ GL₂(ℤ)`. -/
@[expose] noncomputable def torusMatrixEquiv (M N : Matrix (Fin 2) (Fin 2) ℤ)
    (hMN : M * N = 1) (hNM : N * M = 1) : UnitAddTorus (Fin 2) ≃ₜ+ UnitAddTorus (Fin 2) where
  toFun := torusMatrixAction M
  invFun := torusMatrixAction N
  left_inv x := by rw [← torusMatrixAction_mul, hNM, torusMatrixAction_one]
  right_inv x := by rw [← torusMatrixAction_mul, hMN, torusMatrixAction_one]
  map_add' x y := by
    ext i
    simp only [torusMatrixAction, Pi.add_apply, smul_add]
    abel
  continuous_toFun := continuous_torusMatrixAction M
  continuous_invFun := continuous_torusMatrixAction N

@[simp]
theorem coe_torusMatrixEquiv (M N : Matrix (Fin 2) (Fin 2) ℤ)
    (hMN : M * N = 1) (hNM : N * M = 1) (x : UnitAddTorus (Fin 2)) :
    torusMatrixEquiv M N hMN hNM x = torusMatrixAction M x := rfl

@[simp]
theorem coe_torusMatrixEquiv_symm (M N : Matrix (Fin 2) (Fin 2) ℤ)
    (hMN : M * N = 1) (hNM : N * M = 1) (x : UnitAddTorus (Fin 2)) :
    (torusMatrixEquiv M N hMN hNM).symm x = torusMatrixAction N x := rfl

theorem torusMatrixAction_eq_iff (M N : Matrix (Fin 2) (Fin 2) ℤ) :
    torusMatrixAction M = torusMatrixAction N ↔ M = N := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  ext i j
  by_contra hne
  let k : ℤ := M i j - N i j
  have hk_ne : k ≠ 0 := sub_ne_zero.mpr hne
  let t : ℝ := 1 / ((k.natAbs : ℝ) + 1)
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht_lt : t < 1 / (k.natAbs : ℝ) := by
    dsimp [t]
    have hka_pos : (0 : ℝ) < k.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hk_ne)
    exact div_lt_div_of_pos_left zero_lt_one hka_pos (by linarith)
  let x : UnitAddTorus (Fin 2) := fun r ↦ if r = j then (t : UnitAddCircle) else 0
  have hx := congr_fun (congr_fun h x) i
  have hzero : k • (t : UnitAddCircle) = 0 := by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · dsimp only [torusMatrixAction, x] at hx
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, smul_zero, add_zero] at hx
      rw [show k = M i 0 - N i 0 from rfl, sub_zsmul, hx, add_neg_cancel]
    · dsimp only [torusMatrixAction, x] at hx
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, smul_zero, zero_add] at hx
      rw [show k = M i 1 - N i 1 from rfl, sub_zsmul, hx, add_neg_cancel]
  rw [← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff] at hzero
  obtain ⟨n, hn⟩ := hzero
  rw [zsmul_eq_mul, mul_one, zsmul_eq_mul] at hn
  have hkt : (k : ℝ) * t = n := hn.symm
  have hn_lt : |(n : ℝ)| < 1 := by
    rw [← hkt, abs_mul, abs_of_pos ht_pos]
    have hk_abs : |(k : ℝ)| = (k.natAbs : ℝ) := by
      have : ((k.natAbs : ℤ) : ℝ) = |(k : ℝ)| := by exact_mod_cast Int.natCast_natAbs k
      exact this.symm
    rw [hk_abs]
    have hka_pos : (0 : ℝ) < k.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hk_ne)
    have hlt1 := mul_lt_mul_of_pos_left ht_lt hka_pos
    rwa [mul_one_div_cancel hka_pos.ne'] at hlt1
  have hn0 : n = 0 := by
    rw [abs_lt] at hn_lt
    have h1 : (-1 : ℤ) < n := by exact_mod_cast hn_lt.1
    have h2 : n < (1 : ℤ) := by exact_mod_cast hn_lt.2
    omega
  rw [hn0, Int.cast_zero] at hkt
  exact hk_ne (by exact_mod_cast (mul_eq_zero.mp hkt).resolve_right ht_pos.ne')

/-- Every continuous additive automorphism of `UnitAddTorus (Fin 2)` is induced by an integer
matrix `M : Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem exists_matrix_of_continuous_addEquiv
    (τ : UnitAddTorus (Fin 2) ≃ₜ+ UnitAddTorus (Fin 2)) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, ∀ x : UnitAddTorus (Fin 2), τ x = torusMatrixAction M x := by
  let ι₀ : UnitAddCircle →+ UnitAddTorus (Fin 2) :=
    { toFun := fun θ ↦ ![θ, 0]
      map_zero' := by ext i; fin_cases i <;> rfl
      map_add' := fun θ₁ θ₂ ↦ by ext i; fin_cases i <;> simp }
  let ι₁ : UnitAddCircle →+ UnitAddTorus (Fin 2) :=
    { toFun := fun θ ↦ ![0, θ]
      map_zero' := by ext i; fin_cases i <;> rfl
      map_add' := fun θ₁ θ₂ ↦ by ext i; fin_cases i <;> simp }
  have hι0_cont : Continuous ι₀ := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_id
    · exact continuous_const
  have hι1_cont : Continuous ι₁ := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_const
    · exact continuous_id
  let proj : Fin 2 → UnitAddTorus (Fin 2) →+ UnitAddCircle := fun i ↦
    { toFun := fun x ↦ x i
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have h00 : ∃ k : ℤ, ∀ θ : UnitAddCircle, (τ ![θ, 0]) 0 = k • θ :=
    continuous_addMonoidHom_unitAddCircle ((proj 0).comp (τ.toAddMonoidHom.comp ι₀))
      ((continuous_apply 0).comp (τ.continuous.comp hι0_cont))
  have h10 : ∃ k : ℤ, ∀ θ : UnitAddCircle, (τ ![θ, 0]) 1 = k • θ :=
    continuous_addMonoidHom_unitAddCircle ((proj 1).comp (τ.toAddMonoidHom.comp ι₀))
      ((continuous_apply 1).comp (τ.continuous.comp hι0_cont))
  have h01 : ∃ k : ℤ, ∀ θ : UnitAddCircle, (τ ![0, θ]) 0 = k • θ :=
    continuous_addMonoidHom_unitAddCircle ((proj 0).comp (τ.toAddMonoidHom.comp ι₁))
      ((continuous_apply 0).comp (τ.continuous.comp hι1_cont))
  have h11 : ∃ k : ℤ, ∀ θ : UnitAddCircle, (τ ![0, θ]) 1 = k • θ :=
    continuous_addMonoidHom_unitAddCircle ((proj 1).comp (τ.toAddMonoidHom.comp ι₁))
      ((continuous_apply 1).comp (τ.continuous.comp hι1_cont))
  obtain ⟨m00, hm00⟩ := h00
  obtain ⟨m10, hm10⟩ := h10
  obtain ⟨m01, hm01⟩ := h01
  obtain ⟨m11, hm11⟩ := h11
  refine ⟨Matrix.of ![![m00, m01], ![m10, m11]], fun x ↦ ?_⟩
  have hx : x = ![x 0, 0] + ![0, x 1] := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hx, map_add]
  ext i
  fin_cases i
  · simp [torusMatrixAction, hm00 (x 0), hm01 (x 1)]
  · simp [torusMatrixAction, hm10 (x 0), hm11 (x 1)]

/-! ### 3. Integral Matrix Classification and Diagonalization of Involutions -/

/-- Any `2 × 2` integer matrix with `M^2 = 1` is `±1` or has `tr(M) = 0` and `det(M) = -1`. -/
theorem int_involution_cases {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M * M = 1) :
    M = 1 ∨ M = -1 ∨ (M 0 0 + M 1 1 = 0 ∧ M.det = -1) := by
  set a := M 0 0
  set b := M 0 1
  set c := M 1 0
  set d := M 1 1
  have h00 : a ^ 2 + b * c = 1 := by
    have := congrFun (congrFun hM 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at this
    dsimp [a, b, c]; linarith
  have h01 : b * (a + d) = 0 := by
    have := congrFun (congrFun hM 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at this
    dsimp [a, b, d]; linarith
  have h10 : c * (a + d) = 0 := by
    have := congrFun (congrFun hM 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at this
    dsimp [a, c, d]; linarith
  have h11 : b * c + d ^ 2 = 1 := by
    have := congrFun (congrFun hM 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at this
    dsimp [b, c, d]; linarith
  by_cases had : a + d = 0
  · right; right
    refine ⟨had, ?_⟩
    rw [Matrix.det_fin_two]
    have hd : d = -a := eq_neg_of_add_eq_zero_right had
    change a * d - b * c = -1
    rw [hd]
    linarith
  · have hb : b = 0 := (mul_eq_zero.mp h01).resolve_right had
    have hc : c = 0 := (mul_eq_zero.mp h10).resolve_right had
    rw [hb, zero_mul, add_zero] at h00
    rw [hb, zero_mul, zero_add] at h11
    rcases sq_eq_one_iff.mp h00 with ha | ha <;>
      rcases sq_eq_one_iff.mp h11 with hd | hd
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, d, ha, hb, hc, hd]
    · exfalso; apply had; rw [ha, hd]; norm_num
    · exfalso; apply had; rw [ha, hd]; norm_num
    · right; left; ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, d, ha, hb, hc, hd]

/-- Any `M ∈ GL₂(ℤ)` with `M^2 = 1`, `tr(M) = 0`, `det(M) = -1` conjugates in `SL₂(ℤ)` to
`![![1, k], ![0, -1]]`. -/
theorem int_involution_diag {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M * M = 1)
    (htr : M 0 0 + M 1 1 = 0) (hdet : M.det = -1) :
    ∃ (P Q : Matrix (Fin 2) (Fin 2) ℤ) (k : ℤ),
      P * Q = 1 ∧ Q * P = 1 ∧ Q * M * P = Matrix.of ![![1, k], ![0, -1]] := by
  set a := M 0 0
  set b := M 0 1
  set c := M 1 0
  set d := M 1 1
  have h00 : a ^ 2 + b * c = 1 := by
    have := congrFun (congrFun hM 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at this
    dsimp [a, b, c]; linarith
  have hd : d = -a := eq_neg_of_add_eq_zero_right htr
  have hex : ∃ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) ∧ a * p + b * q = p ∧ c * p + d * q = q := by
    by_cases hp1 : 1 - a ≠ 0
    · refine ⟨b, 1 - a, Or.inr hp1, ?_, ?_⟩
      · ring
      · rw [hd]; linear_combination h00
    · push Not at hp1
      have ha1 : a = 1 := by linarith
      refine ⟨1 + a, c, Or.inl (by omega), ?_, ?_⟩
      · linear_combination h00
      · rw [hd]; ring
  obtain ⟨p, q, hpq_ne, hfix1, hfix2⟩ := hex
  set g : ℤ := (Int.gcd p q : ℤ)
  have hg_pos : 0 < g := by
    dsimp [g]
    exact_mod_cast Nat.pos_of_ne_zero fun h0 ↦ by
      have hp0 := (Int.gcd_eq_zero_iff).mp h0
      exact hpq_ne.elim (fun h ↦ absurd hp0.1 h) (fun h ↦ absurd hp0.2 h)
  obtain ⟨u, hu⟩ := Int.gcd_dvd_left p q
  obtain ⟨w, hw⟩ := Int.gcd_dvd_right p q
  change p = g * u at hu
  change q = g * w at hw
  have hbezout : u * Int.gcdA p q + w * Int.gcdB p q = 1 := by
    have hgcd := Int.gcd_eq_gcd_ab p q
    have hg_eq : g = g * (u * Int.gcdA p q + w * Int.gcdB p q) := by
      calc g = (Int.gcd p q : ℤ) := rfl
        _ = p * Int.gcdA p q + q * Int.gcdB p q := hgcd
        _ = (g * u) * Int.gcdA p q + (g * w) * Int.gcdB p q := by rw [← hu, ← hw]
        _ = g * (u * Int.gcdA p q + w * Int.gcdB p q) := by ring
    exact mul_left_cancel₀ hg_pos.ne' (hg_eq.symm.trans (mul_one g).symm)
  have hu_fix : a * u + b * w = u := by
    apply mul_left_cancel₀ hg_pos.ne'
    calc g * (a * u + b * w) = a * (g * u) + b * (g * w) := by ring
      _ = a * p + b * q := by rw [← hu, ← hw]
      _ = p := hfix1
      _ = g * u := hu
  have hw_fix : c * u + d * w = w := by
    apply mul_left_cancel₀ hg_pos.ne'
    calc g * (c * u + d * w) = c * (g * u) + d * (g * w) := by ring
      _ = c * p + d * q := by rw [← hu, ← hw]
      _ = q := hfix2
      _ = g * w := hw
  let P : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![u, -Int.gcdB p q], ![w, Int.gcdA p q]]
  let Q : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![Int.gcdA p q, Int.gcdB p q], ![-w, u]]
  have hPQ : P * Q = 1 := by
    ext i j
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · simp only [P, Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq]
      rw [← hbezout]; ring
    · simp only [P, Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
      ring
    · simp only [P, Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
      ring
    · simp only [P, Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq]
      rw [← hbezout]; ring
  have hQP : Q * P = 1 := by
    ext i j
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · simp only [P, Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq]
      rw [← hbezout]; ring
    · simp only [P, Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
      ring
    · simp only [P, Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
      ring
    · simp only [P, Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq]
      rw [← hbezout]; ring
  set M' := Q * M * P
  have hP_det : P.det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [P, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination hbezout
  have hQ_det : Q.det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [Q, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination hbezout
  have hM'_det : M'.det = -1 := by
    rw [Matrix.det_mul, Matrix.det_mul, hQ_det, hdet, hP_det]
    ring
  have hM'00 : M' 0 0 = 1 := by
    simp only [M', Q, P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hid : (Int.gcdA p q * M 0 0 + Int.gcdB p q * M 1 0) * u +
        (Int.gcdA p q * M 0 1 + Int.gcdB p q * M 1 1) * w =
        Int.gcdA p q * (a * u + b * w) + Int.gcdB p q * (c * u + d * w) := by
      dsimp [a, b, c, d]; ring
    rw [hid, hu_fix, hw_fix]
    linear_combination hbezout
  have hM'10 : M' 1 0 = 0 := by
    simp only [M', Q, P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hid : (-w * M 0 0 + u * M 1 0) * u + (-w * M 0 1 + u * M 1 1) * w =
        (-w) * (a * u + b * w) + u * (c * u + d * w) := by
      dsimp [a, b, c, d]; ring
    rw [hid, hu_fix, hw_fix]
    ring
  have hM'11 : M' 1 1 = -1 := by
    rw [Matrix.det_fin_two, hM'00, hM'10] at hM'_det
    linarith
  refine ⟨P, Q, M' 0 1, hPQ, hQP, ?_⟩
  ext i j
  change M' i j = _
  fin_cases i <;> fin_cases j <;> simp [hM'00, hM'10, hM'11]

end Papers.arxiv_2108_07604
