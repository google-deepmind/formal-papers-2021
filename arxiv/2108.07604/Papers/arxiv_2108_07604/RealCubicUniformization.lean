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
public import Papers.arxiv_2108_07604.MinorTorus
public import Papers.arxiv_2108_07604.RealCubicConnected
public import Papers.arxiv_2108_07604.TorusAutomorphisms

import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Clopen
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Topology
import TauCeti.Topology.Circle.AddCircle

/-!
# Flat Uniformization of `W_λ^0` and Minor-Subset Property of `W_λ^{0,+}`

Diagonalizes the action of complex conjugation on the uniformizing torus
`UnitAddTorus (Fin 2) ≃ₜ+ W_λ(ℂ)` (`2back.tex:199-210`), extracts a topological additive
isomorphism `identityComponentEquivUnitAddCircle : identityComponentSubgroup ≃ₜ+ UnitAddCircle`,
and proves that the upper half `W_λ^{0,+}` is a minor subset of `UnitAddCircle`
(`3proof.tex:318-334`).

## Main declarations

* `Papers.arxiv_2108_07604.identityComponentEquivUnitAddCircle`: topological additive
  isomorphism `W_λ^0 ≃ₜ+ UnitAddCircle`.
* `Papers.arxiv_2108_07604.isOpen_openUpperSemicircle`,
  `Papers.arxiv_2108_07604.isOpen_openLowerSemicircle`: openness of the two open semicircles in
  `UnitAddCircle`.
* `Papers.arxiv_2108_07604.isMinorUnitCircle_idCompPosY`: the image of `W_λ^{0,+}` in
  `UnitAddCircle` is minor.

## Source correspondence

* `2back.tex` lines 186–210 (``), 212–258
  (``).
* `3proof.tex` lines 255–274, 318–338 (``).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_07604

open Complex WeierstrassCurve
open scoped Topology

private lemma two_smul_unitAddCircle_eq_zero_iff (θ : UnitAddCircle) :
    2 • θ = 0 ↔ θ = 0 ∨ θ = ((1 / 2 : ℝ) : UnitAddCircle) := by
  constructor
  · intro h2
    obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico θ
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h2
    obtain ⟨n, hn⟩ := h2
    rw [zsmul_eq_mul, mul_one, nsmul_eq_mul, Nat.cast_ofNat] at hn
    have hn_nonneg : 0 ≤ (n : ℝ) := by linarith [ht.1]
    have hn_lt : (n : ℝ) < 2 := by linarith [ht.2]
    have hn_int : n = 0 ∨ n = 1 := by
      have h0 : 0 ≤ n := by exact_mod_cast hn_nonneg
      have h1 : n < 2 := by exact_mod_cast hn_lt
      omega
    rcases hn_int with rfl | rfl
    · left
      have hn0 : (0 : ℝ) = 2 * t := by simpa using hn
      have : t = 0 := by linarith
      rw [this, AddCircle.coe_zero]
    · right
      have hn1 : (1 : ℝ) = 2 * t := by simpa using hn
      have : t = 1 / 2 := by linarith
      rw [this]
  · rintro (rfl | rfl)
    · simp
    · rw [← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
      norm_num [AddCircle.coe_period]

private lemma infinite_unitAddCircle : Infinite UnitAddCircle := by
  refine Infinite.of_injective (fun n : ℕ ↦ ((1 / ((n : ℝ) + 2) : ℝ) : UnitAddCircle)) ?_
  intro m n hmn
  have hm : (1 / ((m : ℝ) + 2) : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) :=
    ⟨by positivity, by rw [zero_add, div_lt_one (by positivity)]; linarith⟩
  have hn : (1 / ((n : ℝ) + 2) : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) :=
    ⟨by positivity, by rw [zero_add, div_lt_one (by positivity)]; linarith⟩
  have h := (AddCircle.coe_eq_coe_iff_of_mem_Ico hm hn).mp hmn
  have hden : (m : ℝ) + 2 = (n : ℝ) + 2 := by
    rw [one_div, one_div, inv_inj] at h
    exact h
  exact_mod_cast (by linarith : (m : ℝ) = (n : ℝ))

private lemma exists_torus_conj_uniformization {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) :
    ∃ Ψ : UnitAddTorus (Fin 2) ≃ₜ+ (octaWeierstrass (lam : ℂ)).toProjective.Point,
      ∀ x : UnitAddTorus (Fin 2),
        conjPoint h0 h2 hm2 (Ψ x) = Ψ ![x 0, -x 1] := by
  have hEll : (octaWeierstrass (lam : ℂ)).IsElliptic := octaWeierstrass_real_isElliptic h0 h2 hm2
  obtain ⟨_, _, ⟨e⟩⟩ := exists_octaWeierstrass_uniformization hEll
  let cEquiv := conjPointContinuousAddEquiv h0 h2 hm2
  let τ : UnitAddTorus (Fin 2) ≃ₜ+ UnitAddTorus (Fin 2) :=
    (e.trans cEquiv).trans e.symm
  have hτ_inv : ∀ x, τ (τ x) = x := fun x ↦ by
    simp only [τ, cEquiv, ContinuousAddEquiv.trans_apply, coe_conjPointContinuousAddEquiv,
      ContinuousAddEquiv.apply_symm_apply, conjPoint_conjPoint, ContinuousAddEquiv.symm_apply_apply]
  obtain ⟨M, hM⟩ := exists_matrix_of_continuous_addEquiv τ
  have hMM : M * M = 1 := by
    rw [← torusMatrixAction_eq_iff]
    ext x i
    rw [torusMatrixAction_mul, ← hM, ← hM, hτ_inv, torusMatrixAction_one]
  have hM_ne_one : M ≠ 1 := by
    intro hM1
    have hEqC : (octaWeierstrass (lam : ℂ)).toAffine.Equation (0 : ℂ) (8 * lam * Complex.I) := by
      have hW : octaWeierstrass (lam : ℂ) =
          ⟨0, (lam : ℂ) ^ 2 + 8, 0, 0, -64 * (lam : ℂ) ^ 2⟩ := rfl
      rw [WeierstrassCurve.Affine.equation_iff', hW]
      simp only [zero_mul, add_zero]
      calc (8 * (lam : ℂ) * Complex.I) ^ 2 -
            (0 ^ 3 + ((lam : ℂ) ^ 2 + 8) * 0 ^ 2 + -64 * (lam : ℂ) ^ 2)
          = 64 * (lam : ℂ) ^ 2 * (Complex.I ^ 2 + 1) := by ring
        _ = 0 := by rw [Complex.I_sq]; norm_num
    let Q := WeierstrassCurve.Projective.Point.fromAffine
      (.some (0 : ℂ) (8 * lam * Complex.I)
        ((octaWeierstrass (lam : ℂ)).toAffine.equation_iff_nonsingular.mp hEqC))
    have hτid : ∀ x, τ x = x := fun x ↦ by rw [hM, hM1, torusMatrixAction_one]
    have hconjQ : conjPoint h0 h2 hm2 Q = Q := by
      have h1 := hτid (e.symm Q)
      have h2' := congrArg e h1
      simpa [τ, cEquiv, coe_conjPointContinuousAddEquiv] using h2'
    obtain ⟨P, hPQ⟩ := (mem_range_realToComplexPoint_iff h0 h2 hm2 Q).mpr hconjQ
    have hPA : P = WeierstrassCurve.Projective.Point.fromAffine P.toAffineLift :=
      (fromAffine_toAffineLift_eq (octaWeierstrassReal lam) P).symm
    cases hA : P.toAffineLift with
    | zero =>
      rw [hPA, hA, ← WeierstrassCurve.Affine.Point.zero_def,
        WeierstrassCurve.Projective.Point.fromAffine_zero, map_zero] at hPQ
      exact (WeierstrassCurve.Projective.Point.fromAffine_some_ne_zero _) hPQ.symm
    | some X Y hXY =>
      have hXYC := octaWeierstrass_real_nonsingular_ofReal hXY
      rw [hPA, hA, realToComplexPoint_fromAffine_some h0 h2 hm2 hXY hXYC] at hPQ
      have hPQ' := congr_arg
        (WeierstrassCurve.Projective.Point.toAffineAddEquiv
          (octaWeierstrass (lam : ℂ)).toProjective)
        hPQ
      rw [WeierstrassCurve.Projective.Point.toAffineAddEquiv_apply,
        WeierstrassCurve.Projective.Point.toAffineAddEquiv_apply,
        toAffineLift_fromAffine_eq, toAffineLift_fromAffine_eq,
        WeierstrassCurve.Affine.Point.some.injEq] at hPQ'
      have him := congr_arg Complex.im hPQ'.2
      simp at him
      exact h0 (by linarith)
  have hM_ne_neg_one : M ≠ -1 := by
    intro hMn1
    have hτ_neg : ∀ x, τ x = -x := fun x ↦ by
      rw [hM, hMn1]
      ext i
      fin_cases i <;> simp
    let T2 : Set UnitAddCircle := {θ : UnitAddCircle | 2 • θ = 0}
    have hT2_fin : T2.Finite := AddCircle.finite_torsion (1 : ℝ) (by norm_num)
    let Fix : Set (UnitAddTorus (Fin 2)) := {x | τ x = x}
    have hFix_sub :
        Fix ⊆ (fun p : UnitAddCircle × UnitAddCircle ↦ ![p.1, p.2]) '' (T2 ×ˢ T2) := by
      intro x hx
      have hnegx : -x = x := by simpa [Fix, hτ_neg] using hx
      have hx0 : 2 • x 0 = 0 := by
        rw [two_nsmul]; calc x 0 + x 0 = (-x) 0 + x 0 := by rw [hnegx]
          _ = 0 := neg_add_cancel _
      have hx1 : 2 • x 1 = 0 := by
        rw [two_nsmul]; calc x 1 + x 1 = (-x) 1 + x 1 := by rw [hnegx]
          _ = 0 := neg_add_cancel _
      refine ⟨(x 0, x 1), ⟨hx0, hx1⟩, ?_⟩
      ext i; fin_cases i <;> rfl
    have hFix_fin : Fix.Finite := ((hT2_fin.prod hT2_fin).image _).subset hFix_sub
    have hRange_fin : (Set.range (realToComplexPoint h0 h2 hm2)).Finite := by
      have himg : Set.range (realToComplexPoint h0 h2 hm2) = e '' Fix := by
        ext Q
        simp only [mem_range_realToComplexPoint_iff, Set.mem_image, Fix, Set.mem_ofPred_eq]
        constructor
        · intro hQ
          refine ⟨e.symm Q, ?_, e.apply_symm_apply Q⟩
          have h1 : τ (e.symm Q) = e.symm (conjPoint h0 h2 hm2 Q) := by
            simp [τ, cEquiv, coe_conjPointContinuousAddEquiv]
          rw [h1, hQ]
        · rintro ⟨x, hx, rfl⟩
          have h1 : e (τ x) = conjPoint h0 h2 hm2 (e x) := by
            simp [τ, cEquiv, coe_conjPointContinuousAddEquiv]
          rw [← h1, hx]
      rw [himg]
      exact hFix_fin.image e
    have _ : Finite (Set.range (realToComplexPoint h0 h2 hm2)) := hRange_fin.to_subtype
    have _ : Finite (octaWeierstrassReal lam).toProjective.Point :=
      Finite.of_injective
        (fun P ↦ (⟨realToComplexPoint h0 h2 hm2 P, P, rfl⟩ :
          Set.range (realToComplexPoint h0 h2 hm2)))
        (fun P₁ P₂ h ↦ realToComplexPoint_injective h0 h2 hm2 (congrArg Subtype.val h))
    have _ : Finite {P : (octaWeierstrassReal lam).toProjective.Point |
        IsIdentityComponentPoint lam P} := inferInstance
    have _ : Finite UnitAddCircle :=
      Finite.of_equiv _ (idCompHomeoUnitAddCircle h0 h2 hm2).toEquiv.symm
    exact infinite_unitAddCircle.not_finite ‹_›
  obtain ⟨htr, hdet⟩ :=
    (int_involution_cases hMM).resolve_left hM_ne_one |>.resolve_left hM_ne_neg_one
  obtain ⟨P, Q, k, hPQ, hQP, hM'⟩ := int_involution_diag hMM htr hdet
  set M' := Matrix.of ![![(1 : ℤ), k], ![0, -1]]
  have hM'_mul : M' * M' = 1 := by
    rw [← hM']
    calc (Q * M * P) * (Q * M * P) = Q * M * (P * Q) * M * P := by simp only [Matrix.mul_assoc]
      _ = Q * (M * M) * P := by rw [hPQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * P := by rw [hMM, Matrix.mul_one]
      _ = 1 := hQP
  have hPM' : M * P = P * M' := by
    rw [← hM']
    calc M * P = (P * Q) * M * P := by rw [hPQ, Matrix.one_mul]
      _ = P * (Q * M * P) := by simp only [Matrix.mul_assoc]
  let e' : UnitAddTorus (Fin 2) ≃ₜ+ (octaWeierstrass (lam : ℂ)).toProjective.Point :=
    (torusMatrixEquiv P Q hPQ hQP).trans e
  have hconj_e' : ∀ x : UnitAddTorus (Fin 2),
      conjPoint h0 h2 hm2 (e' x) = e' (torusMatrixAction M' x) := by
    intro x
    have h1 : conjPoint h0 h2 hm2 (e (torusMatrixAction P x)) =
        e (τ (torusMatrixAction P x)) := by
      simp [τ, cEquiv, coe_conjPointContinuousAddEquiv]
    change conjPoint h0 h2 hm2 (e (torusMatrixAction P x)) =
      e (torusMatrixAction P (torusMatrixAction M' x))
    rw [h1, hM, ← torusMatrixAction_mul, hPM', torusMatrixAction_mul]
  have hk_even : Even k := by
    by_contra hk_odd
    obtain ⟨m, hm⟩ := Int.not_even_iff_odd.mp hk_odd
    have hfix_set : {x : UnitAddTorus (Fin 2) | torusMatrixAction M' x = x} =
        {x : UnitAddTorus (Fin 2) | x 1 = 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, torusMatrixAction_def, M']
      constructor
      · intro h
        have h1 := congr_fun h 1
        simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, zero_smul, zero_add, neg_smul, one_smul] at h1
        have h2' : 2 • x 1 = 0 := by
          rw [two_nsmul]; calc x 1 + x 1 = -x 1 + x 1 := by rw [h1]
            _ = 0 := neg_add_cancel _
        have h0' := congr_fun h 0
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, one_smul] at h0'
        have hk0 : k • x 1 = 0 :=
          add_left_cancel (a := x 0) (by simpa [add_zero] using h0')
        have hodd : k • x 1 = x 1 := by
          have h2z : (2 : ℤ) • x 1 = 0 := by
            rw [← natCast_zsmul] at h2'
            exact h2'
          rw [hm, add_zsmul, show (2 * m : ℤ) • x 1 = m • ((2 : ℤ) • x 1) by
            rw [mul_comm, mul_zsmul], h2z, smul_zero, zero_add, one_zsmul]
        exact hodd.symm.trans hk0
      · intro hx1
        ext i
        fin_cases i <;> simp [hx1]
    have hconn_slice : IsConnected {x : UnitAddTorus (Fin 2) | x 1 = 0} := by
      have himg : {x : UnitAddTorus (Fin 2) | x 1 = 0} =
          Set.range (fun θ : UnitAddCircle ↦ ![θ, 0]) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_range]
        constructor
        · intro hx1
          refine ⟨x 0, ?_⟩
          ext i; fin_cases i <;> simp [hx1]
        · rintro ⟨θ, rfl⟩
          rfl
      rw [himg]
      have hcont : Continuous (fun θ : UnitAddCircle ↦ ![θ, 0]) := by
        refine continuous_pi fun i ↦ ?_
        fin_cases i
        · exact continuous_id
        · exact continuous_const
      rw [← Set.image_univ]
      exact isConnected_univ.image _ hcont.continuousOn
    have hconn_range : IsConnected (Set.range (realToComplexPoint h0 h2 hm2)) := by
      have heq : Set.range (realToComplexPoint h0 h2 hm2) =
          e' '' {x : UnitAddTorus (Fin 2) | torusMatrixAction M' x = x} := by
        ext Q
        simp only [mem_range_realToComplexPoint_iff, Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · intro hQ
          refine ⟨e'.symm Q, ?_, e'.apply_symm_apply Q⟩
          apply e'.injective
          rw [← hconj_e', e'.apply_symm_apply, hQ]
        · rintro ⟨x, hx, rfl⟩
          rw [hconj_e', hx]
      rw [heq, hfix_set]
      exact hconn_slice.image e' e'.continuous.continuousOn
    let f := realToComplexPoint h0 h2 hm2
    let u := f '' {P | IsIdentityComponentPoint lam P}
    let v := f '' {P | IsBoundedOvalPoint lam P}
    have hu : IsClosed u :=
      (isClosedEmbedding_realToComplexPoint h0 h2 hm2).isClosedMap _
        (isClopen_isIdentityComponentPoint h0 h2 hm2).isClosed
    have hv : IsClosed v :=
      (isClosedEmbedding_realToComplexPoint h0 h2 hm2).isClosedMap _
        (isClopen_isBoundedOvalPoint h0 h2 hm2).isClosed
    have hsub : Set.range f ⊆ u ∪ v := by
      rintro _ ⟨P, rfl⟩
      by_cases hP : IsBoundedOvalPoint lam P
      · exact Or.inr ⟨P, hP, rfl⟩
      · exact Or.inl ⟨P, (isIdentityComponentPoint_iff_not_isBoundedOvalPoint h0 P).mpr hP, rfl⟩
    have hne_u : (Set.range f ∩ u).Nonempty :=
      ⟨f 0, ⟨0, rfl⟩, ⟨0, isIdentityComponentPoint_zero lam, rfl⟩⟩
    have hne_v : (Set.range f ∩ v).Nonempty :=
      ⟨f (octaRealTZero h0 h2 hm2), ⟨octaRealTZero h0 h2 hm2, rfl⟩,
        ⟨octaRealTZero h0 h2 hm2, octaRealTZero_isBoundedOvalPoint h0 h2 hm2, rfl⟩⟩
    obtain ⟨_, _, ⟨P₁, hP₁, h1⟩, ⟨P₂, hP₂, h2'⟩⟩ :=
      isPreconnected_closed_iff.mp hconn_range.isPreconnected u v hu hv hsub hne_u hne_v
    have hPeq : P₁ = P₂ := realToComplexPoint_injective h0 h2 hm2 (h1.trans h2'.symm)
    subst hPeq
    exact (isIdentityComponentPoint_iff_not_isBoundedOvalPoint h0 P₁).mp hP₁ hP₂
  obtain ⟨m, hm⟩ := hk_even
  have hm' : k = 2 * m := by linarith
  let U : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, -m], ![0, 1]]
  let V : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, m], ![0, 1]]
  have hUV : U * V = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, V, Matrix.mul_apply, Fin.sum_univ_two]
  have hVU : V * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, V, Matrix.mul_apply, Fin.sum_univ_two]
  let J : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 0], ![0, -1]]
  have hMU : M' * U = U * J := by
    ext i j
    rcases (match i with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl : i = 0 ∨ i = 1) with
      rfl | rfl <;>
    rcases (match j with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl : j = 0 ∨ j = 1) with
      rfl | rfl <;>
      · simp only [M', U, J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hm']
        ring
  refine ⟨(torusMatrixEquiv U V hUV hVU).trans e', fun x ↦ ?_⟩
  simp only [ContinuousAddEquiv.trans_apply, coe_torusMatrixEquiv]
  rw [hconj_e', ← torusMatrixAction_mul, hMU, torusMatrixAction_mul]
  congr 2
  ext i
  fin_cases i <;> simp [J]

/-- Topological additive group isomorphism `W_λ^0 ≃ₜ+ UnitAddCircle` for `λ ∈ ℝ \ {0, ±2}`
(`2back.tex:199-210`). -/
noncomputable def identityComponentEquivUnitAddCircle {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) :
    identityComponentSubgroup h0 h2 hm2 ≃ₜ+ UnitAddCircle := by
  let _ : (octaWeierstrassReal lam).IsElliptic := octaWeierstrassReal_isElliptic h0 h2 hm2
  let Ψ := (exists_torus_conj_uniformization h0 h2 hm2).choose
  have hΨ : ∀ x : UnitAddTorus (Fin 2), conjPoint h0 h2 hm2 (Ψ x) = Ψ ![x 0, -x 1] :=
    (exists_torus_conj_uniformization h0 h2 hm2).choose_spec
  let f := realToComplexPoint h0 h2 hm2
  have hreal_slice : ∀ (θ b : UnitAddCircle), 2 • b = 0 →
      ∃ P : (octaWeierstrassReal lam).toProjective.Point, f P = Ψ ![θ, b] := by
    intro θ b hb
    have hneg : -b = b := by
      rw [two_nsmul] at hb
      exact eq_neg_of_add_eq_zero_right hb |>.symm
    have hconj : conjPoint h0 h2 hm2 (Ψ ![θ, b]) = Ψ ![θ, b] := by
      rw [hΨ]
      congr 1
      ext i; fin_cases i <;> simp [hneg]
    exact (mem_range_realToComplexPoint_iff h0 h2 hm2 (Ψ ![θ, b])).mpr hconj
  let ψ₀ : UnitAddCircle → (octaWeierstrassReal lam).toProjective.Point :=
    fun θ ↦ (hreal_slice θ 0 (by simp)).choose
  have hψ₀_eq : ∀ θ : UnitAddCircle, f (ψ₀ θ) = Ψ ![θ, 0] :=
    fun θ ↦ (hreal_slice θ 0 (by simp)).choose_spec
  let half : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)
  have hhalf_two : 2 • half = 0 := (two_smul_unitAddCircle_eq_zero_iff half).mpr (Or.inr rfl)
  let ψ₁ : UnitAddCircle → (octaWeierstrassReal lam).toProjective.Point :=
    fun θ ↦ (hreal_slice θ half hhalf_two).choose
  have hψ₁_eq : ∀ θ : UnitAddCircle, f (ψ₁ θ) = Ψ ![θ, half] :=
    fun θ ↦ (hreal_slice θ half hhalf_two).choose_spec
  have hψ₀_cont : Continuous ψ₀ := by
    rw [(isClosedEmbedding_realToComplexPoint h0 h2 hm2).toIsEmbedding.continuous_iff]
    have hcomp : f ∘ ψ₀ = fun θ : UnitAddCircle ↦ Ψ ![θ, 0] := by
      funext θ; exact hψ₀_eq θ
    rw [hcomp]
    refine Ψ.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_id
    · exact continuous_const
  have hψ₁_cont : Continuous ψ₁ := by
    rw [(isClosedEmbedding_realToComplexPoint h0 h2 hm2).toIsEmbedding.continuous_iff]
    have hcomp : f ∘ ψ₁ = fun θ : UnitAddCircle ↦ Ψ ![θ, half] := by
      funext θ; exact hψ₁_eq θ
    rw [hcomp]
    refine Ψ.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_id
    · exact continuous_const
  have hψ₀_zero : ψ₀ 0 = 0 := by
    apply realToComplexPoint_injective h0 h2 hm2
    rw [hψ₀_eq, map_zero]
    have h0vec : (![(0 : UnitAddCircle), 0] : UnitAddTorus (Fin 2)) = 0 := by
      ext i; fin_cases i <;> rfl
    rw [h0vec, map_zero]
  have hψ₀_add : ∀ θ₁ θ₂ : UnitAddCircle, ψ₀ (θ₁ + θ₂) = ψ₀ θ₁ + ψ₀ θ₂ := by
    intro θ₁ θ₂
    apply realToComplexPoint_injective h0 h2 hm2
    rw [map_add, hψ₀_eq, hψ₀_eq, hψ₀_eq]
    have hvec : (![θ₁ + θ₂, (0 : UnitAddCircle)] : UnitAddTorus (Fin 2)) =
        ![θ₁, 0] + ![θ₂, 0] := by
      ext i; fin_cases i <;> simp
    rw [hvec, map_add]
  have hψ₀_inj : Function.Injective ψ₀ := by
    intro θ₁ θ₂ h
    have h1 : Ψ ![θ₁, 0] = Ψ ![θ₂, 0] := by rw [← hψ₀_eq, ← hψ₀_eq, h]
    have h2' := Ψ.injective h1
    simpa using congr_fun h2' 0
  have hcover : Set.range ψ₀ ∪ Set.range ψ₁ = Set.univ := by
    ext P
    simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    let x := Ψ.symm (f P)
    have hfx : Ψ x = f P := Ψ.apply_symm_apply (f P)
    have hconj : conjPoint h0 h2 hm2 (Ψ x) = Ψ x := by
      rw [hfx]
      exact (mem_range_realToComplexPoint_iff h0 h2 hm2 (f P)).mp ⟨P, rfl⟩
    rw [hΨ] at hconj
    have hx_neg : -x 1 = x 1 := by
      have := congr_fun (Ψ.injective hconj) 1
      simpa using this
    have hx2 : 2 • x 1 = 0 := by
      rw [two_nsmul]; calc x 1 + x 1 = (-x 1) + x 1 := by rw [hx_neg]
        _ = 0 := neg_add_cancel _
    rcases (two_smul_unitAddCircle_eq_zero_iff (x 1)).mp hx2 with hx1 | hx1
    · left
      refine ⟨x 0, realToComplexPoint_injective h0 h2 hm2 ?_⟩
      rw [hψ₀_eq, ← hfx]
      congr 1; ext i; fin_cases i <;> simp [hx1]
    · right
      refine ⟨x 0, realToComplexPoint_injective h0 h2 hm2 ?_⟩
      rw [hψ₁_eq, ← hfx]
      congr 1; ext i; fin_cases i <;> simp [hx1, half]
  let S₀ : Set (octaWeierstrassReal lam).toProjective.Point :=
    {P | IsIdentityComponentPoint lam P}
  let S₁ : Set (octaWeierstrassReal lam).toProjective.Point :=
    {P | IsBoundedOvalPoint lam P}
  have hS₀ : IsClopen S₀ := isClopen_isIdentityComponentPoint h0 h2 hm2
  have hS₁ : IsClopen S₁ := isClopen_isBoundedOvalPoint h0 h2 hm2
  have hdisj_S : Disjoint S₀ S₁ := by
    rw [Set.disjoint_left]
    intro P hP0 hP1
    exact (isIdentityComponentPoint_iff_not_isBoundedOvalPoint h0 P).mp hP0 hP1
  have hsub_S : ∀ P, P ∈ S₀ ∪ S₁ := fun P ↦ by
    by_cases hP : IsBoundedOvalPoint lam P
    · exact Or.inr hP
    · exact Or.inl ((isIdentityComponentPoint_iff_not_isBoundedOvalPoint h0 P).mpr hP)
  have hrange0 : Set.range ψ₀ ⊆ S₀ := by
    have hconn0 : IsConnected (Set.range ψ₀) := by
      rw [← Set.image_univ]
      exact isConnected_univ.image ψ₀ hψ₀_cont.continuousOn
    have hsub0 : Set.range ψ₀ ⊆ S₀ ∪ S₁ := fun P _ ↦ hsub_S P
    have hne0 : (Set.range ψ₀ ∩ S₀).Nonempty :=
      ⟨0, ⟨0, hψ₀_zero⟩, isIdentityComponentPoint_zero lam⟩
    exact hconn0.isPreconnected.subset_left_of_subset_union hS₀.isOpen hS₁.isOpen hdisj_S hsub0 hne0
  have hT0_in_1 : octaRealTZero h0 h2 hm2 ∈ Set.range ψ₁ := by
    have hnot0 : octaRealTZero h0 h2 hm2 ∉ Set.range ψ₀ := fun h ↦
      (isIdentityComponentPoint_iff_not_isBoundedOvalPoint h0 _).mp (hrange0 h)
        (octaRealTZero_isBoundedOvalPoint h0 h2 hm2)
    have huniv : octaRealTZero h0 h2 hm2 ∈ Set.range ψ₀ ∪ Set.range ψ₁ := by
      rw [hcover]; trivial
    exact huniv.resolve_left hnot0
  have hrange1 : Set.range ψ₁ ⊆ S₁ := by
    have hconn1 : IsConnected (Set.range ψ₁) := by
      rw [← Set.image_univ]
      exact isConnected_univ.image ψ₁ hψ₁_cont.continuousOn
    have hsub1 : Set.range ψ₁ ⊆ S₁ ∪ S₀ := fun P _ ↦ (hsub_S P).symm
    have hne1 : (Set.range ψ₁ ∩ S₁).Nonempty :=
      ⟨octaRealTZero h0 h2 hm2, hT0_in_1, octaRealTZero_isBoundedOvalPoint h0 h2 hm2⟩
    exact hconn1.isPreconnected.subset_left_of_subset_union hS₁.isOpen hS₀.isOpen
      hdisj_S.symm hsub1 hne1
  let ι : UnitAddCircle →+ identityComponentSubgroup h0 h2 hm2 :=
    { toFun := fun θ ↦
        ⟨ψ₀ θ, (mem_identityComponentSubgroup_iff h0 h2 hm2 _).mpr (hrange0 ⟨θ, rfl⟩)⟩
      map_zero' := Subtype.ext hψ₀_zero
      map_add' := fun θ₁ θ₂ ↦ Subtype.ext (hψ₀_add θ₁ θ₂) }
  have hι_cont : Continuous ι := Continuous.subtype_mk hψ₀_cont _
  have hι_inj : Function.Injective ι := fun θ₁ θ₂ h ↦ hψ₀_inj (congrArg Subtype.val h)
  have hι_surj : Function.Surjective ι := by
    rintro ⟨P, hP⟩
    have huniv : P ∈ Set.range ψ₀ ∪ Set.range ψ₁ := by rw [hcover]; trivial
    have hnot1 : P ∉ Set.range ψ₁ := fun h ↦
      (isIdentityComponentPoint_iff_not_isBoundedOvalPoint h0 P).mp
        ((mem_identityComponentSubgroup_iff h0 h2 hm2 P).mp hP) (hrange1 h)
    obtain ⟨θ, rfl⟩ := huniv.resolve_right hnot1
    exact ⟨θ, rfl⟩
  let hι_homeo : UnitAddCircle ≃ₜ identityComponentSubgroup h0 h2 hm2 :=
    hι_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ι ⟨hι_inj, hι_surj⟩)
  have hι_fn : ∀ θ : UnitAddCircle, hι_homeo θ = ι θ := fun θ ↦
    congrArg (fun q : UnitAddCircle ≃ identityComponentSubgroup h0 h2 hm2 ↦ q θ)
      (hι_cont.toEquiv_homeoOfEquivCompactToT2 (f := Equiv.ofBijective ι ⟨hι_inj, hι_surj⟩))
  let e_inv : UnitAddCircle ≃ₜ+ identityComponentSubgroup h0 h2 hm2 :=
    { toEquiv := hι_homeo.toEquiv
      map_add' := fun θ₁ θ₂ ↦ by
        change hι_homeo (θ₁ + θ₂) = hι_homeo θ₁ + hι_homeo θ₂
        rw [hι_fn, hι_fn, hι_fn, map_add]
      continuous_toFun := hι_homeo.continuous
      continuous_invFun := hι_homeo.continuous_invFun }
  exact e_inv.symm

/-- `openUpperSemicircle` is open in `UnitAddCircle`. -/
theorem isOpen_openUpperSemicircle : IsOpen openUpperSemicircle :=
  (QuotientAddGroup.isOpenMap_coe (G := ℝ) (N := AddSubgroup.zmultiples (1 : ℝ))) _ isOpen_Ioo

/-- `openLowerSemicircle` is open in `UnitAddCircle`. -/
theorem isOpen_openLowerSemicircle : IsOpen openLowerSemicircle :=
  (QuotientAddGroup.isOpenMap_coe (G := ℝ) (N := AddSubgroup.zmultiples (1 : ℝ))) _ isOpen_Ioo

/-- Under `identityComponentEquivUnitAddCircle`, the positive-`Y` upper half `W_λ^{0,+}` is a
minor subset of `UnitAddCircle` (`3proof.tex:318-334`). -/
theorem isMinorUnitCircle_idCompPosY {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    IsMinorUnitCircle
      ((identityComponentEquivUnitAddCircle h0 h2 hm2) ''
        {P : identityComponentSubgroup h0 h2 hm2 | IsIdCompPosY lam P.1}) := by
  let e := identityComponentEquivUnitAddCircle h0 h2 hm2
  let S : Set UnitAddCircle := e '' {P : identityComponentSubgroup h0 h2 hm2 | IsIdCompPosY lam P.1}
  have hS_conn : IsConnected S :=
    (isConnected_isIdCompPosY h0 h2 hm2).image e e.continuous.continuousOn
  have hS_sub : S ⊆ openUpperSemicircle ∪ openLowerSemicircle := by
    rintro θ ⟨P, hP, rfl⟩
    have h2P : 2 • P ≠ 0 := by
      intro h0'
      apply (IsIdCompPosY.two_smul_ne_zero hP)
      have hval := congrArg Subtype.val h0'
      simpa [two_nsmul] using hval
    have h2e : 2 • e P ≠ 0 := by
      intro h0'
      apply h2P
      apply e.injective
      rw [map_nsmul, h0', map_zero]
    have hne0 : e P ≠ 0 := fun h ↦ h2e ((two_smul_unitAddCircle_eq_zero_iff (e P)).mpr (Or.inl h))
    have hne_half : e P ≠ ((1 / 2 : ℝ) : UnitAddCircle) :=
      fun h ↦ h2e ((two_smul_unitAddCircle_eq_zero_iff (e P)).mpr (Or.inr h))
    obtain ⟨t, ht, hteq⟩ := AddCircle.eq_coe_Ico (e P)
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h ↦ hne0 (by rw [← hteq, ← h, AddCircle.coe_zero])
    have ht_ne : t ≠ 1 / 2 := fun h ↦ hne_half (by rw [← hteq, h])
    rcases lt_or_gt_of_ne ht_ne with hlt | hgt
    · exact Or.inl (mem_openUpperSemicircle_iff.mpr ⟨t, ⟨ht0, hlt⟩, hteq⟩)
    · exact Or.inr (mem_openLowerSemicircle_iff.mpr ⟨t, ⟨hgt, ht.2⟩, hteq⟩)
  rcases hS_conn.isPreconnected.subset_or_subset isOpen_openUpperSemicircle
      isOpen_openLowerSemicircle disjoint_openUpperSemicircle_openLowerSemicircle hS_sub with
    hup | hlo
  · exact isMinorUnitCircle_of_subset_upper hup
  · exact isMinorUnitCircle_of_subset_lower hlo

end Papers.arxiv_2108_07604
