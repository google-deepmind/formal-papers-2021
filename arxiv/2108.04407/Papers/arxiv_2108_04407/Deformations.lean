module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Hou, Yunhe Sheng, "Reynolds $n$-Lie
   algebras and NS-$n$-Lie algebras", arXiv:2108.04407 (v2), https://arxiv.org/abs/2108.04407,
   DOI: https://doi.org/10.1080/00927872.2022.2113403. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Papers.arxiv_2108_04407.Cohomology

/-!
# Infinitesimal Deformations of Reynolds Operators on Filippov Algebras

Formalization of Section 2.3 (`main.tex`, lines 675–735) of
Shuai Hou and Yunhe Sheng, *Reynolds $n$-Lie algebras and NS-$n$-Lie algebras*,
`arXiv:2108.04407v2`, under standard Lean axioms.

Given a Reynolds operator `R` on an $n$-ary Filippov ($n$-Lie) algebra `L` over a commutative ring
`K`, we formalize infinitesimal deformations `R_t = R + ε • R₁` on the scalar-extended $n$-Lie
algebra `DualNumber K ⊗[K] L` (together with the canonical $K$-algebra isomorphism
`dualNumberEquivQuotSq : DualNumber K ≃ₐ[K] (Polynomial K ⧸ Ideal.span {Polynomial.X ^ 2})`
identifying `K[ε]` with `K[t]/(t²)`), prove the exact $1$-cocycle characterization of
infinitesimal deformations, formalize equivalence and triviality of infinitesimal deformations via
inner derivations `adExterior K n L X`, prove that equivalent infinitesimal deformations represent
the same cohomology class in `ReynoldsCohomology R 1`, and verify non-vacuity on the non-abelian
determinant $3$-Lie algebra `DetFilippov ℝ 3` equipped with `det3ReynoldsOperator`.

## Main declarations
- `Papers.arxiv_2108_04407.dualNumberEquivQuotSq`,
  `Papers.arxiv_2108_04407.dualTensorQuotSqLinearEquiv`,
  `Papers.arxiv_2108_04407.dualTensorEquiv`,
  `Papers.arxiv_2108_04407.bracket_one_add_eps_tmul`,
  `Papers.arxiv_2108_04407.dualTensorEquiv_bracket`
- `Papers.arxiv_2108_04407.deformedOperator`,
  `Papers.arxiv_2108_04407.GeneratesInfinitesimalDeformation`,
  `Papers.arxiv_2108_04407.generatesInfinitesimalDeformation_iff_bracket_eq`,
  `Papers.arxiv_2108_04407.generatesInfinitesimalDeformation_iff_mem_cocycles`,
  `Papers.arxiv_2108_04407.generatesInfinitesimalDeformation_reynoldsZeroDifferential`
- `Papers.arxiv_2108_04407.adCompLinearMap`,
  `Papers.arxiv_2108_04407.infinitesimalAlgHom`,
  `Papers.arxiv_2108_04407.infinitesimalLinearMap`,
  `Papers.arxiv_2108_04407.InfinitesimalDeformationEquiv`,
  `Papers.arxiv_2108_04407.IsTrivialInfinitesimalDeformation`,
  `Papers.arxiv_2108_04407.isReynoldsHom_infinitesimal_iff`,
  `Papers.arxiv_2108_04407.cohomologyClass_eq_of_infinitesimalDeformationEquiv`,
  `Papers.arxiv_2108_04407.infinitesimalDeformationEquiv_iff_cohomologyClass_eq`,
  `Papers.arxiv_2108_04407.isTrivialInfinitesimalDeformation_iff_cohomologyClass_eq_zero`
- `Papers.arxiv_2108_04407.exists_reynoldsZeroDifferential_ne_zero_of_ne_zero`,
  `Papers.arxiv_2108_04407.det3_exists_nontrivial_trivialDeformation`

## Source correspondence
- Scalar-extended $n$-Lie algebra `(K[t]/(t²)) ⊗_K L ≅ K[ε] ⊗_K L` (`main.tex` L678–686):
  `dualNumberEquivQuotSq`, `dualTensorQuotSqLinearEquiv`, `dualTensorEquiv`,
  `bracket_one_add_eps_tmul`, `dualTensorEquiv_bracket`.
- Definition 2.14 & $1$-cocycle characterization (``, `main.tex` L688–706):
  `deformedOperator`, `GeneratesInfinitesimalDeformation`,
  `generatesInfinitesimalDeformation_iff_bracket_eq`,
  `generatesInfinitesimalDeformation_iff_mem_cocycles`.
- Definition 2.15 & Theorem 2.16 (`main.tex` L708–731): `adCompLinearMap`, `infinitesimalAlgHom`,
  `infinitesimalLinearMap`, `InfinitesimalDeformationEquiv`, `IsTrivialInfinitesimalDeformation`,
  `isReynoldsHom_infinitesimal_iff`, `cohomologyClass_eq_of_infinitesimalDeformationEquiv`,
  `infinitesimalDeformationEquiv_iff_cohomologyClass_eq`,
  `isTrivialInfinitesimalDeformation_iff_cohomologyClass_eq_zero`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2108_04407

open Algebra
open scoped TensorProduct Matrix

/-! ### 1. Dual Numbers, `K[t]/(t²)`, and Scalar-Extended Filippov Brackets -/

section DualNumbersAndTensor
variable (K : Type*) [CommRing K]

/-- Canonical `K`-algebra isomorphism identifying `DualNumber K` (`K[ε]` with `ε² = 0`) with the
truncated polynomial quotient `Polynomial K ⧸ Ideal.span {Polynomial.X ^ 2}` (`K[t]/(t²)`). -/
noncomputable def dualNumberEquivQuotSq :
    DualNumber K ≃ₐ[K] (Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ 2}) :=
  let I : Ideal (Polynomial K) := Ideal.span {(Polynomial.X : Polynomial K) ^ 2}
  let t : Polynomial K ⧸ I := Ideal.Quotient.mkₐ K I (Polynomial.X : Polynomial K)
  have ht : t * t = 0 := by
    change Ideal.Quotient.mk I (Polynomial.X : Polynomial K) *
      Ideal.Quotient.mk I (Polynomial.X : Polynomial K) = 0
    rw [← map_mul, ← sq, Ideal.Quotient.mk_singleton_self]
  let toQuot : DualNumber K →ₐ[K] Polynomial K ⧸ I :=
    DualNumber.lift ⟨(Algebra.ofId K (Polynomial K ⧸ I), t), ht, fun _ ↦ Commute.all _ _⟩
  let ev : Polynomial K →ₐ[K] DualNumber K := Polynomial.aeval (DualNumber.eps : DualNumber K)
  have hev : ∀ p ∈ I, ev p = 0 := fun p hp ↦ by
    rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩
    simp [ev, map_mul, DualNumber.eps_pow_two]
  let ofQuot : (Polynomial K ⧸ I) →ₐ[K] DualNumber K := Ideal.Quotient.liftₐ I ev hev
  have hto : toQuot DualNumber.eps = t := DualNumber.lift_apply_eps _
  have hof : ofQuot t = DualNumber.eps := by
    change Ideal.Quotient.lift I ev.toRingHom hev (Ideal.Quotient.mk I Polynomial.X) = _
    rw [Ideal.Quotient.lift_mk]; exact Polynomial.aeval_X DualNumber.eps
  AlgEquiv.ofAlgHom toQuot ofQuot
    (by
      have hmk : (toQuot.comp ofQuot).comp (Ideal.Quotient.mkₐ K I) = Ideal.Quotient.mkₐ K I := by
        apply Polynomial.algHom_ext
        change toQuot (ofQuot t) = t
        rw [hof, hto]
      ext q
      rcases Ideal.Quotient.mk_surjective q with ⟨p, rfl⟩
      exact AlgHom.congr_fun hmk p)
    (by
      apply DualNumber.algHom_ext
      change ofQuot (toQuot DualNumber.eps) = DualNumber.eps
      rw [hto, hof])

@[simp, grind =]
theorem dualNumberEquivQuotSq_eps :
    dualNumberEquivQuotSq K DualNumber.eps =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial K) ^ 2})
        (Polynomial.X : Polynomial K) := by
  simp [dualNumberEquivQuotSq]

@[simp, grind =]
theorem dualNumberEquivQuotSq_symm_mk_X :
    (dualNumberEquivQuotSq K).symm
      (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial K) ^ 2})
        (Polynomial.X : Polynomial K)) = DualNumber.eps := by
  apply (dualNumberEquivQuotSq K).injective
  rw [AlgEquiv.apply_symm_apply, dualNumberEquivQuotSq_eps]

/-- Canonical `K`-linear equivalence between the scalar-extended modules `DualNumber K ⊗[K] L`
and `(Polynomial K ⧸ Ideal.span {Polynomial.X ^ 2}) ⊗[K] L`. -/
noncomputable def dualTensorQuotSqLinearEquiv {L : Type*} [AddCommGroup L] [Module K L] :
    (DualNumber K ⊗[K] L) ≃ₗ[K]
      ((Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ 2}) ⊗[K] L) :=
  TensorProduct.congr (dualNumberEquivQuotSq K).toLinearEquiv (LinearEquiv.refl K L)

@[simp, grind =]
theorem dualTensorQuotSqLinearEquiv_tmul {L : Type*} [AddCommGroup L] [Module K L]
    (s : DualNumber K) (x : L) :
    dualTensorQuotSqLinearEquiv K (s ⊗ₜ[K] x) = dualNumberEquivQuotSq K s ⊗ₜ[K] x := by rfl

private theorem dualNumber_eq_fst_add_snd_eps (s : DualNumber K) :
    s = s.fst • (1 : DualNumber K) + s.snd • DualNumber.eps := by
  ext <;> simp [DualNumber.fst_eps, DualNumber.snd_eps]

/-- Canonical `K`-linear decomposition `(DualNumber K ⊗[K] L) ≃ₗ[K] L × L` identifying
`(a + b ε) ⊗ₜ x` with `(a • x, b • x)` and `(x, y)` with `1 ⊗ₜ x + ε ⊗ₜ y`. -/
noncomputable def dualTensorEquiv {L : Type*} [AddCommGroup L] [Module K L] :
    (DualNumber K ⊗[K] L) ≃ₗ[K] L × L :=
  let f₁ : DualNumber K →ₗ[K] K := (TrivSqZeroExt.fstHom K K K).toLinearMap
  let f₂ : DualNumber K →ₗ[K] K := TrivSqZeroExt.sndHom K K
  let p₁ : DualNumber K ⊗[K] L →ₗ[K] L :=
    (TensorProduct.lid K L).toLinearMap ∘ₗ TensorProduct.map f₁ LinearMap.id
  let p₂ : DualNumber K ⊗[K] L →ₗ[K] L :=
    (TensorProduct.lid K L).toLinearMap ∘ₗ TensorProduct.map f₂ LinearMap.id
  let fwd : DualNumber K ⊗[K] L →ₗ[K] L × L := p₁.prod p₂
  let inv : L × L →ₗ[K] DualNumber K ⊗[K] L :=
    (TensorProduct.mk K (DualNumber K) L 1).coprod
      (TensorProduct.mk K (DualNumber K) L DualNumber.eps)
  LinearEquiv.ofLinearMap fwd inv
    (by
      apply LinearMap.ext; rintro ⟨x, y⟩
      ext <;> simp [fwd, inv, p₁, p₂, f₁, f₂, DualNumber.fst_eps, DualNumber.snd_eps])
    (by
      apply TensorProduct.ext'
      intro s x
      have hp1 : p₁ (s ⊗ₜ[K] x) = s.fst • x := by simp [p₁, f₁]
      have hp2 : p₂ (s ⊗ₜ[K] x) = s.snd • x := by simp [p₂, f₂]
      change inv (p₁ (s ⊗ₜ[K] x), p₂ (s ⊗ₜ[K] x)) = s ⊗ₜ[K] x
      rw [hp1, hp2]
      change (1 : DualNumber K) ⊗ₜ[K] (s.fst • x) + DualNumber.eps ⊗ₜ[K] (s.snd • x) = s ⊗ₜ[K] x
      rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul,
        ← dualNumber_eq_fst_add_snd_eps])

variable {K}

@[simp, grind =]
theorem dualTensorEquiv_tmul {L : Type*} [AddCommGroup L] [Module K L]
    (s : DualNumber K) (x : L) :
    dualTensorEquiv K (s ⊗ₜ[K] x) = (s.fst • x, s.snd • x) := by rfl

/-- Evaluation of `dualTensorEquiv K` on a constant tensor `1 ⊗ₜ x`. -/
@[grind =]
theorem dualTensorEquiv_one_tmul {L : Type*} [AddCommGroup L] [Module K L] (x : L) :
    dualTensorEquiv K ((1 : DualNumber K) ⊗ₜ[K] x) = (x, 0) := by
  simp [dualTensorEquiv_tmul]

/-- Evaluation of `dualTensorEquiv K` on an infinitesimal tensor `ε ⊗ₜ x`. -/
@[grind =]
theorem dualTensorEquiv_eps_tmul {L : Type*} [AddCommGroup L] [Module K L] (x : L) :
    dualTensorEquiv K ((DualNumber.eps : DualNumber K) ⊗ₜ[K] x) = (0, x) := by
  simp [dualTensorEquiv_tmul, DualNumber.fst_eps, DualNumber.snd_eps]

@[simp, grind =]
theorem dualTensorEquiv_symm_apply {L : Type*} [AddCommGroup L] [Module K L] (p : L × L) :
    (dualTensorEquiv K).symm p =
      (1 : DualNumber K) ⊗ₜ[K] p.1 + DualNumber.eps ⊗ₜ[K] p.2 := by rfl

/-- Two elements of `DualNumber K ⊗[K] L` are equal if and only if their images under
`dualTensorEquiv K` coincide in `L × L`. -/
theorem eq_iff_dualTensorEquiv {L : Type*} [AddCommGroup L] [Module K L]
    {w₁ w₂ : DualNumber K ⊗[K] L} :
    w₁ = w₂ ↔ dualTensorEquiv K w₁ = dualTensorEquiv K w₂ :=
  (dualTensorEquiv K).injective.eq_iff.symm

section BracketExpansion
variable {n : ℕ} {L : Type*} [AddCommGroup L] [Module K L]

private theorem multilinearMap_ext_one_tmul {S M : Type*} [CommRing S] [Algebra K S]
    [AddCommGroup M] [Module S M] {m : ℕ}
    {F G : (Fin m → S ⊗[K] L) →ₘₗ[S] M}
    (h : ∀ x : Fin m → L, F (fun i ↦ (1 : S) ⊗ₜ[K] x i) = G (fun i ↦ (1 : S) ⊗ₜ[K] x i)) :
    F = G := by
  induction m with
  | zero => ext u; rw [Subsingleton.elim u fun i ↦ (1 : S) ⊗ₜ[K] Fin.elim0 i, h]
  | succ m ih =>
    have hcurry : ∀ z : S ⊗[K] L, F.curryLeft z = G.curryLeft z := fun z ↦
      z.inductionOn
        (fun s x ↦ by
          have hs : s ⊗ₜ[K] x = s • ((1 : S) ⊗ₜ[K] x) := by simp [TensorProduct.smul_tmul']
          rw [hs, map_smul, map_smul]; congr 1
          exact ih fun y ↦ by
            have hcons : Fin.cons ((1 : S) ⊗ₜ[K] x) (fun i ↦ (1 : S) ⊗ₜ[K] y i) =
                fun i ↦ (1 : S) ⊗ₜ[K] Fin.cons (α := fun _ ↦ L) x y i := by
              ext i; cases i using Fin.cases <;> rfl
            simpa [hcons] using h (Fin.cons x y))
        (fun u v hu hv ↦ by rw [map_add, map_add, hu, hv])
    ext u
    rw [← Fin.cons_self_tail u, ← MultilinearMap.curryLeft_apply,
      ← MultilinearMap.curryLeft_apply, hcurry]

private theorem multilinear_one_add_sqZero_tmul {S : Type*} [CommRing S] [Algebra K S]
    {e : S} (he : e * e = 0) :
    {m : ℕ} → (M : (Fin m → S ⊗[K] L) →ₘₗ[S] (S ⊗[K] L)) →
      (u v : Fin m → L) →
      M (fun i ↦ (1 : S) ⊗ₜ[K] u i + e ⊗ₜ[K] v i) =
        M (fun i ↦ (1 : S) ⊗ₜ[K] u i) +
          e • ∑ i : Fin m,
            M (Function.update (fun j ↦ (1 : S) ⊗ₜ[K] u j) i ((1 : S) ⊗ₜ[K] v i))
  | 0, M, u, v => by
    have heq : (fun i : Fin 0 ↦ (1 : S) ⊗ₜ[K] u i + e ⊗ₜ[K] v i) =
        fun i ↦ (1 : S) ⊗ₜ[K] u i := funext fun i ↦ i.elim0
    simp [heq]
  | m + 1, M, u, v => by
    let z : Fin (m + 1) → S ⊗[K] L := fun i ↦ (1 : S) ⊗ₜ[K] u i + e ⊗ₜ[K] v i
    have hz0 : z 0 = (1 : S) ⊗ₜ[K] u 0 + e • ((1 : S) ⊗ₜ[K] v 0) := by
      simp [z, TensorProduct.smul_tmul']
    have htail : Fin.tail z = fun i : Fin m ↦ (1 : S) ⊗ₜ[K] u i.succ + e ⊗ₜ[K] v i.succ := rfl
    change M z = _
    rw [← Fin.cons_self_tail z, ← MultilinearMap.curryLeft_apply, hz0, map_add, map_smul,
      add_apply, smul_apply, htail,
      multilinear_one_add_sqZero_tmul he (M.curryLeft ((1 : S) ⊗ₜ[K] u 0)),
      multilinear_one_add_sqZero_tmul he (M.curryLeft ((1 : S) ⊗ₜ[K] v 0)),
      smul_add, ← mul_smul, he, zero_smul, add_zero]
    simp only [MultilinearMap.curryLeft_apply]
    have hcons_u : Fin.cons ((1 : S) ⊗ₜ[K] u 0) (fun i : Fin m ↦ (1 : S) ⊗ₜ[K] u i.succ) =
        fun i : Fin (m + 1) ↦ (1 : S) ⊗ₜ[K] u i := by
      ext i; cases i using Fin.cases <;> rfl
    have hcons_zero : Fin.cons ((1 : S) ⊗ₜ[K] v 0) (fun i : Fin m ↦ (1 : S) ⊗ₜ[K] u i.succ) =
        Function.update (fun j : Fin (m + 1) ↦ (1 : S) ⊗ₜ[K] u j) 0 ((1 : S) ⊗ₜ[K] v 0) := by
      ext i; cases i using Fin.cases <;> simp
    have hcons_succ (i : Fin m) : Fin.cons ((1 : S) ⊗ₜ[K] u 0)
        (Function.update (fun j : Fin m ↦ (1 : S) ⊗ₜ[K] u j.succ) i ((1 : S) ⊗ₜ[K] v i.succ)) =
        Function.update (fun j : Fin (m + 1) ↦ (1 : S) ⊗ₜ[K] u j) i.succ
          ((1 : S) ⊗ₜ[K] v i.succ) := by
      ext r; cases r using Fin.cases with
      | zero => rw [Fin.cons_zero, Function.update_of_ne (Fin.succ_ne_zero i).symm]
      | succ s => rcases eq_or_ne s i with rfl | hsi <;> simp [*]
    rw [hcons_u, hcons_zero]; simp_rw [hcons_succ]; rw [Fin.sum_univ_succ, smul_add]; abel

/-- First-order expansion of the scalar-extended `n`-ary Filippov bracket on `1 ⊗ₜ u i + ε ⊗ₜ v i`
in `DualNumber K ⊗[K] L`. -/
theorem bracket_one_add_eps_tmul [FilippovAlgebra K n L] (u v : Fin n → L) :
    FilippovAlgebra.bracket (DualNumber K)
        (fun i ↦ (1 : DualNumber K) ⊗ₜ[K] u i + DualNumber.eps ⊗ₜ[K] v i) =
      (1 : DualNumber K) ⊗ₜ[K] FilippovAlgebra.bracket K u +
        DualNumber.eps ⊗ₜ[K]
          ∑ i : Fin n, FilippovAlgebra.bracket K (Function.update u i (v i)) := by
  have h := multilinear_one_add_sqZero_tmul DualNumber.eps_mul_eps
    (FilippovAlgebra.bracket (DualNumber K) (n := n)
      (L := DualNumber K ⊗[K] L)).toMultilinearMap u v
  simp only [AlternatingMap.coe_multilinearMap] at h
  rw [h, FilippovAlgebra.bracket_one_tmul]; congr 1
  have hupd (i : Fin n) :
      Function.update (fun j ↦ (1 : DualNumber K) ⊗ₜ[K] u j) i ((1 : DualNumber K) ⊗ₜ[K] v i) =
        fun j ↦ (1 : DualNumber K) ⊗ₜ[K] Function.update u i (v i) j := by
    ext j; rcases eq_or_ne j i with rfl | hji <;> simp [*]
  simp_rw [hupd, FilippovAlgebra.bracket_one_tmul, ← TensorProduct.tmul_sum,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Coordinate formula for the `DualNumber K`-extended Filippov bracket under
`dualTensorEquiv K`. -/
@[simp]
theorem dualTensorEquiv_bracket [FilippovAlgebra K n L] (z : Fin n → DualNumber K ⊗[K] L) :
    dualTensorEquiv K (FilippovAlgebra.bracket (DualNumber K) z) =
      (FilippovAlgebra.bracket K (fun i ↦ (dualTensorEquiv K (z i)).1),
        ∑ i : Fin n, FilippovAlgebra.bracket K
          (Function.update (fun j ↦ (dualTensorEquiv K (z j)).1) i
            (dualTensorEquiv K (z i)).2)) := by
  have hz : z = fun i ↦ (1 : DualNumber K) ⊗ₜ[K] (dualTensorEquiv K (z i)).1 +
      DualNumber.eps ⊗ₜ[K] (dualTensorEquiv K (z i)).2 := by
    ext i; exact ((dualTensorEquiv K).symm_apply_apply (z i)).symm
  conv_lhs => rw [hz]
  rw [bracket_one_add_eps_tmul, map_add, dualTensorEquiv_one_tmul, dualTensorEquiv_eps_tmul]; simp

/-- `dualTensorQuotSqLinearEquiv K` intertwines the scalar-extended `n`-ary Filippov brackets on
`DualNumber K ⊗[K] L` and `(Polynomial K ⧸ Ideal.span {Polynomial.X ^ 2}) ⊗[K] L`. -/
theorem dualTensorQuotSqLinearEquiv_bracket [FilippovAlgebra K n L]
    (z : Fin n → DualNumber K ⊗[K] L) :
    dualTensorQuotSqLinearEquiv K (FilippovAlgebra.bracket (DualNumber K) z) =
      FilippovAlgebra.bracket (Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ 2})
        (dualTensorQuotSqLinearEquiv K ∘ z) := by
  let S := Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ 2}
  let e : DualNumber K ≃ₐ[K] S := dualNumberEquivQuotSq K
  let E : (DualNumber K ⊗[K] L) ≃ₗ[K] (S ⊗[K] L) := dualTensorQuotSqLinearEquiv K
  have h1 : ∀ w, E ((1 : DualNumber K) ⊗ₜ[K] w) = (1 : S) ⊗ₜ[K] w := fun w ↦ by
    change e 1 ⊗ₜ[K] w = (1 : S) ⊗ₜ[K] w; rw [map_one]
  have heps : ∀ w, E ((DualNumber.eps : DualNumber K) ⊗ₜ[K] w) = e DualNumber.eps ⊗ₜ[K] w :=
    fun _ ↦ rfl
  have hz : z = fun i ↦ (1 : DualNumber K) ⊗ₜ[K] (dualTensorEquiv K (z i)).1 +
      DualNumber.eps ⊗ₜ[K] (dualTensorEquiv K (z i)).2 := by
    ext i; exact ((dualTensorEquiv K).symm_apply_apply (z i)).symm
  let u := fun i ↦ (dualTensorEquiv K (z i)).1
  let v := fun i ↦ (dualTensorEquiv K (z i)).2
  have hEz : E ∘ z = fun i ↦ (1 : S) ⊗ₜ[K] u i + e DualNumber.eps ⊗ₜ[K] v i := by
    ext i; simp only [Function.comp_apply]; rw [congrFun hz i, map_add, h1, heps]
  have he2 : e DualNumber.eps * e DualNumber.eps = 0 := by
    rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  conv_lhs => rw [hz]
  rw [bracket_one_add_eps_tmul, map_add, h1, heps, hEz]
  have hS := multilinear_one_add_sqZero_tmul he2
    (FilippovAlgebra.bracket S (n := n) (L := S ⊗[K] L)).toMultilinearMap u v
  simp only [AlternatingMap.coe_multilinearMap] at hS
  rw [hS, FilippovAlgebra.bracket_one_tmul]; congr 1
  have hupd (i : Fin n) :
      Function.update (fun j ↦ (1 : S) ⊗ₜ[K] u j) i ((1 : S) ⊗ₜ[K] v i) =
        fun j ↦ (1 : S) ⊗ₜ[K] Function.update u i (v i) j := by
    ext j; rcases eq_or_ne j i with rfl | hji <;> simp [*]
  simp_rw [hupd, FilippovAlgebra.bracket_one_tmul, ← TensorProduct.tmul_sum,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]; rfl

end BracketExpansion
end DualNumbersAndTensor

/-! ### 2. Infinitesimal Deformations and `1`-Cocycle Characterization (``) -/

section InfinitesimalDeformations
variable {K : Type*} {n : ℕ} {L : Type*} [CommRing K] [AddCommGroup L] [Module K L]

/-- First-order deformed `DualNumber K`-linear operator `R_t := R + ε • R₁` on
`DualNumber K ⊗[K] L` associated to `R, R₁ : L →ₗ[K] L`. -/
noncomputable def deformedOperator (R R₁ : L →ₗ[K] L) :
    (DualNumber K ⊗[K] L) →ₗ[DualNumber K] (DualNumber K ⊗[K] L) :=
  R.baseChange (DualNumber K) + (DualNumber.eps : DualNumber K) • R₁.baseChange (DualNumber K)

/-- Definitional unfolding of `deformedOperator`. -/
theorem deformedOperator_def (R R₁ : L →ₗ[K] L) :
    deformedOperator R R₁ =
      R.baseChange (DualNumber K) +
        (DualNumber.eps : DualNumber K) • R₁.baseChange (DualNumber K) := by rfl

@[simp, grind =]
theorem deformedOperator_one_tmul (R R₁ : L →ₗ[K] L) (x : L) :
    deformedOperator R R₁ ((1 : DualNumber K) ⊗ₜ[K] x) =
      (1 : DualNumber K) ⊗ₜ[K] R x + DualNumber.eps ⊗ₜ[K] R₁ x := by
  simp [deformedOperator, TensorProduct.smul_tmul']

@[simp, grind =]
theorem deformedOperator_eps_tmul (R R₁ : L →ₗ[K] L) (x : L) :
    deformedOperator R R₁ ((DualNumber.eps : DualNumber K) ⊗ₜ[K] x) =
      DualNumber.eps ⊗ₜ[K] R x := by
  simp [deformedOperator, TensorProduct.smul_tmul', DualNumber.eps_mul_eps]

@[simp, grind =]
theorem dualTensorEquiv_deformedOperator (R R₁ : L →ₗ[K] L) (w : DualNumber K ⊗[K] L) :
    dualTensorEquiv K (deformedOperator R R₁ w) =
      (R (dualTensorEquiv K w).1, R (dualTensorEquiv K w).2 + R₁ (dualTensorEquiv K w).1) := by
  conv_lhs => rw [← (dualTensorEquiv K).symm_apply_apply w, dualTensorEquiv_symm_apply]
  rw [map_add, deformedOperator_one_tmul, deformedOperator_eps_tmul, map_add, map_add,
    dualTensorEquiv_one_tmul, dualTensorEquiv_eps_tmul]
  ext
  · simp
  · simp [add_comm]

@[simp]
theorem deformedOperator_zero (R : L →ₗ[K] L) :
    deformedOperator R 0 = R.baseChange (DualNumber K) := by
  apply LinearMap.restrictScalars_injective K
  apply TensorProduct.ext'
  intro s x; simp [deformedOperator]

section FilippovStructure
variable [FilippovAlgebra K n L]

/-- A `K`-linear endomorphism `R₁ : L →ₗ[K] L` generates an infinitesimal deformation of a
Reynolds operator `R : ReynoldsOperator K n L` if `R_t = R + ε • R₁` is a Reynolds operator on the
scalar-extended `n`-Lie algebra `DualNumber K ⊗[K] L`. -/
def GeneratesInfinitesimalDeformation (R : ReynoldsOperator K n L) (R₁ : L →ₗ[K] L) : Prop :=
  IsReynoldsOperator (DualNumber K) n (deformedOperator R.toLinearMap R₁)

/-- Definitional unfolding of `GeneratesInfinitesimalDeformation`. -/
theorem generatesInfinitesimalDeformation_def (R : ReynoldsOperator K n L) (R₁ : L →ₗ[K] L) :
    GeneratesInfinitesimalDeformation R R₁ =
      IsReynoldsOperator (DualNumber K) n (deformedOperator R.toLinearMap R₁) := by rfl

/-- Logical equivalence unfolding `GeneratesInfinitesimalDeformation` to `IsReynoldsOperator`. -/
@[grind =]
theorem generatesInfinitesimalDeformation_iff {R : ReynoldsOperator K n L} {R₁ : L →ₗ[K] L} :
    GeneratesInfinitesimalDeformation R R₁ ↔
      IsReynoldsOperator (DualNumber K) n (deformedOperator R.toLinearMap R₁) := by rfl

/-- Exact bracket characterization (``) of
`GeneratesInfinitesimalDeformation`: `R + ε • R₁` is a Reynolds operator on
`DualNumber K ⊗[K] L` if and only if `R₁` satisfies the linearized Reynolds identity on `L`. -/
theorem generatesInfinitesimalDeformation_iff_bracket_eq (R : ReynoldsOperator K n L)
    (R₁ : L →ₗ[K] L) :
    GeneratesInfinitesimalDeformation R R₁ ↔
      ∀ x : Fin n → L,
        ∑ i : Fin n, FilippovAlgebra.bracket K (Function.update (R ∘ x) i (R₁ (x i))) =
          ∑ i : Fin n, R₁ (FilippovAlgebra.bracket K (Function.update (R ∘ x) i (x i))) -
            R₁ (FilippovAlgebra.bracket K (R ∘ x)) -
            ∑ i : Fin n, R (FilippovAlgebra.bracket K (Function.update (R ∘ x) i (R₁ (x i)))) +
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
              R (FilippovAlgebra.bracket K
                (Function.update (Function.update (R ∘ x) i (x i)) j (R₁ (x j)))) := by
  let Rt : (DualNumber K ⊗[K] L) →ₗ[DualNumber K] (DualNumber K ⊗[K] L) :=
    deformedOperator R.toLinearMap R₁
  let B_S := FilippovAlgebra.bracket (DualNumber K) (n := n) (L := DualNumber K ⊗[K] L)
  let B := FilippovAlgebra.bracket K (n := n) (L := L)
  let M_lhs : (Fin n → DualNumber K ⊗[K] L) →ₘₗ[DualNumber K] (DualNumber K ⊗[K] L) :=
    (B_S.compLinearMap Rt).toMultilinearMap
  let M_rhs : (Fin n → DualNumber K ⊗[K] L) →ₘₗ[DualNumber K] (DualNumber K ⊗[K] L) :=
    (∑ i : Fin n, Rt.compMultilinearMap (B_S.toMultilinearMap.compLinearMap
        (fun r : Fin n ↦ if r = i then LinearMap.id else Rt))) -
      (Rt.compAlternatingMap (B_S.compLinearMap Rt)).toMultilinearMap
  have hMrhs (w : Fin n → DualNumber K ⊗[K] L) :
      M_rhs w =
        (∑ i : Fin n, Rt (FilippovAlgebra.bracket (DualNumber K)
          (Function.update (Rt ∘ w) i (w i)))) -
          Rt (FilippovAlgebra.bracket (DualNumber K) (Rt ∘ w)) := by
    simp only [M_rhs, sub_apply, sum_apply,
      LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
      AlternatingMap.coe_multilinearMap, LinearMap.compAlternatingMap_apply,
      AlternatingMap.compLinearMap_apply, B_S]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2; ext r; rcases eq_or_ne r i with rfl | hri <;> simp [*]
  have hM_eq : IsReynoldsOperator (DualNumber K) n Rt ↔ M_lhs = M_rhs := by
    rw [isReynoldsOperator_iff_update]
    exact ⟨fun h ↦ MultilinearMap.ext fun w ↦ by
        change FilippovAlgebra.bracket (DualNumber K) (Rt ∘ w) = M_rhs w
        rw [hMrhs w, ← h w],
      fun h w ↦ by
        have hw := DFunLike.congr_fun h w
        change FilippovAlgebra.bracket (DualNumber K) (Rt ∘ w) = M_rhs w at hw
        rw [hMrhs w] at hw; exact hw⟩
  have hRed : (M_lhs = M_rhs) ↔
      ∀ x : Fin n → L, M_lhs (fun i ↦ (1 : DualNumber K) ⊗ₜ[K] x i) =
        M_rhs (fun i ↦ (1 : DualNumber K) ⊗ₜ[K] x i) :=
    ⟨fun h x ↦ DFunLike.congr_fun h _, multilinearMap_ext_one_tmul⟩
  rw [generatesInfinitesimalDeformation_iff, hM_eq, hRed]
  refine forall_congr' fun x ↦ ?_
  rw [eq_iff_dualTensorEquiv]
  let z : Fin n → DualNumber K ⊗[K] L := fun i ↦ (1 : DualNumber K) ⊗ₜ[K] x i
  have hRt_fst : (fun j ↦ (dualTensorEquiv K (Rt (z j))).1) = R ∘ x := by
    ext j; simp [Rt, z]
  have hRt_snd (j : Fin n) : (dualTensorEquiv K (Rt (z j))).2 = R₁ (x j) := by
    simp [Rt, z]
  have hL : dualTensorEquiv K (M_lhs z) =
      (B (R ∘ x), ∑ i : Fin n, B (Function.update (R ∘ x) i (R₁ (x i)))) := by
    change dualTensorEquiv K (FilippovAlgebra.bracket (DualNumber K) (Rt ∘ z)) = _
    rw [dualTensorEquiv_bracket]
    simp only [Function.comp_apply]
    simp_rw [hRt_fst, hRt_snd]
    rfl
  have hR_term (i : Fin n) :
      dualTensorEquiv K (Rt (FilippovAlgebra.bracket (DualNumber K)
        (Function.update (Rt ∘ z) i (z i)))) =
      (R (B (Function.update (R ∘ x) i (x i))),
        (∑ j ∈ Finset.univ.erase i,
          R (B (Function.update (Function.update (R ∘ x) i (x i)) j (R₁ (x j))))) +
          R₁ (B (Function.update (R ∘ x) i (x i)))) := by
    rw [dualTensorEquiv_deformedOperator, dualTensorEquiv_bracket]
    have hfst : (fun r : Fin n ↦
        (dualTensorEquiv K (Function.update (Rt ∘ z) i (z i) r)).1) =
        Function.update (R ∘ x) i (x i) := by
      ext r; rcases eq_or_ne r i with rfl | hri <;> simp [Rt, z, *]
    have hsnd (r : Fin n) :
        (dualTensorEquiv K (Function.update (Rt ∘ z) i (z i) r)).2 =
        Function.update (R₁ ∘ x) i 0 r := by
      rcases eq_or_ne r i with rfl | hri <;> simp [Rt, z, *]
    simp_rw [hfst, hsnd]
    dsimp only [B]
    rw [R.toLinearMap_apply, R.toLinearMap_apply]
    refine Prod.ext rfl (congrArg (· + _) ?_)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    have hzero : FilippovAlgebra.bracket K
        (Function.update (Function.update (R ∘ x) i (x i)) i 0) = 0 :=
      (FilippovAlgebra.bracket K).map_update_zero _ i
    rw [hzero, zero_add, map_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]; rfl
  have hR_last : dualTensorEquiv K (Rt (FilippovAlgebra.bracket (DualNumber K) (Rt ∘ z))) =
      (R (B (R ∘ x)),
        (∑ i : Fin n, R (B (Function.update (R ∘ x) i (R₁ (x i))))) + R₁ (B (R ∘ x))) := by
    rw [dualTensorEquiv_deformedOperator]
    change (R (dualTensorEquiv K (M_lhs z)).1,
      R (dualTensorEquiv K (M_lhs z)).2 + R₁ (dualTensorEquiv K (M_lhs z)).1) = _
    rw [hL, map_sum]
  have hR_all : dualTensorEquiv K (M_rhs z) =
      ((∑ i : Fin n, R (B (Function.update (R ∘ x) i (x i)))) - R (B (R ∘ x)),
        (∑ i : Fin n, R₁ (B (Function.update (R ∘ x) i (x i)))) - R₁ (B (R ∘ x)) -
          (∑ i : Fin n, R (B (Function.update (R ∘ x) i (R₁ (x i))))) +
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            R (B (Function.update (Function.update (R ∘ x) i (x i)) j (R₁ (x j))))) := by
    rw [hMrhs z, map_sub, map_sum]
    simp_rw [hR_term, hR_last]
    ext
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Finset.sum_add_distrib]; abel
  rw [hL, hR_all, Prod.mk.injEq]
  have hf1 : B (R ∘ x) = (∑ i : Fin n, R (B (Function.update (R ∘ x) i (x i)))) - R (B (R ∘ x)) :=
    R.bracket_comp_eq_update x
  exact and_iff_right hf1

/-- Zero endomorphism generates the constant deformation `R + ε • 0 = R` of `R`. -/
@[simp]
theorem generatesInfinitesimalDeformation_zero (R : ReynoldsOperator K n L) :
    GeneratesInfinitesimalDeformation R 0 := by
  rw [generatesInfinitesimalDeformation_iff_bracket_eq]
  intro x
  simp

/-- For `1 ≤ n`, a linear map `R₁ : L →ₗ[K] L` generates an infinitesimal deformation of `R` if
and only if `R₁` is a `1`-cocycle in `reynoldsCocycles R 1` (`d_R R₁ = 0`). -/
theorem generatesInfinitesimalDeformation_iff_mem_cocycles (hn : 1 ≤ n)
    (R : ReynoldsOperator K n L) (R₁ : L →ₗ[K] L) :
    GeneratesInfinitesimalDeformation R R₁ ↔
      (reynoldsCochainOneEquiv R).symm R₁ ∈ reynoldsCocycles R 1 := by
  rw [generatesInfinitesimalDeformation_iff_bracket_eq, reynoldsCocycles_succ,
    one_cocycle_reynolds_iff_update hn R R₁]

/-- Every coboundary `reynoldsZeroDifferential R X` (`δ_R X`) generates an infinitesimal
deformation of `R` at every arity `n : ℕ`. -/
theorem generatesInfinitesimalDeformation_reynoldsZeroDifferential
    (R : ReynoldsOperator K n L) (X : ⋀[K]^(n - 1) L) :
    GeneratesInfinitesimalDeformation R (reynoldsZeroDifferential R X) := by
  rw [generatesInfinitesimalDeformation_iff_bracket_eq, reynoldsZeroDifferential_def]
  exact fun x ↦
    derivation_reynolds_cocycle_eq R (FilippovAlgebra.isDerivation_adExterior K n L X) x

end FilippovStructure
end InfinitesimalDeformations

/-! ### 3. Equivalence, Triviality, and Theorem 2.16 -/

section EquivalenceAndCohomology
variable {K : Type*} {n : ℕ} {L : Type*} [CommRing K] [AddCommGroup L] [Module K L]
  [FilippovAlgebra K n L]

/-- Bracket-composition operator `[X, f] : L →ₗ[K] L` sending `x ↦ [X, f x]`
(`adExterior X (f x)`), matching `[𝔛, R](x) = [𝔛, R x]` in Definition 2.15. -/
noncomputable def adCompLinearMap (X : ⋀[K]^(n - 1) L) (f : L →ₗ[K] L) : L →ₗ[K] L :=
  (FilippovAlgebra.adExterior K n L X).comp f

@[simp, grind =]
theorem adCompLinearMap_apply (X : ⋀[K]^(n - 1) L) (f : L →ₗ[K] L) (x : L) :
    adCompLinearMap X f x = FilippovAlgebra.adExterior K n L X (f x) := by rfl

/-- Infinitesimal `n`-Lie algebra automorphism `φ_X := id + ε • ad_X` of `DualNumber K ⊗[K] L`
associated to `X : ⋀[K]^(n - 1) L`. -/
noncomputable def infinitesimalAlgHom (X : ⋀[K]^(n - 1) L) :
    FilippovHom (DualNumber K) n (DualNumber K ⊗[K] L) (DualNumber K ⊗[K] L) where
  toLinearMap := deformedOperator LinearMap.id (FilippovAlgebra.adExterior K n L X)
  map_bracket' z := by
    let S := DualNumber K
    let D := FilippovAlgebra.adExterior K n L X
    let φ := deformedOperator (LinearMap.id : L →ₗ[K] L) D
    let B_S := FilippovAlgebra.bracket S (n := n) (L := S ⊗[K] L)
    have hM : (φ.compAlternatingMap B_S).toMultilinearMap =
        (B_S.compLinearMap φ).toMultilinearMap := by
      refine multilinearMap_ext_one_tmul fun x ↦ ?_
      simp only [AlternatingMap.coe_multilinearMap, LinearMap.compAlternatingMap_apply,
        AlternatingMap.compLinearMap_apply, B_S, φ]
      have hcomp : (fun i ↦ deformedOperator LinearMap.id D ((1 : S) ⊗ₜ[K] x i)) =
          fun i ↦ (1 : S) ⊗ₜ[K] x i + DualNumber.eps ⊗ₜ[K] D (x i) := by
        ext i; simp
      rw [FilippovAlgebra.bracket_one_tmul, deformedOperator_one_tmul, LinearMap.id_apply]
      change _ = FilippovAlgebra.bracket S
        (fun i ↦ deformedOperator LinearMap.id D ((1 : S) ⊗ₜ[K] x i))
      rw [hcomp, bracket_one_add_eps_tmul,
        (FilippovAlgebra.isDerivation_adExterior K n L X) x]
    exact DFunLike.congr_fun hM z

@[simp, grind =]
theorem dualTensorEquiv_infinitesimalAlgHom (X : ⋀[K]^(n - 1) L) (w : DualNumber K ⊗[K] L) :
    dualTensorEquiv K (infinitesimalAlgHom X w) =
      ((dualTensorEquiv K w).1,
        (dualTensorEquiv K w).2 +
          FilippovAlgebra.adExterior K n L X (dualTensorEquiv K w).1) := by
  exact dualTensorEquiv_deformedOperator LinearMap.id (FilippovAlgebra.adExterior K n L X) w

/-- Accompanying `DualNumber K`-linear map `ψ_{X, f} := id + ε • (ad_X - [X, f])` on
`DualNumber K ⊗[K] L` from Definition 2.15. -/
noncomputable def infinitesimalLinearMap (X : ⋀[K]^(n - 1) L) (f : L →ₗ[K] L) :
    (DualNumber K ⊗[K] L) →ₗ[DualNumber K] (DualNumber K ⊗[K] L) :=
  deformedOperator LinearMap.id (FilippovAlgebra.adExterior K n L X - adCompLinearMap X f)

@[simp, grind =]
theorem dualTensorEquiv_infinitesimalLinearMap (X : ⋀[K]^(n - 1) L) (f : L →ₗ[K] L)
    (w : DualNumber K ⊗[K] L) :
    dualTensorEquiv K (infinitesimalLinearMap X f w) =
      ((dualTensorEquiv K w).1,
        (dualTensorEquiv K w).2 +
          (FilippovAlgebra.adExterior K n L X (dualTensorEquiv K w).1 -
            FilippovAlgebra.adExterior K n L X (f (dualTensorEquiv K w).1))) := by
  exact dualTensorEquiv_deformedOperator LinearMap.id
    (FilippovAlgebra.adExterior K n L X - adCompLinearMap X f) w

/-- Two linear maps `R₁, R₂ : L →ₗ[K] L` define equivalent infinitesimal deformations
`R + ε • R₁` and `R + ε • R₂` of `R : ReynoldsOperator K n L` if there exists `X : ⋀[K]^(n - 1) L`
such that `(infinitesimalAlgHom X, infinitesimalLinearMap X R.toLinearMap)` is a homomorphism of
Reynolds operators from `R + ε • R₁` to `R + ε • R₂` (Definition 2.15). -/
def InfinitesimalDeformationEquiv (R : ReynoldsOperator K n L) (R₁ R₂ : L →ₗ[K] L) : Prop :=
  ∃ X : ⋀[K]^(n - 1) L,
    IsReynoldsHom (DualNumber K) n
      (deformedOperator R.toLinearMap R₁) (deformedOperator R.toLinearMap R₂)
      (infinitesimalAlgHom X) (infinitesimalLinearMap X R.toLinearMap)

/-- Definitional unfolding of `InfinitesimalDeformationEquiv`. -/
theorem infinitesimalDeformationEquiv_def (R : ReynoldsOperator K n L) (R₁ R₂ : L →ₗ[K] L) :
    InfinitesimalDeformationEquiv R R₁ R₂ =
      ∃ X : ⋀[K]^(n - 1) L,
        IsReynoldsHom (DualNumber K) n
          (deformedOperator R.toLinearMap R₁) (deformedOperator R.toLinearMap R₂)
          (infinitesimalAlgHom X) (infinitesimalLinearMap X R.toLinearMap) := by rfl

/-- An infinitesimal deformation `R + ε • R₁` of `R` is trivial if it is equivalent to the
undeformed operator `R = R + ε • 0` (Definition 2.15). -/
def IsTrivialInfinitesimalDeformation (R : ReynoldsOperator K n L) (R₁ : L →ₗ[K] L) : Prop :=
  InfinitesimalDeformationEquiv R R₁ 0

/-- Definitional unfolding of `IsTrivialInfinitesimalDeformation`. -/
theorem isTrivialInfinitesimalDeformation_def (R : ReynoldsOperator K n L) (R₁ : L →ₗ[K] L) :
    IsTrivialInfinitesimalDeformation R R₁ = InfinitesimalDeformationEquiv R R₁ 0 := by rfl

@[simp, grind =]
theorem isTrivialInfinitesimalDeformation_iff {R : ReynoldsOperator K n L} {R₁ : L →ₗ[K] L} :
    IsTrivialInfinitesimalDeformation R R₁ ↔ InfinitesimalDeformationEquiv R R₁ 0 := by rfl

/-- Exact coboundary equation for `(infinitesimalAlgHom X, infinitesimalLinearMap X R)` to be a
homomorphism from `R + ε • R₁` to `R + ε • R₂`: it holds if and only if
`R₁ = R₂ + reynoldsZeroDifferential R X` (`R₁ x = R₂ x + R [X, x] - [X, R x] - R [X, R x]`). -/
theorem isReynoldsHom_infinitesimal_iff (R : ReynoldsOperator K n L) (R₁ R₂ : L →ₗ[K] L)
    (X : ⋀[K]^(n - 1) L) :
    IsReynoldsHom (DualNumber K) n
      (deformedOperator R.toLinearMap R₁) (deformedOperator R.toLinearMap R₂)
      (infinitesimalAlgHom X) (infinitesimalLinearMap X R.toLinearMap) ↔
      R₁ = R₂ + reynoldsZeroDifferential R X := by
  rw [isReynoldsHom_iff]
  have hlin :
      ((infinitesimalAlgHom X).toLinearMap ∘ₗ deformedOperator R.toLinearMap R₁ =
        deformedOperator R.toLinearMap R₂ ∘ₗ infinitesimalLinearMap X R.toLinearMap) ↔
      ∀ x : L,
        infinitesimalAlgHom X (deformedOperator R.toLinearMap R₁ ((1 : DualNumber K) ⊗ₜ[K] x)) =
          deformedOperator R.toLinearMap R₂
            (infinitesimalLinearMap X R.toLinearMap ((1 : DualNumber K) ⊗ₜ[K] x)) := by
    constructor
    · intro h x; exact congr($h ((1 : DualNumber K) ⊗ₜ[K] x))
    · intro h
      apply LinearMap.restrictScalars_injective K
      apply TensorProduct.ext'
      intro s x
      have hs : s ⊗ₜ[K] x = s • ((1 : DualNumber K) ⊗ₜ[K] x) := by simp [TensorProduct.smul_tmul']
      change infinitesimalAlgHom X (deformedOperator R.toLinearMap R₁ (s ⊗ₜ[K] x)) =
        deformedOperator R.toLinearMap R₂ (infinitesimalLinearMap X R.toLinearMap (s ⊗ₜ[K] x))
      rw [hs, map_smul, map_smul, map_smul, map_smul]
      congr 1; exact h x
  rw [hlin, LinearMap.ext_iff]
  refine forall_congr' fun x ↦ ?_
  rw [eq_iff_dualTensorEquiv, dualTensorEquiv_infinitesimalAlgHom,
    dualTensorEquiv_deformedOperator, dualTensorEquiv_deformedOperator,
    dualTensorEquiv_infinitesimalLinearMap, dualTensorEquiv_one_tmul, Prod.mk.injEq,
    and_iff_right rfl]
  simp only [LinearMap.add_apply, reynoldsZeroDifferential_apply, R.toLinearMap_apply, zero_add,
    map_sub, map_zero]
  constructor <;> intro h <;> rw [← sub_eq_zero] at h ⊢ <;>
    convert h using 1 <;> abel

/-- Pointwise formula version of `isReynoldsHom_infinitesimal_iff` matching the proof of
Theorem 2.16. -/
theorem isReynoldsHom_infinitesimal_iff_apply (R : ReynoldsOperator K n L) (R₁ R₂ : L →ₗ[K] L)
    (X : ⋀[K]^(n - 1) L) :
    IsReynoldsHom (DualNumber K) n
      (deformedOperator R.toLinearMap R₁) (deformedOperator R.toLinearMap R₂)
      (infinitesimalAlgHom X) (infinitesimalLinearMap X R.toLinearMap) ↔
      ∀ x : L, R₁ x = R₂ x + R (FilippovAlgebra.adExterior K n L X x) -
        FilippovAlgebra.adExterior K n L X (R x) -
        R (FilippovAlgebra.adExterior K n L X (R x)) := by
  rw [isReynoldsHom_infinitesimal_iff, LinearMap.ext_iff]
  refine forall_congr' fun x ↦ ?_
  simp only [LinearMap.add_apply, reynoldsZeroDifferential_apply]
  constructor <;> intro h <;> rw [← sub_eq_zero] at h ⊢ <;> convert h using 1 <;> abel

/-- `InfinitesimalDeformationEquiv R R₁ R₂` holds if and only if `R₁` and `R₂` differ by a
degree-`0` coboundary `reynoldsZeroDifferential R X`. -/
theorem infinitesimalDeformationEquiv_iff (R : ReynoldsOperator K n L) (R₁ R₂ : L →ₗ[K] L) :
    InfinitesimalDeformationEquiv R R₁ R₂ ↔
      ∃ X : ⋀[K]^(n - 1) L, R₁ = R₂ + reynoldsZeroDifferential R X :=
  exists_congr fun X ↦ isReynoldsHom_infinitesimal_iff R R₁ R₂ X

/-- `IsTrivialInfinitesimalDeformation R R₁` holds if and only if
`R₁ = reynoldsZeroDifferential R X` for some `X : ⋀[K]^(n - 1) L`. -/
theorem isTrivialInfinitesimalDeformation_iff_exists_eq (R : ReynoldsOperator K n L)
    (R₁ : L →ₗ[K] L) :
    IsTrivialInfinitesimalDeformation R R₁ ↔
      ∃ X : ⋀[K]^(n - 1) L, R₁ = reynoldsZeroDifferential R X := by
  rw [isTrivialInfinitesimalDeformation_iff, infinitesimalDeformationEquiv_iff]
  simp only [zero_add]

/-- Reflexivity of `InfinitesimalDeformationEquiv R`. -/
@[refl]
theorem InfinitesimalDeformationEquiv.refl (R : ReynoldsOperator K n L) (R₁ : L →ₗ[K] L) :
    InfinitesimalDeformationEquiv R R₁ R₁ := by
  rw [infinitesimalDeformationEquiv_iff]
  exact ⟨0, by simp⟩

/-- Symmetry of `InfinitesimalDeformationEquiv R`. -/
@[symm]
theorem InfinitesimalDeformationEquiv.symm {R : ReynoldsOperator K n L} {R₁ R₂ : L →ₗ[K] L}
    (h : InfinitesimalDeformationEquiv R R₁ R₂) :
    InfinitesimalDeformationEquiv R R₂ R₁ := by
  rw [infinitesimalDeformationEquiv_iff] at h ⊢
  rcases h with ⟨X, rfl⟩
  exact ⟨-X, by rw [map_neg]; abel⟩

/-- Transitivity of `InfinitesimalDeformationEquiv R`. -/
@[trans]
theorem InfinitesimalDeformationEquiv.trans {R : ReynoldsOperator K n L} {R₁ R₂ R₃ : L →ₗ[K] L}
    (h₁₂ : InfinitesimalDeformationEquiv R R₁ R₂)
    (h₂₃ : InfinitesimalDeformationEquiv R R₂ R₃) :
    InfinitesimalDeformationEquiv R R₁ R₃ := by
  rw [infinitesimalDeformationEquiv_iff] at h₁₂ h₂₃ ⊢
  rcases h₁₂ with ⟨X, rfl⟩
  rcases h₂₃ with ⟨Y, rfl⟩
  exact ⟨Y + X, by rw [map_add, add_assoc]⟩

/-- Every coboundary `reynoldsZeroDifferential R X` generates a trivial infinitesimal deformation
of `R`. -/
theorem isTrivialInfinitesimalDeformation_reynoldsZeroDifferential (R : ReynoldsOperator K n L)
    (X : ⋀[K]^(n - 1) L) :
    IsTrivialInfinitesimalDeformation R (reynoldsZeroDifferential R X) :=
  (isTrivialInfinitesimalDeformation_iff_exists_eq R _).mpr ⟨X, rfl⟩

/-- **Theorem 2.16**: Equivalent infinitesimal deformations `R + ε • R₁` and `R + ε • R₂` of a
Reynolds operator `R` (`1 ≤ n`) determine the same cohomology class in
`ReynoldsCohomology R 1`. -/
theorem cohomologyClass_eq_of_infinitesimalDeformationEquiv (hn : 1 ≤ n)
    (R : ReynoldsOperator K n L) {R₁ R₂ : L →ₗ[K] L}
    (hR₁ : GeneratesInfinitesimalDeformation R R₁)
    (hR₂ : GeneratesInfinitesimalDeformation R R₂)
    (heq : InfinitesimalDeformationEquiv R R₁ R₂) :
    reynoldsCohomologyClass R 1
        ⟨(reynoldsCochainOneEquiv R).symm R₁,
          (generatesInfinitesimalDeformation_iff_mem_cocycles hn R R₁).mp hR₁⟩ =
      reynoldsCohomologyClass R 1
        ⟨(reynoldsCochainOneEquiv R).symm R₂,
          (generatesInfinitesimalDeformation_iff_mem_cocycles hn R R₂).mp hR₂⟩ := by
  rw [reynoldsCohomologyClass_one_eq_iff]
  exact (infinitesimalDeformationEquiv_iff R R₁ R₂).mp heq

/-- Complete bidirectional characterization of equivalence of infinitesimal deformations
(`1 ≤ n`): `R + ε • R₁` and `R + ε • R₂` are equivalent if and only if `R₁` and `R₂` represent the
same cohomology class in `ReynoldsCohomology R 1`. -/
theorem infinitesimalDeformationEquiv_iff_cohomologyClass_eq (hn : 1 ≤ n)
    (R : ReynoldsOperator K n L) {R₁ R₂ : L →ₗ[K] L}
    (hR₁ : GeneratesInfinitesimalDeformation R R₁)
    (hR₂ : GeneratesInfinitesimalDeformation R R₂) :
    InfinitesimalDeformationEquiv R R₁ R₂ ↔
      reynoldsCohomologyClass R 1
          ⟨(reynoldsCochainOneEquiv R).symm R₁,
            (generatesInfinitesimalDeformation_iff_mem_cocycles hn R R₁).mp hR₁⟩ =
        reynoldsCohomologyClass R 1
          ⟨(reynoldsCochainOneEquiv R).symm R₂,
            (generatesInfinitesimalDeformation_iff_mem_cocycles hn R R₂).mp hR₂⟩ := by
  rw [reynoldsCohomologyClass_one_eq_iff, infinitesimalDeformationEquiv_iff]

/-- An infinitesimal deformation `R + ε • R₁` (`1 ≤ n`) is trivial if and only if its `1`-cocycle
class vanishes in `ReynoldsCohomology R 1`. -/
theorem isTrivialInfinitesimalDeformation_iff_cohomologyClass_eq_zero (hn : 1 ≤ n)
    (R : ReynoldsOperator K n L) {R₁ : L →ₗ[K] L}
    (hR₁ : GeneratesInfinitesimalDeformation R R₁) :
    IsTrivialInfinitesimalDeformation R R₁ ↔
      reynoldsCohomologyClass R 1
        ⟨(reynoldsCochainOneEquiv R).symm R₁,
          (generatesInfinitesimalDeformation_iff_mem_cocycles hn R R₁).mp hR₁⟩ = 0 := by
  have h0 : (reynoldsCochainOneEquiv R).symm 0 ∈ reynoldsCocycles R 1 := by
    rw [map_zero]; exact Submodule.zero_mem _
  have hz0 : (⟨(reynoldsCochainOneEquiv R).symm 0, h0⟩ : ↥(reynoldsCocycles R 1)) = 0 := by
    ext; exact map_zero _
  rw [isTrivialInfinitesimalDeformation_iff,
    infinitesimalDeformationEquiv_iff_cohomologyClass_eq hn R hR₁
      (generatesInfinitesimalDeformation_zero R),
    hz0, map_zero]

end EquivalenceAndCohomology

/-! ### 4. Concrete Non-Vacuity Witness on `DetFilippov ℝ 3` -/

section Det3NonVacuity

private theorem apply_eq_zero_of_cube_eq_neg {V : Type*} [AddCommGroup V]
    (R f : V →+ V) (hRf : ∀ x, R (f x) = f (R x) + R (f (R x)))
    (hcube : ∀ x, f (f (f x)) = -f x) {v : V} (hv : R v = -v) : f v = 0 := by
  have h1 : (2 : ℕ) • R (f v) = -f v := by
    have h := hRf v; rw [hv, map_neg, map_neg] at h
    rw [two_nsmul]; nth_rw 1 [h]; abel
  have h2 : (3 : ℕ) • R (f (f v)) = -f (f v) := by
    have hL : (2 : ℕ) • R (f (f v)) = (2 : ℕ) • f (R (f v)) + (2 : ℕ) • R (f (R (f v))) := by
      rw [← smul_add, ← hRf (f v)]
    have ha : (2 : ℕ) • f (R (f v)) = -f (f v) := by rw [← f.map_nsmul, h1, map_neg]
    have hb : (2 : ℕ) • R (f (R (f v))) = -R (f (f v)) := by
      rw [← R.map_nsmul, ← f.map_nsmul, h1, map_neg, map_neg]
    rw [ha, hb] at hL
    rw [succ_nsmul _ 2, hL]; abel
  have h3 : (4 : ℕ) • R (f (f (f v))) = -f (f (f v)) := by
    have hL : (3 : ℕ) • R (f (f (f v))) =
        (3 : ℕ) • f (R (f (f v))) + (3 : ℕ) • R (f (R (f (f v)))) := by
      rw [← smul_add, ← hRf (f (f v))]
    have ha : (3 : ℕ) • f (R (f (f v))) = -f (f (f v)) := by rw [← f.map_nsmul, h2, map_neg]
    have hb : (3 : ℕ) • R (f (R (f (f v)))) = -R (f (f (f v))) := by
      rw [← R.map_nsmul, ← f.map_nsmul, h2, map_neg, map_neg]
    rw [ha, hb] at hL
    rw [succ_nsmul _ 3, hL]; abel
  rw [hcube v, map_neg, smul_neg, neg_neg] at h3
  have h21 : (4 : ℕ) • R (f v) = -((2 : ℕ) • f v) := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, mul_nsmul, h1, smul_neg]
  have hfv : f v = (2 : ℕ) • f v := by
    have heq : -((4 : ℕ) • R (f v)) = f v := h3
    rw [h21, neg_neg] at heq; exact heq.symm
  rw [two_nsmul] at hfv
  calc f v = (f v + f v) - f v := by abel
    _ = f v - f v := by rw [← hfv]
    _ = 0 := sub_self _

private def det3BasisVec (i : Fin 4) : DetFilippov ℝ 3 :=
  DetFilippov.ofPi ℝ 3 (Pi.single i 1)

private def det3AdPair (i j : Fin 4) : DetFilippov ℝ 3 →ₗ[ℝ] DetFilippov ℝ 3 :=
  FilippovAlgebra.adAlternating ℝ 3 (DetFilippov ℝ 3) ![det3BasisVec i, det3BasisVec j]

private theorem toPi_det3AdPair_01 (x : DetFilippov ℝ 3) :
    DetFilippov.toPi ℝ 3 (det3AdPair 0 1 x) =
      ![0, 0, DetFilippov.toPi ℝ 3 x 3, -DetFilippov.toPi ℝ 3 x 2] := by
  rw [det3AdPair, FilippovAlgebra.adAlternating_apply (m := 2), DetFilippov.toPi_bracket]
  ext k
  fin_cases k <;>
    simp [det3BasisVec, FilippovAlgebra.detBracket_apply, Matrix.det_fin_three, Fin.succAbove]
  ring

private theorem toPi_det3AdPair_23 (x : DetFilippov ℝ 3) :
    DetFilippov.toPi ℝ 3 (det3AdPair 2 3 x) =
      ![DetFilippov.toPi ℝ 3 x 1, -DetFilippov.toPi ℝ 3 x 0, 0, 0] := by
  rw [det3AdPair, FilippovAlgebra.adAlternating_apply (m := 2), DetFilippov.toPi_bracket]
  ext k; fin_cases k <;>
    simp [det3BasisVec, FilippovAlgebra.detBracket_apply, Matrix.det_fin_three, Fin.succAbove]

private theorem toPi_det3AdPair_02 (x : DetFilippov ℝ 3) :
    DetFilippov.toPi ℝ 3 (det3AdPair 0 2 x) =
      ![0, -DetFilippov.toPi ℝ 3 x 3, 0, DetFilippov.toPi ℝ 3 x 1] := by
  rw [det3AdPair, FilippovAlgebra.adAlternating_apply (m := 2), DetFilippov.toPi_bracket]
  ext k
  fin_cases k <;>
    simp [det3BasisVec, FilippovAlgebra.detBracket_apply, Matrix.det_fin_three, Fin.succAbove]
  ring

private theorem toPi_det3AdPair_12 (x : DetFilippov ℝ 3) :
    DetFilippov.toPi ℝ 3 (det3AdPair 1 2 x) =
      ![DetFilippov.toPi ℝ 3 x 3, 0, 0, -DetFilippov.toPi ℝ 3 x 0] := by
  rw [det3AdPair, FilippovAlgebra.adAlternating_apply (m := 2), DetFilippov.toPi_bracket]
  ext k
  fin_cases k <;>
    simp [det3BasisVec, FilippovAlgebra.detBracket_apply, Matrix.det_fin_three, Fin.succAbove]
  ring

private theorem toPi_det3AdPair_13 (x : DetFilippov ℝ 3) :
    DetFilippov.toPi ℝ 3 (det3AdPair 1 3 x) =
      ![-DetFilippov.toPi ℝ 3 x 2, 0, DetFilippov.toPi ℝ 3 x 0, 0] := by
  rw [det3AdPair, FilippovAlgebra.adAlternating_apply (m := 2), DetFilippov.toPi_bracket]
  ext k; fin_cases k <;>
    simp [det3BasisVec, FilippovAlgebra.detBracket_apply, Matrix.det_fin_three, Fin.succAbove]

/-- Every non-zero Reynolds operator `R` on the 4-dimensional determinant `3`-Lie algebra
`DetFilippov ℝ 3` admits a pure `2`-wedge `ιMulti ℝ 2 ![e_i, e_j]` whose coboundary
`reynoldsZeroDifferential R X` is non-zero. -/
theorem exists_reynoldsZeroDifferential_ne_zero_of_ne_zero
    (R : ReynoldsOperator ℝ 3 (DetFilippov ℝ 3)) (hR : R.toLinearMap ≠ 0) :
    ∃ i j : Fin 4,
      reynoldsZeroDifferential R
        (exteriorPower.ιMulti ℝ 2
          ![DetFilippov.ofPi ℝ 3 (Pi.single i 1), DetFilippov.ofPi ℝ 3 (Pi.single j 1)]) ≠ 0 := by
  by_contra! hAll
  apply hR
  have hRD (i j : Fin 4) (x : DetFilippov ℝ 3) :
      R (det3AdPair i j x) = det3AdPair i j (R x) + R (det3AdPair i j (R x)) := by
    have hx := congr($(hAll i j) x)
    rw [reynoldsZeroDifferential_apply, LinearMap.zero_apply,
      FilippovAlgebra.adExterior_ιMulti (n := 3)] at hx
    change R (det3AdPair i j x) - det3AdPair i j (R x) - R (det3AdPair i j (R x)) = 0 at hx
    rw [← sub_eq_zero]
    convert hx using 1; abel
  have hcube01 (x : DetFilippov ℝ 3) :
      det3AdPair 0 1 (det3AdPair 0 1 (det3AdPair 0 1 x)) = -det3AdPair 0 1 x := by
    apply (DetFilippov.toPi ℝ 3).injective
    ext k; fin_cases k <;> simp [toPi_det3AdPair_01]
  have hcube23 (x : DetFilippov ℝ 3) :
      det3AdPair 2 3 (det3AdPair 2 3 (det3AdPair 2 3 x)) = -det3AdPair 2 3 x := by
    apply (DetFilippov.toPi ℝ 3).injective
    ext k; fin_cases k <;> simp [toPi_det3AdPair_23]
  have hInj {w : DetFilippov ℝ 3} (hw : w + R w = 0) : w = 0 := by
    have hRw : R w = -w := eq_neg_of_add_eq_zero_right hw
    have h01 : det3AdPair 0 1 w = 0 :=
      apply_eq_zero_of_cube_eq_neg R.toLinearMap.toAddMonoidHom (det3AdPair 0 1).toAddMonoidHom
        (hRD 0 1) hcube01 hRw
    have h23 : det3AdPair 2 3 w = 0 :=
      apply_eq_zero_of_cube_eq_neg R.toLinearMap.toAddMonoidHom (det3AdPair 2 3).toAddMonoidHom
        (hRD 2 3) hcube23 hRw
    apply (DetFilippov.toPi ℝ 3).injective
    ext k
    have hc01 := congrArg (DetFilippov.toPi ℝ 3) h01
    have hc23 := congrArg (DetFilippov.toPi ℝ 3) h23
    rw [toPi_det3AdPair_01, map_zero] at hc01
    rw [toPi_det3AdPair_23, map_zero] at hc23
    fin_cases k
    · exact neg_eq_zero.mp (congrFun hc23 1)
    · exact congrFun hc23 0
    · exact neg_eq_zero.mp (congrFun hc01 3)
    · exact congrFun hc01 2
  have hRe0 : R (det3BasisVec 0) =
      (DetFilippov.toPi ℝ 3 (R (det3BasisVec 0)) 0) • det3BasisVec 0 := by
    have hd01 : det3AdPair 0 1 (R (det3BasisVec 0)) = 0 := by
      apply hInj
      rw [← hRD 0 1 (det3BasisVec 0)]
      have hz : det3AdPair 0 1 (det3BasisVec 0) = 0 := by
        apply (DetFilippov.toPi ℝ 3).injective
        ext k; fin_cases k <;> simp [toPi_det3AdPair_01, det3BasisVec]
      rw [hz, map_zero]
    have hd02 : det3AdPair 0 2 (R (det3BasisVec 0)) = 0 := by
      apply hInj
      rw [← hRD 0 2 (det3BasisVec 0)]
      have hz : det3AdPair 0 2 (det3BasisVec 0) = 0 := by
        apply (DetFilippov.toPi ℝ 3).injective
        ext k; fin_cases k <;> simp [toPi_det3AdPair_02, det3BasisVec]
      rw [hz, map_zero]
    have hc01 := congrArg (DetFilippov.toPi ℝ 3) hd01
    have hc02 := congrArg (DetFilippov.toPi ℝ 3) hd02
    rw [toPi_det3AdPair_01, map_zero] at hc01
    rw [toPi_det3AdPair_02, map_zero] at hc02
    apply (DetFilippov.toPi ℝ 3).injective
    ext k; fin_cases k
    · simp [det3BasisVec]
    · simpa [det3BasisVec] using congrFun hc02 3
    · simpa [det3BasisVec] using neg_eq_zero.mp (congrFun hc01 3)
    · simpa [det3BasisVec] using congrFun hc01 2
  have hRe3 : R (det3BasisVec 3) =
      (DetFilippov.toPi ℝ 3 (R (det3BasisVec 3)) 3) • det3BasisVec 3 := by
    have hd23 : det3AdPair 2 3 (R (det3BasisVec 3)) = 0 := by
      apply hInj
      rw [← hRD 2 3 (det3BasisVec 3)]
      have hz : det3AdPair 2 3 (det3BasisVec 3) = 0 := by
        apply (DetFilippov.toPi ℝ 3).injective
        ext k; fin_cases k <;> simp [toPi_det3AdPair_23, det3BasisVec]
      rw [hz, map_zero]
    have hd13 : det3AdPair 1 3 (R (det3BasisVec 3)) = 0 := by
      apply hInj
      rw [← hRD 1 3 (det3BasisVec 3)]
      have hz : det3AdPair 1 3 (det3BasisVec 3) = 0 := by
        apply (DetFilippov.toPi ℝ 3).injective
        ext k; fin_cases k <;> simp [toPi_det3AdPair_13, det3BasisVec]
      rw [hz, map_zero]
    have hc23 := congrArg (DetFilippov.toPi ℝ 3) hd23
    have hc13 := congrArg (DetFilippov.toPi ℝ 3) hd13
    rw [toPi_det3AdPair_23, map_zero] at hc23
    rw [toPi_det3AdPair_13, map_zero] at hc13
    apply (DetFilippov.toPi ℝ 3).injective
    ext k; fin_cases k
    · simpa [det3BasisVec] using congrFun hc13 2
    · simpa [det3BasisVec] using congrFun hc23 0
    · simpa [det3BasisVec] using neg_eq_zero.mp (congrFun hc13 0)
    · simp [det3BasisVec]
  set c₀ := DetFilippov.toPi ℝ 3 (R (det3BasisVec 0)) 0
  set c₃ := DetFilippov.toPi ℝ 3 (R (det3BasisVec 3)) 3
  have hd12_0 : det3AdPair 1 2 (det3BasisVec 0) = -det3BasisVec 3 := by
    apply (DetFilippov.toPi ℝ 3).injective
    ext k; fin_cases k <;> simp [toPi_det3AdPair_12, det3BasisVec]
  have hd12_3 : det3AdPair 1 2 (det3BasisVec 3) = det3BasisVec 0 := by
    apply (DetFilippov.toPi ℝ 3).injective
    ext k; fin_cases k <;> simp [toPi_det3AdPair_12, det3BasisVec]
  have heq0 : c₀ = c₃ + c₃ * c₀ := by
    have h := congrArg (fun w ↦ DetFilippov.toPi ℝ 3 w 0) (hRD 1 2 (det3BasisVec 3))
    rw [hd12_3, hRe3, map_smul, hd12_3, map_smul, hRe0] at h
    simpa [det3BasisVec, mul_comm] using h
  have heq3 : -c₃ = -c₀ - c₀ * c₃ := by
    have hv := hRD 1 2 (det3BasisVec 0)
    rw [hd12_0, map_neg, hRe0, map_smul, hd12_0, smul_neg, map_neg, map_smul, hRe3] at hv
    have h := congrArg (fun w ↦ DetFilippov.toPi ℝ 3 w 3) hv
    simpa [det3BasisVec, sub_eq_add_neg] using h
  have hc0_zero : c₀ = 0 := by nlinarith
  have hc3_zero : c₃ = 0 := by linarith
  have h0_zero : R (det3BasisVec 0) = 0 := by rw [hRe0, hc0_zero, zero_smul]
  have h3_zero : R (det3BasisVec 3) = 0 := by rw [hRe3, hc3_zero, zero_smul]
  have h1_zero : R (det3BasisVec 1) = 0 := by
    have hd23_0 : det3AdPair 2 3 (det3BasisVec 0) = -det3BasisVec 1 := by
      apply (DetFilippov.toPi ℝ 3).injective
      ext k; fin_cases k <;> simp [toPi_det3AdPair_23, det3BasisVec]
    have h := hRD 2 3 (det3BasisVec 0)
    rw [hd23_0, map_neg, h0_zero, map_zero, map_zero, add_zero] at h
    exact neg_eq_zero.mp h
  have h2_zero : R (det3BasisVec 2) = 0 := by
    have hd13_0 : det3AdPair 1 3 (det3BasisVec 0) = det3BasisVec 2 := by
      apply (DetFilippov.toPi ℝ 3).injective
      ext k; fin_cases k <;> simp [toPi_det3AdPair_13, det3BasisVec]
    have h := hRD 1 3 (det3BasisVec 0)
    rw [hd13_0, h0_zero, map_zero, map_zero, add_zero] at h
    exact h
  ext v
  have hv : v = ∑ i : Fin 4, DetFilippov.toPi ℝ 3 v i • det3BasisVec i := by
    apply (DetFilippov.toPi ℝ 3).injective
    ext k; fin_cases k <;> simp [det3BasisVec, Fin.sum_univ_four]
  rw [hv, map_sum]
  simp only [LinearMap.zero_apply, R.toLinearMap_apply, map_smul]
  rw [Fin.sum_univ_four, h0_zero, h1_zero, h2_zero, h3_zero]
  simp

/-- Concrete intended-domain non-vacuity witness: on the non-abelian 4-dimensional `3`-Lie algebra
`DetFilippov ℝ 3`, the non-scalar Reynolds operator `det3ReynoldsOperator` admits a non-zero
linear map `R₁ = reynoldsZeroDifferential det3ReynoldsOperator X` that simultaneously generates a
genuine infinitesimal deformation of `det3ReynoldsOperator`, is a trivial infinitesimal
deformation, and has vanishing cohomology class in `ReynoldsCohomology det3ReynoldsOperator 1`. -/
theorem det3_exists_nontrivial_trivialDeformation :
    ∃ X : ⋀[ℝ]^2 (DetFilippov ℝ 3),
      let R₁ := reynoldsZeroDifferential det3ReynoldsOperator X
      R₁ ≠ 0 ∧
        GeneratesInfinitesimalDeformation det3ReynoldsOperator R₁ ∧
        IsTrivialInfinitesimalDeformation det3ReynoldsOperator R₁ := by
  have hne : det3ReynoldsOperator.toLinearMap ≠ 0 := by
    simpa using det3ReynoldsOperator_ne_smul_id 0
  rcases exists_reynoldsZeroDifferential_ne_zero_of_ne_zero det3ReynoldsOperator hne with
    ⟨i, j, hij⟩
  refine ⟨exteriorPower.ιMulti ℝ 2
      ![DetFilippov.ofPi ℝ 3 (Pi.single i 1), DetFilippov.ofPi ℝ 3 (Pi.single j 1)],
    hij,
    generatesInfinitesimalDeformation_reynoldsZeroDifferential det3ReynoldsOperator _,
    isTrivialInfinitesimalDeformation_reynoldsZeroDifferential det3ReynoldsOperator _⟩

end Det3NonVacuity

end Papers.arxiv_2108_04407
