module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander J. Sutherland, "G.N. Chebotarev's
   "On the Problem of Resolvents"", arXiv:2107.01006 (v2), https://arxiv.org/abs/2107.01006.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01006.Cones

import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Tangent Space $T_{n-4}$, Chebotarev's Plane, and Five-Coefficient Vanishing

This module formalizes Chebotarev's tangent-hyperplane reduction to $T_{n-4}$, the construction
of a projective $2$-plane (`finrank = 3` homogeneous subspace) inside $C_1 = C_2 = C_3 = 0$ for
$n \ge 19$ over a separable tower of degree at most $6$, and the resulting nonzero common zero of
$C_1, C_2, C_3, C_4, C_5$ for $n \ge 21$ over a separable tower of degree at most $20$, together
with counterexamples documenting the affine-vs-projective intersection discrepancies noted in the
Translator's Note.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `chebotarev_plane_of_ge_nineteen`: for any monic polynomial `f : M[X]` of degree `n ≥ 19`,
  constructs an extension `M'` with `AdmitsDegTower k 6 M M'` and a `3`-dimensional subspace
  `W ≤ (Fin n → M')` on which `C₁ = C₂ = C₃ = 0` identically.
- `chebotarev_five_coeff_zero_tower`: for any monic polynomial `f : M[X]` of degree `n ≥ 21`,
  constructs an extension `M''` with `AdmitsDegTower k 20 M M''` and a nonzero Tschirnhaus
  vector `t : Fin n → M''` on which `C₁ = C₂ = C₃ = C₄ = C₅ = 0`.
- `errata_lemma1_affine_plane_empty`, `errata_lemma2_affine_plane_empty`,
  `errata_lemma2_hyperplane_slice_empty`: counterexamples showing that unguarded affine slices in
  the proofs of Lemmas 1 and 2 can miss common projective generators.

## Source correspondence

- `main.tex` (`arXiv:2107.01006v2`):
  - Origin shift, tangent hyperplanes, and plane in $T_{n-4}$ for $n \ge 19$
    (lines 291–305, 353–374): `chebotarev_plane_of_ge_nineteen`.
  - Intersection of $C_4 = 0$ and $C_5 = 0$ on the plane via a degree-$20$ auxiliary equation for
    $n \ge 21$ (lines 375–381): `chebotarev_five_coeff_zero_tower`.
  - Translator's Note on affine vs. projective intersections (lines 229, 312, 322, 346):
    `errata_lemma1_affine_plane_empty`, `errata_lemma2_affine_plane_empty`,
    `errata_lemma2_hyperplane_slice_empty`.

## Formalization notes

See `README.md#formalization-notes`. Working directly on homogeneous subspaces of `Fin n → M`
avoids empty affine hyperplane slices (`errata_lemma1_affine_plane_empty`,
`errata_lemma2_affine_plane_empty`, `errata_lemma2_hyperplane_slice_empty`).
-/

public section

namespace Papers.arxiv_2107_01006

open Polynomial

section TangentHelpers

private lemma eval_map_vec {M₁ M₂ : Type*} [CommRing M₁] [CommRing M₂] (ι : M₁ →+* M₂)
    {m : ℕ} (P : MvPolynomial (Fin m) M₁) (z : Fin m → M₁) :
    MvPolynomial.eval (fun i ↦ ι (z i)) (P.map ι) = ι (MvPolynomial.eval z P) := by
  let φ : MvPolynomial (Fin m) M₁ →+* M₂ := MvPolynomial.eval₂Hom ι (fun i ↦ ι (z i))
  have hL : MvPolynomial.eval (fun i ↦ ι (z i)) (P.map ι) = φ P := by
    rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map, RingHom.id_comp]
    rfl
  have hR : ι (MvPolynomial.eval z P) = φ P := by
    change ι (MvPolynomial.eval₂ (RingHom.id M₁) z P) = _
    rw [MvPolynomial.hom_eval₂, RingHom.comp_id]; rfl
  exact hL.trans hR.symm

private lemma map_tschirnhausCoeffForm {M₁ M₂ : Type*} [Field M₁] [Field M₂] (ι : M₁ →+* M₂)
    {n : ℕ} {f : M₁[X]} (hf : f.Monic) (k : Fin n) :
    (tschirnhausCoeffForm f k).map ι = tschirnhausCoeffForm (f.map ι) k := by
  let mapMv : MvPolynomial (Fin n) M₁ →+* MvPolynomial (Fin n) M₂ := MvPolynomial.map ι
  rw [tschirnhausCoeffForm_def, tschirnhausCoeffForm_def]
  change mapMv (((f.map MvPolynomial.C).tschirnhausPolynomial
    (∑ i : Fin n, C (MvPolynomial.X i) * X ^ (i : ℕ))).coeff (n - 1 - (k : ℕ))) = _
  rw [← Polynomial.coeff_map, Polynomial.map_tschirnhausPolynomial (hf.map MvPolynomial.C)]
  have hf_eq : (f.map MvPolynomial.C).map mapMv = (f.map ι).map MvPolynomial.C := by
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1; ext a; simp [mapMv]
  have hT_eq : (∑ i : Fin n, C (MvPolynomial.X i : MvPolynomial (Fin n) M₁) * X ^ (i : ℕ)).map
      mapMv = ∑ i : Fin n, C (MvPolynomial.X i : MvPolynomial (Fin n) M₂) * X ^ (i : ℕ) := by
    simp only [mapMv, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, MvPolynomial.map_X]
  rw [hf_eq, hT_eq]

private noncomputable def linearSubst {K : Type*} [CommRing K] {m l : ℕ}
    (v : Fin l → Fin m → K) (P : MvPolynomial (Fin m) K) : MvPolynomial (Fin l) K :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun i ↦ ∑ j : Fin l, MvPolynomial.C (v j i) * MvPolynomial.X j) P

private lemma isHomogeneous_linearSubst {K : Type*} [CommRing K] {m l d : ℕ}
    (v : Fin l → Fin m → K) {P : MvPolynomial (Fin m) K} (hP : P.IsHomogeneous d) :
    (linearSubst v P).IsHomogeneous d := by
  rw [linearSubst]
  simpa only [one_mul] using hP.eval₂ _ _ (fun _ ↦ MvPolynomial.isHomogeneous_C _ _)
    (fun _ ↦ MvPolynomial.IsHomogeneous.sum _ _ _ fun _ _ ↦
      MvPolynomial.isHomogeneous_C_mul_X _ _)

private lemma eval_linearSubst {K : Type*} [CommRing K] {m l : ℕ}
    (v : Fin l → Fin m → K) (P : MvPolynomial (Fin m) K) (x : Fin l → K) :
    MvPolynomial.eval x (linearSubst v P) = MvPolynomial.eval (∑ j : Fin l, x j • v j) P := by
  let φ : MvPolynomial (Fin l) K →+* K := MvPolynomial.eval₂Hom (RingHom.id K) x
  change φ (linearSubst v P) = _
  rw [linearSubst, MvPolynomial.hom_eval₂]
  have hc : φ.comp MvPolynomial.C = RingHom.id K := by ext a; simp [φ]
  have hvar : (fun i ↦ φ (∑ j : Fin l, MvPolynomial.C (v j i) * MvPolynomial.X j)) =
      ∑ j : Fin l, x j • v j := by ext i; simp [φ, Finset.sum_apply, mul_comm]
  rw [hc, hvar]; rfl

private lemma map_linearSubst {K L : Type*} [CommRing K] [CommRing L] (ι : K →+* L)
    {m l : ℕ} (v : Fin l → Fin m → K) (P : MvPolynomial (Fin m) K) :
    (linearSubst v P).map ι = linearSubst (fun j i ↦ ι (v j i)) (P.map ι) := by
  rw [linearSubst, MvPolynomial.map_eval₂, linearSubst]
  have hfn : (⇑(MvPolynomial.map ι) ∘
      fun i ↦ ∑ j : Fin l, MvPolynomial.C (v j i) * MvPolynomial.X j) =
      fun i ↦ ∑ j : Fin l, MvPolynomial.C (ι (v j i)) * MvPolynomial.X j := by ext i; simp
  rw [hfn, MvPolynomial.eval₂_map]

private lemma eval_sum_map_eq_zero {M₁ M₂ : Type*} [Field M₁] [CharZero M₁] [Field M₂]
    (ι : M₁ →+* M₂) {m l : ℕ} (v : Fin l → Fin m → M₁) {P : MvPolynomial (Fin m) M₁}
    (hP : ∀ x : Fin l → M₁, MvPolynomial.eval (∑ j : Fin l, x j • v j) P = 0)
    (y : Fin l → M₂) :
    MvPolynomial.eval (∑ j : Fin l, y j • fun i ↦ ι (v j i)) (P.map ι) = 0 := by
  have : Infinite M₁ := Infinite.of_injective (Nat.cast : ℕ → M₁) Nat.cast_injective
  have hsub : linearSubst v P = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [eval_linearSubst, hP x, map_zero]
  rw [← eval_linearSubst (fun j i ↦ ι (v j i)) (P.map ι) y, ← map_linearSubst, hsub,
    map_zero, map_zero]

private lemma cubicPolar_map {M₁ M₂ : Type*} [Field M₁] [Field M₂] [CharZero M₂]
    (ι : M₁ →+* M₂) {m : ℕ} {P : MvPolynomial (Fin m) M₁} (hP : P.IsHomogeneous 3)
    (p w : Fin m → M₁) :
    cubicPolarLinear (P.map ι) (fun i ↦ ι (p i)) (fun i ↦ ι (w i)) =
      ι (cubicPolarLinear P p w) ∧
    cubicPolarQuad (hP.map ι) (fun i ↦ ι (p i)) (fun i ↦ ι (w i)) =
      ι (cubicPolarQuad hP p w) := by
  have h1 := eval_smul_add_cubic hP p w 1; have hm1 := eval_smul_add_cubic hP p w (-1 : M₁)
  have h1' := eval_smul_add_cubic (hP.map ι) (fun i ↦ ι (p i)) (fun i ↦ ι (w i)) 1
  have hm1' := eval_smul_add_cubic (hP.map ι) (fun i ↦ ι (p i)) (fun i ↦ ι (w i)) (-1 : M₂)
  have hadd1 : (fun i ↦ ι (p i)) + (fun i ↦ ι (w i)) = fun i ↦ ι ((p + w) i) := by ext i; simp
  have hsub1 : (-1 : M₂) • (fun i ↦ ι (p i)) + (fun i ↦ ι (w i)) =
      fun i ↦ ι (((-1 : M₁) • p + w) i) := by ext i; simp
  rw [one_smul] at h1 h1'
  rw [hadd1, eval_map_vec, eval_map_vec ι P p, eval_map_vec ι P w] at h1'
  rw [hsub1, eval_map_vec, eval_map_vec ι P p, eval_map_vec ι P w] at hm1'
  have hL := congrArg ι h1; have hR := congrArg ι hm1
  simp only [map_add, map_mul, map_pow, map_one, map_neg, one_pow, one_mul, neg_one_mul,
    neg_one_pow_two] at hL hR h1' hm1'
  have hneg3 : (-1 : M₂) ^ 3 = -1 := by norm_num
  rw [hneg3] at hR hm1'
  have e1 := hL.symm.trans h1'; have e2 := hR.symm.trans hm1'
  refine ⟨mul_left_cancel₀ two_ne_zero ?_, mul_left_cancel₀ two_ne_zero ?_⟩
  · linear_combination -(e1 + e2)
  · linear_combination -(e1 - e2)

private lemma map_cubicPolarQuadPoly {M₁ M₂ : Type*} [Field M₁] [CharZero M₁] [Field M₂]
    [CharZero M₂] (ι : M₁ →+* M₂) {m : ℕ} {P : MvPolynomial (Fin m) M₁} (hP : P.IsHomogeneous 3)
    (p : Fin m → M₁) :
    (cubicPolarQuadPoly P p).map ι = cubicPolarQuadPoly (P.map ι) (fun i ↦ ι (p i)) := by
  have : Infinite M₁ := Infinite.of_injective (Nat.cast : ℕ → M₁) Nat.cast_injective
  have hinf : ∀ _ : Fin m, (Set.range ι).Infinite := fun _ ↦
    Set.infinite_range_of_injective ι.injective
  refine MvPolynomial.funext_set (fun _ ↦ Set.range ι) hinf fun x hx ↦ ?_
  choose w hw using fun i ↦ hx i (Set.mem_univ i)
  have hxw : x = fun i ↦ ι (w i) := funext fun i ↦ (hw i).symm
  rw [hxw, eval_map_vec, ← quadraticFormOfHomog_apply (isHomogeneous_cubicPolarQuadPoly hP p),
    ← cubicPolarQuad_def hP, ← quadraticFormOfHomog_apply
      (isHomogeneous_cubicPolarQuadPoly (hP.map ι) _),
    ← cubicPolarQuad_def (hP.map ι), (cubicPolar_map ι hP p w).2]

private noncomputable def liftFunc {M M' : Type*} [Field M] [Field M'] (ι : M →+* M') {m : ℕ}
    (ψ : (Fin m → M) →ₗ[M] M) : (Fin m → M') →ₗ[M'] M' :=
  ∑ j : Fin m, ι (ψ (Pi.single j 1)) • LinearMap.proj j

private lemma liftFunc_map {M M' : Type*} [Field M] [Field M'] (ι : M →+* M') {m : ℕ}
    (ψ : (Fin m → M) →ₗ[M] M) (x : Fin m → M) : liftFunc ι ψ (fun i ↦ ι (x i)) = ι (ψ x) := by
  have hx : x = ∑ j : Fin m, x j • Pi.single j 1 := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx, map_sum]
  simp [liftFunc, map_sum, map_mul, mul_comm]

private lemma linearIndependent_map_ringHom {M M' : Type*} [Field M] [Field M']
    (ι : M →+* M') {d m : ℕ} {u : Fin d → Fin m → M} (hu : LinearIndependent M u) :
    LinearIndependent M' (fun j i ↦ ι (u j i)) := by
  let f : (Fin d → M) →ₗ[M] (Fin m → M) := Fintype.linearCombination M u
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']; intro x hx; ext i
    rw [Fintype.linearCombination_apply] at hx
    exact Fintype.linearIndependent_iff.mp hu x hx i
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f hf
  let φ : Fin d → (Fin m → M') →ₗ[M'] M' := fun i ↦ liftFunc ι (LinearMap.proj i ∘ₗ g)
  have hgu : ∀ j i : Fin d, (LinearMap.proj i ∘ₗ g) (u j) = if i = j then 1 else 0 := fun j i ↦ by
    have h1 : g (f (Pi.single j 1)) = Pi.single j 1 := LinearMap.congr_fun hg _
    rw [show f (Pi.single j 1) = u j by simp [f, Fintype.linearCombination_apply]] at h1
    simpa [Pi.single_apply] using congrFun h1 i
  rw [Fintype.linearIndependent_iff]; intro a ha i
  have hi := congrArg (φ i) ha; rw [map_zero, map_sum] at hi
  simp only [φ, map_smul, smul_eq_mul, liftFunc_map, hgu, apply_ite ι, map_one, map_zero,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi
  exact hi

private lemma sum_smul_sum_smul {K : Type*} [CommRing K] {r m n : ℕ}
    (x : Fin r → K) (c : Fin r → Fin m → K) (u : Fin m → Fin n → K) :
    (∑ a : Fin r, x a • ∑ j : Fin m, c a j • u j) =
      ∑ j : Fin m, (∑ a : Fin r, x a * c a j) • u j := by
  calc (∑ a : Fin r, x a • ∑ j : Fin m, c a j • u j)
      = ∑ a : Fin r, ∑ j : Fin m, (x a * c a j) • u j :=
        Finset.sum_congr rfl fun a _ ↦ by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ (mul_smul _ _ _).symm
    _ = ∑ j : Fin m, (∑ a : Fin r, x a * c a j) • u j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_smul.symm

private lemma linearIndependent_sum_smul {K : Type*} [Field K] {r m n : ℕ}
    {u : Fin m → Fin n → K} (hu : LinearIndependent K u)
    {c : Fin r → Fin m → K} (hc : LinearIndependent K c) :
    LinearIndependent K (fun a ↦ ∑ j : Fin m, c a j • u j) := by
  rw [Fintype.linearIndependent_iff]
  intro α hα
  have hrew : (∑ j : Fin m, (∑ a : Fin r, α a * c a j) • u j) = 0 :=
    (sum_smul_sum_smul α c u).symm.trans hα
  have hc0 : ∑ a : Fin r, α a • c a = 0 := by
    ext j
    simpa [Finset.sum_apply] using Fintype.linearIndependent_iff.mp hu _ hrew j
  exact Fintype.linearIndependent_iff.mp hc α hc0

private lemma extract_basis_of_finrank_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {U : Submodule K V} {r : ℕ} (hr : Module.finrank K U = r) :
    ∃ v : Fin r → V, (∀ i, v i ∈ U) ∧ LinearIndependent K v := by
  let b := (Module.finBasis K U).reindex (finCongr hr)
  exact ⟨fun i ↦ (b i : V), fun i ↦ (b i).2, b.linearIndependent.map' U.subtype U.ker_subtype⟩

private lemma not_eq_sum_map_of_notMem {M M' : Type*} [Field M] [Field M']
    (ι : M →+* M') {m l : ℕ} {U : Submodule M (Fin m → M)} {v : Fin m → M} (hv : v ∉ U)
    {u : Fin l → Fin m → M} (hu : ∀ j, u j ∈ U) (β : Fin l → M') :
    (fun i ↦ ι (v i)) ≠ ∑ j : Fin l, β j • fun i ↦ ι (u j i) := by
  let q := U.mkQ
  have hqv : q v ≠ 0 := by simpa [q, Submodule.Quotient.mk_eq_zero] using hv
  let f : M →ₗ[M] ((Fin m → M) ⧸ U) := LinearMap.toSpanSingleton M _ (q v)
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']; intro c hc; exact (smul_eq_zero.mp hc).resolve_right hqv
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f hf
  let ψ : (Fin m → M) →ₗ[M] M := g.comp q
  have hψv : ψ v = 1 := by simpa [ψ, f] using LinearMap.congr_fun hg 1
  have hψu : ∀ j, ψ (u j) = 0 := fun j ↦ by simp [ψ, show q (u j) = 0 by simpa [q] using hu j]
  intro heq
  have h1 := congrArg (liftFunc ι ψ) heq
  rw [liftFunc_map, hψv, map_one, map_sum] at h1
  have h0 : ∑ j : Fin l, (liftFunc ι ψ) (β j • fun i ↦ ι (u j i)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, liftFunc_map, hψu j, map_zero, smul_zero]
  exact one_ne_zero (h1.trans h0)

private lemma inf_span_singleton_eq_bot_of_notMem {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {p : V} {U : Submodule K V} (hp : p ∉ U) : (K ∙ p) ⊓ U = ⊥ := by
  rw [eq_bot_iff]; rintro y ⟨hy1, hy2⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy1
  by_cases hc : c = 0
  · simp [hc]
  · exact False.elim (hp (by simpa [hc] using U.smul_mem c⁻¹ hy2))

private lemma finrank_sup_span_pair {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {v₀ v₁ : V} (hv₀ : v₀ ≠ 0) (hv₁ : v₁ ≠ 0) (hnot : v₀ ∉ (K ∙ v₁)) :
    Module.finrank K ((K ∙ v₀) ⊔ (K ∙ v₁) : Submodule K V) = 2 := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ v₀) (K ∙ v₁)
  rw [inf_span_singleton_eq_bot_of_notMem hnot, finrank_bot, add_zero,
    finrank_span_singleton hv₀, finrank_span_singleton hv₁] at hsum
  omega

private lemma compl_span_singleton {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {K₀ : Submodule K V} {p : V} (hp0 : p ≠ 0) (hpK : p ∈ K₀) :
    ∃ U : Submodule K V,
      U ≤ K₀ ∧ p ∉ U ∧ 1 + Module.finrank K U = Module.finrank K K₀ := by
  let p₀ : K₀ := ⟨p, hpK⟩
  have hp₀ : p₀ ≠ 0 := fun h ↦ hp0 (congrArg Subtype.val h)
  obtain ⟨U₀, hcompl⟩ := Submodule.exists_isCompl (K ∙ p₀)
  refine ⟨U₀.map K₀.subtype, Submodule.map_subtype_le K₀ U₀, fun hpU ↦ ?_, ?_⟩
  · obtain ⟨y, hyU₀, hyp⟩ := Submodule.mem_map.mp hpU
    have hmem : p₀ ∈ (K ∙ p₀) ⊓ U₀ :=
      ⟨Submodule.mem_span_singleton_self p₀, (Subtype.ext hyp : y = p₀) ▸ hyU₀⟩
    rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hmem; exact hp₀ hmem
  · have hsum := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ p₀) U₀
    rw [hcompl.codisjoint.eq_top, hcompl.disjoint.eq_bot, finrank_top, finrank_bot, add_zero,
      finrank_span_singleton hp₀, ← Submodule.finrank_map_subtype_eq K₀ U₀] at hsum
    exact hsum.symm

private lemma quad_span_sup_map_eq_zero {M₁ M' : Type*} [Field M₁] [Field M'] (ι : M₁ →+* M')
    {n m : ℕ} {P : MvPolynomial (Fin n) M₁} (hP : P.IsHomogeneous 2) {p : Fin n → M₁}
    (hp : MvPolynomial.eval p P = 0) {u : Fin m → Fin n → M₁}
    (hpol : ∀ j : Fin m, QuadraticMap.polar (quadraticFormOfHomog P hP) p (u j) = 0)
    (s : M') {w : Fin n → M'} (hw : MvPolynomial.eval w (P.map ι) = 0)
    (β : Fin m → M') (hβ : w = ∑ j : Fin m, β j • fun i ↦ ι (u j i)) :
    MvPolynomial.eval (s • (fun i ↦ ι (p i)) + w) (P.map ι) = 0 := by
  let Q' := quadraticFormOfHomog (P.map ι) (hP.map ι)
  let p' : Fin n → M' := fun i ↦ ι (p i)
  rw [← quadraticFormOfHomog_apply (hP.map ι)]
  change Q' (s • p' + w) = 0
  rw [QuadraticMap.map_add Q', Q'.map_smul, QuadraticMap.polar_smul_left]
  have hp' : Q' p' = 0 := by
    dsimp [Q']; rw [quadraticFormOfHomog_apply, eval_map_vec, hp, map_zero]
  have hw' : Q' w = 0 := by
    dsimp [Q']; rw [quadraticFormOfHomog_apply]; exact hw
  have hpol' : QuadraticMap.polar Q' p' w = 0 := by
    change QuadraticMap.polarBilin Q' p' w = 0
    rw [hβ, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_eq_zero]
    right
    change QuadraticMap.polar Q' p' (fun i ↦ ι (u j i)) = 0
    rw [QuadraticMap.polar]
    dsimp [Q']
    rw [quadraticFormOfHomog_apply, quadraticFormOfHomog_apply, quadraticFormOfHomog_apply]
    have hadd : p' + (fun i ↦ ι (u j i)) = fun i ↦ ι ((p + u j) i) := by ext i; simp [p']
    have hj : quadraticFormOfHomog P hP (p + u j) - quadraticFormOfHomog P hP p -
        quadraticFormOfHomog P hP (u j) = 0 := hpol j
    rw [hadd, eval_map_vec, eval_map_vec, eval_map_vec, ← map_sub, ← map_sub,
      ← quadraticFormOfHomog_apply hP, ← quadraticFormOfHomog_apply hP,
      ← quadraticFormOfHomog_apply hP, hj, map_zero]
  rw [hp', hw', hpol']; simp

private lemma cubic_span_sup_map_eq_zero {M₁ M' : Type*} [Field M₁] [CharZero M₁] [Field M']
    [CharZero M'] (ι : M₁ →+* M') {n m : ℕ} {P : MvPolynomial (Fin n) M₁}
    (hP : P.IsHomogeneous 3) {p : Fin n → M₁} (hp : MvPolynomial.eval p P = 0)
    {u : Fin m → Fin n → M₁} (hlin : ∀ j : Fin m, cubicPolarLinear P p (u j) = 0)
    (s : M') {w : Fin n → M'}
    (hw_quad : MvPolynomial.eval w ((cubicPolarQuadPoly P p).map ι) = 0)
    (hw : MvPolynomial.eval w (P.map ι) = 0) (β : Fin m → M')
    (hβ : w = ∑ j : Fin m, β j • fun i ↦ ι (u j i)) :
    MvPolynomial.eval (s • (fun i ↦ ι (p i)) + w) (P.map ι) = 0 := by
  rw [eval_smul_add_cubic (hP.map ι)]
  have hp' : MvPolynomial.eval (fun i ↦ ι (p i)) (P.map ι) = 0 := by
    rw [eval_map_vec, hp, map_zero]
  have hw_lin : cubicPolarLinear (P.map ι) (fun i ↦ ι (p i)) w = 0 := by
    rw [hβ, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, (cubicPolar_map ι hP p (u j)).1, hlin j, map_zero, smul_zero]
  have hw_quad' : cubicPolarQuad (hP.map ι) (fun i ↦ ι (p i)) w = 0 := by
    rw [cubicPolarQuad_def (hP.map ι), quadraticFormOfHomog_apply,
      ← map_cubicPolarQuadPoly ι hP p]
    exact hw_quad
  rw [hp', hw_lin, hw_quad', hw]; ring

private lemma eval_pushed_basis_eq_zero {M₁ M₂ : Type*} [Field M₁] [Field M₂] (ι : M₁ →+* M₂)
    {r m n : ℕ} {u : Fin m → Fin n → M₁} {P : MvPolynomial (Fin n) M₁}
    {U : Submodule M₂ (Fin m → M₂)}
    (hU : ∀ y ∈ U, MvPolynomial.eval y ((linearSubst u P).map ι) = 0)
    {b : Fin r → Fin m → M₂} (hb : ∀ a, b a ∈ U) (z : Fin r → M₂) :
    MvPolynomial.eval (∑ a : Fin r, z a • ∑ j : Fin m, b a j • fun i ↦ ι (u j i))
      (P.map ι) = 0 := by
  have hev := hU (∑ a : Fin r, z a • b a) (U.sum_mem fun a _ ↦ U.smul_mem (z a) (hb a))
  rw [map_linearSubst, eval_linearSubst] at hev
  have hlin : (∑ j : Fin m, (∑ a : Fin r, z a • b a) j • fun i ↦ ι (u j i)) =
      ∑ a : Fin r, z a • ∑ j : Fin m, b a j • fun i ↦ ι (u j i) := by
    rw [sum_smul_sum_smul z b (fun j i ↦ ι (u j i))]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Finset.sum_apply]
  rwa [hlin] at hev

private lemma extract_tangent_complement {K : Type*} [Field K] {n : ℕ}
    {C₁ C₂ C₃ : MvPolynomial (Fin n) K} (hC₁ : C₁.IsHomogeneous 1) (hC₂ : C₂.IsHomogeneous 2)
    (hC₃ : C₃.IsHomogeneous 3) {p : Fin n → K} (hp0 : p ≠ 0)
    (hp₁ : MvPolynomial.eval p C₁ = 0) (hp₂ : MvPolynomial.eval p C₂ = 0)
    (hp₃ : MvPolynomial.eval p C₃ = 0) :
    ∃ T' : Submodule K (Fin n → K),
      p ∉ T' ∧ n ≤ Module.finrank K T' + 4 ∧
        ∀ u ∈ T', linearMapOfHomog C₁ u = 0 ∧
          QuadraticMap.polar (quadraticFormOfHomog C₂ hC₂) p u = 0 ∧
          cubicPolarLinear C₃ p u = 0 := by
  let Q₂ := quadraticFormOfHomog C₂ hC₂
  let L₁ : (Fin n → K) →ₗ[K] K := linearMapOfHomog C₁
  let φ₁ : (Fin n → K) →ₗ[K] K := QuadraticMap.polarBilin Q₂ p
  let ψ₁ : (Fin n → K) →ₗ[K] K := cubicPolarLinear C₃ p
  let Φ : (Fin n → K) →ₗ[K] K × K × K := L₁.prod (φ₁.prod ψ₁)
  let T := LinearMap.ker Φ
  have hpQ₂ : Q₂ p = 0 := by rw [quadraticFormOfHomog_apply]; exact hp₂
  have hpT : p ∈ T := by
    change (L₁ p, (φ₁ p, ψ₁ p)) = (0, (0, 0))
    refine Prod.ext (by rw [linearMapOfHomog_apply hC₁]; exact hp₁)
      (Prod.ext ?_ (cubicPolarLinear_self hC₃ hp₃).1)
    change QuadraticMap.polar Q₂ p p = 0
    simp [QuadraticMap.polar_self, hpQ₂]
  have hrkΦ := LinearMap.finrank_range_add_finrank_ker Φ
  have hrangeΦ : Module.finrank K (LinearMap.range Φ) ≤ 3 :=
    (Submodule.finrank_le _).trans (by simp [Module.finrank_prod, Module.finrank_self])
  simp only [Module.finrank_pi, Fintype.card_fin] at hrkΦ
  obtain ⟨T', hT'T, hpT', hT'_rk⟩ := compl_span_singleton hp0 hpT
  refine ⟨T', hpT', by dsimp [T] at hT'_rk; omega, fun u hu ↦ ?_⟩
  have hker : (L₁ u, (φ₁ u, ψ₁ u)) = (0, (0, 0)) := hT'T hu
  exact ⟨congrArg Prod.fst hker, congrArg (Prod.fst ∘ Prod.snd) hker,
    congrArg (Prod.snd ∘ Prod.snd) hker⟩

end TangentHelpers

section ChebotarevPlane

private lemma exists_binary_cubic_zero_tower {k Ω : Type*} [Field k] [CharZero k] [Field Ω]
    [IsAlgClosed Ω] [Algebra k Ω] {M : IntermediateField k Ω} {P : MvPolynomial (Fin 2) M}
    (hP : P.IsHomogeneous 3) :
    ∃ (M₁ : IntermediateField k Ω) (h : AdmitsDegTower k 6 M M₁) (z : Fin 2 → M₁),
      z ≠ 0 ∧ MvPolynomial.eval z (P.map (IntermediateField.inclusion h.le).toRingHom) = 0 := by
  let proj : Fin 3 → Fin 2 → M := ![![1, 0], ![0, 1], ![0, 0]]
  obtain ⟨M₁, h₀, w, hw0, hw2, hwP⟩ := exists_common_zero_three_vars (k := k) (Ω := Ω)
    (by decide : 0 < 1) (by decide : 0 < 3) (MvPolynomial.isHomogeneous_X M 2)
    (isHomogeneous_linearSubst proj hP)
  let h := h₀.mono (by decide : 1 * 3 ≤ 6)
  let ι := (IntermediateField.inclusion h.le).toRingHom
  have hι : (IntermediateField.inclusion h₀.le).toRingHom = ι := rfl
  rw [hι] at hw2 hwP
  have hw2_zero : w 2 = 0 := by simpa using hw2
  let z : Fin 2 → M₁ := ![w 0, w 1]
  have hz0 : z ≠ 0 := fun hz ↦ hw0 (funext fun i ↦ by
    fin_cases i
    · exact congrFun hz 0
    · exact congrFun hz 1
    · exact hw2_zero)
  have hsum : (∑ j : Fin 3, w j • fun i ↦ ι (proj j i)) = z := by
    ext i; fin_cases i <;> simp [Fin.sum_univ_three, proj, z, hw2_zero]
  rw [map_linearSubst, eval_linearSubst, hsum] at hwP
  exact ⟨M₁, h, z, hz0, hwP⟩

private lemma exists_three_coeff_zero_tower {k Ω : Type*} [Field k] [CharZero k] [Field Ω]
    [IsAlgClosed Ω] [Algebra k Ω] {M : IntermediateField k Ω} {n : ℕ} (hn : 7 ≤ n)
    {f : M[X]} (hf : f.Monic) (hdeg : f.natDegree = n) :
    ∃ (M₁ : IntermediateField k Ω) (h₁ : AdmitsDegTower k 6 M M₁) (p : Fin n → M₁),
      p ≠ 0 ∧
        MvPolynomial.eval p
            ((tschirnhausCoeffForm (n := n) f ⟨0, by omega⟩).map
              (IntermediateField.inclusion h₁.le).toRingHom) = 0 ∧
        MvPolynomial.eval p
            ((tschirnhausCoeffForm (n := n) f ⟨1, by omega⟩).map
              (IntermediateField.inclusion h₁.le).toRingHom) = 0 ∧
        MvPolynomial.eval p
            ((tschirnhausCoeffForm (n := n) f ⟨2, by omega⟩).map
              (IntermediateField.inclusion h₁.le).toRingHom) = 0 := by
  let C₁ := tschirnhausCoeffForm (n := n) f ⟨0, by omega⟩
  let C₂ := tschirnhausCoeffForm (n := n) f ⟨1, by omega⟩
  let C₃ := tschirnhausCoeffForm (n := n) f ⟨2, by omega⟩
  have hC₁ : C₁.IsHomogeneous 1 := isHomogeneous_tschirnhausCoeffForm hf hdeg ⟨0, by omega⟩
  have hC₂ : C₂.IsHomogeneous 2 := isHomogeneous_tschirnhausCoeffForm hf hdeg ⟨1, by omega⟩
  have hC₃ : C₃.IsHomogeneous 3 := isHomogeneous_tschirnhausCoeffForm hf hdeg ⟨2, by omega⟩
  let K₁ := LinearMap.ker (linearMapOfHomog C₁)
  have hrk₁ := LinearMap.finrank_range_add_finrank_ker (linearMapOfHomog C₁)
  have hrange₁ : Module.finrank M (LinearMap.range (linearMapOfHomog C₁)) ≤ 1 :=
    (Submodule.finrank_le _).trans (by simp [Module.finrank_self])
  simp only [Module.finrank_pi, Fintype.card_fin] at hrk₁
  let m₁ := Module.finrank M K₁
  have hm₁ : 3 * 2 ≤ m₁ := by dsimp [m₁, K₁]; omega
  obtain ⟨u₁, hu₁K, hu₁_li⟩ := extract_basis_of_finrank_eq (U := K₁) (r := m₁) rfl
  obtain ⟨M₀, h₀, U₂, hU₂_rk, hU₂_0, -⟩ := lemma1_tower (k := k) (Ω := Ω) hm₁
    (isHomogeneous_linearSubst u₁ hC₂) (isHomogeneous_linearSubst u₁ hC₂)
  let ι₀ := (IntermediateField.inclusion h₀.le).toRingHom
  obtain ⟨c, hcU₂, hc_li⟩ := extract_basis_of_finrank_eq hU₂_rk
  let u₁' : Fin m₁ → Fin n → M₀ := fun j i ↦ ι₀ (u₁ j i)
  let e : Fin 2 → Fin n → M₀ := fun a ↦ ∑ j : Fin m₁, c a j • u₁' j
  have he_li : LinearIndependent M₀ e :=
    linearIndependent_sum_smul (linearIndependent_map_ringHom ι₀ hu₁_li) hc_li
  obtain ⟨M₁, h₀₁, z, hz0, hz₃⟩ := exists_binary_cubic_zero_tower
    (isHomogeneous_linearSubst e (hC₃.map ι₀))
  let h₁ := (h₀.mono (by decide : 4 ≤ 6)).trans h₀₁
  let ι₀₁ := (IntermediateField.inclusion h₀₁.le).toRingHom
  let e' : Fin 2 → Fin n → M₁ := fun a i ↦ ι₀₁ (e a i)
  let p : Fin n → M₁ := ∑ a : Fin 2, z a • e' a
  have hp0 : p ≠ 0 := fun h0 ↦
    hz0 (funext fun a ↦
      Fintype.linearIndependent_iff.mp (linearIndependent_map_ringHom ι₀₁ he_li) z h0 a)
  have he_C₁ : ∀ x : Fin 2 → M₀, MvPolynomial.eval (∑ a : Fin 2, x a • e a) (C₁.map ι₀) = 0 := by
    intro x
    have hu_C₁ : ∀ y : Fin m₁ → M, MvPolynomial.eval (∑ j : Fin m₁, y j • u₁ j) C₁ = 0 := by
      intro y
      rw [← linearMapOfHomog_apply hC₁]
      exact K₁.sum_mem fun j _ ↦ K₁.smul_mem (y j) (hu₁K j)
    rw [sum_smul_sum_smul x c u₁']
    exact eval_sum_map_eq_zero ι₀ u₁ hu_C₁ _
  have he_C₂ : ∀ x : Fin 2 → M₀, MvPolynomial.eval (∑ a : Fin 2, x a • e a) (C₂.map ι₀) = 0 :=
    eval_pushed_basis_eq_zero ι₀ hU₂_0 hcU₂
  have hcomp₁ : (IntermediateField.inclusion h₁.le).toRingHom = ι₀₁.comp ι₀ := rfl
  refine ⟨M₁, h₁, p, hp0, ?_, ?_, ?_⟩
  · rw [hcomp₁, ← MvPolynomial.map_map]
    exact eval_sum_map_eq_zero ι₀₁ e he_C₁ z
  · rw [hcomp₁, ← MvPolynomial.map_map]
    exact eval_sum_map_eq_zero ι₀₁ e he_C₂ z
  · rw [hcomp₁, ← MvPolynomial.map_map]
    rwa [map_linearSubst, eval_linearSubst] at hz₃

/-- **Chebotarev's Plane in $T_{n-4}$** (`main.tex:305, 353–374`): for any monic polynomial
`f : M[X]` of degree `n ≥ 19`, there exist an extension `M'` obtained by a bounded-degree tower
`AdmitsDegTower k 6 M M'` and a `3`-dimensional subspace `W` of `Fin n → M'` (a projective
`2`-plane) on which `C₁ = C₂ = C₃ = 0` identically. -/
theorem chebotarev_plane_of_ge_nineteen {k Ω : Type*} [Field k] [CharZero k] [Field Ω]
    [IsAlgClosed Ω] [Algebra k Ω] {M : IntermediateField k Ω} {n : ℕ} (hn : 19 ≤ n)
    {f : M[X]} (hf : f.Monic) (hdeg : f.natDegree = n) :
    ∃ (M' : IntermediateField k Ω) (h : AdmitsDegTower k 6 M M')
      (W : Submodule M' (Fin n → M')),
      Module.finrank M' W = 3 ∧
        ∀ v ∈ W,
          tschirnhausCoeff (f.map (IntermediateField.inclusion h.le).toRingHom) v
              ⟨0, by omega⟩ = 0 ∧
            tschirnhausCoeff (f.map (IntermediateField.inclusion h.le).toRingHom) v
              ⟨1, by omega⟩ = 0 ∧
            tschirnhausCoeff (f.map (IntermediateField.inclusion h.le).toRingHom) v
              ⟨2, by omega⟩ = 0 := by
  obtain ⟨M₁, h₁, p, hp0, hpC₁, hpC₂, hpC₃⟩ :=
    exists_three_coeff_zero_tower (by omega : 7 ≤ n) hf hdeg
  let ι₁ := (IntermediateField.inclusion h₁.le).toRingHom
  let C₁₁ := (tschirnhausCoeffForm (n := n) f ⟨0, by omega⟩).map ι₁
  let C₂₁ := (tschirnhausCoeffForm (n := n) f ⟨1, by omega⟩).map ι₁
  let C₃₁ := (tschirnhausCoeffForm (n := n) f ⟨2, by omega⟩).map ι₁
  have hC₁₁ : C₁₁.IsHomogeneous 1 :=
    (isHomogeneous_tschirnhausCoeffForm hf hdeg ⟨0, by omega⟩).map ι₁
  have hC₂₁ : C₂₁.IsHomogeneous 2 :=
    (isHomogeneous_tschirnhausCoeffForm hf hdeg ⟨1, by omega⟩).map ι₁
  have hC₃₁ : C₃₁.IsHomogeneous 3 :=
    (isHomogeneous_tschirnhausCoeffForm hf hdeg ⟨2, by omega⟩).map ι₁
  obtain ⟨T', hpT', hT'_rk, hT'_ker⟩ :=
    extract_tangent_complement hC₁₁ hC₂₁ hC₃₁ hp0 hpC₁ hpC₂ hpC₃
  let m₂ := Module.finrank M₁ T'
  have hm₂ : 3 * 5 ≤ m₂ := by dsimp [m₂]; omega
  obtain ⟨u₂, hu₂T', hu₂_li⟩ := extract_basis_of_finrank_eq (U := T') (r := m₂) rfl
  obtain ⟨M₂, h₂₀, U₅, hU₅_rk, hU₅_C₂, hU₅_ψ₂⟩ := lemma1_tower (k := k) (Ω := Ω) hm₂
    (isHomogeneous_linearSubst u₂ hC₂₁)
    (isHomogeneous_linearSubst u₂ (isHomogeneous_cubicPolarQuadPoly hC₃₁ p))
  let h₂ := h₂₀.mono (by decide : 4 ≤ 6)
  let ι₂ := (IntermediateField.inclusion h₂.le).toRingHom
  have hι₂ : (IntermediateField.inclusion h₂₀.le).toRingHom = ι₂ := rfl
  rw [hι₂] at hU₅_C₂ hU₅_ψ₂
  obtain ⟨b₅, hb₅U, hb₅_li⟩ := extract_basis_of_finrank_eq hU₅_rk
  let u₂' : Fin m₂ → Fin n → M₂ := fun j i ↦ ι₂ (u₂ j i)
  let v₅ : Fin 5 → Fin n → M₂ := fun a ↦ ∑ j : Fin m₂, b₅ a j • u₂' j
  have hv₅_li : LinearIndependent M₂ v₅ :=
    linearIndependent_sum_smul (linearIndependent_map_ringHom ι₂ hu₂_li) hb₅_li
  obtain ⟨M', h₃, U₂', hU₂'_rk, hU₂'_C₃⟩ := lemma2_tower (k := k) (Ω := Ω) (le_refl 5)
    (isHomogeneous_linearSubst v₅ (hC₃₁.map ι₂))
  let ι₃ := (IntermediateField.inclusion h₃.le).toRingHom
  let h := (h₁.trans h₂).trans h₃
  let ι₁₃ := ι₃.comp ι₂
  obtain ⟨c₂, hc₂U, hc₂_li⟩ := extract_basis_of_finrank_eq hU₂'_rk
  let v₅' : Fin 5 → Fin n → M' := fun a i ↦ ι₃ (v₅ a i)
  let d : Fin 2 → Fin n → M' := fun r ↦ ∑ a : Fin 5, c₂ r a • v₅' a
  have hd_li : LinearIndependent M' d :=
    linearIndependent_sum_smul (linearIndependent_map_ringHom ι₃ hv₅_li) hc₂_li
  have hd0_not : d 0 ∉ (M' ∙ d 1) := by
    intro hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hrel : ∑ r : Fin 2, (![(1 : M'), -c] r) • d r = 0 := by
      rw [Fin.sum_univ_two]; simp [← hc]
    exact one_ne_zero (Fintype.linearIndependent_iff.mp hd_li ![(1 : M'), -c] hrel 0)
  let W₂' : Submodule M' (Fin n → M') := (M' ∙ d 0) ⊔ (M' ∙ d 1)
  have hW₂'_rk : Module.finrank M' W₂' = 2 :=
    finrank_sup_span_pair (hd_li.ne_zero 0) (hd_li.ne_zero 1) hd0_not
  let p' : Fin n → M' := fun i ↦ ι₁₃ (p i)
  have hp'0 : p' ≠ 0 := fun h0 ↦
    hp0 (funext fun i ↦ ι₁₃.injective (by simpa [p'] using congrFun h0 i))
  have hv₅'_eq : ∀ a : Fin 5, v₅' a = ∑ j : Fin m₂, ι₃ (b₅ a j) • fun i ↦ ι₁₃ (u₂ j i) :=
    fun a ↦ by ext i; simp [v₅', v₅, u₂', ι₁₃, map_sum, map_mul]
  have hw_decomp : ∀ w ∈ W₂', ∃ y : Fin 5 → M',
      y ∈ U₂' ∧ w = ∑ a : Fin 5, y a • v₅' a ∧
        ∃ β : Fin m₂ → M', w = ∑ j : Fin m₂, β j • fun i ↦ ι₁₃ (u₂ j i) := by
    intro w hw
    obtain ⟨w₀, hw₀, w₁, hw₁, hweq⟩ := Submodule.mem_sup.mp hw
    obtain ⟨α₀, rfl⟩ := Submodule.mem_span_singleton.mp hw₀
    obtain ⟨α₁, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
    let α : Fin 2 → M' := ![α₀, α₁]
    let y : Fin 5 → M' := ∑ r : Fin 2, α r • c₂ r
    have hyU : y ∈ U₂' := U₂'.sum_mem fun r _ ↦ U₂'.smul_mem (α r) (hc₂U r)
    have hw_v₅ : w = ∑ a : Fin 5, y a • v₅' a := by
      have hα_sum : α₀ • d 0 + α₁ • d 1 = ∑ r : Fin 2, α r • d r := by
        rw [Fin.sum_univ_two]; rfl
      rw [← hweq, hα_sum, sum_smul_sum_smul α c₂ v₅']
      exact Finset.sum_congr rfl fun a _ ↦ by simp [y]
    refine ⟨y, hyU, hw_v₅, ⟨fun j ↦ ∑ a : Fin 5, y a * ι₃ (b₅ a j), ?_⟩⟩
    rw [hw_v₅, show v₅' = fun a ↦ ∑ j : Fin m₂, ι₃ (b₅ a j) • fun i ↦ ι₁₃ (u₂ j i) from
      funext hv₅'_eq]
    exact sum_smul_sum_smul y (fun a j ↦ ι₃ (b₅ a j)) (fun j i ↦ ι₁₃ (u₂ j i))
  have hp'_not : p' ∉ W₂' := fun hmem ↦ by
    obtain ⟨_, _, _, β, hβ⟩ := hw_decomp p' hmem
    exact not_eq_sum_map_of_notMem ι₁₃ hpT' hu₂T' β hβ
  let W := (M' ∙ p') ⊔ W₂'
  have hW_rk : Module.finrank M' W = 3 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (M' ∙ p') W₂'
    rw [inf_span_singleton_eq_bot_of_notMem hp'_not, finrank_bot, add_zero,
      finrank_span_singleton hp'0, hW₂'_rk] at hsum
    omega
  have hu₂_T : ∀ j : Fin m₂, linearMapOfHomog C₁₁ (u₂ j) = 0 ∧
      QuadraticMap.polar (quadraticFormOfHomog C₂₁ hC₂₁) p (u₂ j) = 0 ∧
      cubicPolarLinear C₃₁ p (u₂ j) = 0 :=
    fun j ↦ hT'_ker (u₂ j) (hu₂T' j)
  have hu₂_C₁ : ∀ x : Fin m₂ → M₁, MvPolynomial.eval (∑ j : Fin m₂, x j • u₂ j) C₁₁ = 0 := by
    intro x
    rw [← linearMapOfHomog_apply hC₁₁, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, (hu₂_T j).1, smul_zero]
  have hv₅_C₂ : ∀ z : Fin 5 → M₂,
      MvPolynomial.eval (∑ a : Fin 5, z a • v₅ a) (C₂₁.map ι₂) = 0 :=
    eval_pushed_basis_eq_zero ι₂ hU₅_C₂ hb₅U
  have hv₅_ψ₂ : ∀ z : Fin 5 → M₂,
      MvPolynomial.eval (∑ a : Fin 5, z a • v₅ a) ((cubicPolarQuadPoly C₃₁ p).map ι₂) = 0 :=
    eval_pushed_basis_eq_zero ι₂ hU₅_ψ₂ hb₅U
  let ι := (IntermediateField.inclusion h.le).toRingHom
  have hι : ι = ι₁₃.comp ι₁ := rfl
  let f' := f.map ι
  have hf' : f'.Monic := hf.map ι
  have hC₁'_eq : tschirnhausCoeffForm (n := n) f' ⟨0, by omega⟩ = C₁₁.map ι₁₃ := by
    rw [← map_tschirnhausCoeffForm ι hf, hι, ← MvPolynomial.map_map]
  have hC₂'_eq : tschirnhausCoeffForm (n := n) f' ⟨1, by omega⟩ = C₂₁.map ι₁₃ := by
    rw [← map_tschirnhausCoeffForm ι hf, hι, ← MvPolynomial.map_map]
  have hC₃'_eq : tschirnhausCoeffForm (n := n) f' ⟨2, by omega⟩ = C₃₁.map ι₁₃ := by
    rw [← map_tschirnhausCoeffForm ι hf, hι, ← MvPolynomial.map_map]
  refine ⟨M', h, W, hW_rk, fun v hv ↦ ?_⟩
  obtain ⟨v₁, hv₁, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hv₁
  obtain ⟨y, hyU, hw_v₅, β, hβ⟩ := hw_decomp w hw
  rw [← eval_tschirnhausCoeffForm hf' _ ⟨0, by omega⟩,
    ← eval_tschirnhausCoeffForm hf' _ ⟨1, by omega⟩,
    ← eval_tschirnhausCoeffForm hf' _ ⟨2, by omega⟩,
    hC₁'_eq, hC₂'_eq, hC₃'_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [← linearMapOfHomog_apply (hC₁₁.map ι₁₃), map_add, map_smul,
      linearMapOfHomog_apply (hC₁₁.map ι₁₃), linearMapOfHomog_apply (hC₁₁.map ι₁₃),
      eval_map_vec ι₁₃ C₁₁ p, hpC₁, map_zero, smul_zero, zero_add, hβ]
    exact eval_sum_map_eq_zero ι₁₃ u₂ hu₂_C₁ β
  · refine quad_span_sup_map_eq_zero ι₁₃ hC₂₁ hpC₂ (fun j ↦ (hu₂_T j).2.1) s ?_ β hβ
    exact (congrArg₂ (fun x P ↦ MvPolynomial.eval x P) hw_v₅
      (MvPolynomial.map_map ι₂ ι₃ C₂₁).symm).trans (eval_sum_map_eq_zero ι₃ v₅ hv₅_C₂ y)
  · refine cubic_span_sup_map_eq_zero ι₁₃ hC₃₁ hpC₃ (fun j ↦ (hu₂_T j).2.2) s ?_ ?_ β hβ
    · exact (congrArg₂ (fun x P ↦ MvPolynomial.eval x P) hw_v₅
        (MvPolynomial.map_map ι₂ ι₃ (cubicPolarQuadPoly C₃₁ p)).symm).trans
        (eval_sum_map_eq_zero ι₃ v₅ hv₅_ψ₂ y)
    · have hev := hU₂'_C₃ y hyU
      rw [map_linearSubst, eval_linearSubst] at hev
      exact (congrArg₂ (fun x P ↦ MvPolynomial.eval x P) hw_v₅
        (MvPolynomial.map_map ι₂ ι₃ C₃₁).symm).trans hev

/-- **Chebotarev's Five-Coefficient Vanishing** (`main.tex:375–381`): for any monic polynomial
`f : M[X]` of degree `n ≥ 21`, there exist an extension `M''` obtained by a bounded-degree tower
`AdmitsDegTower k 20 M M''` and a nonzero Tschirnhaus vector `t : Fin n → M''` on which
`C₁ = C₂ = C₃ = C₄ = C₅ = 0`. -/
theorem chebotarev_five_coeff_zero_tower {k Ω : Type*} [Field k] [CharZero k] [Field Ω]
    [IsAlgClosed Ω] [Algebra k Ω] {M : IntermediateField k Ω} {n : ℕ} (hn : 21 ≤ n)
    {f : M[X]} (hf : f.Monic) (hdeg : f.natDegree = n) :
    ∃ (M'' : IntermediateField k Ω) (h : AdmitsDegTower k 20 M M'') (t : Fin n → M''),
      t ≠ 0 ∧
        ∀ (j : ℕ) (hj : j < 5),
          tschirnhausCoeff (f.map (IntermediateField.inclusion h.le).toRingHom) t
            ⟨j, by omega⟩ = 0 := by
  obtain ⟨M', h₁, W, hW_rk, hW0⟩ := chebotarev_plane_of_ge_nineteen (by omega : 19 ≤ n) hf hdeg
  let ι₁ := (IntermediateField.inclusion h₁.le).toRingHom
  let f' := f.map ι₁
  have hf' : f'.Monic := hf.map ι₁
  have hdeg' : f'.natDegree = n := (hf.natDegree_map ι₁).trans hdeg
  obtain ⟨b, hbW, hb_li⟩ := extract_basis_of_finrank_eq hW_rk
  let C₄' := tschirnhausCoeffForm (n := n) f' ⟨3, by omega⟩
  let C₅' := tschirnhausCoeffForm (n := n) f' ⟨4, by omega⟩
  have hC₄' : C₄'.IsHomogeneous 4 := isHomogeneous_tschirnhausCoeffForm hf' hdeg' ⟨3, by omega⟩
  have hC₅' : C₅'.IsHomogeneous 5 := isHomogeneous_tschirnhausCoeffForm hf' hdeg' ⟨4, by omega⟩
  obtain ⟨M'', h₂, z, hz0, hz₄, hz₅⟩ := exists_common_zero_three_vars (k := k) (Ω := Ω)
    (by decide : 0 < 4) (by decide : 0 < 5)
    (isHomogeneous_linearSubst b hC₄') (isHomogeneous_linearSubst b hC₅')
  let h := (h₁.mono (by decide : 6 ≤ 20)).trans h₂
  let ι₂ := (IntermediateField.inclusion h₂.le).toRingHom
  let ι := (IntermediateField.inclusion h.le).toRingHom
  let b'' : Fin 3 → Fin n → M'' := fun a i ↦ ι₂ (b a i)
  let t : Fin n → M'' := ∑ a : Fin 3, z a • b'' a
  have ht0 : t ≠ 0 := fun h0 ↦
    hz0 (funext fun a ↦
      Fintype.linearIndependent_iff.mp (linearIndependent_map_ringHom ι₂ hb_li) z h0 a)
  refine ⟨M'', h, t, ht0, fun j hj ↦ ?_⟩
  have hf'' : (f.map ι).Monic := hf.map ι
  have hf''_eq : f.map ι = f'.map ι₂ := by
    dsimp [f']; rw [Polynomial.map_map]; rfl
  rw [← eval_tschirnhausCoeffForm hf'' t ⟨j, by omega⟩, hf''_eq,
    ← map_tschirnhausCoeffForm ι₂ hf']
  interval_cases j
  · exact eval_sum_map_eq_zero ι₂ b (fun x ↦ by
      rw [eval_tschirnhausCoeffForm hf']
      exact (hW0 _ (W.sum_mem fun a _ ↦ W.smul_mem (x a) (hbW a))).1) z
  · exact eval_sum_map_eq_zero ι₂ b (fun x ↦ by
      rw [eval_tschirnhausCoeffForm hf']
      exact (hW0 _ (W.sum_mem fun a _ ↦ W.smul_mem (x a) (hbW a))).2.1) z
  · exact eval_sum_map_eq_zero ι₂ b (fun x ↦ by
      rw [eval_tschirnhausCoeffForm hf']
      exact (hW0 _ (W.sum_mem fun a _ ↦ W.smul_mem (x a) (hbW a))).2.2) z
  · rwa [map_linearSubst, eval_linearSubst] at hz₄
  · rwa [map_linearSubst, eval_linearSubst] at hz₅

end ChebotarevPlane

section ErrataCounterexamples

/-- **Errata Counterexample for Lemma 1 (`main.tex:229, 312`)**: the homogeneous quadratic forms
$Q_1 = x_0 x_1 - x_2^2$ and $Q_2 = x_0 x_1 - 2 x_2^2$ in $K[x_0, x_1, x_2]$ share the nonzero
generator $(1, 0, 0)$, yet have no common point on the affine plane $x_2 = 1$. -/
theorem errata_lemma1_affine_plane_empty {K : Type*} [Field K] :
    let Q₁ : MvPolynomial (Fin 3) K := MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2
    let Q₂ : MvPolynomial (Fin 3) K :=
      MvPolynomial.X 0 * MvPolynomial.X 1 - 2 * MvPolynomial.X 2 ^ 2
    Q₁.IsHomogeneous 2 ∧ Q₂.IsHomogeneous 2 ∧
      (![(1 : K), 0, 0] : Fin 3 → K) ≠ 0 ∧
      MvPolynomial.eval ![1, 0, 0] Q₁ = 0 ∧ MvPolynomial.eval ![1, 0, 0] Q₂ = 0 ∧
      ¬ ∃ x y : K, MvPolynomial.eval ![x, y, 1] Q₁ = 0 ∧ MvPolynomial.eval ![x, y, 1] Q₂ = 0 := by
  dsimp only
  have hX01 : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 3) K).IsHomogeneous 2 :=
    (MvPolynomial.isHomogeneous_X K 0).mul (MvPolynomial.isHomogeneous_X K 1)
  have hX2 : ((MvPolynomial.X 2 : MvPolynomial (Fin 3) K) ^ 2).IsHomogeneous 2 :=
    (MvPolynomial.isHomogeneous_X K 2).pow 2
  have h2X2 : (2 * (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) ^ 2).IsHomogeneous 2 := by
    rw [two_mul]; exact hX2.add hX2
  refine ⟨hX01.sub hX2, hX01.sub h2X2, fun h ↦ one_ne_zero (congrFun h 0), by simp, by simp, ?_⟩
  rintro ⟨x, y, h1, h2⟩
  simp only [map_sub, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, one_pow, mul_one] at h1 h2
  exact one_ne_zero (by linear_combination h1 - h2 : (1 : K) = 0)

/-- **Errata Counterexample for Lemma 2, Step 2 (`main.tex:229, 346`)**: the homogeneous quadratic
and cubic forms $\varphi_2 = x_0 x_1 - x_2^2$ and
$\varphi_3 = x_0 (x_0 x_1 - x_2^2) + x_2^3$ in $K[x_0, x_1, x_2]$ share the nonzero generator
$(1, 0, 0)$, yet have no common point on the affine plane $x_2 = 1$. -/
theorem errata_lemma2_affine_plane_empty {K : Type*} [Field K] :
    let φ₂ : MvPolynomial (Fin 3) K := MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2
    let φ₃ : MvPolynomial (Fin 3) K :=
      MvPolynomial.X 0 * (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2) +
        MvPolynomial.X 2 ^ 3
    φ₂.IsHomogeneous 2 ∧ φ₃.IsHomogeneous 3 ∧
      (![(1 : K), 0, 0] : Fin 3 → K) ≠ 0 ∧
      MvPolynomial.eval ![1, 0, 0] φ₂ = 0 ∧ MvPolynomial.eval ![1, 0, 0] φ₃ = 0 ∧
      ¬ ∃ x y : K, MvPolynomial.eval ![x, y, 1] φ₂ = 0 ∧ MvPolynomial.eval ![x, y, 1] φ₃ = 0 := by
  dsimp only
  have hφ₂ : (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2 :
      MvPolynomial (Fin 3) K).IsHomogeneous 2 :=
    ((MvPolynomial.isHomogeneous_X K 0).mul (MvPolynomial.isHomogeneous_X K 1)).sub
      ((MvPolynomial.isHomogeneous_X K 2).pow 2)
  have hφ₃ : (MvPolynomial.X 0 * (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2) +
      MvPolynomial.X 2 ^ 3 : MvPolynomial (Fin 3) K).IsHomogeneous 3 := by
    have hmul : (MvPolynomial.X 0 * (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2) :
        MvPolynomial (Fin 3) K).IsHomogeneous 3 :=
      (MvPolynomial.isHomogeneous_X K 0).mul hφ₂
    exact hmul.add ((MvPolynomial.isHomogeneous_X K 2).pow 3)
  refine ⟨hφ₂, hφ₃, fun h ↦ one_ne_zero (congrFun h 0), by simp, by simp, ?_⟩
  rintro ⟨x, y, h2, h3⟩
  simp only [map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, one_pow] at h2 h3
  exact one_ne_zero (by linear_combination h3 - x * h2 : (1 : K) = 0)

/-- **Errata Counterexample for Lemma 2, Step 1 (`main.tex:229, 322`)**: the homogeneous cubic
cone $P = x_4^3$ in $K[x_0, \dots, x_4]$ vanishes identically on a $2$-dimensional subspace, yet
has empty intersection with the affine hyperplane $x_4 = 1$. -/
theorem errata_lemma2_hyperplane_slice_empty {K : Type*} [Field K] :
    let P : MvPolynomial (Fin 5) K := (MvPolynomial.X 4 : MvPolynomial (Fin 5) K) ^ 3
    P.IsHomogeneous 3 ∧
      (∃ W : Submodule K (Fin 5 → K),
        Module.finrank K W = 2 ∧ ∀ v ∈ W, MvPolynomial.eval v P = 0) ∧
      ¬ ∃ x₀ x₁ x₂ x₃ : K, MvPolynomial.eval ![x₀, x₁, x₂, x₃, 1] P = 0 := by
  dsimp only
  refine ⟨(MvPolynomial.isHomogeneous_X K 4).pow 3, ?_, ?_⟩
  · let e₀ : Fin 5 → K := ![1, 0, 0, 0, 0]
    let e₁ : Fin 5 → K := ![0, 1, 0, 0, 0]
    have he₀ : e₀ ≠ 0 := fun h ↦ one_ne_zero (congrFun h (0 : Fin 5))
    have he₁ : e₁ ≠ 0 := fun h ↦ one_ne_zero (congrFun h (1 : Fin 5))
    have hnot : e₀ ∉ (K ∙ e₁) := by
      intro hmem
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have hc0 := congrFun hc (0 : Fin 5)
      simp [e₀, e₁] at hc0
    refine ⟨(K ∙ e₀) ⊔ (K ∙ e₁), finrank_sup_span_pair he₀ he₁ hnot, fun v hv ↦ ?_⟩
    obtain ⟨u₀, hu₀, u₁, hu₁, rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₀
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
    simp [e₀, e₁]
  · rintro ⟨x₀, x₁, x₂, x₃, h⟩
    simp at h

end ErrataCounterexamples

end Papers.arxiv_2107_01006

end
