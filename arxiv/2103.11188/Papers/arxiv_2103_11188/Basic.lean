module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabella Panaccione, "Attaining Sudan's
   decoding radius with no genus penalty for algebraic geometry codes", arXiv:2103.11188 (v2),
   https://arxiv.org/abs/2103.11188. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11188.Defs

/-!
# Ambient Decoding Framework, Direct-Sum Splittings, and Power Locator Spaces

This module formalizes the shared ambient evaluation-space and direct-sum splitting framework of
Sections 2.1, 3.1, and 4.1 of Isabella Panaccione, *"Attaining Sudan's decoding radius with no
genus penalty for algebraic geometry codes"* (`arXiv:2103.11188v2`).

## Main declarations

- `Papers.arxiv_2103_11188.surjective_goppaEvalLinearMap_of_dim_canonical_sub_eq_zero`,
  `Papers.arxiv_2103_11188.exists_ambientDivisor`,
  `Papers.arxiv_2103_11188.exists_interpolationSubspace`: ambient divisor `G' ≥ G` with
  `(W + D - G').dim = 0` and evaluation isomorphism `V ≃ₗ[k] (ι → k)`.
- `Papers.arxiv_2103_11188.inf_add_nsmul_sub_goppaEvalDivisor`,
  `Papers.arxiv_2103_11188.disjoint_riemannRochSpace_of_degree_lt`,
  `Papers.arxiv_2103_11188.IsAmbientSplitting`,
  `Papers.arxiv_2103_11188.exists_ambientSplitting`,
  `Papers.arxiv_2103_11188.IsAmbientSplitting.finrank_eq_of_nonspecial`: direct-sum splittings
  `L(F + m • G') = L(F + m • G) ⊕ L(F + m • G' - D) ⊕ Z_m` and nonspecial dimension formula for
  `Z_m`.
- `Papers.arxiv_2103_11188.projErrorSummand`,
  `Papers.arxiv_2103_11188.projComplSummand`,
  `Papers.arxiv_2103_11188.mulPowLinearMap`,
  `Papers.arxiv_2103_11188.locatorStepSpace`,
  `Papers.arxiv_2103_11188.powerLocatorSpace`,
  `Papers.arxiv_2103_11188.locatorGap`: projections `π` and `π_{Z_m}`, multiplication maps
  `δ_{y^m}`, candidate locator spaces `S_m(F)` and `S(F)`, dimension lower bound
  `ℓ(F) ≤ dim S(F) + ∑ dim Z_m`, and gap `Δ(F) = dim S(F) - ℓ(F - D_e)`.

## Source correspondence

- `ms.tex` (`arXiv:2103.11188v2`):
  - Section 2.1 (`ms.tex:310–349`): `exists_ambientDivisor`, `exists_interpolationSubspace`,
    `IsAmbientSplitting`, `projErrorSummand`, `mulPowLinearMap`.
  - Section 3.1 (`ms.tex:543–588`):
    `IsAmbientSplitting.finrank_eq_of_nonspecial`, `locatorStepSpace`, `powerLocatorSpace`.
  - Section 4.1 (`ms.tex:818–877`): `projComplSummand`,
    `finrank_le_finrank_powerLocatorSpace_add_sum`.

## Formalization Notes

See `Papers/arxiv_2103_11188/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2103_11188/Errata.lean` for the Section 4 statement repairs in
`\label{lem:dimZ>2}`, and `\label{def:Kyi}`.
-/

public section

namespace Papers.arxiv_2103_11188

open scoped BigOperators
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Divisor

section AmbientFramework

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]

private lemma finiteDimensional_of_le_rr (hF : IsFunctionField k F) {D : Divisor k F}
    {S : Submodule k F} (hS : S ≤ riemannRochSpace D) : FiniteDimensional k S := by
  have := finiteDimensional_riemannRochSpace hF D
  exact Module.Finite.of_injective (Submodule.inclusion hS) (Submodule.inclusion_injective hS)

/-- If `(W + D - G').dim = 0` for a canonical divisor `W`, then `G' - D` is nonspecial
(`Ω(G' - D) = ⊥`), `n + g - 1 ≤ deg G'`, and `L(G') → (ι → k)` is surjective. -/
theorem surjective_goppaEvalLinearMap_of_dim_canonical_sub_eq_zero (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {W G' : Divisor k F} (hW : W.IsRiemannRochDivisor (genus k F))
    (hG' : ∀ i, G'.coeff (P i) = 0)
    (hdim : (W + goppaEvalDivisor P - G').dim = 0) :
    weilDifferentialFiltration (G' - goppaEvalDivisor P) = ⊥ ∧
      (Fintype.card ι : ℤ) + (genus k F : ℤ) - 1 ≤ G'.degree ∧
      Function.Surjective (goppaEvalLinearMap hP hG') := by
  have hsub : W - (G' - goppaEvalDivisor P) = W + goppaEvalDivisor P - G' := by abel
  have hisp : Divisor.indexOfSpecialty (G' - goppaEvalDivisor P) = 0 := by
    rw [hW.indexOfSpecialty_eq hF hex, hsub, hdim, Nat.cast_zero]
  have hbot : weilDifferentialFiltration (G' - goppaEvalDivisor P) = ⊥ :=
    (weilDifferentialFiltration_eq_bot_iff_indexOfSpecialty_eq_zero hF hex _).mpr hisp
  have hdegW : W.degree = 2 * (genus k F : ℤ) - 2 := hW.degree_eq hF hex
  have hrr := degree_sub_genus_add_one_le_dim hF (W + goppaEvalDivisor P - G')
  rw [hdim, Nat.cast_zero, map_sub, map_add, hdegW, degree_goppaEvalDivisor hP] at hrr
  have hdegG' : (Fintype.card ι : ℤ) + (genus k F : ℤ) - 1 ≤ G'.degree := by omega
  have hdiff0 : goppaDiffCode P G' = ⊥ := by
    rw [goppaDiffCode_def, LinearMap.range_eq_bot]
    ext ⟨ω, hω⟩ i
    rw [hbot] at hω
    subst hω
    simp
  have hrange : goppaEvalCode hP hG' = ⊤ := by
    rw [goppaEvalCode_eq_euclideanDual_goppaDiffCode hF hex hPinj hP hG', hdiff0,
      Submodule.euclideanDual_bot_eq_top]
  rw [goppaEvalCode_def] at hrange
  exact ⟨hbot, hdegG', LinearMap.range_eq_top.mp hrange⟩

/-- For any divisor `G` avoiding `P` and canonical divisor `W`, there exists an ambient divisor
`G' ≥ G` avoiding `P` such that `(W + D - G').dim = 0`. -/
theorem exists_ambientDivisor (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1) {W G : Divisor k F}
    (hW : W.IsRiemannRochDivisor (genus k F)) (hG : ∀ i, G.coeff (P i) = 0) :
    ∃ G' : Divisor k F, G ≤ G' ∧ (∀ i, G'.coeff (P i) = 0) ∧
      (W + goppaEvalDivisor P - G').dim = 0 := by
  classical
  have := TauCeti.Place.infinite hF
  obtain ⟨Q, hQ⟩ := Infinite.exists_notMem_finset (Finset.univ.image P)
  have hQne : ∀ i, Q ≠ P i := fun i h ↦
    hQ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)
  have hQdeg : 1 ≤ (Q.degree : ℤ) := by exact_mod_cast Q.one_le_degree_of_isFunctionField hF
  let m : ℕ := (max 0 (2 * (genus k F : ℤ) - 1 + Fintype.card ι - G.degree)).toNat
  let G' : Divisor k F := G + (m : ℤ) • WeilDivisor.ofPoint Q
  have hle : G ≤ G' := le_add_of_nonneg_right (nsmul_nonneg (WeilDivisor.ofPoint_nonneg Q) m)
  have hG'P : ∀ i, G'.coeff (P i) = 0 := fun i ↦ by
    rw [WeilDivisor.coeff_add, hG i, zero_add, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_ofPoint_of_ne (hQne i).symm, mul_zero]
  have hm : 2 * (genus k F : ℤ) - 1 + Fintype.card ι - G.degree ≤ m := by omega
  have hneg : (W + goppaEvalDivisor P - G').degree < 0 := by
    have hdegW : W.degree = 2 * (genus k F : ℤ) - 2 := hW.degree_eq hF hex
    have hmQ : (m : ℤ) ≤ (m : ℤ) * (Q.degree : ℤ) :=
      le_mul_of_one_le_right (Nat.cast_nonneg m) hQdeg
    rw [map_sub, map_add, hdegW, degree_goppaEvalDivisor hP,
      show G'.degree = G.degree + (m : ℤ) * (Q.degree : ℤ) by
        rw [map_add, map_zsmul, Divisor.degree_ofPoint, smul_eq_mul]]
    omega
  refine ⟨G', hle, hG'P, ?_⟩
  exact (Divisor.dim_eq_zero_iff_riemannRochSpace_eq_bot hF _).mpr
    (riemannRochSpace_eq_bot_of_degree_neg hF hneg)

/-- Existence of an interpolation subspace `V` with `L(G) ≤ V ≤ L(G')` such that evaluation at `P`
restricts to a linear isomorphism `V ≃ₗ[k] (ι → k)`. -/
theorem exists_interpolationSubspace (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {W G G' : Divisor k F} (hW : W.IsRiemannRochDivisor (genus k F))
    (hG : ∀ i, G.coeff (P i) = 0) (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G')
    (hGD : riemannRochSpace (G - goppaEvalDivisor P) = ⊥)
    (hdim : (W + goppaEvalDivisor P - G').dim = 0) :
    ∃ (V : Submodule k F) (hVG' : V ≤ riemannRochSpace G'),
      riemannRochSpace G ≤ V ∧
        Function.Bijective ((goppaEvalLinearMap hP hG').comp (Submodule.inclusion hVG')) := by
  have hsurj := (surjective_goppaEvalLinearMap_of_dim_canonical_sub_eq_zero hF hex hPinj hP hW
    hG' hdim).2.2
  let LG : Submodule k (riemannRochSpace G') :=
    (riemannRochSpace G).submoduleOf (riemannRochSpace G')
  let K : Submodule k (riemannRochSpace G') := LinearMap.ker (goppaEvalLinearMap hP hG')
  have hdisj : Disjoint LG K := by
    rw [Submodule.disjoint_def]
    intro x hxG hxK
    have hxK' : x ∈ LinearMap.ker (goppaEvalLinearMap hP hG') := hxK
    rw [ker_goppaEvalLinearMap hPinj hP hG'] at hxK'
    have hx : x.1 ∈ riemannRochSpace G ⊓ riemannRochSpace (G' - goppaEvalDivisor P) := ⟨hxG, hxK'⟩
    rw [← riemannRochSpace_inf] at hx
    have hinf : G ⊓ (G' - goppaEvalDivisor P) ≤ G - goppaEvalDivisor P := by
      intro Q
      by_cases hQ : ∃ i, P i = Q
      · obtain ⟨i, rfl⟩ := hQ
        change min (G.coeff (P i)) ((G' - goppaEvalDivisor P).coeff (P i)) ≤
          (G - goppaEvalDivisor P).coeff (P i)
        rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_sub, hG i, hG' i,
          coeff_goppaEvalDivisor_apply hPinj i]
        omega
      · push Not at hQ
        change min (G.coeff Q) ((G' - goppaEvalDivisor P).coeff Q) ≤
          (G - goppaEvalDivisor P).coeff Q
        rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_sub,
          coeff_goppaEvalDivisor_of_forall_ne fun i ↦ (hQ i).symm, sub_zero, sub_zero]
        exact min_le_left _ _
    have hx0 := riemannRochSpace_mono hinf hx
    rw [hGD, Submodule.mem_bot] at hx0
    exact Subtype.ext hx0
  obtain ⟨V₀, hLGle, hV₀compl⟩ := hdisj.exists_isCompl
  let V : Submodule k F := V₀.map (riemannRochSpace G').subtype
  have hVG' : V ≤ riemannRochSpace G' := Submodule.map_subtype_le _ V₀
  have hGV : riemannRochSpace G ≤ V := fun f hf ↦
    ⟨⟨f, riemannRochSpace_mono hGG' hf⟩, hLGle hf, rfl⟩
  refine ⟨V, hVG', hGV, ?_, ?_⟩
  · intro x y hxy
    have hxV₀ : (⟨x.1, hVG' x.2⟩ : riemannRochSpace G') ∈ V₀ := by
      obtain ⟨u, hu, hux⟩ := x.2
      exact (Subtype.ext hux : u = ⟨x.1, hVG' x.2⟩) ▸ hu
    have hyV₀ : (⟨y.1, hVG' y.2⟩ : riemannRochSpace G') ∈ V₀ := by
      obtain ⟨u, hu, huy⟩ := y.2
      exact (Subtype.ext huy : u = ⟨y.1, hVG' y.2⟩) ▸ hu
    have hker : (⟨x.1, hVG' x.2⟩ - ⟨y.1, hVG' y.2⟩ : riemannRochSpace G') ∈ K := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact hxy
    have h0 : (⟨x.1, hVG' x.2⟩ - ⟨y.1, hVG' y.2⟩ : riemannRochSpace G') = 0 :=
      hV₀compl.disjoint.le_bot ⟨sub_mem hxV₀ hyV₀, hker⟩
    exact Subtype.ext (sub_eq_zero.mp (congrArg Subtype.val h0))
  · intro v
    obtain ⟨f, rfl⟩ := hsurj v
    have htop : f ∈ V₀ ⊔ K := by rw [hV₀compl.sup_eq_top]; trivial
    obtain ⟨v₀, hv₀, k₀, hk₀, rfl⟩ := Submodule.mem_sup.mp htop
    refine ⟨⟨v₀.1, ⟨v₀, hv₀, rfl⟩⟩, ?_⟩
    change goppaEvalLinearMap hP hG' v₀ = goppaEvalLinearMap hP hG' (v₀ + k₀)
    rw [map_add, LinearMap.mem_ker.mp hk₀, add_zero]

/-- Explicit `V ≃ₗ[k] (ι → k)` linear equivalence and commutative triangle on `L(G)` corresponding
to `\label{fig:existing}` (`ms.tex:313–329`). -/
theorem exists_interpolationSubspace_equiv (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {W G G' : Divisor k F}
    (hW : W.IsRiemannRochDivisor (genus k F)) (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G')
    (hGD : riemannRochSpace (G - goppaEvalDivisor P) = ⊥)
    (hdim : (W + goppaEvalDivisor P - G').dim = 0) :
    ∃ (V : Submodule k F) (hVG' : V ≤ riemannRochSpace G') (hGV : riemannRochSpace G ≤ V)
      (e : V ≃ₗ[k] (ι → k)),
      (∀ v : V, e v = goppaEvalLinearMap hP hG' ⟨v.1, hVG' v.2⟩) ∧
        ∀ f : riemannRochSpace G, e ⟨f.1, hGV f.2⟩ = goppaEvalLinearMap hP hG f := by
  obtain ⟨V, hVG', hGV, hbij⟩ := exists_interpolationSubspace hF hex hPinj hP hW hG hG' hGG'
    hGD hdim
  let e : V ≃ₗ[k] (ι → k) :=
    LinearEquiv.ofBijective ((goppaEvalLinearMap hP hG').comp (Submodule.inclusion hVG')) hbij
  refine ⟨V, hVG', hGV, e, fun v ↦ rfl, fun f ↦ ?_⟩
  ext i
  dsimp only [e, LinearEquiv.ofBijective_apply, LinearMap.comp_apply, Submodule.inclusion_apply]
  rw [goppaEvalLinearMap_apply, goppaEvalLinearMap_apply]

/-- When `deg G < n` (strengthening `deg G ≤ n` in `ms.tex:308` so `L(G) ↪ C_L(D, G)` holds),
`L(G - D) = ⊥` and `exists_interpolationSubspace_equiv` applies automatically. -/
theorem exists_interpolationSubspace_of_degree_lt (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {W G G' : Divisor k F}
    (hW : W.IsRiemannRochDivisor (genus k F)) (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G') (hGdeg : G.degree < Fintype.card ι)
    (hdim : (W + goppaEvalDivisor P - G').dim = 0) :
    ∃ (V : Submodule k F) (hVG' : V ≤ riemannRochSpace G') (hGV : riemannRochSpace G ≤ V)
      (e : V ≃ₗ[k] (ι → k)),
      (∀ v : V, e v = goppaEvalLinearMap hP hG' ⟨v.1, hVG' v.2⟩) ∧
        ∀ f : riemannRochSpace G, e ⟨f.1, hGV f.2⟩ = goppaEvalLinearMap hP hG f := by
  have hGD : riemannRochSpace (G - goppaEvalDivisor P) = ⊥ := by
    apply riemannRochSpace_eq_bot_of_neg_deg hF
    rw [map_sub, degree_goppaEvalDivisor hP]
    omega
  exact exists_interpolationSubspace_equiv hF hex hPinj hP hW hG hG' hGG' hGD hdim

/-- Divisor lattice identity `(F₀ + m • G) ⊓ (F₀ + m • G' - D) = F₀ + m • G - D` when `G ≤ G'` and
both avoid `P`. -/
theorem inf_add_nsmul_sub_goppaEvalDivisor {P : ι → Place k F} (hPinj : Function.Injective P)
    (F₀ : Divisor k F) {G G' : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G') (m : ℕ) :
    (F₀ + m • G) ⊓ (F₀ + m • G' - goppaEvalDivisor P) = F₀ + m • G - goppaEvalDivisor P := by
  ext Q
  by_cases hQ : ∃ i, P i = Q
  · obtain ⟨i, rfl⟩ := hQ
    change min ((F₀ + m • G).coeff (P i)) ((F₀ + m • G' - goppaEvalDivisor P).coeff (P i)) =
      (F₀ + m • G - goppaEvalDivisor P).coeff (P i)
    rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_sub, WeilDivisor.coeff_add, WeilDivisor.coeff_add,
      WeilDivisor.coeff_nsmul, WeilDivisor.coeff_nsmul, hG i, hG' i,
      coeff_goppaEvalDivisor_apply hPinj i]
    omega
  · push Not at hQ
    change min ((F₀ + m • G).coeff Q) ((F₀ + m • G' - goppaEvalDivisor P).coeff Q) =
      (F₀ + m • G - goppaEvalDivisor P).coeff Q
    rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_sub,
      coeff_goppaEvalDivisor_of_forall_ne fun i ↦ (hQ i).symm, sub_zero, sub_zero,
      WeilDivisor.coeff_add, WeilDivisor.coeff_add, WeilDivisor.coeff_nsmul,
      WeilDivisor.coeff_nsmul]
    have hle : G.coeff Q ≤ G'.coeff Q := hGG' Q
    have hmle : (m : ℤ) * G.coeff Q ≤ (m : ℤ) * G'.coeff Q :=
      mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg m)
    exact min_eq_left (by omega)

/-- Intersection identity `L(F₀ + m • G) ⊓ L(F₀ + m • G' - D) = L(F₀ + m • G - D)`. -/
theorem riemannRochSpace_add_nsmul_inf_sub_goppaEvalDivisor {P : ι → Place k F}
    (hPinj : Function.Injective P) (F₀ : Divisor k F) {G G' : Divisor k F}
    (hG : ∀ i, G.coeff (P i) = 0) (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G') (m : ℕ) :
    riemannRochSpace (F₀ + m • G) ⊓ riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P) =
      riemannRochSpace (F₀ + m • G - goppaEvalDivisor P) := by
  rw [← riemannRochSpace_inf, inf_add_nsmul_sub_goppaEvalDivisor hPinj F₀ hG hG' hGG' m]

/-- Under `deg(F₀ + m • G) < n`, `L(F₀ + m • G)` and `L(F₀ + m • G' - D)` intersect trivially. -/
theorem disjoint_riemannRochSpace_of_degree_lt (hF : IsFunctionField k F) {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F}
    (hG : ∀ i, G.coeff (P i) = 0) (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G') {m : ℕ}
    (hdeg : (F₀ + m • G).degree < Fintype.card ι) :
    Disjoint (riemannRochSpace (F₀ + m • G))
      (riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P)) := by
  rw [disjoint_iff, riemannRochSpace_add_nsmul_inf_sub_goppaEvalDivisor hPinj F₀ hG hG' hGG' m]
  apply riemannRochSpace_eq_bot_of_degree_neg hF
  rw [map_sub, degree_goppaEvalDivisor hP]
  omega

/-- Predicate recording the direct-sum decomposition
`L(F₀ + m • G') = L(F₀ + m • G) ⊕ L(F₀ + m • G' - D) ⊕ Z`. -/
def IsAmbientSplitting (P : ι → Place k F) (F₀ G G' : Divisor k F) (m : ℕ)
    (Z : Submodule k F) : Prop :=
  Disjoint (riemannRochSpace (F₀ + m • G))
      (riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P)) ∧
    Disjoint
      (riemannRochSpace (F₀ + m • G) ⊔ riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P)) Z ∧
    (riemannRochSpace (F₀ + m • G) ⊔ riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P)) ⊔ Z =
      riemannRochSpace (F₀ + m • G')

/-- Unapplied definitional equality for `IsAmbientSplitting`. -/
theorem isAmbientSplitting_def (P : ι → Place k F) (F₀ G G' : Divisor k F) (m : ℕ)
    (Z : Submodule k F) :
    IsAmbientSplitting P F₀ G G' m Z =
      (Disjoint (riemannRochSpace (F₀ + m • G))
          (riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P)) ∧
        Disjoint
          (riemannRochSpace (F₀ + m • G) ⊔
            riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P)) Z ∧
        (riemannRochSpace (F₀ + m • G) ⊔
          riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P)) ⊔ Z =
          riemannRochSpace (F₀ + m • G')) :=
  (rfl)

/-- In `IsAmbientSplitting`, `Z` is a subspace of `L(F₀ + m • G')`. -/
theorem IsAmbientSplitting.le_riemannRochSpace {P : ι → Place k F} {F₀ G G' : Divisor k F}
    {m : ℕ} {Z : Submodule k F} (hZ : IsAmbientSplitting P F₀ G G' m Z) :
    Z ≤ riemannRochSpace (F₀ + m • G') := by
  rw [← hZ.2.2]
  exact le_sup_right

/-- Existence of a direct-sum complement `Z_m` inside `L(F₀ + m • G')` whenever `G ≤ G'` and
`deg(F₀ + m • G) < n`. -/
theorem exists_ambientSplitting (hF : IsFunctionField k F) {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F}
    (hG : ∀ i, G.coeff (P i) = 0) (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G') {m : ℕ}
    (hdeg : (F₀ + m • G).degree < Fintype.card ι) :
    ∃ Z : Submodule k F, IsAmbientSplitting P F₀ G G' m Z := by
  have hdisj := disjoint_riemannRochSpace_of_degree_lt hF hPinj hP hG hG' hGG' hdeg
  let S : Submodule k F :=
    riemannRochSpace (F₀ + m • G) ⊔ riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P)
  have hSle : S ≤ riemannRochSpace (F₀ + m • G') := by
    refine sup_le (riemannRochSpace_mono ?_)
      (riemannRochSpace_mono (sub_le_self _ (goppaEvalDivisor_nonneg P)))
    exact add_le_add_right (nsmul_le_nsmul_right hGG' m) F₀
  let S₀ : Submodule k (riemannRochSpace (F₀ + m • G')) :=
    S.submoduleOf (riemannRochSpace (F₀ + m • G'))
  obtain ⟨Z₀, hZ₀⟩ := S₀.exists_isCompl
  let Z : Submodule k F := Z₀.map (riemannRochSpace (F₀ + m • G')).subtype
  refine ⟨Z, hdisj, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro x hxS ⟨z, hz, rfl⟩
    have hxS₀ : z ∈ S₀ := hxS
    have hz0 : z = 0 := hZ₀.disjoint.le_bot ⟨hxS₀, hz⟩
    simp [hz0]
  · refine le_antisymm (sup_le hSle (Submodule.map_subtype_le _ Z₀)) fun x hx ↦ ?_
    have htop : (⟨x, hx⟩ : riemannRochSpace (F₀ + m • G')) ∈ S₀ ⊔ Z₀ := by
      rw [hZ₀.sup_eq_top]; trivial
    obtain ⟨s, hs, z, hz, hsz⟩ := Submodule.mem_sup.mp htop
    have hx_eq : x = s.1 + z.1 := congrArg Subtype.val hsz.symm
    rw [hx_eq]
    exact Submodule.add_mem_sup hs ⟨z, hz, rfl⟩

/-- Dimension additivity `ℓ(F₀ + m • G') = ℓ(F₀ + m • G) + ℓ(F₀ + m • G' - D) + dim Z`. -/
theorem IsAmbientSplitting.finrank_add (hF : IsFunctionField k F) {P : ι → Place k F}
    {F₀ G G' : Divisor k F} {m : ℕ} {Z : Submodule k F}
    (hZ : IsAmbientSplitting P F₀ G G' m Z) :
    (F₀ + m • G).dim + (F₀ + m • G' - goppaEvalDivisor P).dim + Module.finrank k Z =
      (F₀ + m • G').dim := by
  have := finiteDimensional_riemannRochSpace hF (F₀ + m • G')
  have hleS : riemannRochSpace (F₀ + m • G) ⊔
      riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P) ≤ riemannRochSpace (F₀ + m • G') := by
    rw [← hZ.2.2]; exact le_sup_left
  have := finiteDimensional_of_le_rr hF hleS
  have := finiteDimensional_riemannRochSpace hF (F₀ + m • G)
  have := finiteDimensional_riemannRochSpace hF (F₀ + m • G' - goppaEvalDivisor P)
  have := finiteDimensional_of_le_rr hF hZ.le_riemannRochSpace
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq
    (riemannRochSpace (F₀ + m • G)) (riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P))
  rw [hZ.1.eq_bot, finrank_bot, add_zero, ← Divisor.dim_def, ← Divisor.dim_def] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq
    (riemannRochSpace (F₀ + m • G) ⊔ riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P)) Z
  rw [hZ.2.2, hZ.2.1.eq_bot, finrank_bot, add_zero, h1, ← Divisor.dim_def] at h2
  exact h2.symm

/-- Nonspecial dimension formula `dim Z = deg(D - F₀ - m • G) + g - 1` when `F₀ + m • G` and
`F₀ + m • G' - D` have degree `> 2g - 2`. -/
theorem IsAmbientSplitting.finrank_eq_of_nonspecial (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} {F₀ G G' : Divisor k F} {m : ℕ}
    {Z : Submodule k F} (hZ : IsAmbientSplitting P F₀ G G' m Z)
    (hnsG : 2 * (genus k F : ℤ) - 2 < (F₀ + m • G).degree)
    (hnsG' : 2 * (genus k F : ℤ) - 2 < (F₀ + m • G' - goppaEvalDivisor P).degree) :
    (Module.finrank k Z : ℤ) =
      (goppaEvalDivisor P - F₀ - m • G).degree + (genus k F : ℤ) - 1 := by
  have hsum := hZ.finrank_add hF
  have hnsTop : 2 * (genus k F : ℤ) - 2 < (F₀ + m • G').degree := by
    have h0 : 0 ≤ (goppaEvalDivisor P).degree := by
      rw [degree_goppaEvalDivisor_eq_sum]
      exact Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _
    rw [map_sub] at hnsG'
    omega
  have hd1 := dim_eq_degree_sub_genus_add_one hF hex hnsG
  have hd2 := dim_eq_degree_sub_genus_add_one hF hex hnsG'
  have hd3 := dim_eq_degree_sub_genus_add_one hF hex hnsTop
  have hcast : ((F₀ + m • G).dim : ℤ) + ((F₀ + m • G' - goppaEvalDivisor P).dim : ℤ) +
      (Module.finrank k Z : ℤ) = ((F₀ + m • G').dim : ℤ) := by exact_mod_cast hsum
  rw [hd1, hd2, hd3, map_sub] at hcast
  have hgoal : (goppaEvalDivisor P - F₀ - m • G).degree =
      (goppaEvalDivisor P).degree - (F₀ + m • G).degree := by
    rw [map_sub, map_sub, map_add]; ring
  rw [hgoal]
  omega

private lemma isCompl_error_and_code_sup_compl {P : ι → Place k F} {F₀ G G' : Divisor k F}
    {m : ℕ} {Z : Submodule k F} (hZ : IsAmbientSplitting P F₀ G G' m Z) :
    IsCompl
      ((riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P)).submoduleOf
        (riemannRochSpace (F₀ + m • G')))
      ((riemannRochSpace (F₀ + m • G) ⊔ Z).submoduleOf (riemannRochSpace (F₀ + m • G'))) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hxE hxGZ
    obtain ⟨g, hg, z, hz, hgz⟩ := Submodule.mem_sup.mp hxGZ
    change g + z = x.1 at hgz
    have hz_eq : z = x.1 - g := eq_sub_of_add_eq' hgz
    have hzS : z ∈ riemannRochSpace (F₀ + m • G) ⊔
        riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P) := by
      rw [hz_eq]
      exact sub_mem (Submodule.mem_sup_right hxE) (Submodule.mem_sup_left hg)
    have hz0 : z = 0 := hZ.2.1.le_bot ⟨hzS, hz⟩
    have hxg : x.1 = g := by rw [← hgz, hz0, add_zero]
    have hx0 : x.1 = 0 := hZ.1.le_bot ⟨hxg ▸ hg, hxE⟩
    exact Subtype.ext hx0
  · rw [codisjoint_iff]
    ext x
    simp only [Submodule.mem_top, iff_true]
    have hx : x.1 ∈ (riemannRochSpace (F₀ + m • G) ⊔
        riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P)) ⊔ Z := by
      rw [hZ.2.2]; exact x.2
    obtain ⟨s, hs, z, hz, hsz⟩ := Submodule.mem_sup.mp hx
    obtain ⟨g, hg, e, he, hge⟩ := Submodule.mem_sup.mp hs
    have hE_le : riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P) ≤
        riemannRochSpace (F₀ + m • G') := by
      rw [← hZ.2.2]; exact le_sup_of_le_left le_sup_right
    have hGZ_le : riemannRochSpace (F₀ + m • G) ⊔ Z ≤ riemannRochSpace (F₀ + m • G') := by
      refine sup_le ?_ hZ.le_riemannRochSpace
      rw [← hZ.2.2]; exact le_sup_of_le_left le_sup_left
    have hgz_mem : g + z ∈ riemannRochSpace (F₀ + m • G) ⊔ Z := Submodule.add_mem_sup hg hz
    have hx_eq : x = ⟨e, hE_le he⟩ + ⟨g + z, hGZ_le hgz_mem⟩ :=
      Subtype.ext (by change x.1 = e + (g + z); linear_combination -hsz - hge)
    rw [hx_eq]
    exact Submodule.add_mem_sup he hgz_mem

private lemma isCompl_code_sup_error_and_compl {P : ι → Place k F} {F₀ G G' : Divisor k F}
    {m : ℕ} {Z : Submodule k F} (hZ : IsAmbientSplitting P F₀ G G' m Z) :
    IsCompl
      ((riemannRochSpace (F₀ + m • G) ⊔
        riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P)).submoduleOf
        (riemannRochSpace (F₀ + m • G')))
      (Z.submoduleOf (riemannRochSpace (F₀ + m • G'))) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hxS hxZ
    exact Subtype.ext (hZ.2.1.le_bot ⟨hxS, hxZ⟩)
  · rw [codisjoint_iff]
    ext x
    simp only [Submodule.mem_top, iff_true]
    have hx : x.1 ∈ (riemannRochSpace (F₀ + m • G) ⊔
        riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P)) ⊔ Z := by
      rw [hZ.2.2]; exact x.2
    obtain ⟨s, hs, z, hz, hsz⟩ := Submodule.mem_sup.mp hx
    have hS_le : riemannRochSpace (F₀ + m • G) ⊔
        riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P) ≤
        riemannRochSpace (F₀ + m • G') := by rw [← hZ.2.2]; exact le_sup_left
    have hx_eq : x = ⟨s, hS_le hs⟩ + ⟨z, hZ.le_riemannRochSpace hz⟩ :=
      Subtype.ext (by change x.1 = s + z; linear_combination -hsz)
    rw [hx_eq]
    exact Submodule.add_mem_sup hs hz

/-- Projection `π : L(F₀ + m • G') →ₗ[k] L(F₀ + m • G' - D)` onto the second summand along
`L(F₀ + m • G) ⊕ Z`. -/
noncomputable def projErrorSummand {P : ι → Place k F} {F₀ G G' : Divisor k F} {m : ℕ}
    {Z : Submodule k F} (hZ : IsAmbientSplitting P F₀ G G' m Z) :
    riemannRochSpace (F₀ + m • G') →ₗ[k] riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P) :=
  have hE_le : riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P) ≤
      riemannRochSpace (F₀ + m • G') := by
    rw [← hZ.2.2]; exact le_sup_of_le_left le_sup_right
  (Submodule.submoduleOfEquivOfLe hE_le).toLinearMap.comp
    (Submodule.projectionOnto _ _ (isCompl_error_and_code_sup_compl hZ))

/-- On `L(F₀ + m • G) ⊕ L(F₀ + m • G' - D)`, `projErrorSummand` extracts the unique
`L(F₀ + m • G' - D)` component. -/
theorem projErrorSummand_eq_of_add {P : ι → Place k F} {F₀ G G' : Divisor k F} {m : ℕ}
    {Z : Submodule k F} (hZ : IsAmbientSplitting P F₀ G G' m Z)
    {x g h : F} (hx : x ∈ riemannRochSpace (F₀ + m • G'))
    (hg : g ∈ riemannRochSpace (F₀ + m • G))
    (hh : h ∈ riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P)) (hxgh : x = g + h) :
    (projErrorSummand hZ ⟨x, hx⟩ : F) = h := by
  have hE_le : riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P) ≤
      riemannRochSpace (F₀ + m • G') := by
    rw [← hZ.2.2]; exact le_sup_of_le_left le_sup_right
  have hG_le : riemannRochSpace (F₀ + m • G) ≤ riemannRochSpace (F₀ + m • G') := by
    rw [← hZ.2.2]; exact le_sup_of_le_left le_sup_left
  let gA : riemannRochSpace (F₀ + m • G') := ⟨g, hG_le hg⟩
  let hA : riemannRochSpace (F₀ + m • G') := ⟨h, hE_le hh⟩
  have hsplit : (⟨x, hx⟩ : riemannRochSpace (F₀ + m • G')) = gA + hA := Subtype.ext hxgh
  have hgGZ : gA ∈ (riemannRochSpace (F₀ + m • G) ⊔ Z).submoduleOf
      (riemannRochSpace (F₀ + m • G')) := Submodule.mem_sup_left hg
  have hhE : hA ∈ (riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P)).submoduleOf
      (riemannRochSpace (F₀ + m • G')) := hh
  let hc := isCompl_error_and_code_sup_compl hZ
  have hpr1 : Submodule.projectionOnto _ _ hc gA = 0 :=
    Submodule.projectionOnto_apply_right hc ⟨gA, hgGZ⟩
  have hpr2 : Submodule.projectionOnto _ _ hc hA = ⟨hA, hhE⟩ :=
    Submodule.projectionOnto_apply_left hc ⟨hA, hhE⟩
  rw [hsplit, map_add]
  dsimp [projErrorSummand]
  rw [hpr1, map_zero, Submodule.coe_zero, zero_add, hpr2]
  rfl

/-- Projection `π_Z : L(F₀ + m • G') →ₗ[k] Z` onto the complement `Z` along
`L(F₀ + m • G) ⊕ L(F₀ + m • G' - D)`. -/
noncomputable def projComplSummand {P : ι → Place k F} {F₀ G G' : Divisor k F} {m : ℕ}
    {Z : Submodule k F} (hZ : IsAmbientSplitting P F₀ G G' m Z) :
    riemannRochSpace (F₀ + m • G') →ₗ[k] Z :=
  (Submodule.submoduleOfEquivOfLe hZ.le_riemannRochSpace).toLinearMap.comp
    (Submodule.projectionOnto _ _ (isCompl_code_sup_error_and_compl hZ).symm)

@[simp]
theorem projComplSummand_eq_zero_iff {P : ι → Place k F} {F₀ G G' : Divisor k F} {m : ℕ}
    {Z : Submodule k F} (hZ : IsAmbientSplitting P F₀ G G' m Z)
    (x : riemannRochSpace (F₀ + m • G')) :
    projComplSummand hZ x = 0 ↔
      x.1 ∈
        riemannRochSpace (F₀ + m • G) ⊔ riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P) := by
  dsimp [projComplSummand]
  rw [LinearEquiv.map_eq_zero_iff, ← LinearMap.mem_ker,
    Submodule.ker_projectionOnto (isCompl_code_sup_error_and_compl hZ).symm]
  rfl

@[simp]
theorem projComplSummand_apply_mem_compl {P : ι → Place k F} {F₀ G G' : Divisor k F} {m : ℕ}
    {Z : Submodule k F} (hZ : IsAmbientSplitting P F₀ G G' m Z) {z : F} (hz : z ∈ Z) :
    (projComplSummand hZ ⟨z, hZ.le_riemannRochSpace hz⟩ : F) = z := by
  let zA : riemannRochSpace (F₀ + m • G') := ⟨z, hZ.le_riemannRochSpace hz⟩
  have hz' : zA ∈ Z.submoduleOf (riemannRochSpace (F₀ + m • G')) := hz
  let hc := (isCompl_code_sup_error_and_compl hZ).symm
  have hpr : Submodule.projectionOnto _ _ hc zA = ⟨zA, hz'⟩ :=
    Submodule.projectionOnto_apply_left hc ⟨zA, hz'⟩
  dsimp [projComplSummand]
  rw [hpr]
  rfl

/-- For every `x ∈ L(F₀ + m • G')`, `x - π_Z(x)` belongs to
`L(F₀ + m • G) ⊔ L(F₀ + m • G' - D)`. -/
theorem sub_projComplSummand_mem_sup {P : ι → Place k F} {F₀ G G' : Divisor k F} {m : ℕ}
    {Z : Submodule k F} (hZ : IsAmbientSplitting P F₀ G G' m Z)
    (x : riemannRochSpace (F₀ + m • G')) :
    x.1 - (projComplSummand hZ x : F) ∈
      riemannRochSpace (F₀ + m • G) ⊔ riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P) := by
  let z := projComplSummand hZ x
  have hsub : (⟨x.1 - z.1, sub_mem x.2 (hZ.le_riemannRochSpace z.2)⟩ :
      riemannRochSpace (F₀ + m • G')) = x - ⟨z.1, hZ.le_riemannRochSpace z.2⟩ := rfl
  rw [← projComplSummand_eq_zero_iff hZ ⟨x.1 - z.1, sub_mem x.2 (hZ.le_riemannRochSpace z.2)⟩,
    hsub, map_sub, sub_eq_zero]
  ext
  exact (projComplSummand_apply_mem_compl hZ z.2).symm

/-- Multiplication map `δ_{y^m} : L(F₀) →ₗ[k] L(F₀ + m • G')`, `Λ ↦ Λ * fy ^ m`. -/
noncomputable def mulPowLinearMap {G' : Divisor k F} {fy : F} (hfy : fy ∈ riemannRochSpace G')
    (m : ℕ) (F₀ : Divisor k F) :
    riemannRochSpace F₀ →ₗ[k] riemannRochSpace (F₀ + m • G') where
  toFun f := ⟨f.1 * fy ^ m, by
    have hpow : fy ^ m ∈ riemannRochSpace (m • G') := by
      simpa [natCast_zsmul] using pow_mem_riemannRochSpace_zsmul hfy m
    exact mul_mem_riemannRochSpace_add f.2 hpow⟩
  map_add' f g := Subtype.ext (add_mul f.1 g.1 (fy ^ m))
  map_smul' c f := Subtype.ext (by simp [Algebra.smul_def, mul_assoc])

@[simp]
theorem coe_mulPowLinearMap_apply {G' : Divisor k F} {fy : F} (hfy : fy ∈ riemannRochSpace G')
    (m : ℕ) (F₀ : Divisor k F) (f : riemannRochSpace F₀) :
    (mulPowLinearMap hfy m F₀ f : F) = f.1 * fy ^ m :=
  (rfl)

/-- `m`-th power candidate error-locator space
`S_m(F₀) = {f ∈ L(F₀) | f * fy ^ m ∈ L(F₀ + m • G) + L(F₀ + m • G' - D)}`. -/
noncomputable def locatorStepSpace (P : ι → Place k F) (G G' : Divisor k F) (fy : F) (m : ℕ)
    (F₀ : Divisor k F) : Submodule k F :=
  riemannRochSpace F₀ ⊓
    (riemannRochSpace (F₀ + m • G) ⊔ riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P)).comap
      (LinearMap.mulRight k (fy ^ m))

/-- Unapplied definitional equality for `locatorStepSpace`. -/
theorem locatorStepSpace_def (P : ι → Place k F) (G G' : Divisor k F) (fy : F) (m : ℕ)
    (F₀ : Divisor k F) :
    locatorStepSpace P G G' fy m F₀ =
      riemannRochSpace F₀ ⊓
        (riemannRochSpace (F₀ + m • G) ⊔
          riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P)).comap
          (LinearMap.mulRight k (fy ^ m)) :=
  (rfl)

@[simp]
theorem mem_locatorStepSpace_iff {P : ι → Place k F} {G G' : Divisor k F} {fy : F} {m : ℕ}
    {F₀ : Divisor k F} {f : F} :
    f ∈ locatorStepSpace P G G' fy m F₀ ↔
      f ∈ riemannRochSpace F₀ ∧
        f * fy ^ m ∈
          riemannRochSpace (F₀ + m • G) ⊔ riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P) :=
  (Iff.rfl)

/-- `S_m(F₀) ≤ L(F₀)`. -/
theorem locatorStepSpace_le_riemannRochSpace (P : ι → Place k F) (G G' : Divisor k F) (fy : F)
    (m : ℕ) (F₀ : Divisor k F) :
    locatorStepSpace P G G' fy m F₀ ≤ riemannRochSpace F₀ :=
  inf_le_left

/-- `S_m(F₀)` is finite-dimensional over `k`. -/
theorem finiteDimensional_locatorStepSpace (hF : IsFunctionField k F) (P : ι → Place k F)
    (G G' : Divisor k F) (fy : F) (m : ℕ) (F₀ : Divisor k F) :
    FiniteDimensional k (locatorStepSpace P G G' fy m F₀) :=
  finiteDimensional_of_le_rr hF (locatorStepSpace_le_riemannRochSpace P G G' fy m F₀)

/-- `S_m` is monotone with respect to divisor inequality `F₁ ≤ F₂`. -/
theorem locatorStepSpace_mono {P : ι → Place k F} {G G' : Divisor k F} {fy : F} {m : ℕ}
    {F₁ F₂ : Divisor k F} (hF₁₂ : F₁ ≤ F₂) :
    locatorStepSpace P G G' fy m F₁ ≤ locatorStepSpace P G G' fy m F₂ := by
  intro f ⟨hf1, hmul⟩
  refine ⟨riemannRochSpace_mono hF₁₂ hf1, ?_⟩
  exact sup_le_sup (riemannRochSpace_mono (add_le_add_left hF₁₂ (m • G)))
    (riemannRochSpace_mono (sub_le_sub_right (add_le_add_left hF₁₂ (m • G')) _)) hmul

/-- Projection characterization `f ∈ S_m(F₀) ↔ π_{Z_m}(δ_{y^m}(f)) = 0` for `f ∈ L(F₀)`. -/
theorem mem_locatorStepSpace_iff_projComplSummand_eq_zero {P : ι → Place k F}
    {F₀ G G' : Divisor k F} {fy : F} (hfy : fy ∈ riemannRochSpace G') {m : ℕ} {Z : Submodule k F}
    (hZ : IsAmbientSplitting P F₀ G G' m Z) {f : F} (hf : f ∈ riemannRochSpace F₀) :
    f ∈ locatorStepSpace P G G' fy m F₀ ↔
      projComplSummand hZ (mulPowLinearMap hfy m F₀ ⟨f, hf⟩) = 0 := by
  rw [mem_locatorStepSpace_iff, projComplSummand_eq_zero_iff hZ, coe_mulPowLinearMap_apply]
  exact and_iff_right hf

/-- Combined `ℓ`-power candidate error-locator space
`S(F₀) = L(F₀) ⊓ ⋂_{m = 1}^ℓ S_m(F₀)`. -/
noncomputable def powerLocatorSpace (P : ι → Place k F) (G G' : Divisor k F) (fy : F) (ℓ : ℕ)
    (F₀ : Divisor k F) : Submodule k F :=
  riemannRochSpace F₀ ⊓ ⨅ m ∈ Finset.Icc 1 ℓ, locatorStepSpace P G G' fy m F₀

/-- Unapplied definitional equality for `powerLocatorSpace`. -/
theorem powerLocatorSpace_def (P : ι → Place k F) (G G' : Divisor k F) (fy : F) (ℓ : ℕ)
    (F₀ : Divisor k F) :
    powerLocatorSpace P G G' fy ℓ F₀ =
      riemannRochSpace F₀ ⊓ ⨅ m ∈ Finset.Icc 1 ℓ, locatorStepSpace P G G' fy m F₀ :=
  (rfl)

/-- `S(F₀) ≤ L(F₀)` for all `ℓ : ℕ`. -/
theorem powerLocatorSpace_le_riemannRochSpace (P : ι → Place k F) (G G' : Divisor k F) (fy : F)
    (ℓ : ℕ) (F₀ : Divisor k F) :
    powerLocatorSpace P G G' fy ℓ F₀ ≤ riemannRochSpace F₀ :=
  inf_le_left

/-- `S(F₀)` is finite-dimensional over `k`. -/
theorem finiteDimensional_powerLocatorSpace (hF : IsFunctionField k F) (P : ι → Place k F)
    (G G' : Divisor k F) (fy : F) (ℓ : ℕ) (F₀ : Divisor k F) :
    FiniteDimensional k (powerLocatorSpace P G G' fy ℓ F₀) :=
  finiteDimensional_of_le_rr hF (powerLocatorSpace_le_riemannRochSpace P G G' fy ℓ F₀)

/-- For `1 ≤ ℓ`, `powerLocatorSpace P G G' fy ℓ F₀ = ⨅ m ∈ Finset.Icc 1 ℓ, S_m(F₀)`. -/
theorem powerLocatorSpace_eq_biInf_of_one_le (P : ι → Place k F) (G G' : Divisor k F) (fy : F)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (F₀ : Divisor k F) :
    powerLocatorSpace P G G' fy ℓ F₀ = ⨅ m ∈ Finset.Icc 1 ℓ, locatorStepSpace P G G' fy m F₀ := by
  refine inf_eq_right.mpr ?_
  exact (iInf₂_le 1 (Finset.mem_Icc.mpr ⟨le_rfl, hℓ⟩)).trans
    (locatorStepSpace_le_riemannRochSpace P G G' fy 1 F₀)

@[simp]
theorem powerLocatorSpace_one (P : ι → Place k F) (G G' : Divisor k F) (fy : F)
    (F₀ : Divisor k F) :
    powerLocatorSpace P G G' fy 1 F₀ = locatorStepSpace P G G' fy 1 F₀ := by
  rw [powerLocatorSpace_eq_biInf_of_one_le P G G' fy le_rfl F₀, Finset.Icc_self,
    Finset.iInf_singleton]

@[simp]
theorem powerLocatorSpace_two (P : ι → Place k F) (G G' : Divisor k F) (fy : F)
    (F₀ : Divisor k F) :
    powerLocatorSpace P G G' fy 2 F₀ =
      locatorStepSpace P G G' fy 1 F₀ ⊓ locatorStepSpace P G G' fy 2 F₀ := by
  rw [powerLocatorSpace_eq_biInf_of_one_le P G G' fy (by decide) F₀]
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc, Finset.iInf_insert, Finset.iInf_singleton]

/-- For `1 ≤ ℓ`, `powerLocatorSpace` is contained in `S_1(F₀)`. -/
theorem powerLocatorSpace_le_locatorStepSpace_one (P : ι → Place k F) (G G' : Divisor k F)
    (fy : F) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (F₀ : Divisor k F) :
    powerLocatorSpace P G G' fy ℓ F₀ ≤ locatorStepSpace P G G' fy 1 F₀ := by
  rw [powerLocatorSpace_eq_biInf_of_one_le P G G' fy hℓ F₀]
  exact iInf₂_le 1 (Finset.mem_Icc.mpr ⟨le_rfl, hℓ⟩)

/-- `powerLocatorSpace` is monotone in the divisor `F₀`. -/
theorem powerLocatorSpace_mono {P : ι → Place k F} {G G' : Divisor k F} {fy : F} (ℓ : ℕ)
    {F₁ F₂ : Divisor k F} (hF₁₂ : F₁ ≤ F₂) :
    powerLocatorSpace P G G' fy ℓ F₁ ≤ powerLocatorSpace P G G' fy ℓ F₂ :=
  inf_le_inf (riemannRochSpace_mono hF₁₂)
    (iInf₂_mono fun _ _ ↦ locatorStepSpace_mono hF₁₂)

/-- Membership in `powerLocatorSpace` for `1 ≤ ℓ`. -/
theorem mem_powerLocatorSpace_iff_of_one_le {P : ι → Place k F} {G G' : Divisor k F} {fy : F}
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {F₀ : Divisor k F} {f : F} :
    f ∈ powerLocatorSpace P G G' fy ℓ F₀ ↔
      ∀ m ∈ Finset.Icc 1 ℓ, f ∈ locatorStepSpace P G G' fy m F₀ := by
  rw [powerLocatorSpace_eq_biInf_of_one_le P G G' fy hℓ F₀]
  simp only [Submodule.mem_iInf]

/-- Dimension lower bound `ℓ(F₀) ≤ dim_k S(F₀) + ∑_{m=1}^ℓ dim_k Z_m` from the joint projection
`L(F₀) →ₗ[k] ∏_{m ∈ Icc 1 ℓ} Z_m`. -/
theorem finrank_le_finrank_powerLocatorSpace_add_sum (hF : IsFunctionField k F)
    {P : ι → Place k F} {F₀ G G' : Divisor k F} {fy : F} (hfy : fy ∈ riemannRochSpace G')
    {ℓ : ℕ} {Z : ℕ → Submodule k F}
    (hZ : ∀ m ∈ Finset.Icc 1 ℓ, IsAmbientSplitting P F₀ G G' m (Z m)) :
    F₀.dim ≤ Module.finrank k (powerLocatorSpace P G G' fy ℓ F₀) +
      ∑ m ∈ Finset.Icc 1 ℓ, Module.finrank k (Z m) := by
  have := finiteDimensional_riemannRochSpace hF F₀
  have := finiteDimensional_powerLocatorSpace hF P G G' fy ℓ F₀
  have hZfin : ∀ m : Finset.Icc 1 ℓ, FiniteDimensional k (Z m.1) := fun m ↦
    finiteDimensional_of_le_rr hF (hZ m.1 m.2).le_riemannRochSpace
  let Φ : riemannRochSpace F₀ →ₗ[k] ∀ m : Finset.Icc 1 ℓ, Z m.1 :=
    LinearMap.pi fun m ↦ (projComplSummand (hZ m.1 m.2)).comp (mulPowLinearMap hfy m.1 F₀)
  have hker : LinearMap.ker Φ =
      (powerLocatorSpace P G G' fy ℓ F₀).submoduleOf (riemannRochSpace F₀) := by
    ext f
    rw [LinearMap.mem_ker, funext_iff]
    simp only [Φ, LinearMap.pi_apply, LinearMap.comp_apply, Pi.zero_apply, Subtype.forall,
      Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply, powerLocatorSpace_def,
      Submodule.mem_inf, Submodule.mem_iInf, and_iff_right f.2]
    exact forall₂_congr fun m hm ↦
      (mem_locatorStepSpace_iff_projComplSummand_eq_zero hfy (hZ m hm) f.2).symm
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  have hker_dim : Module.finrank k (LinearMap.ker Φ) =
      Module.finrank k (powerLocatorSpace P G G' fy ℓ F₀) := by
    rw [hker]
    exact (Submodule.submoduleOfEquivOfLe
      (powerLocatorSpace_le_riemannRochSpace P G G' fy ℓ F₀)).finrank_eq
  have hcod_fin : FiniteDimensional k (∀ m : Finset.Icc 1 ℓ, Z m.1) := inferInstance
  have hrange_le : Module.finrank k (LinearMap.range Φ) ≤
      ∑ m ∈ Finset.Icc 1 ℓ, Module.finrank k (Z m) := by
    refine (Submodule.finrank_le (LinearMap.range Φ)).trans ?_
    rw [Module.finrank_pi_fintype, Finset.univ_eq_attach,
      ← Finset.sum_attach (Finset.Icc 1 ℓ) fun m ↦ Module.finrank k (Z m)]
  rw [← Divisor.dim_def] at hrn
  rw [hker_dim] at hrn
  omega

/-- Dimension gap `Δ(F₀) = dim_k S(F₀) - ℓ(F₀ - D_e)`. -/
noncomputable def locatorGap (P : ι → Place k F) (G G' : Divisor k F) (fy : F) (e : ι → k)
    (ℓ : ℕ) (F₀ : Divisor k F) : ℕ :=
  Module.finrank k (powerLocatorSpace P G G' fy ℓ F₀) - (F₀ - errorDivisor P e).dim

/-- Unapplied definitional equality for `locatorGap`. -/
theorem locatorGap_def (P : ι → Place k F) (G G' : Divisor k F) (fy : F) (e : ι → k) (ℓ : ℕ)
    (F₀ : Divisor k F) :
    locatorGap P G G' fy e ℓ F₀ =
      Module.finrank k (powerLocatorSpace P G G' fy ℓ F₀) - (F₀ - errorDivisor P e).dim :=
  (rfl)

/-- When `L(F₀ - D_e) ≤ S(F₀)`, `Δ(F₀) = 0` holds iff `S(F₀) = L(F₀ - D_e)`. -/
theorem locatorGap_eq_zero_iff (hF : IsFunctionField k F) {P : ι → Place k F}
    {G G' : Divisor k F} {fy : F} {e : ι → k} {ℓ : ℕ} {F₀ : Divisor k F}
    (hle : riemannRochSpace (F₀ - errorDivisor P e) ≤ powerLocatorSpace P G G' fy ℓ F₀) :
    locatorGap P G G' fy e ℓ F₀ = 0 ↔
      powerLocatorSpace P G G' fy ℓ F₀ = riemannRochSpace (F₀ - errorDivisor P e) := by
  have := finiteDimensional_powerLocatorSpace hF P G G' fy ℓ F₀
  have := finiteDimensional_riemannRochSpace hF (F₀ - errorDivisor P e)
  have hfinle : (F₀ - errorDivisor P e).dim ≤
      Module.finrank k (powerLocatorSpace P G G' fy ℓ F₀) := by
    rw [Divisor.dim_def]
    exact Submodule.finrank_mono hle
  rw [locatorGap_def, Nat.sub_eq_zero_iff_le]
  refine ⟨fun hge ↦ (Submodule.eq_of_le_of_finrank_eq hle ?_).symm, fun heq ↦ ?_⟩
  · rw [← Divisor.dim_def]; omega
  · rw [heq, Divisor.dim_def]

end AmbientFramework

end Papers.arxiv_2103_11188
