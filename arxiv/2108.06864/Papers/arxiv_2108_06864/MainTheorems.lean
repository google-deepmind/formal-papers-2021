module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew R. Linshaw, Bailin Song, "Standard
   monomials and invariant theory for arc spaces I: general linear group", arXiv:2108.06864,
   https://arxiv.org/abs/2108.06864, DOI: https://doi.org/10.1142/s021919972350013x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2108_06864.ClassicalInvariants

/-!
# Arc Space Invariant Theory for $\mathrm{GL}_h(K)$ (Lemma 4.6, Theorems 4.7 & 1.9, Corollary 1.10)

Main invariant-theoretic results of `arXiv:2108.06864v4` for $G = \mathrm{GL}_h(K)$ acting on the
arc space $J_\infty(V)$ of $V = W^{\oplus p} \oplus (W^*)^{\oplus q}$, proved under standard Lean
axioms:

1. **Localized arc slice (`lemma:equalGLinvariant` / Lemma 4.6)**:
   equivariant isomorphism `arcSliceEquiv` identifying $\mathfrak{B}^K_\Delta$ with
   $K[J_\infty(H)] \otimes_K K[J_\infty(\mathrm{GL}_h)]$, coinvariant equality
   $(\mathfrak{B}^K_\Delta)^{\mathrm{co}\,J_\infty(\mathrm{GL}_h)} = \mathfrak{C}^K_\Delta$
   over any commutative ring $K$ (`coinvariants_localizationAway_deltaPoly_eq_range`), and the
   fixed-point version over any infinite field $K$ (`lemma_4_6_equalGLinvariant`).
2. **Global arc invariant theorem (`thm:JGLinvariant` / Theorem 4.7)**:
   coinvariant characterization `arcCSubalgebra_eq_coinvariants` over any integral domain $K$ and
   $(\mathfrak{B}^K)^{\mathrm{GL}_h(K\llbracket t \rrbracket)} = \mathfrak{C}^K$ for arbitrary
   $p, q, h$ over any infinite field $K$ (`glArcFixedSubalgebra_eq_arcCSubalgebra`), via
   $\Delta$-saturation and $(p + h, q + h)$ padding retraction.
3. **Arc FFT, SFT, and standard monomial basis (`thm:main` / Theorem 1.9)**:
   generators $\{X^{(k)}_{ij}\}$, defining ideal $\mathfrak{R}[h + 1]$ of $(h + 1)$-minor
   derivatives (`ker_tildeQHom_eq_arcMinorIdeal`,
   `arcMinorIdeal_succ_eq_span_orderedMinors`), standard monomial $K$-basis
   `glArcFixedSubalgebraBasis`, and bundled `theorem_1_9_arc_invariants`.
4. **Quotient isomorphism (`cor:quotient` / Corollary 1.10)**:
   canonical arc-invariant comparison map `arcInvariantRingMap`, scheme morphism
   `arcInvariantSchemeMor : J_\infty(V) /\!\!/ J_\infty(G) \to J_\infty(V /\!\!/ G)`, and
   isomorphisms `arcInvariantRingEquiv`, `arcQuotientSchemeIso`, and `corollary_1_10_quotient`.
5. **Joint non-vacuity witness**:
   `nonvacuity_witness_all_main_theorems` over `AlgebraicClosure ℚ` at $p = q = 3, h = 2$.

## Main declarations

- `Papers.«arxiv-2108.06864».arcSliceEquiv`,
  `Papers.«arxiv-2108.06864».arcSliceEquiv_equivariant`,
  `Papers.«arxiv-2108.06864».coinvariants_localizationAway_deltaPoly_eq_range`,
  `Papers.«arxiv-2108.06864».lemma_4_6_equalGLinvariant`
- `Papers.«arxiv-2108.06864».arcCSubalgebra_eq_coinvariants`,
  `Papers.«arxiv-2108.06864».glArcFixedSubalgebra_eq_arcCSubalgebra`
- `Papers.«arxiv-2108.06864».ker_tildeQHom_eq_arcMinorIdeal`,
  `Papers.«arxiv-2108.06864».glArcFixedSubalgebraBasis`,
  `Papers.«arxiv-2108.06864».theorem_1_9_arc_invariants`
- `Papers.«arxiv-2108.06864».arcInvariantRingMap`,
  `Papers.«arxiv-2108.06864».arcInvariantRingEquiv`,
  `Papers.«arxiv-2108.06864».arcInvariantSchemeMor`,
  `Papers.«arxiv-2108.06864».arcQuotientSchemeIso`,
  `Papers.«arxiv-2108.06864».corollary_1_10_quotient`
- `Papers.«arxiv-2108.06864».nonvacuity_witness_all_main_theorems`

## Source correspondence

- Andrew R. Linshaw and Bailin Song, *Standard monomials and invariant theory for arc spaces I:
  general linear group*, `arXiv:2108.06864v4` (`main.tex`):
  - Section 4, Subsection 4.5 (`lemma:equalGLinvariant`, `thm:JGLinvariant`),
  - Section 1, Subsection 1.8 (`equ:invariantmap`, `equ:invariantringmap`, `thm:main`,
    `cor:quotient`), and Section 4 proof of `thm:main` and `cor:quotient`.
-/

public section

namespace Papers.arxiv_2108_06864

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct Matrix AlgebraicGeometry.Scheme.JetScheme Papers.arxiv_2108_06864

universe u

/-! ### 1. Localized arc slice trivialization (`lemma:equalGLinvariant` / Lemma 4.6) -/

section ArcSlice

private noncomputable def localAlgEquivArcMap {K A B : Type*} [CommRing K] [CommRing A]
    [Algebra K A] [CommRing B] [Algebra K B] (e : A ≃ₐ[K] B) :
    Algebra.ArcAlgebra K A ≃ₐ[K] Algebra.ArcAlgebra K B :=
  AlgEquiv.ofAlgHom (Algebra.ArcAlgebra.map e.toAlgHom) (Algebra.ArcAlgebra.map e.symm.toAlgHom)
    (by rw [← Algebra.ArcAlgebra.map_comp, (by ext x; simp :
      e.toAlgHom.comp e.symm.toAlgHom = .id K _), Algebra.ArcAlgebra.map_id])
    (by rw [← Algebra.ArcAlgebra.map_comp, (by ext x; simp :
      e.symm.toAlgHom.comp e.toAlgHom = .id K _), Algebra.ArcAlgebra.map_id])

@[simp] private lemma localAlgEquivArcMap_apply {K A B : Type*} [CommRing K] [CommRing A]
    [Algebra K A] [CommRing B] [Algebra K B] (e : A ≃ₐ[K] B) (x : Algebra.ArcAlgebra K A) :
    localAlgEquivArcMap e x = Algebra.ArcAlgebra.map e.toAlgHom x := rfl

@[simp] private lemma localAlgEquivArcMap_symm_apply {K A B : Type*} [CommRing K] [CommRing A]
    [Algebra K A] [CommRing B] [Algebra K B] (e : A ≃ₐ[K] B) (y : Algebra.ArcAlgebra K B) :
    (localAlgEquivArcMap e).symm y = Algebra.ArcAlgebra.map e.symm.toAlgHom y := rfl

private noncomputable def localAwayEquivOfAlgEquiv {K A B : Type*} [CommRing K] [CommRing A]
    [Algebra K A] [CommRing B] [Algebra K B] (e : A ≃ₐ[K] B) (r : A) :
    Localization.Away r ≃ₐ[K] Localization.Away (e r) :=
  AlgEquiv.ofAlgHom
    (Algebra.liftAwayAlgHom r ((IsScalarTower.toAlgHom K B _).comp e.toAlgHom)
      (by simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (e r)) (e r)))
    (Algebra.liftAwayAlgHom (e r) ((IsScalarTower.toAlgHom K A _).comp e.symm.toAlgHom)
      (by simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away r) r))
    (AlgHom.toRingHom_injective <| IsLocalization.ringHom_ext (Submonoid.powers (e r)) <|
      RingHom.ext fun p ↦ by simp)
    (AlgHom.toRingHom_injective <| IsLocalization.ringHom_ext (Submonoid.powers r) <|
      RingHom.ext fun p ↦ by simp)

@[simp] private lemma localAwayEquivOfAlgEquiv_algebraMap {K A B : Type*} [CommRing K]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] (e : A ≃ₐ[K] B) (r a : A) :
    localAwayEquivOfAlgEquiv e r (algebraMap A (Localization.Away r) a) =
      algebraMap B (Localization.Away (e r)) (e a) := by
  dsimp only [localAwayEquivOfAlgEquiv]
  rw [AlgEquiv.ofAlgHom_apply, Algebra.liftAwayAlgHom_algebraMap]
  rfl

private noncomputable def localAwayEquivOfEq {K A : Type*} [CommRing K] [CommRing A]
    [Algebra K A] {r s : A} (h : r = s) : Localization.Away r ≃ₐ[K] Localization.Away s :=
  AlgEquiv.ofAlgHom
    (Algebra.liftAwayAlgHom r (IsScalarTower.toAlgHom K A (Localization.Away s))
      (by rw [h]; exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away s) s))
    (Algebra.liftAwayAlgHom s (IsScalarTower.toAlgHom K A (Localization.Away r))
      (by rw [← h]; exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away r) r))
    (AlgHom.toRingHom_injective <| IsLocalization.ringHom_ext (Submonoid.powers s) <|
      RingHom.ext fun p ↦ by simp)
    (AlgHom.toRingHom_injective <| IsLocalization.ringHom_ext (Submonoid.powers r) <|
      RingHom.ext fun p ↦ by simp)

@[simp] private lemma localAwayEquivOfEq_algebraMap {K A : Type*} [CommRing K] [CommRing A]
    [Algebra K A] {r s : A} (h : r = s) (a : A) :
    localAwayEquivOfEq (K := K) h (algebraMap A (Localization.Away r) a) =
      algebraMap A (Localization.Away s) a := by
  dsimp only [localAwayEquivOfEq]
  rw [AlgEquiv.ofAlgHom_apply, Algebra.liftAwayAlgHom_algebraMap]
  rfl

private lemma arcAlgebraBaseBPolyEquiv_comp_ofBaseAlgHom (K : Type*) [CommRing K] (p q h : ℕ) :
    (arcAlgebraBaseBPolyEquiv K p q h).toAlgHom.comp
        (Algebra.ArcAlgebra.ofBaseAlgHom K (BaseBPoly K p q h)) = baseToArcBHom K p q h := by
  apply MvPolynomial.algHom_ext; rintro (⟨i, l⟩ | ⟨j, l⟩)
  · rw [AlgHom.comp_apply, Algebra.ArcAlgebra.ofBaseAlgHom_apply, ← baseA_def,
      AlgEquiv.coe_toAlgHom, arcAlgebraBaseBPolyEquiv_arcGen_baseA, baseToArcBHom_baseA]
  · rw [AlgHom.comp_apply, Algebra.ArcAlgebra.ofBaseAlgHom_apply, ← baseB_def,
      AlgEquiv.coe_toAlgHom, arcAlgebraBaseBPolyEquiv_arcGen_baseB, baseToArcBHom_baseB]

@[simp, grind =]
theorem arcAlgebraBaseBPolyEquiv_arcGen_baseDeltaPoly (K : Type*) [CommRing K]
    {p q h : ℕ} (hp : h ≤ p) (hq : h ≤ q) :
    arcAlgebraBaseBPolyEquiv K p q h
        (Algebra.ArcAlgebra.arcGen K (BaseBPoly K p q h) 0 (baseDeltaPoly K hp hq)) =
      deltaPoly K hp hq := by
  rw [← Algebra.ArcAlgebra.ofBaseAlgHom_apply]
  change (arcAlgebraBaseBPolyEquiv K p q h).toAlgHom
      (Algebra.ArcAlgebra.ofBaseAlgHom K (BaseBPoly K p q h) (baseDeltaPoly K hp hq)) = _
  rw [← AlgHom.comp_apply, arcAlgebraBaseBPolyEquiv_comp_ofBaseAlgHom, baseToArcBHom_baseDeltaPoly]

theorem deltaPoly_mem_arcCSubalgebra (K : Type*) [CommRing K] {p q h : ℕ}
    (hp : h ≤ p) (hq : h ≤ q) :
    deltaPoly K hp hq ∈ arcCSubalgebra K p q h := by
  by_cases hh : 1 ≤ h
  · rw [deltaPoly_of_one_le K hh hp hq, arcCSubalgebra_def]
    exact ⟨quotEvalMinorWord K p q h [topMinorSeq hh hp hq], rfl⟩
  · have hh0 : h = 0 := by omega
    subst hh0; rw [deltaPoly_zero]
    exact (arcCSubalgebra K p q 0).one_mem

theorem deltaPoly_mem_coinvariants (K : Type*) [CommRing K] {p q h : ℕ}
    (hp : h ≤ p) (hq : h ≤ q) :
    deltaPoly K hp hq ∈
      TauCeti.ComoduleAlgebra.coinvariants K (ArcGLHopf K h) (ArcBPoly K p q h) :=
  arcCSubalgebra_le_coinvariants K p q h (deltaPoly_mem_arcCSubalgebra K hp hq)

private lemma symm_arcBPolyEquiv_deltaPoly {K : Type*} [CommRing K] {p q h : ℕ}
    (hp : h ≤ p) (hq : h ≤ q) :
    (arcAlgebraBaseBPolyEquiv K p q h).symm (deltaPoly K hp hq) =
      Algebra.ArcAlgebra.arcGen K (BaseBPoly K p q h) 0 (baseDeltaPoly K hp hq) := by
  apply (arcAlgebraBaseBPolyEquiv K p q h).injective
  rw [AlgEquiv.apply_symm_apply, arcAlgebraBaseBPolyEquiv_arcGen_baseDeltaPoly]

/-- Equivariant arc localized slice isomorphism
$\mathfrak{B}^K_\Delta \simeq_K K[J_\infty(H)] \otimes_K K[J_\infty(\mathrm{GL}_h)]$. -/
noncomputable def arcSliceEquiv (K : Type*) [CommRing K] {p q h : ℕ} (hp : h ≤ p) (hq : h ≤ q) :
    Localization.Away (deltaPoly K hp hq) ≃ₐ[K]
      Algebra.ArcAlgebra K (BaseSliceRing K p hq) ⊗[K] ArcGLHopf K h :=
  let eB := arcAlgebraBaseBPolyEquiv K p q h
  let δ₀ := baseDeltaPoly K hp hq
  (localAwayEquivOfAlgEquiv eB.symm (deltaPoly K hp hq)).trans <|
    (localAwayEquivOfEq (symm_arcBPolyEquiv_deltaPoly hp hq)).trans <|
      (arcAlgebraLocalizationAwayEquiv K (BaseBPoly K p q h) δ₀).symm.trans <|
        (localAlgEquivArcMap (baseSliceEquiv K hp hq)).trans
          (Algebra.ArcAlgebra.tensorProductEquiv K (BaseSliceRing K p hq)
            (TauCeti.GeneralLinear.coordinateHopfAlgebra K h))

private lemma arcSliceEquiv_algebraMap_equiv (K : Type*) [CommRing K] {p q h : ℕ}
    (hp : h ≤ p) (hq : h ≤ q) :
    (arcSliceEquiv K hp hq).toAlgHom.comp
        ((IsScalarTower.toAlgHom K (ArcBPoly K p q h)
          (Localization.Away (deltaPoly K hp hq))).comp
          (arcAlgebraBaseBPolyEquiv K p q h).toAlgHom) =
      (Algebra.ArcAlgebra.tensorProductEquiv K (BaseSliceRing K p hq)
          (TauCeti.GeneralLinear.coordinateHopfAlgebra K h)).toAlgHom.comp
        (Algebra.ArcAlgebra.map ((baseSliceEquiv K hp hq).toAlgHom.comp
          (IsScalarTower.toAlgHom K (BaseBPoly K p q h)
            (Localization.Away (baseDeltaPoly K hp hq))))) := by
  apply AlgHom.ext; intro a
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, IsScalarTower.toAlgHom_apply,
    arcSliceEquiv, AlgEquiv.trans_apply, localAwayEquivOfAlgEquiv_algebraMap,
    localAwayEquivOfEq_algebraMap, arcAlgebraLocalizationAwayEquiv_symm_algebraMap,
    localAlgEquivArcMap_apply, Algebra.ArcAlgebra.map_comp, AlgEquiv.symm_apply_apply]

private lemma tensor_map_assoc_symm_compat {k A B C : Type*} [CommRing k] [CommRing A]
    [Algebra k A] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C] :
    (Algebra.TensorProduct.map (Algebra.ArcAlgebra.tensorProductEquiv k A B).toAlgHom
        (.id k (Algebra.ArcAlgebra k C))).comp
        ((Algebra.ArcAlgebra.tensorProductEquiv k (A ⊗[k] B) C).toAlgHom.comp
          (Algebra.ArcAlgebra.map (Algebra.TensorProduct.assoc k k k A B C).symm.toAlgHom)) =
      (Algebra.TensorProduct.assoc k k k (Algebra.ArcAlgebra k A) (Algebra.ArcAlgebra k B)
          (Algebra.ArcAlgebra k C)).symm.toAlgHom.comp
        ((Algebra.TensorProduct.map (.id k (Algebra.ArcAlgebra k A))
            (Algebra.ArcAlgebra.tensorProductEquiv k B C).toAlgHom).comp
          (Algebra.ArcAlgebra.tensorProductEquiv k A (B ⊗[k] C)).toAlgHom) := by
  have h1 := Algebra.ArcAlgebra.assoc_comp_tensorProductEquiv (k := k) (A := A) (B := B) (C := C)
  have h2 := congr_arg
    (fun φ : Algebra.ArcAlgebra k ((A ⊗[k] B) ⊗[k] C) →ₐ[k]
        Algebra.ArcAlgebra k A ⊗[k] (Algebra.ArcAlgebra k B ⊗[k] Algebra.ArcAlgebra k C) ↦
      ((Algebra.TensorProduct.assoc k k k (Algebra.ArcAlgebra k A) (Algebra.ArcAlgebra k B)
        (Algebra.ArcAlgebra k C)).symm.toAlgHom.comp φ).comp
        (Algebra.ArcAlgebra.map (Algebra.TensorProduct.assoc k k k A B C).symm.toAlgHom)) h1
  have hassocL : (Algebra.TensorProduct.assoc k k k (Algebra.ArcAlgebra k A)
      (Algebra.ArcAlgebra k B) (Algebra.ArcAlgebra k C)).symm.toAlgHom.comp
      (Algebra.TensorProduct.assoc k k k (Algebra.ArcAlgebra k A) (Algebra.ArcAlgebra k B)
        (Algebra.ArcAlgebra k C)).toAlgHom = .id k _ := by
    apply AlgHom.ext; intro x
    exact (Algebra.TensorProduct.assoc k k k (Algebra.ArcAlgebra k A)
      (Algebra.ArcAlgebra k B) (Algebra.ArcAlgebra k C)).symm_apply_apply x
  have hassocR : (Algebra.TensorProduct.assoc k k k A B C).toAlgHom.comp
      (Algebra.TensorProduct.assoc k k k A B C).symm.toAlgHom = .id k _ := by
    apply AlgHom.ext; intro x
    exact (Algebra.TensorProduct.assoc k k k A B C).apply_symm_apply x
  rw [← AlgHom.comp_assoc (Algebra.TensorProduct.assoc k k k (Algebra.ArcAlgebra k A)
      (Algebra.ArcAlgebra k B) (Algebra.ArcAlgebra k C)).symm.toAlgHom,
    hassocL, AlgHom.id_comp, AlgHom.comp_assoc] at h2
  rw [AlgHom.comp_assoc (Algebra.TensorProduct.assoc k k k (Algebra.ArcAlgebra k A)
      (Algebra.ArcAlgebra k B) (Algebra.ArcAlgebra k C)).symm.toAlgHom,
    AlgHom.comp_assoc (Algebra.TensorProduct.map (.id k (Algebra.ArcAlgebra k A))
      (Algebra.ArcAlgebra.tensorProductEquiv k B C).toAlgHom),
    AlgHom.comp_assoc (Algebra.ArcAlgebra.tensorProductEquiv k A (B ⊗[k] C)).toAlgHom,
    ← Algebra.ArcAlgebra.map_comp, hassocR,
    Algebra.ArcAlgebra.map_id (k := k) (A := A ⊗[k] (B ⊗[k] C)), AlgHom.comp_id] at h2
  exact h2

private lemma arc_tensor_coact_chase {k B₀ S H₀ : Type*} [CommRing k] [CommRing B₀] [Algebra k B₀]
    [CommRing S] [Algebra k S] [CommRing H₀] [Bialgebra k H₀]
    [TauCeti.ComoduleAlgebra k H₀ B₀] (φ₀ : B₀ →ₐ[k] S ⊗[k] H₀)
    (hbase_eq : (Algebra.TensorProduct.map φ₀ (.id k H₀)).comp
        (TauCeti.ComoduleAlgebra.coactAlgHom k H₀ B₀) =
      ((Algebra.TensorProduct.assoc k k k S H₀ H₀).symm.toAlgHom.comp
        (Algebra.TensorProduct.map (.id k S) (Bialgebra.comulAlgHom k H₀))).comp φ₀)
    (a : Algebra.ArcAlgebra k B₀) :
    (Algebra.TensorProduct.map (Algebra.ArcAlgebra.tensorProductEquiv k S H₀).toAlgHom
        (.id k (Algebra.ArcAlgebra k H₀)))
      ((Algebra.TensorProduct.map (Algebra.ArcAlgebra.map φ₀) (.id k (Algebra.ArcAlgebra k H₀)))
        (Algebra.ArcAlgebra.coactAlgHom k H₀ B₀ a)) =
    (Algebra.TensorProduct.assoc k k k (Algebra.ArcAlgebra k S) (Algebra.ArcAlgebra k H₀)
        (Algebra.ArcAlgebra k H₀)).symm.toAlgHom
      ((Algebra.TensorProduct.map (.id k (Algebra.ArcAlgebra k S))
          (Bialgebra.comulAlgHom k (Algebra.ArcAlgebra k H₀)))
        (Algebra.ArcAlgebra.tensorProductEquiv k S H₀ (Algebra.ArcAlgebra.map φ₀ a))) := by
  let H := Algebra.ArcAlgebra k H₀
  have hL1 : (Algebra.TensorProduct.map (Algebra.ArcAlgebra.map φ₀) (.id k H))
      ((Algebra.ArcAlgebra.tensorProductEquiv k B₀ H₀)
        (Algebra.ArcAlgebra.map (TauCeti.ComoduleAlgebra.coactAlgHom k H₀ B₀) a)) =
    (Algebra.ArcAlgebra.tensorProductEquiv k (S ⊗[k] H₀) H₀)
      (Algebra.ArcAlgebra.map (((Algebra.TensorProduct.assoc k k k S H₀ H₀).symm.toAlgHom.comp
        (Algebra.TensorProduct.map (.id k S) (Bialgebra.comulAlgHom k H₀))).comp φ₀) a) := by
    have hmid : (Algebra.TensorProduct.map (Algebra.ArcAlgebra.map φ₀) (.id k H)).comp
          (Algebra.ArcAlgebra.tensorProductEquiv k B₀ H₀).toAlgHom =
        (Algebra.ArcAlgebra.tensorProductEquiv k (S ⊗[k] H₀) H₀).toAlgHom.comp
          (Algebra.ArcAlgebra.map (Algebra.TensorProduct.map φ₀ (.id k H₀))) := by
      have hid : (.id k H : H →ₐ[k] H) = Algebra.ArcAlgebra.map (.id k H₀) :=
        (Algebra.ArcAlgebra.map_id (k := k) (A := H₀)).symm
      rw [hid]
      exact Algebra.ArcAlgebra.map_tensorProduct_comp_tensorProductEquiv φ₀ (.id k H₀)
    have h1' := DFunLike.congr_fun hmid
      (Algebra.ArcAlgebra.map (TauCeti.ComoduleAlgebra.coactAlgHom k H₀ B₀) a)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom]
      at h1'
    rw [← AlgHom.comp_apply (Algebra.ArcAlgebra.map (Algebra.TensorProduct.map φ₀ (.id k H₀))),
      ← Algebra.ArcAlgebra.map_comp _ (TauCeti.ComoduleAlgebra.coactAlgHom k H₀ B₀),
      hbase_eq] at h1'
    exact h1'
  have hL2 : (Algebra.TensorProduct.map
        (Algebra.ArcAlgebra.tensorProductEquiv k S H₀).toAlgHom (.id k H))
      ((Algebra.ArcAlgebra.tensorProductEquiv k (S ⊗[k] H₀) H₀)
        (Algebra.ArcAlgebra.map (((Algebra.TensorProduct.assoc k k k S H₀ H₀).symm.toAlgHom.comp
          (Algebra.TensorProduct.map (.id k S) (Bialgebra.comulAlgHom k H₀))).comp φ₀) a)) =
    (Algebra.TensorProduct.assoc k k k (Algebra.ArcAlgebra k S) H H).symm.toAlgHom
      ((Algebra.TensorProduct.map (.id k (Algebra.ArcAlgebra k S))
          (Algebra.ArcAlgebra.tensorProductEquiv k H₀ H₀).toAlgHom)
        ((Algebra.ArcAlgebra.tensorProductEquiv k S (H₀ ⊗[k] H₀))
          (Algebra.ArcAlgebra.map
            (Algebra.TensorProduct.map (.id k S) (Bialgebra.comulAlgHom k H₀))
            (Algebra.ArcAlgebra.map φ₀ a)))) := by
    have hsplit1 := DFunLike.congr_fun (Algebra.ArcAlgebra.map_comp
      ((Algebra.TensorProduct.assoc k k k S H₀ H₀).symm.toAlgHom.comp
        (Algebra.TensorProduct.map (.id k S) (Bialgebra.comulAlgHom k H₀))) φ₀) a
    have hsplit2 := DFunLike.congr_fun (Algebra.ArcAlgebra.map_comp
      (Algebra.TensorProduct.assoc k k k S H₀ H₀).symm.toAlgHom
      (Algebra.TensorProduct.map (.id k S) (Bialgebra.comulAlgHom k H₀)))
      (Algebra.ArcAlgebra.map φ₀ a)
    rw [AlgHom.comp_apply] at hsplit1 hsplit2
    rw [hsplit1, hsplit2]
    have hassoc := DFunLike.congr_fun
      (tensor_map_assoc_symm_compat (k := k) (A := S) (B := H₀) (C := H₀))
      (Algebra.ArcAlgebra.map (Algebra.TensorProduct.map (.id k S) (Bialgebra.comulAlgHom k H₀))
        (Algebra.ArcAlgebra.map φ₀ a))
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.comp_apply,
      AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hassoc
    exact hassoc
  have hR1 : (Algebra.TensorProduct.map (.id k (Algebra.ArcAlgebra k S))
        (Algebra.ArcAlgebra.tensorProductEquiv k H₀ H₀).toAlgHom)
      ((Algebra.ArcAlgebra.tensorProductEquiv k S (H₀ ⊗[k] H₀))
        (Algebra.ArcAlgebra.map
          (Algebra.TensorProduct.map (.id k S) (Bialgebra.comulAlgHom k H₀))
          (Algebra.ArcAlgebra.map φ₀ a))) =
    (Algebra.TensorProduct.map (.id k (Algebra.ArcAlgebra k S)) (Bialgebra.comulAlgHom k H))
      ((Algebra.ArcAlgebra.tensorProductEquiv k S H₀) (Algebra.ArcAlgebra.map φ₀ a)) := by
    have hmid : (Algebra.TensorProduct.map (.id k (Algebra.ArcAlgebra k S))
          (Algebra.ArcAlgebra.tensorProductEquiv k H₀ H₀).toAlgHom).comp
          ((Algebra.TensorProduct.map (Algebra.ArcAlgebra.map (.id k S))
            (Algebra.ArcAlgebra.map (Bialgebra.comulAlgHom k H₀))).comp
            (Algebra.ArcAlgebra.tensorProductEquiv k S H₀).toAlgHom) =
        (Algebra.TensorProduct.map (.id k (Algebra.ArcAlgebra k S))
          (Bialgebra.comulAlgHom k H)).comp
          (Algebra.ArcAlgebra.tensorProductEquiv k S H₀).toAlgHom := by
      rw [← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp,
        Algebra.ArcAlgebra.map_id (k := k) (A := S), AlgHom.id_comp,
        ← Algebra.ArcAlgebra.comulAlgHom_def, Algebra.ArcAlgebra.bialgebraComulAlgHom_eq]
    have hmid' := DFunLike.congr_fun hmid (Algebra.ArcAlgebra.map φ₀ a)
    rw [AlgHom.comp_apply, Algebra.ArcAlgebra.map_tensorProduct_comp_tensorProductEquiv,
      AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom]
      at hmid'
    exact hmid'
  rw [Algebra.ArcAlgebra.coactAlgHom_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    hL1, hL2, hR1]

/-- Equivariance of `arcSliceEquiv` as a right `ArcGLHopf K h`-comodule algebra isomorphism. -/
theorem arcSliceEquiv_equivariant (K : Type*) [CommRing K] {p q h : ℕ} (hp : h ≤ p) (hq : h ≤ q) :
    let H := ArcGLHopf K h
    let hs := deltaPoly_mem_coinvariants K hp hq
    let : TauCeti.ComoduleAlgebra K H (Localization.Away (deltaPoly K hp hq)) :=
      localizationAwayComoduleAlgebra hs
    (Algebra.TensorProduct.map (arcSliceEquiv K hp hq).toAlgHom (.id K H)).comp
        (TauCeti.ComoduleAlgebra.coactAlgHom K H (Localization.Away (deltaPoly K hp hq))) =
      ((Algebra.TensorProduct.assoc K K K (Algebra.ArcAlgebra K (BaseSliceRing K p hq)) H
            H).symm.toAlgHom.comp
          (Algebra.TensorProduct.map (.id K (Algebra.ArcAlgebra K (BaseSliceRing K p hq)))
            (Bialgebra.comulAlgHom K H))).comp
        (arcSliceEquiv K hp hq).toAlgHom := by
  dsimp only
  let H := ArcGLHopf K h
  let H₀ := TauCeti.GeneralLinear.coordinateHopfAlgebra K h
  let B₀ := BaseBPoly K p q h
  let L₀ := Localization.Away (baseDeltaPoly K hp hq)
  let S := BaseSliceRing K p hq
  let hs := deltaPoly_mem_coinvariants K hp hq
  let hs₀ := baseDeltaPoly_mem_coinvariants K hp hq
  let _ : TauCeti.ComoduleAlgebra K H (Localization.Away (deltaPoly K hp hq)) :=
    localizationAwayComoduleAlgebra hs
  let _ : TauCeti.ComoduleAlgebra K H₀ L₀ := localizationAwayComoduleAlgebra hs₀
  let eB := arcAlgebraBaseBPolyEquiv K p q h
  let ιΔ : ArcBPoly K p q h →ₐ[K] Localization.Away (deltaPoly K hp hq) :=
    IsScalarTower.toAlgHom K _ _
  let φ₀ : B₀ →ₐ[K] S ⊗[K] H₀ :=
    (baseSliceEquiv K hp hq).toAlgHom.comp (IsScalarTower.toAlgHom K B₀ L₀)
  have hbase_eq : (Algebra.TensorProduct.map φ₀ (.id K H₀)).comp
        (TauCeti.ComoduleAlgebra.coactAlgHom K H₀ B₀) =
      ((Algebra.TensorProduct.assoc K K K S H₀ H₀).symm.toAlgHom.comp
        (Algebra.TensorProduct.map (.id K S) (Bialgebra.comulAlgHom K H₀))).comp φ₀ := by
    have heq := baseSliceEquiv_equivariant K hp hq
    have hloc : (localizationAwayCoactHom hs₀).comp (IsScalarTower.toAlgHom K B₀ L₀) =
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom K B₀ L₀) (.id K H₀)).comp
          (TauCeti.ComoduleAlgebra.coactAlgHom K H₀ B₀) := by
      apply AlgHom.ext; intro b
      rw [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, localizationAwayCoactHom_algebraMap,
        AlgHom.comp_apply, TauCeti.ComoduleAlgebra.coactAlgHom_apply]
    calc (Algebra.TensorProduct.map φ₀ (.id K H₀)).comp
            (TauCeti.ComoduleAlgebra.coactAlgHom K H₀ B₀)
        = (Algebra.TensorProduct.map (baseSliceEquiv K hp hq).toAlgHom (.id K H₀)).comp
            ((Algebra.TensorProduct.map (IsScalarTower.toAlgHom K B₀ L₀) (.id K H₀)).comp
              (TauCeti.ComoduleAlgebra.coactAlgHom K H₀ B₀)) := by
            rw [← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
      _ = (Algebra.TensorProduct.map (baseSliceEquiv K hp hq).toAlgHom (.id K H₀)).comp
            ((TauCeti.ComoduleAlgebra.coactAlgHom K H₀ L₀).comp
              (IsScalarTower.toAlgHom K B₀ L₀)) := by
            rw [← hloc, coactAlgHom_localizationAway_eq hs₀]
      _ = ((Algebra.TensorProduct.assoc K K K S H₀ H₀).symm.toAlgHom.comp
            (Algebra.TensorProduct.map (.id K S) (Bialgebra.comulAlgHom K H₀))).comp φ₀ := by
            rw [← AlgHom.comp_assoc, heq, AlgHom.comp_assoc]
  apply AlgHom.toRingHom_injective
  refine IsLocalization.ringHom_ext (Submonoid.powers (deltaPoly K hp hq)) (RingHom.ext fun f ↦ ?_)
  obtain ⟨a, rfl⟩ := eB.surjective f
  change (Algebra.TensorProduct.map (arcSliceEquiv K hp hq).toAlgHom (.id K H))
      (TauCeti.ComoduleAlgebra.coactAlgHom K H (Localization.Away (deltaPoly K hp hq))
        (algebraMap (ArcBPoly K p q h) _ (eB a))) =
    (Algebra.TensorProduct.assoc K K K (Algebra.ArcAlgebra K S) H H).symm.toAlgHom
      (Algebra.TensorProduct.map (.id K (Algebra.ArcAlgebra K S)) (Bialgebra.comulAlgHom K H)
        (arcSliceEquiv K hp hq (algebraMap (ArcBPoly K p q h) _ (eB a))))
  rw [coactAlgHom_localizationAway_eq hs, localizationAwayCoactHom_algebraMap,
    coactAlgHom_arcBPoly_eq]
  have hL_map : (Algebra.TensorProduct.map (arcSliceEquiv K hp hq).toAlgHom (.id K H))
      (Algebra.TensorProduct.map ιΔ (.id K H)
        (Algebra.TensorProduct.map eB.toAlgHom (.id K H)
          ((Algebra.ArcAlgebra.coactAlgHom K H₀ B₀) a))) =
      Algebra.TensorProduct.map (arcSliceEquiv K hp hq).toAlgHom (.id K H)
        (Algebra.TensorProduct.map (ιΔ.comp eB.toAlgHom) (.id K H)
          (Algebra.ArcAlgebra.coactAlgHom K H₀ B₀ a)) := by
    congr 1
    rw [← AlgHom.comp_apply (Algebra.TensorProduct.map ιΔ (.id K H)),
      ← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
  have hL_fuse : (Algebra.TensorProduct.map (arcSliceEquiv K hp hq).toAlgHom (.id K H))
      (Algebra.TensorProduct.map (ιΔ.comp eB.toAlgHom) (.id K H)
        (Algebra.ArcAlgebra.coactAlgHom K H₀ B₀ a)) =
      (Algebra.TensorProduct.map
        (Algebra.ArcAlgebra.tensorProductEquiv K S H₀).toAlgHom (.id K H))
        (Algebra.TensorProduct.map (Algebra.ArcAlgebra.map φ₀) (.id K H)
          (Algebra.ArcAlgebra.coactAlgHom K H₀ B₀ a)) := by
    have hcomp_eq : (Algebra.TensorProduct.map (arcSliceEquiv K hp hq).toAlgHom (.id K H)).comp
          (Algebra.TensorProduct.map (ιΔ.comp eB.toAlgHom) (.id K H)) =
        (Algebra.TensorProduct.map
          (Algebra.ArcAlgebra.tensorProductEquiv K S H₀).toAlgHom (.id K H)).comp
          (Algebra.TensorProduct.map (Algebra.ArcAlgebra.map φ₀) (.id K H)) := by
      rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp,
        arcSliceEquiv_algebraMap_equiv K hp hq]
    exact DFunLike.congr_fun hcomp_eq (Algebra.ArcAlgebra.coactAlgHom K H₀ B₀ a)
  have hslice_a : arcSliceEquiv K hp hq (algebraMap (ArcBPoly K p q h) _ (eB a)) =
      Algebra.ArcAlgebra.tensorProductEquiv K S H₀ (Algebra.ArcAlgebra.map φ₀ a) :=
    DFunLike.congr_fun (arcSliceEquiv_algebraMap_equiv K hp hq) a
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    eB.symm_apply_apply, hL_map, hL_fuse, hslice_a]
  exact arc_tensor_coact_chase φ₀ hbase_eq a

private noncomputable def arcCSubalgebraLift (K : Type*) [CommRing K] (p q h : ℕ) :
    Algebra.ArcAlgebra K (baseCSubalgebra K p q h) →ₐ[K] arcCSubalgebra K p q h :=
  ((qHom K p q h).rangeRestrict).comp
    ((arcAlgebraDeterminantalEquiv K p q (h + 1)).toAlgHom.comp
      (localAlgEquivArcMap (baseQQuotRangeEquiv K p q h).symm).toAlgHom)

private lemma val_comp_arcCSubalgebraLift (K : Type*) [CommRing K] (p q h : ℕ) :
    (arcCSubalgebra K p q h).val.comp (arcCSubalgebraLift K p q h) =
      (arcAlgebraBaseBPolyEquiv K p q h).toAlgHom.comp
        (Algebra.ArcAlgebra.map (baseCSubalgebra K p q h).val) := by
  let eQ := baseQQuotRangeEquiv K p q h
  let mkD : BaseMatPoly K p q →ₐ[K] determinantalCoordRing K p q (h + 1) :=
    Ideal.Quotient.mkₐ K _
  have h1 : ((arcCSubalgebra K p q h).val.comp (arcCSubalgebraLift K p q h)).comp
        (localAlgEquivArcMap eQ).toAlgHom =
      ((arcAlgebraBaseBPolyEquiv K p q h).toAlgHom.comp
        (Algebra.ArcAlgebra.map (baseCSubalgebra K p q h).val)).comp
        (localAlgEquivArcMap eQ).toAlgHom := by
    have hD : (((arcCSubalgebra K p q h).val.comp (arcCSubalgebraLift K p q h)).comp
          (localAlgEquivArcMap eQ).toAlgHom).comp (Algebra.ArcAlgebra.map mkD) =
        (((arcAlgebraBaseBPolyEquiv K p q h).toAlgHom.comp
          (Algebra.ArcAlgebra.map (baseCSubalgebra K p q h).val)).comp
          (localAlgEquivArcMap eQ).toAlgHom).comp (Algebra.ArcAlgebra.map mkD) := by
      have hLHS : ((((arcCSubalgebra K p q h).val.comp (arcCSubalgebraLift K p q h)).comp
            (localAlgEquivArcMap eQ).toAlgHom).comp (Algebra.ArcAlgebra.map mkD)).comp
            (arcAlgebraBaseMatPolyEquiv K p q).symm.toAlgHom = tildeQHom K p q h := by
        apply MvPolynomial.algHom_ext; rintro ⟨i, j, k⟩
        change qHom K p q h (arcAlgebraDeterminantalEquiv K p q (h + 1)
          ((localAlgEquivArcMap eQ).symm ((localAlgEquivArcMap eQ)
            (Algebra.ArcAlgebra.map mkD
              ((arcAlgebraBaseMatPolyEquiv K p q).symm (MvPolynomial.X (i, j, k))))))) =
          tildeQHom K p q h (MvPolynomial.X (i, j, k))
        rw [AlgEquiv.symm_apply_apply, ← arcX_def, arcAlgebraBaseMatPolyEquiv_symm_arcX,
          Algebra.ArcAlgebra.map_arcGen]
        dsimp only [mkD]
        rw [Ideal.Quotient.mkₐ_eq_mk, arcAlgebraDeterminantalEquiv_arcGen_X, qHom_mk]
      have hbase : ((baseCSubalgebra K p q h).val.comp eQ.toAlgHom).comp mkD =
          baseQHom K p q h := by
        apply MvPolynomial.algHom_ext; rintro ⟨i, j⟩
        simp [mkD, eQ, baseQQuotRangeEquiv_apply_val]
      have hRHS : ((((arcAlgebraBaseBPolyEquiv K p q h).toAlgHom.comp
            (Algebra.ArcAlgebra.map (baseCSubalgebra K p q h).val)).comp
            (localAlgEquivArcMap eQ).toAlgHom).comp (Algebra.ArcAlgebra.map mkD)).comp
            (arcAlgebraBaseMatPolyEquiv K p q).symm.toAlgHom = tildeQHom K p q h := by
        have hcomp_eq : (localAlgEquivArcMap eQ).toAlgHom.comp (Algebra.ArcAlgebra.map mkD) =
            Algebra.ArcAlgebra.map (eQ.toAlgHom.comp mkD) := by
          rw [Algebra.ArcAlgebra.map_comp]; rfl
        rw [AlgHom.comp_assoc _ (localAlgEquivArcMap eQ).toAlgHom, hcomp_eq]
        simp only [AlgHom.comp_assoc]
        rw [← AlgHom.comp_assoc (Algebra.ArcAlgebra.map (baseCSubalgebra K p q h).val),
          ← Algebra.ArcAlgebra.map_comp,
          ← AlgHom.comp_assoc (baseCSubalgebra K p q h).val eQ.toAlgHom mkD, hbase,
          ← AlgHom.comp_assoc (arcAlgebraBaseBPolyEquiv K p q h).toAlgHom,
          arcAlgebraBaseBPolyEquiv_comp_map_baseQHom, AlgHom.comp_assoc]
        apply MvPolynomial.algHom_ext; rintro ⟨i, j, k⟩
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
      exact (AlgHom.cancel_right (arcAlgebraBaseMatPolyEquiv K p q).symm.surjective).mp
        (hLHS.trans hRHS.symm)
    exact (AlgHom.cancel_right (Algebra.ArcAlgebra.map_surjective
      (Ideal.Quotient.mk_surjective (I := MvPolynomial.determinantalIdeal K _ _ _)))).mp hD
  exact (AlgHom.cancel_right (localAlgEquivArcMap eQ).surjective).mp h1

private noncomputable def baseSliceToArcC (K : Type*) [CommRing K] [IsDomain K] {p q h : ℕ}
    (hp : h ≤ p) (hq : h ≤ q) :
    Algebra.ArcAlgebra K (BaseSliceRing K p hq) →ₐ[K]
      Localization.Away (⟨deltaPoly K hp hq, deltaPoly_mem_arcCSubalgebra K hp hq⟩ :
        arcCSubalgebra K p q h) :=
  let δC : baseCSubalgebra K p q h :=
    ⟨baseDeltaPoly K hp hq, baseDeltaPoly_mem_baseCSubalgebra K hp hq⟩
  let δArc : arcCSubalgebra K p q h :=
    ⟨deltaPoly K hp hq, deltaPoly_mem_arcCSubalgebra K hp hq⟩
  let hδ : arcCSubalgebraLift K p q h (Algebra.ArcAlgebra.arcGen K (baseCSubalgebra K p q h) 0 δC) =
      δArc := by
    apply Subtype.ext
    have hval := DFunLike.congr_fun (val_comp_arcCSubalgebraLift K p q h)
      (Algebra.ArcAlgebra.arcGen K (baseCSubalgebra K p q h) 0 δC)
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Algebra.ArcAlgebra.map_arcGen] at hval
    change (arcCSubalgebra K p q h).val
      (arcCSubalgebraLift K p q h (Algebra.ArcAlgebra.arcGen K _ 0 δC)) = deltaPoly K hp hq
    rw [hval, show (baseCSubalgebra K p q h).val δC = baseDeltaPoly K hp hq from rfl,
      arcAlgebraBaseBPolyEquiv_arcGen_baseDeltaPoly]
  let φ₁ : Localization.Away (Algebra.ArcAlgebra.arcGen K (baseCSubalgebra K p q h) 0 δC) →ₐ[K]
      Localization.Away δArc :=
    Algebra.liftAwayAlgHom _ ((IsScalarTower.toAlgHom K (arcCSubalgebra K p q h) _).comp
      (arcCSubalgebraLift K p q h)) <| by
        rw [AlgHom.comp_apply, hδ, IsScalarTower.toAlgHom_apply]
        exact IsLocalization.Away.algebraMap_isUnit δArc
  φ₁.comp ((arcAlgebraLocalizationAwayEquiv K (baseCSubalgebra K p q h) δC).toAlgHom.comp
    (localAlgEquivArcMap (baseSliceQuotEquiv K hp hq).symm).toAlgHom)

/-- Localized arc coinvariant characterization (`lemma:equalGLinvariant`) over any integral
domain $K$ for $h \le p, q$:
$(\mathfrak{B}^K_\Delta)^{\mathrm{co}\,J_\infty(\mathrm{GL}_h)} = \mathfrak{C}^K_\Delta$. -/
theorem coinvariants_localizationAway_deltaPoly_eq_range (K : Type*) [CommRing K] [IsDomain K]
    {p q h : ℕ} (hp : h ≤ p) (hq : h ≤ q) :
    let H := ArcGLHopf K h
    let hs := deltaPoly_mem_coinvariants K hp hq
    let : TauCeti.ComoduleAlgebra K H (Localization.Away (deltaPoly K hp hq)) :=
      localizationAwayComoduleAlgebra hs
    TauCeti.ComoduleAlgebra.coinvariants K H (Localization.Away (deltaPoly K hp hq)) =
      (awaySubalgebraMap (arcCSubalgebra K p q h)
        (deltaPoly_mem_arcCSubalgebra K hp hq)).range := by
  dsimp only
  let H := ArcGLHopf K h
  let B₀ := BaseBPoly K p q h
  let L₀ := Localization.Away (baseDeltaPoly K hp hq)
  let δC : baseCSubalgebra K p q h :=
    ⟨baseDeltaPoly K hp hq, baseDeltaPoly_mem_baseCSubalgebra K hp hq⟩
  let LC := Localization.Away δC
  let hs := deltaPoly_mem_coinvariants K hp hq
  let _ : TauCeti.ComoduleAlgebra K H (Localization.Away (deltaPoly K hp hq)) :=
    localizationAwayComoduleAlgebra hs
  have hco : TauCeti.ComoduleAlgebra.coinvariants K H (Localization.Away (deltaPoly K hp hq)) =
      ((arcSliceEquiv K hp hq).symm.toAlgHom.comp Algebra.TensorProduct.includeLeft).range :=
    coinvariants_eq_range_of_tensor_coaction (arcSliceEquiv K hp hq)
      (arcSliceEquiv_equivariant K hp hq)
  rw [hco]
  apply le_antisymm
  · rintro _ ⟨s, rfl⟩
    refine ⟨baseSliceToArcC K hp hq s, ?_⟩
    let jC := awaySubalgebraMap (arcCSubalgebra K p q h) (deltaPoly_mem_arcCSubalgebra K hp hq)
    let eArc := localAlgEquivArcMap (baseSliceQuotEquiv K hp hq).symm
    let eLoc := arcAlgebraLocalizationAwayEquiv K (baseCSubalgebra K p q h) δC
    let ψ₀ := eArc.symm.toAlgHom
    let φ₀ := eLoc.symm.toAlgHom
    have hcomp : jC.comp (baseSliceToArcC K hp hq) =
        (arcSliceEquiv K hp hq).symm.toAlgHom.comp Algebra.TensorProduct.includeLeft := by
      suffices hL : (jC.comp (baseSliceToArcC K hp hq)).comp (ψ₀.comp φ₀) =
          ((arcSliceEquiv K hp hq).symm.toAlgHom.comp Algebra.TensorProduct.includeLeft).comp
            (ψ₀.comp φ₀) from
        (AlgHom.cancel_right (eArc.symm.surjective.comp eLoc.symm.surjective)).mp hL
      apply AlgHom.toRingHom_injective
      refine IsLocalization.ringHom_ext
        (Submonoid.powers (Algebra.ArcAlgebra.arcGen K (baseCSubalgebra K p q h) 0 δC))
        (RingHom.ext fun x ↦ ?_)
      have hxL : ((jC.comp (baseSliceToArcC K hp hq)).comp (ψ₀.comp φ₀))
            (algebraMap (Algebra.ArcAlgebra K (baseCSubalgebra K p q h)) _ x) =
          algebraMap (ArcBPoly K p q h) (Localization.Away (deltaPoly K hp hq))
            ((arcAlgebraBaseBPolyEquiv K p q h)
              (Algebra.ArcAlgebra.map (baseCSubalgebra K p q h).val x)) := by
        change jC (baseSliceToArcC K hp hq (eArc.symm (eLoc.symm (algebraMap _ _ x)))) = _
        have hcomp_s : baseSliceToArcC K hp hq (eArc.symm (eLoc.symm (algebraMap _ _ x))) =
            IsScalarTower.toAlgHom K (arcCSubalgebra K p q h) _
              (arcCSubalgebraLift K p q h x) := by
          dsimp only [baseSliceToArcC]
          rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom,
            eArc.apply_symm_apply, eLoc.apply_symm_apply, Algebra.liftAwayAlgHom_algebraMap,
            AlgHom.comp_apply]
        rw [hcomp_s, IsScalarTower.toAlgHom_apply]
        change jC (algebraMap _ _ (arcCSubalgebraLift K p q h x)) = _
        rw [awaySubalgebraMap_algebraMap]
        exact congrArg (algebraMap (ArcBPoly K p q h) (Localization.Away (deltaPoly K hp hq)))
          (DFunLike.congr_fun (val_comp_arcCSubalgebraLift K p q h) x)
      have hxR : (((arcSliceEquiv K hp hq).symm.toAlgHom.comp
            Algebra.TensorProduct.includeLeft).comp (ψ₀.comp φ₀))
            (algebraMap (Algebra.ArcAlgebra K (baseCSubalgebra K p q h)) _ x) =
          algebraMap (ArcBPoly K p q h) (Localization.Away (deltaPoly K hp hq))
            ((arcAlgebraBaseBPolyEquiv K p q h)
              (Algebra.ArcAlgebra.map (baseCSubalgebra K p q h).val x)) := by
        have hstep1 : ψ₀ (φ₀ (algebraMap (Algebra.ArcAlgebra K (baseCSubalgebra K p q h)) _ x)) =
            Algebra.ArcAlgebra.map
              ((baseSliceQuotEquiv K hp hq).toAlgHom.comp (IsScalarTower.toAlgHom K _ LC)) x := by
          simp only [φ₀, ψ₀, eLoc, eArc, AlgEquiv.coe_toAlgHom,
            arcAlgebraLocalizationAwayEquiv_symm_algebraMap, localAlgEquivArcMap_symm_apply,
            AlgEquiv.symm_symm]
          rw [← AlgHom.comp_apply, Algebra.ArcAlgebra.map_comp]
        change (arcSliceEquiv K hp hq).symm
          ((Algebra.TensorProduct.includeLeft : Algebra.ArcAlgebra K (BaseSliceRing K p hq) →ₐ[K]
            Algebra.ArcAlgebra K (BaseSliceRing K p hq) ⊗[K] ArcGLHopf K h)
            (ψ₀ (φ₀ (algebraMap _ _ x)))) = _
        rw [hstep1, Algebra.TensorProduct.includeLeft_apply]
        apply (arcSliceEquiv K hp hq).injective
        rw [AlgEquiv.apply_symm_apply]
        have hinc : (Algebra.TensorProduct.includeLeft :
              BaseSliceRing K p hq →ₐ[K]
                BaseSliceRing K p hq ⊗[K] TauCeti.GeneralLinear.coordinateHopfAlgebra K h).comp
              ((baseSliceQuotEquiv K hp hq).toAlgHom.comp (IsScalarTower.toAlgHom K _ LC)) =
            ((baseSliceEquiv K hp hq).toAlgHom.comp (IsScalarTower.toAlgHom K B₀ L₀)).comp
              (baseCSubalgebra K p q h).val := by
          apply AlgHom.ext; intro c
          simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
            IsScalarTower.toAlgHom_apply, AlgEquiv.coe_toAlgHom]
          rw [← baseSliceEquiv_awaySubalgebraMap K hp hq, awaySubalgebraMap_algebraMap]; rfl
        have hLHS : arcSliceEquiv K hp hq
            (algebraMap (ArcBPoly K p q h) (Localization.Away (deltaPoly K hp hq))
              (arcAlgebraBaseBPolyEquiv K p q h
                (Algebra.ArcAlgebra.map (baseCSubalgebra K p q h).val x))) =
            Algebra.ArcAlgebra.tensorProductEquiv K (BaseSliceRing K p hq) _
              (Algebra.ArcAlgebra.map
                (((baseSliceEquiv K hp hq).toAlgHom.comp (IsScalarTower.toAlgHom K B₀ L₀)).comp
                  (baseCSubalgebra K p q h).val) x) := by
          rw [Algebra.ArcAlgebra.map_comp, AlgHom.comp_apply]
          exact DFunLike.congr_fun (arcSliceEquiv_algebraMap_equiv K hp hq)
            (Algebra.ArcAlgebra.map (baseCSubalgebra K p q h).val x)
        conv_rhs =>
          rw [hLHS, ← hinc, Algebra.ArcAlgebra.map_comp, AlgHom.comp_apply,
            Algebra.ArcAlgebra.tensorProductEquiv_map_includeLeft]
      exact hxL.trans hxR.symm
    exact DFunLike.congr_fun hcomp s
  · rw [← hco]
    exact awaySubalgebraMap_range_le_coinvariants (arcCSubalgebra_le_coinvariants K p q h)
      (deltaPoly_mem_arcCSubalgebra K hp hq)

/-- Lemma 4.6 (`lemma:equalGLinvariant`) over any infinite field $K$: for $h \le p, q$, the
$\mathrm{GL}_h(K\llbracket t \rrbracket)$-fixed subalgebra of $\mathfrak{B}^K_\Delta$ equals
$\mathfrak{C}^K_\Delta$. -/
theorem lemma_4_6_equalGLinvariant (K : Type*) [Field K] [Infinite K] {p q h : ℕ}
    (hp : h ≤ p) (hq : h ≤ q) :
    let hs := deltaPoly_mem_coinvariants K hp hq
    let : TauCeti.ComoduleAlgebra K (ArcGLHopf K h) (Localization.Away (deltaPoly K hp hq)) :=
      localizationAwayComoduleAlgebra hs
    {f : Localization.Away (deltaPoly K hp hq) |
        ∀ g : Matrix.GeneralLinearGroup (Fin h) (PowerSeries K),
          comodulePointEnd ((arcGLPointsMulEquiv K h K).symm g) f = f} =
      ((awaySubalgebraMap (arcCSubalgebra K p q h)
        (deltaPoly_mem_arcCSubalgebra K hp hq)).range :
        Set (Localization.Away (deltaPoly K hp hq))) := by
  dsimp only
  let hs := deltaPoly_mem_coinvariants K hp hq
  let _ : TauCeti.ComoduleAlgebra K (ArcGLHopf K h) (Localization.Away (deltaPoly K hp hq)) :=
    localizationAwayComoduleAlgebra hs
  ext f
  rw [Set.mem_ofPred_eq, SetLike.mem_coe,
    ← coinvariants_localizationAway_deltaPoly_eq_range K hp hq]
  exact ⟨fun hf ↦ mem_coinvariants_of_forall_arcGL_point hf,
    fun hf g ↦ comodulePointEnd_apply_of_mem_coinvariants _ hf⟩

end ArcSlice

/-! ### 2. Global invariant theorem (`thm:JGLinvariant` / Theorem 4.7) -/

section GlobalArcInvariants

private lemma arcCSubalgebra_eq_coinvariants_of_le (K : Type*) [CommRing K] [IsDomain K]
    {p q h : ℕ} (hp : h ≤ p) (hq : h ≤ q) :
    TauCeti.ComoduleAlgebra.coinvariants K (ArcGLHopf K h) (ArcBPoly K p q h) =
      arcCSubalgebra K p q h := by
  apply le_antisymm _ (arcCSubalgebra_le_coinvariants K p q h)
  intro f hf
  let H := ArcGLHopf K h
  let hs := deltaPoly_mem_coinvariants K hp hq
  let _ : TauCeti.ComoduleAlgebra K H (Localization.Away (deltaPoly K hp hq)) :=
    localizationAwayComoduleAlgebra hs
  have hf_loc : algebraMap (ArcBPoly K p q h) (Localization.Away (deltaPoly K hp hq)) f ∈
      TauCeti.ComoduleAlgebra.coinvariants K H (Localization.Away (deltaPoly K hp hq)) := by
    rw [TauCeti.ComoduleAlgebra.mem_coinvariants, ← TauCeti.ComoduleAlgebra.coactAlgHom_apply,
      coactAlgHom_localizationAway_eq hs, localizationAwayCoactHom_algebraMap,
      TauCeti.ComoduleAlgebra.coactAlgHom_apply, TauCeti.ComoduleAlgebra.mem_coinvariants.mp hf,
      Algebra.TensorProduct.map_tmul]
    simp
  rw [coinvariants_localizationAway_deltaPoly_eq_range K hp hq] at hf_loc
  rcases hf_loc with ⟨z, hz⟩
  change awaySubalgebraMap (arcCSubalgebra K p q h)
    (deltaPoly_mem_arcCSubalgebra K hp hq) z = _ at hz
  obtain ⟨⟨gC, t⟩, hgt⟩ := IsLocalization.surj
    (Submonoid.powers (⟨deltaPoly K hp hq, deltaPoly_mem_arcCSubalgebra K hp hq⟩ :
      arcCSubalgebra K p q h)) z
  obtain ⟨n, hn⟩ := t.2; dsimp only at hn hgt; rw [← hn] at hgt
  have heq_loc : algebraMap (ArcBPoly K p q h) (Localization.Away (deltaPoly K hp hq))
      (deltaPoly K hp hq ^ n * f - gC.1) = 0 := by
    have hz' := congr_arg
      (awaySubalgebraMap (arcCSubalgebra K p q h) (deltaPoly_mem_arcCSubalgebra K hp hq)) hgt
    simp only [map_mul, map_pow, awaySubalgebraMap_algebraMap, hz] at hz'
    rw [map_sub, map_mul, map_pow]
    exact sub_eq_zero.mpr (by simpa [mul_comm] using hz')
  obtain ⟨m_sub, hm_eq⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers (deltaPoly K hp hq))
      (Localization.Away (deltaPoly K hp hq)) _).mp heq_loc
  obtain ⟨m, hm⟩ := m_sub.2; dsimp only at hm hm_eq; rw [← hm] at hm_eq
  have hmul_C : deltaPoly K hp hq ^ (m + n) * f ∈ arcCSubalgebra K p q h := by
    have hpow : deltaPoly K hp hq ^ (m + n) * f = deltaPoly K hp hq ^ m * gC.1 := by
      rw [pow_add, mul_assoc]; exact sub_eq_zero.mp (by simpa [mul_sub] using hm_eq)
    rw [hpow]
    exact (arcCSubalgebra K p q h).mul_mem
      ((arcCSubalgebra K p q h).pow_mem (deltaPoly_mem_arcCSubalgebra K hp hq) m) gC.2
  rw [arcCSubalgebra_def] at hmul_C; rcases hmul_C with ⟨y, hy⟩
  change qHom K p q h y = _ at hy
  have hy_mem : y ∈ Submodule.span K (Set.range (standardMonomialBasis K p q h)) :=
    (standardMonomialBasis K p q h).span_eq ▸ Submodule.mem_top
  have harc_mem : deltaPoly K hp hq ^ (m + n) * f ∈
      Submodule.span K (Set.range fun x : StdMinorWord p q h ↦
        qHom K p q h (quotEvalMinorWord K p q h x.1)) := by
    rw [← hy]
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun c a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hy_mem
    rintro _ ⟨x, rfl⟩; rw [standardMonomialBasis_apply]
    exact Submodule.subset_span ⟨x, rfl⟩
  have hsat := mem_standardSpan_of_deltaPoly_pow_mul_mem K hp hq (m + n) f harc_mem
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ (arcCSubalgebra K p q h).add_mem ha hb)
    (fun c a _ ha ↦ (arcCSubalgebra K p q h).smul_mem ha c) hsat
  rintro _ ⟨x, rfl⟩; exact ⟨quotEvalMinorWord K p q h x.1, rfl⟩

/-- Padding algebra inclusion `ArcBPoly K p q h →ₐ[K] ArcBPoly K (p + h) (q + h) h`. -/
noncomputable def padArcBPoly (K : Type*) [CommRing K] (p q h : ℕ) :
    ArcBPoly K p q h →ₐ[K] ArcBPoly K (p + h) (q + h) h :=
  MvPolynomial.rename fun
    | .a i l k => .a (Fin.castAdd h i) l k
    | .b j l k => .b (Fin.castAdd h j) l k

@[simp, grind =] theorem padArcBPoly_arcA (K : Type*) [CommRing K] {p q h : ℕ}
    (i : Fin p) (l : Fin h) (k : ℕ) :
    padArcBPoly K p q h (arcA (R := K) (q := q) i l k) = arcA (Fin.castAdd h i) l k := by
  simp [padArcBPoly, arcA_def]

@[simp, grind =] theorem padArcBPoly_arcB (K : Type*) [CommRing K] {p q h : ℕ}
    (j : Fin q) (l : Fin h) (k : ℕ) :
    padArcBPoly K p q h (arcB (R := K) (p := p) j l k) = arcB (Fin.castAdd h j) l k := by
  simp [padArcBPoly, arcB_def]

/-- Retraction `ArcBPoly K (p + h) (q + h) h →ₐ[K] ArcBPoly K p q h` killing padded indices. -/
noncomputable def retractArcBPoly (K : Type*) [CommRing K] (p q h : ℕ) :
    ArcBPoly K (p + h) (q + h) h →ₐ[K] ArcBPoly K p q h :=
  MvPolynomial.aeval fun
    | .a i l k => if hi : i.1 < p then arcA ⟨i.1, hi⟩ l k else 0
    | .b j l k => if hj : j.1 < q then arcB ⟨j.1, hj⟩ l k else 0

@[simp] theorem retractArcBPoly_comp_padArcBPoly (K : Type*) [CommRing K] (p q h : ℕ) :
    (retractArcBPoly K p q h).comp (padArcBPoly K p q h) = AlgHom.id K (ArcBPoly K p q h) := by
  apply MvPolynomial.algHom_ext; rintro (⟨i, l, k⟩ | ⟨j, l, k⟩)
  · rw [AlgHom.comp_apply, AlgHom.id_apply, ← arcA_def, padArcBPoly_arcA]
    simp [retractArcBPoly, arcA_def]
  · rw [AlgHom.comp_apply, AlgHom.id_apply, ← arcB_def, padArcBPoly_arcB]
    simp [retractArcBPoly, arcB_def]

theorem padArcBPoly_coequivariant (K : Type*) [CommRing K] (p q h : ℕ) :
    (Algebra.TensorProduct.map (padArcBPoly K p q h) (.id K (ArcGLHopf K h))).comp
        (TauCeti.ComoduleAlgebra.coactAlgHom K (ArcGLHopf K h) (ArcBPoly K p q h)) =
      (TauCeti.ComoduleAlgebra.coactAlgHom K (ArcGLHopf K h)
          (ArcBPoly K (p + h) (q + h) h)).comp
        (padArcBPoly K p q h) := by
  apply MvPolynomial.algHom_ext; rintro (⟨i, l, k⟩ | ⟨j, l, k⟩)
  · rw [← arcA_def, AlgHom.comp_apply, AlgHom.comp_apply,
      TauCeti.ComoduleAlgebra.coactAlgHom_apply, coact_arcA, padArcBPoly_arcA,
      TauCeti.ComoduleAlgebra.coactAlgHom_apply, coact_arcA, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [map_sum]
    exact Finset.sum_congr rfl fun uv _ ↦ by
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, padArcBPoly_arcA]
  · rw [← arcB_def, AlgHom.comp_apply, AlgHom.comp_apply,
      TauCeti.ComoduleAlgebra.coactAlgHom_apply, coact_arcB, padArcBPoly_arcB,
      TauCeti.ComoduleAlgebra.coactAlgHom_apply, coact_arcB, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [map_sum]
    exact Finset.sum_congr rfl fun uv _ ↦ by
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, padArcBPoly_arcB]

theorem retractArcBPoly_mem_arcCSubalgebra (K : Type*) [CommRing K] (p q h : ℕ)
    {g : ArcBPoly K (p + h) (q + h) h} (hg : g ∈ arcCSubalgebra K (p + h) (q + h) h) :
    retractArcBPoly K p q h g ∈ arcCSubalgebra K p q h := by
  rw [arcCSubalgebra_def] at hg ⊢
  rcases hg with ⟨x, hx⟩
  change qHom K (p + h) (q + h) h x = g at hx
  subst hx
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [qHom_mk]
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
    exact (qHom K p q h).range.algebraMap_mem c
  | add P₁ P₂ ih₁ ih₂ => rw [map_add, map_add]; exact (qHom K p q h).range.add_mem ih₁ ih₂
  | mul_X P ijk ih =>
    rcases ijk with ⟨i, j, k⟩
    rw [map_mul, map_mul]; refine (qHom K p q h).range.mul_mem ih ?_
    rw [← arcX_def, tildeQHom_arcX_eq_sum, map_sum]
    by_cases hi : i.1 < p
    · by_cases hj : j.1 < q
      · refine ⟨Ideal.Quotient.mk _ (arcX ⟨i.1, hi⟩ ⟨j.1, hj⟩ k), ?_⟩
        change qHom K p q h (Ideal.Quotient.mk _ (arcX ⟨i.1, hi⟩ ⟨j.1, hj⟩ k)) = _
        rw [qHom_mk, tildeQHom_arcX_eq_sum]
        refine Finset.sum_congr rfl fun cd _ ↦ ?_
        rw [map_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp [retractArcBPoly, arcA_def, arcB_def, hi, hj]
      · have h0 : ∑ cd ∈ Finset.antidiagonal k, retractArcBPoly K p q h
            (∑ l : Fin h, arcA i l cd.1 * arcB j l cd.2) = 0 :=
          Finset.sum_eq_zero fun cd _ ↦ by
            rw [map_sum]; exact Finset.sum_eq_zero fun l _ ↦ by
              simp [retractArcBPoly, arcB_def, hj]
        rw [h0]; exact (qHom K p q h).range.zero_mem
    · have h0 : ∑ cd ∈ Finset.antidiagonal k, retractArcBPoly K p q h
          (∑ l : Fin h, arcA i l cd.1 * arcB j l cd.2) = 0 :=
        Finset.sum_eq_zero fun cd _ ↦ by
          rw [map_sum]; exact Finset.sum_eq_zero fun l _ ↦ by
            simp [retractArcBPoly, arcA_def, hi]
      rw [h0]; exact (qHom K p q h).range.zero_mem

/-- For any integral domain $K$ and all $p, q, h \ge 0$, the $J_\infty(\mathrm{GL}_h)$-coinvariants
in $\mathfrak{B}^K$ equal $\mathfrak{C}^K = Q_h^K(\mathfrak{R}^K_h)$. -/
theorem arcCSubalgebra_eq_coinvariants (K : Type*) [CommRing K] [IsDomain K] (p q h : ℕ) :
    TauCeti.ComoduleAlgebra.coinvariants K (ArcGLHopf K h) (ArcBPoly K p q h) =
      arcCSubalgebra K p q h := by
  apply le_antisymm _ (arcCSubalgebra_le_coinvariants K p q h)
  intro f hf
  have hpad_mem : padArcBPoly K p q h f ∈
      TauCeti.ComoduleAlgebra.coinvariants K (ArcGLHopf K h) (ArcBPoly K (p + h) (q + h) h) := by
    rw [TauCeti.ComoduleAlgebra.mem_coinvariants, ← TauCeti.ComoduleAlgebra.coactAlgHom_apply,
      ← AlgHom.comp_apply, ← padArcBPoly_coequivariant, AlgHom.comp_apply,
      TauCeti.ComoduleAlgebra.coactAlgHom_apply, TauCeti.ComoduleAlgebra.mem_coinvariants.mp hf]
    simp
  rw [arcCSubalgebra_eq_coinvariants_of_le K (Nat.le_add_left h p) (Nat.le_add_left h q)]
    at hpad_mem
  have hret := retractArcBPoly_mem_arcCSubalgebra K p q h hpad_mem
  have hback : retractArcBPoly K p q h (padArcBPoly K p q h f) = f := by
    have h := DFunLike.congr_fun (retractArcBPoly_comp_padArcBPoly K p q h) f
    simpa only [AlgHom.comp_apply, AlgHom.id_apply] using h
  rwa [hback] at hret

/-- Theorem 4.7 (`thm:JGLinvariant`) over any infinite field $K$: for all $p, q, h \ge 0$,
$(\mathfrak{B}^K)^{\mathrm{GL}_h(K\llbracket t \rrbracket)} = \mathfrak{C}^K$. -/
theorem glArcFixedSubalgebra_eq_arcCSubalgebra (K : Type*) [Field K] [Infinite K] (p q h : ℕ) :
    glArcFixedSubalgebra K p q h = arcCSubalgebra K p q h :=
  (glArcFixedSubalgebra_eq_coinvariants K p q h).trans (arcCSubalgebra_eq_coinvariants K p q h)

end GlobalArcInvariants

/-! ### 3. Main theorem (`thm:main` / Theorem 1.9) -/

section MainArcTheorem

/-- For any commutative ring $R$, the determinantal arc ideal $\mathfrak{R}[h + 1]$ equals the
ideal generated by all normalized derivatives $\bar\partial^k$ of strictly increasing
$(h + 1)$-minors. -/
theorem arcMinorIdeal_succ_eq_span_orderedMinors (R : Type*) [CommRing R] (p q h : ℕ) :
    arcMinorIdeal R p q (h + 1) =
      Ideal.span {arcBPartial R p q k
          (minorPoly (R := R) (u : Fin (h + 1) → Fin p) (v : Fin (h + 1) → Fin q)) |
        (u : Fin (h + 1) ↪o Fin p) (v : Fin (h + 1) ↪o Fin q) (k : ℕ)} := by
  apply le_antisymm
  · rw [arcMinorIdeal_eq_span_eval R p q (Nat.succ_pos h), Ideal.span_le]
    rintro _ ⟨J, hJ, rfl⟩
    let e : Fin (h + 1) ≃o Fin J.sz :=
      { toFun i := Fin.cast hJ.symm i
        invFun i := Fin.cast hJ i
        left_inv i := Fin.ext rfl
        right_inv i := Fin.ext rfl
        map_rel_iff' := Iff.rfl }
    let u : Fin (h + 1) ↪o Fin p := e.toOrderEmbedding.trans J.u
    let v : Fin (h + 1) ↪o Fin q := e.toOrderEmbedding.trans J.v
    have hmin : minorPoly (R := R) (u : Fin (h + 1) → Fin p) (v : Fin (h + 1) → Fin q) =
        minorPoly (R := R) J.u J.v := by
      rw [minorPoly_def, minorPoly_def]
      exact Matrix.det_reindex_self e.toEquiv.symm
        (Matrix.of fun a b : Fin J.sz ↦ arcX (R := R) (J.u a) (J.v b) 0)
    exact Ideal.subset_span ⟨u, v, J.wt, by rw [ArcMinorSeq.eval_def, hmin]⟩
  · rw [Ideal.span_le]
    rintro _ ⟨u, v, k, rfl⟩
    rw [arcMinorIdeal_def]
    exact Ideal.subset_span ⟨(u, v, k), rfl⟩

/-- Second Fundamental Theorem for arc invariants (`thm:main` part 2): over any commutative ring
$R$, the kernel of `tildeQHom R p q h : R[x^{(k)}_{ij}] →ₐ[R] \mathfrak{B}^R$ equals
$\mathfrak{R}[h + 1]$. -/
theorem ker_tildeQHom_eq_arcMinorIdeal (R : Type*) [CommRing R] (p q h : ℕ) :
    RingHom.ker (tildeQHom R p q h).toRingHom = arcMinorIdeal R p q (h + 1) := by
  ext f
  rw [RingHom.mem_ker]
  change tildeQHom R p q h f = 0 ↔ f ∈ arcMinorIdeal R p q (h + 1)
  rw [← qHom_mk R f, ← map_zero (qHom R p q h), (injective_qHom R p q h).eq_iff,
    Ideal.Quotient.eq_zero_iff_mem]

/-- First Fundamental Theorem for arc invariants (`thm:main` part 1): over any infinite field $K$,
$(\mathfrak{B}^K)^{\mathrm{GL}_h(K\llbracket t \rrbracket)}$ is generated as a $K$-algebra by
$\{X^{(k)}_{ij} = \bar\partial^k \sum_l a^{(0)}_{il} b^{(0)}_{jl}\}$. -/
theorem glArcFixedSubalgebra_eq_adjoin (K : Type*) [Field K] [Infinite K] (p q h : ℕ) :
    glArcFixedSubalgebra K p q h =
      Algebra.adjoin K (Set.range fun ijk : Fin p × Fin q × ℕ ↦
        arcBPolyBPartial K p q h ijk.2.2
          (∑ l : Fin h, arcA ijk.1 l 0 * arcB ijk.2.1 l 0)) := by
  rw [glArcFixedSubalgebra_eq_arcCSubalgebra, arcCSubalgebra_def]
  apply le_antisymm
  · rintro _ ⟨x, hx⟩
    change qHom K p q h x = _ at hx
    subst hx
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [qHom_mk]
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      exact Subalgebra.algebraMap_mem _ c
    | add P₁ P₂ ih₁ ih₂ => rw [map_add]; exact Subalgebra.add_mem _ ih₁ ih₂
    | mul_X P ijk ih =>
      rcases ijk with ⟨i, j, k⟩
      rw [map_mul, ← arcX_def, tildeQHom_arcX]
      exact Subalgebra.mul_mem _ ih (Algebra.subset_adjoin ⟨(i, j, k), rfl⟩)
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨⟨i, j, k⟩, rfl⟩
    refine ⟨Ideal.Quotient.mk _ (arcX i j k), ?_⟩
    change qHom K p q h (Ideal.Quotient.mk _ (arcX i j k)) = _
    rw [qHom_mk, tildeQHom_arcX]

/-- Standard monomial $K$-basis of
$(\mathfrak{B}^K)^{\mathrm{GL}_h(K\llbracket t \rrbracket)}$ indexed by
$\mathcal{SM}(\mathcal{J}_h)$ (`thm:main` part 3). -/
noncomputable def glArcFixedSubalgebraBasis (K : Type*) [Field K] [Infinite K] (p q h : ℕ) :
    Module.Basis (StdMinorWord p q h) K (glArcFixedSubalgebra K p q h) :=
  (arcCSubalgebraBasis K p q h).map
    (Subalgebra.equivOfEq _ _ (glArcFixedSubalgebra_eq_arcCSubalgebra K p q h).symm).toLinearEquiv

@[simp] theorem glArcFixedSubalgebraBasis_apply_val (K : Type*) [Field K] [Infinite K]
    (p q h : ℕ) (x : StdMinorWord p q h) :
    ((glArcFixedSubalgebraBasis K p q h x : glArcFixedSubalgebra K p q h) : ArcBPoly K p q h) =
      qHom K p q h (quotEvalMinorWord K p q h x.1) := by
  change ((arcCSubalgebraBasis K p q h x : arcCSubalgebra K p q h) : ArcBPoly K p q h) = _
  exact arcCSubalgebraBasis_apply_val K p q h x

/-- Theorem 1.9 (`thm:main`): over any algebraically closed field $K$ (and in fact any infinite
field $K$), for $h \ge 1$ and $p, q \ge 0$, with $W = K^{\oplus h}$ and
$V = W^{\oplus p} \oplus (W^*)^{\oplus q}$:
1. $(\mathfrak{B}^K)^{J_\infty(\mathrm{GL}_h(K))}$ is generated by $\{X^{(k)}_{ij} =
   \bar\partial^k \sum_l a^{(0)}_{il} b^{(0)}_{jl}\}$;
2. the ideal of relations among the generators $X^{(k)}_{ij}$ is generated by $\bar\partial^k$ of
   strictly increasing $(h + 1)$-minors;
3. $(\mathfrak{B}^K)^{J_\infty(\mathrm{GL}_h(K))}$ has a $K$-basis given by standard monomials of
   $\mathcal{J}_h$ via $Q_h^K$. -/
theorem theorem_1_9_arc_invariants (K : Type u) [Field K] [IsAlgClosed K] (p q : ℕ) {h : ℕ}
    (_hh : 1 ≤ h) :
    glArcFixedSubalgebra K p q h =
        Algebra.adjoin K (Set.range fun ijk : Fin p × Fin q × ℕ ↦
          arcBPolyBPartial K p q h ijk.2.2
            (∑ l : Fin h, arcA ijk.1 l 0 * arcB ijk.2.1 l 0)) ∧
      RingHom.ker (tildeQHom K p q h).toRingHom =
        Ideal.span {arcBPartial K p q k
            (minorPoly (R := K) (u : Fin (h + 1) → Fin p) (v : Fin (h + 1) → Fin q)) |
          (u : Fin (h + 1) ↪o Fin p) (v : Fin (h + 1) ↪o Fin q) (k : ℕ)} ∧
      Nonempty {b : Module.Basis (StdMinorWord p q h) K (glArcFixedSubalgebra K p q h) //
        ∀ x : StdMinorWord p q h,
          ((b x : glArcFixedSubalgebra K p q h) : ArcBPoly K p q h) =
            qHom K p q h (quotEvalMinorWord K p q h x.1)} :=
  ⟨glArcFixedSubalgebra_eq_adjoin K p q h,
    (ker_tildeQHom_eq_arcMinorIdeal K p q h).trans
      (arcMinorIdeal_succ_eq_span_orderedMinors K p q h),
    ⟨⟨glArcFixedSubalgebraBasis K p q h, glArcFixedSubalgebraBasis_apply_val K p q h⟩⟩⟩

end MainArcTheorem

/-! ### 4. Affine quotient comparison isomorphism (`cor:quotient` / Corollary 1.10) -/

section QuotientIsomorphism

/-- Canonical $K$-algebra comparison map `equ:invariantringmap`:
$K[J_\infty(V /\!\!/ \mathrm{GL}_h(K))] \to (\mathfrak{B}^K)^{\mathrm{GL}_h(K\llbracket t
\rrbracket)}$ induced by the classical invariant inclusion
$K[V]^{\mathrm{GL}_h(K)} \hookrightarrow K[V]$. -/
noncomputable def arcInvariantRingMap (K : Type*) [Field K] [Infinite K] (p q h : ℕ) :
    Algebra.ArcAlgebra K (glBaseFixedSubalgebra K p q h) →ₐ[K] glArcFixedSubalgebra K p q h :=
  ((arcAlgebraBaseBPolyEquiv K p q h).toAlgHom.comp
      (Algebra.ArcAlgebra.map (glBaseFixedSubalgebra K p q h).val)).codRestrict
    (glArcFixedSubalgebra K p q h) fun x ↦ by
      have hx_eq : Algebra.ArcAlgebra.map (glBaseFixedSubalgebra K p q h).val x =
          Algebra.ArcAlgebra.map
            (TauCeti.ComoduleAlgebra.coinvariants K
              (TauCeti.GeneralLinear.coordinateHopfAlgebra K h) (BaseBPoly K p q h)).val
            (Algebra.ArcAlgebra.map
              (Subalgebra.inclusion (glBaseFixedSubalgebra_eq_coinvariants K p q h).le) x) := by
        rw [← AlgHom.comp_apply, ← Algebra.ArcAlgebra.map_comp]; rfl
      rw [AlgHom.comp_apply, hx_eq]
      exact coinvariants_le_glArcFixedSubalgebra K p q h <|
        (mem_coinvariants_arcBPoly_iff K _).mpr <| by
          rw [AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
          exact Algebra.ArcAlgebra.map_coinvariants_val_range_le K _ _ ⟨_, rfl⟩

theorem arcInvariantRingMap_commutes (K : Type*) [Field K] [Infinite K] (p q h : ℕ) :
    (glArcFixedSubalgebra K p q h).val.comp
        ((arcInvariantRingMap K p q h).comp
          (Algebra.ArcAlgebra.map (classicalInvariantEquiv K p q h).toAlgHom)) =
      (qHom K p q h).comp (arcAlgebraDeterminantalEquiv K p q (h + 1)).toAlgHom := by
  let eD := classicalInvariantEquiv K p q h
  let mkD : BaseMatPoly K p q →ₐ[K] determinantalCoordRing K p q (h + 1) :=
    Ideal.Quotient.mkₐ K _
  suffices hD : (((glArcFixedSubalgebra K p q h).val.comp
          ((arcInvariantRingMap K p q h).comp (Algebra.ArcAlgebra.map eD.toAlgHom))).comp
          (Algebra.ArcAlgebra.map mkD)).comp
          (arcAlgebraBaseMatPolyEquiv K p q).symm.toAlgHom =
        (((qHom K p q h).comp (arcAlgebraDeterminantalEquiv K p q (h + 1)).toAlgHom).comp
          (Algebra.ArcAlgebra.map mkD)).comp
          (arcAlgebraBaseMatPolyEquiv K p q).symm.toAlgHom by
    exact (AlgHom.cancel_right (Algebra.ArcAlgebra.map_surjective
      (Ideal.Quotient.mk_surjective (I := MvPolynomial.determinantalIdeal K _ _ _)))).mp
      ((AlgHom.cancel_right (arcAlgebraBaseMatPolyEquiv K p q).symm.surjective).mp hD)
  apply MvPolynomial.algHom_ext; rintro ⟨i, j, k⟩
  have hval : ((glBaseFixedSubalgebra K p q h).val.comp eD.toAlgHom).comp mkD =
      baseQHom K p q h := by
    apply MvPolynomial.algHom_ext; rintro ⟨a, b⟩
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, mkD, Ideal.Quotient.mkₐ_eq_mk,
      Subalgebra.coe_val]
    change (classicalInvariantEquiv K p q h
      (Ideal.Quotient.mk _ (MvPolynomial.X (a, b))) : BaseBPoly K p q h) = _
    rw [classicalInvariantEquiv_apply_val, baseQQuotHom_mk]
  have hLHS : (((glArcFixedSubalgebra K p q h).val.comp
          ((arcInvariantRingMap K p q h).comp (Algebra.ArcAlgebra.map eD.toAlgHom))).comp
          (Algebra.ArcAlgebra.map mkD)).comp
          (arcAlgebraBaseMatPolyEquiv K p q).symm.toAlgHom (MvPolynomial.X (i, j, k)) =
      tildeQHom K p q h (arcX i j k) := by
    change arcAlgebraBaseBPolyEquiv K p q h
      (Algebra.ArcAlgebra.map (glBaseFixedSubalgebra K p q h).val
        (Algebra.ArcAlgebra.map eD.toAlgHom (Algebra.ArcAlgebra.map mkD
          ((arcAlgebraBaseMatPolyEquiv K p q).symm (MvPolynomial.X (i, j, k)))))) = _
    rw [← AlgHom.comp_apply (Algebra.ArcAlgebra.map (glBaseFixedSubalgebra K p q h).val),
      ← Algebra.ArcAlgebra.map_comp,
      ← AlgHom.comp_apply
        (Algebra.ArcAlgebra.map ((glBaseFixedSubalgebra K p q h).val.comp _)),
      ← Algebra.ArcAlgebra.map_comp, hval]
    change (arcAlgebraBaseBPolyEquiv K p q h).toAlgHom
      ((Algebra.ArcAlgebra.map (baseQHom K p q h))
        ((arcAlgebraBaseMatPolyEquiv K p q).symm (MvPolynomial.X (i, j, k)))) = _
    rw [← AlgHom.comp_apply, arcAlgebraBaseBPolyEquiv_comp_map_baseQHom, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply, arcX_def]
  have hRHS : (((qHom K p q h).comp
          (arcAlgebraDeterminantalEquiv K p q (h + 1)).toAlgHom).comp
          (Algebra.ArcAlgebra.map mkD)).comp
          (arcAlgebraBaseMatPolyEquiv K p q).symm.toAlgHom (MvPolynomial.X (i, j, k)) =
      tildeQHom K p q h (arcX i j k) := by
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← arcX_def,
      arcAlgebraBaseMatPolyEquiv_symm_arcX, Algebra.ArcAlgebra.map_arcGen, mkD,
      Ideal.Quotient.mkₐ_eq_mk, arcAlgebraDeterminantalEquiv_arcGen_X]
    change qHom K p q h (Ideal.Quotient.mk (arcMinorIdeal K p q (h + 1)) (arcX i j k)) = _
    rw [qHom_mk]
  exact hLHS.trans hRHS.symm

/-- Bijectivity of `arcInvariantRingMap` over any infinite field $K$ (`cor:quotient`). -/
theorem arcInvariantRingMap_bijective (K : Type*) [Field K] [Infinite K] (p q h : ℕ) :
    Function.Bijective (arcInvariantRingMap K p q h) := by
  have hEq : (qHom K p q h).range = glArcFixedSubalgebra K p q h :=
    (arcCSubalgebra_def K p q h).symm.trans
      (glArcFixedSubalgebra_eq_arcCSubalgebra K p q h).symm
  let ψ : ArcDetQuotient K p q h →ₐ[K] glArcFixedSubalgebra K p q h :=
    (Subalgebra.equivOfEq (qHom K p q h).range (glArcFixedSubalgebra K p q h) hEq).toAlgHom.comp
      (qHom K p q h).rangeRestrict
  have hψ : Function.Bijective ψ :=
    (Subalgebra.equivOfEq (qHom K p q h).range (glArcFixedSubalgebra K p q h) hEq).bijective.comp
      ⟨fun _ _ hxy ↦ injective_qHom K p q h (congr_arg Subtype.val hxy),
        (qHom K p q h).rangeRestrict_surjective⟩
  have hcomm : (arcInvariantRingMap K p q h).comp
        (Algebra.ArcAlgebra.map (classicalInvariantEquiv K p q h).toAlgHom) =
      ψ.comp (arcAlgebraDeterminantalEquiv K p q (h + 1)).toAlgHom := by
    apply AlgHom.ext; intro x
    apply Subtype.val_injective
    exact DFunLike.congr_fun (arcInvariantRingMap_commutes K p q h) x
  have hcomp_bij : Function.Bijective ((arcInvariantRingMap K p q h).comp
      (Algebra.ArcAlgebra.map (classicalInvariantEquiv K p q h).toAlgHom)) := by
    rw [hcomm]; exact hψ.comp (arcAlgebraDeterminantalEquiv K p q (h + 1)).bijective
  exact (Function.Bijective.of_comp_iff (arcInvariantRingMap K p q h)
    (localAlgEquivArcMap (classicalInvariantEquiv K p q h)).bijective).mp hcomp_bij

/-- Canonical $K$-algebra isomorphism
$K[J_\infty(V /\!\!/ \mathrm{GL}_h(K))] \simeq_K (\mathfrak{B}^K)^{\mathrm{GL}_h(K\llbracket t
\rrbracket)}$ (`cor:quotient`). -/
noncomputable def arcInvariantRingEquiv (K : Type*) [Field K] [Infinite K] (p q h : ℕ) :
    Algebra.ArcAlgebra K (glBaseFixedSubalgebra K p q h) ≃ₐ[K] glArcFixedSubalgebra K p q h :=
  AlgEquiv.ofBijective (arcInvariantRingMap K p q h) (arcInvariantRingMap_bijective K p q h)

/-- Canonical scheme morphism `equ:invariantmap`:
$J_\infty(V) /\!\!/ J_\infty(\mathrm{GL}_h(K)) \to J_\infty(V /\!\!/ \mathrm{GL}_h(K))$
induced by $K[J_\infty(V /\!\!/ \mathrm{GL}_h(K))] \to (\mathfrak{B}^K)^{J_\infty(G)}$. -/
noncomputable def arcInvariantSchemeMor (K : Type u) [Field K] [Infinite K] (p q h : ℕ) :
    Spec (.of (glArcFixedSubalgebra K p q h)) ⟶
      (Spec (.of (glBaseFixedSubalgebra K p q h))).arcScheme K :=
  Spec.map (CommRingCat.ofHom (arcInvariantRingMap K p q h).toRingHom) ≫
    (Scheme.arcSchemeSpecIso K (glBaseFixedSubalgebra K p q h)).inv

/-- Compatibility of `arcInvariantSchemeMor` with the affine quotient morphism from
$J_\infty(V)$ (`equ:invariantmap`). -/
theorem arcInvariantSchemeMor_compat (K : Type u) [Field K] [Infinite K] (p q h : ℕ) :
    (Scheme.arcSchemeSpecIso K (BaseBPoly K p q h)).hom ≫
        Spec.map (CommRingCat.ofHom (arcAlgebraBaseBPolyEquiv K p q h).symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (glArcFixedSubalgebra K p q h).val.toRingHom) ≫
        arcInvariantSchemeMor K p q h =
      Scheme.arcSchemeSpecMap K (glBaseFixedSubalgebra K p q h).val := by
  rw [arcInvariantSchemeMor, Scheme.arcSchemeSpecMap_def]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext x
  change (arcAlgebraBaseBPolyEquiv K p q h).symm
    (arcAlgebraBaseBPolyEquiv K p q h
      (Algebra.ArcAlgebra.map (glBaseFixedSubalgebra K p q h).val x)) = _
  rw [AlgEquiv.symm_apply_apply]; rfl

instance isIso_arcInvariantSchemeMor (K : Type u) [Field K] [Infinite K] (p q h : ℕ) :
    IsIso (arcInvariantSchemeMor K p q h) := by
  rw [arcInvariantSchemeMor]
  have hring : (arcInvariantRingEquiv K p q h).toRingHom =
      (arcInvariantRingMap K p q h).toRingHom := rfl
  have : IsIso (Spec.map (CommRingCat.ofHom (arcInvariantRingMap K p q h).toRingHom)) := by
    rw [← hring, ← specIsoOfAlgEquiv_inv]
    infer_instance
  infer_instance

/-- Quotient arc scheme isomorphism
$J_\infty(V) /\!\!/ J_\infty(\mathrm{GL}_h(K)) \cong J_\infty(V /\!\!/ \mathrm{GL}_h(K))$
(`cor:quotient`). -/
noncomputable def arcQuotientSchemeIso (K : Type u) [Field K] [Infinite K] (p q h : ℕ) :
    Spec (.of (glArcFixedSubalgebra K p q h)) ≅
      (Spec (.of (glBaseFixedSubalgebra K p q h))).arcScheme K :=
  asIso (arcInvariantSchemeMor K p q h)

/-- Scheme isomorphism identifying $J_\infty(V) /\!\!/ J_\infty(\mathrm{GL}_h(K))$ with the
arc scheme $J_\infty(D_{h+1}(K))$ of the determinantal variety. -/
noncomputable def arcQuotientDeterminantalIso (K : Type u) [Field K] [Infinite K] (p q h : ℕ) :
    Spec (.of (glArcFixedSubalgebra K p q h)) ≅
      (determinantalVariety K p q (h + 1)).arcScheme K :=
  let hEq : (qHom K p q h).range = glArcFixedSubalgebra K p q h :=
    (arcCSubalgebra_def K p q h).symm.trans
      (glArcFixedSubalgebra_eq_arcCSubalgebra K p q h).symm
  (specIsoOfAlgEquiv ((AlgEquiv.ofBijective (qHom K p q h).rangeRestrict
      ⟨fun _ _ hxy ↦ injective_qHom K p q h (congr_arg Subtype.val hxy),
        (qHom K p q h).rangeRestrict_surjective⟩).trans
      (Subalgebra.equivOfEq (qHom K p q h).range (glArcFixedSubalgebra K p q h) hEq))).symm ≪≫
    (arcSchemeDeterminantalSuccIso K p q h).symm

/-- Corollary 1.10 (`cor:quotient`): for any algebraically closed field $K$ (or any infinite field
$K$), $h \ge 1$, and $p, q \ge 0$, `arcInvariantRingMap` is an isomorphism of $K$-algebras and
`arcInvariantSchemeMor` is an isomorphism of schemes
$J_\infty(V) /\!\!/ J_\infty(\mathrm{GL}_h(K)) \cong J_\infty(V /\!\!/ \mathrm{GL}_h(K))$. -/
theorem corollary_1_10_quotient (K : Type u) [Field K] [IsAlgClosed K] (p q : ℕ) {h : ℕ}
    (_hh : 1 ≤ h) :
    Function.Bijective (arcInvariantRingMap K p q h) ∧
      IsIso (arcInvariantSchemeMor K p q h) ∧
      Nonempty (Algebra.ArcAlgebra K (glBaseFixedSubalgebra K p q h) ≃ₐ[K]
        glArcFixedSubalgebra K p q h) ∧
      Nonempty (Spec (.of (glArcFixedSubalgebra K p q h)) ≅
        (Spec (.of (glBaseFixedSubalgebra K p q h))).arcScheme K) ∧
      Nonempty (Spec (.of (glArcFixedSubalgebra K p q h)) ≅
        (determinantalVariety K p q (h + 1)).arcScheme K) :=
  ⟨arcInvariantRingMap_bijective K p q h,
    isIso_arcInvariantSchemeMor K p q h,
    ⟨arcInvariantRingEquiv K p q h⟩,
    ⟨arcQuotientSchemeIso K p q h⟩,
    ⟨arcQuotientDeterminantalIso K p q h⟩⟩

end QuotientIsomorphism

/-! ### 5. Joint non-vacuity and separation witness -/

section NonVacuity

/-- Joint non-vacuity witness on $K = \overline{\mathbb{Q}}$, $p = 3$, $q = 3$, $h = 2$:
all main invariant-theoretic and geometric results (`theorem_1_1_classical_invariants`,
`theorem_1_9_arc_invariants`, `corollary_1_10_quotient`, `isIntegral_determinantalArcScheme`) hold
simultaneously with provably nontrivial invariant generators and nontrivial $(h + 1)$-minor
relations. -/
theorem nonvacuity_witness_all_main_theorems :
    let K := AlgebraicClosure ℚ
    IsAlgClosed K ∧
      AlgebraicGeometry.IsIntegral ((determinantalVariety K 3 3 3).arcScheme K) ∧
      (glBaseFixedSubalgebra K 3 3 2 =
        Algebra.adjoin K (Set.range fun ij : Fin 3 × Fin 3 ↦ baseX 2 ij.1 ij.2)) ∧
      (glArcFixedSubalgebra K 3 3 2 =
        Algebra.adjoin K (Set.range fun ijk : Fin 3 × Fin 3 × ℕ ↦
          arcBPolyBPartial K 3 3 2 ijk.2.2
            (∑ l : Fin 2, arcA ijk.1 l 0 * arcB ijk.2.1 l 0))) ∧
      IsIso (arcInvariantSchemeMor K 3 3 2) ∧
      baseX (K := K) 2 (0 : Fin 3) (0 : Fin 3) ∈ glBaseFixedSubalgebra K 3 3 2 ∧
      baseX (K := K) 2 (0 : Fin 3) (0 : Fin 3) ≠ 0 ∧
      tildeQHom K 3 3 2 (arcX (0 : Fin 3) (0 : Fin 3) 0) ∈ glArcFixedSubalgebra K 3 3 2 ∧
      tildeQHom K 3 3 2 (arcX (0 : Fin 3) (0 : Fin 3) 0) ≠ 0 ∧
      tildeQHom K 3 3 2 (arcX (0 : Fin 3) (0 : Fin 3) 1) ∈ glArcFixedSubalgebra K 3 3 2 ∧
      tildeQHom K 3 3 2 (arcX (0 : Fin 3) (0 : Fin 3) 1) ≠ 0 ∧
      (arcX (R := K) (0 : Fin 3) (0 : Fin 3) 0 ∉ RingHom.ker (tildeQHom K 3 3 2).toRingHom) ∧
      minorPoly (R := K) (id : Fin 3 → Fin 3) (id : Fin 3 → Fin 3) ∈
        RingHom.ker (tildeQHom K 3 3 2).toRingHom ∧
      minorPoly (R := K) (id : Fin 3 → Fin 3) (id : Fin 3 → Fin 3) ≠ 0 := by
  dsimp only
  let K := AlgebraicClosure ℚ
  have hh : 1 ≤ (2 : ℕ) := by decide
  have h12 := theorem_1_1_classical_invariants K 3 3 2
  have h19 := theorem_1_9_arc_invariants K 3 3 (h := 2) hh
  have hc := corollary_1_10_quotient K 3 3 (h := 2) hh
  have hx0_mem : tildeQHom K 3 3 2 (arcX (0 : Fin 3) (0 : Fin 3) 0) ∈
      glArcFixedSubalgebra K 3 3 2 := by
    rw [h19.1, tildeQHom_arcX]
    exact Algebra.subset_adjoin ⟨(0, 0, 0), rfl⟩
  have hx1_mem : tildeQHom K 3 3 2 (arcX (0 : Fin 3) (0 : Fin 3) 1) ∈
      glArcFixedSubalgebra K 3 3 2 := by
    rw [h19.1, tildeQHom_arcX]
    exact Algebra.subset_adjoin ⟨(0, 0, 1), rfl⟩
  have hbx_mem : baseX (K := K) 2 (0 : Fin 3) (0 : Fin 3) ∈ glBaseFixedSubalgebra K 3 3 2 := by
    rw [h12.1]; exact Algebra.subset_adjoin ⟨(0, 0), rfl⟩
  have hbx_ne : baseX (K := K) 2 (0 : Fin 3) (0 : Fin 3) ≠ 0 := fun hz ↦ by
    let ev := MvPolynomial.eval (R := K) (σ := BaseBVar 3 3 2) fun _ ↦ 1
    have h1 := congr_arg ev hz
    simp only [ev, baseX_def, baseA_def, baseB_def, map_sum, map_mul, MvPolynomial.eval_X,
      mul_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, map_zero] at h1
    norm_num at h1
  have hx0_ne : tildeQHom K 3 3 2 (arcX (0 : Fin 3) (0 : Fin 3) 0) ≠ 0 := fun hz ↦ by
    let ev := MvPolynomial.eval (R := K) (σ := ArcBVar 3 3 2) fun
      | .a 0 0 0 => 1
      | .b 0 0 0 => 1
      | _ => 0
    have hanti0 : Finset.antidiagonal 0 = {(0, 0)} := rfl
    have h1 := congr_arg ev hz
    simp only [ev, tildeQHom_arcX_eq_sum, hanti0, Finset.sum_singleton,
      Fin.sum_univ_two, Fin.isValue, arcA_def, arcB_def, map_add, map_mul,
      MvPolynomial.eval_X, mul_one, mul_zero, add_zero, map_zero] at h1
    exact one_ne_zero h1
  have hx1_ne : tildeQHom K 3 3 2 (arcX (0 : Fin 3) (0 : Fin 3) 1) ≠ 0 := fun hz ↦ by
    let ev := MvPolynomial.eval (R := K) (σ := ArcBVar 3 3 2) fun
      | .a 0 0 1 => 1
      | .b 0 0 0 => 1
      | _ => 0
    have hanti1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    have h1 := congr_arg ev hz
    rw [tildeQHom_arcX_eq_sum, hanti1, Finset.sum_pair (by decide : (0, 1) ≠ (1, 0))] at h1
    simp [ev, arcA_def, arcB_def, Fin.sum_univ_two] at h1
  have hdet_ker : minorPoly (R := K) (id : Fin 3 → Fin 3) (id : Fin 3 → Fin 3) ∈
      RingHom.ker (tildeQHom K 3 3 2).toRingHom := by
    rw [RingHom.mem_ker]; exact tildeQHom_minorPoly_eq_zero_of_lt id id (by decide)
  have hdet_ne : minorPoly (R := K) (id : Fin 3 → Fin 3) (id : Fin 3 → Fin 3) ≠ 0 := fun hz ↦ by
    let ev : ArcMatPoly K 3 3 →+* K :=
      MvPolynomial.eval fun ijk : ArcMatVar 3 3 ↦
        if ijk.2.2 = 0 ∧ ijk.1 = ijk.2.1 then (1 : K) else 0
    have hm : ev.mapMatrix
        (Matrix.of fun a b : Fin 3 ↦ arcX (R := K) (id a) (id b) 0) =
        (1 : Matrix (Fin 3) (Fin 3) K) := by
      ext a b; simp [ev, arcX_def, Matrix.one_apply]
    have h1 := congr_arg ev hz
    rw [minorPoly_def, RingHom.map_det, hm, Matrix.det_one, map_zero] at h1
    exact one_ne_zero h1
  refine ⟨inferInstance, isIntegral_determinantalArcScheme K 3 3 (h := 3) (by decide),
    h12.1, h19.1, hc.2.1, hbx_mem, hbx_ne, hx0_mem, hx0_ne, hx1_mem, hx1_ne,
    fun hker ↦ hx0_ne (RingHom.mem_ker.mp hker), hdet_ker, hdet_ne⟩

end NonVacuity

end Papers.arxiv_2108_06864

end
