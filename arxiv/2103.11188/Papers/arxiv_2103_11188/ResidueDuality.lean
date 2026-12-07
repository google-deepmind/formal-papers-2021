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

public import Papers.arxiv_2103_11188.Basic

/-!
# Nonspecialty Complementary Dimensions and Weil Residue Duality

This module formalizes the nonspecialty complementary-dimension lemma,
Appendix B, and the duality equivalence
`ev_P(S_m(F₀)) = K_y^{(m)}` (`\label{rem:S(F)=M}`, Section 4 remark) of
Isabella Panaccione, *"Attaining Sudan's decoding radius with no genus penalty for algebraic
geometry codes"* (`arXiv:2103.11188v2`).

## Main declarations

- `Papers.arxiv_2103_11188.coeff_add_nsmul_eq_zero`: evaluation-avoidance closure under
  `A + m • B`.
- `Papers.arxiv_2103_11188.nonspecial_bounds_of_bounds`,
  `Papers.arxiv_2103_11188.IsAmbientSplitting.finrank_eq_of_bounds`,
  `Papers.arxiv_2103_11188.ambientSplitting_finrank_one_and_two`: nonspecialty bounds and
  `\label{lem:dimZ}` (`dim Z₁`, `dim Z₂`).
- `Papers.arxiv_2103_11188.weilResiduePairing`,
  `Papers.arxiv_2103_11188.evalDualPairing`,
  `Papers.arxiv_2103_11188.weilResiduePairing_eq_dualMap_comp_evalDualPairing`,
  `Papers.arxiv_2103_11188.ambientComplEquivDualWeilDiff`: residue pairing `φ = Ψ^T ∘ φ̃` and
  `\label{prop:for_nothing_new}` isomorphism `Z_m ≃ₗ[k] Dual k Ω(F₀ + m • G - D)`.
- `Papers.arxiv_2103_11188.goppaDiffCode_add_nsmul_eq`,
  `Papers.arxiv_2103_11188.goppaDiffCode_add_nsmul_eq_of_perfectField`,
  `Papers.arxiv_2103_11188.locatorStepSpace_map_eq_powerErrorLocatingKernel_of_starProduct_eq`,
  `Papers.arxiv_2103_11188.locatorStepSpace_one_map_le_errorLocatingKernel`,
  `Papers.arxiv_2103_11188.locatorStepSpace_one_map_eq_errorLocatingKernel`,
  `Papers.arxiv_2103_11188.locatorStepSpace_one_map_eq_errorLocatingKernel_of_weilDifferential`,
  `Papers.arxiv_2103_11188.locatorStepSpace_map_eq_powerErrorLocatingKernel`,
  `Papers.arxiv_2103_11188.locatorStepSpace_map_eq_powerErrorLocatingKernel_of_perfectField`,
  `Papers.arxiv_2103_11188.locatorStepSpace_two_map_eq_powerErrorLocatingKernel`,
  `Papers.arxiv_2103_11188.locatorStepSpace_two_map_eq_powerErrorLocatingKernel_of_perfectField`,
  `Papers.arxiv_2103_11188.locatorStepSpace_two_map_eq_powerErrorLocatingKernel_of_standing`,
  `Papers.arxiv_2103_11188.`
  `locatorStepSpace_two_map_eq_powerErrorLocatingKernel_of_weilDifferential`:
  `\label{remannex}`, general `S_m = K_y^{(m)}` (without extraneous
  degree/nonspecialty bounds), and `\label{thm:S_2=M_2}`.

## Source correspondence

- `ms.tex` (`arXiv:2103.11188v2`):
  - Section 3.1 (`ms.tex:503–588`): `ambientSplitting_finrank_one_and_two`,
    `locatorStepSpace_one_map_le_errorLocatingKernel`,
    `locatorStepSpace_one_map_eq_errorLocatingKernel`,
    `locatorStepSpace_one_map_eq_errorLocatingKernel_of_weilDifferential`.
  - Section 3.2 & Section 4 (`ms.tex:598–601, 848–859`):
    `locatorStepSpace_two_map_eq_powerErrorLocatingKernel`,
    `locatorStepSpace_two_map_eq_powerErrorLocatingKernel_of_standing`,
    `locatorStepSpace_two_map_eq_powerErrorLocatingKernel_of_weilDifferential`,
    `locatorStepSpace_map_eq_powerErrorLocatingKernel`.
  - Appendix B (`ms.tex:1082–1167`):
    `ambientComplEquivDualWeilDiff`, `goppaDiffCode_add_nsmul_eq`,
    `locatorStepSpace_map_eq_powerErrorLocatingKernel_of_goppaDiffCode_eq`.

## Formalization Notes

In `ms.tex:1118`, `L(F + 2G)` is a typo for `L(F + 2G')`; in `ms.tex:845, 850`, `S_i(F)` and
`K_y^{(i)}` print exponent `2` and `1` in place of `i` (see `Errata.lean` and `README.md`).
-/

public section

namespace Papers.arxiv_2103_11188

open scoped BigOperators WithZero
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Divisor

/-! ### Part 1: Nonspecialty Bounds and Complementary Dimensions (`lem:dimZ`) -/

section NonspecialDimensions

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F]

/-- If `A` and `B` avoid `P`, then `A + m • B` avoids `P`. -/
theorem coeff_add_nsmul_eq_zero {P : ι → Place k F} {A B : Divisor k F}
    (hA : ∀ i, A.coeff (P i) = 0) (hB : ∀ i, B.coeff (P i) = 0) (m : ℕ) (i : ι) :
    (A + m • B).coeff (P i) = 0 := by
  rw [WeilDivisor.coeff_add, WeilDivisor.coeff_nsmul, hA i, hB i, mul_zero, add_zero]

private lemma coeff_nsmul_eq_zero {P : ι → Place k F} {A : Divisor k F}
    (hA : ∀ i, A.coeff (P i) = 0) (m : ℕ) (i : ι) : (m • A).coeff (P i) = 0 := by
  rw [WeilDivisor.coeff_nsmul, hA i, mul_zero]

variable [Fintype ι]

private lemma coeff_sub_goppaEvalDivisor_apply {P : ι → Place k F}
    (hPinj : Function.Injective P) {A : Divisor k F} (hA : ∀ i, A.coeff (P i) = 0) (i : ι) :
    (A - goppaEvalDivisor P).coeff (P i) = -1 := by
  rw [WeilDivisor.coeff_sub, hA i, coeff_goppaEvalDivisor_apply hPinj i, zero_sub]

/-- Under `(W + D - G').dim = 0`, `t + g ≤ deg F₀`, `g - 1 ≤ deg G`, `1 ≤ t`, `1 ≤ n`, and
`(m ≤ 2 ∨ 0 ≤ deg G)`, both `F₀ + m • G` and `F₀ + m • G' - D` have degree `> 2g - 2`. -/
theorem nonspecial_bounds_of_bounds (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {W F₀ G G' : Divisor k F} (hW : W.IsRiemannRochDivisor (genus k F))
    (hG' : ∀ i, G'.coeff (P i) = 0) (hdimG' : (W + goppaEvalDivisor P - G').dim = 0)
    {t m : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ Fintype.card ι)
    (hF₀deg : (t : ℤ) + (genus k F : ℤ) ≤ F₀.degree)
    (hGdeg : (genus k F : ℤ) - 1 ≤ G.degree) (hm1 : 1 ≤ m) (hmG : m ≤ 2 ∨ 0 ≤ G.degree) :
    2 * (genus k F : ℤ) - 2 < (F₀ + m • G).degree ∧
      2 * (genus k F : ℤ) - 2 < (F₀ + m • G' - goppaEvalDivisor P).degree := by
  have hG'deg := (surjective_goppaEvalLinearMap_of_dim_canonical_sub_eq_zero hF hex hPinj hP hW
    hG' hdimG').2.1
  have hmG' : G'.degree ≤ (m : ℤ) * G'.degree :=
    le_mul_of_one_le_left (by omega) (by exact_mod_cast hm1)
  refine ⟨?_, ?_⟩
  · rw [map_add, map_nsmul, nsmul_eq_mul]
    rcases hmG with hm2 | hGnn
    · have : m = 1 ∨ m = 2 := by omega
      rcases this with rfl | rfl <;> omega
    · have hmG_le : G.degree ≤ (m : ℤ) * G.degree :=
        le_mul_of_one_le_left hGnn (by exact_mod_cast hm1)
      omega
  · rw [map_sub, map_add, map_nsmul, nsmul_eq_mul, degree_goppaEvalDivisor hP]
    omega

/-- Nonspecial dimension `dim Z_m = deg(D - F₀ - m • G) + g - 1` from the standing degree
hypotheses of Sections 3 and 4 (`ms.tex:574–580, 829–835`). -/
theorem IsAmbientSplitting.finrank_eq_of_bounds (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {W F₀ G G' : Divisor k F}
    (hW : W.IsRiemannRochDivisor (genus k F)) (hG' : ∀ i, G'.coeff (P i) = 0)
    (hdimG' : (W + goppaEvalDivisor P - G').dim = 0) {t m : ℕ} (ht : 1 ≤ t)
    (hn : 1 ≤ Fintype.card ι) (hF₀deg : (t : ℤ) + (genus k F : ℤ) ≤ F₀.degree)
    (hGdeg : (genus k F : ℤ) - 1 ≤ G.degree) (hm1 : 1 ≤ m) (hmG : m ≤ 2 ∨ 0 ≤ G.degree)
    {Z : Submodule k F} (hZ : IsAmbientSplitting P F₀ G G' m Z) :
    (Module.finrank k Z : ℤ) =
      (goppaEvalDivisor P - F₀ - m • G).degree + (genus k F : ℤ) - 1 := by
  obtain ⟨hns1, hns2⟩ := nonspecial_bounds_of_bounds hF hex hPinj hP hW hG' hdimG' ht hn hF₀deg
    hGdeg hm1 hmG
  exact hZ.finrank_eq_of_nonspecial hF hex hns1 hns2

/-- **Lemma `lem:dimZ`** (`ms.tex:566–572`): complementary dimensions `dim Z₁` and `dim Z₂`. -/
theorem ambientSplitting_finrank_one_and_two (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {W F₀ G G' : Divisor k F}
    (hW : W.IsRiemannRochDivisor (genus k F)) (hG' : ∀ i, G'.coeff (P i) = 0)
    (hdimG' : (W + goppaEvalDivisor P - G').dim = 0) {t : ℕ} (ht : 1 ≤ t)
    (hn : 1 ≤ Fintype.card ι) (hF₀deg : (t : ℤ) + (genus k F : ℤ) ≤ F₀.degree)
    (hGdeg : (genus k F : ℤ) - 1 ≤ G.degree) {Z₁ Z₂ : Submodule k F}
    (hZ₁ : IsAmbientSplitting P F₀ G G' 1 Z₁) (hZ₂ : IsAmbientSplitting P F₀ G G' 2 Z₂) :
    (Module.finrank k Z₁ : ℤ) =
        (goppaEvalDivisor P - F₀ - G).degree + (genus k F : ℤ) - 1 ∧
      (Module.finrank k Z₂ : ℤ) =
        (goppaEvalDivisor P - F₀ - 2 • G).degree + (genus k F : ℤ) - 1 :=
  ⟨by
    have h1 := hZ₁.finrank_eq_of_bounds hF hex hPinj hP hW hG' hdimG' ht hn hF₀deg
      hGdeg le_rfl (Or.inl (by decide))
    simpa [one_nsmul] using h1,
   hZ₂.finrank_eq_of_bounds hF hex hPinj hP hW hG' hdimG' ht hn hF₀deg hGdeg
      (by decide) (Or.inl le_rfl)⟩

end NonspecialDimensions

/-! ### Part 2: Residue Pairing, `prop:for_nothing_new`, `remannex`, and `S_m = K_y^{(m)}` -/

section ResiduePairingAndEquivalence

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F]

private lemma goppaEvalCode_congr_divisor {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {A B : Divisor k F} (hAB : A = B) (hA : ∀ i, A.coeff (P i) = 0)
    (hB : ∀ i, B.coeff (P i) = 0) :
    goppaEvalCode hP hA = goppaEvalCode hP hB := by
  subst hAB; rfl

private lemma goppaEvalLinearMap_congr_val {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {M₁ M₂ : Divisor k F} (hM₁ : ∀ i, M₁.coeff (P i) = 0) (hM₂ : ∀ i, M₂.coeff (P i) = 0)
    (f₁ : riemannRochSpace M₁) (f₂ : riemannRochSpace M₂) (h : f₁.1 = f₂.1) :
    goppaEvalLinearMap hP hM₁ f₁ = goppaEvalLinearMap hP hM₂ f₂ := by
  ext i
  rw [goppaEvalLinearMap_apply, goppaEvalLinearMap_apply]
  exact congrArg ((P i).evalAtRational (hP i)) (Subtype.ext h)

private lemma goppaEvalLinearMap_pow {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {A : Divisor k F} (hA : ∀ i, A.coeff (P i) = 0) (f : riemannRochSpace A) (m : ℕ)
    (hmA : ∀ i, (m • A).coeff (P i) = 0 := coeff_nsmul_eq_zero hA m) :
    (goppaEvalLinearMap hP hA f) ^ m =
      goppaEvalLinearMap hP hmA
        ⟨f.1 ^ m, by simpa [natCast_zsmul] using pow_mem_riemannRochSpace_zsmul f.2 m⟩ := by
  ext i
  rw [Pi.pow_apply, goppaEvalLinearMap_apply, goppaEvalLinearMap_apply]
  have hpow : (⟨f.1 ^ m, mem_integers_of_mem_riemannRochSpace (hmA i)
      (by simpa [natCast_zsmul] using pow_mem_riemannRochSpace_zsmul f.2 m)⟩ :
      (P i).integers) = ⟨f.1, mem_integers_of_mem_riemannRochSpace (hA i) f.2⟩ ^ m :=
    Subtype.ext (by simp)
  rw [hpow, map_pow]

private lemma repartitionDualComponent_apply_eq_evalAtRational_mul'
    {D : Divisor k F} {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hω : ω ∈ weilDifferentialFiltration D) {Q : Place k F} (hQ : Q.degree = 1)
    (hDQ : D.coeff Q = -1) (z : Q.integers) :
    repartitionDualComponent ω Q (z : F) =
      Q.evalAtRational hQ z * repartitionDualComponent ω Q 1 := by
  set c : k := Q.evalAtRational hQ z
  have hlt : Q.valuation ((z : F) - algebraMap k F c) < 1 :=
    Q.valuation_sub_evalAtRational_lt_one hQ z
  have hle : Q.valuation ((z : F) - algebraMap k F c) ≤ WithZero.exp (D.coeff Q) := by
    rw [hDQ]
    rcases eq_or_ne ((z : F) - algebraMap k F c) 0 with h0 | h0
    · simp [h0]
    · have hpos := (Q.valuation_lt_one_iff_ord_pos h0).mp hlt
      rw [Q.valuation_eq_exp_neg_ord h0, WithZero.exp_le_exp]
      omega
  have hkill := repartitionDualComponent_apply_eq_zero_of_le hω Q hle
  have hsmul : algebraMap k F c = c • (1 : F) := by rw [Algebra.smul_def, mul_one]
  rw [map_sub, hsmul, map_smul, smul_eq_mul, sub_eq_zero] at hkill
  exact hkill

variable [Fintype ι]

/-- The residue pairing `φ : L(F₀ + m • G') →ₗ[k] Dual k (Ω(F₀ + m • G - D))` mapping `f` to
`ω ↦ ∑ i, Res_{P_i}(f ω)` (`ms.tex:1090`). -/
noncomputable def weilResiduePairing (P : ι → Place k F) (F₀ G G' : Divisor k F) (m : ℕ) :
    riemannRochSpace (F₀ + m • G') →ₗ[k]
      Module.Dual k ↥(weilDifferentialFiltration (F₀ + m • G - goppaEvalDivisor P)) where
  toFun f :=
    { toFun := fun ω ↦ ∑ i : ι, repartitionDualComponent ω.1 (P i) f.1
      map_add' := fun ω η ↦ by
        simp only [repartitionDualComponent_apply, Submodule.coe_add, LinearMap.add_apply,
          Finset.sum_add_distrib]
      map_smul' := fun c ω ↦ by
        simp only [repartitionDualComponent_apply, SetLike.val_smul, LinearMap.smul_apply,
          smul_eq_mul, Finset.mul_sum, RingHom.id_apply] }
  map_add' f g := by ext ω; simp [map_add, Finset.sum_add_distrib]
  map_smul' c f := by ext ω; simp [SetLike.val_smul, map_smul, smul_eq_mul, Finset.mul_sum]

@[simp]
theorem weilResiduePairing_apply (P : ι → Place k F) (F₀ G G' : Divisor k F) (m : ℕ)
    (f : riemannRochSpace (F₀ + m • G'))
    (ω : ↥(weilDifferentialFiltration (F₀ + m • G - goppaEvalDivisor P))) :
    weilResiduePairing P F₀ G G' m f ω = ∑ i : ι, repartitionDualComponent ω.1 (P i) f.1 :=
  (rfl)

/-- The evaluation dual pairing `φ̃ : L(F₀ + m • G') →ₗ[k] Dual k (ι → k)` mapping `f` to
`a ↦ ∑ i, a i * ev_{P_i}(f)` (`ms.tex:1100–1101`). -/
noncomputable def evalDualPairing {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {F₀ G' : Divisor k F} (hF₀ : ∀ i, F₀.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (m : ℕ) :
    riemannRochSpace (F₀ + m • G') →ₗ[k] Module.Dual k (ι → k) where
  toFun f :=
    { toFun := fun a ↦ goppaEvalLinearMap hP (coeff_add_nsmul_eq_zero hF₀ hG' m) f ⬝ᵥ a
      map_add' := fun a b ↦ dotProduct_add _ a b
      map_smul' := fun c a ↦ by rw [dotProduct_smul, RingHom.id_apply] }
  map_add' f g := by ext a; simp [map_add, add_dotProduct]
  map_smul' c f := by ext a; simp [map_smul, smul_dotProduct]

@[simp]
theorem evalDualPairing_apply {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {F₀ G' : Divisor k F} (hF₀ : ∀ i, F₀.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (m : ℕ)
    (f : riemannRochSpace (F₀ + m • G')) (a : ι → k) :
    evalDualPairing hP hF₀ hG' m f a =
      goppaEvalLinearMap hP (coeff_add_nsmul_eq_zero hF₀ hG' m) f ⬝ᵥ a :=
  (rfl)

/-- Diagram factorization `φ = Ψ^T ∘ φ̃` (`ms.tex:1118–1123`), where `Ψ = goppaDiffLinearMap`. -/
theorem weilResiduePairing_eq_dualMap_comp_evalDualPairing {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {F₀ G G' : Divisor k F} (hF₀ : ∀ i, F₀.coeff (P i) = 0)
    (hG : ∀ i, G.coeff (P i) = 0) (hG' : ∀ i, G'.coeff (P i) = 0) (m : ℕ) :
    weilResiduePairing P F₀ G G' m =
      (goppaDiffLinearMap P (F₀ + m • G)).dualMap.comp (evalDualPairing hP hF₀ hG' m) := by
  ext f ω
  rw [LinearMap.comp_apply, LinearMap.dualMap_apply, evalDualPairing_apply,
    weilResiduePairing_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [goppaDiffLinearMap_apply, goppaEvalLinearMap_apply]
  exact repartitionDualComponent_apply_eq_evalAtRational_mul' ω.2 (hP i)
    (coeff_sub_goppaEvalDivisor_apply hPinj (coeff_add_nsmul_eq_zero hF₀ hG m) i)
    ⟨f.1, mem_integers_of_mem_riemannRochSpace
      (coeff_add_nsmul_eq_zero hF₀ hG' m i) f.2⟩

/-- Surjectivity of `φ̃` when `2g - 2 < deg(F₀ + m • G' - D)` (`ms.tex:1124–1131`). -/
theorem surjective_evalDualPairing_of_nonspecial (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {F₀ G' : Divisor k F} (hF₀ : ∀ i, F₀.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (m : ℕ)
    (hnsG' : 2 * (genus k F : ℤ) - 2 < (F₀ + m • G' - goppaEvalDivisor P).degree) :
    Function.Surjective (evalDualPairing hP hF₀ hG' m) := by
  classical
  have hnsTop : 2 * (genus k F : ℤ) - 2 < (F₀ + m • G').degree := by
    rw [map_sub, degree_goppaEvalDivisor hP] at hnsG'; omega
  have hrange : goppaEvalCode hP (coeff_add_nsmul_eq_zero hF₀ hG' m) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := intCast_finrank_goppaEvalCode hF hPinj hP (coeff_add_nsmul_eq_zero hF₀ hG' m)
    have h2 := dim_eq_degree_sub_genus_add_one hF hex hnsTop
    have h3 := dim_eq_degree_sub_genus_add_one hF hex hnsG'
    rw [map_sub, degree_goppaEvalDivisor hP] at h3
    rw [Module.finrank_pi]; omega
  rw [goppaEvalCode_def, LinearMap.range_eq_top] at hrange
  intro ψ
  obtain ⟨f, hf⟩ := hrange (fun i ↦ ψ (Pi.single i (1 : k)))
  refine ⟨f, LinearMap.ext fun a ↦ ?_⟩
  rw [evalDualPairing_apply, hf, dotProduct]
  have ha : a = ∑ i : ι, a i • Pi.single i (1 : k) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [ha, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- Surjectivity of `φ` when `2g - 2 < deg(F₀ + m • G)` and `2g - 2 < deg(F₀ + m • G' - D)`
(`ms.tex:1100–1131`). -/
theorem surjective_weilResiduePairing_of_nonspecial (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F} (hF₀ : ∀ i, F₀.coeff (P i) = 0)
    (hG : ∀ i, G.coeff (P i) = 0) (hG' : ∀ i, G'.coeff (P i) = 0) (m : ℕ)
    (hnsG : 2 * (genus k F : ℤ) - 2 < (F₀ + m • G).degree)
    (hnsG' : 2 * (genus k F : ℤ) - 2 < (F₀ + m • G' - goppaEvalDivisor P).degree) :
    Function.Surjective (weilResiduePairing P F₀ G G' m) := by
  rw [weilResiduePairing_eq_dualMap_comp_evalDualPairing hPinj hP hF₀ hG hG' m]
  exact (LinearMap.dualMap_surjective_of_injective
    (goppaDiffLinearMap_injective_of_two_mul_genus_sub_two_lt_degree hF hex hPinj hP
      (coeff_add_nsmul_eq_zero hF₀ hG m) hnsG)).comp
    (surjective_evalDualPairing_of_nonspecial hF hex hPinj hP hF₀ hG' m hnsG')

/-- Kernel inclusion `(L(F₀ + m • G) ⊔ L(F₀ + m • G' - D)) ≤ ker φ` (`ms.tex:1131–1134`). -/
theorem sup_le_ker_weilResiduePairing (hF : IsFunctionField k F) {P : ι → Place k F}
    (hPinj : Function.Injective P) {F₀ G G' : Divisor k F}
    (hF₀ : ∀ i, F₀.coeff (P i) = 0) (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (m : ℕ) :
    (riemannRochSpace (F₀ + m • G) ⊔
        riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P)).submoduleOf
      (riemannRochSpace (F₀ + m • G')) ≤ LinearMap.ker (weilResiduePairing P F₀ G G' m) := by
  classical
  rintro ⟨x, hx⟩ hmem
  rw [LinearMap.mem_ker]
  obtain ⟨g, hg, h, hh, rfl⟩ := Submodule.mem_sup.mp hmem
  ext ω
  rw [weilResiduePairing_apply, LinearMap.zero_apply]
  have hres_g : ∑ i : ι, repartitionDualComponent ω.1 (P i) g = 0 := by
    have hωS := weilDifferentialFiltration_le_weilDifferentialSpace _ ω.2
    have hsum0 := finsum_repartitionDualComponent_eq_zero hF hωS g
    have hsupp : Function.support (fun Q ↦ repartitionDualComponent ω.1 Q g) ⊆
        Finset.univ.image P := fun Q hQ ↦ by
      rw [Function.mem_support] at hQ
      by_contra hnot
      rw [Finset.mem_coe, Finset.mem_image] at hnot
      push Not at hnot
      have hcoeff : (F₀ + m • G - goppaEvalDivisor P).coeff Q = (F₀ + m • G).coeff Q := by
        rw [WeilDivisor.coeff_sub,
          coeff_goppaEvalDivisor_of_forall_ne fun i ↦ (hnot i (Finset.mem_univ i)).symm, sub_zero]
      exact hQ (repartitionDualComponent_apply_eq_zero_of_le ω.2 Q
        (hcoeff ▸ mem_riemannRochSpace_iff.mp hg Q))
    rw [finsum_eq_sum_of_support_subset _ hsupp,
      Finset.sum_image fun i _ j _ hij ↦ hPinj hij] at hsum0
    exact hsum0
  have hres_h : ∑ i : ι, repartitionDualComponent ω.1 (P i) h = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hcoeff_eq : (F₀ + m • G' - goppaEvalDivisor P).coeff (P i) =
        (F₀ + m • G - goppaEvalDivisor P).coeff (P i) := by
      rw [coeff_sub_goppaEvalDivisor_apply hPinj (coeff_add_nsmul_eq_zero hF₀ hG' m) i,
        coeff_sub_goppaEvalDivisor_apply hPinj (coeff_add_nsmul_eq_zero hF₀ hG m) i]
    exact repartitionDualComponent_apply_eq_zero_of_le ω.2 (P i)
      (hcoeff_eq ▸ mem_riemannRochSpace_iff.mp hh (P i))
  simp_rw [map_add, Finset.sum_add_distrib, hres_g, hres_h, add_zero]

private lemma ambientCompl_map_bijective (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {F₀ G G' : Divisor k F} (hF₀ : ∀ i, F₀.coeff (P i) = 0) (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) {m : ℕ} {Z : Submodule k F}
    (hZ : IsAmbientSplitting P F₀ G G' m Z) (hdeg : (F₀ + m • G).degree < Fintype.card ι)
    (hnsG : 2 * (genus k F : ℤ) - 2 < (F₀ + m • G).degree)
    (hnsG' : 2 * (genus k F : ℤ) - 2 < (F₀ + m • G' - goppaEvalDivisor P).degree) :
    Function.Bijective
      ((weilResiduePairing P F₀ G G' m).comp (Submodule.inclusion hZ.le_riemannRochSpace)) := by
  let φZ := (weilResiduePairing P F₀ G G' m).comp (Submodule.inclusion hZ.le_riemannRochSpace)
  have hsurj_φ := surjective_weilResiduePairing_of_nonspecial hF hex hPinj hP hF₀ hG hG' m
    hnsG hnsG'
  have hker := sup_le_ker_weilResiduePairing hF hPinj hF₀ hG hG' m
  have hsurj : Function.Surjective φZ := by
    intro η
    obtain ⟨f, rfl⟩ := hsurj_φ η
    let z := projComplSummand hZ f
    have hfsub_ker : f - ⟨z.1, hZ.le_riemannRochSpace z.2⟩ ∈
        LinearMap.ker (weilResiduePairing P F₀ G G' m) :=
      hker (sub_projComplSummand_mem_sup hZ f)
    refine ⟨z, ?_⟩
    rw [LinearMap.mem_ker] at hfsub_ker
    have hsplit : f = (f - ⟨z.1, hZ.le_riemannRochSpace z.2⟩) +
        ⟨z.1, hZ.le_riemannRochSpace z.2⟩ := (sub_add_cancel f _).symm
    change weilResiduePairing P F₀ G G' m ⟨z.1, hZ.le_riemannRochSpace z.2⟩ =
      weilResiduePairing P F₀ G G' m f
    conv_rhs => rw [hsplit, map_add, hfsub_ker, zero_add]
  have hdim_Z : (Module.finrank k Z : ℤ) =
      (goppaEvalDivisor P - F₀ - m • G).degree + (genus k F : ℤ) - 1 :=
    hZ.finrank_eq_of_nonspecial hF hex hnsG hnsG'
  have hdim_Ω : (Module.finrank k
      (Module.Dual k ↥(weilDifferentialFiltration (F₀ + m • G - goppaEvalDivisor P))) : ℤ) =
      (goppaEvalDivisor P - F₀ - m • G).degree + (genus k F : ℤ) - 1 := by
    rw [Subspace.dual_finrank_eq, finrank_weilDifferentialFiltration hF hex,
      Divisor.indexOfSpecialty_def]
    have hneg : (F₀ + m • G - goppaEvalDivisor P).degree < 0 := by
      rw [map_sub, degree_goppaEvalDivisor hP]; omega
    rw [Divisor.dim_eq_zero_of_degree_neg hF hneg, Nat.cast_zero, zero_sub, map_sub, map_sub,
      map_sub, map_add]
    ring
  have hfin_Z : FiniteDimensional k Z := by
    have := finiteDimensional_riemannRochSpace hF (F₀ + m • G')
    exact Module.Finite.of_injective (Submodule.inclusion hZ.le_riemannRochSpace)
      (Submodule.inclusion_injective hZ.le_riemannRochSpace)
  have heq_dim : Module.finrank k Z = Module.finrank k
      (Module.Dual k ↥(weilDifferentialFiltration (F₀ + m • G - goppaEvalDivisor P))) := by omega
  have hrk := LinearMap.finrank_range_add_finrank_ker φZ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, heq_dim] at hrk
  have hker0 : LinearMap.ker φZ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  exact ⟨LinearMap.ker_eq_bot.mp hker0, hsurj⟩

/-- **Proposition `prop:for_nothing_new`** (`ms.tex:1089–1139`): under `deg(F₀ + m • G) < n`,
`2g - 2 < deg(F₀ + m • G)`, and `2g - 2 < deg(F₀ + m • G' - D)`, the residue pairing restricts
to a linear isomorphism `Z_m ≃ₗ[k] Dual k (Ω(F₀ + m • G - D))`. -/
noncomputable def ambientComplEquivDualWeilDiff (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F} (hF₀ : ∀ i, F₀.coeff (P i) = 0)
    (hG : ∀ i, G.coeff (P i) = 0) (hG' : ∀ i, G'.coeff (P i) = 0) {m : ℕ}
    {Z : Submodule k F} (hZ : IsAmbientSplitting P F₀ G G' m Z)
    (hdeg : (F₀ + m • G).degree < Fintype.card ι)
    (hnsG : 2 * (genus k F : ℤ) - 2 < (F₀ + m • G).degree)
    (hnsG' : 2 * (genus k F : ℤ) - 2 < (F₀ + m • G' - goppaEvalDivisor P).degree) :
    Z ≃ₗ[k] Module.Dual k ↥(weilDifferentialFiltration (F₀ + m • G - goppaEvalDivisor P)) :=
  LinearEquiv.ofBijective
    ((weilResiduePairing P F₀ G G' m).comp (Submodule.inclusion hZ.le_riemannRochSpace))
    (ambientCompl_map_bijective hF hex hPinj hP hF₀ hG hG' hZ hdeg hnsG hnsG')

@[simp]
theorem ambientComplEquivDualWeilDiff_apply (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F} (hF₀ : ∀ i, F₀.coeff (P i) = 0)
    (hG : ∀ i, G.coeff (P i) = 0) (hG' : ∀ i, G'.coeff (P i) = 0) {m : ℕ}
    {Z : Submodule k F} (hZ : IsAmbientSplitting P F₀ G G' m Z)
    (hdeg : (F₀ + m • G).degree < Fintype.card ι)
    (hnsG : 2 * (genus k F : ℤ) - 2 < (F₀ + m • G).degree)
    (hnsG' : 2 * (genus k F : ℤ) - 2 < (F₀ + m • G' - goppaEvalDivisor P).degree) (z : Z) :
    ambientComplEquivDualWeilDiff hF hex hPinj hP hF₀ hG hG' hZ hdeg hnsG hnsG' z =
      weilResiduePairing P F₀ G G' m ⟨z.1, hZ.le_riemannRochSpace z.2⟩ :=
  (rfl)

/-- For `m = 1`, `C_Ω(P, F₀ + 1 • G) = B` whenever `B^⊥ = C_L(P, F₀ + G)`. -/
theorem goppaDiffCode_add_one_smul_eq (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {F₀ G : Divisor k F} (hF₀ : ∀ i, F₀.coeff (P i) = 0) (hG : ∀ i, G.coeff (P i) = 0)
    {B : LinearCode k ι}
    (hB : B.euclideanDual = goppaEvalCode hP (coeff_add_nsmul_eq_zero hF₀ hG 1)) :
    goppaDiffCode P (F₀ + 1 • G) = B := by
  rw [goppaDiffCode_eq_euclideanDual_goppaEvalCode hF hex hPinj hP
    (coeff_add_nsmul_eq_zero hF₀ hG 1), ← hB, Submodule.euclideanDual_euclideanDual]

/-- If `ω` has order `-1` and `G`, `F₀` avoid injective `P`, then `(ω) + D - G - F₀` avoids `P`. -/
theorem coeff_weilDifferentialDivisor_add_sub_sub_eq_zero (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    {ω : Module.Dual k ↥(repartitionSpace k F)} (hωmem : ω ∈ weilDifferentialSpace k F)
    (hω0 : ω ≠ 0) (hW : ∀ i, weilDifferentialOrder hF hex hωmem hω0 (P i) = -1)
    {G F₀ : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) (hF₀ : ∀ i, F₀.coeff (P i) = 0)
    (i : ι) :
    (weilDifferentialDivisor hF hex hωmem hω0 + goppaEvalDivisor P - G - F₀).coeff (P i) = 0 := by
  rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_sub, WeilDivisor.coeff_add,
    coeff_weilDifferentialDivisor hF hex hωmem hω0 (P i), hW i,
    coeff_goppaEvalDivisor_apply hPinj i, hG i, hF₀ i]
  ring

private lemma euclideanDual_goppaEvalCode_weilDiff_sub_sub (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hωmem : ω ∈ weilDifferentialSpace k F) (hω0 : ω ≠ 0)
    (hW : ∀ i, weilDifferentialOrder hF hex hωmem hω0 (P i) = -1)
    (hres : ∀ i, repartitionDualComponent ω (P i) 1 = 1) {F₀ G : Divisor k F}
    (hF₀ : ∀ i, F₀.coeff (P i) = 0) (hG : ∀ i, G.coeff (P i) = 0) :
    (goppaEvalCode hP (coeff_weilDifferentialDivisor_add_sub_sub_eq_zero hF hex hPinj hωmem hω0
      hW hG hF₀)).euclideanDual =
      goppaEvalCode hP (coeff_add_nsmul_eq_zero hF₀ hG 1) := by
  let W := weilDifferentialDivisor hF hex hωmem hω0
  have hF1G := coeff_add_nsmul_eq_zero hF₀ hG 1
  have hWDGF :=
    coeff_weilDifferentialDivisor_add_sub_sub_eq_zero hF hex hPinj hωmem hω0 hW hG hF₀
  have hWD_F1G : ∀ i, (W + goppaEvalDivisor P - (F₀ + 1 • G)).coeff (P i) = 0 := fun i ↦ by
    rw [show W + goppaEvalDivisor P - (F₀ + 1 • G) = W + goppaEvalDivisor P - G - F₀ by
      rw [one_nsmul]; abel]
    exact hWDGF i
  have h1 := euclideanDual_goppaEvalCode_eq_goppaEvalCode hF hex hPinj hP hωmem hω0 hW hres
    hF1G hWD_F1G
  have h2 : goppaEvalCode hP hWD_F1G = goppaEvalCode hP hWDGF :=
    goppaEvalCode_congr_divisor hP (by rw [one_nsmul]; abel) hWD_F1G hWDGF
  rw [← h2, ← h1, Submodule.euclideanDual_euclideanDual]

private lemma goppaEvalCode_mul_pow_eq_of_mumford [Algebra.IsGeometricallyReduced k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F}
    (hP : ∀ i, (P i).degree = 1) {F₀ G : Divisor k F} (hF₀ : ∀ i, F₀.coeff (P i) = 0)
    (hG : ∀ i, G.coeff (P i) = 0) {B : LinearCode k ι}
    (hB : B.euclideanDual = goppaEvalCode hP (coeff_add_nsmul_eq_zero hF₀ hG 1))
    {m : ℕ} (hm : 1 ≤ m)
    (hmum : m = 1 ∨
      (2 * (genus k F : ℤ) ≤ G.degree ∧ 2 * (genus k F : ℤ) + 1 ≤ (F₀ + G).degree) ∨
      (2 * (genus k F : ℤ) + 1 ≤ G.degree ∧ 2 * (genus k F : ℤ) ≤ (F₀ + G).degree)) :
    B.euclideanDual * goppaEvalCode hP hG ^ (m - 1) =
      goppaEvalCode hP (coeff_add_nsmul_eq_zero hF₀ hG m) := by
  rcases eq_or_lt_of_le hm with rfl | _
  · simp only [Nat.sub_self, pow_zero, Submodule.one_eq_repetitionCode,
      Submodule.mul_repetitionCode, hB]
  · have hmul_bounds := hmum.resolve_left (by omega)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    simp only [Nat.add_sub_cancel]
    have hFG : ∀ i, (F₀ + G).coeff (P i) = 0 := fun i ↦ by
      rw [WeilDivisor.coeff_add, hF₀ i, hG i, add_zero]
    have hB' : B.euclideanDual = goppaEvalCode hP hFG :=
      hB.trans (goppaEvalCode_congr_divisor hP (by rw [one_nsmul])
        (coeff_add_nsmul_eq_zero hF₀ hG 1) hFG)
    have hsum_eq : F₀ + G + n • G = F₀ + (n + 1) • G := by rw [add_assoc, ← succ_nsmul']
    have hsum_c : ∀ i, (F₀ + G + n • G).coeff (P i) = 0 := fun i ↦ by
      rw [hsum_eq]; exact coeff_add_nsmul_eq_zero hF₀ hG (n + 1) i
    have h_eq : goppaEvalCode hP hFG * goppaEvalCode hP hG ^ n = goppaEvalCode hP hsum_c := by
      rcases hmul_bounds with ⟨hG2g, hFG2g⟩ | ⟨hG2g, hFG2g⟩
      · exact goppaEvalCode_mul_pow_eq_of_two_mul_genus_add_one_le_degree hF hex hP hFG2g hG2g
          hFG hG n hsum_c
      · exact goppaEvalCode_mul_pow_eq_of_two_mul_genus_le_degree hF hex hP hFG2g hG2g
          hFG hG (by omega) hsum_c
    exact hB' ▸ h_eq.trans (goppaEvalCode_congr_divisor hP hsum_eq hsum_c _)

/-- **Remark `remannex`** (`ms.tex:1140–1144`): for any `1 ≤ m` under Mumford normal generation,
`C_Ω(P, F₀ + m • G) = (B^⊥ * C ^ (m - 1))^⊥` whenever `B^⊥ = C_L(P, F₀ + G)`. -/
theorem goppaDiffCode_add_nsmul_eq [Algebra.IsGeometricallyReduced k F] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {F₀ G : Divisor k F} (hF₀ : ∀ i, F₀.coeff (P i) = 0)
    (hG : ∀ i, G.coeff (P i) = 0) {B : LinearCode k ι}
    (hB : B.euclideanDual = goppaEvalCode hP (coeff_add_nsmul_eq_zero hF₀ hG 1))
    {m : ℕ} (hm : 1 ≤ m)
    (hmum : m = 1 ∨
      (2 * (genus k F : ℤ) ≤ G.degree ∧ 2 * (genus k F : ℤ) + 1 ≤ (F₀ + G).degree) ∨
      (2 * (genus k F : ℤ) + 1 ≤ G.degree ∧ 2 * (genus k F : ℤ) ≤ (F₀ + G).degree)) :
    goppaDiffCode P (F₀ + m • G) =
      (B.euclideanDual * goppaEvalCode hP hG ^ (m - 1)).euclideanDual := by
  rw [goppaEvalCode_mul_pow_eq_of_mumford hF hex hP hF₀ hG hB hm hmum,
    goppaDiffCode_eq_euclideanDual_goppaEvalCode hF hex hPinj hP
      (coeff_add_nsmul_eq_zero hF₀ hG m)]

/-- Normalized-`ω` realization of `remannex`: defining `W = (ω)` and `B = C_L(P, W + D - G - F₀)`
automatically yields `B^⊥ = C_L(P, F₀ + G)` and `C_Ω(P, F₀ + m • G) = (B^⊥ * C ^ (m - 1))^⊥`. -/
theorem goppaDiffCode_add_nsmul_eq_of_weilDifferential [Algebra.IsGeometricallyReduced k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {ω : Module.Dual k ↥(repartitionSpace k F)} (hωmem : ω ∈ weilDifferentialSpace k F)
    (hω0 : ω ≠ 0) (hW : ∀ i, weilDifferentialOrder hF hex hωmem hω0 (P i) = -1)
    (hres : ∀ i, repartitionDualComponent ω (P i) 1 = 1) {F₀ G : Divisor k F}
    (hF₀ : ∀ i, F₀.coeff (P i) = 0) (hG : ∀ i, G.coeff (P i) = 0) {m : ℕ} (hm : 1 ≤ m)
    (hmum : m = 1 ∨
      (2 * (genus k F : ℤ) ≤ G.degree ∧ 2 * (genus k F : ℤ) + 1 ≤ (F₀ + G).degree) ∨
      (2 * (genus k F : ℤ) + 1 ≤ G.degree ∧ 2 * (genus k F : ℤ) ≤ (F₀ + G).degree)) :
    let hWDGF := coeff_weilDifferentialDivisor_add_sub_sub_eq_zero hF hex hPinj hωmem hω0 hW hG hF₀
    goppaDiffCode P (F₀ + m • G) =
      ((goppaEvalCode hP hWDGF).euclideanDual * goppaEvalCode hP hG ^ (m - 1)).euclideanDual :=
  goppaDiffCode_add_nsmul_eq hF hex hPinj hP hF₀ hG
    (euclideanDual_goppaEvalCode_weilDiff_sub_sub hF hex hPinj hP hωmem hω0 hW hres hF₀ hG)
    hm hmum

/-- Core `S_m` vs `K_y^{(m)}` membership equivalence (`ms.tex:1148–1167`) given any realization
`C_Ω(P, F₀ + m • G) = (B^⊥ * C ^ (m - 1))^⊥`. -/
theorem mem_locatorStepSpace_iff_mem_powerErrorLocatingKernel_of_goppaDiffCode_eq
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F}
    (hF₀ : ∀ i, F₀.coeff (P i) = 0) (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G') {fy : riemannRochSpace G'} {y : ι → k}
    (hfy : goppaEvalLinearMap hP hG' fy = y) {m : ℕ}
    (hdeg : (F₀ + m • G).degree < Fintype.card ι)
    (hnsG : 2 * (genus k F : ℤ) - 2 < (F₀ + m • G).degree)
    (hnsG' : 2 * (genus k F : ℤ) - 2 < (F₀ + m • G' - goppaEvalDivisor P).degree)
    {B : LinearCode k ι}
    (hdiff : goppaDiffCode P (F₀ + m • G) =
      (B.euclideanDual * goppaEvalCode hP hG ^ (m - 1)).euclideanDual)
    (Γ : riemannRochSpace F₀) :
    Γ.1 ∈ locatorStepSpace P G G' fy.1 m F₀ ↔
      goppaEvalLinearMap hP hF₀ Γ ∈
        (goppaEvalCode hP hF₀).powerErrorLocatingKernel B (goppaEvalCode hP hG) m y := by
  obtain ⟨Z, hZ⟩ := exists_ambientSplitting hF hPinj hP hG hG' hGG' hdeg
  let e := ambientComplEquivDualWeilDiff hF hex hPinj hP hF₀ hG hG' hZ hdeg hnsG hnsG'
  have hker := sup_le_ker_weilResiduePairing hF hPinj hF₀ hG hG' m
  let p := mulPowLinearMap fy.2 m F₀ Γ
  have hprod : goppaEvalLinearMap hP (coeff_add_nsmul_eq_zero hF₀ hG' m) p =
      goppaEvalLinearMap hP hF₀ Γ * y ^ m := by
    have hpow := goppaEvalLinearMap_pow hP hG' fy m
    have hmul := goppaEvalLinearMap_mul hP hF₀ (coeff_nsmul_eq_zero hG' m)
      (coeff_add_nsmul_eq_zero hF₀ hG' m) Γ
      ⟨fy.1 ^ m, by simpa [natCast_zsmul] using pow_mem_riemannRochSpace_zsmul fy.2 m⟩
    have hcongr : goppaEvalLinearMap hP (coeff_add_nsmul_eq_zero hF₀ hG' m) p =
        goppaEvalLinearMap hP (coeff_add_nsmul_eq_zero hF₀ hG' m)
          ⟨Γ.1 * (⟨fy.1 ^ m, by
            simpa [natCast_zsmul] using pow_mem_riemannRochSpace_zsmul fy.2 m⟩ :
            riemannRochSpace (m • G')).1, mul_mem_riemannRochSpace_add Γ.2 (by
              simpa [natCast_zsmul] using pow_mem_riemannRochSpace_zsmul fy.2 m)⟩ :=
      goppaEvalLinearMap_congr_val hP _ _ _ _ (coe_mulPowLinearMap_apply fy.2 m F₀ Γ)
    rw [hcongr, ← hmul, ← hpow, hfy]
  rw [mem_locatorStepSpace_iff_projComplSummand_eq_zero fy.2 hZ Γ.2,
    Submodule.mem_powerErrorLocatingKernel_iff]
  have hA : goppaEvalLinearMap hP hF₀ Γ ∈ goppaEvalCode hP hF₀ :=
    mem_goppaEvalCode_iff.mpr ⟨Γ, rfl⟩
  rw [and_iff_right hA, ← e.map_eq_zero_iff, ambientComplEquivDualWeilDiff_apply]
  let z := projComplSummand hZ p
  have hφ_eq : weilResiduePairing P F₀ G G' m ⟨z.1, hZ.le_riemannRochSpace z.2⟩ =
      weilResiduePairing P F₀ G G' m p := by
    have hs_mem : p - ⟨z.1, hZ.le_riemannRochSpace z.2⟩ ∈
        (riemannRochSpace (F₀ + m • G) ⊔
          riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P)).submoduleOf
          (riemannRochSpace (F₀ + m • G')) :=
      sub_projComplSummand_mem_sup hZ p
    have hs := hker hs_mem
    rw [LinearMap.mem_ker] at hs
    have hsplit : p = (p - ⟨z.1, hZ.le_riemannRochSpace z.2⟩) +
        ⟨z.1, hZ.le_riemannRochSpace z.2⟩ := (sub_add_cancel p _).symm
    conv_rhs => rw [hsplit, map_add, hs, zero_add]
  rw [hφ_eq]
  change weilResiduePairing P F₀ G G' m p = 0 ↔ _
  rw [weilResiduePairing_eq_dualMap_comp_evalDualPairing hPinj hP hF₀ hG hG' m,
    LinearMap.comp_apply, LinearMap.ext_iff]
  simp only [LinearMap.dualMap_apply, evalDualPairing_apply, LinearMap.zero_apply]
  rw [hprod]
  refine ⟨fun h b hb ↦ ?_, fun h ω ↦ ?_⟩
  · rw [← hdiff, mem_goppaDiffCode_iff] at hb
    obtain ⟨ω, rfl⟩ := hb
    exact h ω
  · exact h _ (hdiff ▸ mem_goppaDiffCode_iff.mpr ⟨ω, rfl⟩)

/-- Image equality `ev_P(S_m(F₀)) = K_y^{(m)}` given `C_Ω(P, F₀ + m • G) = (B^⊥ * C^(m-1))^⊥`
(`ms.tex:1148–1167`). -/
theorem locatorStepSpace_map_eq_powerErrorLocatingKernel_of_goppaDiffCode_eq
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F}
    (hF₀ : ∀ i, F₀.coeff (P i) = 0) (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G') {fy : riemannRochSpace G'} {y : ι → k}
    (hfy : goppaEvalLinearMap hP hG' fy = y) {m : ℕ}
    (hdeg : (F₀ + m • G).degree < Fintype.card ι)
    (hnsG : 2 * (genus k F : ℤ) - 2 < (F₀ + m • G).degree)
    (hnsG' : 2 * (genus k F : ℤ) - 2 < (F₀ + m • G' - goppaEvalDivisor P).degree)
    {B : LinearCode k ι}
    (hdiff : goppaDiffCode P (F₀ + m • G) =
      (B.euclideanDual * goppaEvalCode hP hG ^ (m - 1)).euclideanDual) :
    ((locatorStepSpace P G G' fy.1 m F₀).submoduleOf (riemannRochSpace F₀)).map
        (goppaEvalLinearMap hP hF₀) =
      (goppaEvalCode hP hF₀).powerErrorLocatingKernel B (goppaEvalCode hP hG) m y := by
  ext a
  rw [Submodule.mem_map]
  refine ⟨fun ⟨Γ, hΓ, hΓa⟩ ↦ hΓa ▸
      (mem_locatorStepSpace_iff_mem_powerErrorLocatingKernel_of_goppaDiffCode_eq hF hex hPinj hP
        hF₀ hG hG' hGG' hfy hdeg hnsG hnsG' hdiff Γ).mp hΓ,
    fun ha ↦ ?_⟩
  obtain ⟨Γ, rfl⟩ := mem_goppaEvalCode_iff.mp (Submodule.powerErrorLocatingKernel_le _ _ _ _ _ ha)
  exact ⟨Γ, (mem_locatorStepSpace_iff_mem_powerErrorLocatingKernel_of_goppaDiffCode_eq hF hex
    hPinj hP hF₀ hG hG' hGG' hfy hdeg hnsG hnsG' hdiff Γ).mpr ha, rfl⟩

/-- Direct duality equivalence `ev_P(S_m(F₀)) = K_y^{(m)}` whenever
`B^⊥ * C^(m-1) = C_L(P, F₀ + m • G)`, requiring only `supp(F₀) ∩ P = ∅` and `G ≤ G'`. -/
theorem locatorStepSpace_map_eq_powerErrorLocatingKernel_of_starProduct_eq
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {F₀ G G' : Divisor k F} (hF₀ : ∀ i, F₀.coeff (P i) = 0)
    (hG : ∀ i, G.coeff (P i) = 0) (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G')
    {fy : riemannRochSpace G'} {y : ι → k} (hfy : goppaEvalLinearMap hP hG' fy = y)
    {m : ℕ} {B : LinearCode k ι}
    (hstar : B.euclideanDual * goppaEvalCode hP hG ^ (m - 1) =
      goppaEvalCode hP (coeff_add_nsmul_eq_zero hF₀ hG m)) :
    ((locatorStepSpace P G G' fy.1 m F₀).submoduleOf (riemannRochSpace F₀)).map
        (goppaEvalLinearMap hP hF₀) =
      (goppaEvalCode hP hF₀).powerErrorLocatingKernel B (goppaEvalCode hP hG) m y := by
  have hmG' := coeff_nsmul_eq_zero hG' m
  have hFmG := coeff_add_nsmul_eq_zero hF₀ hG m
  have hFmG' := coeff_add_nsmul_eq_zero hF₀ hG' m
  have hpow_mem : fy.1 ^ m ∈ riemannRochSpace (m • G') := by
    simpa [natCast_zsmul] using pow_mem_riemannRochSpace_zsmul fy.2 m
  have heval_pow : goppaEvalLinearMap hP hmG' ⟨fy.1 ^ m, hpow_mem⟩ = y ^ m := by
    rw [← goppaEvalLinearMap_pow hP hG' fy m hmG', hfy]
  ext a
  rw [Submodule.mem_map, Submodule.mem_powerErrorLocatingKernel_iff_mul_pow_mem, hstar]
  constructor
  · rintro ⟨Γ, hΓS, rfl⟩
    obtain ⟨g, hg, h, hh, hgh⟩ := Submodule.mem_sup.mp (mem_locatorStepSpace_iff.mp hΓS).2
    refine ⟨mem_goppaEvalCode_iff.mpr ⟨Γ, rfl⟩, ?_⟩
    have hsub : (⟨Γ.1 * fy.1 ^ m, mul_mem_riemannRochSpace_add Γ.2 hpow_mem⟩ :
          riemannRochSpace (F₀ + m • G')) -
        ⟨g, riemannRochSpace_mono (add_le_add_right (nsmul_le_nsmul_right hGG' m) _) hg⟩ =
        ⟨h, riemannRochSpace_mono (sub_le_self _ (goppaEvalDivisor_nonneg _)) hh⟩ :=
      Subtype.ext (sub_eq_iff_eq_add'.mpr hgh.symm)
    have hdiff0 := (goppaEvalLinearMap_eq_zero_iff hPinj hP hFmG'
      ⟨h, riemannRochSpace_mono (sub_le_self _ (goppaEvalDivisor_nonneg _)) hh⟩).mpr hh
    have hmul_eval :
        goppaEvalLinearMap hP hFmG'
            ⟨Γ.1 * fy.1 ^ m, mul_mem_riemannRochSpace_add Γ.2 hpow_mem⟩ =
          goppaEvalLinearMap hP hF₀ Γ * goppaEvalLinearMap hP hmG' ⟨fy.1 ^ m, hpow_mem⟩ :=
      (goppaEvalLinearMap_mul hP hF₀ hmG' hFmG' Γ ⟨fy.1 ^ m, hpow_mem⟩).symm
    rw [← hsub, map_sub, sub_eq_zero, hmul_eval, heval_pow] at hdiff0
    rw [hdiff0, goppaEvalLinearMap_congr_val hP hFmG' hFmG _ ⟨g, hg⟩ rfl]
    exact mem_goppaEvalCode_iff.mpr ⟨⟨g, hg⟩, rfl⟩
  · rintro ⟨haA, hamul⟩
    obtain ⟨Γ, rfl⟩ := mem_goppaEvalCode_iff.mp haA
    obtain ⟨g, hg⟩ := mem_goppaEvalCode_iff.mp hamul
    have h1 : goppaEvalLinearMap hP hFmG'
        ⟨Γ.1 * fy.1 ^ m, mul_mem_riemannRochSpace_add Γ.2 hpow_mem⟩ =
        goppaEvalLinearMap hP hF₀ Γ * y ^ m := by
      rw [← heval_pow, goppaEvalLinearMap_mul hP hF₀ hmG' hFmG']
    have hdiff_eval :
        goppaEvalLinearMap hP hFmG'
            (⟨Γ.1 * fy.1 ^ m, mul_mem_riemannRochSpace_add Γ.2 hpow_mem⟩ -
              ⟨g.1, riemannRochSpace_mono
                (add_le_add_right (nsmul_le_nsmul_right hGG' m) _) g.2⟩) = 0 := by
      rw [map_sub, sub_eq_zero, h1, goppaEvalLinearMap_congr_val hP hFmG' hFmG _ g rfl, hg]
    have hh := (goppaEvalLinearMap_eq_zero_iff hPinj hP hFmG' _).mp hdiff_eval
    refine ⟨Γ, ?_, rfl⟩
    change Γ.1 ∈ locatorStepSpace P G G' fy.1 m F₀
    rw [mem_locatorStepSpace_iff]
    refine ⟨Γ.2, ?_⟩
    rw [show Γ.1 * fy.1 ^ m = g.1 + (Γ.1 * fy.1 ^ m - g.1) by ring]
    exact Submodule.add_mem_sup g.2 hh

/-- **Remark `rem:S(F)=M`** (`ms.tex:503–507`): for `m = 1`, `ev_P(S₁(F₀)) = K_y^{(1)} = K_y`
over any constant field `k` whenever `supp(F₀) ∩ P = ∅` and `B^⊥ = C_L(P, F₀ + G)`. -/
theorem locatorStepSpace_one_map_eq_errorLocatingKernel {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F}
    (hF₀ : ∀ i, F₀.coeff (P i) = 0) (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G') {fy : riemannRochSpace G'} {y : ι → k}
    (hfy : goppaEvalLinearMap hP hG' fy = y) {B : LinearCode k ι}
    (hB : B.euclideanDual = goppaEvalCode hP (coeff_add_nsmul_eq_zero hF₀ hG 1)) :
    ((locatorStepSpace P G G' fy.1 1 F₀).submoduleOf (riemannRochSpace F₀)).map
        (goppaEvalLinearMap hP hF₀) =
      (goppaEvalCode hP hF₀).errorLocatingKernel B y := by
  have hstar : B.euclideanDual * goppaEvalCode hP hG ^ (1 - 1) =
      goppaEvalCode hP (coeff_add_nsmul_eq_zero hF₀ hG 1) := by
    simp only [Nat.sub_self, pow_zero, Submodule.one_eq_repetitionCode,
      Submodule.mul_repetitionCode, hB]
  rw [← Submodule.powerErrorLocatingKernel_one _ _ (goppaEvalCode hP hG)]
  exact locatorStepSpace_map_eq_powerErrorLocatingKernel_of_starProduct_eq hPinj hP hF₀ hG hG'
    hGG' hfy hstar

/-- **General Theorem `thm:S_m=K_m`** (`ms.tex:598–601, 853–859, 1082–1167`): for any `1 ≤ m`
under Mumford normal generation, `ev_P(S_m(F₀)) = K_y^{(m)}`. -/
theorem locatorStepSpace_map_eq_powerErrorLocatingKernel [Algebra.IsGeometricallyReduced k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F}
    (hF₀ : ∀ i, F₀.coeff (P i) = 0) (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G') {fy : riemannRochSpace G'} {y : ι → k}
    (hfy : goppaEvalLinearMap hP hG' fy = y) {m : ℕ} (hm : 1 ≤ m) {B : LinearCode k ι}
    (hB : B.euclideanDual = goppaEvalCode hP (coeff_add_nsmul_eq_zero hF₀ hG 1))
    (hmum : m = 1 ∨
      (2 * (genus k F : ℤ) ≤ G.degree ∧ 2 * (genus k F : ℤ) + 1 ≤ (F₀ + G).degree) ∨
      (2 * (genus k F : ℤ) + 1 ≤ G.degree ∧ 2 * (genus k F : ℤ) ≤ (F₀ + G).degree)) :
    ((locatorStepSpace P G G' fy.1 m F₀).submoduleOf (riemannRochSpace F₀)).map
        (goppaEvalLinearMap hP hF₀) =
      (goppaEvalCode hP hF₀).powerErrorLocatingKernel B (goppaEvalCode hP hG) m y :=
  locatorStepSpace_map_eq_powerErrorLocatingKernel_of_starProduct_eq hPinj hP hF₀ hG hG' hGG' hfy
    (goppaEvalCode_mul_pow_eq_of_mumford hF hex hP hF₀ hG hB hm hmum)

/-- **Theorem `thm:S_2=M_2`** (`ms.tex:598–601, 1082–1167`): for `m = 2`, `ev_P(S₂(F₀)) = K_y^{(2)}`
under `2g ≤ deg G` and either `1 ≤ deg F₀` or (`0 ≤ deg F₀` and `2g + 1 ≤ deg G`). -/
theorem locatorStepSpace_two_map_eq_powerErrorLocatingKernel [Algebra.IsGeometricallyReduced k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F}
    (hF₀ : ∀ i, F₀.coeff (P i) = 0) (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G') {fy : riemannRochSpace G'} {y : ι → k}
    (hfy : goppaEvalLinearMap hP hG' fy = y) {B : LinearCode k ι}
    (hB : B.euclideanDual = goppaEvalCode hP (coeff_add_nsmul_eq_zero hF₀ hG 1))
    (hGdeg : 2 * (genus k F : ℤ) ≤ G.degree)
    (hF₀deg : 1 ≤ F₀.degree ∨ (0 ≤ F₀.degree ∧ 2 * (genus k F : ℤ) + 1 ≤ G.degree)) :
    ((locatorStepSpace P G G' fy.1 2 F₀).submoduleOf (riemannRochSpace F₀)).map
        (goppaEvalLinearMap hP hF₀) =
      (goppaEvalCode hP hF₀).powerErrorLocatingKernel B (goppaEvalCode hP hG) 2 y := by
  have hmum : 2 = 1 ∨
      (2 * (genus k F : ℤ) ≤ G.degree ∧ 2 * (genus k F : ℤ) + 1 ≤ (F₀ + G).degree) ∨
      (2 * (genus k F : ℤ) + 1 ≤ G.degree ∧ 2 * (genus k F : ℤ) ≤ (F₀ + G).degree) := by
    rcases hF₀deg with h1 | ⟨h0, h2⟩
    · exact Or.inr (Or.inl ⟨hGdeg, by rw [map_add]; omega⟩)
    · exact Or.inr (Or.inr ⟨h2, by rw [map_add]; omega⟩)
  exact locatorStepSpace_map_eq_powerErrorLocatingKernel hF hex hPinj hP hF₀ hG hG' hGG' hfy
    (by decide) hB hmum

/-- Standing-hypothesis specialization of `thm:S_2=M_2` via Appendix B Weil residue duality
(`prop:for_nothing_new`): deriving nonspecialty and Mumford bounds directly from
`(W + D - G').dim = 0`, `1 ≤ t`, `t + g ≤ deg F₀`, `2g ≤ deg G`, and `deg(F₀ + 2G) < n`. -/
theorem locatorStepSpace_two_map_eq_powerErrorLocatingKernel_of_standing
    [Algebra.IsGeometricallyReduced k F] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {W F₀ G G' : Divisor k F}
    (hW : W.IsRiemannRochDivisor (genus k F)) (hF₀ : ∀ i, F₀.coeff (P i) = 0)
    (hG : ∀ i, G.coeff (P i) = 0) (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G')
    (hdimG' : (W + goppaEvalDivisor P - G').dim = 0) {fy : riemannRochSpace G'} {y : ι → k}
    (hfy : goppaEvalLinearMap hP hG' fy = y) {t : ℕ} (ht : 1 ≤ t)
    (hn : 1 ≤ Fintype.card ι) (hF₀deg : (t : ℤ) + (genus k F : ℤ) ≤ F₀.degree)
    (hGdeg : 2 * (genus k F : ℤ) ≤ G.degree)
    (hdeg : (F₀ + 2 • G).degree < Fintype.card ι) {B : LinearCode k ι}
    (hB : B.euclideanDual = goppaEvalCode hP (coeff_add_nsmul_eq_zero hF₀ hG 1)) :
    ((locatorStepSpace P G G' fy.1 2 F₀).submoduleOf (riemannRochSpace F₀)).map
        (goppaEvalLinearMap hP hF₀) =
      (goppaEvalCode hP hF₀).powerErrorLocatingKernel B (goppaEvalCode hP hG) 2 y := by
  obtain ⟨hnsG, hnsG'⟩ := nonspecial_bounds_of_bounds hF hex hPinj hP hW hG' hdimG' ht hn hF₀deg
    (G := G) (m := 2) (by have : (0 : ℤ) ≤ genus k F := Nat.cast_nonneg _; omega)
    (by decide) (Or.inl le_rfl)
  have hmum : 2 = 1 ∨
      (2 * (genus k F : ℤ) ≤ G.degree ∧ 2 * (genus k F : ℤ) + 1 ≤ (F₀ + G).degree) ∨
      (2 * (genus k F : ℤ) + 1 ≤ G.degree ∧ 2 * (genus k F : ℤ) ≤ (F₀ + G).degree) :=
    Or.inr (Or.inl ⟨hGdeg, by rw [map_add]; omega⟩)
  exact locatorStepSpace_map_eq_powerErrorLocatingKernel_of_goppaDiffCode_eq hF hex hPinj hP hF₀
    hG hG' hGG' hfy hdeg hnsG hnsG'
    (goppaDiffCode_add_nsmul_eq hF hex hPinj hP hF₀ hG hB (by decide) hmum)

/-- Canonical `\eqref{def:AB}` realization of `thm:S_2=M_2` (`ms.tex:500, 598–601`): with
`W = (ω)` for a normalized canonical differential `ω` and `B = C_L(P, W + D - G - F₀)`,
`ev_P(S_2(F₀)) = K_y^{(2)}` holds via Appendix B residue duality without an auxiliary `B`. -/
theorem locatorStepSpace_two_map_eq_powerErrorLocatingKernel_of_weilDifferential
    [Algebra.IsGeometricallyReduced k F] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hωmem : ω ∈ weilDifferentialSpace k F) (hω0 : ω ≠ 0)
    (hW : ∀ i, weilDifferentialOrder hF hex hωmem hω0 (P i) = -1)
    (hres : ∀ i, repartitionDualComponent ω (P i) 1 = 1) {F₀ G G' : Divisor k F}
    (hF₀ : ∀ i, F₀.coeff (P i) = 0) (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G')
    (hdimG' : (weilDifferentialDivisor hF hex hωmem hω0 + goppaEvalDivisor P - G').dim = 0)
    {fy : riemannRochSpace G'} {y : ι → k} (hfy : goppaEvalLinearMap hP hG' fy = y) {t : ℕ}
    (ht : 1 ≤ t) (hn : 1 ≤ Fintype.card ι) (hF₀deg : (t : ℤ) + (genus k F : ℤ) ≤ F₀.degree)
    (hGdeg : 2 * (genus k F : ℤ) ≤ G.degree) (hdeg : (F₀ + 2 • G).degree < Fintype.card ι) :
    let hWDGF := coeff_weilDifferentialDivisor_add_sub_sub_eq_zero hF hex hPinj hωmem hω0 hW hG hF₀
    ((locatorStepSpace P G G' fy.1 2 F₀).submoduleOf (riemannRochSpace F₀)).map
        (goppaEvalLinearMap hP hF₀) =
      (goppaEvalCode hP hF₀).powerErrorLocatingKernel (goppaEvalCode hP hWDGF)
        (goppaEvalCode hP hG) 2 y := by
  have hWrr := isRiemannRochDivisor_weilDifferentialDivisor hF hex hωmem hω0
  have hB := euclideanDual_goppaEvalCode_weilDiff_sub_sub hF hex hPinj hP hωmem hω0 hW hres hF₀ hG
  exact locatorStepSpace_two_map_eq_powerErrorLocatingKernel_of_standing hF hex hPinj hP hWrr hF₀
    hG hG' hGG' hdimG' hfy ht hn hF₀deg hGdeg hdeg hB

/-- **Remark `rem:S(F)=M` (inclusion, `ms.tex:503–505`)**: whenever `supp(F₀) ∩ P = ∅`,
`G ≤ G'`, `ev_P(fy) = y`, and `B^⊥ = C_L(P, F₀ + G)`, we have `ev_P(S₁(F₀)) ≤ K_y`. -/
theorem locatorStepSpace_one_map_le_errorLocatingKernel {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F}
    (hF₀ : ∀ i, F₀.coeff (P i) = 0) (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G') {fy : riemannRochSpace G'} {y : ι → k}
    (hfy : goppaEvalLinearMap hP hG' fy = y) {B : LinearCode k ι}
    (hB : B.euclideanDual = goppaEvalCode hP (coeff_add_nsmul_eq_zero hF₀ hG 1)) :
    ((locatorStepSpace P G G' fy.1 1 F₀).submoduleOf (riemannRochSpace F₀)).map
        (goppaEvalLinearMap hP hF₀) ≤
      (goppaEvalCode hP hF₀).errorLocatingKernel B y := by
  exact (locatorStepSpace_one_map_eq_errorLocatingKernel hPinj hP hF₀ hG hG' hGG' hfy hB).le

/-- Canonical `\eqref{def:AB}` realization of **Remark `rem:S(F)=M`** (`ms.tex:500, 503–507`):
with `W = (ω)` for a normalized canonical differential `ω` and `B = C_L(P, W + D - G - F₀)`,
`ev_P(S₁(F₀)) = K_y^{(1)} = K_y` over any constant field `k`. -/
theorem locatorStepSpace_one_map_eq_errorLocatingKernel_of_weilDifferential
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {ω : Module.Dual k ↥(repartitionSpace k F)} (hωmem : ω ∈ weilDifferentialSpace k F)
    (hω0 : ω ≠ 0) (hW : ∀ i, weilDifferentialOrder hF hex hωmem hω0 (P i) = -1)
    (hres : ∀ i, repartitionDualComponent ω (P i) 1 = 1) {F₀ G G' : Divisor k F}
    (hF₀ : ∀ i, F₀.coeff (P i) = 0) (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G') {fy : riemannRochSpace G'} {y : ι → k}
    (hfy : goppaEvalLinearMap hP hG' fy = y) :
    let hWDGF := coeff_weilDifferentialDivisor_add_sub_sub_eq_zero hF hex hPinj hωmem hω0 hW hG hF₀
    ((locatorStepSpace P G G' fy.1 1 F₀).submoduleOf (riemannRochSpace F₀)).map
        (goppaEvalLinearMap hP hF₀) =
      (goppaEvalCode hP hF₀).errorLocatingKernel (goppaEvalCode hP hWDGF) y :=
  locatorStepSpace_one_map_eq_errorLocatingKernel hPinj hP hF₀ hG hG' hGG' hfy
    (euclideanDual_goppaEvalCode_weilDiff_sub_sub hF hex hPinj hP hωmem hω0 hW hres hF₀ hG)

/-- Perfect-field counterpart of `goppaDiffCode_add_nsmul_eq`. -/
theorem goppaDiffCode_add_nsmul_eq_of_perfectField [PerfectField k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {F₀ G : Divisor k F} (hF₀ : ∀ i, F₀.coeff (P i) = 0)
    (hG : ∀ i, G.coeff (P i) = 0) {B : LinearCode k ι}
    (hB : B.euclideanDual = goppaEvalCode hP (coeff_add_nsmul_eq_zero hF₀ hG 1))
    {m : ℕ} (hm : 1 ≤ m)
    (hmum : m = 1 ∨
      (2 * (genus k F : ℤ) ≤ G.degree ∧ 2 * (genus k F : ℤ) + 1 ≤ (F₀ + G).degree) ∨
      (2 * (genus k F : ℤ) + 1 ≤ G.degree ∧ 2 * (genus k F : ℤ) ≤ (F₀ + G).degree)) :
    goppaDiffCode P (F₀ + m • G) =
      (B.euclideanDual * goppaEvalCode hP hG ^ (m - 1)).euclideanDual := by
  have := isGeometricallyReduced_of_perfectField hF
  exact goppaDiffCode_add_nsmul_eq hF hex hPinj hP hF₀ hG hB hm hmum

/-- Perfect-field counterpart of `goppaDiffCode_add_nsmul_eq_of_weilDifferential`. -/
theorem goppaDiffCode_add_nsmul_eq_of_weilDifferential_of_perfectField [PerfectField k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {ω : Module.Dual k ↥(repartitionSpace k F)} (hωmem : ω ∈ weilDifferentialSpace k F)
    (hω0 : ω ≠ 0) (hW : ∀ i, weilDifferentialOrder hF hex hωmem hω0 (P i) = -1)
    (hres : ∀ i, repartitionDualComponent ω (P i) 1 = 1) {F₀ G : Divisor k F}
    (hF₀ : ∀ i, F₀.coeff (P i) = 0) (hG : ∀ i, G.coeff (P i) = 0) {m : ℕ} (hm : 1 ≤ m)
    (hmum : m = 1 ∨
      (2 * (genus k F : ℤ) ≤ G.degree ∧ 2 * (genus k F : ℤ) + 1 ≤ (F₀ + G).degree) ∨
      (2 * (genus k F : ℤ) + 1 ≤ G.degree ∧ 2 * (genus k F : ℤ) ≤ (F₀ + G).degree)) :
    let hWDGF := coeff_weilDifferentialDivisor_add_sub_sub_eq_zero hF hex hPinj hωmem hω0 hW hG hF₀
    goppaDiffCode P (F₀ + m • G) =
      ((goppaEvalCode hP hWDGF).euclideanDual * goppaEvalCode hP hG ^ (m - 1)).euclideanDual := by
  have := isGeometricallyReduced_of_perfectField hF
  exact goppaDiffCode_add_nsmul_eq_of_weilDifferential hF hex hPinj hP hωmem hω0 hW hres hF₀ hG hm
    hmum

/-- Perfect-field counterpart of `locatorStepSpace_map_eq_powerErrorLocatingKernel`. -/
theorem locatorStepSpace_map_eq_powerErrorLocatingKernel_of_perfectField [PerfectField k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F}
    (hF₀ : ∀ i, F₀.coeff (P i) = 0) (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G') {fy : riemannRochSpace G'} {y : ι → k}
    (hfy : goppaEvalLinearMap hP hG' fy = y) {m : ℕ} (hm : 1 ≤ m) {B : LinearCode k ι}
    (hB : B.euclideanDual = goppaEvalCode hP (coeff_add_nsmul_eq_zero hF₀ hG 1))
    (hmum : m = 1 ∨
      (2 * (genus k F : ℤ) ≤ G.degree ∧ 2 * (genus k F : ℤ) + 1 ≤ (F₀ + G).degree) ∨
      (2 * (genus k F : ℤ) + 1 ≤ G.degree ∧ 2 * (genus k F : ℤ) ≤ (F₀ + G).degree)) :
    ((locatorStepSpace P G G' fy.1 m F₀).submoduleOf (riemannRochSpace F₀)).map
        (goppaEvalLinearMap hP hF₀) =
      (goppaEvalCode hP hF₀).powerErrorLocatingKernel B (goppaEvalCode hP hG) m y := by
  have := isGeometricallyReduced_of_perfectField hF
  exact locatorStepSpace_map_eq_powerErrorLocatingKernel hF hex hPinj hP hF₀ hG hG' hGG' hfy hm
    hB hmum

/-- Perfect-field counterpart of `locatorStepSpace_two_map_eq_powerErrorLocatingKernel`. -/
theorem locatorStepSpace_two_map_eq_powerErrorLocatingKernel_of_perfectField [PerfectField k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F}
    (hF₀ : ∀ i, F₀.coeff (P i) = 0) (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G') {fy : riemannRochSpace G'} {y : ι → k}
    (hfy : goppaEvalLinearMap hP hG' fy = y) {B : LinearCode k ι}
    (hB : B.euclideanDual = goppaEvalCode hP (coeff_add_nsmul_eq_zero hF₀ hG 1))
    (hGdeg : 2 * (genus k F : ℤ) ≤ G.degree)
    (hF₀deg : 1 ≤ F₀.degree ∨ (0 ≤ F₀.degree ∧ 2 * (genus k F : ℤ) + 1 ≤ G.degree)) :
    ((locatorStepSpace P G G' fy.1 2 F₀).submoduleOf (riemannRochSpace F₀)).map
        (goppaEvalLinearMap hP hF₀) =
      (goppaEvalCode hP hF₀).powerErrorLocatingKernel B (goppaEvalCode hP hG) 2 y := by
  have := isGeometricallyReduced_of_perfectField hF
  exact locatorStepSpace_two_map_eq_powerErrorLocatingKernel hF hex hPinj hP hF₀ hG hG' hGG' hfy
    hB hGdeg hF₀deg

/-- Perfect-field counterpart of `locatorStepSpace_two_map_eq_powerErrorLocatingKernel_of_standing`.
-/
theorem locatorStepSpace_two_map_eq_powerErrorLocatingKernel_of_standing_of_perfectField
    [PerfectField k] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {W F₀ G G' : Divisor k F} (hW : W.IsRiemannRochDivisor (genus k F))
    (hF₀ : ∀ i, F₀.coeff (P i) = 0) (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G')
    (hdimG' : (W + goppaEvalDivisor P - G').dim = 0) {fy : riemannRochSpace G'} {y : ι → k}
    (hfy : goppaEvalLinearMap hP hG' fy = y) {t : ℕ} (ht : 1 ≤ t)
    (hn : 1 ≤ Fintype.card ι) (hF₀deg : (t : ℤ) + (genus k F : ℤ) ≤ F₀.degree)
    (hGdeg : 2 * (genus k F : ℤ) ≤ G.degree)
    (hdeg : (F₀ + 2 • G).degree < Fintype.card ι) {B : LinearCode k ι}
    (hB : B.euclideanDual = goppaEvalCode hP (coeff_add_nsmul_eq_zero hF₀ hG 1)) :
    ((locatorStepSpace P G G' fy.1 2 F₀).submoduleOf (riemannRochSpace F₀)).map
        (goppaEvalLinearMap hP hF₀) =
      (goppaEvalCode hP hF₀).powerErrorLocatingKernel B (goppaEvalCode hP hG) 2 y := by
  have := isGeometricallyReduced_of_perfectField hF
  exact locatorStepSpace_two_map_eq_powerErrorLocatingKernel_of_standing hF hex hPinj hP hW hF₀ hG
    hG' hGG' hdimG' hfy ht hn hF₀deg hGdeg hdeg hB

/-- Perfect-field counterpart of
`locatorStepSpace_two_map_eq_powerErrorLocatingKernel_of_weilDifferential`. -/
theorem locatorStepSpace_two_map_eq_powerErrorLocatingKernel_of_weilDifferential_of_perfectField
    [PerfectField k] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {ω : Module.Dual k ↥(repartitionSpace k F)} (hωmem : ω ∈ weilDifferentialSpace k F)
    (hω0 : ω ≠ 0) (hW : ∀ i, weilDifferentialOrder hF hex hωmem hω0 (P i) = -1)
    (hres : ∀ i, repartitionDualComponent ω (P i) 1 = 1) {F₀ G G' : Divisor k F}
    (hF₀ : ∀ i, F₀.coeff (P i) = 0) (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G')
    (hdimG' : (weilDifferentialDivisor hF hex hωmem hω0 + goppaEvalDivisor P - G').dim = 0)
    {fy : riemannRochSpace G'} {y : ι → k} (hfy : goppaEvalLinearMap hP hG' fy = y) {t : ℕ}
    (ht : 1 ≤ t) (hn : 1 ≤ Fintype.card ι) (hF₀deg : (t : ℤ) + (genus k F : ℤ) ≤ F₀.degree)
    (hGdeg : 2 * (genus k F : ℤ) ≤ G.degree) (hdeg : (F₀ + 2 • G).degree < Fintype.card ι) :
    let hWDGF := coeff_weilDifferentialDivisor_add_sub_sub_eq_zero hF hex hPinj hωmem hω0 hW hG hF₀
    ((locatorStepSpace P G G' fy.1 2 F₀).submoduleOf (riemannRochSpace F₀)).map
        (goppaEvalLinearMap hP hF₀) =
      (goppaEvalCode hP hF₀).powerErrorLocatingKernel (goppaEvalCode hP hWDGF)
        (goppaEvalCode hP hG) 2 y := by
  have := isGeometricallyReduced_of_perfectField hF
  exact locatorStepSpace_two_map_eq_powerErrorLocatingKernel_of_weilDifferential hF hex hPinj hP
    hωmem hω0 hW hres hF₀ hG hG' hGG' hdimG' hfy ht hn hF₀deg hGdeg hdeg

end ResiduePairingAndEquivalence

end Papers.arxiv_2103_11188
