module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingbo Liu, "g-invariant on unary Hermitian
   lattices over imaginary quadratic fields with class number 2 or 3", arXiv:2111.10825v3,
   https://arxiv.org/abs/2111.10825v3, DOI: https://doi.org/10.1016/j.jalgebra.2022.12.007.
   Original paper copyright (c) 2021 Jingbo Liu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2111_10825.ClassNumberTwoA
public import Papers.arxiv_2111_10825.ClassNumberTwoB
public import Papers.arxiv_2111_10825.ClassNumberThreeA
public import Papers.arxiv_2111_10825.ClassNumberThreeB
public import Papers.arxiv_2111_10825.ClassNumberThreeC

import PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber
import TauCeti.NumberTheory.ClassNumberOne.HeegnerNumbers

/-!
# Main Theorems and Appendices: Global Classification for Class Number 1, 2, and 3

Assembles the complete paper-level results of Jingbo Liu, *g-invariant on unary Hermitian lattices
over imaginary quadratic fields with class number 2 or 3* (`arXiv:2111.10825v3`):

1. **Class-number-1 unary classification (Section 1, lines 133–136)**, proved under standard Lean
   axioms:
   - `Papers.arxiv_2111_10825.classNumberOne_unary_summary`
   - `Papers.arxiv_2111_10825.gInvariantUnary_heegner`
2. **Isometry invariants of unimodular unary lattices** (standard Lean axioms):
   - `Papers.arxiv_2111_10825.IsIsometric.isFreeHermitianLattice_iff`
   - `Papers.arxiv_2111_10825.IsIsometric.scaleIdeal_eq`
   - `Papers.arxiv_2111_10825.eq_one_of_isUnimodular_modelUnaryLattice`
   - `Papers.arxiv_2111_10825.not_isIsometric_modelUnaryLattice_of_classGroup_ne`
3. **Theorem 3.1 and Appendix 1 / Table 1**:
   - `Papers.arxiv_2111_10825.classNumberTwoTable` (explicit 18-row table)
   - `Papers.arxiv_2111_10825.theorem_3_1_explicit`,
     `Papers.arxiv_2111_10825.appendix_1_explicit` (all 18 fields under standard Lean axioms)
   - `Papers.arxiv_2111_10825.theorem_3_1`, `Papers.arxiv_2111_10825.theorem_3_1_gInvariant`,
     `Papers.arxiv_2111_10825.appendix_1` (quantified over all positive squarefree `d` with
     `h(ℚ(√(-d))) = 2`, via `classNumber_imagQuad_eq_two_iff` backed by the single
     registered megatheorem `imagQuad_classNumber_two_and_three_complete`)
4. **Theorem 4.2 and Appendix 2 / Table 2**:
   - `Papers.arxiv_2111_10825.classNumberThreeTable` (explicit 16-row table)
   - `Papers.arxiv_2111_10825.theorem_4_2_explicit`,
     `Papers.arxiv_2111_10825.appendix_2_explicit` (all 16 fields under standard Lean axioms)
   - `Papers.arxiv_2111_10825.theorem_4_2`, `Papers.arxiv_2111_10825.theorem_4_2_gInvariant`,
     `Papers.arxiv_2111_10825.appendix_2` (quantified over all positive squarefree `d` with
     `h(ℚ(√(-d))) = 3`, via `classNumber_imagQuad_eq_three_iff`)
5. **Intended-domain non-vacuity witnesses** (standard Lean axioms):
   - `Papers.arxiv_2111_10825.nonvacuity_classNumberTwo_witness` (`d = 5`)
   - `Papers.arxiv_2111_10825.nonvacuity_classNumberThree_witness` (`d = 907`)

## Source correspondence

- `main.tex`:
  - Section 1 (lines 133–136): `classNumberOne_unary_summary`,
    `gInvariantUnary_heegner`.
  - Section 3, Theorem 3.1 (lines 359–450): `classNumberTwoTable`,
    `theorem_3_1_explicit`, `theorem_3_1`, `theorem_3_1_gInvariant`.
  - Section 4, Theorem 4.2 (lines 1267–1354): `classNumberThreeTable`,
    `theorem_4_2_explicit`, `theorem_4_2`, `theorem_4_2_gInvariant`.
  - Appendix 1, Table 1 (lines 2247–2280): `appendix_1_explicit`, `appendix_1`.
  - Appendix 2, Table 2 (lines 2285–2348): `appendix_2_explicit`, `appendix_2`.

## Formalization notes

None.
-/

public section

open Module Submodule
open PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber
open scoped NumberField nonZeroDivisors Pointwise

namespace Papers.arxiv_2111_10825

/-! ### 1. Isometry Invariants and Class-Number-1 Classification -/

section UnimodularInvariants

/-- Every unary Hermitian lattice has a finite-dimensional (rank-`1`) ambient vector space. -/
instance BundledUnaryLattice.finiteDimensional {d : ℕ} [NeZero d] (Λ : BundledUnaryLattice d) :
    FiniteDimensional (ImagQuadField d) Λ.space :=
  Module.finite_of_finrank_pos (by rw [Λ.finrank_eq_one]; exact Nat.one_pos)

private lemma one_mul_conjIdeal_one' {d : ℕ} [NeZero d] :
    (1 : Ideal (𝓞 (ImagQuadField d))) * conjIdeal 1 =
      Ideal.span {((1 : ℕ) : 𝓞 (ImagQuadField d))} := by
  have hconj1 : conjIdeal (1 : Ideal (𝓞 (ImagQuadField d))) = 1 := by
    ext x
    simp [Ideal.one_eq_top]
  rw [hconj1, mul_one, Nat.cast_one, Ideal.span_singleton_one, Ideal.one_eq_top]

private lemma one_le_minUniversalNormCount' {d : ℕ} [NeZero d] (hsf : Squarefree d) :
    1 ≤ minUniversalNormCount d := by
  have hd_pos : 0 < d := NeZero.pos d
  by_cases hd4 : d % 4 = 3
  · by_cases hd11 : d = 3 ∨ d = 7 ∨ d = 11
    · rw [minUniversalNormCount_eq_two (by tauto)]; decide
    · by_cases hd27 : d ≤ 27
      · rw [minUniversalNormCount_mod_four_eq_three_three hd4 (by omega) hd27]; decide
      · rw [minUniversalNormCount_mod_four_eq_three_four hd4 (by omega)]; decide
  · by_cases hd2 : d = 1 ∨ d = 2
    · rw [minUniversalNormCount_eq_two (by tauto)]; decide
    · have hd4ne : d ≠ 4 := by
        rintro rfl
        have hu : IsUnit (2 : ℕ) := hsf 2 ⟨1, rfl⟩
        exact (by decide : ¬ IsUnit (2 : ℕ)) hu
      by_cases hd7 : d ≤ 7
      · rw [minUniversalNormCount_mod_four_ne_three_three hd4 (by omega) hd7]; decide
      · rw [minUniversalNormCount_mod_four_ne_three_four hd4 (by omega)]; decide

/-- Isometry preserves freeness of full Hermitian lattices. -/
theorem IsIsometric.isFreeHermitianLattice_iff {d : ℕ} [NeZero d]
    {V W : Type*}
    [AddCommGroup V] [Module (ImagQuadField d) V]
    [Module (𝓞 (ImagQuadField d)) V] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) V]
    [AddCommGroup W] [Module (ImagQuadField d) W]
    [Module (𝓞 (ImagQuadField d)) W] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) W]
    {HV : HermitianSpace d V} {L : Submodule (𝓞 (ImagQuadField d)) V}
    {HW : HermitianSpace d W} {K : Submodule (𝓞 (ImagQuadField d)) W}
    (hL : Submodule.IsFullLattice (ImagQuadField d) L)
    (hK : Submodule.IsFullLattice (ImagQuadField d) K)
    (hiso : IsIsometric HV L HW K) :
    IsFreeHermitianLattice L ↔ IsFreeHermitianLattice K := by
  obtain ⟨e⟩ := (isIsometric_iff HV L HW K).mp hiso
  rw [Papers.arxiv_2111_10825.isFreeHermitianLattice_iff L,
    Papers.arxiv_2111_10825.isFreeHermitianLattice_iff K,
    Submodule.isFreeFullLattice_iff, Submodule.isFreeFullLattice_iff]
  exact ⟨fun ⟨_, hfree⟩ ↦ ⟨hK, Module.Free.of_equiv e.toLinearEquiv⟩,
    fun ⟨_, hfree⟩ ↦ ⟨hL, Module.Free.of_equiv e.toLinearEquiv.symm⟩⟩

/-- Isometry preserves the scale ideal `𝔰 L` of finitely generated Hermitian lattices. -/
theorem IsIsometric.scaleIdeal_eq {d : ℕ} [NeZero d]
    {V W : Type*}
    [AddCommGroup V] [Module (ImagQuadField d) V]
    [Module (𝓞 (ImagQuadField d)) V] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) V]
    [AddCommGroup W] [Module (ImagQuadField d) W]
    [Module (𝓞 (ImagQuadField d)) W] [IsScalarTower (𝓞 (ImagQuadField d)) (ImagQuadField d) W]
    {HV : HermitianSpace d V} {L : Submodule (𝓞 (ImagQuadField d)) V}
    {HW : HermitianSpace d W} {K : Submodule (𝓞 (ImagQuadField d)) W}
    (hL : L.FG) (hK : K.FG) (hiso : IsIsometric HV L HW K) :
    scaleIdeal HV L = scaleIdeal HW K := by
  obtain ⟨e⟩ := (isIsometric_iff HV L HW K).mp hiso
  rw [← FractionalIdeal.coeToSubmodule_inj, coe_scaleIdeal_of_fg HV hL,
    coe_scaleIdeal_of_fg HW hK]
  congr 1
  ext x
  constructor
  · rintro ⟨v, hv, w, hw, rfl⟩
    exact ⟨(e.toLinearEquiv ⟨v, hv⟩).1, (e.toLinearEquiv ⟨v, hv⟩).2,
      (e.toLinearEquiv ⟨w, hw⟩).1, (e.toLinearEquiv ⟨w, hw⟩).2,
      (e.map_form ⟨v, hv⟩ ⟨w, hw⟩).symm⟩
  · rintro ⟨v, hv, w, hw, rfl⟩
    exact ⟨(e.symm.toLinearEquiv ⟨v, hv⟩).1, (e.symm.toLinearEquiv ⟨v, hv⟩).2,
      (e.symm.toLinearEquiv ⟨w, hw⟩).1, (e.symm.toLinearEquiv ⟨w, hw⟩).2,
      (e.symm.map_form ⟨v, hv⟩ ⟨w, hw⟩).symm⟩

/-- If `modelUnaryLattice I` on `unarySpace d (r / k)` has scale ideal `1` (in particular, if it
is unimodular), then `r = 1`. -/
theorem eq_one_of_isUnimodular_modelUnaryLattice {d k r : ℕ} [NeZero d]
    {I : Ideal (𝓞 (ImagQuadField d))} (hI : I ≠ ⊥) (hk : 0 < k) (hr : 0 < r)
    (hprod : I * conjIdeal I = Ideal.span {(k : 𝓞 (ImagQuadField d))})
    (hscale : scaleIdeal (unarySpace d ((r : ℚ) / (k : ℚ))) (modelUnaryLattice I) = 1) :
    r = 1 := by
  have hlat := (isPosDefIntegralLattice_modelUnaryLattice hI hk hr hprod).isLattice
  have hmem1 : (1 : ImagQuadField d) ∈
      (scaleIdeal (unarySpace d ((r : ℚ) / (k : ℚ))) (modelUnaryLattice I) :
        Submodule (𝓞 (ImagQuadField d)) (ImagQuadField d)) := by
    rw [hscale, FractionalIdeal.coeToSubmodule_one, Submodule.mem_one]
    exact ⟨1, rfl⟩
  rw [coe_scaleIdeal_of_fg _ hlat.fg] at hmem1
  have hle : Submodule.span (𝓞 (ImagQuadField d))
      {x : ImagQuadField d | ∃ v ∈ modelUnaryLattice I, ∃ w ∈ modelUnaryLattice I,
        (unarySpace d ((r : ℚ) / (k : ℚ))).form v w = x} ≤
      Submodule.span (𝓞 (ImagQuadField d)) {((r : ℚ) : ImagQuadField d)} := by
    rw [Submodule.span_le]
    rintro _ ⟨v, hv, w, hw, rfl⟩
    obtain ⟨a, ha, rfl⟩ := mem_modelUnaryLattice_iff.mp hv
    obtain ⟨b, hb, rfl⟩ := mem_modelUnaryLattice_iff.mp hw
    have hab : a * ringConj d b ∈ I * conjIdeal I :=
      Submodule.mul_mem_mul ha (mem_conjIdeal_iff.mpr (by rwa [ringConj_apply_self]))
    rw [hprod, Ideal.mem_span_singleton] at hab
    obtain ⟨z, hz⟩ := hab
    have hform : (unarySpace d ((r : ℚ) / (k : ℚ))).form (a : ImagQuadField d)
        (b : ImagQuadField d) = z • ((r : ℚ) : ImagQuadField d) := by
      have hkz : (a : ImagQuadField d) * star (b : ImagQuadField d) =
          ((k : ℚ) : ImagQuadField d) * (z : ImagQuadField d) := by
        have hcoe := congr_arg (fun u : 𝓞 (ImagQuadField d) ↦ (u : ImagQuadField d)) hz
        push_cast [coe_ringConj] at hcoe
        simpa using hcoe
      have hkE : ((k : ℚ) : ImagQuadField d) ≠ 0 := by exact_mod_cast hk.ne'
      rw [unarySpace_form_apply, Algebra.smul_def, ← NumberField.RingOfIntegers.coe_eq_algebraMap]
      calc
        (((r : ℚ) / (k : ℚ) : ℚ) : ImagQuadField d) * (a : ImagQuadField d) *
            star (b : ImagQuadField d)
          = (((r : ℚ) : ImagQuadField d) / ((k : ℚ) : ImagQuadField d)) *
              ((a : ImagQuadField d) * star (b : ImagQuadField d)) := by
            push_cast; ring
        _ = (((r : ℚ) : ImagQuadField d) / ((k : ℚ) : ImagQuadField d)) *
              (((k : ℚ) : ImagQuadField d) * (z : ImagQuadField d)) := by
            rw [hkz]
        _ = (z : ImagQuadField d) * ((r : ℚ) : ImagQuadField d) := by
            field_simp [hkE]
    rw [SetLike.mem_coe, hform]
    exact Submodule.smul_mem _ z (Submodule.subset_span (Set.mem_singleton _))
  have h1_in := hle hmem1
  rw [Submodule.mem_span_singleton] at h1_in
  obtain ⟨c, hc⟩ := h1_in
  have hc_eq : (c : ImagQuadField d) = algebraMap ℚ (ImagQuadField d) (r : ℚ)⁻¹ := by
    rw [Algebra.smul_def, ← NumberField.RingOfIntegers.coe_eq_algebraMap] at hc
    rw [map_inv₀, map_natCast]
    exact eq_inv_of_mul_eq_one_left (by simpa using hc)
  have hint_E : IsIntegral ℤ (algebraMap ℚ (ImagQuadField d) (r : ℚ)⁻¹) := by
    rw [← hc_eq]
    exact c.2
  have hint_Q : IsIntegral ℤ ((r : ℚ)⁻¹) := isIntegral_algebraMap_iff.mp hint_E
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_Q
  have hrz : (r : ℤ) * z = 1 := by
    have hq : ((r : ℤ) : ℚ) * (z : ℚ) = 1 := by
      have hz' : (z : ℚ) = (r : ℚ)⁻¹ := hz
      rw [hz', Int.cast_natCast]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hr.ne')
    exact_mod_cast hq
  have hr1 : (r : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right (by omega) hrz
  exact_mod_cast hr1

/-- Distinct ideal classes in `ClassGroup (𝓞 (ℚ(√(-d))))` yield non-isometric model unary
Hermitian lattices, regardless of ambient scalar scaling. -/
theorem not_isIsometric_modelUnaryLattice_of_classGroup_ne {d : ℕ} [NeZero d]
    {I J : Ideal (𝓞 (ImagQuadField d))} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (hne : ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩ ≠
      ClassGroup.mk0 ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ⟩)
    (H₁ H₂ : HermitianSpace d (ImagQuadField d)) :
    ¬ IsIsometric H₁ (modelUnaryLattice I) H₂ (modelUnaryLattice J) := by
  intro hiso
  obtain ⟨e⟩ := (isIsometric_iff H₁ (modelUnaryLattice I) H₂ (modelUnaryLattice J)).mp hiso
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hx_mem : (x : ImagQuadField d) ∈ modelUnaryLattice I :=
    mem_modelUnaryLattice_iff.mpr ⟨x, hxI, rfl⟩
  let xL : modelUnaryLattice I := ⟨(x : ImagQuadField d), hx_mem⟩
  have hxE : (x : ImagQuadField d) ≠ 0 := by
    intro h0
    apply hx0
    exact Subtype.ext h0
  let yL : modelUnaryLattice J := e.toLinearEquiv xL
  have hyE : yL.1 ≠ 0 := by
    intro h0
    have hy0 : yL = 0 := Subtype.ext h0
    have hxL0 : xL = 0 := e.toLinearEquiv.injective (by simpa [yL] using hy0)
    exact hxE (congr_arg Subtype.val hxL0)
  let c : ImagQuadField d := yL.1 / (x : ImagQuadField d)
  have hc0 : c ≠ 0 := div_ne_zero hyE hxE
  have hmap_mul : ∀ z : modelUnaryLattice I, (e.toLinearEquiv z).1 = c * z.1 := by
    intro z
    obtain ⟨a, haI, ha_eq⟩ := mem_modelUnaryLattice_iff.mp z.2
    have hsmul_eq : x • z = a • xL := by
      apply Subtype.ext
      simp only [SetLike.val_smul, Algebra.smul_def,
        ← NumberField.RingOfIntegers.coe_eq_algebraMap, xL, ← ha_eq]
      ring
    have hmap := congr_arg (fun u : modelUnaryLattice J ↦ u.1)
      (congr_arg e.toLinearEquiv hsmul_eq)
    simp only [map_smul, SetLike.val_smul, Algebra.smul_def,
      ← NumberField.RingOfIntegers.coe_eq_algebraMap] at hmap
    change (x : ImagQuadField d) * (e.toLinearEquiv z).1 = (a : ImagQuadField d) * yL.1 at hmap
    rw [ha_eq] at hmap
    have hmul : (x : ImagQuadField d) * (e.toLinearEquiv z).1 =
        (x : ImagQuadField d) * (c * z.1) := by
      rw [hmap]
      simp only [c]
      field_simp [hxE]
    exact mul_left_cancel₀ hxE hmul
  have hfrac_eq :
      (J : FractionalIdeal (𝓞 (ImagQuadField d))⁰ (ImagQuadField d)) =
        FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰ c *
          (I : FractionalIdeal (𝓞 (ImagQuadField d))⁰ (ImagQuadField d)) := by
    rw [FractionalIdeal.eq_spanSingleton_mul]
    refine ⟨fun w hw ↦ ?_, fun u hu ↦ ?_⟩
    · obtain ⟨b, hbJ, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hw
      have hb_mem : (b : ImagQuadField d) ∈ modelUnaryLattice J :=
        mem_modelUnaryLattice_iff.mpr ⟨b, hbJ, rfl⟩
      let z := e.toLinearEquiv.symm ⟨(b : ImagQuadField d), hb_mem⟩
      have hz_eq : (e.toLinearEquiv z).1 = (b : ImagQuadField d) := by simp [z]
      obtain ⟨a, haI, ha_eq⟩ := mem_modelUnaryLattice_iff.mp z.2
      refine ⟨(a : ImagQuadField d), (FractionalIdeal.mem_coeIdeal _).mpr ⟨a, haI, rfl⟩, ?_⟩
      rw [ha_eq, ← hmap_mul z, hz_eq]
    · obtain ⟨a, haI, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hu
      have ha_mem : (a : ImagQuadField d) ∈ modelUnaryLattice I :=
        mem_modelUnaryLattice_iff.mpr ⟨a, haI, rfl⟩
      have heq := hmap_mul ⟨(a : ImagQuadField d), ha_mem⟩
      obtain ⟨b, hbJ, hb_eq⟩ := mem_modelUnaryLattice_iff.mp (e.toLinearEquiv ⟨_, ha_mem⟩).2
      exact (FractionalIdeal.mem_coeIdeal _).mpr ⟨b, hbJ, by simpa [← heq] using hb_eq⟩
  apply hne
  exact (ClassGroup.mk0_eq_mk0_iff_exists_fraction_ring (K := ImagQuadField d)).mpr
    ⟨c, hc0, hfrac_eq.symm⟩

/-- Introduction class-number-1 classification (Section 1, lines 133–136): when `ℚ(√(-d))` has class
number `1`, every positive-definite integral unary Hermitian lattice is free (isometric to
`modelUnaryLattice 1` of some positive integer scale `r₁`), belongs to `𝔖_d(1)`, and
`g_d(1) = minUniversalNormCount d`. -/
theorem classNumberOne_unary_summary {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hcl : NumberField.classNumber (ImagQuadField d) = 1) :
    (∀ Λ : BundledUnaryLattice d,
      ∃ r₁ : ℕ, 0 < r₁ ∧
        IsIsometric Λ.hermitian Λ.lattice
          (unarySpace d (r₁ : ℚ)) (modelUnaryLattice 1)) ∧
    (∀ Λ : BundledUnaryLattice d, IsInUnaryRepSet d Λ) ∧
    gInvariantUnary d = minUniversalNormCount d := by
  have hcard : Fintype.card (ClassGroup (𝓞 (ImagQuadField d))) = 1 := hcl
  have hsub : Subsingleton (ClassGroup (𝓞 (ImagQuadField d))) :=
    Fintype.card_le_one_iff_subsingleton.mp hcard.le
  let 𝔘 : Fin 1 → Ideal (𝓞 (ImagQuadField d)) := ![1]
  let ks : Fin 1 → ℕ := ![1]
  have h𝔘_ne : ∀ j : Fin 1, 𝔘 j ≠ ⊥ := fun j ↦ by fin_cases j; simp [𝔘]
  have hks_pos : ∀ j : Fin 1, 0 < ks j := fun j ↦ by fin_cases j; simp [ks]
  have hprods : ∀ j : Fin 1,
      𝔘 j * conjIdeal (𝔘 j) = Ideal.span {((ks j : ℕ) : 𝓞 (ImagQuadField d))} := fun j ↦ by
    fin_cases j
    simpa [𝔘, ks] using one_mul_conjIdeal_one' (d := d)
  have hcover : ∀ c : ClassGroup (𝓞 (ImagQuadField d)),
      ∃ j : Fin 1,
        ClassGroup.mk0 ⟨𝔘 j, mem_nonZeroDivisors_iff_ne_zero.mpr (h𝔘_ne j)⟩ = c :=
    fun c ↦ ⟨0, Subsingleton.elim _ c⟩
  have hiso_all : ∀ Λ : BundledUnaryLattice d,
      ∃ r₁ : ℕ, 0 < r₁ ∧
        IsIsometric Λ.hermitian Λ.lattice
          (unarySpace d (r₁ : ℚ)) (modelUnaryLattice 1) := by
    intro Λ
    obtain ⟨j, r, hr, hiso⟩ :=
      exists_isIsometric_modelUnaryLattice 𝔘 h𝔘_ne ks hks_pos hprods hcover Λ
    fin_cases j
    exact ⟨r, hr, by simpa [𝔘, ks] using hiso⟩
  have hbound : IsUniformUnaryBound d (minUniversalNormCount d) := by
    refine isUniformUnaryBound_of_finite_classes
      (one_le_minUniversalNormCount' hsf) 𝔘 ks h𝔘_ne hks_pos hprods hcover ?_
    intro j r hr _
    fin_cases j
    simp only [Fin.zero_eta, Matrix.cons_val_zero, Nat.cast_one, div_one, 𝔘, ks]
    have hspan1 : Ideal.span {((1 : ℕ) : 𝓞 (ImagQuadField d)), mkInt hsf 0 0} = 1 := by
      rw [Nat.cast_one, mkInt_zero_zero, Ideal.one_eq_top, Ideal.eq_top_iff_one]
      exact Ideal.subset_span (Set.mem_insert 1 _)
    have h := isRepresentedBy_modelUnaryLattice_of_dvd hsf Nat.one_pos hr (one_dvd r) 0 0
    rwa [Nat.cast_one, div_one, hspan1] at h
  have hall_in : ∀ Λ : BundledUnaryLattice d, IsInUnaryRepSet d Λ := by
    intro Λ
    obtain ⟨r₁, hr₁, hiso⟩ := hiso_all Λ
    rw [isInUnaryRepSet_def]
    refine ⟨minUniversalNormCount d, one_le_minUniversalNormCount' hsf, ?_⟩
    have hspan1 : Ideal.span {((1 : ℕ) : 𝓞 (ImagQuadField d)), mkInt hsf 0 0} = 1 := by
      rw [Nat.cast_one, mkInt_zero_zero, Ideal.one_eq_top, Ideal.eq_top_iff_one]
      exact Ideal.subset_span (Set.mem_insert 1 _)
    have h := isRepresentedBy_modelUnaryLattice_of_dvd hsf Nat.one_pos hr₁ (one_dvd r₁) 0 0
    rw [Nat.cast_one, div_one, hspan1] at h
    exact (hiso.isRepresentedBy_iff_left _ _).mpr h
  exact ⟨hiso_all, hall_in, gInvariantUnary_eq_minUniversalNormCount_of_bound hsf hbound⟩

/-- Exact unary `g`-invariant for all nine Heegner class-number-1 imaginary quadratic fields
(Section 1, lines 133–136), proved under standard Lean axioms: `g_d(1) = 2` for
`d ∈ {1, 2, 3, 7, 11}`, `g_19(1) = 3`, and `g_d(1) = 4` for `d ∈ {43, 67, 163}`. -/
theorem gInvariantUnary_heegner :
    gInvariantUnary 1 = 2 ∧ gInvariantUnary 2 = 2 ∧ gInvariantUnary 3 = 2 ∧
      gInvariantUnary 7 = 2 ∧ gInvariantUnary 11 = 2 ∧ gInvariantUnary 19 = 3 ∧
      gInvariantUnary 43 = 4 ∧ gInvariantUnary 67 = 4 ∧ gInvariantUnary 163 = 4 := by
  have heval : ∀ (d : ℕ) [NeZero d], d ∈ TauCeti.heegnerNumbers →
      gInvariantUnary d = minUniversalNormCount d := fun d _ hd ↦
    (classNumberOne_unary_summary (TauCeti.squarefree_of_mem_heegnerNumbers hd)
      (TauCeti.classNumber_eq_one_of_mem_heegnerNumbers hd)).2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heval 1 (by simp)]; exact minUniversalNormCount_eq_two (by omega)
  · rw [heval 2 (by simp)]; exact minUniversalNormCount_eq_two (by omega)
  · rw [heval 3 (by simp)]; exact minUniversalNormCount_eq_two (by omega)
  · rw [heval 7 (by simp)]; exact minUniversalNormCount_eq_two (by omega)
  · rw [heval 11 (by simp)]; exact minUniversalNormCount_eq_two (by omega)
  · rw [heval 19 (by simp)]
    exact minUniversalNormCount_mod_four_eq_three_three (by decide) (by omega) (by omega)
  · rw [heval 43 (by simp)]
    exact minUniversalNormCount_mod_four_eq_three_four (by decide) (by omega)
  · rw [heval 67 (by simp)]
    exact minUniversalNormCount_mod_four_eq_three_four (by decide) (by omega)
  · rw [heval 163 (by simp)]
    exact minUniversalNormCount_mod_four_eq_three_four (by decide) (by omega)

private lemma unimodular_classNumberTwo_unique {d k : ℕ} [NeZero d]
    (hcl : NumberField.classNumber (ImagQuadField d) = 2) (hk : 0 < k)
    {I₂ : Ideal (𝓞 (ImagQuadField d))} (hI₂_ne : I₂ ≠ ⊥)
    (hprod₂ : I₂ * conjIdeal I₂ = Ideal.span {(k : 𝓞 (ImagQuadField d))})
    (hnp₂ : ¬ I₂.IsPrincipal) :
    IsUnimodular (unarySpace d (1 / (k : ℚ))) (modelUnaryLattice I₂) ∧
      ¬ IsFreeHermitianLattice (modelUnaryLattice I₂) ∧
      ∀ Λ : BundledUnaryLattice d,
        IsUnimodular Λ.hermitian Λ.lattice → ¬ IsFreeHermitianLattice Λ.lattice →
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace d (1 / (k : ℚ))) (modelUnaryLattice I₂) := by
  refine ⟨isUnimodular_modelUnaryLattice_one hI₂_ne hk hprod₂,
    fun hf ↦ hnp₂ ((isFreeHermitianLattice_modelUnaryLattice_iff hI₂_ne).mp hf), ?_⟩
  intro Λ huni hnfree
  let 𝔘 : Fin 2 → Ideal (𝓞 (ImagQuadField d)) := ![1, I₂]
  let ks : Fin 2 → ℕ := ![1, k]
  have h𝔘_ne : ∀ j : Fin 2, 𝔘 j ≠ ⊥ := fun j ↦ by fin_cases j <;> simp [𝔘, hI₂_ne]
  have hks_pos : ∀ j : Fin 2, 0 < ks j := fun j ↦ by fin_cases j <;> simp [ks, hk]
  have hprods : ∀ j : Fin 2,
      𝔘 j * conjIdeal (𝔘 j) = Ideal.span {((ks j : ℕ) : 𝓞 (ImagQuadField d))} := fun j ↦ by
    fin_cases j
    · simpa [𝔘, ks] using one_mul_conjIdeal_one' (d := d)
    · simpa [𝔘, ks] using hprod₂
  have hcover := classGroup_cover_of_classNumber_eq_two hcl hI₂_ne hnp₂
  obtain ⟨j, r, hr, hiso⟩ :=
    exists_isIsometric_modelUnaryLattice 𝔘 h𝔘_ne ks hks_pos hprods hcover Λ
  have hlat_m := (isPosDefIntegralLattice_modelUnaryLattice (h𝔘_ne j) (hks_pos j) hr
    (hprods j)).isLattice
  fin_cases j
  · exfalso
    have hfree1 : IsFreeHermitianLattice (modelUnaryLattice (1 : Ideal (𝓞 (ImagQuadField d)))) :=
      (isFreeHermitianLattice_modelUnaryLattice_iff (by simp)).mpr ⟨1, by simp⟩
    exact hnfree ((hiso.isFreeHermitianLattice_iff Λ.isPosDefIntegral.isLattice hlat_m).mpr
      (by simpa [𝔘] using hfree1))
  · have hiso₂ : IsIsometric Λ.hermitian Λ.lattice
        (unarySpace d ((r : ℚ) / (k : ℚ))) (modelUnaryLattice I₂) := by
      simpa [𝔘, ks] using hiso
    have hscale : scaleIdeal (unarySpace d ((r : ℚ) / (k : ℚ))) (modelUnaryLattice I₂) = 1 := by
      rw [← hiso₂.scaleIdeal_eq Λ.isPosDefIntegral.isLattice.fg
        (by simpa [𝔘] using hlat_m.fg)]
      exact ((isUnimodular_iff _ _).mp huni).1
    have hr1 : r = 1 := eq_one_of_isUnimodular_modelUnaryLattice hI₂_ne hk hr hprod₂ hscale
    subst hr1
    simpa using hiso₂

private lemma unimodular_classNumberThree_pair {d k : ℕ} [NeZero d] (hsf : Squarefree d)
    (hd4 : d % 4 = 3) (hcl : NumberField.classNumber (ImagQuadField d) = 3) (hk : 0 < k)
    {s : ℤ} {I₂ I₃ : Ideal (𝓞 (ImagQuadField d))}
    (hI₂_eq : I₂ = Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d)), mkInt hsf s 1})
    (hI₃_eq : I₃ = Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d)), mkInt hsf (-(s + 1)) 1})
    (hI₂_ne : I₂ ≠ ⊥)
    (hprod₂ : I₂ * conjIdeal I₂ = Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d))})
    (hnp₂ : ¬ I₂.IsPrincipal)
    (hI₃_ne : I₃ ≠ ⊥)
    (hprod₃ : I₃ * conjIdeal I₃ = Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d))}) :
    IsUnimodular (unarySpace d (1 / (k : ℚ))) (modelUnaryLattice I₂) ∧
      ¬ IsFreeHermitianLattice (modelUnaryLattice I₂) ∧
      IsUnimodular (unarySpace d (1 / (k : ℚ))) (modelUnaryLattice I₃) ∧
      ¬ IsFreeHermitianLattice (modelUnaryLattice I₃) ∧
      ¬ IsIsometric (unarySpace d (1 / (k : ℚ))) (modelUnaryLattice I₂)
          (unarySpace d (1 / (k : ℚ))) (modelUnaryLattice I₃) ∧
      ∀ Λ : BundledUnaryLattice d,
        IsUnimodular Λ.hermitian Λ.lattice → ¬ IsFreeHermitianLattice Λ.lattice →
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace d (1 / (k : ℚ))) (modelUnaryLattice I₂) ∨
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace d (1 / (k : ℚ))) (modelUnaryLattice I₃) := by
  have hI₃_conj : I₃ = conjIdeal I₂ := by
    rw [hI₃_eq, hI₂_eq, conjIdeal_span_pair_eq_three hsf hd4 s]
  let c₂ : ClassGroup (𝓞 (ImagQuadField d)) :=
    ClassGroup.mk0 ⟨I₂, mem_nonZeroDivisors_iff_ne_zero.mpr hI₂_ne⟩
  let c₃ : ClassGroup (𝓞 (ImagQuadField d)) :=
    ClassGroup.mk0 ⟨I₃, mem_nonZeroDivisors_iff_ne_zero.mpr hI₃_ne⟩
  have hc₂_ne : c₂ ≠ 1 := fun h1 ↦
    hnp₂ ((ClassGroup.mk0_eq_one_iff (mem_nonZeroDivisors_iff_ne_zero.mpr hI₂_ne)).mp h1)
  have hc_mul : c₂ * c₃ = 1 := by
    rw [← map_mul, ClassGroup.mk0_eq_one_iff]
    change (I₂ * I₃ : Ideal (𝓞 (ImagQuadField d))).IsPrincipal
    refine ⟨(k : 𝓞 (ImagQuadField d)), ?_⟩
    rw [hI₃_conj, hprod₂, Ideal.submodule_span_eq]
  have hc₃_eq_inv : c₃ = c₂⁻¹ := eq_inv_of_mul_eq_one_right hc_mul
  have hc₃_ne : c₃ ≠ 1 := by rw [hc₃_eq_inv]; simp [hc₂_ne]
  have hnp₃ : ¬ I₃.IsPrincipal := fun hp ↦
    hc₃_ne ((ClassGroup.mk0_eq_one_iff (mem_nonZeroDivisors_iff_ne_zero.mpr hI₃_ne)).mpr hp)
  have hc₂_ne_c₃ : c₂ ≠ c₃ := by
    intro heq
    have hpow2 : c₂ ^ 2 = 1 := by
      rw [sq]
      conv_lhs => rhs; rw [heq]
      exact hc_mul
    have hpow3 : c₂ ^ 3 = 1 := by
      have hcard : Fintype.card (ClassGroup (𝓞 (ImagQuadField d))) = 3 := hcl
      have h := pow_card_eq_one (x := c₂)
      rwa [hcard] at h
    exact hc₂_ne (by calc c₂ = c₂ ^ 3 * (c₂ ^ 2)⁻¹ := by group
      _ = 1 := by rw [hpow3, hpow2]; simp)
  refine ⟨isUnimodular_modelUnaryLattice_one hI₂_ne hk hprod₂,
    fun hf ↦ hnp₂ ((isFreeHermitianLattice_modelUnaryLattice_iff hI₂_ne).mp hf),
    isUnimodular_modelUnaryLattice_one hI₃_ne hk hprod₃,
    fun hf ↦ hnp₃ ((isFreeHermitianLattice_modelUnaryLattice_iff hI₃_ne).mp hf),
    not_isIsometric_modelUnaryLattice_of_classGroup_ne hI₂_ne hI₃_ne hc₂_ne_c₃ _ _, ?_⟩
  intro Λ huni hnfree
  let 𝔘 : Fin 3 → Ideal (𝓞 (ImagQuadField d)) := ![1, I₂, I₃]
  let ks : Fin 3 → ℕ := ![1, k, k]
  have h𝔘_ne : ∀ j : Fin 3, 𝔘 j ≠ ⊥ := fun j ↦ by fin_cases j <;> simp [𝔘, hI₂_ne, hI₃_ne]
  have hks_pos : ∀ j : Fin 3, 0 < ks j := fun j ↦ by fin_cases j <;> simp [ks, hk]
  have hprods : ∀ j : Fin 3,
      𝔘 j * conjIdeal (𝔘 j) = Ideal.span {((ks j : ℕ) : 𝓞 (ImagQuadField d))} := fun j ↦ by
    fin_cases j
    · simpa [𝔘, ks] using one_mul_conjIdeal_one' (d := d)
    · simpa [𝔘, ks] using hprod₂
    · simpa [𝔘, ks] using hprod₃
  have hcover : ∀ c : ClassGroup (𝓞 (ImagQuadField d)),
      ∃ j : Fin 3,
        ClassGroup.mk0 ⟨𝔘 j, mem_nonZeroDivisors_iff_ne_zero.mpr (h𝔘_ne j)⟩ = c := by
    intro c
    obtain ⟨j, hj⟩ := classGroup_cover_of_classNumber_eq_three hcl hI₂_ne hnp₂ hk hprod₂ c
    refine ⟨j, ?_⟩
    convert hj using 2
    apply Subtype.ext
    fin_cases j <;> simp [𝔘, hI₃_conj]
  obtain ⟨j, r, hr, hiso⟩ :=
    exists_isIsometric_modelUnaryLattice 𝔘 h𝔘_ne ks hks_pos hprods hcover Λ
  have hlat_m := (isPosDefIntegralLattice_modelUnaryLattice (h𝔘_ne j) (hks_pos j) hr
    (hprods j)).isLattice
  fin_cases j
  · exfalso
    have hfree1 : IsFreeHermitianLattice (modelUnaryLattice (1 : Ideal (𝓞 (ImagQuadField d)))) :=
      (isFreeHermitianLattice_modelUnaryLattice_iff (by simp)).mpr ⟨1, by simp⟩
    exact hnfree ((hiso.isFreeHermitianLattice_iff Λ.isPosDefIntegral.isLattice hlat_m).mpr
      (by simpa [𝔘] using hfree1))
  · left
    have hiso₂ : IsIsometric Λ.hermitian Λ.lattice
        (unarySpace d ((r : ℚ) / (k : ℚ))) (modelUnaryLattice I₂) := by
      simpa [𝔘, ks] using hiso
    have hscale : scaleIdeal (unarySpace d ((r : ℚ) / (k : ℚ))) (modelUnaryLattice I₂) = 1 := by
      rw [← hiso₂.scaleIdeal_eq Λ.isPosDefIntegral.isLattice.fg
        (by simpa [𝔘] using hlat_m.fg)]
      exact ((isUnimodular_iff _ _).mp huni).1
    have hr1 : r = 1 := eq_one_of_isUnimodular_modelUnaryLattice hI₂_ne hk hr hprod₂ hscale
    subst hr1
    simpa using hiso₂
  · right
    have hiso₃ : IsIsometric Λ.hermitian Λ.lattice
        (unarySpace d ((r : ℚ) / (k : ℚ))) (modelUnaryLattice I₃) := by
      simpa [𝔘, ks] using hiso
    have hscale : scaleIdeal (unarySpace d ((r : ℚ) / (k : ℚ))) (modelUnaryLattice I₃) = 1 := by
      rw [← hiso₃.scaleIdeal_eq Λ.isPosDefIntegral.isLattice.fg
        (by simpa [𝔘] using hlat_m.fg)]
      exact ((isUnimodular_iff _ _).mp huni).1
    have hr1 : r = 1 := eq_one_of_isUnimodular_modelUnaryLattice hI₃_ne hk hr hprod₃ hscale
    subst hr1
    simpa using hiso₃

end UnimodularInvariants

/-! ### 2. Theorem 3.1 and Appendix 1 / Table 1 -/

section ClassNumberTwoMain

/-- The complete 18-row classification table `(d, k, s, minR, excl, g)` from Theorem 3.1 and
Appendix 1 (Table 1) of `arXiv:2111.10825v3`, where `𝔘₂ = (k, s + ω_d)`. -/
@[expose] def classNumberTwoTable : List (ℕ × ℕ × ℤ × ℕ × List ℕ × ℕ) :=
  [(5, 2, 1, 2, excl_5, 3),
   (6, 2, 0, 2, excl_6, 3),
   (10, 2, 0, 2, excl_10, 4),
   (13, 2, 1, 2, excl_13, 4),
   (15, 2, 1, 2, excl_15, 3),
   (22, 2, 0, 2, excl_22, 4),
   (35, 5, 2, 3, excl_35, 4),
   (37, 2, 1, 2, excl_37, 4),
   (51, 5, 1, 3, excl_51, 4),
   (58, 2, 0, 2, excl_58, 4),
   (91, 7, 3, 5, excl_91, 4),
   (115, 5, -3, 5, excl_115, 4),
   (123, 3, 1, 3, excl_123, 4),
   (187, 7, -2, 7, excl_187, 4),
   (235, 5, 2, 5, excl_235, 4),
   (267, 3, 1, 3, excl_267, 4),
   (403, 11, 6, 11, excl_403, 4),
   (427, 7, 3, 7, excl_427, 4)]

/-- Definitional unfolding of `classNumberTwoTable`. -/
theorem classNumberTwoTable_def :
    classNumberTwoTable =
      [(5, 2, 1, 2, excl_5, 3), (6, 2, 0, 2, excl_6, 3), (10, 2, 0, 2, excl_10, 4),
       (13, 2, 1, 2, excl_13, 4), (15, 2, 1, 2, excl_15, 3), (22, 2, 0, 2, excl_22, 4),
       (35, 5, 2, 3, excl_35, 4), (37, 2, 1, 2, excl_37, 4), (51, 5, 1, 3, excl_51, 4),
       (58, 2, 0, 2, excl_58, 4), (91, 7, 3, 5, excl_91, 4), (115, 5, -3, 5, excl_115, 4),
       (123, 3, 1, 3, excl_123, 4), (187, 7, -2, 7, excl_187, 4), (235, 5, 2, 5, excl_235, 4),
       (267, 3, 1, 3, excl_267, 4), (403, 11, 6, 11, excl_403, 4), (427, 7, 3, 7, excl_427, 4)] :=
  rfl

/-- `classNumberTwoTable` has length `18` and distinct radicand entries covering all `18` class
number two imaginary quadratic fields. -/
theorem classNumberTwoTable_length_and_nodup :
    classNumberTwoTable.length = 18 ∧ (classNumberTwoTable.map Prod.fst).Nodup := by
  decide

/-- A positive-definite integral unary Hermitian lattice `Λ` over `𝓞(ℚ(√(-d)))` lies in the
isometry family `{L_I^r : r ≥ minR, r ∉ excl}` with ambient scale `r / k`. -/
def IsModelUnaryClass (d k minR : ℕ) [NeZero d] (excl : List ℕ)
    (I : Ideal (𝓞 (ImagQuadField d))) (Λ : BundledUnaryLattice d) : Prop :=
  ∃ r : ℕ, 0 < r ∧ minR ≤ r ∧ r ∉ excl ∧
    IsIsometric Λ.hermitian Λ.lattice
      (unarySpace d ((r : ℚ) / (k : ℚ))) (modelUnaryLattice I)

/-- Unfolding characterization of `IsModelUnaryClass`. -/
@[simp, grind =]
theorem isModelUnaryClass_iff {d k minR : ℕ} [NeZero d] {excl : List ℕ}
    {I : Ideal (𝓞 (ImagQuadField d))} {Λ : BundledUnaryLattice d} :
    IsModelUnaryClass d k minR excl I Λ ↔
      ∃ r : ℕ, 0 < r ∧ minR ≤ r ∧ r ∉ excl ∧
        IsIsometric Λ.hermitian Λ.lattice
          (unarySpace d ((r : ℚ) / (k : ℚ))) (modelUnaryLattice I) :=
  Iff.rfl

private abbrev ClassTwoRepChar (d k minR : ℕ) [NeZero d] (excl : List ℕ)
    (I₂ : Ideal (𝓞 (ImagQuadField d))) : Prop :=
  ∀ Λ : BundledUnaryLattice d,
    IsInUnaryRepSet d Λ ↔
      (∃ r₁ : ℕ, 0 < r₁ ∧
        IsIsometric Λ.hermitian Λ.lattice (unarySpace d (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
      IsModelUnaryClass d k minR excl I₂ Λ

private lemma classNumberTwo_row_data {d k minR g : ℕ} [NeZero d] (hsf : Squarefree d)
    {s : ℤ} {excl : List ℕ} {I₂ : Ideal (𝓞 (ImagQuadField d))}
    (hmem : (d, k, s, minR, excl, g) ∈ classNumberTwoTable)
    (hdef : I₂ = Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d)), mkInt hsf s 1})
    (hspec : I₂ ≠ ⊥ ∧
      I₂ * conjIdeal I₂ = Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d))} ∧ ¬ I₂.IsPrincipal)
    (hsum : ClassTwoRepChar d k minR excl I₂ ∧ gInvariantUnary d = g) :
    ∃ (k' minR' g' : ℕ) (s' : ℤ) (excl' : List ℕ),
      (d, k', s', minR', excl', g') ∈ classNumberTwoTable ∧
      let I₂' : Ideal (𝓞 (ImagQuadField d)) :=
        Ideal.span {((k' : ℕ) : 𝓞 (ImagQuadField d)), mkInt hsf s' 1}
      I₂' ≠ ⊥ ∧
      I₂' * conjIdeal I₂' = Ideal.span {((k' : ℕ) : 𝓞 (ImagQuadField d))} ∧
      ¬ I₂'.IsPrincipal ∧
      ClassTwoRepChar d k' minR' excl' I₂' ∧
      gInvariantUnary d = g' := by
  refine ⟨k, minR, g, s, excl, hmem, ?_⟩
  simpa only [← hdef] using ⟨hspec.1, hspec.2.1, hspec.2.2, hsum.1, hsum.2⟩

private lemma classNumberTwo_mem_summary {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hd : d ∈ classNumberTwoRadicands) :
    ∃ (k minR g : ℕ) (s : ℤ) (excl : List ℕ),
      (d, k, s, minR, excl, g) ∈ classNumberTwoTable ∧
      let I₂ : Ideal (𝓞 (ImagQuadField d)) :=
        Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d)), mkInt hsf s 1}
      I₂ ≠ ⊥ ∧
      I₂ * conjIdeal I₂ = Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d))} ∧
      ¬ I₂.IsPrincipal ∧
      ClassTwoRepChar d k minR excl I₂ ∧
      gInvariantUnary d = g := by
  rw [mem_classNumberTwoRadicands] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
  · exact classNumberTwo_row_data hsf (by simp [classNumberTwoTable]) (idealTwo_5_def hsf)
      idealTwo_5_spec case_5_summary.2
  · exact classNumberTwo_row_data hsf (by simp [classNumberTwoTable]) (idealTwo_6_def hsf)
      idealTwo_6_spec case_6_summary.2
  · exact classNumberTwo_row_data hsf (by simp [classNumberTwoTable]) (idealTwo_10_def hsf)
      idealTwo_10_spec case_10_summary.2
  · exact classNumberTwo_row_data hsf (by simp [classNumberTwoTable]) (idealTwo_13_def hsf)
      idealTwo_13_spec case_13_summary.2
  · exact classNumberTwo_row_data hsf (by simp [classNumberTwoTable]) (idealTwo_15_def hsf)
      idealTwo_15_spec case_15_summary.2
  · exact classNumberTwo_row_data hsf (by simp [classNumberTwoTable]) (idealTwo_22_def hsf)
      idealTwo_22_spec case_22_summary.2
  · exact classNumberTwo_row_data hsf (by simp [classNumberTwoTable]) (idealTwo_35_def hsf)
      idealTwo_35_spec case_35_summary.2
  · exact classNumberTwo_row_data hsf (by simp [classNumberTwoTable]) (idealTwo_37_def hsf)
      idealTwo_37_spec case_37_summary.2
  · exact classNumberTwo_row_data hsf (by simp [classNumberTwoTable]) (idealTwo_51_def hsf)
      idealTwo_51_spec case_51_summary.2
  · exact classNumberTwo_row_data hsf (by simp [classNumberTwoTable]) (idealTwo_58_def hsf)
      idealTwo_58_spec case_58_summary.2
  · exact classNumberTwo_row_data hsf (by simp [classNumberTwoTable]) (idealTwo_91_def hsf)
      idealTwo_91_spec case_91_summary.2
  · exact classNumberTwo_row_data hsf (by simp [classNumberTwoTable]) (idealTwo_115_def hsf)
      idealTwo_115_spec case_115_summary.2
  · exact classNumberTwo_row_data hsf (by simp [classNumberTwoTable]) (idealTwo_123_def hsf)
      idealTwo_123_spec case_123_summary.2
  · exact classNumberTwo_row_data hsf (by simp [classNumberTwoTable]) (idealTwo_187_def hsf)
      idealTwo_187_spec case_187_summary.2
  · exact classNumberTwo_row_data hsf (by simp [classNumberTwoTable]) (idealTwo_235_def hsf)
      idealTwo_235_spec case_235_summary.2
  · exact classNumberTwo_row_data hsf (by simp [classNumberTwoTable]) (idealTwo_267_def hsf)
      idealTwo_267_spec case_267_summary.2
  · exact classNumberTwo_row_data hsf (by simp [classNumberTwoTable]) (idealTwo_403_def hsf)
      idealTwo_403_spec case_403_summary.2
  · exact classNumberTwo_row_data hsf (by simp [classNumberTwoTable]) (idealTwo_427_def hsf)
      idealTwo_427_spec case_427_summary.2

private lemma classNumberTwoTable_mem_radicand_and_k_pos {d k minR g : ℕ} {s : ℤ}
    {excl : List ℕ} (hrow : (d, k, s, minR, excl, g) ∈ classNumberTwoTable) :
    d ∈ classNumberTwoRadicands ∧ 0 < k := by
  have h1 : d ∈ classNumberTwoTable.map Prod.fst :=
    List.mem_map.mpr ⟨(d, k, s, minR, excl, g), hrow, rfl⟩
  have h2 : k ∈ classNumberTwoTable.map (fun r ↦ r.2.1) :=
    List.mem_map.mpr ⟨(d, k, s, minR, excl, g), hrow, rfl⟩
  constructor
  · have hall : ∀ x ∈ classNumberTwoTable.map Prod.fst,
        x ∈ classNumberTwoRadicands := by
      intro x hx
      simp only [classNumberTwoTable, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact hall d h1
  · have hallk : ∀ x ∈ classNumberTwoTable.map (fun r ↦ r.2.1), 0 < x := by decide
    exact hallk k h2

private lemma eq_of_mem_of_map_fst_nodup {α β : Type*} {l : List (α × β)}
    (hnd : (l.map Prod.fst).Nodup) {x y : α × β} (hx : x ∈ l) (hy : y ∈ l) (h1 : x.1 = y.1) :
    x = y := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact (hnd.1 (List.mem_map.mpr ⟨y, hy', h1.symm⟩)).elim
    · exact (hnd.1 (List.mem_map.mpr ⟨x, hx', h1⟩)).elim
    · exact ih hnd.2 hx' hy'

/-- Explicit verification of all 18 rows of Theorem 3.1 and Appendix 1
(`Table 1`) of `arXiv:2111.10825v3`, proved strictly under standard Lean axioms. -/
theorem theorem_3_1_explicit {d k minR g : ℕ} [NeZero d] {s : ℤ} {excl : List ℕ}
    (hrow : (d, k, s, minR, excl, g) ∈ classNumberTwoTable) :
    ∃ hsf : Squarefree d,
      0 < k ∧
      NumberField.classNumber (ImagQuadField d) = 2 ∧
      let I₂ : Ideal (𝓞 (ImagQuadField d)) :=
        Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d)), mkInt hsf s 1}
      I₂ ≠ ⊥ ∧
      I₂ * conjIdeal I₂ = Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d))} ∧
      ¬ I₂.IsPrincipal ∧
      (∀ Λ : BundledUnaryLattice d,
        IsInUnaryRepSet d Λ ↔
          (∃ r₁ : ℕ, 0 < r₁ ∧
            IsIsometric Λ.hermitian Λ.lattice (unarySpace d (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
          IsModelUnaryClass d k minR excl I₂ Λ) ∧
      gInvariantUnary d = g := by
  obtain ⟨hd_mem, hk_pos⟩ := classNumberTwoTable_mem_radicand_and_k_pos hrow
  have hsf : Squarefree d := squarefree_of_mem_classNumberTwoRadicands hd_mem
  have hcl : NumberField.classNumber (ImagQuadField d) = 2 :=
    classNumber_eq_two_of_mem_classNumberTwoRadicands hd_mem
  obtain ⟨k', minR', g', s', excl', hmem', hdata⟩ := classNumberTwo_mem_summary hsf hd_mem
  have heq_row : (d, k, s, minR, excl, g) = (d, k', s', minR', excl', g') :=
    eq_of_mem_of_map_fst_nodup classNumberTwoTable_length_and_nodup.2 hrow hmem' rfl
  rcases Prod.mk.inj heq_row with ⟨_, heq2⟩
  rcases Prod.mk.inj heq2 with ⟨rfl, heq3⟩
  rcases Prod.mk.inj heq3 with ⟨rfl, heq4⟩
  rcases Prod.mk.inj heq4 with ⟨rfl, heq5⟩
  rcases Prod.mk.inj heq5 with ⟨rfl, rfl⟩
  exact ⟨hsf, hk_pos, hcl, hdata⟩

/-- Explicit verification of Appendix 1 (Table 1) of `arXiv:2111.10825v3` under standard Lean
axioms: for every row in `classNumberTwoTable`, `L₂ = 𝔘₂ v₂` with `h(v₂) = 1 / k` is unimodular,
non-free, and represents the unique isometry class of non-free unary unimodular Hermitian lattices
over `ℚ(√(-d))`. -/
theorem appendix_1_explicit {d k minR g : ℕ} [NeZero d] {s : ℤ} {excl : List ℕ}
    (hrow : (d, k, s, minR, excl, g) ∈ classNumberTwoTable) :
    ∃ hsf : Squarefree d,
      0 < k ∧
      NumberField.classNumber (ImagQuadField d) = 2 ∧
      let I₂ : Ideal (𝓞 (ImagQuadField d)) :=
        Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d)), mkInt hsf s 1}
      IsUnimodular (unarySpace d (1 / (k : ℚ))) (modelUnaryLattice I₂) ∧
      ¬ IsFreeHermitianLattice (modelUnaryLattice I₂) ∧
      ∀ Λ : BundledUnaryLattice d,
        IsUnimodular Λ.hermitian Λ.lattice → ¬ IsFreeHermitianLattice Λ.lattice →
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace d (1 / (k : ℚ))) (modelUnaryLattice I₂) := by
  obtain ⟨hsf, hk, hcl, hne, hprod, hnp, _, _⟩ := theorem_3_1_explicit hrow
  exact ⟨hsf, hk, hcl, unimodular_classNumberTwo_unique hcl hk hne hprod hnp⟩

/-- **Theorem 3.1** of `arXiv:2111.10825v3`: for every positive squarefree integer
`d` such that `ℚ(√(-d))` has class number `2`, the set `𝔖_d(1)` of representable positive-definite
integral unary Hermitian lattices and the exact unary `g`-invariant `g_d(1)` match the unique
corresponding entry in `classNumberTwoTable`.

Uses the Baker–Stark completeness classification via `classNumber_imagQuad_eq_two_iff`. -/
theorem theorem_3_1 {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hcl : NumberField.classNumber (ImagQuadField d) = 2) :
    ∃ (k minR g : ℕ) (s : ℤ) (excl : List ℕ),
      (d, k, s, minR, excl, g) ∈ classNumberTwoTable ∧
      let I₂ : Ideal (𝓞 (ImagQuadField d)) :=
        Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d)), mkInt hsf s 1}
      I₂ ≠ ⊥ ∧
      I₂ * conjIdeal I₂ = Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d))} ∧
      ¬ I₂.IsPrincipal ∧
      (∀ Λ : BundledUnaryLattice d,
        IsInUnaryRepSet d Λ ↔
          (∃ r₁ : ℕ, 0 < r₁ ∧
            IsIsometric Λ.hermitian Λ.lattice (unarySpace d (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
          IsModelUnaryClass d k minR excl I₂ Λ) ∧
      gInvariantUnary d = g :=
  classNumberTwo_mem_summary hsf ((classNumber_imagQuad_eq_two_iff hsf).mp hcl)

/-- Exact closed-form evaluation of `g_d(1)` across all imaginary quadratic fields of class number
`2` (Theorem 3.1): `g_d(1) = 3` for `d ∈ {5, 6, 15}` and `g_d(1) = 4` for the remaining fifteen
class-number-2 fields. -/
theorem theorem_3_1_gInvariant {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hcl : NumberField.classNumber (ImagQuadField d) = 2) :
    gInvariantUnary d = if d = 5 ∨ d = 6 ∨ d = 15 then 3 else 4 := by
  obtain ⟨k, minR, g, s, excl, hmem, _, _, _, _, hg⟩ := theorem_3_1 hsf hcl
  rw [hg]
  have hall : ∀ r ∈ classNumberTwoTable,
      r.2.2.2.2.2 = if r.1 = 5 ∨ r.1 = 6 ∨ r.1 = 15 then 3 else 4 := by decide
  exact hall (d, k, s, minR, excl, g) hmem

/-- **Appendix 1 / Table 1** of `arXiv:2111.10825v3`: for every positive
squarefree `d` with `h(ℚ(√(-d))) = 2`, the entry in `classNumberTwoTable` yields the unique
isometry class of non-free unary unimodular Hermitian lattices over `ℚ(√(-d))`. -/
theorem appendix_1 {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hcl : NumberField.classNumber (ImagQuadField d) = 2) :
    ∃ (k minR g : ℕ) (s : ℤ) (excl : List ℕ),
      (d, k, s, minR, excl, g) ∈ classNumberTwoTable ∧
      0 < k ∧
      let I₂ : Ideal (𝓞 (ImagQuadField d)) :=
        Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d)), mkInt hsf s 1}
      IsUnimodular (unarySpace d (1 / (k : ℚ))) (modelUnaryLattice I₂) ∧
      ¬ IsFreeHermitianLattice (modelUnaryLattice I₂) ∧
      ∀ Λ : BundledUnaryLattice d,
        IsUnimodular Λ.hermitian Λ.lattice → ¬ IsFreeHermitianLattice Λ.lattice →
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace d (1 / (k : ℚ))) (modelUnaryLattice I₂) := by
  obtain ⟨k, minR, g, s, excl, hmem, hne, hprod, hnp, _, _⟩ := theorem_3_1 hsf hcl
  have hk := (classNumberTwoTable_mem_radicand_and_k_pos hmem).2
  exact ⟨k, minR, g, s, excl, hmem, hk, unimodular_classNumberTwo_unique hcl hk hne hprod hnp⟩

end ClassNumberTwoMain

/-! ### 3. Theorem 4.2 and Appendix 2 / Table 2 -/

section ClassNumberThreeMain

/-- The complete 16-row classification table `(d, k, s, minR, excl, g)` from Theorem 4.2 and
Appendix 2 (Table 2) of `arXiv:2111.10825v3`, where `𝔘₂ = (k, s + ω_d)` and
`𝔘₃ = (k, -(s + 1) + ω_d)`. -/
@[expose] def classNumberThreeTable : List (ℕ × ℕ × ℤ × ℕ × List ℕ × ℕ) :=
  [(23, 2, 0, 2, excl_23, 3),
   (31, 2, 0, 2, excl_31, 4),
   (59, 3, 0, 3, excl_59, 4),
   (83, 3, 0, 3, excl_83, 4),
   (107, 3, 0, 3, excl_107, 4),
   (139, 5, 0, 5, excl_139, 4),
   (211, 5, 1, 5, excl_211, 4),
   (283, 7, 2, 7, excl_283, 4),
   (307, 7, 0, 7, excl_307, 4),
   (331, 5, 1, 5, excl_331, 4),
   (379, 5, 0, 5, excl_379, 4),
   (499, 5, 0, 5, excl_499, 4),
   (547, 11, 2, 11, excl_547, 4),
   (643, 7, 0, 7, excl_643, 4),
   (883, 13, 0, 13, excl_883, 4),
   (907, 13, 4, 13, excl_907, 5)]

/-- Definitional unfolding of `classNumberThreeTable`. -/
theorem classNumberThreeTable_def :
    classNumberThreeTable =
      [(23, 2, 0, 2, excl_23, 3), (31, 2, 0, 2, excl_31, 4), (59, 3, 0, 3, excl_59, 4),
       (83, 3, 0, 3, excl_83, 4), (107, 3, 0, 3, excl_107, 4), (139, 5, 0, 5, excl_139, 4),
       (211, 5, 1, 5, excl_211, 4), (283, 7, 2, 7, excl_283, 4), (307, 7, 0, 7, excl_307, 4),
       (331, 5, 1, 5, excl_331, 4), (379, 5, 0, 5, excl_379, 4), (499, 5, 0, 5, excl_499, 4),
       (547, 11, 2, 11, excl_547, 4), (643, 7, 0, 7, excl_643, 4), (883, 13, 0, 13, excl_883, 4),
       (907, 13, 4, 13, excl_907, 5)] :=
  rfl

/-- `classNumberThreeTable` has length `16` and distinct radicand entries covering all `16` class
number three imaginary quadratic fields. -/
theorem classNumberThreeTable_length_and_nodup :
    classNumberThreeTable.length = 16 ∧ (classNumberThreeTable.map Prod.fst).Nodup := by
  decide

private abbrev ClassThreeRepChar (d k minR : ℕ) [NeZero d] (excl : List ℕ)
    (I₂ I₃ : Ideal (𝓞 (ImagQuadField d))) : Prop :=
  ∀ Λ : BundledUnaryLattice d,
    IsInUnaryRepSet d Λ ↔
      (∃ r₁ : ℕ, 0 < r₁ ∧
        IsIsometric Λ.hermitian Λ.lattice (unarySpace d (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
      IsModelUnaryClass d k minR excl I₂ Λ ∨
      IsModelUnaryClass d k minR excl I₃ Λ

private abbrev ClassThreeRowSpec (d k minR g : ℕ) [NeZero d] (hsf : Squarefree d)
    (s : ℤ) (excl : List ℕ) : Prop :=
  let I₂ : Ideal (𝓞 (ImagQuadField d)) :=
    Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d)), mkInt hsf s 1}
  let I₃ : Ideal (𝓞 (ImagQuadField d)) :=
    Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d)), mkInt hsf (-(s + 1)) 1}
  I₂ ≠ ⊥ ∧ I₂ * conjIdeal I₂ = Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d))} ∧
    ¬ I₂.IsPrincipal ∧ I₃ ≠ ⊥ ∧
    I₃ * conjIdeal I₃ = Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d))} ∧
    ClassThreeRepChar d k minR excl I₂ I₃ ∧ gInvariantUnary d = g

private lemma classNumberThree_row_data {d k minR g : ℕ} [NeZero d] (hsf : Squarefree d)
    {s : ℤ} {excl : List ℕ} {I₂ I₃ : Ideal (𝓞 (ImagQuadField d))}
    (hmem : (d, k, s, minR, excl, g) ∈ classNumberThreeTable)
    (hdef₂ : I₂ = Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d)), mkInt hsf s 1})
    (hdef₃ : I₃ = Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d)), mkInt hsf (-(s + 1)) 1})
    (hspec : I₂ ≠ ⊥ ∧
      I₂ * conjIdeal I₂ = Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d))} ∧
      ¬ I₂.IsPrincipal ∧
      I₃ ≠ ⊥ ∧
      I₃ * conjIdeal I₃ = Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d))})
    (hsum : ClassThreeRepChar d k minR excl I₂ I₃ ∧ gInvariantUnary d = g) :
    ∃ (k' minR' g' : ℕ) (s' : ℤ) (excl' : List ℕ),
      (d, k', s', minR', excl', g') ∈ classNumberThreeTable ∧
      ClassThreeRowSpec d k' minR' g' hsf s' excl' := by
  refine ⟨k, minR, g, s, excl, hmem, ?_⟩
  simpa only [ClassThreeRowSpec, ← hdef₂, ← hdef₃] using
    ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2, hsum.1, hsum.2⟩

private lemma classNumberThree_mem_summary {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hd : d ∈ classNumberThreeRadicands) :
    ∃ (k minR g : ℕ) (s : ℤ) (excl : List ℕ),
      (d, k, s, minR, excl, g) ∈ classNumberThreeTable ∧
      ClassThreeRowSpec d k minR g hsf s excl := by
  rw [mem_classNumberThreeRadicands] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
  · exact classNumberThree_row_data hsf (by simp [classNumberThreeTable]) (idealTwo_23_def hsf)
      (idealThree_23_def hsf) idealTwoThree_23_spec case_23_summary.2.2
  · exact classNumberThree_row_data hsf (by simp [classNumberThreeTable]) (idealTwo_31_def hsf)
      (idealThree_31_def hsf) idealTwoThree_31_spec case_31_summary.2.2
  · exact classNumberThree_row_data hsf (by simp [classNumberThreeTable]) (idealTwo_59_def hsf)
      (idealThree_59_def hsf) idealTwoThree_59_spec case_59_summary.2.2
  · exact classNumberThree_row_data hsf (by simp [classNumberThreeTable]) (idealTwo_83_def hsf)
      (idealThree_83_def hsf) idealTwoThree_83_spec case_83_summary.2.2
  · exact classNumberThree_row_data hsf (by simp [classNumberThreeTable]) (idealTwo_107_def hsf)
      (idealThree_107_def hsf) idealTwoThree_107_spec case_107_summary.2.2
  · exact classNumberThree_row_data hsf (by simp [classNumberThreeTable]) (idealTwo_139_def hsf)
      (idealThree_139_def hsf) idealTwoThree_139_spec case_139_summary.2.2
  · exact classNumberThree_row_data hsf (by simp [classNumberThreeTable]) (idealTwo_211_def hsf)
      (idealThree_211_def hsf) idealTwoThree_211_spec case_211_summary.2.2
  · exact classNumberThree_row_data hsf (by simp [classNumberThreeTable]) (idealTwo_283_def hsf)
      (idealThree_283_def hsf) idealTwoThree_283_spec case_283_summary.2.2
  · exact classNumberThree_row_data hsf (by simp [classNumberThreeTable]) (idealTwo_307_def hsf)
      (idealThree_307_def hsf) idealTwoThree_307_spec case_307_summary.2.2
  · exact classNumberThree_row_data hsf (by simp [classNumberThreeTable]) (idealTwo_331_def hsf)
      (idealThree_331_def hsf) idealTwoThree_331_spec case_331_summary.2.2
  · exact classNumberThree_row_data hsf (by simp [classNumberThreeTable]) (idealTwo_379_def hsf)
      (idealThree_379_def hsf) idealTwoThree_379_spec case_379_summary.2.2
  · exact classNumberThree_row_data hsf (by simp [classNumberThreeTable]) (idealTwo_499_def hsf)
      (idealThree_499_def hsf) idealTwoThree_499_spec case_499_summary.2.2
  · exact classNumberThree_row_data hsf (by simp [classNumberThreeTable]) (idealTwo_547_def hsf)
      (idealThree_547_def hsf) idealTwoThree_547_spec case_547_summary.2.2
  · exact classNumberThree_row_data hsf (by simp [classNumberThreeTable]) (idealTwo_643_def hsf)
      (idealThree_643_def hsf) idealTwoThree_643_spec case_643_summary.2.2
  · exact classNumberThree_row_data hsf (by simp [classNumberThreeTable]) (idealTwo_883_def hsf)
      (idealThree_883_def hsf) idealTwoThree_883_spec case_883_summary.2.2
  · exact classNumberThree_row_data hsf (by simp [classNumberThreeTable]) (idealTwo_907_def hsf)
      (idealThree_907_def hsf) idealTwoThree_907_spec case_907_summary.2.2

private lemma classNumberThreeTable_mem_props {d k minR g : ℕ} {s : ℤ} {excl : List ℕ}
    (hrow : (d, k, s, minR, excl, g) ∈ classNumberThreeTable) :
    d ∈ classNumberThreeRadicands ∧ d % 4 = 3 ∧ 0 < k := by
  have h1 : d ∈ classNumberThreeTable.map Prod.fst :=
    List.mem_map.mpr ⟨(d, k, s, minR, excl, g), hrow, rfl⟩
  have h2 : (d, k) ∈ classNumberThreeTable.map (fun r ↦ (r.1, r.2.1)) :=
    List.mem_map.mpr ⟨(d, k, s, minR, excl, g), hrow, rfl⟩
  refine ⟨?_, ?_⟩
  · have hall : ∀ x ∈ classNumberThreeTable.map Prod.fst,
        x ∈ classNumberThreeRadicands := by
      intro x hx
      simp only [classNumberThreeTable, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> simp
    exact hall d h1
  · have hallp : ∀ p ∈ classNumberThreeTable.map (fun r ↦ (r.1, r.2.1)),
        p.1 % 4 = 3 ∧ 0 < p.2 := by decide
    exact hallp (d, k) h2

/-- Explicit verification of all 16 rows of Theorem 4.2 and Appendix 2
(`Table 2`) of `arXiv:2111.10825v3`, proved strictly under standard Lean axioms. -/
theorem theorem_4_2_explicit {d k minR g : ℕ} [NeZero d] {s : ℤ} {excl : List ℕ}
    (hrow : (d, k, s, minR, excl, g) ∈ classNumberThreeTable) :
    ∃ hsf : Squarefree d,
      d % 4 = 3 ∧ 0 < k ∧
      NumberField.classNumber (ImagQuadField d) = 3 ∧
      let I₂ : Ideal (𝓞 (ImagQuadField d)) :=
        Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d)), mkInt hsf s 1}
      let I₃ : Ideal (𝓞 (ImagQuadField d)) :=
        Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d)), mkInt hsf (-(s + 1)) 1}
      I₂ ≠ ⊥ ∧
      I₂ * conjIdeal I₂ = Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d))} ∧
      ¬ I₂.IsPrincipal ∧
      I₃ ≠ ⊥ ∧
      I₃ * conjIdeal I₃ = Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d))} ∧
      (∀ Λ : BundledUnaryLattice d,
        IsInUnaryRepSet d Λ ↔
          (∃ r₁ : ℕ, 0 < r₁ ∧
            IsIsometric Λ.hermitian Λ.lattice (unarySpace d (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
          IsModelUnaryClass d k minR excl I₂ Λ ∨
          IsModelUnaryClass d k minR excl I₃ Λ) ∧
      gInvariantUnary d = g := by
  obtain ⟨hd_mem, hd4, hk_pos⟩ := classNumberThreeTable_mem_props hrow
  have hsf : Squarefree d := squarefree_of_mem_classNumberThreeRadicands hd_mem
  have hcl : NumberField.classNumber (ImagQuadField d) = 3 :=
    classNumber_eq_three_of_mem_classNumberThreeRadicands hd_mem
  obtain ⟨k', minR', g', s', excl', hmem', hdata⟩ := classNumberThree_mem_summary hsf hd_mem
  have heq_row : (d, k, s, minR, excl, g) = (d, k', s', minR', excl', g') :=
    eq_of_mem_of_map_fst_nodup classNumberThreeTable_length_and_nodup.2 hrow hmem' rfl
  rcases Prod.mk.inj heq_row with ⟨_, heq2⟩
  rcases Prod.mk.inj heq2 with ⟨rfl, heq3⟩
  rcases Prod.mk.inj heq3 with ⟨rfl, heq4⟩
  rcases Prod.mk.inj heq4 with ⟨rfl, heq5⟩
  rcases Prod.mk.inj heq5 with ⟨rfl, rfl⟩
  exact ⟨hsf, hd4, hk_pos, hcl, hdata⟩

/-- Explicit verification of Appendix 2 (Table 2) of `arXiv:2111.10825v3` under standard Lean
axioms: for every row in `classNumberThreeTable`, `L₂ = 𝔘₂ v₂` and `L₃ = 𝔘₃ v₃` with
`h(v_j) = 1 / k` are unimodular, non-free, pairwise non-isometric, and exhaust all isometry classes
of non-free unary unimodular Hermitian lattices over `ℚ(√(-d))`. -/
theorem appendix_2_explicit {d k minR g : ℕ} [NeZero d] {s : ℤ} {excl : List ℕ}
    (hrow : (d, k, s, minR, excl, g) ∈ classNumberThreeTable) :
    ∃ hsf : Squarefree d,
      0 < k ∧
      NumberField.classNumber (ImagQuadField d) = 3 ∧
      let I₂ : Ideal (𝓞 (ImagQuadField d)) :=
        Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d)), mkInt hsf s 1}
      let I₃ : Ideal (𝓞 (ImagQuadField d)) :=
        Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d)), mkInt hsf (-(s + 1)) 1}
      IsUnimodular (unarySpace d (1 / (k : ℚ))) (modelUnaryLattice I₂) ∧
      ¬ IsFreeHermitianLattice (modelUnaryLattice I₂) ∧
      IsUnimodular (unarySpace d (1 / (k : ℚ))) (modelUnaryLattice I₃) ∧
      ¬ IsFreeHermitianLattice (modelUnaryLattice I₃) ∧
      ¬ IsIsometric (unarySpace d (1 / (k : ℚ))) (modelUnaryLattice I₂)
          (unarySpace d (1 / (k : ℚ))) (modelUnaryLattice I₃) ∧
      ∀ Λ : BundledUnaryLattice d,
        IsUnimodular Λ.hermitian Λ.lattice → ¬ IsFreeHermitianLattice Λ.lattice →
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace d (1 / (k : ℚ))) (modelUnaryLattice I₂) ∨
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace d (1 / (k : ℚ))) (modelUnaryLattice I₃) := by
  obtain ⟨hsf, hd4, hk, hcl, hne₂, hprod₂, hnp₂, hne₃, hprod₃, _, _⟩ :=
    theorem_4_2_explicit hrow
  exact ⟨hsf, hk, hcl,
    unimodular_classNumberThree_pair hsf hd4 hcl hk rfl rfl hne₂ hprod₂ hnp₂ hne₃ hprod₃⟩

/-- **Theorem 4.2** of `arXiv:2111.10825v3`: for every positive squarefree integer
`d` such that `ℚ(√(-d))` has class number `3`, the set `𝔖_d(1)` of representable positive-definite
integral unary Hermitian lattices and the exact unary `g`-invariant `g_d(1)` match the unique
corresponding entry in `classNumberThreeTable`.

Uses the Arno–Robinson–Wheeler completeness classification via
`classNumber_imagQuad_eq_three_iff`. -/
theorem theorem_4_2 {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hcl : NumberField.classNumber (ImagQuadField d) = 3) :
    ∃ (k minR g : ℕ) (s : ℤ) (excl : List ℕ),
      (d, k, s, minR, excl, g) ∈ classNumberThreeTable ∧
      let I₂ : Ideal (𝓞 (ImagQuadField d)) :=
        Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d)), mkInt hsf s 1}
      let I₃ : Ideal (𝓞 (ImagQuadField d)) :=
        Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d)), mkInt hsf (-(s + 1)) 1}
      I₂ ≠ ⊥ ∧
      I₂ * conjIdeal I₂ = Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d))} ∧
      ¬ I₂.IsPrincipal ∧
      I₃ ≠ ⊥ ∧
      I₃ * conjIdeal I₃ = Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d))} ∧
      (∀ Λ : BundledUnaryLattice d,
        IsInUnaryRepSet d Λ ↔
          (∃ r₁ : ℕ, 0 < r₁ ∧
            IsIsometric Λ.hermitian Λ.lattice (unarySpace d (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
          IsModelUnaryClass d k minR excl I₂ Λ ∨
          IsModelUnaryClass d k minR excl I₃ Λ) ∧
      gInvariantUnary d = g :=
  classNumberThree_mem_summary hsf ((classNumber_imagQuad_eq_three_iff hsf).mp hcl)

/-- Exact closed-form evaluation of `g_d(1)` across all imaginary quadratic fields of class number
`3` (Theorem 4.2): `g_23(1) = 3`, `g_907(1) = 5`, and `g_d(1) = 4` for the remaining fourteen
class-number-3 fields. -/
theorem theorem_4_2_gInvariant {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hcl : NumberField.classNumber (ImagQuadField d) = 3) :
    gInvariantUnary d = if d = 23 then 3 else if d = 907 then 5 else 4 := by
  obtain ⟨k, minR, g, s, excl, hmem, _, _, _, _, _, _, hg⟩ := theorem_4_2 hsf hcl
  rw [hg]
  have hall : ∀ r ∈ classNumberThreeTable,
      r.2.2.2.2.2 = if r.1 = 23 then 3 else if r.1 = 907 then 5 else 4 := by decide
  exact hall (d, k, s, minR, excl, g) hmem

/-- **Appendix 2 / Table 2** of `arXiv:2111.10825v3`: for every positive
squarefree `d` with `h(ℚ(√(-d))) = 3`, the entry in `classNumberThreeTable` yields the two distinct
isometry classes of non-free unary unimodular Hermitian lattices over `ℚ(√(-d))`. -/
theorem appendix_2 {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hcl : NumberField.classNumber (ImagQuadField d) = 3) :
    ∃ (k minR g : ℕ) (s : ℤ) (excl : List ℕ),
      (d, k, s, minR, excl, g) ∈ classNumberThreeTable ∧
      0 < k ∧
      let I₂ : Ideal (𝓞 (ImagQuadField d)) :=
        Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d)), mkInt hsf s 1}
      let I₃ : Ideal (𝓞 (ImagQuadField d)) :=
        Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d)), mkInt hsf (-(s + 1)) 1}
      IsUnimodular (unarySpace d (1 / (k : ℚ))) (modelUnaryLattice I₂) ∧
      ¬ IsFreeHermitianLattice (modelUnaryLattice I₂) ∧
      IsUnimodular (unarySpace d (1 / (k : ℚ))) (modelUnaryLattice I₃) ∧
      ¬ IsFreeHermitianLattice (modelUnaryLattice I₃) ∧
      ¬ IsIsometric (unarySpace d (1 / (k : ℚ))) (modelUnaryLattice I₂)
          (unarySpace d (1 / (k : ℚ))) (modelUnaryLattice I₃) ∧
      ∀ Λ : BundledUnaryLattice d,
        IsUnimodular Λ.hermitian Λ.lattice → ¬ IsFreeHermitianLattice Λ.lattice →
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace d (1 / (k : ℚ))) (modelUnaryLattice I₂) ∨
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace d (1 / (k : ℚ))) (modelUnaryLattice I₃) := by
  obtain ⟨k, minR, g, s, excl, hmem, hne₂, hprod₂, hnp₂, hne₃, hprod₃, _, _⟩ :=
    theorem_4_2 hsf hcl
  obtain ⟨_, hd4, hk⟩ := classNumberThreeTable_mem_props hmem
  exact ⟨k, minR, g, s, excl, hmem, hk,
    unimodular_classNumberThree_pair hsf hd4 hcl hk rfl rfl hne₂ hprod₂ hnp₂ hne₃ hprod₃⟩

end ClassNumberThreeMain

/-! ### 4. Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete non-degenerate class-number-2 intended-domain witness (`d = 5`): `ℚ(√(-5))` satisfies
all hypotheses of `theorem_3_1` and `appendix_1`, exhibits both a non-free lattice `L₂^2 ∈ 𝔖₅(1)`
and a non-representable unimodular lattice `L₂^1 ∉ 𝔖₅(1)`, and has `g₅(1) = 3`. -/
theorem nonvacuity_classNumberTwo_witness :
    Squarefree 5 ∧
      NumberField.classNumber (ImagQuadField 5) = 2 ∧
      IsInUnaryRepSet 5
        (bundledModelUnaryLattice idealTwo_5_spec.1 (by decide) (by decide : 0 < 2)
          idealTwo_5_spec.2.1) ∧
      ¬ IsInUnaryRepSet 5
        (bundledModelUnaryLattice idealTwo_5_spec.1 (by decide) (by decide : 0 < 1)
          idealTwo_5_spec.2.1) ∧
      gInvariantUnary 5 = 3 := by
  refine ⟨squarefree_of_mem_classNumberTwoRadicands (by simp),
    classNumber_eq_two_of_mem_classNumberTwoRadicands (by simp),
    (case_5_summary.1 2 (by decide)).mpr (by decide), ?_, gInvariantUnary_5⟩
  intro h1
  have := (case_5_summary.1 1 (by decide)).mp h1
  omega

/-- Concrete non-degenerate class-number-3 intended-domain witness (`d = 907`): `ℚ(√(-907))`
satisfies all hypotheses of `theorem_4_2` and `appendix_2`, exhibits the critical lattice
`L₂^{81} ∈ 𝔖_{907}(1)` requiring rank `5` (not represented by `I_4`) alongside the excluded lattice
`L₂^{63} ∉ 𝔖_{907}(1)`, and has `g_{907}(1) = 5`. -/
theorem nonvacuity_classNumberThree_witness :
    Squarefree 907 ∧
      NumberField.classNumber (ImagQuadField 907) = 3 ∧
      IsInUnaryRepSet 907
        (bundledModelUnaryLattice idealTwoThree_907_spec.1 (by decide) (by decide : 0 < 81)
          idealTwoThree_907_spec.2.1) ∧
      ¬ IsRepresentedBy
          (bundledModelUnaryLattice idealTwoThree_907_spec.1 (by decide) (by decide : 0 < 81)
            idealTwoThree_907_spec.2.1).hermitian
          (bundledModelUnaryLattice idealTwoThree_907_spec.1 (by decide) (by decide : 0 < 81)
            idealTwoThree_907_spec.2.1).lattice
          (orthonormalSpace 907 4) (orthonormalLattice 907 4) ∧
      ¬ IsInUnaryRepSet 907
        (bundledModelUnaryLattice idealTwoThree_907_spec.1 (by decide) (by decide : 0 < 63)
          idealTwoThree_907_spec.2.1) ∧
      gInvariantUnary 907 = 5 := by
  refine ⟨squarefree_of_mem_classNumberThreeRadicands (by simp),
    classNumber_eq_three_of_mem_classNumberThreeRadicands (by simp),
    lattice_907_81_not_representedBy_le_four.1,
    lattice_907_81_not_representedBy_le_four.2 4 le_rfl, ?_, gInvariantUnary_907⟩
  intro h63
  have h := (case_907_summary.1 63 (by decide)).mp h63
  exact h.2 (by decide)

end NonVacuity

end Papers.arxiv_2111_10825
