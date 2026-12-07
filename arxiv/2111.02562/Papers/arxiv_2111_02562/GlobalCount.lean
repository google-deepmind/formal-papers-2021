module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nuno Arala, "On the density of a set of
   primes associated to an elliptic curve", arXiv:2111.02562, https://arxiv.org/abs/2111.02562,
   DOI: https://doi.org/10.1016/j.jnt.2022.06.007. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DirichletCharacter.Decomposition
public import Papers.arxiv_2111_02562.Defs
public import Papers.arxiv_2111_02562.LocalCount
public import Papers.arxiv_2111_02562.SerreCondition
public import TauCeti.Data.Nat.ExactDivisor

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.Index
import Mathlib.NumberTheory.FundamentalDiscriminant
import TauCeti.Data.ZMod.Divisibility
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.FrobeniusPrimeCount
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Character
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# General-`S` Chebotarev Bridge and Galois Image of `ρ_{E,Π}` (`arXiv:2111.02562`)

This file builds the general-`S` Chebotarev bridge and exact mod-`Π` Galois image results needed
for Section 4 (`Theorem \ref{maincount}`, `main.tex:538-619`) of Nuno Arala's paper
*"On the density of a set of primes associated to an elliptic curve"* (`arXiv:2111.02562v3`,
*Journal of Number Theory*, 2023):

1. **General-`S` Chebotarev bridge (`avoidFinsetPrimeSet`)**: multiplicative CRT identification
   `prodPrimeFinsetEquiv`, Chebotarev density theorem
   `hasNaturalDensity_avoidFinsetPrimeSet_eq_card_div`, and its surjective specialization
   `hasNaturalDensity_avoidFinsetPrimeSet_of_surjective`.
2. **Adelic lifting and exact mod-`Π` Galois images for Serre curves**:
   - Case `D ≡ 0 (mod 4)` (`surjective_galRepMod_prod_of_mod_four_eq_zero`): surjectivity onto
     `GL₂(ℤ/Πℤ)` via `2`-adic perturbation by a unit with `χ_{2^k}(ω) = -1`.
   - Case `D ≡ 1 (mod 4)` and `2D ∤ Π` (`surjective_galRepMod_prod_of_mod_four_eq_one_not_dvd`):
     surjectivity via a mod-`2` transvection (`2 ∉ S`) or an odd prime `q ∥ D` (`q ∉ S`).
   - Case `D ≡ 1 (mod 4)` and `2D ∣ Π` (`range_galRepMod_prod_of_mod_four_eq_one_dvd`): exact
     image `(galRepMod E Π).range = serreSubgroupMod E hDN h2N`.
-/

namespace Papers.arxiv_2111_02562

open IsDedekindDomain NumberField TauCeti WeierstrassCurve
open scoped Papers.arxiv_2111_02562 TauCeti.ExactDivisor WeierstrassCurve

public section

noncomputable section

local instance instNumberFieldDivisionFieldGlob (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (N : ℕ) [NeZero N] : NumberField (E.divisionField N) :=
  NumberField.of_module_finite ℚ (E.divisionField N)

theorem neZero_prod_of_prime (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    NeZero (∏ ℓ ∈ S, ℓ) :=
  ⟨Finset.prod_ne_zero_iff.mpr fun ℓ hℓ ↦ (hS ℓ hℓ).ne_zero⟩

/-! ### 1. General-`S` Chebotarev Bridge (`prodPrimeFinsetEquiv`) -/

section ChebotarevBridge

private theorem divisionField_le_of_dvd (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {N M : ℕ} [NeZero N] [NeZero M] (hNM : N ∣ M) :
    E.divisionField N ≤ E.divisionField M := by
  have hker : (galRepMod E M).ker ≤ (galRepMod E N).ker := by
    intro σ hσ
    rw [MonoidHom.mem_ker, ← galRepMod_comp_castHom E hNM, MonoidHom.comp_apply,
      MonoidHom.mem_ker.mp hσ, map_one]
  rw [ker_galRepMod_eq_fixingSubgroup E M, ker_galRepMod_eq_fixingSubgroup E N] at hker
  rw [← IntermediateField.fixedField_fixingSubgroup (E.divisionField N),
    ← IntermediateField.fixedField_fixingSubgroup (E.divisionField M)]
  exact IntermediateField.fixedField_antitone hker

private theorem isArithFrobAt_divisionField_of_dvd (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {ℓ N : ℕ} [NeZero ℓ] [NeZero N] (hℓN : ℓ ∣ N)
    (v : HeightOneSpectrum (𝓞 ℚ))
    (Q : Ideal (𝓞 (E.divisionField N))) [Q.IsPrime] [Q.LiesOver v.asIdeal]
    {σ : Gal(E.divisionField N/ℚ)} (hσ : IsArithFrobAt (𝓞 ℚ) σ Q)
    (σtilde : AbsoluteGaloisGroup ℚ)
    (hres : AlgEquiv.restrictNormalHom (E.divisionField N) σtilde = σ) :
    let f := IntermediateField.inclusion (divisionField_le_of_dvd E hℓN)
    let fO : 𝓞 (E.divisionField ℓ) →+* 𝓞 (E.divisionField N) :=
      NumberField.RingOfIntegers.mapRingHom f
    let Q₀ : Ideal (𝓞 (E.divisionField ℓ)) := Q.comap fO
    Q₀.IsPrime ∧ Q₀.LiesOver v.asIdeal ∧
      IsArithFrobAt (𝓞 ℚ) (AlgEquiv.restrictNormalHom (E.divisionField ℓ) σtilde) Q₀ := by
  intro f fO Q₀
  let L := E.divisionField N
  let M := E.divisionField ℓ
  have hcomp : fO.comp (algebraMap (𝓞 ℚ) (𝓞 M)) = algebraMap (𝓞 ℚ) (𝓞 L) := by
    refine RingHom.ext fun x ↦ Subtype.ext ?_
    rw [RingHom.comp_apply]
    change (fO (algebraMap (𝓞 ℚ) (𝓞 M) x) : L) = (algebraMap (𝓞 ℚ) (𝓞 L) x : L)
    rw [NumberField.RingOfIntegers.mapRingHom_apply]
    change f (algebraMap ℚ M (x : ℚ)) = algebraMap ℚ L (x : ℚ)
    exact f.commutes (x : ℚ)
  have hQ₀_over : Q₀.LiesOver v.asIdeal := by
    rw [Ideal.liesOver_iff, Ideal.under_def, show Q₀ = Q.comap fO from rfl,
      Ideal.comap_comap, hcomp, ← Ideal.under_def]
    exact Q.over_def v.asIdeal
  have hcard : Nat.card (𝓞 ℚ ⧸ Q₀.under (𝓞 ℚ)) = Nat.card (𝓞 ℚ ⧸ Q.under (𝓞 ℚ)) := by
    rw [← Q₀.over_def v.asIdeal, ← Q.over_def v.asIdeal]
  refine ⟨inferInstance, hQ₀_over, fun x ↦ ?_⟩
  rw [Ideal.mem_comap, hcard, map_sub, map_pow]
  let σ_M := AlgEquiv.restrictNormalHom (E.divisionField ℓ) σtilde
  have hσ_eq : fO (σ_M • x) = σ • (fO x) := by
    apply Subtype.ext
    change (fO (σ_M • x) : L) = (σ • (fO x) : L)
    rw [NumberField.RingOfIntegers.mapRingHom_apply]
    change f (σ_M (x : M)) = σ (f (x : M))
    apply L.val.injective
    have h2 : M.val (σ_M (x : M)) = σtilde (M.val (x : M)) :=
      AlgEquiv.restrictNormal_commutes σtilde M (x : M)
    have h3 : L.val (σ (f (x : M))) = σtilde (L.val (f (x : M))) := by
      rw [← hres]
      exact AlgEquiv.restrictNormal_commutes σtilde L (f (x : M))
    change M.val (σ_M (x : M)) = L.val (σ (f (x : M)))
    rw [h2, h3]
    rfl
  change fO (σ_M • x) - fO x ^ Nat.card (𝓞 ℚ ⧸ Q.under (𝓞 ℚ)) ∈ Q
  rw [hσ_eq]
  have h := hσ (fO x)
  rwa [MulSemiringAction.toAlgHom_apply] at h

/-- Chinese Remainder isomorphism `GL₂(ℤ/(∏_{ℓ∈S} ℓ)ℤ) ≃* Π_{ℓ∈S} GL₂(𝔽_ℓ)`. -/
def prodPrimeFinsetEquiv (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    GL (Fin 2) (ZMod (∏ ℓ ∈ S, ℓ)) ≃* ∀ ℓ : S, GL (Fin 2) (ZMod ℓ.1) :=
  let hcop : Pairwise (Function.onFun Nat.Coprime (fun ℓ : S ↦ (ℓ : ℕ))) := fun a b hab ↦
    (Nat.coprime_primes (hS a.1 a.2) (hS b.1 b.2)).mpr (Subtype.coe_ne_coe.mpr hab)
  let eZ : ZMod (∏ ℓ ∈ S, ℓ) ≃+* ∀ ℓ : S, ZMod ℓ.1 :=
    (ZMod.ringEquivCongr (Finset.prod_coe_sort S id).symm).trans
      (ZMod.prodEquivPi (fun ℓ : S ↦ (ℓ : ℕ)) hcop)
  (Matrix.GeneralLinearGroup.mapEquiv (Fin 2) eZ).trans
    (Matrix.GeneralLinearGroup.piEquiv (n := Fin 2) (R := fun ℓ : S ↦ ZMod ℓ.1))

theorem prodPrimeFinsetEquiv_apply (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime)
    (M : GL (Fin 2) (ZMod (∏ ℓ ∈ S, ℓ))) (ℓ : S) :
    prodPrimeFinsetEquiv S hS M ℓ =
      Matrix.GeneralLinearGroup.map
        (ZMod.castHom (Finset.dvd_prod_of_mem id ℓ.2) (ZMod ℓ.1)) M := by
  have : NeZero (∏ q ∈ S, q) := neZero_prod_of_prime S hS
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  let hcop : Pairwise (Function.onFun Nat.Coprime (fun q : S ↦ (q : ℕ))) := fun a b hab ↦
    (Nat.coprime_primes (hS a.1 a.2) (hS b.1 b.2)).mpr (Subtype.coe_ne_coe.mpr hab)
  let f₁ : ZMod (∏ q ∈ S, q) →+* ZMod ℓ.1 :=
    (Pi.evalRingHom (fun q : S ↦ ZMod q.1) ℓ).comp
      ((ZMod.prodEquivPi (fun q : S ↦ (q : ℕ)) hcop).toRingHom.comp
        (ZMod.ringEquivCongr (Finset.prod_coe_sort S id).symm).toRingHom)
  have hf : f₁ = ZMod.castHom (Finset.dvd_prod_of_mem id ℓ.2) (ZMod ℓ.1) :=
    RingHom.ext_zmod f₁ _
  have hlhs : (prodPrimeFinsetEquiv S hS M ℓ : Matrix (Fin 2) (Fin 2) (ZMod ℓ.1)) i j =
      f₁ (M i j) := by
    simp [prodPrimeFinsetEquiv, f₁]
    rfl
  exact hlhs.trans (RingHom.congr_fun hf (M i j))

/-- A matrix `M ∈ GL₂(ℤ/(∏_{ℓ∈S} ℓ)ℤ)` avoids bad Frobenius conditions for all `ℓ ∈ S`. -/
def isGoodFinsetMat (S : Finset ℕ) (M : GL (Fin 2) (ZMod (∏ ℓ ∈ S, ℓ))) : Prop :=
  ∀ ℓ ∈ S, ∀ hℓ : ℓ ∣ ∏ q ∈ S, q,
    ¬ IsBadGL2Mod (Matrix.GeneralLinearGroup.map (ZMod.castHom hℓ (ZMod ℓ)) M)

theorem isGoodFinsetMat_def (S : Finset ℕ) (M : GL (Fin 2) (ZMod (∏ ℓ ∈ S, ℓ))) :
    isGoodFinsetMat S M ↔
      ∀ ℓ ∈ S, ∀ hℓ : ℓ ∣ ∏ q ∈ S, q,
        ¬ IsBadGL2Mod (Matrix.GeneralLinearGroup.map (ZMod.castHom hℓ (ZMod ℓ)) M) :=
  Iff.rfl

theorem isGoodFinsetMat_iff_prodPrimeFinsetEquiv (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime)
    (M : GL (Fin 2) (ZMod (∏ ℓ ∈ S, ℓ))) :
    isGoodFinsetMat S M ↔ ∀ ℓ : S, ¬ IsBadGL2Mod (prodPrimeFinsetEquiv S hS M ℓ) := by
  constructor
  · intro h ℓ
    rw [prodPrimeFinsetEquiv_apply S hS M ℓ]
    exact h ℓ.1 ℓ.2 (Finset.dvd_prod_of_mem id ℓ.2)
  · intro h ℓ hℓ hdiv
    rw [← prodPrimeFinsetEquiv_apply S hS M ⟨ℓ, hℓ⟩]
    exact h ⟨ℓ, hℓ⟩

theorem isGoodFinsetMat_conj (S : Finset ℕ) (g M : GL (Fin 2) (ZMod (∏ ℓ ∈ S, ℓ))) :
    isGoodFinsetMat S (g * M * g⁻¹) ↔ isGoodFinsetMat S M := by
  simp only [isGoodFinsetMat_def, map_mul, map_inv, isBadGL2Mod_conj]

/-- Symmetric difference between `avoidFinsetPrimeSet E S` and the Frobenius set in `ℚ(E[Π])`
for `isGoodFinsetMat S` is finite. -/
theorem symmDiff_avoidFinsetPrimeSet_frobeniusGLSet_finite (E : WeierstrassCurve ℚ)
    [E.IsElliptic] (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) [NeZero (∏ ℓ ∈ S, ℓ)] :
    (symmDiff (avoidFinsetPrimeSet E S)
      (frobeniusGLSet E (∏ ℓ ∈ S, ℓ) (isGoodFinsetMat S))).Finite := by
  classical
  let N := ∏ ℓ ∈ S, ℓ
  let L := E.divisionField N
  let bad : Set (HeightOneSpectrum (𝓞 ℚ)) :=
    (NumberField.Chebotarev.ramifiedPrimes ℚ L : Set (HeightOneSpectrum (𝓞 ℚ))) ∪
      {v | Ideal.absNorm v.asIdeal ∈ S} ∪
      {v | Ideal.absNorm v.asIdeal ∣ conductor E}
  have hbad_fin : bad.Finite := by
    refine ((Finset.finite_toSet _).union ?_).union ?_
    · refine Set.Finite.subset (TauCeti.primesLE ℚ (S.sup id : ℕ)).finite_toSet fun v hv ↦ ?_
      rw [Finset.mem_coe, TauCeti.mem_normLE]
      exact_mod_cast Finset.le_sup (f := id) hv
    · refine Set.Finite.subset (TauCeti.primesLE ℚ (conductor E)).finite_toSet fun v hv ↦ ?_
      rw [Finset.mem_coe, TauCeti.mem_normLE]
      exact_mod_cast Nat.le_of_dvd (conductor_pos E) hv
  refine Set.Finite.subset hbad_fin fun v hv ↦ ?_
  by_contra hv_notBad
  simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, not_or, bad] at hv_notBad
  rcases hv_notBad with ⟨⟨hv_unram, hv_notS⟩, hv_cond⟩
  have hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 ℚ) Q :=
    by_contra fun hnot ↦ hv_unram ((NumberField.Chebotarev.mem_ramifiedPrimes_iff v).mpr hnot)
  obtain ⟨Q⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) v.asIdeal
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt ℚ Q.1
    (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q.1)
  obtain ⟨σtilde, hres⟩ := AlgEquiv.restrictNormalHom_surjective (SeparableClosure ℚ) σ
  let p := Ideal.absNorm v.asIdeal
  have hp : p.Prime := by
    simpa [p, Rat.HeightOneSpectrum.absNorm_asIdeal] using
      Rat.HeightOneSpectrum.prime_natGenerator v
  have hfrob_iff : v ∈ frobeniusGLSet E N (isGoodFinsetMat S) ↔
      isGoodFinsetMat S (galRepDivisionField E N σ) :=
    mem_frobeniusGLSet_iff_of_isArithFrobAt E N (isGoodFinsetMat_conj S) hur Q.1 hσ
  have hequiv : v ∈ avoidFinsetPrimeSet E S ↔
      v ∈ frobeniusGLSet E N (isGoodFinsetMat S) := by
    rw [mem_avoidFinsetPrimeSet_iff, hfrob_iff, isGoodFinsetMat_def]
    refine ⟨fun h ℓ hℓ hdiv ↦ ?_, fun h ℓ hℓ ↦ ?_⟩
    · have : NeZero ℓ := ⟨(hS ℓ hℓ).ne_zero⟩
      obtain ⟨hQp, hQo, hQσ⟩ := isArithFrobAt_divisionField_of_dvd E hdiv v Q.1 hσ σtilde hres
      have hpℓ : p ≠ ℓ := fun heq ↦ hv_notS (by change p ∈ S; rw [heq]; exact hℓ)
      have hdet := ell_dvd_sub_one_iff_det_eq_one E (hS ℓ hℓ) hp hpℓ v rfl _ _ hQσ
      have heig := ell_dvd_cardModP_iff_eigenvalue_one E (hS ℓ hℓ) hp hpℓ hv_cond v rfl _ _ hQσ
      have hgal_eq :
          Matrix.GeneralLinearGroup.map (ZMod.castHom hdiv (ZMod ℓ))
              (galRepDivisionField E N σ) =
            galRepDivisionField E ℓ (AlgEquiv.restrictNormalHom (E.divisionField ℓ) σtilde) := by
        rw [← hres]
        have h1 := DFunLike.congr_fun (galRepDivisionField_comp_restrictNormalHom E N) σtilde
        have h2 := DFunLike.congr_fun (galRepDivisionField_comp_restrictNormalHom E ℓ) σtilde
        have h3 := DFunLike.congr_fun (galRepMod_comp_castHom E hdiv) σtilde
        rw [MonoidHom.comp_apply] at h1 h2 h3
        rw [h1, h2, h3]
      rw [hgal_eq, isBadGL2Mod_def, hasEigenvalueOne_def, ← hdet, ← heig]
      exact h ℓ hℓ
    · have : NeZero ℓ := ⟨(hS ℓ hℓ).ne_zero⟩
      have hdiv : ℓ ∣ N := Finset.dvd_prod_of_mem id hℓ
      obtain ⟨hQp, hQo, hQσ⟩ := isArithFrobAt_divisionField_of_dvd E hdiv v Q.1 hσ σtilde hres
      have hpℓ : p ≠ ℓ := fun heq ↦ hv_notS (by change p ∈ S; rw [heq]; exact hℓ)
      have hdet := ell_dvd_sub_one_iff_det_eq_one E (hS ℓ hℓ) hp hpℓ v rfl _ _ hQσ
      have heig := ell_dvd_cardModP_iff_eigenvalue_one E (hS ℓ hℓ) hp hpℓ hv_cond v rfl _ _ hQσ
      have hgal_eq :
          Matrix.GeneralLinearGroup.map (ZMod.castHom hdiv (ZMod ℓ))
              (galRepDivisionField E N σ) =
            galRepDivisionField E ℓ (AlgEquiv.restrictNormalHom (E.divisionField ℓ) σtilde) := by
        rw [← hres]
        have h1 := DFunLike.congr_fun (galRepDivisionField_comp_restrictNormalHom E N) σtilde
        have h2 := DFunLike.congr_fun (galRepDivisionField_comp_restrictNormalHom E ℓ) σtilde
        have h3 := DFunLike.congr_fun (galRepMod_comp_castHom E hdiv) σtilde
        rw [MonoidHom.comp_apply] at h1 h2 h3
        rw [h1, h2, h3]
      have hbad := h ℓ hℓ hdiv
      rw [hgal_eq, isBadGL2Mod_def, hasEigenvalueOne_def, ← hdet, ← heig] at hbad
      exact hbad
  rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 (hequiv.mp h1)
  · exact h2 (hequiv.mpr h1)

/-- General-`S` Chebotarev density bridge for `avoidFinsetPrimeSet E S`. -/
theorem hasNaturalDensity_avoidFinsetPrimeSet_eq_card_div (E : WeierstrassCurve ℚ)
    [E.IsElliptic] (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) [NeZero (∏ ℓ ∈ S, ℓ)] :
    NumberField.Set.HasNaturalDensity (avoidFinsetPrimeSet E S)
      ((Nat.card {g : (galRepMod E (∏ ℓ ∈ S, ℓ)).range // isGoodFinsetMat S g.1} : ℝ) /
        Nat.card (galRepMod E (∏ ℓ ∈ S, ℓ)).range) := by
  have hdens := hasNaturalDensity_frobeniusGLSet_range E (∏ ℓ ∈ S, ℓ) (isGoodFinsetMat_conj S)
  exact hdens.of_finite_symmDiff (symmDiff_avoidFinsetPrimeSet_frobeniusGLSet_finite E S hS)

/-- Multiplicative evaluation of `avoidFinsetPrimeSet E S` when `galRepMod E (∏ ℓ ∈ S, ℓ)` is
surjective. -/
theorem hasNaturalDensity_avoidFinsetPrimeSet_of_surjective (E : WeierstrassCurve ℚ)
    [E.IsElliptic] (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) [NeZero (∏ ℓ ∈ S, ℓ)]
    (hsurj : Function.Surjective (galRepMod E (∏ ℓ ∈ S, ℓ))) :
    NumberField.Set.HasNaturalDensity (avoidFinsetPrimeSet E S) (deltaFinset S) := by
  classical
  have hdens := hasNaturalDensity_avoidFinsetPrimeSet_eq_card_div E S hS
  have htop : (galRepMod E (∏ ℓ ∈ S, ℓ)).range = ⊤ := MonoidHom.range_eq_top.mpr hsurj
  let eG : GL (Fin 2) (ZMod (∏ ℓ ∈ S, ℓ)) ≃ ∀ ℓ : S, GL (Fin 2) (ZMod ℓ.1) :=
    (prodPrimeFinsetEquiv S hS).toEquiv
  have hden : Nat.card (galRepMod E (∏ ℓ ∈ S, ℓ)).range =
      ∏ ℓ ∈ S, Nat.card (GL (Fin 2) (ZMod ℓ)) := by
    rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_congr eG, Nat.card_pi,
      Finset.prod_coe_sort S (fun ℓ ↦ Nat.card (GL (Fin 2) (ZMod ℓ)))]
  have hnum : Nat.card {g : (galRepMod E (∏ ℓ ∈ S, ℓ)).range // isGoodFinsetMat S g.1} =
      ∏ ℓ ∈ S, Nat.card {M : GL (Fin 2) (ZMod ℓ) // ¬ IsBadGL2Mod M} := by
    let e₁ : {g : (galRepMod E (∏ ℓ ∈ S, ℓ)).range // isGoodFinsetMat S g.1} ≃
        {M : GL (Fin 2) (ZMod (∏ ℓ ∈ S, ℓ)) // isGoodFinsetMat S M} :=
      { toFun g := ⟨g.1.1, g.2⟩
        invFun M := ⟨⟨M.1, htop ▸ Subgroup.mem_top M.1⟩, M.2⟩
        left_inv _ := Subtype.ext (Subtype.ext rfl)
        right_inv _ := Subtype.ext rfl }
    let e₂ : {M : GL (Fin 2) (ZMod (∏ ℓ ∈ S, ℓ)) // isGoodFinsetMat S M} ≃
        ∀ ℓ : S, {M : GL (Fin 2) (ZMod ℓ.1) // ¬ IsBadGL2Mod M} :=
      { toFun M := fun ℓ ↦ ⟨prodPrimeFinsetEquiv S hS M.1 ℓ,
          (isGoodFinsetMat_iff_prodPrimeFinsetEquiv S hS M.1).mp M.2 ℓ⟩
        invFun f := ⟨(prodPrimeFinsetEquiv S hS).symm (fun ℓ ↦ (f ℓ).1),
          (isGoodFinsetMat_iff_prodPrimeFinsetEquiv S hS _).mpr fun ℓ ↦ by
            simpa using (f ℓ).2⟩
        left_inv M := Subtype.ext ((prodPrimeFinsetEquiv S hS).symm_apply_apply M.1)
        right_inv f := by ext1 ℓ; apply Subtype.ext; simp }
    rw [Nat.card_congr (e₁.trans e₂), Nat.card_pi,
      Finset.prod_coe_sort S (fun ℓ ↦ Nat.card {M : GL (Fin 2) (ZMod ℓ) // ¬ IsBadGL2Mod M})]
  have hval :
      (Nat.card {g : (galRepMod E (∏ ℓ ∈ S, ℓ)).range // isGoodFinsetMat S g.1} : ℝ) /
          Nat.card (galRepMod E (∏ ℓ ∈ S, ℓ)).range =
        deltaFinset S := by
    rw [hnum, hden, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib, deltaFinset_def]
    refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
    have : Fact ℓ.Prime := ⟨hS ℓ hℓ⟩
    have : NeZero ℓ := ⟨(hS ℓ hℓ).ne_zero⟩
    rw [card_not_badGL2_prime_eq, TauCeti.natCard_GL_fin_two, Nat.card_zmod]
    have h2 : 2 ≤ ℓ := (hS ℓ hℓ).two_le
    have hle : ℓ ^ 2 ≤ (ℓ - 1) ^ 2 * (ℓ * (ℓ + 1)) := by
      have : 1 ≤ ℓ - 1 := by omega
      have : 1 ≤ (ℓ - 1) ^ 2 := by nlinarith
      nlinarith
    rw [Nat.cast_sub hle, localDensity_def]
    have h2r : (2 : ℝ) ≤ ℓ := by exact_mod_cast h2
    have hℓ_r : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hS ℓ hℓ).ne_zero
    have hℓ1_r : (ℓ : ℝ) - 1 ≠ 0 := by linarith
    have hℓp_r : (ℓ : ℝ) + 1 ≠ 0 := by linarith
    have hsub1 : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    push_cast
    rw [hsub1]
    field_simp [hℓ_r, hℓ1_r, hℓp_r]
  exact hval ▸ hdens

end ChebotarevBridge

/-! ### 2. Adelic Lifting and Exact Mod-`Π` Galois Images for Serre Curves -/

section GaloisImages

private def glOfPadicPiG (f : ∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ]) :
    GL (Fin 2) (Additive zHat.{0}) :=
  Matrix.GeneralLinearGroup.mapEquiv (Fin 2) zHat.ringEquivPiPadicInt.{0}.symm
    ((Matrix.GeneralLinearGroup.piEquiv (n := Fin 2)
      (R := fun ℓ : Nat.Primes ↦ ℤ_[ℓ])).symm f)

private theorem component_glOfPadicPiG (f : ∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ])
    {p : ℕ} [Fact p.Prime] :
    Matrix.GeneralLinearGroup.map (zHat.component.{0} p) (glOfPadicPiG f) = f ⟨p, Fact.out⟩ := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  simp only [glOfPadicPiG, Matrix.GeneralLinearGroup.map_apply,
    Matrix.GeneralLinearGroup.coe_mapEquiv_apply, RingEquiv.mapMatrix_apply, Matrix.map_apply]
  exact zHat.component_ringEquivPiPadicInt_symm.{0}
    (fun q : Nat.Primes ↦ (f q) i j) ⟨p, Fact.out⟩

private theorem castHom_map_glOfPadicPiG_primePow (f : ∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ])
    {N p k : ℕ} [NeZero N] [Fact p.Prime] (hpk : p ^ k ∣ N) :
    Matrix.GeneralLinearGroup.map (ZMod.castHom hpk (ZMod (p ^ k)))
        (Matrix.GeneralLinearGroup.map (zHatToZMod N) (glOfPadicPiG f)) =
      Matrix.GeneralLinearGroup.map (PadicInt.toZModPow k) (f ⟨p, Fact.out⟩) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  simp only [Matrix.GeneralLinearGroup.map_apply, ZMod.castHom_apply]
  rw [zHatToZMod_def]
  change ZMod.cast (zHat.toZMod.{0} ⟨N, NeZero.pos N⟩ ((glOfPadicPiG f) i j)) =
    PadicInt.toZModPow k ((f ⟨p, Fact.out⟩) i j)
  rw [zHat.cast_toZMod_eq_toZModPow_component ⟨N, NeZero.pos N⟩ hpk, ← component_glOfPadicPiG f]
  simp

private theorem map_zHatToZMod_prime_glOfPadicPiG (f : ∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ])
    {p : ℕ} [Fact p.Prime] [NeZero p] :
    Matrix.GeneralLinearGroup.map (zHatToZMod p) (glOfPadicPiG f) =
      Matrix.GeneralLinearGroup.map PadicInt.toZMod (f ⟨p, Fact.out⟩) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  simp only [Matrix.GeneralLinearGroup.map_apply]
  have hcomp : zHat.component.{0} p ((glOfPadicPiG f) i j) = (f ⟨p, Fact.out⟩) i j :=
    congrArg (fun M : GL (Fin 2) ℤ_[p] ↦ M i j) (component_glOfPadicPiG f)
  have hcast :
      (ZMod.cast (zHat.toZMod.{0} ⟨p ^ 1, pow_pos (Fact.out : p.Prime).pos 1⟩
        ((glOfPadicPiG f) i j)) : ZMod p) =
      zHat.toZMod.{0} ⟨p, NeZero.pos p⟩ ((glOfPadicPiG f) i j) :=
    zHat.cast_toZMod (m := ⟨p, NeZero.pos p⟩)
      (n := ⟨p ^ 1, pow_pos (Fact.out : p.Prime).pos 1⟩) (by simp) _
  rw [zHatToZMod_def, ← PadicInt.cast_toZModPow_eq_toZMod (p := p) one_ne_zero,
    ← hcomp, zHat.toZModPow_component p 1]
  exact hcast.symm

private theorem castHom_map_zHatToZMod_prime (f : ∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ])
    {N p : ℕ} [NeZero N] [Fact p.Prime] [NeZero p] (hpN : p ∣ N) :
    Matrix.GeneralLinearGroup.map (ZMod.castHom hpN (ZMod p))
        (Matrix.GeneralLinearGroup.map (zHatToZMod N) (glOfPadicPiG f)) =
      Matrix.GeneralLinearGroup.map PadicInt.toZMod (f ⟨p, Fact.out⟩) := by
  rw [← MonoidHom.comp_apply (Matrix.GeneralLinearGroup.map _),
    ← Matrix.GeneralLinearGroup.map_comp, zHatToZMod_def]
  have hcast :
      (ZMod.castHom hpN (ZMod p)).comp (zHat.toZMod.{0} ⟨N, NeZero.pos N⟩) =
        zHat.toZMod.{0} ⟨p, NeZero.pos p⟩ :=
    zHat.castHom_comp_toZMod (m := ⟨p, NeZero.pos p⟩) (n := ⟨N, NeZero.pos N⟩) hpN
  rw [hcast, ← zHatToZMod_def]
  exact map_zHatToZMod_prime_glOfPadicPiG f

private theorem liftGL_ZMod_prime (p : ℕ) [Fact p.Prime] (M : GL (Fin 2) (ZMod p)) :
    ∃ B : GL (Fin 2) ℤ_[p], Matrix.GeneralLinearGroup.map PadicInt.toZMod B = M := by
  let A : Matrix (Fin 2) (Fin 2) ℤ_[p] := Matrix.of fun i j ↦ ((M.1 i j).val : ℤ_[p])
  have hAmap : A.map PadicInt.toZMod = M.1 := by ext i j; simp [A]
  have hdet_ne : PadicInt.toZMod A.det ≠ 0 := by
    rw [RingHom.map_det]
    change (A.map PadicInt.toZMod).det ≠ 0
    rw [hAmap]; exact M.det_ne_zero
  have hndvd : ¬ (p : ℤ_[p]) ∣ A.det := by rwa [← PadicInt.toZMod_eq_zero_iff_dvd]
  have hnorm_ge : 1 ≤ ‖A.det‖ := by
    by_contra hlt; rw [not_le] at hlt; exact hndvd ((PadicInt.norm_lt_one_iff_dvd _).mp hlt)
  refine ⟨Matrix.GeneralLinearGroup.mk'' A
    (PadicInt.isUnit_iff.mpr (le_antisymm (PadicInt.norm_le_one _) hnorm_ge)), ?_⟩
  apply Matrix.GeneralLinearGroup.ext
  intro i j; simp [Matrix.GeneralLinearGroup.map_apply, A]

theorem exists_unit_neg_one_of_isPrimitive {N : ℕ} [NeZero N] (hN : N ≠ 1)
    {χ : DirichletCharacter ℤ N} (hχ : χ.IsPrimitive)
    (hquad : ∀ u : (ZMod N)ˣ, χ.toUnitHom u = 1 ∨ χ.toUnitHom u = -1) :
    ∃ ω : (ZMod N)ˣ, χ.toUnitHom ω = -1 := by
  have hne1 : χ ≠ 1 := fun h ↦ hN ((hχ.eq_one_iff).mp h)
  have hex : ∃ x : ZMod N, χ x ≠ (1 : DirichletCharacter ℤ N) x := by
    by_contra h; push Not at h; exact hne1 (DFunLike.ext _ _ h)
  obtain ⟨x, hx⟩ := hex
  have hux : IsUnit x := by
    by_contra hnu; rw [MulChar.map_nonunit _ hnu, MulChar.map_nonunit _ hnu] at hx; exact hx rfl
  obtain ⟨u, rfl⟩ := hux
  refine ⟨u, ?_⟩
  rcases hquad u with hu | hu
  · exfalso; apply hx
    have h1 := congrArg (fun z : ℤˣ ↦ (z : ℤ)) hu
    rw [MulChar.coe_toUnitHom] at h1
    simp [h1]
  · exact hu

private def diagGL2 {R : Type*} [CommRing R] (u : Rˣ) : GL (Fin 2) R where
  val := Matrix.of fun i j : Fin 2 ↦ if i = j then if i = 0 then (u : R) else 1 else 0
  inv := Matrix.of fun i j : Fin 2 ↦ if i = j then if i = 0 then (u⁻¹ : Rˣ) else 1 else 0
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private theorem det_diagGL2 {R : Type*} [CommRing R] (u : Rˣ) : (diagGL2 u).det = u := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]; simp [diagGL2]

private theorem map_diagGL2 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (u : Rˣ) :
    Matrix.GeneralLinearGroup.map f (diagGL2 u) = diagGL2 (Units.map f.toMonoidHom u) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j; fin_cases i <;> fin_cases j <;> simp [diagGL2]

private def transvectionGL2G (R : Type*) [CommRing R] : GL (Fin 2) R where
  val := Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then (0 : R) else 1
  inv := Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 1 then (-1 : R) else if i = j then 1 else 0
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private theorem map_transvectionGL2G {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    Matrix.GeneralLinearGroup.map f (transvectionGL2G R) = transvectionGL2G S := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j; fin_cases i <;> fin_cases j <;> simp [transvectionGL2G]

theorem zmod2_unit_eq_one (u : (ZMod 2)ˣ) : u = 1 := by
  apply Units.ext
  have hlt : (u : ZMod 2).val < 2 := (u : ZMod 2).val_lt
  have hnz : (u : ZMod 2).val ≠ 0 := fun h0 ↦ u.ne_zero (ZMod.val_injective 2 h0)
  have hv1 : (u : ZMod 2).val = 1 := by omega
  exact ZMod.val_injective 2 hv1

private theorem sgnGL2F2_transvectionGL2G : sgnGL2F2 (transvectionGL2G (ZMod 2)) = -1 := by
  let v0 : {v : Fin 2 → ZMod 2 // v ≠ 0} :=
    ⟨fun i ↦ if i = 0 then 1 else 0, fun h ↦ by simpa using congrFun h 0⟩
  let v1 : {v : Fin 2 → ZMod 2 // v ≠ 0} :=
    ⟨fun i ↦ if i = 1 then 1 else 0, fun h ↦ by simpa using congrFun h 1⟩
  let v2 : {v : Fin 2 → ZMod 2 // v ≠ 0} :=
    ⟨fun _ ↦ 1, fun h ↦ by simpa using congrFun h 0⟩
  have h12 : v1 ≠ v2 := fun h ↦ by simpa [v1, v2] using congrFun (congrArg Subtype.val h) 0
  have h01 : v0 ≠ v1 := fun h ↦ by simpa [v0, v1] using congrFun (congrArg Subtype.val h) 0
  have h02 : v0 ≠ v2 := fun h ↦ by simpa [v0, v2] using congrFun (congrArg Subtype.val h) 1
  have hperm : nonzeroVecPerm (transvectionGL2G (ZMod 2)) = Equiv.swap v1 v2 := by
    ext v i
    have h20 : (2 : ZMod 2) = 0 := by decide
    have hcases : v = v0 ∨ v = v1 ∨ v = v2 := by
      rcases v with ⟨f, hf⟩
      have hc (z : ZMod 2) : z = 0 ∨ z = 1 := by
        have hlt := z.val_lt
        rcases (by omega : z.val = 0 ∨ z.val = 1) with h | h
        · left; exact ZMod.val_injective 2 h
        · right; exact ZMod.val_injective 2 h
      rcases hc (f 0) with h0 | h0 <;> rcases hc (f 1) with h1 | h1
      · exfalso; apply hf; ext j; fin_cases j <;> assumption
      · right; left; apply Subtype.ext; ext j; fin_cases j <;> simp [v1, h0, h1]
      · left; apply Subtype.ext; ext j; fin_cases j <;> simp [v0, h0, h1]
      · right; right; apply Subtype.ext; ext j; fin_cases j <;> simp [v2, h0, h1]
    rcases hcases with rfl | rfl | rfl
    · rw [Equiv.swap_apply_of_ne_of_ne h01 h02]
      fin_cases i <;> simp [transvectionGL2G, Matrix.mulVec, dotProduct, v0]
    · rw [Equiv.swap_apply_left]
      fin_cases i <;> simp [transvectionGL2G, Matrix.mulVec, dotProduct, v1, v2]
    · rw [Equiv.swap_apply_right]
      fin_cases i
      · simp [transvectionGL2G, Matrix.mulVec, dotProduct, v1, v2, h20]
      · simp [transvectionGL2G, Matrix.mulVec, dotProduct, v1, v2]
  rw [sgnGL2F2_apply, hperm, Equiv.Perm.sign_swap h12]

theorem serreChar_unit_quad (E : WeierstrassCurve ℚ) [E.IsElliptic] {Q : ℕ}
    (hQ : Q ∥ (quadDiscr E).natAbs) (u : (ZMod Q)ˣ) :
    (DirichletCharacter.exactDivisorFst hQ (serreChar E)).toUnitHom u = 1 ∨
      (DirichletCharacter.exactDivisorFst hQ (serreChar E)).toUnitHom u = -1 := by
  have hval : ((DirichletCharacter.exactDivisorFst hQ (serreChar E)).toUnitHom u : ℤ) =
      serreChar E (hQ.unitsEquivProd.symm (u, 1) : ZMod (quadDiscr E).natAbs) := by
    rw [MulChar.coe_toUnitHom, DirichletCharacter.exactDivisorFst_apply_unit]
  have hq := TauCeti.Multiquadratic.fundamentalDiscriminantChar_isQuadratic
    (isFundamentalDiscr_quadDiscr E) (hQ.unitsEquivProd.symm (u, 1) : ZMod (quadDiscr E).natAbs)
  rw [← serreChar_def E] at hq
  rcases hq with h | h | h
  · exfalso
    rw [← hval] at h
    exact (Units.ne_zero _) h
  · left; exact Units.ext (hval.trans h)
  · right; exact Units.ext (hval.trans h)

private lemma serreChar_exactDivisor_mul_diag (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {Q : ℕ} (hQD : Q ∥ (quadDiscr E).natAbs)
    (M₀ M₁ : GL (Fin 2) (ZMod (quadDiscr E).natAbs))
    (ω : (ZMod Q)ˣ)
    (h_fst : ZMod.unitsMap hQD.dvd M₁.det = ω * ZMod.unitsMap hQD.dvd M₀.det)
    (h_snd : ZMod.unitsMap (Nat.div_dvd_of_dvd hQD.dvd) M₁.det =
      ZMod.unitsMap (Nat.div_dvd_of_dvd hQD.dvd) M₀.det) :
    (serreChar E).toUnitHom M₁.det =
      (DirichletCharacter.exactDivisorFst hQD (serreChar E)).toUnitHom ω *
        (serreChar E).toUnitHom M₀.det := by
  let χ := serreChar E
  have hsplit := DirichletCharacter.eq_changeLevel_exactDivisorFst_mul_snd hQD χ
  have heval (u : (ZMod (quadDiscr E).natAbs)ˣ) :
      χ.toUnitHom u =
        (DirichletCharacter.exactDivisorFst hQD χ).toUnitHom (ZMod.unitsMap hQD.dvd u) *
        (DirichletCharacter.exactDivisorSnd hQD χ).toUnitHom
          (ZMod.unitsMap (Nat.div_dvd_of_dvd hQD.dvd) u) := by
    apply Units.ext
    have h := congrArg (fun ψ : DirichletCharacter ℤ (quadDiscr E).natAbs ↦ ψ (u : ZMod _)) hsplit
    rw [MulChar.mul_apply, ← MulChar.coe_toUnitHom, ← MulChar.coe_toUnitHom,
      ← MulChar.coe_toUnitHom, DirichletCharacter.changeLevel_toUnitHom,
      DirichletCharacter.changeLevel_toUnitHom] at h
    exact h
  rw [heval M₁.det, heval M₀.det, h_fst, h_snd, map_mul]
  dsimp only [χ]
  ac_rfl

private lemma map_zHatToZMod_finset_eq_map (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime)
    [NeZero (∏ ℓ ∈ S, ℓ)] (B₁ B₀ : ∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ])
    (h : ∀ ℓ : S, ∀ [Fact ℓ.1.Prime],
      Matrix.GeneralLinearGroup.map PadicInt.toZMod (B₁ ⟨ℓ.1, hS ℓ.1 ℓ.2⟩) =
        Matrix.GeneralLinearGroup.map PadicInt.toZMod (B₀ ⟨ℓ.1, hS ℓ.1 ℓ.2⟩)) :
    Matrix.GeneralLinearGroup.map (zHatToZMod (∏ ℓ ∈ S, ℓ)) (glOfPadicPiG B₁) =
      Matrix.GeneralLinearGroup.map (zHatToZMod (∏ ℓ ∈ S, ℓ)) (glOfPadicPiG B₀) := by
  apply (prodPrimeFinsetEquiv S hS).injective
  ext1 ℓ
  have hℓ_pr := hS ℓ.1 ℓ.2
  have : Fact ℓ.1.Prime := ⟨hℓ_pr⟩
  have : NeZero ℓ.1 := ⟨hℓ_pr.ne_zero⟩
  have hℓN : ℓ.1 ∣ ∏ q ∈ S, q := Finset.dvd_prod_of_mem id ℓ.2
  rw [prodPrimeFinsetEquiv_apply, prodPrimeFinsetEquiv_apply,
    castHom_map_zHatToZMod_prime B₁ hℓN, castHom_map_zHatToZMod_prime B₀ hℓN]
  exact h ℓ

private theorem exists_padic_lift_mod_finset (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime)
    [NeZero (∏ ℓ ∈ S, ℓ)] (M : GL (Fin 2) (ZMod (∏ ℓ ∈ S, ℓ))) :
    ∃ B₀ : ∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ],
      (∀ ℓ : Nat.Primes, ℓ.1 ∉ S → B₀ ℓ = 1) ∧
      Matrix.GeneralLinearGroup.map (zHatToZMod (∏ ℓ ∈ S, ℓ)) (glOfPadicPiG B₀) = M := by
  let N := ∏ ℓ ∈ S, ℓ
  have hB_lift : ∀ ℓ : Nat.Primes, ∃ B : GL (Fin 2) ℤ_[ℓ],
      (ℓ.1 ∉ S → B = 1) ∧
      ∀ hmem : ℓ.1 ∈ S, ∀ hℓ : ℓ.1 ∣ N,
        Matrix.GeneralLinearGroup.map PadicInt.toZMod B =
          Matrix.GeneralLinearGroup.map (ZMod.castHom hℓ (ZMod ℓ.1)) M := by
    intro ℓ
    by_cases hmem : ℓ.1 ∈ S
    · have : Fact ℓ.1.Prime := ⟨ℓ.2⟩
      have hℓN : ℓ.1 ∣ N := Finset.dvd_prod_of_mem id hmem
      obtain ⟨B, hB⟩ := liftGL_ZMod_prime ℓ.1
        (Matrix.GeneralLinearGroup.map (ZMod.castHom hℓN (ZMod ℓ.1)) M)
      refine ⟨B, fun hn ↦ absurd hmem hn, fun _ hℓ' ↦ ?_⟩
      exact hB
    · exact ⟨1, fun _ ↦ rfl, fun h ↦ absurd h hmem⟩
  refine ⟨fun ℓ ↦ Classical.choose (hB_lift ℓ),
    fun ℓ hn ↦ (Classical.choose_spec (hB_lift ℓ)).1 hn, ?_⟩
  apply (prodPrimeFinsetEquiv S hS).injective
  ext1 ℓ
  have hℓ_pr := hS ℓ.1 ℓ.2
  have : Fact ℓ.1.Prime := ⟨hℓ_pr⟩
  have : NeZero ℓ.1 := ⟨hℓ_pr.ne_zero⟩
  have hℓN : ℓ.1 ∣ N := Finset.dvd_prod_of_mem id ℓ.2
  rw [prodPrimeFinsetEquiv_apply, prodPrimeFinsetEquiv_apply,
    castHom_map_zHatToZMod_prime _ hℓN]
  exact (Classical.choose_spec (hB_lift ⟨ℓ.1, hℓ_pr⟩)).2 ℓ.2 hℓN

private theorem mem_range_galRepMod_of_padic_perturb (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hserre : IsSerreCurve E) (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) [NeZero (∏ ℓ ∈ S, ℓ)]
    (M : GL (Fin 2) (ZMod (∏ ℓ ∈ S, ℓ)))
    (q : ℕ) (hq : q.Prime) (hk_pos : 1 ≤ (quadDiscr E).natAbs.factorization q)
    (hq_compat : q ∈ S → q = 2) :
    M ∈ (galRepMod E (∏ ℓ ∈ S, ℓ)).range := by
  classical
  let N := ∏ ℓ ∈ S, ℓ
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨B₀, _, hM₀_mod⟩ := exists_padic_lift_mod_finset S hS M
  let M₀ := glOfPadicPiG B₀
  by_cases hmem₀ : M₀ ∈ serreSubgroup E
  · rw [isSerreCurve_def] at hserre
    obtain ⟨σ, hσ⟩ := hserre.symm ▸ hmem₀
    refine ⟨σ, ?_⟩
    rw [galRepMod_eq_map_galRepAdelic, MonoidHom.comp_apply, hσ, hM₀_mod]
  · have hchar₀ : serreAdelicChar E M₀ = -1 := by
      rw [serreSubgroup_def, MonoidHom.mem_ker] at hmem₀
      rcases Int.units_eq_one_or (serreAdelicChar E M₀) with h1 | h1
      · exact absurd h1 hmem₀
      · exact h1
    let k := (quadDiscr E).natAbs.factorization q
    let Q := q ^ k
    have hQD : Q ∥ (quadDiscr E).natAbs := TauCeti.Nat.isExactDivisor_primePow
    have hQ_ne1 : Q ≠ 1 := by
      have h2Q : 2 ≤ Q := calc
        2 ≤ q := hq.two_le
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ k := Nat.pow_le_pow_right hq.pos hk_pos
      omega
    have : NeZero Q := ⟨hQD.ne_zero⟩
    let χQ := DirichletCharacter.exactDivisorFst hQD (serreChar E)
    have hχQ_prim : χQ.IsPrimitive := by
      rw [DirichletCharacter.isPrimitive_exactDivisorFst_iff,
        (DirichletCharacter.isPrimitive_def _).mp (isPrimitive_serreChar E)]
      exact hQD.dvd
    obtain ⟨ω, hω⟩ := exists_unit_neg_one_of_isPrimitive hQ_ne1 hχQ_prim (serreChar_unit_quad E hQD)
    obtain ⟨ω_hat, hω_hat⟩ := PadicInt.unitsToZModPow_surjective (p := q) k ω
    let q' : Nat.Primes := ⟨q, hq⟩
    let B₁ : ∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ] := fun ℓ ↦
      if h : ℓ = q' then h ▸ (diagGL2 ω_hat * B₀ q') else B₀ ℓ
    let M₁ := glOfPadicPiG B₁
    have hB₁_q : B₁ q' = diagGL2 ω_hat * B₀ q' := dite_eq_left (rfl : q' = q')
    have hB₁_ne : ∀ ℓ : Nat.Primes, ℓ ≠ q' → B₁ ℓ = B₀ ℓ := fun _ h ↦ dite_eq_right h
    have hM₁_2 : Matrix.GeneralLinearGroup.map (zHatToZMod 2) M₁ =
        Matrix.GeneralLinearGroup.map (zHatToZMod 2) M₀ := by
      have : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
      rw [map_zHatToZMod_prime_glOfPadicPiG B₁ (p := 2),
        map_zHatToZMod_prime_glOfPadicPiG B₀ (p := 2)]
      by_cases hq2 : q = 2
      · subst hq2
        have hB₁_2 : B₁ ⟨2, Fact.out⟩ = diagGL2 ω_hat * B₀ q' := hB₁_q
        rw [hB₁_2, map_mul, map_diagGL2,
          zmod2_unit_eq_one (Units.map PadicInt.toZMod.toMonoidHom ω_hat),
          show diagGL2 (1 : (ZMod 2)ˣ) = 1 from by
            apply Matrix.GeneralLinearGroup.ext; intro i j
            fin_cases i <;> fin_cases j <;> simp [diagGL2],
          one_mul]
      · have hne : (⟨2, Fact.out⟩ : Nat.Primes) ≠ q' := fun h ↦ hq2 (congrArg Subtype.val h).symm
        rw [hB₁_ne _ hne]
    have hM₁_mod : Matrix.GeneralLinearGroup.map (zHatToZMod N) M₁ = M := by
      rw [← hM₀_mod]
      refine map_zHatToZMod_finset_eq_map S hS B₁ B₀ fun ℓ _ ↦ ?_
      have hℓ_pr := hS ℓ.1 ℓ.2
      by_cases hℓq : ℓ.1 = q
      · rcases ℓ with ⟨ℓv, hℓm⟩
        dsimp only at hℓq ⊢
        have h2 : ℓv = 2 := hℓq ▸ hq_compat (hℓq ▸ hℓm)
        subst h2
        have hq2 : q = 2 := hℓq.symm
        subst hq2
        have hB₁_2 : B₁ ⟨2, hℓ_pr⟩ = diagGL2 ω_hat * B₀ q' := hB₁_q
        rw [hB₁_2, map_mul, map_diagGL2,
          zmod2_unit_eq_one (Units.map PadicInt.toZMod.toMonoidHom ω_hat),
          show diagGL2 (1 : (ZMod 2)ˣ) = 1 from by
            apply Matrix.GeneralLinearGroup.ext; intro i j
            fin_cases i <;> fin_cases j <;> simp [diagGL2],
          one_mul]
      · exact congrArg _ (hB₁_ne ⟨ℓ.1, hℓ_pr⟩ fun h ↦ hℓq (congrArg Subtype.val h))
    let D₀ := (Matrix.GeneralLinearGroup.map (zHatToZMod (quadDiscr E).natAbs) M₀).det
    let D₁ := (Matrix.GeneralLinearGroup.map (zHatToZMod (quadDiscr E).natAbs) M₁).det
    have hD_fst : ZMod.unitsMap hQD.dvd D₁ = ω * ZMod.unitsMap hQD.dvd D₀ := by
      have hmap (f : ∀ p : Nat.Primes, GL (Fin 2) ℤ_[p]) :
          ZMod.unitsMap hQD.dvd
              (Matrix.GeneralLinearGroup.map (zHatToZMod (quadDiscr E).natAbs)
                (glOfPadicPiG f)).det =
            PadicInt.unitsToZModPow k (f q').det := by
        have h1 : ZMod.unitsMap hQD.dvd
            (Matrix.GeneralLinearGroup.map (zHatToZMod (quadDiscr E).natAbs)
              (glOfPadicPiG f)).det =
            (Matrix.GeneralLinearGroup.map (ZMod.castHom hQD.dvd (ZMod Q))
              (Matrix.GeneralLinearGroup.map (zHatToZMod (quadDiscr E).natAbs)
                (glOfPadicPiG f))).det := by
          rw [Matrix.GeneralLinearGroup.map_det (ZMod.castHom hQD.dvd (ZMod Q))]
          apply Units.ext
          rfl
        rw [h1, castHom_map_glOfPadicPiG_primePow f hQD.dvd, Matrix.GeneralLinearGroup.map_det]
        apply Units.ext
        rw [PadicInt.coe_unitsToZModPow_apply, Units.coe_map, MonoidHom.coe_ofClass]
      rw [hmap B₁, hmap B₀, hB₁_q, map_mul, det_diagGL2, map_mul, hω_hat]
    have hD_snd : ZMod.unitsMap (Nat.div_dvd_of_dvd hQD.dvd) D₁ =
        ZMod.unitsMap (Nat.div_dvd_of_dvd hQD.dvd) D₀ := by
      apply ZMod.units_eq_of_forall_unitsMap_eq_of_prime_pow_dvd
      intro p r hp hr hpr
      have : Fact p.Prime := ⟨hp⟩
      have hpq : p ≠ q := by
        intro heq
        have hq_dvd_Q : q ∣ Q := dvd_pow_self q (by omega : k ≠ 0)
        have hq_dvd_div : q ∣ (quadDiscr E).natAbs / Q :=
          heq ▸ dvd_trans (dvd_pow_self p hr) hpr
        have hcop : Nat.Coprime q ((quadDiscr E).natAbs / Q) :=
          hQD.coprime.coprime_dvd_left hq_dvd_Q
        exact hq.ne_one (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd dvd_rfl hq_dvd_div))
      have hne : (⟨p, hp⟩ : Nat.Primes) ≠ q' := fun h ↦ hpq (congrArg Subtype.val h)
      have hprD : p ^ r ∣ (quadDiscr E).natAbs := dvd_trans hpr (Nat.div_dvd_of_dvd hQD.dvd)
      apply Units.ext
      rw [ZMod.unitsMap_val, ZMod.unitsMap_val, ZMod.unitsMap_val, ZMod.unitsMap_val]
      change ZMod.castHom hpr (ZMod (p ^ r))
          (ZMod.castHom (Nat.div_dvd_of_dvd hQD.dvd) (ZMod ((quadDiscr E).natAbs / Q))
            (D₁ : ZMod (quadDiscr E).natAbs)) =
        ZMod.castHom hpr (ZMod (p ^ r))
          (ZMod.castHom (Nat.div_dvd_of_dvd hQD.dvd) (ZMod ((quadDiscr E).natAbs / Q))
            (D₀ : ZMod (quadDiscr E).natAbs))
      rw [← RingHom.comp_apply, ZMod.castHom_comp, ← RingHom.comp_apply, ZMod.castHom_comp]
      change (Units.map (ZMod.castHom hprD (ZMod (p ^ r))).toMonoidHom D₁ : ZMod (p ^ r)) =
        (Units.map (ZMod.castHom hprD (ZMod (p ^ r))).toMonoidHom D₀ : ZMod (p ^ r))
      have hdet_eq (X : GL (Fin 2) (ZMod (quadDiscr E).natAbs)) :
          (Units.map (ZMod.castHom hprD (ZMod (p ^ r))).toMonoidHom X.det : ZMod (p ^ r)) =
            ((Matrix.GeneralLinearGroup.map (ZMod.castHom hprD (ZMod (p ^ r))) X).det :
              ZMod (p ^ r)) :=
        congrArg Units.val
          (Matrix.GeneralLinearGroup.map_det (ZMod.castHom hprD (ZMod (p ^ r))) X).symm
      dsimp only [D₁, D₀]
      rw [hdet_eq, hdet_eq]
      have hmap (f : ∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ]) :
          Matrix.GeneralLinearGroup.map (ZMod.castHom hprD (ZMod (p ^ r)))
              (Matrix.GeneralLinearGroup.map (zHatToZMod (quadDiscr E).natAbs)
                (glOfPadicPiG f)) =
            Matrix.GeneralLinearGroup.map (PadicInt.toZModPow r) (f ⟨p, hp⟩) :=
        castHom_map_glOfPadicPiG_primePow f hprD
      change (Matrix.GeneralLinearGroup.map (ZMod.castHom hprD (ZMod (p ^ r))) _).det.val =
        (Matrix.GeneralLinearGroup.map (ZMod.castHom hprD (ZMod (p ^ r))) _).det.val
      rw [hmap B₁, hmap B₀, hB₁_ne ⟨p, hp⟩ hne]
    have hdet_char := serreChar_exactDivisor_mul_diag E hQD _ _ ω hD_fst hD_snd
    have hM₁_mem : M₁ ∈ serreSubgroup E := by
      rw [serreSubgroup_def, MonoidHom.mem_ker, serreAdelicChar_apply, hM₁_2, hdet_char, hω]
      rw [serreAdelicChar_apply] at hchar₀
      have hchar₀' : (serreChar E).toUnitHom D₀ *
          sgnGL2F2 (Matrix.GeneralLinearGroup.map (zHatToZMod 2) M₀) = -1 := hchar₀
      rw [mul_assoc, hchar₀']
      decide
    rw [isSerreCurve_def] at hserre
    obtain ⟨σ, hσ⟩ := hserre.symm ▸ hM₁_mem
    refine ⟨σ, ?_⟩
    rw [galRepMod_eq_map_galRepAdelic, MonoidHom.comp_apply, hσ, hM₁_mod]

/-- Surjectivity of `galRepMod E (∏ ℓ ∈ S, ℓ)` for a Serre curve with `D ≡ 0 (mod 4)`
(`main.tex:563-576`). -/
theorem surjective_galRepMod_prod_of_mod_four_eq_zero (E : WeierstrassCurve ℚ)
    [E.IsElliptic] (hserre : IsSerreCurve E) (hD4 : quadDiscr E % 4 = 0)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) [NeZero (∏ ℓ ∈ S, ℓ)] :
    Function.Surjective (galRepMod E (∏ ℓ ∈ S, ℓ)) := by
  intro M
  have h4 : 4 ∣ (quadDiscr E).natAbs :=
    Int.natCast_dvd.mp (Int.dvd_of_emod_eq_zero hD4)
  have hk2 : 2 ≤ (quadDiscr E).natAbs.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (NeZero.ne (quadDiscr E).natAbs)).mp h4
  exact mem_range_galRepMod_of_padic_perturb E hserre S hS M 2 Nat.prime_two
    (by omega) (fun _ ↦ rfl)

theorem squarefree_natAbs_quadDiscr_of_mod_four_eq_one {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hD4 : D % 4 = 1) : Squarefree D.natAbs := by
  have hsfZ : Squarefree D := ((Int.isFundamentalDiscr_iff_squarefree.mp hD).resolve_right
    fun h ↦ by omega).2
  exact Int.squarefree_natAbs.mpr hsfZ

private lemma dvd_of_squarefree_of_forall_prime_dvd {m n : ℕ} (hm : Squarefree m) (hn : n ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ n) : m ∣ n := by
  have hm0 : m ≠ 0 := hm.ne_zero
  rw [← Nat.factorization_le_iff_dvd hm0 hn]
  intro p
  by_cases hp : p.Prime
  · by_cases hpm : p ∣ m
    · have hle := hm.natFactorization_le_one p
      have h1 : 1 ≤ n.factorization p := (hp.dvd_iff_one_le_factorization hn).mp (h p hp hpm)
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hpm]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime m hp]
    exact Nat.zero_le _

/-- Surjectivity of `galRepMod E (∏ ℓ ∈ S, ℓ)` for a Serre curve with `D ≡ 1 (mod 4)` and
`2D ∤ ∏_{ℓ ∈ S} ℓ` (`main.tex:577-586`). -/
theorem surjective_galRepMod_prod_of_mod_four_eq_one_not_dvd (E : WeierstrassCurve ℚ)
    [E.IsElliptic] (hserre : IsSerreCurve E) (hD4 : quadDiscr E % 4 = 1)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) [NeZero (∏ ℓ ∈ S, ℓ)]
    (hndvd : ¬ 2 * (quadDiscr E).natAbs ∣ ∏ ℓ ∈ S, ℓ) :
    Function.Surjective (galRepMod E (∏ ℓ ∈ S, ℓ)) := by
  classical
  let N := ∏ ℓ ∈ S, ℓ
  have hD_sf : Squarefree (quadDiscr E).natAbs :=
    squarefree_natAbs_quadDiscr_of_mod_four_eq_one (isFundamentalDiscr_quadDiscr E) hD4
  have h2_ndvd_D : ¬ 2 ∣ (quadDiscr E).natAbs := fun h2d ↦ by
    have : (2 : ℤ) ∣ quadDiscr E := Int.natCast_dvd.mpr h2d
    omega
  by_cases h2S : 2 ∈ S
  · have h2N : 2 ∣ N := Finset.dvd_prod_of_mem id h2S
    have hD_ndvd : ¬ (quadDiscr E).natAbs ∣ N := by
      intro hd
      apply hndvd
      have hcop : Nat.Coprime 2 (quadDiscr E).natAbs :=
        Nat.prime_two.coprime_iff_not_dvd.mpr h2_ndvd_D
      exact hcop.mul_dvd_of_dvd_of_dvd h2N hd
    have hex : ∃ q : ℕ, q.Prime ∧ q ∣ (quadDiscr E).natAbs ∧ ¬ q ∣ N := by
      by_contra hall
      push Not at hall
      exact hD_ndvd (dvd_of_squarefree_of_forall_prime_dvd hD_sf (NeZero.ne N) hall)
    obtain ⟨q, hq, hqD, hqN⟩ := hex
    have hq_notS : q ∉ S := fun hmem ↦ hqN (Finset.dvd_prod_of_mem id hmem)
    have hk_pos : 1 ≤ (quadDiscr E).natAbs.factorization q :=
      (hq.dvd_iff_one_le_factorization (NeZero.ne (quadDiscr E).natAbs)).mp hqD
    intro M
    exact mem_range_galRepMod_of_padic_perturb E hserre S hS M q hq hk_pos
      (fun hmem ↦ absurd hmem hq_notS)
  · intro M
    obtain ⟨B₀, _, hM₀_mod⟩ := exists_padic_lift_mod_finset S hS M
    let M₀ := glOfPadicPiG B₀
    by_cases hmem₀ : M₀ ∈ serreSubgroup E
    · rw [isSerreCurve_def] at hserre
      obtain ⟨σ, hσ⟩ := hserre.symm ▸ hmem₀
      refine ⟨σ, ?_⟩
      rw [galRepMod_eq_map_galRepAdelic, MonoidHom.comp_apply, hσ, hM₀_mod]
    · have hchar₀ : serreAdelicChar E M₀ = -1 := by
        rw [serreSubgroup_def, MonoidHom.mem_ker] at hmem₀
        rcases Int.units_eq_one_or (serreAdelicChar E M₀) with h1 | h1
        · exact absurd h1 hmem₀
        · exact h1
      let q2 : Nat.Primes := ⟨2, Nat.prime_two⟩
      let B₁ : ∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ] := fun ℓ ↦
        if h : ℓ = q2 then h ▸ (transvectionGL2G ℤ_[2] * B₀ q2) else B₀ ℓ
      let M₁ := glOfPadicPiG B₁
      have hB₁_2 : B₁ q2 = transvectionGL2G ℤ_[2] * B₀ q2 := dite_eq_left (rfl : q2 = q2)
      have hB₁_ne : ∀ ℓ : Nat.Primes, ℓ ≠ q2 → B₁ ℓ = B₀ ℓ := fun _ h ↦ dite_eq_right h
      have hM₁_mod : Matrix.GeneralLinearGroup.map (zHatToZMod N) M₁ = M := by
        rw [← hM₀_mod]
        refine map_zHatToZMod_finset_eq_map S hS B₁ B₀ fun ℓ _ ↦ ?_
        have hne : (⟨ℓ.1, hS ℓ.1 ℓ.2⟩ : Nat.Primes) ≠ q2 := fun h ↦ by
          have hv : ℓ.1 = 2 := congrArg Subtype.val h
          exact h2S (hv ▸ ℓ.2)
        rw [hB₁_ne _ hne]
      have hM₁_2 : sgnGL2F2 (Matrix.GeneralLinearGroup.map (zHatToZMod 2) M₁) =
          -sgnGL2F2 (Matrix.GeneralLinearGroup.map (zHatToZMod 2) M₀) := by
        have : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
        rw [map_zHatToZMod_prime_glOfPadicPiG B₁ (p := 2),
          map_zHatToZMod_prime_glOfPadicPiG B₀ (p := 2)]
        change sgnGL2F2 (Matrix.GeneralLinearGroup.map PadicInt.toZMod (B₁ q2)) =
          -sgnGL2F2 (Matrix.GeneralLinearGroup.map PadicInt.toZMod (B₀ q2))
        rw [hB₁_2, map_mul, map_transvectionGL2G, map_mul, sgnGL2F2_transvectionGL2G, neg_one_mul]
      have hM₁_D : Matrix.GeneralLinearGroup.map (zHatToZMod (quadDiscr E).natAbs) M₁ =
          Matrix.GeneralLinearGroup.map (zHatToZMod (quadDiscr E).natAbs) M₀ := by
        apply Matrix.GeneralLinearGroup.ext
        intro i j
        apply ZMod.eq_of_forall_cast_eq_of_prime_pow_dvd
        intro p r hp hr hpr
        have : Fact p.Prime := ⟨hp⟩
        have hp2 : p ≠ 2 := by
          intro h2
          subst h2
          exact h2_ndvd_D (dvd_trans (dvd_pow_self 2 hr) hpr)
        have hne : (⟨p, hp⟩ : Nat.Primes) ≠ q2 := fun h ↦ hp2 (congrArg Subtype.val h)
        have h1 := castHom_map_glOfPadicPiG_primePow B₁ hpr
        have h0 := castHom_map_glOfPadicPiG_primePow B₀ hpr
        have h1ij := congrArg (fun G : GL (Fin 2) (ZMod (p ^ r)) ↦ G i j) h1
        have h0ij := congrArg (fun G : GL (Fin 2) (ZMod (p ^ r)) ↦ G i j) h0
        simp only [Matrix.GeneralLinearGroup.map_apply, ZMod.castHom_apply] at h1ij h0ij
        rw [hB₁_ne ⟨p, hp⟩ hne] at h1ij
        exact h1ij.trans h0ij.symm
      have hM₁_mem : M₁ ∈ serreSubgroup E := by
        rw [serreSubgroup_def, MonoidHom.mem_ker, serreAdelicChar_apply, hM₁_D, hM₁_2]
        rw [serreAdelicChar_apply] at hchar₀
        rw [mul_neg, hchar₀]
        decide
      rw [isSerreCurve_def] at hserre
      obtain ⟨σ, hσ⟩ := hserre.symm ▸ hM₁_mem
      refine ⟨σ, ?_⟩
      rw [galRepMod_eq_map_galRepAdelic, MonoidHom.comp_apply, hσ, hM₁_mod]

/-- Exact image of `galRepMod E (∏ ℓ ∈ S, ℓ)` when `2 * |D| ∣ ∏_{ℓ ∈ S} ℓ` for a Serre curve
(`main.tex:588-589`). -/
theorem range_galRepMod_prod_of_mod_four_eq_one_dvd (E : WeierstrassCurve ℚ)
    [E.IsElliptic] (hserre : IsSerreCurve E)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) [NeZero (∏ ℓ ∈ S, ℓ)]
    (h2D : 2 * (quadDiscr E).natAbs ∣ ∏ ℓ ∈ S, ℓ) :
    let hDN : (quadDiscr E).natAbs ∣ ∏ ℓ ∈ S, ℓ := dvd_trans (dvd_mul_left _ _) h2D
    let h2N : 2 ∣ ∏ ℓ ∈ S, ℓ := dvd_trans (dvd_mul_right _ _) h2D
    (galRepMod E (∏ ℓ ∈ S, ℓ)).range = serreSubgroupMod E hDN h2N := by
  intro hDN h2N
  apply le_antisymm
  · rintro _ ⟨σ, rfl⟩
    rw [mem_serreSubgroupMod_iff]
    have hD' := DFunLike.congr_fun (galRepMod_comp_castHom E hDN) σ
    have h2' := DFunLike.congr_fun (galRepMod_comp_castHom E h2N) σ
    rw [MonoidHom.comp_apply] at hD' h2'
    rw [hD', h2']
    exact sgnGL2F2_eq_serreChar_det E σ
  · intro M hM
    rw [mem_serreSubgroupMod_iff] at hM
    obtain ⟨B₀, _, hM₀_mod⟩ := exists_padic_lift_mod_finset S hS M
    let M₀ := glOfPadicPiG B₀
    have hM₀_D : Matrix.GeneralLinearGroup.map (zHatToZMod (quadDiscr E).natAbs) M₀ =
        Matrix.GeneralLinearGroup.map (ZMod.castHom hDN (ZMod (quadDiscr E).natAbs)) M := by
      have hcast :
          (ZMod.castHom hDN (ZMod (quadDiscr E).natAbs)).comp (zHatToZMod (∏ ℓ ∈ S, ℓ)) =
            zHatToZMod (quadDiscr E).natAbs := by
        rw [zHatToZMod_def, zHatToZMod_def]
        exact zHat.castHom_comp_toZMod (m := (⟨(quadDiscr E).natAbs, NeZero.pos _⟩ : ℕ+))
          (n := (⟨∏ ℓ ∈ S, ℓ, NeZero.pos _⟩ : ℕ+)) hDN
      rw [← hM₀_mod, ← MonoidHom.comp_apply (Matrix.GeneralLinearGroup.map _),
        ← Matrix.GeneralLinearGroup.map_comp, hcast]
    have hM₀_2 : Matrix.GeneralLinearGroup.map (zHatToZMod 2) M₀ =
        Matrix.GeneralLinearGroup.map (ZMod.castHom h2N (ZMod 2)) M := by
      have hcast :
          (ZMod.castHom h2N (ZMod 2)).comp (zHatToZMod (∏ ℓ ∈ S, ℓ)) = zHatToZMod 2 := by
        rw [zHatToZMod_def, zHatToZMod_def]
        exact zHat.castHom_comp_toZMod (m := (⟨2, by decide⟩ : ℕ+))
          (n := (⟨∏ ℓ ∈ S, ℓ, NeZero.pos _⟩ : ℕ+)) h2N
      rw [← hM₀_mod, ← MonoidHom.comp_apply (Matrix.GeneralLinearGroup.map _),
        ← Matrix.GeneralLinearGroup.map_comp, hcast]
    have hM₀_mem : M₀ ∈ serreSubgroup E := by
      rw [mem_serreSubgroup_iff, hM₀_D, hM₀_2]
      exact hM
    rw [isSerreCurve_def] at hserre
    obtain ⟨σ, hσ⟩ := hserre.symm ▸ hM₀_mem
    refine ⟨σ, ?_⟩
    rw [galRepMod_eq_map_galRepAdelic, MonoidHom.comp_apply, hσ, hM₀_mod]

end GaloisImages

end

end

end Papers.arxiv_2111_02562
