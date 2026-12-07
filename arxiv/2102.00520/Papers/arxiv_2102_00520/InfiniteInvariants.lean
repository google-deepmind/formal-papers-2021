module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edileno de Almeida Santos, Sergio
   Rodrigues, "Positive characteristic Darboux-Jouanolou integrability of differential forms",
   arXiv:2102.00520v1, https://arxiv.org/abs/2102.00520v1, DOI:
   https://doi.org/10.1016/j.jpaa.2022.107195. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_00520.VectorFieldsAndInvariants

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Multiplicity
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Darboux–Jouanolou Theorem in Characteristic `0` and Infinite Invariant Hypersurfaces

Formalizes the characteristic-`0` Darboux–Jouanolou theorem (Theorem 5.3 / Theorem A,
`main.tex:158-161, 639-678`) and the infinite invariant hypersurface characterization
(Theorem 5.8, `main.tex:747-781`) inside `namespace Papers.arxiv_2102_00520`:

1. `theorem_infiniteInvariants_mp_charP`: in prime characteristic `p > 0`, a rational first
   integral of a polynomial `r`-form `ω` yields arbitrarily many pairwise distinct invariant
   irreducible polynomials.
2. `theorem_infiniteInvariants_mp_charZero`: the corresponding result in characteristic `0`.
3. `theorem_infiniteInvariants_mp` and `set_infinite_invariant_ideals_of_rationalFirstIntegral`:
   unconditional existence of infinitely many invariant irreducible polynomials (and principal
   invariant prime ideals) over an arbitrary field `K`.
4. `theorem_main_charZero`: characteristic-`0` Darboux–Jouanolou theorem (Theorem 5.3 / Theorem A,
   `main.tex:158-161, 639-678`): if `1 ≤ r`, `1 ≤ d`, `ω ∈ polyFormsOfDegree K n r d`, and
   `ω` admits `N + r + 1` pairwise distinct invariant irreducible polynomials with
   `N = Module.finrank K (polyFormsOfDegree K n (r + 1) (d - 1))`, then `ω` admits a rational
   first integral.
5. `theorem_infiniteInvariants_charZero`: full equivalence (Theorem 5.8, `main.tex:747-781`) over
   any characteristic-`0` field `K` and for all `n, r : ℕ`.
6. `theorem_infiniteInvariants_finite`: full equivalence (Theorem 5.8, `main.tex:747-781`) over
   any finite field `K` and for all `n, r : ℕ`.
7. `corollary_field_charZero`: characteristic-`0` vector-field Darboux–Jouanolou criterion
   (Corollary 5.4, `main.tex:693-699`).
8. `theorem_main2_charZero`: characteristic-`0` first-integral / integrating-factor criterion
   (Theorem 6.6 / Theorem B, `main.tex:181-183, 903-940`).
-/

public section

namespace Papers.arxiv_2102_00520

open MvPolynomial
open KaehlerDifferential (D deRhamDiff)

private lemma finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [Finset.sum_insert hx, Finsupp.add_apply, ih, Finset.sum_insert hx]

section PencilInvariance

private lemma alg_ne_zero {K : Type*} [Field K] {n : ℕ} {F : MvPolynomial (Fin n) K}
    (hF : F ≠ 0) :
    algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) F ≠ 0 :=
  fun h ↦ hF (IsFractionRing.injective (MvPolynomial (Fin n) K)
    (FractionRing (MvPolynomial (Fin n) K)) (by simpa using h))

private lemma exteriorPower_repr_smul {K : Type*} [Field K] {n r : ℕ}
    (b : Module.Basis (Set.powersetCard (Fin n) r) (MvPolynomial (Fin n) K)
      ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K]))
    (a : MvPolynomial (Fin n) K)
    (x : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K]))
    (s : Set.powersetCard (Fin n) r) :
    b.repr (a • x) s = a * b.repr x s := by
  have h := congrArg (fun f : Set.powersetCard (Fin n) r →₀ MvPolynomial (Fin n) K ↦ f s)
    (b.repr.map_smul a x)
  exact h.trans (Finsupp.smul_apply a (b.repr x) s)

private lemma rat_D_quot_rel {K : Type*} [Field K] {n : ℕ}
    (P Q : MvPolynomial (Fin n) K) (hQ0 : Q ≠ 0) :
    let S := FractionRing (MvPolynomial (Fin n) K)
    (algebraMap (MvPolynomial (Fin n) K) S Q) •
        D K S (algebraMap (MvPolynomial (Fin n) K) S P) -
      (algebraMap (MvPolynomial (Fin n) K) S P) •
        D K S (algebraMap (MvPolynomial (Fin n) K) S Q) =
      ((algebraMap (MvPolynomial (Fin n) K) S Q) ^ 2) •
        D K S (algebraMap (MvPolynomial (Fin n) K) S P /
          algebraMap (MvPolynomial (Fin n) K) S Q) := by
  intro S
  have hQS : algebraMap (MvPolynomial (Fin n) K) S Q ≠ 0 := alg_ne_zero hQ0
  have hdiv : algebraMap (MvPolynomial (Fin n) K) S P =
      (algebraMap (MvPolynomial (Fin n) K) S P / algebraMap (MvPolynomial (Fin n) K) S Q) *
        algebraMap (MvPolynomial (Fin n) K) S Q :=
    (div_mul_cancel₀ _ hQS).symm
  have hleib := congrArg (D K S) hdiv
  rw [Derivation.leibniz] at hleib
  have h1 := congrArg ((algebraMap (MvPolynomial (Fin n) K) S Q) • ·) hleib
  rw [smul_add, smul_smul, mul_div_cancel₀ _ hQS, smul_smul, ← sq] at h1
  exact sub_eq_of_eq_add' h1

private lemma coprime_wedge_D_eq {K : Type*} [Field K] {n r : ℕ}
    (ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K]))
    {P Q : MvPolynomial (Fin n) K} (hQ0 : Q ≠ 0)
    (hf : IsRationalFirstIntegral K n (toRatForm K n r ω)
      (algebraMap (MvPolynomial (Fin n) K) _ P / algebraMap (MvPolynomial (Fin n) K) _ Q)) :
    D K (FractionRing (MvPolynomial (Fin n) K))
        (algebraMap (MvPolynomial (Fin n) K) _ P / algebraMap (MvPolynomial (Fin n) K) _ Q) ≠ 0 ∧
      Q • ((ω : ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K]) *
            ExteriorAlgebra.ι (MvPolynomial (Fin n) K) (D K (MvPolynomial (Fin n) K) P)) =
        P • ((ω : ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K]) *
            ExteriorAlgebra.ι (MvPolynomial (Fin n) K) (D K (MvPolynomial (Fin n) K) Q)) := by
  let S := FractionRing (MvPolynomial (Fin n) K)
  let φ := IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K) S
  obtain ⟨hdf, hwedge⟩ := (isRationalFirstIntegral_iff K n).mp hf
  refine ⟨hdf, ?_⟩
  let xP : ↥(⋀[MvPolynomial (Fin n) K]^(r + 1) Ω[MvPolynomial (Fin n) K⁄K]) :=
    ⟨(ω : ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K]) *
        ExteriorAlgebra.ι (MvPolynomial (Fin n) K) (D K (MvPolynomial (Fin n) K) P),
      SetLike.mul_mem_graded ω.2 (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)⟩
  let xQ : ↥(⋀[MvPolynomial (Fin n) K]^(r + 1) Ω[MvPolynomial (Fin n) K⁄K]) :=
    ⟨(ω : ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K]) *
        ExteriorAlgebra.ι (MvPolynomial (Fin n) K) (D K (MvPolynomial (Fin n) K) Q),
      SetLike.mul_mem_graded ω.2 (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)⟩
  have hmapP : KaehlerDifferential.mapExterior φ (xP : ExteriorAlgebra _ _) =
      (toRatForm K n r ω : ExteriorAlgebra S Ω[S⁄K]) *
        ExteriorAlgebra.ι S (D K S (algebraMap (MvPolynomial (Fin n) K) S P)) := by
    rw [map_mul, KaehlerDifferential.mapExterior_ι, KaehlerDifferential.mapSemilinear_D,
      IsScalarTower.toAlgHom_apply, coe_toRatForm_apply]
  have hmapQ : KaehlerDifferential.mapExterior φ (xQ : ExteriorAlgebra _ _) =
      (toRatForm K n r ω : ExteriorAlgebra S Ω[S⁄K]) *
        ExteriorAlgebra.ι S (D K S (algebraMap (MvPolynomial (Fin n) K) S Q)) := by
    rw [map_mul, KaehlerDifferential.mapExterior_ι, KaehlerDifferential.mapSemilinear_D,
      IsScalarTower.toAlgHom_apply, coe_toRatForm_apply]
  have hzero : KaehlerDifferential.mapExterior φ
      ((Q • xP - P • xQ : ↥(⋀[MvPolynomial (Fin n) K]^(r + 1) Ω[MvPolynomial (Fin n) K⁄K])) :
        ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K]) = 0 := by
    rw [Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_smul, map_sub,
      KaehlerDifferential.mapExterior_smul, KaehlerDifferential.mapExterior_smul,
      IsScalarTower.toAlgHom_apply, IsScalarTower.toAlgHom_apply, hmapP, hmapQ,
      ← mul_smul_comm, ← mul_smul_comm, ← LinearMap.map_smul, ← LinearMap.map_smul,
      ← mul_sub, ← LinearMap.map_sub, rat_D_quot_rel P Q hQ0, LinearMap.map_smul,
      mul_smul_comm, hwedge, smul_zero]
  have hdiff : toRatForm K n (r + 1) (Q • xP - P • xQ) = 0 :=
    Subtype.ext ((coe_toRatForm_apply K n (Q • xP - P • xQ)).trans hzero)
  have hsub0 : Q • xP - P • xQ = 0 := by
    apply toRatForm_injective K n (r + 1)
    rw [hdiff, map_zero]
  exact congrArg Subtype.val (sub_eq_zero.mp hsub0)

private lemma coprime_wedge_D_setup {K : Type*} [Field K] {n r : ℕ}
    (ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K]))
    {P Q : MvPolynomial (Fin n) K} (hQ0 : Q ≠ 0)
    (hcop : ∀ π : MvPolynomial (Fin n) K, Irreducible π → ¬ (π ∣ P ∧ π ∣ Q))
    (hf : IsRationalFirstIntegral K n (toRatForm K n r ω)
      (algebraMap (MvPolynomial (Fin n) K) _ P / algebraMap (MvPolynomial (Fin n) K) _ Q)) :
    D K (FractionRing (MvPolynomial (Fin n) K))
        (algebraMap (MvPolynomial (Fin n) K) _ P / algebraMap (MvPolynomial (Fin n) K) _ Q) ≠ 0 ∧
      ∃ Θ : ↥(⋀[MvPolynomial (Fin n) K]^(r + 1) Ω[MvPolynomial (Fin n) K⁄K]),
        (ω : ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K]) *
          ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin n) K) P) =
          P • (Θ : ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K]) ∧
        (ω : ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K]) *
          ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin n) K) Q) =
          Q • (Θ : ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K]) := by
  obtain ⟨hdf, hcoe_eq⟩ := coprime_wedge_D_eq ω hQ0 hf
  have hP0 : P ≠ 0 := fun h0 ↦ hdf (by simp [h0])
  let ξP : ↥(⋀[MvPolynomial (Fin n) K]^(r + 1) Ω[MvPolynomial (Fin n) K⁄K]) :=
    ⟨(ω : ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K]) *
        ExteriorAlgebra.ι (MvPolynomial (Fin n) K) (D K (MvPolynomial (Fin n) K) P),
      SetLike.mul_mem_graded ω.2 (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)⟩
  let ξQ : ↥(⋀[MvPolynomial (Fin n) K]^(r + 1) Ω[MvPolynomial (Fin n) K⁄K]) :=
    ⟨(ω : ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K]) *
        ExteriorAlgebra.ι (MvPolynomial (Fin n) K) (D K (MvPolynomial (Fin n) K) Q),
      SetLike.mul_mem_graded ω.2 (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)⟩
  have hξ_eq : Q • ξP = P • ξQ := Subtype.ext hcoe_eq
  let b := (polyKaehlerBasis K n).exteriorPower (r + 1)
  have hrelPrime : IsRelPrime P Q :=
    WfDvdMonoid.isRelPrime_of_no_irreducible_factors (fun ⟨_, h⟩ ↦ hQ0 h)
      fun z hz hP hQ ↦ hcop z hz ⟨hP, hQ⟩
  have hdvd : ∀ s : Set.powersetCard (Fin n) (r + 1), P ∣ b.repr ξP s := fun s ↦ by
    have hs := congrArg (fun ξ ↦ b.repr ξ s) hξ_eq
    rw [exteriorPower_repr_smul b Q ξP s, exteriorPower_repr_smul b P ξQ s] at hs
    exact hrelPrime.dvd_of_dvd_mul_left ⟨b.repr ξQ s, hs⟩
  choose c hc using hdvd
  let Θ : ↥(⋀[MvPolynomial (Fin n) K]^(r + 1) Ω[MvPolynomial (Fin n) K⁄K]) :=
    b.repr.symm (Finsupp.equivFunOnFinite.symm c)
  have hξP_Θ : ξP = P • Θ := by
    apply b.repr.injective
    refine Finsupp.ext fun s ↦ ?_
    rw [exteriorPower_repr_smul b P Θ s, LinearEquiv.apply_symm_apply]
    exact hc s
  have hξQ_Θ : ξQ = Q • Θ := by
    have h1 : P • ξQ = P • (Q • Θ) := by
      rw [← hξ_eq, hξP_Θ, smul_comm]
    exact (smul_right_inj hP0).mp h1
  exact ⟨hdf, Θ, congrArg Subtype.val hξP_Θ, congrArg Subtype.val hξQ_Θ⟩

private lemma invariant_of_dvd_mul_not_dvd {K : Type*} [Field K] {n r : ℕ}
    (ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K]))
    {F π : MvPolynomial (Fin n) K} (hπ : Irreducible π) (hπF : π ∣ F)
    (hDπ : D K (MvPolynomial (Fin n) K) π ≠ 0)
    (hmult : ¬ ringChar K ∣ multiplicity π F)
    (hωF : ∃ Θ : ↥(⋀[MvPolynomial (Fin n) K]^(r + 1) Ω[MvPolynomial (Fin n) K⁄K]),
      (ω : ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K]) *
        ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin n) K) F) =
        F • (Θ : ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K])) :
    IsInvariantPoly K n ω π := by
  let R := MvPolynomial (Fin n) K
  obtain ⟨Θ, hΘ⟩ := hωF
  have hF0 : F ≠ 0 := fun h0 ↦ hmult (by rw [h0]; simp)
  have hfin : FiniteMultiplicity π F := FiniteMultiplicity.of_not_isUnit hπ.not_isUnit hF0
  set k := multiplicity π F
  have hk1 : 1 ≤ k := hfin.pow_dvd_iff_le_multiplicity.mp (by simpa using hπF)
  obtain ⟨B, hB⟩ := pow_multiplicity_dvd π F
  have hB0 : B ≠ 0 := fun h0 ↦ hF0 (by rw [hB, h0, mul_zero])
  have hπB : ¬ π ∣ B := fun ⟨Q, hQ⟩ ↦ by
    have hpow : π ^ (k + 1) ∣ F := ⟨Q, by rw [hB, hQ, pow_succ']; ring⟩
    have hle := hfin.pow_dvd_iff_le_multiplicity.mp hpow
    omega
  have hpow_split : π ^ k = π * π ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
  have hDF : D K R F = (π ^ (k - 1)) • (((k : R) * B) • D K R π + π • D K R B) := by
    have h1 : D K R F = D K R (π ^ k * B) := congrArg (D K R) hB
    rw [Derivation.leibniz, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul R k] at h1
    have hterm1 : B • (k : R) • π ^ (k - 1) • D K R π =
        (π ^ (k - 1)) • (((k : R) * B) • D K R π) := by
      rw [smul_smul, smul_smul, smul_smul]
      exact congrArg (· • D K R π) (by ring)
    have hterm2 : π ^ k • D K R B = (π ^ (k - 1)) • (π • D K R B) := by
      rw [hpow_split, mul_comm π (π ^ (k - 1)), ← smul_smul]
    rw [h1, hterm1, hterm2]
    have hcomm : (π ^ (k - 1)) • (π • D K R B) +
        (π ^ (k - 1)) • (((k : R) * B) • D K R π) =
        (π ^ (k - 1)) • (((k : R) * B) • D K R π + π • D K R B) := by
      rw [← smul_add, add_comm]
    exact hcomm
  have hwedge_eq : π ^ (k - 1) • (((k : R) * B) •
      ((ω : ExteriorAlgebra R Ω[R⁄K]) * ExteriorAlgebra.ι R (D K R π)) +
      π • ((ω : ExteriorAlgebra R Ω[R⁄K]) * ExteriorAlgebra.ι R (D K R B))) =
      π ^ (k - 1) • ((π * B) • (Θ : ExteriorAlgebra R Ω[R⁄K])) := by
    have h1 := hΘ
    rw [hDF, map_smul, map_add, map_smul, map_smul, mul_smul_comm, mul_add,
      mul_smul_comm, mul_smul_comm] at h1
    rw [h1, hB, hpow_split, smul_smul]
    exact congrArg (· • (Θ : ExteriorAlgebra R Ω[R⁄K])) (by ring)
  have hfree : Module.Free R (ExteriorAlgebra R Ω[R⁄K]) :=
    Module.Free.of_basis ((polyKaehlerBasis K n).ExteriorAlgebra)
  have hcancel : ((k : R) * B) • ((ω : ExteriorAlgebra R Ω[R⁄K]) * ExteriorAlgebra.ι R (D K R π)) +
      π • ((ω : ExteriorAlgebra R Ω[R⁄K]) * ExteriorAlgebra.ι R (D K R B)) =
      (π * B) • (Θ : ExteriorAlgebra R Ω[R⁄K]) :=
    smul_right_injective (ExteriorAlgebra R Ω[R⁄K]) (pow_ne_zero (k - 1) hπ.ne_zero) hwedge_eq
  let ξπ : ↥(⋀[R]^(r + 1) Ω[R⁄K]) :=
    ⟨(ω : ExteriorAlgebra R Ω[R⁄K]) * ExteriorAlgebra.ι R (D K R π),
      SetLike.mul_mem_graded ω.2 (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)⟩
  let ξB : ↥(⋀[R]^(r + 1) Ω[R⁄K]) :=
    ⟨(ω : ExteriorAlgebra R Ω[R⁄K]) * ExteriorAlgebra.ι R (D K R B),
      SetLike.mul_mem_graded ω.2 (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)⟩
  have hsub_eq : ((k : R) * B) • ξπ = π • (B • Θ - ξB) := by
    apply Subtype.ext
    rw [Submodule.coe_smul, Submodule.coe_smul, Submodule.coe_sub, Submodule.coe_smul]
    have h2 : ((k : R) * B) • (ξπ : ExteriorAlgebra R Ω[R⁄K]) +
        π • (ξB : ExteriorAlgebra R Ω[R⁄K]) =
        π • (B • (Θ : ExteriorAlgebra R Ω[R⁄K])) := by
      simpa [ξπ, ξB, smul_smul, mul_comm π B] using hcancel
    rw [smul_sub]
    exact eq_sub_of_add_eq h2
  have hkK : (k : K) ≠ 0 := fun hk0 ↦ hmult ((ringChar.spec K k).mp hk0)
  let b := (polyKaehlerBasis K n).exteriorPower (r + 1)
  have hdvd : ∀ s : Set.powersetCard (Fin n) (r + 1), π ∣ b.repr ξπ s := fun s ↦ by
    have hs := congrArg (fun ξ ↦ b.repr ξ s) hsub_eq
    rw [map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul,
      smul_eq_mul] at hs
    have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ
    have hmul_dvd : π ∣ ((k : R) * B) * b.repr ξπ s := ⟨b.repr (B • Θ - ξB) s, hs⟩
    have hnkB : ¬ π ∣ (k : R) * B := by
      intro hd
      rcases hprime.dvd_or_dvd hd with hpk | hpB
      · have hu : IsUnit (k : R) := by
          rw [show (k : R) = MvPolynomial.C (k : K) by simp]
          exact IsUnit.map (MvPolynomial.C : K →+* R) (Ne.isUnit hkK)
        exact hπ.not_isUnit (isUnit_of_dvd_unit hpk hu)
      · exact hπB hpB
    exact (hprime.dvd_or_dvd hmul_dvd).resolve_left hnkB
  choose c hc using hdvd
  let Θπ : ↥(⋀[R]^(r + 1) Ω[R⁄K]) := b.repr.symm (Finsupp.equivFunOnFinite.symm c)
  have hξπ_eq : ξπ = π • Θπ := by
    apply b.repr.injective
    refine Finsupp.ext fun s ↦ ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, LinearEquiv.apply_symm_apply]
    exact hc s
  exact (isInvariantPoly_iff K n).mpr ⟨hDπ, Θπ, congrArg Subtype.val hξπ_eq⟩

end PencilInvariance

section InfiniteInvariantsForward

/-- In prime characteristic `p > 0`, if a polynomial `r`-form `ω` admits a rational first
integral, then `ω` admits arbitrarily many pairwise distinct invariant irreducible polynomials
(Theorem 5.8, `main.tex:747-781`, forward direction). -/
theorem theorem_infiniteInvariants_mp_charP (K : Type*) [Field K] {n r p : ℕ}
    [Fact p.Prime] [CharP K p]
    (ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K]))
    (hInt : ∃ f : FractionRing (MvPolynomial (Fin n) K),
      IsRationalFirstIntegral K n (toRatForm K n r ω) f) :
    ∀ m : ℕ, ∃ F : Fin m → MvPolynomial (Fin n) K,
      Pairwise (fun i j ↦ DistinctIrreds K n (F i) (F j)) ∧
      (∀ i, Irreducible (F i)) ∧
      (∀ i, IsInvariantPoly K n ω (F i)) := by
  let R := MvPolynomial (Fin n) K
  let S := FractionRing R
  obtain ⟨f, hf⟩ := hInt
  obtain ⟨P, Q, hQ0, rfl⟩ := frac_surj K n f
  obtain ⟨G, P₀, Q₀, hG0, hQ₀, rfl, rfl, hcop⟩ :=
    exists_coprime_pair_mvPoly Q.totalDegree P Q le_rfl hQ0
  have hG_S : algebraMap R S G ≠ 0 := alg_ne_zero hG0
  have hf₀ : IsRationalFirstIntegral K n (toRatForm K n r ω)
      (algebraMap R S P₀ / algebraMap R S Q₀) := by
    rwa [map_mul, map_mul, mul_div_mul_left _ _ hG_S] at hf
  obtain ⟨hdf₀, Θ, hΘP, hΘQ⟩ := coprime_wedge_D_setup ω hQ₀ hcop hf₀
  obtain ⟨F_seq, lam, hlam, hIrr, hD, hdvd, hmult, hDist⟩ :=
    lemma_infiniteFactors_charP K hdf₀
  have hchar : ringChar K = p := ringChar.eq K p
  have hInv : ∀ k : ℕ, IsInvariantPoly K n ω (F_seq k) := fun k ↦ by
    have hmk : ¬ ringChar K ∣ multiplicity (F_seq k) (P₀ + lam k * Q₀) := by
      rw [hchar]
      exact hmult k
    refine invariant_of_dvd_mul_not_dvd ω (hIrr k) (hdvd k) (hD k) hmk ⟨Θ, ?_⟩
    have hDlam : D K R (lam k) = 0 := (D_poly_eq_zero_iff K n p (lam k)).mpr (hlam k)
    rw [map_add, Derivation.leibniz, hDlam, smul_zero, add_zero, map_add, LinearMap.map_smul,
      mul_add, mul_smul_comm, hΘP, hΘQ, smul_smul, add_smul]
  intro m
  exact ⟨fun i ↦ F_seq i.1, fun i j hij ↦ hDist (Fin.val_ne_of_ne hij),
    fun i ↦ hIrr i.1, fun i ↦ hInv i.1⟩

/-- In characteristic `0`, if a polynomial `r`-form `ω` admits a rational first integral, then
`ω` admits arbitrarily many pairwise distinct invariant irreducible polynomials
(Theorem 5.8, `main.tex:747-781`, forward direction). -/
theorem theorem_infiniteInvariants_mp_charZero (K : Type*) [Field K] [CharZero K] {n r : ℕ}
    (ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K]))
    (hInt : ∃ f : FractionRing (MvPolynomial (Fin n) K),
      IsRationalFirstIntegral K n (toRatForm K n r ω) f) :
    ∀ m : ℕ, ∃ F : Fin m → MvPolynomial (Fin n) K,
      Pairwise (fun i j ↦ DistinctIrreds K n (F i) (F j)) ∧
      (∀ i, Irreducible (F i)) ∧
      (∀ i, IsInvariantPoly K n ω (F i)) := by
  let R := MvPolynomial (Fin n) K
  let S := FractionRing R
  obtain ⟨f, hf⟩ := hInt
  obtain ⟨P, Q, hQ0, rfl⟩ := frac_surj K n f
  obtain ⟨G, P₀, Q₀, hG0, hQ₀, rfl, rfl, hcop⟩ :=
    exists_coprime_pair_mvPoly Q.totalDegree P Q le_rfl hQ0
  have hG_S : algebraMap R S G ≠ 0 := alg_ne_zero hG0
  have hf₀ : IsRationalFirstIntegral K n (toRatForm K n r ω)
      (algebraMap R S P₀ / algebraMap R S Q₀) := by
    rwa [map_mul, map_mul, mul_div_mul_left _ _ hG_S] at hf
  obtain ⟨hdf₀, Θ, hΘP, hΘQ⟩ := coprime_wedge_D_setup ω hQ₀ hcop hf₀
  obtain ⟨F_seq, c, hIrr, hD, hdvd, hne0, hDist⟩ :=
    lemma_infiniteFactors_charZero K hQ₀ hdf₀
  have hchar : ringChar K = 0 := ringChar.eq_zero
  have hInv : ∀ k : ℕ, IsInvariantPoly K n ω (F_seq k) := fun k ↦ by
    have hmult0 : ¬ ringChar K ∣ multiplicity (F_seq k) (P₀ + MvPolynomial.C (c k) * Q₀) := by
      rw [hchar, zero_dvd_iff]
      have hfin : FiniteMultiplicity (F_seq k) (P₀ + MvPolynomial.C (c k) * Q₀) :=
        FiniteMultiplicity.of_not_isUnit (hIrr k).not_isUnit (hne0 k)
      have hk1 : 1 ≤ multiplicity (F_seq k) (P₀ + MvPolynomial.C (c k) * Q₀) :=
        hfin.pow_dvd_iff_le_multiplicity.mp (by simpa using hdvd k)
      omega
    refine invariant_of_dvd_mul_not_dvd ω (hIrr k) (hdvd k) (hD k) hmult0 ⟨Θ, ?_⟩
    have hDC : D K R (MvPolynomial.C (c k)) = 0 := by
      rw [MvPolynomial.C_eq_algebraMap, Derivation.map_algebraMap]
    rw [map_add, Derivation.leibniz, hDC, smul_zero, add_zero, map_add, LinearMap.map_smul,
      mul_add, mul_smul_comm, hΘP, hΘQ, smul_smul, add_smul]
  intro m
  exact ⟨fun i ↦ F_seq i.1, fun i j hij ↦ hDist (Fin.val_ne_of_ne hij),
    fun i ↦ hIrr i.1, fun i ↦ hInv i.1⟩

/-- Over any field `K`, if a polynomial `r`-form `ω` admits a rational first integral, then `ω`
admits arbitrarily many pairwise distinct invariant irreducible polynomials
(Theorem 5.8, `main.tex:747-781`, forward direction). -/
theorem theorem_infiniteInvariants_mp (K : Type*) [Field K] {n r : ℕ}
    (ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K]))
    (hInt : ∃ f : FractionRing (MvPolynomial (Fin n) K),
      IsRationalFirstIntegral K n (toRatForm K n r ω) f) :
    ∀ m : ℕ, ∃ F : Fin m → MvPolynomial (Fin n) K,
      Pairwise (fun i j ↦ DistinctIrreds K n (F i) (F j)) ∧
      (∀ i, Irreducible (F i)) ∧
      (∀ i, IsInvariantPoly K n ω (F i)) := by
  obtain ⟨p, hp⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with hp_prime | rfl
  · have : Fact p.Prime := ⟨hp_prime⟩
    exact theorem_infiniteInvariants_mp_charP K ω hInt
  · have : CharZero K := CharP.charP_to_charZero K
    exact theorem_infiniteInvariants_mp_charZero K ω hInt

/-- Over any field `K`, if a polynomial `r`-form `ω` admits a rational first integral, then the
set of principal ideals generated by invariant irreducible polynomials of `ω` is infinite
(Theorem 5.8, `main.tex:747-750`). -/
theorem set_infinite_invariant_ideals_of_rationalFirstIntegral (K : Type*) [Field K] {n r : ℕ}
    (ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K]))
    (hInt : ∃ f : FractionRing (MvPolynomial (Fin n) K),
      IsRationalFirstIntegral K n (toRatForm K n r ω) f) :
    Set.Infinite { I : Ideal (MvPolynomial (Fin n) K) |
      ∃ F, Irreducible F ∧ IsInvariantPoly K n ω F ∧ I = Ideal.span {F} } := by
  classical
  have hall := theorem_infiniteInvariants_mp K ω hInt
  let S_id : Set (Ideal (MvPolynomial (Fin n) K)) :=
    { I | ∃ F, Irreducible F ∧ IsInvariantPoly K n ω F ∧ I = Ideal.span {F} }
  change S_id.Infinite
  intro hfin
  obtain ⟨F, hDist, hIrr, hInv⟩ := hall (hfin.toFinset.card + 1)
  let g : Fin (hfin.toFinset.card + 1) → Ideal (MvPolynomial (Fin n) K) :=
    fun i ↦ Ideal.span {F i}
  have hg_inj : Function.Injective g := by
    intro i j hij
    by_contra hne
    have hassoc : Associated (F i) (F j) :=
      Ideal.span_singleton_eq_span_singleton.mp hij
    exact (distinctIrreds_iff K n).mp (hDist hne) hassoc
  have hg_mem : ∀ i, g i ∈ hfin.toFinset :=
    fun i ↦ hfin.mem_toFinset.mpr ⟨F i, hIrr i, hInv i, rfl⟩
  have hle := Fintype.card_le_of_injective (fun i ↦ (⟨g i, hg_mem i⟩ : hfin.toFinset))
    (fun i j h ↦ hg_inj (congrArg Subtype.val h))
  simp only [Fintype.card_fin, Fintype.card_coe] at hle
  omega

end InfiniteInvariantsForward

section DarbouxJouanolouCharZero

private lemma finrank_ker_cofactorMap_ge {K : Type*} [Field K] {n r d : ℕ}
    (ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K]))
    (hω : ω ∈ polyFormsOfDegree K n r d)
    (m : ℕ) (F : Fin m → MvPolynomial (Fin n) K)
    (hInv : ∀ i, IsInvariantPoly K n ω (F i)) :
    m ≤ Module.finrank K (polyFormsOfDegree K n (r + 1) (d - 1)) +
      Module.finrank K
        (LinearMap.ker (LinearMap.lsum K (fun _ : Fin m ↦ K) K
          fun i ↦ LinearMap.id.smulRight
            (⟨cofactor K n ω (F i), cofactor_mem_polyFormsOfDegree K n hω (hInv i)⟩ :
              polyFormsOfDegree K n (r + 1) (d - 1)))) := by
  let V := polyFormsOfDegree K n (r + 1) (d - 1)
  let _ : Module.Finite K (MvPolynomial.restrictTotalDegree (Fin n) K (d - 1)) :=
    Module.Finite.of_basis (MvPolynomial.basisRestrictTotalDegree (Fin n) K (d - 1))
  let _ : Module.Finite K V :=
    Module.Finite.equiv (polyFormsOfDegreeEquiv K n (r + 1) (d - 1)).symm
  let T : (Fin m → K) →ₗ[K] V :=
    LinearMap.lsum K (fun _ : Fin m ↦ K) K fun i ↦
      LinearMap.id.smulRight
        (⟨cofactor K n ω (F i), cofactor_mem_polyFormsOfDegree K n hω (hInv i)⟩ : V)
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  have hdom : Module.finrank K (Fin m → K) = m := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have hrng : Module.finrank K T.range ≤ Module.finrank K V :=
    Submodule.finrank_le T.range
  change m ≤ Module.finrank K V + Module.finrank K T.ker
  omega

private lemma D_rat_X_zero_ne_zero (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    D K (FractionRing (MvPolynomial (Fin n) K))
      (algebraMap (MvPolynomial (Fin n) K) _ (X ⟨0, hn⟩)) ≠ 0 := by
  intro h0
  have h := congrArg (fun ξ ↦ (ratKaehlerBasis K n).repr ξ ⟨0, hn⟩) h0
  rw [← ratKaehlerBasis_apply, Module.Basis.repr_self, Finsupp.single_eq_same, map_zero,
    Finsupp.zero_apply] at h
  exact one_ne_zero h

private lemma exists_rationalFirstIntegral_of_gt_dim {K : Type*} [Field K] {n r : ℕ}
    (hn : 1 ≤ n) (hr : n < r)
    (ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K])) :
    ∃ f : FractionRing (MvPolynomial (Fin n) K),
      IsRationalFirstIntegral K n (toRatForm K n r ω) f := by
  let R := MvPolynomial (Fin n) K
  let S := FractionRing R
  have hω0 : ω = 0 := by
    apply ((polyKaehlerBasis K n).exteriorPower r).repr.injective
    ext s
    have hcard : s.1.card = r := Set.powersetCard.mem_iff.mp s.2
    exact absurd hcard (by have := s.1.card_le_univ; simp at this; omega)
  have hωS : (toRatForm K n r ω : ExteriorAlgebra S Ω[S⁄K]) = 0 := by
    rw [hω0, map_zero, ZeroMemClass.coe_zero]
  exact ⟨algebraMap R S (X ⟨0, hn⟩), (isRationalFirstIntegral_iff K n).mpr
    ⟨D_rat_X_zero_ne_zero K hn, by rw [hωS, zero_mul]⟩⟩

private lemma exists_rationalFirstIntegral_of_eq_dim {K : Type*} [Field K] {n : ℕ}
    (hn : 1 ≤ n)
    (ω : ↥(⋀[MvPolynomial (Fin n) K]^n Ω[MvPolynomial (Fin n) K⁄K])) :
    ∃ f : FractionRing (MvPolynomial (Fin n) K),
      IsRationalFirstIntegral K n (toRatForm K n n ω) f := by
  let R := MvPolynomial (Fin n) K
  let S := FractionRing R
  let x₀ : S := algebraMap R S (X ⟨0, hn⟩)
  have hwedge : (toRatForm K n n ω : ExteriorAlgebra S Ω[S⁄K]) *
      ExteriorAlgebra.ι S (D K S x₀) = 0 := by
    let b := (ratKaehlerBasis K n).exteriorPower n
    have hsum : toRatForm K n n ω = ∑ s : Set.powersetCard (Fin n) n,
        (b.repr (toRatForm K n n ω) s) • b s := (b.sum_repr (toRatForm K n n ω)).symm
    have hcoe : (toRatForm K n n ω : ExteriorAlgebra S Ω[S⁄K]) =
        ∑ s : Set.powersetCard (Fin n) n,
          (b.repr (toRatForm K n n ω) s) • (b s : ExteriorAlgebra S Ω[S⁄K]) := by
      have h := congrArg Subtype.val hsum
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using h
    rw [hcoe, Finset.sum_mul]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [smul_mul_assoc]
    have hmem : (⟨0, hn⟩ : Fin n) ∈ s.1 := by
      have hs_card : s.1.card = n := Set.powersetCard.mem_iff.mp s.2
      have hs_univ : s.1 = Finset.univ :=
        Finset.eq_univ_of_card s.1 (hs_card.trans (Fintype.card_fin n).symm)
      rw [hs_univ]
      exact Finset.mem_univ _
    have h_ι_swap_right : ∀ {k : ℕ} (v : Fin k → Ω[S⁄K]) (x : Ω[S⁄K]),
        ExteriorAlgebra.ιMulti S k v * ExteriorAlgebra.ι S x =
          (-1 : S) ^ k • (ExteriorAlgebra.ι S x * ExteriorAlgebra.ιMulti S k v) := by
      intro k
      induction k with
      | zero =>
        intro v x
        rw [ExteriorAlgebra.ιMulti_zero_apply, pow_zero, one_smul, one_mul, mul_one]
      | succ k ih =>
        intro v x
        have hswap : ∀ a b : Ω[S⁄K], ExteriorAlgebra.ι S a * ExteriorAlgebra.ι S b =
            -(ExteriorAlgebra.ι S b * ExteriorAlgebra.ι S a) := fun a b ↦
          eq_neg_of_add_eq_zero_right (ExteriorAlgebra.ι_add_mul_swap (R := S) b a)
        rw [ExteriorAlgebra.ιMulti_succ_apply, mul_assoc, ih (Matrix.vecTail v) x, mul_smul_comm,
          ← mul_assoc, hswap (v 0) x, neg_mul, mul_assoc, smul_neg, ← neg_smul, pow_succ',
          neg_one_mul]
    have h_ι_mul : ∀ {k : ℕ} (v : Fin k → Ω[S⁄K]) (i : Fin k),
        ExteriorAlgebra.ιMulti S k v * ExteriorAlgebra.ι S (v i) = 0 := by
      intro k v i
      induction k with
      | zero => exact i.elim0
      | succ k ih =>
        induction i using Fin.cases with
        | zero =>
          rw [ExteriorAlgebra.ιMulti_succ_apply, mul_assoc,
            h_ι_swap_right (Matrix.vecTail v) (v 0),
            mul_smul_comm, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, smul_zero]
        | succ i' =>
          rw [ExteriorAlgebra.ιMulti_succ_apply, mul_assoc]
          change ExteriorAlgebra.ι S (v 0) * (ExteriorAlgebra.ιMulti S k (Matrix.vecTail v) *
            ExteriorAlgebra.ι S (Matrix.vecTail v i')) = 0
          rw [ih (Matrix.vecTail v) i', mul_zero]
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.ιMulti_apply_coe]
    have hs_card : s.1.card = n := Set.powersetCard.mem_iff.mp s.2
    obtain ⟨j, hj⟩ : ∃ j : Fin n, Finset.orderEmbOfFin s.1 hs_card j = ⟨0, hn⟩ := by
      have hmem' : (⟨0, hn⟩ : Fin n) ∈ (s.1 : Set (Fin n)) := hmem
      rw [← Finset.range_orderEmbOfFin s.1 hs_card] at hmem'
      exact hmem'
    have h0 := h_ι_mul (⇑(ratKaehlerBasis K n) ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm s)) j
    have hj' : (⇑(ratKaehlerBasis K n) ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm s)) j =
        D K S x₀ := by
      have hsymm : (Set.powersetCard.ofFinEmbEquiv.symm s : Fin n ↪o Fin n) =
          Finset.orderEmbOfFin s.1 hs_card := by
        ext k
        rfl
      rw [Function.comp_apply, hsymm, hj, ratKaehlerBasis_apply]
    rw [hj'] at h0
    rw [h0, smul_zero]
  exact ⟨x₀, (isRationalFirstIntegral_iff K n).mpr ⟨D_rat_X_zero_ne_zero K hn, hwedge⟩⟩

private lemma exists_rationalFirstIntegral_of_ge_dim {K : Type*} [Field K] {n r : ℕ}
    (hn : 1 ≤ n) (hnr : n ≤ r)
    (ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K])) :
    ∃ f : FractionRing (MvPolynomial (Fin n) K),
      IsRationalFirstIntegral K n (toRatForm K n r ω) f := by
  rcases eq_or_lt_of_le hnr with rfl | hlt
  · exact exists_rationalFirstIntegral_of_eq_dim hn ω
  · exact exists_rationalFirstIntegral_of_gt_dim hn hlt ω

/-- Characteristic-`0` Darboux–Jouanolou theorem (Theorem 5.3 / Theorem A,
`main.tex:158-161, 639-678`): for `[CharZero K]`, `1 ≤ r`, `1 ≤ d`, and
`ω ∈ polyFormsOfDegree K n r d`, if `ω` admits `N + r + 1` pairwise distinct invariant irreducible
polynomials where `N = Module.finrank K (polyFormsOfDegree K n (r + 1) (d - 1))`, then `ω` admits
a rational first integral. -/
theorem theorem_main_charZero (K : Type*) [Field K] [CharZero K] {n r d : ℕ}
    (hr1 : 1 ≤ r) (_hd1 : 1 ≤ d)
    (ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K]))
    (hω : ω ∈ polyFormsOfDegree K n r d)
    (F : Fin (Module.finrank K (polyFormsOfDegree K n (r + 1) (d - 1)) + r + 1) →
      MvPolynomial (Fin n) K)
    (hDist : Pairwise (fun i j ↦ DistinctIrreds K n (F i) (F j)))
    (hIrr : ∀ i, Irreducible (F i))
    (hInv : ∀ i, IsInvariantPoly K n ω (F i)) :
    ∃ f : FractionRing (MvPolynomial (Fin n) K),
      IsRationalFirstIntegral K n (toRatForm K n r ω) f := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    have hD0 : D K (MvPolynomial (Fin 0) K) (F ⟨0, by omega⟩) ≠ 0 :=
      ((isInvariantPoly_iff K 0).mp (hInv ⟨0, by omega⟩)).1
    exact absurd ((D_poly_eq_zero_iff_forall_pderiv K 0 (F ⟨0, by omega⟩)).mpr fun j ↦ j.elim0) hD0
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  rcases lt_or_ge r n with hrn | hnr
  · let R := MvPolynomial (Fin n) K
    let S := FractionRing R
    let N := Module.finrank K (polyFormsOfDegree K n (r + 1) (d - 1))
    let M := N + r + 1
    let V := polyFormsOfDegree K n (r + 1) (d - 1)
    let T : (Fin M → K) →ₗ[K] V :=
      LinearMap.lsum K (fun _ : Fin M ↦ K) K fun i ↦
        LinearMap.id.smulRight
          (⟨cofactor K n ω (F i), cofactor_mem_polyFormsOfDegree K n hω (hInv i)⟩ : V)
    have hker_ge : r + 1 ≤ Module.finrank K T.ker := by
      have h := finrank_ker_cofactorMap_ge ω hω M F hInv
      dsimp [M, N, V, T] at h ⊢
      omega
    obtain ⟨v_sub, hv_li⟩ := exists_linearIndependent_of_le_finrank hker_ge
    let v : Fin (r + 1) → Fin M → K := fun s ↦ (v_sub s : Fin M → K)
    have hv_ind : LinearIndependent K v :=
      hv_li.map' T.ker.subtype (LinearMap.ker_eq_bot_of_injective T.ker.subtype_injective)
    have hv_ker : ∀ s : Fin (r + 1), (∑ j : Fin M, v s j • cofactor K n ω (F j)) = 0 := by
      intro s
      have hs : T (v s) = 0 := (v_sub s).2
      have hval := congrArg Subtype.val hs
      simpa [T, LinearMap.lsum_apply] using hval
    let Φ : (Fin M → K) →ₗ[K] Ω[S⁄K] :=
      LinearMap.lsum K (fun _ : Fin M ↦ K) K fun j ↦
        LinearMap.id.smulRight (polyDlog K n (F j))
    have hΦ_inj : Φ.ker = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro c₁ c₂ hc
      have hli := jouanolou_linearIndependent_charZero K n F hIrr (fun a b hab ↦ hDist hab)
      have hsub : (∑ j : Fin M, (c₁ j - c₂ j) • polyDlog K n (F j)) = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr (by simpa [Φ, LinearMap.lsum_apply] using hc)
      ext j
      exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli (fun j ↦ c₁ j - c₂ j) hsub j)
    let η : Fin (r + 1) → Ω[S⁄K] := fun s ↦ Φ (v s)
    have hη_eq : ∀ s : Fin (r + 1), η s = ∑ j : Fin M, v s j • polyDlog K n (F j) := by
      intro s
      simp [η, Φ, LinearMap.lsum_apply]
    have hη_ind : LinearIndependent K η := hv_ind.map' Φ hΦ_inj
    have hη_mem : ∀ s : Fin (r + 1), η s ∈ tangentOneForms K n (toRatForm K n r ω) := by
      intro s
      rw [mem_tangentOneForms_iff, hη_eq s, map_sum, Finset.mul_sum]
      have hterm : ∀ j : Fin M,
          (toRatForm K n r ω : ExteriorAlgebra S Ω[S⁄K]) *
            ExteriorAlgebra.ι S (v s j • polyDlog K n (F j)) =
          algebraMap K S (v s j) •
            (toRatForm K n (r + 1) (cofactor K n ω (F j)) : ExteriorAlgebra S Ω[S⁄K]) := by
        intro j
        have hsm : (v s j • polyDlog K n (F j) : Ω[S⁄K]) =
            algebraMap K S (v s j) • polyDlog K n (F j) :=
          (algebraMap_smul S (v s j) (polyDlog K n (F j))).symm
        rw [hsm, map_smul, mul_smul_comm, toRatForm_cofactor_eq K n (hInv j)]
      simp_rw [hterm]
      have hrel := congrArg (fun ξ : ↥(⋀[R]^(r + 1) Ω[R⁄K]) ↦
        (toRatForm K n (r + 1) ξ : ExteriorAlgebra S Ω[S⁄K])) (hv_ker s)
      rw [map_sum, Submodule.coe_sum, map_zero, ZeroMemClass.coe_zero] at hrel
      rw [← hrel]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsmR : v s j • cofactor K n ω (F j) =
          (MvPolynomial.C (v s j) : R) • cofactor K n ω (F j) := by
        ext
        rw [Submodule.coe_smul_of_tower, Submodule.coe_smul, MvPolynomial.C_eq_algebraMap,
          algebraMap_smul]
      rw [hsmR, coe_toRatForm_apply, coe_toRatForm_apply, Submodule.coe_smul,
        KaehlerDifferential.mapExterior_smul, IsScalarTower.toAlgHom_apply,
        MvPolynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
    have hη_closed : ∀ s : Fin (r + 1),
        deRhamDiff K S (ExteriorAlgebra.ι S (η s)) = 0 := by
      intro s
      refine deRhamDiff_eq_zero_of_isConstLogarithmicOneForm K n ?_
      rw [isConstLogarithmicOneForm_iff]
      exact ⟨M, F, v s, hIrr, hη_eq s⟩
    let η₁ : Fin r → Ω[S⁄K] := fun i ↦ η i.castSucc
    let η₂ : Fin r → Ω[S⁄K] := fun i ↦ η i.succ
    by_cases hτ₁ : exteriorPower.ιMulti S r η₁ = 0
    · exact lemma_dependence_charZero K n (toRatForm K n r ω) η₁
        (fun i ↦ hη_mem i.castSucc)
        (hη_ind.comp Fin.castSucc (Fin.castSucc_injective r))
        (fun i ↦ hη_closed i.castSucc) hτ₁
    · by_cases hτ₂ : exteriorPower.ιMulti S r η₂ = 0
      · exact lemma_dependence_charZero K n (toRatForm K n r ω) η₂
          (fun i ↦ hη_mem i.succ)
          (hη_ind.comp Fin.succ (Fin.succ_injective r))
          (fun i ↦ hη_closed i.succ) hτ₂
      · exact lemma_independence_charZero K n hr1 hrn (toRatForm K n r ω) η
          hη_mem hη_ind hη_closed hτ₁ hτ₂
  · exact exists_rationalFirstIntegral_of_ge_dim hn1 hnr ω

end DarbouxJouanolouCharZero

section InfiniteInvariantsCharZero

private lemma exists_polyForm_deg_ge_one {K : Type*} [Field K] (n r : ℕ)
    (ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K])) :
    ∃ d : ℕ, 1 ≤ d ∧ ω ∈ polyFormsOfDegree K n r d := by
  let b := (polyKaehlerBasis K n).exteriorPower r
  let g : Set.powersetCard (Fin n) r → ℕ := fun s ↦ (b.repr ω s).totalDegree
  refine ⟨Finset.univ.sup g + 1, Nat.le_add_left 1 _,
    (mem_polyFormsOfDegree_iff K n).mpr fun s ↦ ?_⟩
  rw [MvPolynomial.mem_restrictTotalDegree]
  exact (Finset.le_sup (f := g) (Finset.mem_univ s)).trans (Nat.le_add_right _ 1)

private lemma irred_dvd_of_invariantPoly_zero {K : Type*} [Field K] {n : ℕ}
    (c F : MvPolynomial (Fin n) K)
    (hIrr : Irreducible F)
    (hF : IsInvariantPoly K n (c • exteriorPower.ιMulti (MvPolynomial (Fin n) K) 0 (Fin.elim0)) F) :
    F ∣ c := by
  let R := MvPolynomial (Fin n) K
  let ω : ↥(⋀[R]^0 Ω[R⁄K]) := c • exteriorPower.ιMulti R 0 (Fin.elim0)
  have hF' : IsInvariantPoly K n ω F := hF
  have hDF : D K R F ≠ 0 := ((isInvariantPoly_iff K n).mp hF').1
  obtain ⟨Θ, hΘ⟩ := ((isInvariantPoly_iff K n).mp hF').2
  have hc_coe : (ω : ExteriorAlgebra R Ω[R⁄K]) = c • (1 : ExteriorAlgebra R Ω[R⁄K]) := by
    rw [Submodule.coe_smul, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_zero_apply]
  have h1 : c • ExteriorAlgebra.ι R (D K R F) =
      F • (Θ : ExteriorAlgebra R Ω[R⁄K]) := by
    have h' := hΘ
    rw [hc_coe, smul_mul_assoc, one_mul] at h'
    exact h'
  let bs := (polyKaehlerBasis K n).ExteriorAlgebra
  have hbs_single : ∀ i : Fin n,
      bs {i} = ExteriorAlgebra.ι R (polyKaehlerBasis K n i) := fun i ↦ by
    have hc1 : ({i} : Finset (Fin n)).card = 1 := Finset.card_singleton i
    change bs ((⟨{i}, hc1⟩ : Set.powersetCard (Fin n) 1) : Finset (Fin n)) = _
    rw [ExteriorAlgebra.basis_apply_powersetCard]
    change ExteriorAlgebra.ιMulti R 1
        (⇑(polyKaehlerBasis K n) ∘ Finset.orderEmbOfFin {i} hc1) = _
    rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one,
      Function.comp_apply, Finset.orderEmbOfFin_singleton]
  obtain ⟨j, hj⟩ : ∃ j : Fin n, MvPolynomial.pderiv j F ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hDF ((D_poly_eq_zero_iff_forall_pderiv K n F).mpr hnone)
  have hD_sum : D K R F = ∑ i : Fin n, MvPolynomial.pderiv i F • polyKaehlerBasis K n i := by
    have hrep := ((polyKaehlerBasis K n).sum_repr (D K R F)).symm
    refine hrep.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [polyKaehlerBasis_def, KaehlerDifferential.mvPolynomialBasis_repr_apply]
  have hι_lhs : c • ExteriorAlgebra.ι R (D K R F) =
      ∑ i : Fin n, (c * MvPolynomial.pderiv i F) • bs {i} := by
    rw [hD_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.map_smul, smul_smul, hbs_single]
  have hΘ_sum : (Θ : ExteriorAlgebra R Ω[R⁄K]) =
      ∑ t : Set.powersetCard (Fin n) 1,
        (((polyKaehlerBasis K n).exteriorPower 1).repr Θ t) • bs t.1 := by
    have hrep := (((polyKaehlerBasis K n).exteriorPower 1).sum_repr Θ).symm
    have hcoe := congrArg Subtype.val hrep
    rw [Submodule.coe_sum] at hcoe
    refine hcoe.trans (Finset.sum_congr rfl fun t _ ↦ ?_)
    rw [Submodule.coe_smul, ← ExteriorAlgebra.basis_eq_coe_basis]
  have hrepr1 := congrArg (fun x ↦ bs.repr x {j}) h1
  rw [hι_lhs, map_sum, finsupp_sum_apply, Finset.sum_eq_single j] at hrepr1
  · rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      smul_eq_mul, mul_one, hΘ_sum, Finset.smul_sum, map_sum, finsupp_sum_apply,
      Finset.sum_eq_single ⟨{j}, Set.powersetCard.mem_iff.mpr (Finset.card_singleton j)⟩]
        at hrepr1
    · let coeffΘ : R := ((polyKaehlerBasis K n).exteriorPower 1).repr Θ
        ⟨{j}, Set.powersetCard.mem_iff.mpr (Finset.card_singleton j)⟩
      have hterm : bs.repr (F • coeffΘ • bs {j}) {j} = F * coeffΘ := by
        have h1 : bs.repr ((F * coeffΘ) • bs {j}) = (F * coeffΘ) • bs.repr (bs {j}) :=
          bs.repr.map_smul (F * coeffΘ) (bs {j})
        have h2 := congrArg (fun f : Finset (Fin n) →₀ R ↦ f {j}) h1
        rw [smul_smul]
        refine h2.trans ?_
        rw [Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul,
          mul_one]
      have hrepr_eq : c * MvPolynomial.pderiv j F = F * coeffΘ := hrepr1.trans hterm
      have hF_prime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrr
      have hdvd_mul : F ∣ c * MvPolynomial.pderiv j F := ⟨coeffΘ, hrepr_eq⟩
      rcases hF_prime.dvd_or_dvd hdvd_mul with hc_dvd | hp_dvd
      · exact hc_dvd
      · exfalso
        obtain ⟨q', hq'⟩ := hp_dvd
        have hq'0 : q' ≠ 0 := fun h0 ↦ hj (by simp [hq', h0])
        have hF_deg : 1 ≤ F.totalDegree := by
          by_contra hlt
          have hd0 : F.totalDegree = 0 := by omega
          have hFC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
          exact hj (by rw [hFC, MvPolynomial.pderiv_C])
        have hdeg_mul : (MvPolynomial.pderiv j F).totalDegree = F.totalDegree + q'.totalDegree :=
          by rw [hq', MvPolynomial.totalDegree_mul_of_isDomain hIrr.ne_zero hq'0]
        have hp_le := pderiv_totalDegree_le K n j F
        omega
    · intro t _ ht
      have hne : t.1 ≠ {j} := fun h ↦ ht (Subtype.ext h)
      rw [smul_smul, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
        Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne, smul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · intro i _ hij
    have hne : ({i} : Finset (Fin n)) ≠ {j} := by simpa using hij
    rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne, smul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ j) hmem

private lemma card_le_totalDegree_of_pairwise_irred_dvd {K : Type*} [Field K] {n : ℕ}
    {c : MvPolynomial (Fin n) K} (hc0 : c ≠ 0) :
    ∀ (k : ℕ) (G : Fin k → MvPolynomial (Fin n) K),
      Pairwise (fun i j ↦ DistinctIrreds K n (G i) (G j)) →
      (∀ i, Irreducible (G i)) →
      (∀ i, 1 ≤ (G i).totalDegree) →
      (∀ i, G i ∣ c) →
      k ≤ c.totalDegree := by
  intro k
  induction k generalizing c with
  | zero =>
    intro _ _ _ _ _
    exact Nat.zero_le _
  | succ k ih =>
    intro G hDist hIrr hDeg hDvd
    obtain ⟨q, hq⟩ := hDvd 0
    have hq0 : q ≠ 0 := fun h0 ↦ hc0 (by rw [hq, h0, mul_zero])
    have hDvd_tail : ∀ i : Fin k, G i.succ ∣ q := fun i ↦ by
      have hG0_prime : Prime (G 0) :=
        UniqueFactorizationMonoid.irreducible_iff_prime.mp (hIrr 0)
      have hGi_prime : Prime (G i.succ) :=
        UniqueFactorizationMonoid.irreducible_iff_prime.mp (hIrr i.succ)
      have hdvd_mul : G i.succ ∣ G 0 * q := by
        rw [← hq]
        exact hDvd i.succ
      rcases hGi_prime.dvd_or_dvd hdvd_mul with h_dvd0 | h_dvdq
      · exfalso
        have hassoc : Associated (G i.succ) (G 0) :=
          hGi_prime.irreducible.associated_of_dvd hG0_prime.irreducible h_dvd0
        exact (distinctIrreds_iff K n).mp (hDist (Fin.succ_ne_zero i)) hassoc
      · exact h_dvdq
    have hk_le : k ≤ q.totalDegree := ih hq0 (fun i ↦ G i.succ)
      (fun i j hij ↦ hDist (fun h ↦ hij (Fin.succ_inj.mp h)))
      (fun i ↦ hIrr i.succ) (fun i ↦ hDeg i.succ) hDvd_tail
    have hdeg_c : c.totalDegree = (G 0).totalDegree + q.totalDegree := by
      rw [hq, MvPolynomial.totalDegree_mul_of_isDomain (hIrr 0).ne_zero hq0]
    have hdeg0 := hDeg 0
    omega

private lemma exists_rationalFirstIntegral_of_r_eq_zero {K : Type*} [Field K] {n : ℕ}
    (hn : 1 ≤ n)
    (ω : ↥(⋀[MvPolynomial (Fin n) K]^0 Ω[MvPolynomial (Fin n) K⁄K]))
    (hInf : ∀ m : ℕ, ∃ F : Fin m → MvPolynomial (Fin n) K,
      Pairwise (fun i j ↦ DistinctIrreds K n (F i) (F j)) ∧
      (∀ i, Irreducible (F i)) ∧
      (∀ i, IsInvariantPoly K n ω (F i))) :
    ∃ f : FractionRing (MvPolynomial (Fin n) K),
      IsRationalFirstIntegral K n (toRatForm K n 0 ω) f := by
  let R := MvPolynomial (Fin n) K
  let S := FractionRing R
  let c : R := exteriorPower.zeroEquiv R Ω[R⁄K] ω
  have hω_eq : ω = c • exteriorPower.ιMulti R 0 (Fin.elim0) := by
    apply (exteriorPower.zeroEquiv R Ω[R⁄K]).injective
    rw [map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]
  have hc0 : c = 0 := by
    by_contra hc_ne
    obtain ⟨F, hDist, hIrr, hInv⟩ := hInf (c.totalDegree + 1)
    have hInv' : ∀ i, IsInvariantPoly K n
        (c • exteriorPower.ιMulti R 0 (Fin.elim0)) (F i) := fun i ↦ by
      rw [← hω_eq]
      exact hInv i
    have hdvd : ∀ i, F i ∣ c := fun i ↦
      irred_dvd_of_invariantPoly_zero c (F i) (hIrr i) (hInv' i)
    have hdeg : ∀ i, 1 ≤ (F i).totalDegree := fun i ↦ by
      by_contra hlt
      have hd0 : (F i).totalDegree = 0 := by omega
      have hFC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
      have hDF : D K R (F i) = 0 := by
        rw [hFC, MvPolynomial.C_eq_algebraMap, Derivation.map_algebraMap]
      exact ((isInvariantPoly_iff K n).mp (hInv i)).1 hDF
    have hle := card_le_totalDegree_of_pairwise_irred_dvd hc_ne (c.totalDegree + 1)
      F hDist hIrr hdeg hdvd
    omega
  have hω0 : (ω : ExteriorAlgebra R Ω[R⁄K]) = 0 := by
    have hcoe := congrArg Subtype.val hω_eq
    rw [Submodule.coe_smul, exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.ιMulti_zero_apply, hc0, zero_smul] at hcoe
    exact hcoe
  have hωS : (toRatForm K n 0 ω : ExteriorAlgebra S Ω[S⁄K]) = 0 := by
    rw [coe_toRatForm_apply, hω0, map_zero]
  exact ⟨algebraMap R S (X ⟨0, hn⟩), (isRationalFirstIntegral_iff K n).mpr
    ⟨D_rat_X_zero_ne_zero K hn, by rw [hωS, zero_mul]⟩⟩

/-- Over any characteristic-`0` field `K`, a polynomial `r`-form `ω` admits a rational first
integral if and only if it admits infinitely many pairwise distinct invariant irreducible
polynomials (Theorem 5.8, `main.tex:747-781`). -/
theorem theorem_infiniteInvariants_charZero (K : Type*) [Field K] [CharZero K] {n r : ℕ}
    (ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K])) :
    (∃ f : FractionRing (MvPolynomial (Fin n) K),
      IsRationalFirstIntegral K n (toRatForm K n r ω) f) ↔
    (∀ m : ℕ, ∃ F : Fin m → MvPolynomial (Fin n) K,
      Pairwise (fun i j ↦ DistinctIrreds K n (F i) (F j)) ∧
      (∀ i, Irreducible (F i)) ∧
      (∀ i, IsInvariantPoly K n ω (F i))) := by
  constructor
  · exact theorem_infiniteInvariants_mp_charZero K ω
  · intro hInf
    by_cases hn0 : n = 0
    · subst hn0
      obtain ⟨F, _, _, hInv⟩ := hInf 1
      have hD0 := ((isInvariantPoly_iff K 0).mp (hInv 0)).1
      exact absurd ((D_poly_eq_zero_iff_forall_pderiv K 0 (F 0)).mpr fun j ↦ j.elim0) hD0
    have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · exact exists_rationalFirstIntegral_of_r_eq_zero hn ω hInf
    · obtain ⟨d, hd1, hωd⟩ := exists_polyForm_deg_ge_one n r ω
      let N := Module.finrank K (polyFormsOfDegree K n (r + 1) (d - 1))
      obtain ⟨F, hDist, hIrr, hInv⟩ := hInf (N + r + 1)
      exact theorem_main_charZero K hr_pos hd1 ω hωd F hDist hIrr hInv

private lemma deRhamDiff_ιMulti_eq_zero_of {K S : Type*} [Field K] [CommRing S] [Algebra K S] :
    ∀ {k : ℕ} (v : Fin k → Ω[S⁄K]),
    (∀ i, deRhamDiff K S (ExteriorAlgebra.ι S (v i)) = 0) →
    deRhamDiff K S (ExteriorAlgebra.ιMulti S k v) = 0
  | 0, _, _ => by rw [ExteriorAlgebra.ιMulti_zero_apply, KaehlerDifferential.deRhamDiff_one]
  | _ + 1, v, hv => by
    rw [ExteriorAlgebra.ιMulti_succ_apply, KaehlerDifferential.deRhamDiff_mul,
      hv 0, deRhamDiff_ιMulti_eq_zero_of (Matrix.vecTail v) (fun j ↦ hv j.succ),
      zero_mul, mul_zero, add_zero]

private lemma deRhamDiff_inv_smul_eq_zero {K S : Type*} [Field K] [Field S] [Algebra K S]
    {k : ℕ} {x : ExteriorAlgebra S Ω[S⁄K]} {h : S} (hh0 : h ≠ 0)
    (v : Fin k → Ω[S⁄K])
    (hx : x = h • (exteriorPower.ιMulti S k v : ExteriorAlgebra S Ω[S⁄K]))
    (hv : ∀ i, deRhamDiff K S (ExteriorAlgebra.ι S (v i)) = 0) :
    deRhamDiff K S (h⁻¹ • x) = 0 := by
  rw [hx, smul_smul, inv_mul_cancel₀ hh0, one_smul, exteriorPower.ιMulti_apply_coe]
  exact deRhamDiff_ιMulti_eq_zero_of v hv

private lemma not_prime_dvd_prod {A : Type*} [CommRing A]
    {ι : Type*} {π : A} (hπ : Prime π) (F : ι → A)
    (s : Finset ι) (hnot : ∀ i ∈ s, ¬ π ∣ F i) :
    ¬ π ∣ ∏ i ∈ s, F i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hπ.not_dvd_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro hd
    rcases hπ.dvd_or_dvd hd with h1 | h2
    · exact hnot a (Finset.mem_insert_self a s) h1
    · exact ih (fun i hi ↦ hnot i (Finset.mem_insert_of_mem hi)) h2

private lemma finset_prod_dvd_of_pairwise_distinct_irred {A : Type*} [CommRing A]
    [UniqueFactorizationMonoid A] {ι : Type*} (F : ι → A) {P : A}
    (s : Finset ι)
    (hIrr : ∀ i ∈ s, Irreducible (F i))
    (hDist : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Associated (F i) (F j))
    (hdiv : ∀ i ∈ s, F i ∣ P) :
    (∏ i ∈ s, F i) ∣ P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hprod : (∏ i ∈ s, F i) ∣ P :=
      ih (fun i hi ↦ hIrr i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj ↦ hDist i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
        (fun i hi ↦ hdiv i (Finset.mem_insert_of_mem hi))
    obtain ⟨Q, hQ⟩ := hprod
    have hFa : F a ∣ (∏ i ∈ s, F i) * Q := hQ ▸ hdiv a (Finset.mem_insert_self a s)
    have hprime : Prime (F a) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp (hIrr a (Finset.mem_insert_self a s))
    have hnot : ¬ F a ∣ ∏ i ∈ s, F i :=
      not_prime_dvd_prod hprime F s fun b hb hFb ↦
        hDist a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
          (fun h ↦ ha (h ▸ hb))
          ((hIrr a (Finset.mem_insert_self a s)).associated_of_dvd
            (hIrr b (Finset.mem_insert_of_mem hb)) hFb)
    obtain ⟨R₀, hR₀⟩ := (hprime.dvd_or_dvd hFa).resolve_left hnot
    exact ⟨R₀, by rw [hQ, hR₀]; ring⟩

/-- Characteristic-`0` vector-field Darboux–Jouanolou criterion (Corollary 5.4,
`main.tex:693-699`): for `[CharZero K]`, `1 ≤ n`, `1 ≤ d`, if a polynomial vector field `P` of
degree at most `d` on `K^n` admits `N + n` pairwise distinct invariant irreducible polynomials where
`N = Module.finrank K (polyFormsOfDegree K n n (d - 1))`, then `P` admits a rational first
integral. -/
theorem corollary_field_charZero (K : Type*) [Field K] [CharZero K] {n d : ℕ}
    (hn : 1 ≤ n) (hd1 : 1 ≤ d)
    (P : Fin n → MvPolynomial (Fin n) K)
    (hP : ∀ j, (P j).totalDegree ≤ d)
    (F : Fin (Module.finrank K (polyFormsOfDegree K n n (d - 1)) + n) →
      MvPolynomial (Fin n) K)
    (hDist : Pairwise (fun i j ↦ DistinctIrreds K n (F i) (F j)))
    (hIrr : ∀ i, Irreducible (F i))
    (hInv : ∀ i, IsVectorFieldInvariantPoly K n P (F i)) :
    ∃ f : FractionRing (MvPolynomial (Fin n) K),
      IsVectorFieldRationalFirstIntegral K n P f := by
  by_cases hn1 : n = 1
  · subst hn1
    have hP0 : P 0 = 0 := by
      by_contra hne0
      have hdiv : ∀ i, F i ∣ P 0 := fun i ↦ by
        obtain ⟨hD, hdivi⟩ := (isVectorFieldInvariantPoly_iff K 1).mp (hInv i)
        rw [polyVectorFieldDeriv_apply, Fin.sum_univ_one] at hdivi
        have hnot : ¬ F i ∣ MvPolynomial.pderiv 0 (F i) := by
          intro ⟨Q, hQ⟩
          have hQ0 : Q ≠ 0 := fun h0 ↦ by
            apply hD
            rw [D_poly_eq_zero_iff_forall_pderiv]
            intro j
            rw [Fin.eq_zero j, hQ, h0, mul_zero]
          have hm := congrArg MvPolynomial.totalDegree hQ
          rw [MvPolynomial.totalDegree_mul_of_isDomain (hIrr i).ne_zero hQ0] at hm
          have hple := pderiv_totalDegree_le K 1 0 (F i)
          have hdeg0 : (F i).totalDegree = 0 := by omega
          apply hD
          rw [D_poly_eq_zero_iff_forall_pderiv]
          intro j
          rw [Fin.eq_zero j]
          ext e
          rw [MvPolynomial.coeff_pderiv]
          by_cases hmem : e + Finsupp.single 0 1 ∈ (F i).support
          · have hle : ((e + Finsupp.single 0 1).sum fun _ m ↦ m) ≤ 0 :=
              le_trans (MvPolynomial.le_totalDegree hmem) hdeg0.le
            rw [Nat.le_zero, Finsupp.sum] at hle
            have h0' := Finset.sum_eq_zero_iff.mp hle 0 (by simp)
            simp at h0'
          · simp [MvPolynomial.notMem_support_iff.mp hmem]
        exact ((UniqueFactorizationMonoid.irreducible_iff_prime.mp (hIrr i)).dvd_or_dvd
          hdivi).resolve_right hnot
      have hprod_dvd : (∏ i, F i) ∣ P 0 :=
        finset_prod_dvd_of_pairwise_distinct_irred F Finset.univ (fun i _ ↦ hIrr i)
          (fun i _ j _ hij ↦ (distinctIrreds_iff K 1).mp (hDist hij)) (fun i _ ↦ hdiv i)
      have hcard_le : Module.finrank K (polyFormsOfDegree K 1 1 (d - 1)) + 1 ≤
          (P 0).totalDegree := by
        have hdvd_deg : (∏ i, F i).totalDegree ≤ (P 0).totalDegree := by
          obtain ⟨Q, hQ⟩ := hprod_dvd
          have hQ0 : Q ≠ 0 := fun h0 ↦ hne0 (by simp [hQ, h0])
          have hFprod0 : (∏ i, F i) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hIrr i).ne_zero
          rw [hQ, MvPolynomial.totalDegree_mul_of_isDomain hFprod0 hQ0]
          omega
        have hsum_deg : (∏ i, F i).totalDegree = ∑ i, (F i).totalDegree := by
          clear hdvd_deg hprod_dvd hdiv hP hInv hne0
          induction (Finset.univ :
              Finset (Fin (Module.finrank K (polyFormsOfDegree K 1 1 (d - 1)) + 1))) using
              Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            have hs0 : (∏ i ∈ s, F i) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hIrr i).ne_zero
            rw [Finset.prod_insert ha,
              MvPolynomial.totalDegree_mul_of_isDomain (hIrr a).ne_zero hs0,
              Finset.sum_insert ha, ih]
        have hge1 : ∀ i, 1 ≤ (F i).totalDegree := fun i ↦ by
          by_contra hlt
          have h0 : (F i).totalDegree = 0 := by omega
          have hD : D K (MvPolynomial (Fin 1) K) (F i) = 0 := by
            rw [D_poly_eq_zero_iff_forall_pderiv]
            intro j
            ext e
            rw [MvPolynomial.coeff_pderiv]
            by_cases hmem : e + Finsupp.single j 1 ∈ (F i).support
            · have hle : ((e + Finsupp.single j 1).sum fun _ m ↦ m) ≤ 0 :=
                le_trans (MvPolynomial.le_totalDegree hmem) h0.le
              rw [Nat.le_zero, Finsupp.sum] at hle
              have h0' := Finset.sum_eq_zero_iff.mp hle j (by simp)
              simp at h0'
            · simp [MvPolynomial.notMem_support_iff.mp hmem]
          exact ((isVectorFieldInvariantPoly_iff K 1).mp (hInv i)).1 hD
        have hsum_ge : Module.finrank K (polyFormsOfDegree K 1 1 (d - 1)) + 1 ≤
            ∑ i, (F i).totalDegree := by
          calc Module.finrank K (polyFormsOfDegree K 1 1 (d - 1)) + 1
              = ∑ _i : Fin (Module.finrank K (polyFormsOfDegree K 1 1 (d - 1)) + 1), 1 := by simp
            _ ≤ ∑ i, (F i).totalDegree := Finset.sum_le_sum fun i _ ↦ hge1 i
        omega
      have hdim : Module.finrank K (polyFormsOfDegree K 1 1 (d - 1)) = d := by
        rw [finrank_polyFormsOfDegree]
        simp only [Nat.choose_self, one_mul, Nat.choose_one_right]
        omega
      have hP0d := hP 0
      omega
    refine ⟨algebraMap (MvPolynomial (Fin 1) K) _ (X 0),
      (isVectorFieldRationalFirstIntegral_iff K 1).mpr ⟨D_rat_X_zero_ne_zero K hn, ?_⟩⟩
    rw [ratVectorFieldDeriv_algebraMap_X, hP0, map_zero]
  · have hr1 : 1 ≤ n - 1 := by omega
    have hsucc : n - 1 + 1 = n := by omega
    let ω := rotationalForm K n P
    have hω : ω ∈ polyFormsOfDegree K n (n - 1) d :=
      rotationalForm_mem_polyFormsOfDegree K hP
    let e : Fin (Module.finrank K (polyFormsOfDegree K n (n - 1 + 1) (d - 1)) + (n - 1) + 1) ≃
        Fin (Module.finrank K (polyFormsOfDegree K n n (d - 1)) + n) := by
      rw [hsucc]
      exact finCongr (by omega)
    obtain ⟨f, hf⟩ := theorem_main_charZero K hr1 hd1 ω hω (F ∘ e)
      (hDist.comp_of_injective e.injective) (fun i ↦ hIrr (e i))
      (fun i ↦ (isVectorFieldInvariantPoly_iff_form K P (F (e i))).mp (hInv (e i)))
    exact ⟨f, (isVectorFieldRationalFirstIntegral_iff_form K P f).mpr hf⟩

/-- Characteristic-`0` integrating-factor / first-integral criterion (Theorem 6.6 / Theorem B,
`main.tex:181-183, 903-940`): for `[CharZero K]`, `1 ≤ r`, `1 ≤ d`, and
`ω ∈ polyFormsOfDegree K n r d`, if `ω` admits `N + r` pairwise distinct invariant irreducible
polynomials where `N = Module.finrank K (polyFormsOfDegree K n (r + 1) (d - 1))`, then `ω` admits
a rational first integral or a rational integration factor. -/
theorem theorem_main2_charZero (K : Type*) [Field K] [CharZero K] {n r d : ℕ}
    (hr1 : 1 ≤ r) (_hd1 : 1 ≤ d)
    (ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K]))
    (hω : ω ∈ polyFormsOfDegree K n r d)
    (F : Fin (Module.finrank K (polyFormsOfDegree K n (r + 1) (d - 1)) + r) →
      MvPolynomial (Fin n) K)
    (hDist : Pairwise (fun i j ↦ DistinctIrreds K n (F i) (F j)))
    (hIrr : ∀ i, Irreducible (F i))
    (hInv : ∀ i, IsInvariantPoly K n ω (F i)) :
    (∃ f : FractionRing (MvPolynomial (Fin n) K),
      IsRationalFirstIntegral K n (toRatForm K n r ω) f) ∨
    (∃ f : FractionRing (MvPolynomial (Fin n) K),
      IsIntegratingFactor K n (toRatForm K n r ω) f) := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    have hD0 : D K (MvPolynomial (Fin 0) K) (F ⟨0, by omega⟩) ≠ 0 :=
      ((isInvariantPoly_iff K 0).mp (hInv ⟨0, by omega⟩)).1
    exact absurd ((D_poly_eq_zero_iff_forall_pderiv K 0 (F ⟨0, by omega⟩)).mpr fun j ↦ j.elim0) hD0
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  rcases lt_or_ge r n with hrn | hnr
  · let R := MvPolynomial (Fin n) K
    let N := Module.finrank K (polyFormsOfDegree K n (r + 1) (d - 1))
    let M := N + r
    let V := polyFormsOfDegree K n (r + 1) (d - 1)
    let T : (Fin M → K) →ₗ[K] V :=
      LinearMap.lsum K (fun _ : Fin M ↦ K) K fun i ↦
        LinearMap.id.smulRight
          (⟨cofactor K n ω (F i), cofactor_mem_polyFormsOfDegree K n hω (hInv i)⟩ : V)
    have hker_ge : r ≤ Module.finrank K T.ker := by
      let _ : Module.Finite K (MvPolynomial.restrictTotalDegree (Fin n) K (d - 1)) :=
        Module.Finite.of_basis (MvPolynomial.basisRestrictTotalDegree (Fin n) K (d - 1))
      let _ : Module.Finite K V :=
        Module.Finite.equiv (polyFormsOfDegreeEquiv K n (r + 1) (d - 1)).symm
      have hrnT := LinearMap.finrank_range_add_finrank_ker T
      have hdom : Module.finrank K (Fin M → K) = M := by
        rw [Module.finrank_pi, Fintype.card_fin]
      have hrng : Module.finrank K T.range ≤ Module.finrank K V :=
        Submodule.finrank_le T.range
      change r ≤ Module.finrank K T.ker
      dsimp [M, N, V] at hrnT hrng hdom ⊢
      omega
    obtain ⟨v_sub, hv_li⟩ := exists_linearIndependent_of_le_finrank hker_ge
    let v : Fin r → Fin M → K := fun s ↦ (v_sub s : Fin M → K)
    have hv_ind : LinearIndependent K v :=
      hv_li.map' T.ker.subtype (LinearMap.ker_eq_bot_of_injective T.ker.subtype_injective)
    have hv_ker : ∀ s : Fin r, (∑ j : Fin M, v s j • cofactor K n ω (F j)) = 0 := fun s ↦ by
      have hs : T (v s) = 0 := (v_sub s).2
      simpa [T, LinearMap.lsum_apply] using congrArg Subtype.val hs
    let Φ : (Fin M → K) →ₗ[K] Ω[FractionRing R⁄K] :=
      LinearMap.lsum K (fun _ : Fin M ↦ K) K fun j ↦
        LinearMap.id.smulRight (polyDlog K n (F j))
    have hΦ_inj : Φ.ker = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro c₁ c₂ hc
      have hli := jouanolou_linearIndependent_charZero K n F hIrr (fun a b hab ↦ hDist hab)
      have hsub : (∑ j : Fin M, (c₁ j - c₂ j) • polyDlog K n (F j)) = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr (by simpa [Φ, LinearMap.lsum_apply] using hc)
      ext j
      exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli (fun j ↦ c₁ j - c₂ j) hsub j)
    let η : Fin r → Ω[FractionRing R⁄K] := fun s ↦ Φ (v s)
    have hη_eq : ∀ s : Fin r, η s = ∑ j : Fin M, v s j • polyDlog K n (F j) := fun s ↦ by
      simp [η, Φ, LinearMap.lsum_apply]
    have hη_ind : LinearIndependent K η := hv_ind.map' Φ hΦ_inj
    have hη_mem : ∀ s : Fin r, η s ∈ tangentOneForms K n (toRatForm K n r ω) := fun s ↦ by
      rw [mem_tangentOneForms_iff, hη_eq s, map_sum, Finset.mul_sum]
      have hterm : ∀ j : Fin M,
          (toRatForm K n r ω : ExteriorAlgebra (FractionRing R) Ω[FractionRing R⁄K]) *
            ExteriorAlgebra.ι (FractionRing R) (v s j • polyDlog K n (F j)) =
          algebraMap K (FractionRing R) (v s j) •
            (toRatForm K n (r + 1) (cofactor K n ω (F j)) :
              ExteriorAlgebra (FractionRing R) Ω[FractionRing R⁄K]) := fun j ↦ by
        have hsm : (v s j • polyDlog K n (F j) : Ω[FractionRing R⁄K]) =
            algebraMap K (FractionRing R) (v s j) • polyDlog K n (F j) :=
          (algebraMap_smul (FractionRing R) (v s j) (polyDlog K n (F j))).symm
        rw [hsm, map_smul, mul_smul_comm, toRatForm_cofactor_eq K n (hInv j)]
      simp_rw [hterm]
      have hrel := congrArg (fun ξ : ↥(⋀[R]^(r + 1) Ω[R⁄K]) ↦
        (toRatForm K n (r + 1) ξ : ExteriorAlgebra (FractionRing R) Ω[FractionRing R⁄K])) (hv_ker s)
      rw [map_sum, Submodule.coe_sum, map_zero, ZeroMemClass.coe_zero] at hrel
      rw [← hrel]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsmR : v s j • cofactor K n ω (F j) =
          (MvPolynomial.C (v s j) : R) • cofactor K n ω (F j) := by
        ext
        rw [Submodule.coe_smul_of_tower, Submodule.coe_smul, MvPolynomial.C_eq_algebraMap,
          algebraMap_smul]
      rw [hsmR, coe_toRatForm_apply, coe_toRatForm_apply, Submodule.coe_smul,
        KaehlerDifferential.mapExterior_smul, IsScalarTower.toAlgHom_apply,
        MvPolynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
    have hη_closed : ∀ s : Fin r,
        deRhamDiff K (FractionRing R) (ExteriorAlgebra.ι (FractionRing R) (η s)) = 0 :=
      fun s ↦ by
        refine deRhamDiff_eq_zero_of_isConstLogarithmicOneForm K n ?_
        rw [isConstLogarithmicOneForm_iff]
        exact ⟨M, F, v s, hIrr, hη_eq s⟩
    by_cases hτ : exteriorPower.ιMulti (FractionRing R) r η = 0
    · exact Or.inl (lemma_dependence_charZero K n (toRatForm K n r ω) η hη_mem hη_ind hη_closed hτ)
    · have hη_S_ind : LinearIndependent (FractionRing R) η :=
        (exteriorPower.ιMulti_ne_zero_iff (K := FractionRing R) η).mp hτ
      obtain ⟨h, hh⟩ := tangentOneForms_wedge_eq K n (toRatForm K n r ω) η hη_mem hη_S_ind
      refine Or.inr ?_
      by_cases hh0 : h = 0
      · refine ⟨1, (isIntegratingFactor_iff K n).mpr ⟨one_ne_zero, ?_⟩⟩
        rw [hh, hh0, zero_smul, one_smul, map_zero]
      · refine ⟨h⁻¹, (isIntegratingFactor_iff K n).mpr ⟨inv_ne_zero hh0, ?_⟩⟩
        exact deRhamDiff_inv_smul_eq_zero hh0 η hh hη_closed
  · exact Or.inl (exists_rationalFirstIntegral_of_ge_dim hn1 hnr ω)

end InfiniteInvariantsCharZero

section InfiniteInvariantsFinite

private lemma prime_dvd_multiplicity_of_D_eq_zero {K : Type*} [Field K] {n p : ℕ}
    [CharP K p] {π G : MvPolynomial (Fin n) K}
    (hπ : Irreducible π) (hDπ : D K (MvPolynomial (Fin n) K) π ≠ 0)
    (hG0 : G ≠ 0) (hDG : D K (MvPolynomial (Fin n) K) G = 0) :
    p ∣ multiplicity π G := by
  classical
  let k : ℕ := multiplicity π G
  by_cases hk0 : k = 0
  · simp [k, hk0]
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  have hfin : FiniteMultiplicity π G := FiniteMultiplicity.of_not_isUnit hπ.not_isUnit hG0
  have hdvd_k : π ^ k ∣ G := hfin.pow_dvd_iff_le_multiplicity.mpr le_rfl
  obtain ⟨C, hGC⟩ := hdvd_k
  have hC0 : C ≠ 0 := fun h0 ↦ hG0 (by simp [hGC, h0])
  have hnot_dvd_C : ¬ π ∣ C := by
    intro hπC
    have hdvd_succ : π ^ (k + 1) ∣ G := by
      obtain ⟨D₀, rfl⟩ := hπC
      refine ⟨D₀, ?_⟩
      rw [hGC, pow_succ]
      ring
    have hle := hfin.pow_dvd_iff_le_multiplicity.mp hdvd_succ
    change k + 1 ≤ k at hle
    omega
  obtain ⟨j, hj⟩ : ∃ j : Fin n, MvPolynomial.pderiv j π ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hDπ ((D_poly_eq_zero_iff_forall_pderiv K n π).mpr hnone)
  have hnot_dvd_pderiv : ¬ π ∣ MvPolynomial.pderiv j π := by
    intro hdvd_p
    obtain ⟨Q, hQ⟩ := hdvd_p
    have hQ0 : Q ≠ 0 := fun h0 ↦ hj (by simp [hQ, h0])
    have hdeg_mul : (MvPolynomial.pderiv j π).totalDegree = π.totalDegree + Q.totalDegree := by
      rw [hQ, MvPolynomial.totalDegree_mul_of_isDomain hπ.ne_zero hQ0]
    have hdeg_le := pderiv_totalDegree_le K n j π
    have htot0 : π.totalDegree = 0 := by omega
    have hπC : π = MvPolynomial.C (π.coeff 0) := by
      ext d
      by_cases hd : d = 0
      · simp [hd]
      · have hnotin : d ∉ π.support := fun hm ↦ by
          have hle := MvPolynomial.le_totalDegree hm
          rw [htot0, Nat.le_zero, Finsupp.sum, Finset.sum_eq_zero_iff] at hle
          exact hd (Finsupp.ext fun i ↦
            if hi : i ∈ d.support then hle i hi else Finsupp.notMem_support_iff.mp hi)
        rw [MvPolynomial.notMem_support_iff.mp hnotin, MvPolynomial.coeff_C,
          ite_eq_right fun h0 ↦ absurd h0.symm hd]
    exact hj (by rw [hπC, MvPolynomial.pderiv_C])
  have hDGj : MvPolynomial.pderiv j G = 0 :=
    (D_poly_eq_zero_iff_forall_pderiv K n G).mp hDG j
  have hpderiv_pow : MvPolynomial.pderiv j (π ^ k) =
      MvPolynomial.C (k : K) * π ^ (k - 1) * MvPolynomial.pderiv j π := by
    rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, ← MvPolynomial.C_eq_natCast]
    ring
  have hderiv_eq : MvPolynomial.C (k : K) * π ^ (k - 1) * MvPolynomial.pderiv j π * C +
      π ^ k * MvPolynomial.pderiv j C = 0 := by
    have h := congrArg (MvPolynomial.pderiv j) hGC
    rw [hDGj, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hpderiv_pow] at h
    linear_combination -h
  have hfac : π ^ (k - 1) * (MvPolynomial.C (k : K) * MvPolynomial.pderiv j π * C +
      π * MvPolynomial.pderiv j C) = 0 := by
    have hpow : π ^ k = π ^ (k - 1) * π := by
      conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ]
    calc
      π ^ (k - 1) * (MvPolynomial.C (k : K) * MvPolynomial.pderiv j π * C +
          π * MvPolynomial.pderiv j C)
        = MvPolynomial.C (k : K) * π ^ (k - 1) * MvPolynomial.pderiv j π * C +
            (π ^ (k - 1) * π) * MvPolynomial.pderiv j C := by ring
      _ = MvPolynomial.C (k : K) * π ^ (k - 1) * MvPolynomial.pderiv j π * C +
            π ^ k * MvPolynomial.pderiv j C := by rw [← hpow]
      _ = 0 := hderiv_eq
  have hpow_ne : π ^ (k - 1) ≠ 0 := pow_ne_zero _ hπ.ne_zero
  have hsum0 : MvPolynomial.C (k : K) * MvPolynomial.pderiv j π * C +
      π * MvPolynomial.pderiv j C = 0 :=
    (mul_eq_zero.mp hfac).resolve_left hpow_ne
  have hdvd_term : π ∣ MvPolynomial.C (k : K) * MvPolynomial.pderiv j π * C := by
    refine ⟨-(MvPolynomial.pderiv j C), ?_⟩
    linear_combination hsum0
  by_contra hnot_dvd_k
  have hk_ne : (k : K) ≠ 0 := by
    intro h0
    exact hnot_dvd_k ((CharP.cast_eq_zero_iff K p k).mp h0)
  have hdvd_prod : π ∣ MvPolynomial.pderiv j π * C := by
    obtain ⟨Q, hQ⟩ := hdvd_term
    refine ⟨MvPolynomial.C (k : K)⁻¹ * Q, ?_⟩
    have hQ' := congrArg (fun x ↦ MvPolynomial.C (k : K)⁻¹ * x) hQ
    calc
      MvPolynomial.pderiv j π * C
        = (MvPolynomial.C (k : K)⁻¹ * MvPolynomial.C (k : K)) *
            (MvPolynomial.pderiv j π * C) := by
          rw [← map_mul, inv_mul_cancel₀ hk_ne, map_one, one_mul]
      _ = MvPolynomial.C (k : K)⁻¹ * (MvPolynomial.C (k : K) * MvPolynomial.pderiv j π * C) := by
          ring
      _ = MvPolynomial.C (k : K)⁻¹ * (π * Q) := by rw [hQ']
      _ = π * (MvPolynomial.C (k : K)⁻¹ * Q) := by ring
  rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ).dvd_or_dvd hdvd_prod with
      h1 | h2
  · exact hnot_dvd_pderiv h1
  · exact hnot_dvd_C h2

private lemma rat_D_div_ne_zero_of_distinctIrreds {K : Type*} [Field K] {n : ℕ}
    {P Q : MvPolynomial (Fin n) K} (hIrrP : Irreducible P) (hIrrQ : Irreducible Q)
    (hDist : DistinctIrreds K n P Q) (hDP : D K (MvPolynomial (Fin n) K) P ≠ 0) :
    D K (FractionRing (MvPolynomial (Fin n) K))
      (algebraMap (MvPolynomial (Fin n) K) _ P / algebraMap (MvPolynomial (Fin n) K) _ Q) ≠ 0 := by
  let R := MvPolynomial (Fin n) K
  let S := FractionRing R
  obtain ⟨p, hp⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with hp_prime | rfl
  · have : Fact p.Prime := ⟨hp_prime⟩
    intro hD0
    have hmem : (algebraMap R S P / algebraMap R S Q) ∈ ratDiffConstants K n p :=
      (D_rat_eq_zero_iff K n p _).mp hD0
    obtain ⟨g, hg⟩ := (mem_ratDiffConstants_iff K n p).mp hmem
    obtain ⟨A, B, hB0, rfl⟩ := frac_surj K n g
    have hAB_eq : algebraMap R S (MvPolynomial.expand p A) /
        algebraMap R S (MvPolynomial.expand p B) =
        algebraMap R S P / algebraMap R S Q := by
      simpa [map_div₀, ratExpandHom_algebraMap] using hg
    have hexB0 : MvPolynomial.expand p B ≠ 0 := by
      intro h0
      exact hB0 (MvPolynomial.expand_injective hp_prime.pos (by simpa using h0))
    have hPB_S : algebraMap R S (P * MvPolynomial.expand p B) =
        algebraMap R S (Q * MvPolynomial.expand p A) := by
      rw [map_mul, map_mul]
      have hQ_S : algebraMap R S Q ≠ 0 := alg_ne_zero hIrrQ.ne_zero
      have hexB_S : algebraMap R S (MvPolynomial.expand p B) ≠ 0 := alg_ne_zero hexB0
      calc
        algebraMap R S P * algebraMap R S (MvPolynomial.expand p B)
          = (algebraMap R S P / algebraMap R S Q) * algebraMap R S Q *
              algebraMap R S (MvPolynomial.expand p B) := by
            rw [div_mul_cancel₀ _ hQ_S]
        _ = (algebraMap R S (MvPolynomial.expand p A) /
              algebraMap R S (MvPolynomial.expand p B)) * algebraMap R S Q *
              algebraMap R S (MvPolynomial.expand p B) := by
            rw [hAB_eq]
        _ = algebraMap R S Q * algebraMap R S (MvPolynomial.expand p A) := by
            rw [mul_right_comm, div_mul_cancel₀ _ hexB_S, mul_comm]
    have hPB : P * MvPolynomial.expand p B = Q * MvPolynomial.expand p A :=
      IsFractionRing.injective R S hPB_S
    have hexA0 : MvPolynomial.expand p A ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hPB
      exact (mul_ne_zero hIrrP.ne_zero hexB0) hPB
    have hDA : D K R (MvPolynomial.expand p A) = 0 :=
      (D_poly_eq_zero_iff K n p _).mpr ((mem_polyDiffConstants_iff K n p).mpr ⟨A, rfl⟩)
    have hDB : D K R (MvPolynomial.expand p B) = 0 :=
      (D_poly_eq_zero_iff K n p _).mpr ((mem_polyDiffConstants_iff K n p).mpr ⟨B, rfl⟩)
    have hdvdA : p ∣ multiplicity P (MvPolynomial.expand p A) :=
      prime_dvd_multiplicity_of_D_eq_zero hIrrP hDP hexA0 hDA
    have hdvdB : p ∣ multiplicity P (MvPolynomial.expand p B) :=
      prime_dvd_multiplicity_of_D_eq_zero hIrrP hDP hexB0 hDB
    have hnotPQ : ¬ P ∣ Q := fun hd ↦
      (distinctIrreds_iff K n).mp hDist (hIrrP.associated_of_dvd hIrrQ hd)
    have hmL : multiplicity P (P * MvPolynomial.expand p B) =
        1 + multiplicity P (MvPolynomial.expand p B) := by
      have hfinPB : FiniteMultiplicity P (P * MvPolynomial.expand p B) :=
        FiniteMultiplicity.of_not_isUnit hIrrP.not_isUnit (mul_ne_zero hIrrP.ne_zero hexB0)
      have hfinP : FiniteMultiplicity P P :=
        FiniteMultiplicity.of_not_isUnit hIrrP.not_isUnit hIrrP.ne_zero
      rw [multiplicity_mul (UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrrP) hfinPB,
        multiplicity_self hfinP]
    have hmR : multiplicity P (Q * MvPolynomial.expand p A) =
        multiplicity P (MvPolynomial.expand p A) := by
      have hfinQA : FiniteMultiplicity P (Q * MvPolynomial.expand p A) :=
        FiniteMultiplicity.of_not_isUnit hIrrP.not_isUnit (mul_ne_zero hIrrQ.ne_zero hexA0)
      have hm0 : multiplicity P Q = 0 := by
        by_contra hne
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
        have hpow := pow_multiplicity_dvd P Q
        rw [hk] at hpow
        exact hnotPQ (dvd_trans (dvd_pow_self P (Nat.succ_ne_zero k)) hpow)
      rw [multiplicity_mul (UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrrP) hfinQA,
        hm0, zero_add]
    have hm_eq : 1 + multiplicity P (MvPolynomial.expand p B) =
        multiplicity P (MvPolynomial.expand p A) := by
      rw [← hmL, ← hmR, hPB]
    have hdvd1 : p ∣ 1 := by
      rw [show (1 : ℕ) = multiplicity P (MvPolynomial.expand p A) -
          multiplicity P (MvPolynomial.expand p B) by omega]
      exact Nat.dvd_sub hdvdA hdvdB
    exact hp_prime.not_dvd_one hdvd1
  · have : CharZero K := CharP.charP_to_charZero K
    intro hD0
    have hmem := (D_rat_eq_zero_iff_charZero K n _).mp hD0
    exact ((distinctIrreds_iff_div_notMem_range K n hIrrP hIrrQ).mp hDist) hmem

/-- Over any finite field `K`, a polynomial `r`-form `ω` admits a rational first integral if and
only if it admits infinitely many pairwise distinct invariant irreducible polynomials
(Theorem 5.8, `main.tex:747-781`). -/
theorem theorem_infiniteInvariants_finite (K : Type*) [Field K] [Finite K] {n r : ℕ}
    (ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K])) :
    (∃ f : FractionRing (MvPolynomial (Fin n) K),
      IsRationalFirstIntegral K n (toRatForm K n r ω) f) ↔
    (∀ m : ℕ, ∃ F : Fin m → MvPolynomial (Fin n) K,
      Pairwise (fun i j ↦ DistinctIrreds K n (F i) (F j)) ∧
      (∀ i, Irreducible (F i)) ∧
      (∀ i, IsInvariantPoly K n ω (F i))) := by
  classical
  constructor
  · exact theorem_infiniteInvariants_mp K ω
  · intro hInf
    let R := MvPolynomial (Fin n) K
    let S := FractionRing R
    obtain ⟨d, _, hωd⟩ := exists_polyForm_deg_ge_one n r ω
    let V := polyFormsOfDegree K n (r + 1) (d - 1)
    let _ : Module.Finite K (MvPolynomial.restrictTotalDegree (Fin n) K (d - 1)) :=
      Module.Finite.of_basis (MvPolynomial.basisRestrictTotalDegree (Fin n) K (d - 1))
    let _ : Module.Finite K V :=
      Module.Finite.equiv (polyFormsOfDegreeEquiv K n (r + 1) (d - 1)).symm
    have _ : Finite V := Module.finite_of_finite K
    let _ : Fintype V := Fintype.ofFinite V
    obtain ⟨F, hDist, hIrr, hInv⟩ := hInf (Fintype.card V + 1)
    let g : Fin (Fintype.card V + 1) → V :=
      fun i ↦ ⟨cofactor K n ω (F i), cofactor_mem_polyFormsOfDegree K n hωd (hInv i)⟩
    have hlt : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by
      rw [Fintype.card_fin]
      exact Nat.lt_succ_self _
    obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hlt
    have hcof_eq : cofactor K n ω (F i) = cofactor K n ω (F j) := congrArg Subtype.val hij_eq
    let f : S := algebraMap R S (F i) / algebraMap R S (F j)
    have hDP : D K R (F i) ≠ 0 := ((isInvariantPoly_iff K n).mp (hInv i)).1
    have hDf : D K S f ≠ 0 :=
      rat_D_div_ne_zero_of_distinctIrreds (hIrr i) (hIrr j) (hDist hij_ne) hDP
    have hDquot : D K S f = f • (polyDlog K n (F i) - polyDlog K n (F j)) := by
      have hQ0 : (F j) ≠ 0 := (hIrr j).ne_zero
      have hQ_S : algebraMap R S (F j) ≠ 0 := alg_ne_zero hQ0
      have hsub : D K S f = (algebraMap R S (F j) ^ 2)⁻¹ •
          (algebraMap R S (F j) • D K S (algebraMap R S (F i)) -
            algebraMap R S (F i) • D K S (algebraMap R S (F j))) := by
        have hq := rat_D_quot_rel (F i) (F j) hQ0
        have hq' := congrArg (fun x ↦ (algebraMap R S (F j) ^ 2)⁻¹ • x) hq
        dsimp only [f]
        rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hQ_S), one_smul] at hq'
        exact hq'.symm
      rw [hsub, smul_sub]
      simp only [f, polyDlog_def, smul_sub, smul_smul]
      have h1 : algebraMap R S (F i) / algebraMap R S (F j) * (algebraMap R S (F i))⁻¹ =
          (algebraMap R S (F j) ^ 2)⁻¹ * algebraMap R S (F j) := by
        have hP_S : algebraMap R S (F i) ≠ 0 := alg_ne_zero (hIrr i).ne_zero
        field_simp [hP_S, hQ_S]
      have h2 : algebraMap R S (F i) / algebraMap R S (F j) * (algebraMap R S (F j))⁻¹ =
          (algebraMap R S (F j) ^ 2)⁻¹ * algebraMap R S (F i) := by
        field_simp [hQ_S]
      rw [h1, h2]
    have hwedge : (toRatForm K n r ω : ExteriorAlgebra S Ω[S⁄K]) *
        ExteriorAlgebra.ι S (D K S f) = 0 := by
      rw [hDquot, map_smul, map_sub, mul_smul_comm, mul_sub,
        toRatForm_cofactor_eq K n (hInv i), toRatForm_cofactor_eq K n (hInv j),
        hcof_eq, sub_self, smul_zero]
    exact ⟨f, (isRationalFirstIntegral_iff K n).mpr ⟨hDf, hwedge⟩⟩

end InfiniteInvariantsFinite

end Papers.arxiv_2102_00520
