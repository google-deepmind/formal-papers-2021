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

public import Papers.arxiv_2102_00520.FormSpacesAndCofactors
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.FieldDivision
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Integrating Factors and Section 6 Results (`arXiv:2102.00520v1`)

Formalization of Section 6 ("Integrating Factors and Darboux Method") of Santos and Rodrigues
(`arXiv:2102.00520v1`, `main.tex:787-944`) inside `namespace Papers.arxiv_2102_00520`:

1. `exists_logarithmic_wedge_eq_deRhamDiff_of_ne_zero` (Proposition 6.2, `main.tex:795-811`):
   partial positive-characteristic cofactor criterion when $d\omega \neq 0$.
2. `proposition_factor2_disproof_rat` (Proposition 6.3, `main.tex:813-842`): disproof over
   $\mathbb{Q}[x_0, x_1]$, with repairs `integratingFactor_of_int_cofactor_rel` and
   `integratingFactor_of_zmod_cofactor_rel`.
3. Example 6.5 (Lotka–Volterra `1`-form, `main.tex:864-887`): invariant polynomials, cofactors
   (correcting `main.tex:875`), $(x_0 x_1)^{-1}$, and characteristic-$2$ polynomial integrating
   factor $x_0 x_1$.
4. Remark 6.7 (rational first integrals vs. integrating factors, `main.tex:942-944`): existence
   for $1$-forms (`integratingFactor_of_rationalFirstIntegral_one`) and $n = 4, r = 2$ sharpness
   (`rationalFirstIntegral_without_integratingFactor_two`).
-/

public section

namespace Papers.arxiv_2102_00520

open MvPolynomial
open KaehlerDifferential (D deRhamDiff)

section CofactorIntegratingFactors

variable (K : Type*) [Field K] (n : ℕ)

private lemma rat_alg_ne {F : MvPolynomial (Fin n) K} (hF : F ≠ 0) :
    algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) F ≠ 0 :=
  fun h ↦ hF (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))

private lemma ne_zero_of_isInvariantPoly {r : ℕ}
    {ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K])}
    {F : MvPolynomial (Fin n) K} (hF : IsInvariantPoly K n ω F) : F ≠ 0 :=
  fun h0 ↦ ((isInvariantPoly_iff K n).mp hF).1 (by rw [h0, map_zero])

private lemma ι_mul_eq_neg_one_pow_smul_mul_ι {S M : Type*} [CommRing S] [AddCommGroup M]
    [Module S M] {r : ℕ} (m : M) {x : ExteriorAlgebra S M} (hx : x ∈ ⋀[S]^r M) :
    ExteriorAlgebra.ι S m * x = (-1 : S) ^ r • (x * ExteriorAlgebra.ι S m) := by
  rw [ExteriorAlgebra.ι_mul_eq_involute_mul,
    TauCeti.ExteriorAlgebra.involute_of_mem_exteriorPower hx, smul_mul_assoc]

private lemma D_rat_zpow {u : FractionRing (MvPolynomial (Fin n) K)} (hu : u ≠ 0) (k : ℤ) :
    D K _ (u ^ k) =
      ((k : FractionRing (MvPolynomial (Fin n) K)) * u ^ k * u⁻¹) • D K _ u := by
  let S := FractionRing (MvPolynomial (Fin n) K)
  have hinv : ∀ {v : S}, v ≠ 0 → D K S v⁻¹ = (-v⁻¹ * v⁻¹) • D K S v := fun {v} hv ↦ by
    have hD := congrArg (D K S) (inv_mul_cancel₀ hv)
    rw [Derivation.leibniz, Derivation.map_one_eq_zero] at hD
    simpa [smul_smul, inv_mul_cancel₀ hv, neg_mul] using
      congrArg (v⁻¹ • ·) (eq_neg_of_add_eq_zero_right hD)
  cases k with
  | ofNat m => cases m with
    | zero => simp
    | succ m =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, Derivation.leibniz_pow, Nat.add_sub_cancel,
        ← Nat.cast_smul_eq_nsmul S (m + 1), smul_smul]
      congr 1; push_cast; field_simp [hu]; ring
  | negSucc m =>
    have hp : u ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hu
    rw [zpow_negSucc, hinv hp, Derivation.leibniz_pow, Nat.add_sub_cancel,
      ← Nat.cast_smul_eq_nsmul S (m + 1), smul_smul, smul_smul]
    congr 1; push_cast [Int.negSucc_eq]; field_simp [hu, hp]; ring

private lemma D_rat_prod_zpow {ι : Type*} (s : Finset ι)
    (u : ι → FractionRing (MvPolynomial (Fin n) K)) (hu : ∀ i ∈ s, u i ≠ 0) (k : ι → ℤ) :
    D K _ (∏ i ∈ s, u i ^ k i) = (∏ i ∈ s, u i ^ k i) •
      ∑ i ∈ s, (k i : FractionRing (MvPolynomial (Fin n) K)) • ((u i)⁻¹ • D K _ (u i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz,
      ih (fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)),
      D_rat_zpow K n (hu a (Finset.mem_insert_self a s)) (k a)]
    simp only [smul_add, Finset.smul_sum, smul_smul]; rw [add_comm]; congr 1
    · congr 1; ring
    · exact Finset.sum_congr rfl fun i _ ↦ by congr 1; ring

/-- Partial positive-characteristic logarithmic-factor criterion (Proposition 6.2,
`main.tex:795-811`): if invariant irreducible polynomials `F i` satisfy a `K(z^p)`-linear cofactor
relation `∑ i, lam i • Θ_{F_i} = dω` and `dω ≠ 0`, then there is a nonzero
$\partial$-logarithmic `1`-form `η` with `ω ∧ η = dω`. -/
theorem exists_logarithmic_wedge_eq_deRhamDiff_of_ne_zero {p r m : ℕ} [Fact p.Prime]
    (ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K]))
    (hdω : deRhamDiff K (FractionRing (MvPolynomial (Fin n) K))
      (toRatForm K n r ω : ExteriorAlgebra _ _) ≠ 0)
    (F : Fin m → MvPolynomial (Fin n) K) (hF_irred : ∀ i, Irreducible (F i))
    (hF_inv : ∀ i, IsInvariantPoly K n ω (F i))
    (lam : Fin m → FractionRing (MvPolynomial (Fin n) K))
    (hlam : ∀ i, lam i ∈ ratDiffConstants K n p)
    (hrel : (∑ i : Fin m, lam i • (toRatForm K n (r + 1) (cofactor K n ω (F i)) :
        ExteriorAlgebra _ _)) =
      deRhamDiff K (FractionRing (MvPolynomial (Fin n) K))
        (toRatForm K n r ω : ExteriorAlgebra _ _)) :
    ∃ η : Ω[FractionRing (MvPolynomial (Fin n) K)⁄K],
      IsLogarithmicOneForm K n p η ∧ η ≠ 0 ∧
        (toRatForm K n r ω : ExteriorAlgebra _ _) * ExteriorAlgebra.ι _ η =
          deRhamDiff K (FractionRing (MvPolynomial (Fin n) K))
            (toRatForm K n r ω : ExteriorAlgebra _ _) := by
  let η := ∑ i : Fin m, lam i • polyDlog K n (F i)
  have hw : (toRatForm K n r ω : ExteriorAlgebra _ _) * ExteriorAlgebra.ι _ η =
      deRhamDiff K _ (toRatForm K n r ω : ExteriorAlgebra _ _) := by
    simp only [η, map_sum, LinearMap.map_smul, Finset.mul_sum, mul_smul_comm]
    exact (Finset.sum_congr rfl fun i _ ↦ by rw [toRatForm_cofactor_eq K n (hF_inv i)]).trans hrel
  refine ⟨η, (isLogarithmicOneForm_iff K n).mpr ⟨m, F, lam, hF_irred, hlam, rfl⟩, ?_, hw⟩
  intro h0; rw [h0, map_zero, mul_zero] at hw; exact hdω hw.symm

/-- Repaired integrating-factor criterion (Proposition 6.3, `main.tex:813-842`)
for integer cofactor coefficients `δ : Fin m → ℤ` over an arbitrary field `K`:
`∏ i, (algebraMap (F i)) ^ ((-1 : ℤ)^(r+1) * δ i)` is a rational integrating factor of `ω`. -/
theorem integratingFactor_of_int_cofactor_rel {r m : ℕ}
    (ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K]))
    (F : Fin m → MvPolynomial (Fin n) K) (hF : ∀ i, IsInvariantPoly K n ω (F i))
    (δ : Fin m → ℤ)
    (hrel : (∑ i : Fin m, (δ i : FractionRing (MvPolynomial (Fin n) K)) •
        (toRatForm K n (r + 1) (cofactor K n ω (F i)) : ExteriorAlgebra _ _)) =
      deRhamDiff K (FractionRing (MvPolynomial (Fin n) K))
        (toRatForm K n r ω : ExteriorAlgebra _ _)) :
    IsIntegratingFactor K n (toRatForm K n r ω)
      (∏ i : Fin m, (algebraMap (MvPolynomial (Fin n) K)
        (FractionRing (MvPolynomial (Fin n) K)) (F i)) ^ ((-1 : ℤ) ^ (r + 1) * δ i)) := by
  let S := FractionRing (MvPolynomial (Fin n) K)
  let u : Fin m → S := fun i ↦ algebraMap _ _ (F i)
  have hu : ∀ i, u i ≠ 0 := fun i ↦ rat_alg_ne K n (ne_zero_of_isInvariantPoly K n (hF i))
  let k : Fin m → ℤ := fun i ↦ (-1 : ℤ) ^ (r + 1) * δ i
  let f : S := ∏ i : Fin m, u i ^ k i
  rw [isIntegratingFactor_iff]
  refine ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ zpow_ne_zero (k i) (hu i), ?_⟩
  change deRhamDiff K S (f • (toRatForm K n r ω : ExteriorAlgebra _ _)) = 0
  have hDf : D K S f = f • ∑ i : Fin m, (k i : S) • polyDlog K n (F i) := by
    simpa [f, polyDlog_def, u] using D_rat_prod_zpow K n Finset.univ u (fun i _ ↦ hu i) k
  have hterm : (toRatForm K n r ω : ExteriorAlgebra _ _) *
      ExteriorAlgebra.ι S (∑ i : Fin m, (k i : S) • polyDlog K n (F i)) =
      ∑ i : Fin m, (k i : S) •
        (toRatForm K n (r + 1) (cofactor K n ω (F i)) : ExteriorAlgebra _ _) := by
    simp only [map_sum, LinearMap.map_smul, Finset.mul_sum, mul_smul_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [toRatForm_cofactor_eq K n (hF i)]
  rw [KaehlerDifferential.deRhamDiff_smul, hDf, (ExteriorAlgebra.ι S).map_smul, smul_mul_assoc,
    ι_mul_eq_neg_one_pow_smul_mul_ι _ (toRatForm K n r ω).2, smul_smul, hterm, Finset.smul_sum,
    ← hrel, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hp : (-1 : S) ^ r * (-1 : S) ^ (r + 1) = -1 := by
    rw [← pow_add, show r + (r + 1) = 2 * r + 1 by omega, pow_add, pow_mul, neg_one_sq]; simp
  rw [smul_smul, smul_smul, ← add_smul, show f * (-1 : S) ^ r * (k i : S) + f * (δ i : S) = 0 by
    dsimp [k]; push_cast; linear_combination f * (δ i : S) * hp, zero_smul]

/-- Repaired prime-characteristic integrating-factor criterion (Proposition 6.3,
`main.tex:813-842`): in prime characteristic `p` with `δ : Fin m → ZMod p`,
`G = ∏ i, (F i) ^ (((-1 : ZMod p)^(r+1) * δ i).val)` yields a polynomial integrating factor
`algebraMap G` of `ω`. -/
theorem integratingFactor_of_zmod_cofactor_rel {p r m : ℕ} [Fact p.Prime] [CharP K p]
    (ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K]))
    (F : Fin m → MvPolynomial (Fin n) K) (hF : ∀ i, IsInvariantPoly K n ω (F i))
    (δ : Fin m → ZMod p)
    (hrel : (∑ i : Fin m,
        algebraMap K (FractionRing (MvPolynomial (Fin n) K)) (ZMod.cast (δ i)) •
          (toRatForm K n (r + 1) (cofactor K n ω (F i)) : ExteriorAlgebra _ _)) =
      deRhamDiff K (FractionRing (MvPolynomial (Fin n) K))
        (toRatForm K n r ω : ExteriorAlgebra _ _)) :
    IsIntegratingFactor K n (toRatForm K n r ω)
      (algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
        (∏ i : Fin m, (F i) ^ ((((-1 : ZMod p) ^ (r + 1)) * δ i).val))) := by
  let e : Fin m → ℕ := fun i ↦ (((-1 : ZMod p) ^ (r + 1)) * δ i).val
  let δ' : Fin m → ℤ := fun i ↦ (-1 : ℤ) ^ (r + 1) * (e i : ℤ)
  have h1 : (-1 : ℤ) ^ (r + 1) * (-1 : ℤ) ^ (r + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hf : algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
        (∏ i, (F i) ^ e i) =
      ∏ i, (algebraMap (MvPolynomial (Fin n) K) _ (F i)) ^ ((-1 : ℤ) ^ (r + 1) * δ' i) := by
    rw [map_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show (-1 : ℤ) ^ (r + 1) * δ' i = e i by dsimp [δ']; linear_combination e i * h1,
      zpow_natCast, map_pow]
  have hcast : ∀ i : Fin m, (δ' i : FractionRing (MvPolynomial (Fin n) K)) =
      algebraMap K _ (ZMod.cast (δ i)) := fun i ↦ by
    have hK : ((e i : ℕ) : K) = (-1 : K) ^ (r + 1) * (ZMod.cast (δ i) : K) := by
      calc ((e i : ℕ) : K) = ZMod.castHom (dvd_refl p) K ((e i : ℕ) : ZMod p) := by simp
        _ = ZMod.castHom (dvd_refl p) K ((-1 : ZMod p) ^ (r + 1) * δ i) := by
          rw [ZMod.natCast_zmod_val]
        _ = (-1 : K) ^ (r + 1) * (ZMod.cast (δ i) : K) := by simp
    dsimp [δ']; push_cast
    rw [show (e i : FractionRing (MvPolynomial (Fin n) K)) =
        algebraMap K _ ((-1 : K) ^ (r + 1) * ZMod.cast (δ i)) by rw [← hK, map_natCast]]
    simp only [map_mul, map_pow, map_neg, map_one]
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hf]; exact integratingFactor_of_int_cofactor_rel K n ω F hF δ' (by simpa [hcast] using hrel)

end CofactorIntegratingFactors

section TwoVariableForms

variable (K : Type*) [Field K]

private lemma D_X_ne_zero {n : ℕ} (i : Fin n) : D K (MvPolynomial (Fin n) K) (X i) ≠ 0 :=
  fun h0 ↦ (one_ne_zero (α := MvPolynomial (Fin n) K))
    (by simpa using (D_poly_eq_zero_iff_forall_pderiv K n (X i)).mp h0 i)

private lemma twoVar_swap :
    ExteriorAlgebra.ι (MvPolynomial (Fin 2) K)
        (D K (MvPolynomial (Fin 2) K) (X 1)) *
      ExteriorAlgebra.ι (MvPolynomial (Fin 2) K)
        (D K (MvPolynomial (Fin 2) K) (X 0)) =
    -(ExteriorAlgebra.ι (MvPolynomial (Fin 2) K)
        (D K (MvPolynomial (Fin 2) K) (X 0)) *
      ExteriorAlgebra.ι (MvPolynomial (Fin 2) K)
        (D K (MvPolynomial (Fin 2) K) (X 1))) :=
  eq_neg_of_add_eq_zero_right (ExteriorAlgebra.ι_add_mul_swap _ _)

private lemma D_poly_twoVar (F : MvPolynomial (Fin 2) K) :
    D K (MvPolynomial (Fin 2) K) F =
      MvPolynomial.pderiv 0 F • D K _ (X 0) + MvPolynomial.pderiv 1 F • D K _ (X 1) := by
  have hrep := ((polyKaehlerBasis K 2).sum_repr (D K (MvPolynomial (Fin 2) K) F)).symm
  rw [Fin.sum_univ_two] at hrep
  simpa [polyKaehlerBasis_def, KaehlerDifferential.mvPolynomialBasis_repr_apply] using hrep

private lemma deRhamDiff_poly_twoVar_oneForm (A B : MvPolynomial (Fin 2) K) :
    deRhamDiff K (MvPolynomial (Fin 2) K)
        (A • ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 2) K) (X 0)) +
          B • ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 2) K) (X 1))) =
      (MvPolynomial.pderiv 0 B - MvPolynomial.pderiv 1 A) •
        (ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 2) K) (X 0)) *
          ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 2) K) (X 1))) := by
  rw [map_add, KaehlerDifferential.deRhamDiff_smul, KaehlerDifferential.deRhamDiff_smul,
    KaehlerDifferential.deRhamDiff_ι_D, KaehlerDifferential.deRhamDiff_ι_D, smul_zero, smul_zero,
    add_zero, add_zero, D_poly_twoVar K A, D_poly_twoVar K B]
  simp only [map_add, LinearMap.map_smul, add_mul, smul_mul_assoc, ExteriorAlgebra.ι_sq_zero,
    smul_zero, zero_add, add_zero]
  rw [twoVar_swap K, smul_neg, add_comm, ← sub_eq_add_neg, sub_smul]

private lemma twoVar_oneForm_cofactor
    {ω : ↥(⋀[MvPolynomial (Fin 2) K]^1 Ω[MvPolynomial (Fin 2) K⁄K])}
    {A B F C₀ : MvPolynomial (Fin 2) K}
    (hω : (ω : ExteriorAlgebra (MvPolynomial (Fin 2) K) Ω[MvPolynomial (Fin 2) K⁄K]) =
      A • ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 2) K) (X 0)) +
        B • ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 2) K) (X 1)))
    (hDF : D K (MvPolynomial (Fin 2) K) F ≠ 0)
    (hdiv : A * MvPolynomial.pderiv 1 F - B * MvPolynomial.pderiv 0 F = F * C₀) :
    IsInvariantPoly K 2 ω F ∧
      (cofactor K 2 ω F :
          ExteriorAlgebra (MvPolynomial (Fin 2) K) Ω[MvPolynomial (Fin 2) K⁄K]) =
        C₀ • (ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 2) K) (X 0)) *
          ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 2) K) (X 1))) := by
  let R := MvPolynomial (Fin 2) K
  let Θ : ↥(⋀[R]^2 Ω[R⁄K]) :=
    ⟨C₀ • (ExteriorAlgebra.ι R (D K R (X 0)) * ExteriorAlgebra.ι R (D K R (X 1))),
      Submodule.smul_mem _ _ (SetLike.mul_mem_graded
        (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)
        (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _))⟩
  have hwedge : (ω : ExteriorAlgebra R Ω[R⁄K]) * ExteriorAlgebra.ι _ (D K R F) =
      F • (Θ : ExteriorAlgebra _ _) := by
    rw [hω, D_poly_twoVar K F, map_add, LinearMap.map_smul, LinearMap.map_smul]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ExteriorAlgebra.ι_sq_zero,
      smul_zero, zero_add, add_zero, smul_smul]
    rw [twoVar_swap K, smul_neg, ← neg_smul, ← add_smul, mul_comm _ A, mul_comm _ B, add_comm,
      ← sub_eq_add_neg, hdiv]; dsimp [Θ]; rw [smul_smul]
  have hinv : IsInvariantPoly K 2 ω F := (isInvariantPoly_iff K 2).mpr ⟨hDF, Θ, hwedge⟩
  exact ⟨hinv, by rw [← eq_cofactor K 2 hinv hwedge]⟩

private lemma twoVar_oneForm_deRham_eq
    {ω : ↥(⋀[MvPolynomial (Fin 2) K]^1 Ω[MvPolynomial (Fin 2) K⁄K])}
    {A B : MvPolynomial (Fin 2) K}
    (hω : (ω : ExteriorAlgebra (MvPolynomial (Fin 2) K) Ω[MvPolynomial (Fin 2) K⁄K]) =
      A • ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 2) K) (X 0)) +
        B • ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 2) K) (X 1)))
    (F C₀ : Fin 2 → MvPolynomial (Fin 2) K) (c : Fin 2 → K)
    (hcof : ∀ i, (cofactor K 2 ω (F i) :
        ExteriorAlgebra (MvPolynomial (Fin 2) K) Ω[MvPolynomial (Fin 2) K⁄K]) =
      C₀ i • (ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 2) K) (X 0)) *
        ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 2) K) (X 1))))
    (hlin : C (c 0) * C₀ 0 + C (c 1) * C₀ 1 =
      MvPolynomial.pderiv 0 B - MvPolynomial.pderiv 1 A) :
    (∑ i : Fin 2, algebraMap K (FractionRing (MvPolynomial (Fin 2) K)) (c i) •
        (toRatForm K 2 2 (cofactor K 2 ω (F i)) : ExteriorAlgebra _ _)) =
      deRhamDiff K (FractionRing (MvPolynomial (Fin 2) K))
        (toRatForm K 2 1 ω : ExteriorAlgebra _ _) := by
  let φ := IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  have hpoly : (C (c 0) : MvPolynomial (Fin 2) K) •
        (cofactor K 2 ω (F 0) : ExteriorAlgebra _ _) +
      (C (c 1) : MvPolynomial (Fin 2) K) •
        (cofactor K 2 ω (F 1) : ExteriorAlgebra _ _) =
      deRhamDiff K (MvPolynomial (Fin 2) K) (ω : ExteriorAlgebra _ _) := by
    rw [hcof 0, hcof 1, hω, deRhamDiff_poly_twoVar_oneForm, smul_smul, smul_smul, ← add_smul,
      hlin]
  have hmap := congrArg (KaehlerDifferential.mapExterior φ) hpoly
  rw [map_add, KaehlerDifferential.mapExterior_smul, KaehlerDifferential.mapExterior_smul,
    KaehlerDifferential.mapExterior_deRhamDiff] at hmap
  simp only [MvPolynomial.C_eq_algebraMap, AlgHom.commutes] at hmap
  simpa only [Fin.sum_univ_two, coe_toRatForm_apply] using hmap

end TwoVariableForms

section LotkaVolterra

variable (K : Type*) [Field K]

/-- The Lotka–Volterra polynomial `1`-form `y(γ - δ x) dx + x(α - β y) dy` on `K^2`
(Example 6.5, `main.tex:864-868`). -/
noncomputable def lotkaVolterraForm (α β γ δ : K) :
    ↥(⋀[MvPolynomial (Fin 2) K]^1 Ω[MvPolynomial (Fin 2) K⁄K]) :=
  ⟨((X 1 : MvPolynomial (Fin 2) K) * (C γ - C δ * X 0)) •
      ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 2) K) (X 0)) +
    ((X 0 : MvPolynomial (Fin 2) K) * (C α - C β * X 1)) •
      ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 2) K) (X 1)),
    Submodule.add_mem _ (Submodule.smul_mem _ _ (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _))
      (Submodule.smul_mem _ _ (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _))⟩

/-- Unfolding lemma for `lotkaVolterraForm`. -/
lemma lotkaVolterraForm_def (α β γ δ : K) :
    lotkaVolterraForm K α β γ δ =
      ⟨((X 1 : MvPolynomial (Fin 2) K) * (C γ - C δ * X 0)) •
          ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 2) K) (X 0)) +
        ((X 0 : MvPolynomial (Fin 2) K) * (C α - C β * X 1)) •
          ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 2) K) (X 1)),
        Submodule.add_mem _
          (Submodule.smul_mem _ _ (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _))
          (Submodule.smul_mem _ _ (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _))⟩ := by
  rfl

/-- Underlying exterior algebra element of `lotkaVolterraForm`. -/
@[simp]
theorem coe_lotkaVolterraForm (α β γ δ : K) :
    (lotkaVolterraForm K α β γ δ :
        ExteriorAlgebra (MvPolynomial (Fin 2) K) Ω[MvPolynomial (Fin 2) K⁄K]) =
      ((X 1 : MvPolynomial (Fin 2) K) * (C γ - C δ * X 0)) •
        ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 2) K) (X 0)) +
      ((X 0 : MvPolynomial (Fin 2) K) * (C α - C β * X 1)) •
        ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 2) K) (X 1)) := by
  rw [lotkaVolterraForm_def]

/-- For the Lotka–Volterra `1`-form, `x = X 0` is invariant with cofactor
`Θ_x = (β y - α) dx ∧ dy` (`main.tex:869-872`). -/
theorem lotka_volterra_cofactor_x (α β γ δ : K) :
    IsInvariantPoly K 2 (lotkaVolterraForm K α β γ δ) (X 0) ∧
      (cofactor K 2 (lotkaVolterraForm K α β γ δ) (X 0) :
          ExteriorAlgebra (MvPolynomial (Fin 2) K) Ω[MvPolynomial (Fin 2) K⁄K]) =
        ((C β : MvPolynomial (Fin 2) K) * X 1 - C α) •
          (ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 2) K) (X 0)) *
            ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 2) K) (X 1))) :=
  twoVar_oneForm_cofactor K (coe_lotkaVolterraForm K α β γ δ) (D_X_ne_zero K 0) (by
    simp only [MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    ring)

/-- For the Lotka–Volterra `1`-form, `y = X 1` is invariant with corrected cofactor
`Θ_y = (γ - δ x) dx ∧ dy` (correcting `main.tex:875`). -/
theorem lotka_volterra_cofactor_y (α β γ δ : K) :
    IsInvariantPoly K 2 (lotkaVolterraForm K α β γ δ) (X 1) ∧
      (cofactor K 2 (lotkaVolterraForm K α β γ δ) (X 1) :
          ExteriorAlgebra (MvPolynomial (Fin 2) K) Ω[MvPolynomial (Fin 2) K⁄K]) =
        ((C γ : MvPolynomial (Fin 2) K) - C δ * X 0) •
          (ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 2) K) (X 0)) *
            ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 2) K) (X 1))) :=
  twoVar_oneForm_cofactor K (coe_lotkaVolterraForm K α β γ δ) (D_X_ne_zero K 1) (by
    simp only [MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    ring)

/-- The printed cofactor `(γ y - δ) dx ∧ dy` at `main.tex:875` differs from the actual
cofactor `(γ - δ x) dx ∧ dy` of `y = X 1` for `lotkaVolterraForm` whenever `γ ≠ 0 ∨ δ ≠ 0`. -/
theorem lotka_volterra_cofactor_y_printed_erratum (α β γ δ : K) (h : γ ≠ 0 ∨ δ ≠ 0) :
    (cofactor K 2 (lotkaVolterraForm K α β γ δ) (X 1) :
        ExteriorAlgebra (MvPolynomial (Fin 2) K) Ω[MvPolynomial (Fin 2) K⁄K]) ≠
      ((C γ : MvPolynomial (Fin 2) K) * X 1 - C δ) •
        (ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 2) K) (X 0)) *
          ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 2) K) (X 1))) := by
  intro heq
  rw [(lotka_volterra_cofactor_y K α β γ δ).2] at heq
  let φ : MvPolynomial (Fin 2) K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
    IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  have hmap := congrArg (KaehlerDifferential.mapExterior φ) heq
  simp only [KaehlerDifferential.mapExterior_smul, map_mul, KaehlerDifferential.mapExterior_ι,
    KaehlerDifferential.mapSemilinear_D] at hmap
  have hne : (exteriorPower.ιMulti (FractionRing (MvPolynomial (Fin 2) K)) 2
      (ratKaehlerBasis K 2) :
      ExteriorAlgebra (FractionRing (MvPolynomial (Fin 2) K))
        Ω[FractionRing (MvPolynomial (Fin 2) K)⁄K]) ≠ 0 := by
    intro h0
    exact (exteriorPower.ιMulti_ne_zero_iff (K := FractionRing (MvPolynomial (Fin 2) K))
      (ratKaehlerBasis K 2)).mpr (ratKaehlerBasis K 2).linearIndependent (Subtype.ext h0)
  have h2eq : (exteriorPower.ιMulti (FractionRing (MvPolynomial (Fin 2) K)) 2
        (ratKaehlerBasis K 2) :
        ExteriorAlgebra (FractionRing (MvPolynomial (Fin 2) K))
          Ω[FractionRing (MvPolynomial (Fin 2) K)⁄K]) =
      ExteriorAlgebra.ι _ (D K _ (φ (X 0))) * ExteriorAlgebra.ι _ (D K _ (φ (X 1))) := by
    rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply,
      ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]
    change ExteriorAlgebra.ι _ (ratKaehlerBasis K 2 0) *
      ExteriorAlgebra.ι _ (ratKaehlerBasis K 2 1) = _
    rw [ratKaehlerBasis_apply, ratKaehlerBasis_apply]; rfl
  rw [← h2eq] at hmap
  have hsub : (φ ((C γ : MvPolynomial (Fin 2) K) - C δ * X 0) -
        φ ((C γ : MvPolynomial (Fin 2) K) * X 1 - C δ)) •
      (exteriorPower.ιMulti (FractionRing (MvPolynomial (Fin 2) K)) 2 (ratKaehlerBasis K 2) :
        ExteriorAlgebra (FractionRing (MvPolynomial (Fin 2) K))
          Ω[FractionRing (MvPolynomial (Fin 2) K)⁄K]) = 0 := by
    rw [sub_smul, hmap, sub_self]
  have hcoef : ((C γ : MvPolynomial (Fin 2) K) - C δ * X 0) =
      (C γ : MvPolynomial (Fin 2) K) * X 1 - C δ :=
    IsFractionRing.injective (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
      (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne))
  have h00 := congrArg (MvPolynomial.eval ![0, 0]) hcoef
  have h10 := congrArg (MvPolynomial.eval ![1, 0]) hcoef
  simp only [map_sub, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, sub_zero, mul_one, zero_sub] at h00 h10
  have hγ : γ = 0 := by
    have : γ - δ = -δ := h10
    calc γ = (γ - δ) + δ := by ring
      _ = -δ + δ := by rw [this]
      _ = 0 := neg_add_cancel δ
  have hδ : δ = 0 := by
    have h0' : γ = -δ := h00
    rw [hγ] at h0'
    exact neg_eq_zero.mp h0'.symm
  exact h.elim (fun hγ0 ↦ hγ0 hγ) (fun hδ0 ↦ hδ0 hδ)

private lemma lotka_volterra_deRham_eq (α β γ δ : K) :
    (∑ i : Fin 2, algebraMap K (FractionRing (MvPolynomial (Fin 2) K)) (-1 : K) •
        (toRatForm K 2 2 (cofactor K 2 (lotkaVolterraForm K α β γ δ) (![X 0, X 1] i)) :
          ExteriorAlgebra _ _)) =
      deRhamDiff K (FractionRing (MvPolynomial (Fin 2) K))
        (toRatForm K 2 1 (lotkaVolterraForm K α β γ δ) : ExteriorAlgebra _ _) := by
  refine twoVar_oneForm_deRham_eq K (coe_lotkaVolterraForm K α β γ δ)
    ![X 0, X 1] ![C β * X 1 - C α, C γ - C δ * X 0] (fun _ ↦ -1) (fun i ↦ ?_) ?_
  · fin_cases i
    · exact (lotka_volterra_cofactor_x K α β γ δ).2
    · exact (lotka_volterra_cofactor_y K α β γ δ).2
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, map_one,
      Derivation.leibniz, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
      MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
      map_sub, MvPolynomial.pderiv_C, mul_zero, smul_eq_mul, mul_one,
      sub_self, add_zero, zero_add]
    ring

/-- Over any field `K`, `(x₀ * x₁)⁻¹` is a rational integrating factor of `lotkaVolterraForm`
(Example 6.5, `main.tex:885`). -/
theorem lotka_volterra_integratingFactor (α β γ δ : K) :
    IsIntegratingFactor K 2 (toRatForm K 2 1 (lotkaVolterraForm K α β γ δ))
      (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (X 0 * X 1))⁻¹ := by
  let S := FractionRing (MvPolynomial (Fin 2) K)
  let F : Fin 2 → MvPolynomial (Fin 2) K := ![X 0, X 1]
  have hF : ∀ i, IsInvariantPoly K 2 (lotkaVolterraForm K α β γ δ) (F i) := fun i ↦ by
    fin_cases i
    · exact (lotka_volterra_cofactor_x K α β γ δ).1
    · exact (lotka_volterra_cofactor_y K α β γ δ).1
  have hrel : (∑ i : Fin 2, ((-1 : ℤ) : S) •
        (toRatForm K 2 2 (cofactor K 2 (lotkaVolterraForm K α β γ δ) (F i)) :
          ExteriorAlgebra S Ω[S⁄K])) =
      deRhamDiff K S
        (toRatForm K 2 1 (lotkaVolterraForm K α β γ δ) : ExteriorAlgebra S Ω[S⁄K]) := by
    have h := lotka_volterra_deRham_eq K α β γ δ
    rw [Fin.sum_univ_two] at h ⊢
    simpa only [F, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg, Int.cast_one,
      map_neg, map_one] using h
  have hif := integratingFactor_of_int_cofactor_rel K 2 (lotkaVolterraForm K α β γ δ) F hF
    (fun _ ↦ -1) hrel
  have hf_eq : (∏ i : Fin 2, (algebraMap (MvPolynomial (Fin 2) K) S (F i)) ^
        ((-1 : ℤ) ^ (1 + 1) * (-1 : ℤ))) =
      (algebraMap (MvPolynomial (Fin 2) K) S (X 0 * X 1))⁻¹ := by
    rw [Fin.prod_univ_two]; simp [F, map_mul, mul_comm]
  rwa [hf_eq] at hif

/-- In characteristic `2`, `algebraMap (X 0 * X 1)` is a polynomial integrating factor of
`lotkaVolterraForm` (Example 6.5, `main.tex:864-887`). -/
theorem lotka_volterra_poly_integratingFactor_charTwo [CharP K 2] (α β γ δ : K) :
    IsIntegratingFactor K 2 (toRatForm K 2 1 (lotkaVolterraForm K α β γ δ))
      (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (X 0 * X 1)) := by
  let S := FractionRing (MvPolynomial (Fin 2) K)
  let F : Fin 2 → MvPolynomial (Fin 2) K := ![X 0, X 1]
  have hF : ∀ i, IsInvariantPoly K 2 (lotkaVolterraForm K α β γ δ) (F i) := fun i ↦ by
    fin_cases i
    · exact (lotka_volterra_cofactor_x K α β γ δ).1
    · exact (lotka_volterra_cofactor_y K α β γ δ).1
  have hcast : (ZMod.cast (1 : ZMod 2) : K) = (-1 : K) := by
    rw [ZMod.cast_one (dvd_refl 2), eq_neg_iff_add_eq_zero]
    simpa [one_add_one_eq_two] using CharP.cast_eq_zero K 2
  have hrel : (∑ i : Fin 2, algebraMap K S (ZMod.cast ((fun _ : Fin 2 ↦ (1 : ZMod 2)) i)) •
        (toRatForm K 2 2 (cofactor K 2 (lotkaVolterraForm K α β γ δ) (F i)) :
          ExteriorAlgebra S Ω[S⁄K])) =
      deRhamDiff K S
        (toRatForm K 2 1 (lotkaVolterraForm K α β γ δ) : ExteriorAlgebra S Ω[S⁄K]) := by
    have h := lotka_volterra_deRham_eq K α β γ δ
    rw [Fin.sum_univ_two] at h ⊢
    simpa only [F, Matrix.cons_val_zero, Matrix.cons_val_one, hcast] using h
  have hif := integratingFactor_of_zmod_cofactor_rel K 2 (lotkaVolterraForm K α β γ δ) F hF
    (fun _ ↦ 1) hrel
  have hprod : (∏ i : Fin 2, (F i) ^
      ((((-1 : ZMod 2) ^ (1 + 1)) * (1 : ZMod 2)).val)) = X 0 * X 1 := by
    rw [Fin.prod_univ_two]; simp [F, ZMod.val_one]
  rwa [hprod] at hif

end LotkaVolterra

section FirstIntegralAndSharpness

variable (K : Type*) [Field K]

/-- Every rational `1`-form admitting a rational first integral admits a rational integrating
factor (Remark 6.7, `main.tex:942-944`, `r = 1`). -/
theorem integratingFactor_of_rationalFirstIntegral_one {n : ℕ}
    {ω : ↥(⋀[FractionRing (MvPolynomial (Fin n) K)]^1
      Ω[FractionRing (MvPolynomial (Fin n) K)⁄K])}
    {f : FractionRing (MvPolynomial (Fin n) K)} (hf : IsRationalFirstIntegral K n ω f) :
    ∃ h : FractionRing (MvPolynomial (Fin n) K), IsIntegratingFactor K n ω h := by
  let S := FractionRing (MvPolynomial (Fin n) K)
  obtain ⟨hdf, hwedge⟩ := (isRationalFirstIntegral_iff K n).mp hf
  let η : Ω[S⁄K] := ExteriorAlgebra.ιInv (ω : ExteriorAlgebra S Ω[S⁄K])
  have hω_eq : (ω : ExteriorAlgebra S Ω[S⁄K]) = ExteriorAlgebra.ι S η :=
    (TauCeti.ExteriorAlgebra.ι_ιInv_of_mem_exteriorPower_one ω.2).symm
  have hli : LinearIndependent S (fun _ : Fin 1 ↦ D K S f) := by
    rw [Fintype.linearIndependent_iff]; intro g hg i; rw [Fin.sum_univ_one] at hg
    simpa [Fin.eq_zero i] using (smul_eq_zero.mp hg).resolve_right hdf
  have hmul0 : ExteriorAlgebra.ι S η *
      (exteriorPower.ιMulti S 1 (fun _ : Fin 1 ↦ D K S f) : ExteriorAlgebra S Ω[S⁄K]) = 0 := by
    rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply,
      ExteriorAlgebra.ιMulti_zero_apply, mul_one, ← hω_eq]; exact hwedge
  have hmem := (TauCeti.exteriorPower.mem_span_range_iff_ι_mul_ιMulti_eq_zero hli η).mpr hmul0
  rw [show Set.range (fun _ : Fin 1 ↦ D K S f) = {D K S f} by ext; simp,
    Submodule.mem_span_singleton] at hmem
  obtain ⟨g, hg⟩ := hmem
  by_cases hg0 : g = 0
  · refine ⟨1, (isIntegratingFactor_iff K n).mpr ⟨one_ne_zero, ?_⟩⟩
    rw [hω_eq, ← hg, hg0, zero_smul, map_zero, smul_zero, map_zero]
  · refine ⟨g⁻¹, (isIntegratingFactor_iff K n).mpr ⟨inv_ne_zero hg0, ?_⟩⟩
    rw [hω_eq, ← hg, (ExteriorAlgebra.ι S).map_smul, smul_smul, inv_mul_cancel₀ hg0, one_smul,
      KaehlerDifferential.deRhamDiff_ι_D]

/-- Sharpness `2`-form `ω = dx₀ ∧ dx₁ + x₂ • (dx₀ ∧ dx₃)` on `K^4` showing that the `1`-form
remark (`main.tex:942-944`) fails for `r ≥ 2`. -/
noncomputable def sharpnessFirstIntegralForm :
    ↥(⋀[MvPolynomial (Fin 4) K]^2 Ω[MvPolynomial (Fin 4) K⁄K]) :=
  ⟨ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 4) K) (X 0)) *
      ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 4) K) (X 1)) +
    (X 2 : MvPolynomial (Fin 4) K) •
      (ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 4) K) (X 0)) *
        ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 4) K) (X 3))),
    Submodule.add_mem _
      (SetLike.mul_mem_graded (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)
        (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _))
      (Submodule.smul_mem _ _ (SetLike.mul_mem_graded
        (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)
        (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)))⟩

/-- Unfolding lemma for `sharpnessFirstIntegralForm`. -/
lemma sharpnessFirstIntegralForm_def :
    sharpnessFirstIntegralForm K =
      ⟨ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 4) K) (X 0)) *
          ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 4) K) (X 1)) +
        (X 2 : MvPolynomial (Fin 4) K) •
          (ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 4) K) (X 0)) *
            ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 4) K) (X 3))),
        Submodule.add_mem _
          (SetLike.mul_mem_graded (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)
            (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _))
          (Submodule.smul_mem _ _ (SetLike.mul_mem_graded
            (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)
            (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)))⟩ := by
  rfl

/-- Underlying exterior algebra element of `sharpnessFirstIntegralForm`. -/
@[simp]
theorem coe_sharpnessFirstIntegralForm :
    (sharpnessFirstIntegralForm K :
        ExteriorAlgebra (MvPolynomial (Fin 4) K) Ω[MvPolynomial (Fin 4) K⁄K]) =
      ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 4) K) (X 0)) *
        ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 4) K) (X 1)) +
      (X 2 : MvPolynomial (Fin 4) K) •
        (ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 4) K) (X 0)) *
          ExteriorAlgebra.ι _ (D K (MvPolynomial (Fin 4) K) (X 3))) := by
  rw [sharpnessFirstIntegralForm_def]

private lemma sharpness_exterior_elim {S M : Type*} [Field S] [AddCommGroup M] [Module S M]
    (e : Fin 4 → M)
    (hne : ∀ f : Fin 4 → Fin 4, Function.Injective f →
      ExteriorAlgebra.ι S (e (f 0)) * ExteriorAlgebra.ι S (e (f 1)) *
        ExteriorAlgebra.ι S (e (f 2)) * ExteriorAlgebra.ι S (e (f 3)) ≠ 0)
    (c : Fin 4 → S) (x₂ h : S)
    (heq : (∑ j : Fin 4, c j • (ExteriorAlgebra.ι S (e j) *
        (ExteriorAlgebra.ι S (e 0) * ExteriorAlgebra.ι S (e 1) +
          x₂ • (ExteriorAlgebra.ι S (e 0) * ExteriorAlgebra.ι S (e 3))))) +
      h • (ExteriorAlgebra.ι S (e 2) * ExteriorAlgebra.ι S (e 0) * ExteriorAlgebra.ι S (e 3)) =
      0) : h = 0 := by
  let ι : M →ₗ[S] ExteriorAlgebra S M := ExteriorAlgebra.ι S
  have hsq : ∀ a : M, ι a * ι a = 0 := ExteriorAlgebra.ι_sq_zero
  have hswap : ∀ a b : M, ι a * ι b = -(ι b * ι a) :=
    fun a b ↦ eq_neg_of_add_eq_zero_right (ExteriorAlgebra.ι_add_mul_swap (R := S) b a)
  have haba : ∀ a b : M, ι a * ι b * ι a = 0 := fun a b ↦ by
    rw [mul_assoc, hswap b a, mul_neg, ← mul_assoc, hsq, zero_mul, neg_zero]
  have hd3 := congrArg (· * ι (e 3)) heq
  have hd1 := congrArg (· * ι (e 1)) heq
  have h033 : ∀ a, (ι a * (ι (e 0) * ι (e 3))) * ι (e 3) = 0 :=
    fun a ↦ by rw [mul_assoc, mul_assoc, hsq, mul_zero, mul_zero]
  have h011 : ∀ a, (ι a * (ι (e 0) * ι (e 1))) * ι (e 1) = 0 :=
    fun a ↦ by rw [mul_assoc, mul_assoc, hsq, mul_zero, mul_zero]
  have hz3 : ∀ {j : Fin 4}, ι (e j) * ι (e 0) * ι (e 1) * ι (e 3) = 0 →
      c j • (ι (e j) * (ι (e 0) * ι (e 1) + x₂ • (ι (e 0) * ι (e 3)))) * ι (e 3) = 0 := by
    intro j hj
    rw [smul_mul_assoc, mul_add, mul_smul_comm, add_mul, smul_mul_assoc, h033, smul_zero, add_zero,
      ← mul_assoc (ι (e j)), hj, smul_zero]
  rw [zero_mul, add_mul, Finset.sum_mul, smul_mul_assoc, mul_assoc, hsq, mul_zero, smul_zero,
    add_zero, Fin.sum_univ_four,
    hz3 (j := 0) (by rw [hsq, zero_mul, zero_mul]),
    hz3 (j := 1) (by rw [haba (e 1) (e 0), zero_mul]),
    hz3 (j := 3) (by rw [mul_assoc _ (ι (e 1)) (ι (e 3)), hswap (e 1) (e 3), mul_neg,
      ← mul_assoc, haba (e 3) (e 0), zero_mul, neg_zero]),
    zero_add, zero_add, add_zero, smul_mul_assoc, mul_add, mul_smul_comm, add_mul, smul_mul_assoc,
    h033, smul_zero, add_zero] at hd3
  dsimp only [ι] at hd3; rw [← mul_assoc] at hd3
  have hc2 : c 2 = 0 := by
    by_contra hne2; have h0 := congrArg ((c 2)⁻¹ • ·) hd3
    rw [smul_smul, inv_mul_cancel₀ hne2, one_smul, smul_zero] at h0
    exact hne ![2, 0, 1, 3] (by decide) h0
  have hz1 : ∀ {j : Fin 4}, ι (e j) * ι (e 0) * ι (e 3) * ι (e 1) = 0 →
      c j • (ι (e j) * (ι (e 0) * ι (e 1) + x₂ • (ι (e 0) * ι (e 3)))) * ι (e 1) = 0 := by
    intro j hj
    rw [smul_mul_assoc, mul_add, mul_smul_comm, add_mul, smul_mul_assoc, h011, zero_add,
      ← mul_assoc (ι (e j)), hj, smul_zero, smul_zero]
  rw [zero_mul, add_mul, Finset.sum_mul, smul_mul_assoc, Fin.sum_univ_four, hc2, zero_smul,
    zero_mul,
    hz1 (j := 0) (by rw [hsq, zero_mul, zero_mul]),
    hz1 (j := 1) (by rw [mul_assoc _ (ι (e 3)) (ι (e 1)), hswap (e 3) (e 1), mul_neg,
      ← mul_assoc, haba (e 1) (e 0), zero_mul, neg_zero]),
    hz1 (j := 3) (by rw [haba (e 3) (e 0), zero_mul])] at hd1
  simp only [add_zero, zero_add] at hd1
  by_contra hh0; have h0 := congrArg (h⁻¹ • ·) hd1
  rw [smul_smul, inv_mul_cancel₀ hh0, one_smul, smul_zero] at h0
  exact hne ![2, 0, 3, 1] (by decide) h0

private lemma prod_four_ratKaehler_ne_zero (f : Fin 4 → Fin 4) (hf : Function.Injective f) :
    let S := FractionRing (MvPolynomial (Fin 4) K)
    let e : Fin 4 → Ω[S⁄K] := fun i ↦ D K S (algebraMap (MvPolynomial (Fin 4) K) S (X i))
    ExteriorAlgebra.ι S (e (f 0)) * ExteriorAlgebra.ι S (e (f 1)) *
      ExteriorAlgebra.ι S (e (f 2)) * ExteriorAlgebra.ι S (e (f 3)) ≠ 0 := by
  intro S e h0
  apply (exteriorPower.ιMulti_ne_zero_iff (K := S)
    (fun i : Fin 4 ↦ ratKaehlerBasis K 4 (f i))).mpr
    ((ratKaehlerBasis K 4).linearIndependent.comp f hf)
  apply Subtype.ext
  rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  simpa [e, Matrix.vecTail, ratKaehlerBasis_apply, ← mul_assoc] using h0

/-- Sharpness counterexample for `n = 4, r = 2` (Remark 6.7, `main.tex:942-944`): over any field
`K`, `ω = dx₀ ∧ dx₁ + x₂ • (dx₀ ∧ dx₃)` has rational first integral `algebraMap (X 0)` yet admits
no rational integrating factor. -/
theorem rationalFirstIntegral_without_integratingFactor_two :
    IsRationalFirstIntegral K 4 (toRatForm K 4 2 (sharpnessFirstIntegralForm K))
        (algebraMap (MvPolynomial (Fin 4) K) _ (X 0)) ∧
      ¬ ∃ h : FractionRing (MvPolynomial (Fin 4) K),
        IsIntegratingFactor K 4 (toRatForm K 4 2 (sharpnessFirstIntegralForm K)) h := by
  let S := FractionRing (MvPolynomial (Fin 4) K)
  let x : Fin 4 → S := fun i ↦ algebraMap (MvPolynomial (Fin 4) K) S (X i)
  let e : Fin 4 → Ω[S⁄K] := fun i ↦ D K S (x i)
  have hω_coe : (toRatForm K 4 2 (sharpnessFirstIntegralForm K) : ExteriorAlgebra S Ω[S⁄K]) =
      ExteriorAlgebra.ι S (e 0) * ExteriorAlgebra.ι S (e 1) +
        x 2 • (ExteriorAlgebra.ι S (e 0) * ExteriorAlgebra.ι S (e 3)) := by
    simp only [coe_toRatForm_apply, coe_sharpnessFirstIntegralForm, map_add, map_mul,
      KaehlerDifferential.mapExterior_smul, KaehlerDifferential.mapExterior_ι,
      KaehlerDifferential.mapSemilinear_D]; rfl
  have hswap : ∀ {a b : Ω[S⁄K]}, ExteriorAlgebra.ι S a * ExteriorAlgebra.ι S b =
      -(ExteriorAlgebra.ι S b * ExteriorAlgebra.ι S a) :=
    fun {a b} ↦ eq_neg_of_add_eq_zero_right (ExteriorAlgebra.ι_add_mul_swap (R := S) b a)
  refine ⟨(isRationalFirstIntegral_iff K 4).mpr ⟨?_, ?_⟩, ?_⟩
  · intro hD0
    have h := congrArg (fun ω ↦ (ratKaehlerBasis K 4).repr ω 0) hD0
    simp only [← ratKaehlerBasis_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      map_zero, Finsupp.zero_apply] at h; exact one_ne_zero h
  · rw [hω_coe, add_mul, smul_mul_assoc, mul_assoc, hswap (a := e 1), mul_neg, ← mul_assoc,
      ExteriorAlgebra.ι_sq_zero, zero_mul, neg_zero, mul_assoc, hswap (a := e 3), mul_neg,
      ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, neg_zero, smul_zero, add_zero]
  · rintro ⟨h, hh⟩; obtain ⟨hh0, hd0⟩ := (isIntegratingFactor_iff K 4).mp hh
    have hdω : deRhamDiff K S
        (toRatForm K 4 2 (sharpnessFirstIntegralForm K) : ExteriorAlgebra S Ω[S⁄K]) =
        ExteriorAlgebra.ι S (e 2) * ExteriorAlgebra.ι S (e 0) * ExteriorAlgebra.ι S (e 3) := by
      have h0 : ∀ a b : S, deRhamDiff K S
          (ExteriorAlgebra.ι S (D K S a) * ExteriorAlgebra.ι S (D K S b)) = 0 := fun a b ↦ by
        rw [KaehlerDifferential.deRhamDiff_mul, KaehlerDifferential.deRhamDiff_ι_D,
          KaehlerDifferential.deRhamDiff_ι_D, zero_mul, mul_zero, add_zero]
      rw [hω_coe, map_add, h0, zero_add, KaehlerDifferential.deRhamDiff_smul, h0, smul_zero,
        add_zero, ← mul_assoc]
    have hd0' := hd0; rw [KaehlerDifferential.deRhamDiff_smul, hdω, hω_coe] at hd0'
    let c : Fin 4 → S := fun j ↦ (ratKaehlerBasis K 4).repr (D K S h) j
    have hDh : D K S h = ∑ j : Fin 4, c j • e j := by
      simpa [c, ratKaehlerBasis_apply] using ((ratKaehlerBasis K 4).sum_repr (D K S h)).symm
    rw [hDh, map_sum, Finset.sum_mul] at hd0'
    exact hh0 (sharpness_exterior_elim e (prod_four_ratKaehler_ne_zero K) c (x 2) h
      (by simpa only [LinearMap.map_smul, smul_mul_assoc] using hd0'))

end FirstIntegralAndSharpness

section Factor2Disproof

/-- Counterexample `1`-form `ω = (1 + (x + 1/2) y) dx + x (x + 1) dy` over `ℚ` refuting
Proposition 6.3 (`main.tex:813-842`) when rational cofactor coefficients `δ_i ∉ ℤ`. -/
noncomputable def factor2CounterexampleForm :
    ↥(⋀[MvPolynomial (Fin 2) ℚ]^1 Ω[MvPolynomial (Fin 2) ℚ⁄ℚ]) :=
  ⟨(1 + ((X 0 : MvPolynomial (Fin 2) ℚ) + C (1 / 2 : ℚ)) * X 1) •
      ExteriorAlgebra.ι _ (D ℚ (MvPolynomial (Fin 2) ℚ) (X 0)) +
    ((X 0 : MvPolynomial (Fin 2) ℚ) * (X 0 + 1)) •
      ExteriorAlgebra.ι _ (D ℚ (MvPolynomial (Fin 2) ℚ) (X 1)),
    Submodule.add_mem _ (Submodule.smul_mem _ _ (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _))
      (Submodule.smul_mem _ _ (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _))⟩

/-- Unfolding lemma for `factor2CounterexampleForm`. -/
lemma factor2CounterexampleForm_def :
    factor2CounterexampleForm =
      ⟨(1 + ((X 0 : MvPolynomial (Fin 2) ℚ) + C (1 / 2 : ℚ)) * X 1) •
          ExteriorAlgebra.ι _ (D ℚ (MvPolynomial (Fin 2) ℚ) (X 0)) +
        ((X 0 : MvPolynomial (Fin 2) ℚ) * (X 0 + 1)) •
          ExteriorAlgebra.ι _ (D ℚ (MvPolynomial (Fin 2) ℚ) (X 1)),
        Submodule.add_mem _
          (Submodule.smul_mem _ _ (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _))
          (Submodule.smul_mem _ _ (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _))⟩ := by
  rfl

/-- Underlying exterior algebra element of `factor2CounterexampleForm`. -/
@[simp]
theorem coe_factor2CounterexampleForm :
    (factor2CounterexampleForm :
        ExteriorAlgebra (MvPolynomial (Fin 2) ℚ) Ω[MvPolynomial (Fin 2) ℚ⁄ℚ]) =
      (1 + ((X 0 : MvPolynomial (Fin 2) ℚ) + C (1 / 2 : ℚ)) * X 1) •
        ExteriorAlgebra.ι _ (D ℚ (MvPolynomial (Fin 2) ℚ) (X 0)) +
      ((X 0 : MvPolynomial (Fin 2) ℚ) * (X 0 + 1)) •
        ExteriorAlgebra.ι _ (D ℚ (MvPolynomial (Fin 2) ℚ) (X 1)) := by
  rw [factor2CounterexampleForm_def]

private noncomputable def toPolyY : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial (Polynomial ℚ) :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]

private noncomputable def fromPolyY : Polynomial (Polynomial ℚ) →+* MvPolynomial (Fin 2) ℚ :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (X 0)) (X 1)

private lemma toPolyY_injective : Function.Injective toPolyY := by
  have hinv : ∀ F : MvPolynomial (Fin 2) ℚ, fromPolyY (toPolyY F) = F := fun F ↦ by
    induction F using MvPolynomial.induction_on with
    | C a => simp [toPolyY, fromPolyY, Polynomial.algebraMap_eq]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, hp]; fin_cases i <;> simp [toPolyY, fromPolyY]
  exact fun _ _ h ↦ by simpa [hinv] using congrArg fromPolyY h

private lemma toPolyY_pderiv_one (F : MvPolynomial (Fin 2) ℚ) :
    toPolyY (MvPolynomial.pderiv 1 F) = Polynomial.derivative (toPolyY F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [toPolyY, Polynomial.algebraMap_eq]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
      Polynomial.derivative_mul]
    fin_cases i <;> dsimp
    · rw [MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), map_zero, mul_zero,
        zero_add, hp, show toPolyY (X 0) = Polynomial.C Polynomial.X by simp [toPolyY]]
      simp [mul_comm]
    · rw [MvPolynomial.pderiv_X_self, map_one, mul_one, hp,
        show toPolyY (X 1) = Polynomial.X by simp [toPolyY]]; simp; ring

private lemma coeff_toPolyY_pderiv_zero (F : MvPolynomial (Fin 2) ℚ) (k : ℕ) :
    (toPolyY (MvPolynomial.pderiv 0 F)).coeff k = Polynomial.derivative ((toPolyY F).coeff k) := by
  induction F using MvPolynomial.induction_on generalizing k with
  | C a =>
    rw [MvPolynomial.pderiv_C, map_zero, Polynomial.coeff_zero, toPolyY, aeval_C]
    change 0 = Polynomial.derivative ((Polynomial.C (Polynomial.C a)).coeff k)
    rw [Polynomial.coeff_C]; split_ifs <;> simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
      Polynomial.coeff_add]
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · rw [MvPolynomial.pderiv_X_self, map_one, mul_one,
        show toPolyY (X 0) = Polynomial.C Polynomial.X by simp [toPolyY],
        Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, hp, Polynomial.derivative_mul,
        Polynomial.derivative_X, mul_one]; ring
    · rw [MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), map_zero, mul_zero,
        Polynomial.coeff_zero, zero_add, show toPolyY (X 1) = Polynomial.X by simp [toPolyY]]
      cases k <;> simp [hp]

private lemma irred_X0_add_C (c : ℚ) : Irreducible ((X 0 : MvPolynomial (Fin 2) ℚ) + C c) := by
  have hc1 : ((X 0 : MvPolynomial (Fin 2) ℚ) + C c).coeff (Finsupp.single 0 1) = 1 := by
    simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C,
      Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)]
  have hne : (X 0 : MvPolynomial (Fin 2) ℚ) + C c ≠ 0 := fun h ↦ by simp [h] at hc1
  have hdeg : ((X 0 : MvPolynomial (Fin 2) ℚ) + C c).totalDegree = 1 := by
    refine le_antisymm ((MvPolynomial.totalDegree_add _ _).trans
      (max_le (MvPolynomial.totalDegree_X (0 : Fin 2)).le (by simp))) ?_
    have hm : Finsupp.single (0 : Fin 2) 1 ∈ ((X 0 : MvPolynomial (Fin 2) ℚ) + C c).support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hc1]; exact one_ne_zero)
    simpa [Finsupp.sum_single_index] using MvPolynomial.le_totalDegree hm
  have hU : ∀ {G : MvPolynomial (Fin 2) ℚ}, G ≠ 0 → G.totalDegree = 0 → IsUnit G :=
    fun {G} hG hd ↦ by
      have hC := totalDegree_eq_zero_iff_eq_C.mp hd
      have hc0 : G.coeff 0 ≠ 0 := fun h ↦ hG (by rw [hC, h, map_zero])
      exact isUnit_iff_exists_inv.mpr ⟨C (G.coeff 0)⁻¹, by
        nth_rw 1 [hC]; rw [← map_mul, mul_inv_cancel₀ hc0, map_one]⟩
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun A B hAB ↦ ?_⟩
  · have h := congrArg totalDegree u.mul_inv
    rw [hu, totalDegree_mul_of_isDomain hne (right_ne_zero_of_mul_eq_one u.mul_inv),
      hdeg, totalDegree_one] at h; omega
  · have hA0 : A ≠ 0 := fun h ↦ hne (by simp [hAB, h])
    have hB0 : B ≠ 0 := fun h ↦ hne (by simp [hAB, h])
    have hABd := congrArg totalDegree hAB; rw [hdeg, totalDegree_mul_of_isDomain hA0 hB0] at hABd
    rcases show A.totalDegree = 0 ∨ B.totalDegree = 0 by omega with h | h
    · exact Or.inl (hU hA0 h)
    · exact Or.inr (hU hB0 h)

private lemma coeff_mul_gt_zero {R : Type*} [Semiring R] {U V : Polynomial R} {a b k : ℕ}
    (hk : a + b < k) (hU : ∀ i, a < i → U.coeff i = 0) (hV : ∀ j, b < j → V.coeff j = 0) :
    (U * V).coeff k = 0 := by
  rw [Polynomial.coeff_mul]; refine Finset.sum_eq_zero fun ⟨i, j⟩ hij ↦ ?_
  rw [Finset.mem_antidiagonal] at hij
  rcases show a < i ∨ b < j by omega with h | h <;> simp [hU, hV, h]

private lemma coeff_mul_add {R : Type*} [Semiring R] {U V : Polynomial R} {a b : ℕ}
    (hU : ∀ i, a < i → U.coeff i = 0) (hV : ∀ j, b < j → V.coeff j = 0) :
    (U * V).coeff (a + b) = U.coeff a * V.coeff b := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (a, b)]
  · rintro ⟨i, j⟩ hij hne; rw [Finset.mem_antidiagonal] at hij
    simp only [ne_eq, Prod.mk.injEq, not_and] at hne
    rcases show a < i ∨ b < j by omega with h | h <;> simp [hU, hV, h]
  · intro h; simp at h

private lemma coeff_mul_pred {R : Type*} [Semiring R] {U V : Polynomial R} {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hU : ∀ i, a < i → U.coeff i = 0) (hV : ∀ j, b < j → V.coeff j = 0) :
    (U * V).coeff (a + b - 1) = U.coeff a * V.coeff (b - 1) + U.coeff (a - 1) * V.coeff b := by
  rw [Polynomial.coeff_mul]
  have hm1 : (a, b - 1) ∈ Finset.antidiagonal (a + b - 1) := Finset.mem_antidiagonal.mpr (by omega)
  have hm2 : (a - 1, b) ∈ (Finset.antidiagonal (a + b - 1)).erase (a, b - 1) :=
    Finset.mem_erase.mpr ⟨by simp [Prod.ext_iff]; omega, Finset.mem_antidiagonal.mpr (by omega)⟩
  rw [← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _ hm2]
  have hrest : (∑ x ∈ ((Finset.antidiagonal (a + b - 1)).erase (a, b - 1)).erase (a - 1, b),
      U.coeff x.1 * V.coeff x.2) = 0 := by
    refine Finset.sum_eq_zero fun ⟨i, j⟩ hx ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_antidiagonal] at hx
    simp only [ne_eq, Prod.mk.injEq, not_and] at hx
    rcases show a < i ∨ b < j by omega with h | h <;> simp [hU, hV, h]
  rw [hrest, add_zero]

attribute [-instance] DivisionRing.toRatAlgebra Rat.commRing in
private lemma factor2_pde_of_integratingFactor
    {f : FractionRing (MvPolynomial (Fin 2) ℚ)}
    (hf : IsIntegratingFactor ℚ 2 (toRatForm ℚ 2 1 factor2CounterexampleForm) f) :
    ∃ P Q : MvPolynomial (Fin 2) ℚ,
      2 ≤ (toPolyY P).natDegree ∧ 2 ≤ (toPolyY Q).natDegree ∧
      (X 0 : MvPolynomial (Fin 2) ℚ) * (X 0 + 1) *
          (Q * MvPolynomial.pderiv 0 P - P * MvPolynomial.pderiv 0 Q) -
        (1 + (X 0 + C (1 / 2 : ℚ)) * X 1) *
          (Q * MvPolynomial.pderiv 1 P - P * MvPolynomial.pderiv 1 Q) +
        (X 0 + C (1 / 2 : ℚ)) * P * Q = 0 := by
  obtain ⟨hf0, hd0⟩ := (isIntegratingFactor_iff ℚ 2).mp hf
  obtain ⟨P₀, Q₀, hQ0, rfl⟩ := frac_surj ℚ 2 f
  have hP0 : P₀ ≠ 0 := fun h0 ↦ hf0 (by simp [h0])
  let P : MvPolynomial (Fin 2) ℚ := X 1 ^ 2 * P₀
  let Q : MvPolynomial (Fin 2) ℚ := X 1 ^ 2 * Q₀
  have hX1_2 : (X 1 : MvPolynomial (Fin 2) ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (MvPolynomial.X_ne_zero 1)
  let R := MvPolynomial (Fin 2) ℚ; let S := FractionRing R
  let φ := IsScalarTower.toAlgHom ℚ R S
  have hf_eq : φ P₀ / φ Q₀ = φ P / φ Q := by
    simp only [φ, IsScalarTower.coe_toAlgHom', P, Q, map_mul]
    rw [mul_div_mul_left _ _ (rat_alg_ne ℚ 2 hX1_2)]
  let ωS : ExteriorAlgebra S Ω[S⁄ℚ] := toRatForm ℚ 2 1 factor2CounterexampleForm
  have hdeRham_eq : φ Q • deRhamDiff ℚ S (φ P • ωS) =
      ExteriorAlgebra.ι S (D ℚ S (φ Q)) * (φ P • ωS) := by
    have hsmul : φ Q • (φ P / φ Q) • ωS = φ P • ωS := by
      have hφQ : φ Q ≠ 0 := by
        simp only [φ, IsScalarTower.coe_toAlgHom']
        exact rat_alg_ne ℚ 2 (mul_ne_zero hX1_2 hQ0)
      rw [smul_smul, mul_div_cancel₀ _ hφQ]
    have hd0' : deRhamDiff ℚ S ((φ P / φ Q) • ωS) = 0 := by rw [← hf_eq]; exact hd0
    rw [← hsmul, KaehlerDifferential.deRhamDiff_smul, hd0', smul_zero, add_zero, ← mul_smul_comm]
  let A : R := 1 + (X 0 + C (1 / 2 : ℚ)) * X 1; let B : R := (X 0 : R) * (X 0 + 1)
  let H : R := B * (Q * MvPolynomial.pderiv 0 P - P * MvPolynomial.pderiv 0 Q) -
    A * (Q * MvPolynomial.pderiv 1 P - P * MvPolynomial.pderiv 1 Q) + (X 0 + C (1 / 2 : ℚ)) * P * Q
  have hpoly_id : Q • deRhamDiff ℚ R (P • (factor2CounterexampleForm : ExteriorAlgebra R Ω[R⁄ℚ])) -
      ExteriorAlgebra.ι R (D ℚ R Q) * (P • factor2CounterexampleForm) =
      H • (ExteriorAlgebra.ι R (D ℚ R (X 0)) * ExteriorAlgebra.ι R (D ℚ R (X 1))) := by
    have hPω : P • (factor2CounterexampleForm : ExteriorAlgebra R Ω[R⁄ℚ]) =
        (P * A) • ExteriorAlgebra.ι R (D ℚ R (X 0)) +
          (P * B) • ExteriorAlgebra.ι R (D ℚ R (X 1)) := by
      rw [coe_factor2CounterexampleForm, smul_add, smul_smul, smul_smul]
    rw [hPω, deRhamDiff_poly_twoVar_oneForm, D_poly_twoVar ℚ Q, map_add, LinearMap.map_smul,
      LinearMap.map_smul]
    dsimp only [R]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ExteriorAlgebra.ι_sq_zero,
      smul_zero, zero_add, add_zero, smul_smul]
    rw [twoVar_swap ℚ, smul_neg, ← neg_smul, ← add_smul, ← sub_smul]; congr 1
    have hp0B : MvPolynomial.pderiv (0 : Fin 2) B = 2 * X 0 + 1 := by
      simp only [B, Derivation.leibniz, map_add, MvPolynomial.pderiv_X_self,
        Derivation.map_one_eq_zero, add_zero, smul_eq_mul, mul_one]; ring
    have hp1A : MvPolynomial.pderiv (1 : Fin 2) A = X 0 + C (1 / 2 : ℚ) := by
      simp only [A, map_add, Derivation.map_one_eq_zero, MvPolynomial.pderiv_C, zero_add,
        Derivation.leibniz, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, smul_eq_mul, mul_one,
        add_zero]
    have h2half : (2 : R) * (C (1 / 2 : ℚ) : R) - 1 = 0 := by
      rw [← map_ofNat (C : ℚ →+* R) 2, ← map_mul, ← map_one (C : ℚ →+* R), ← map_sub]
      rw [show (2 : ℚ) * (1 / 2) - 1 = 0 by norm_num, map_zero]
    rw [Derivation.leibniz (MvPolynomial.pderiv (0 : Fin 2)) P B, hp0B,
      Derivation.leibniz (MvPolynomial.pderiv (1 : Fin 2)) P A, hp1A]
    simp only [smul_eq_mul, H]; linear_combination -Q * P * h2half
  have hmap := congrArg (KaehlerDifferential.mapExterior φ) hpoly_id
  have hmapω : KaehlerDifferential.mapExterior φ
      (factor2CounterexampleForm : ExteriorAlgebra R Ω[R⁄ℚ]) = ωS :=
    (coe_toRatForm_apply ℚ 2 (ω := factor2CounterexampleForm)).symm
  simp only [map_sub, map_mul, KaehlerDifferential.mapExterior_smul,
    KaehlerDifferential.mapExterior_deRhamDiff, KaehlerDifferential.mapExterior_ι,
    KaehlerDifferential.mapSemilinear_D, hmapω, hdeRham_eq, sub_self] at hmap
  have hne : ExteriorAlgebra.ι S (D ℚ S (φ (X 0))) *
      ExteriorAlgebra.ι S (D ℚ S (φ (X 1))) ≠ 0 := fun h0 ↦ by
    apply (exteriorPower.ιMulti_ne_zero_iff (K := S)
      (fun i : Fin 2 ↦ ratKaehlerBasis ℚ 2 i)).mpr (ratKaehlerBasis ℚ 2).linearIndependent
    apply Subtype.ext
    rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply,
      ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]
    simpa [Matrix.vecTail, ratKaehlerBasis_apply, φ] using h0
  have hφH : φ H = 0 := by
    by_contra hH0; have h0 := congrArg ((φ H)⁻¹ • ·) hmap.symm
    rw [smul_smul, inv_mul_cancel₀ hH0, one_smul, smul_zero] at h0; exact hne h0
  have hdeg2 : ∀ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 → 2 ≤ (toPolyY (X 1 ^ 2 * G)).natDegree :=
    fun G hG ↦ by
      have hG' : toPolyY G ≠ 0 := fun h ↦ hG (toPolyY_injective (by simpa using h))
      rw [map_mul, map_pow, show toPolyY (X 1) = Polynomial.X by simp [toPolyY],
        Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero) hG',
        Polynomial.natDegree_X_pow]; omega
  exact ⟨P, Q, hdeg2 P₀ hP0, hdeg2 Q₀ hQ0,
    IsFractionRing.injective R S (by simpa [φ, H, A, B] using hφH)⟩

private lemma factor2_diff_deg_odd {P' Q' : Polynomial (Polynomial ℚ)}
    (hP0 : P' ≠ 0) (hQ0 : Q' ≠ 0)
    (htop : Polynomial.X * (Polynomial.X + 1) *
        (Q'.coeff Q'.natDegree * Polynomial.derivative (P'.coeff P'.natDegree) -
          P'.coeff P'.natDegree * Polynomial.derivative (Q'.coeff Q'.natDegree)) -
        Polynomial.C ((P'.natDegree : ℚ) - Q'.natDegree - 1) *
          (Polynomial.X + Polynomial.C (1 / 2 : ℚ)) *
          P'.coeff P'.natDegree * Q'.coeff Q'.natDegree = 0) :
    (P'.natDegree : ℤ) - Q'.natDegree ≠ 0 := by
  let p_a := P'.coeff P'.natDegree; let q_b := Q'.coeff Q'.natDegree
  obtain ⟨w₁, hw₁, hndvd1⟩ := p_a.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (Polynomial.leadingCoeff_ne_zero.mpr hP0) 0
  obtain ⟨w₂, hw₂, hndvd2⟩ := q_b.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (Polynomial.leadingCoeff_ne_zero.mpr hQ0) 0
  set u := p_a.rootMultiplicity 0; set v := q_b.rootMultiplicity 0
  have hderiv : ∀ (f w : Polynomial ℚ) (k : ℕ), f = Polynomial.X ^ k * w →
      Polynomial.X * Polynomial.derivative f =
        Polynomial.X ^ k * (Polynomial.C (k : ℚ) * w + Polynomial.X * Polynomial.derivative w) :=
    fun f w k hf ↦ by
      rw [hf, Polynomial.derivative_mul, Polynomial.derivative_X_pow]
      cases k with | zero => simp | succ k => rw [Nat.add_sub_cancel]; push_cast; ring
  have hpa_eq : p_a = Polynomial.X ^ u * w₁ := by simpa using hw₁
  have hqb_eq : q_b = Polynomial.X ^ v * w₂ := by simpa using hw₂
  have h1 : Polynomial.X * (q_b * Polynomial.derivative p_a - p_a * Polynomial.derivative q_b) =
      Polynomial.X ^ (u + v) * (Polynomial.C ((u : ℚ) - v) * w₁ * w₂ +
        Polynomial.X * (w₂ * Polynomial.derivative w₁ - w₁ * Polynomial.derivative w₂)) := by
    rw [mul_sub, ← mul_assoc, mul_comm Polynomial.X q_b, mul_assoc q_b, hderiv p_a w₁ u hpa_eq,
      ← mul_assoc Polynomial.X p_a, mul_comm Polynomial.X p_a, mul_assoc p_a,
      hderiv q_b w₂ v hqb_eq]
    nth_rw 1 [hqb_eq]; nth_rw 1 [hpa_eq]; rw [Polynomial.C_sub]; ring
  have hfac : Polynomial.X ^ (u + v) *
      ((Polynomial.X + 1) * (Polynomial.C ((u : ℚ) - v) * w₁ * w₂ +
        Polynomial.X * (w₂ * Polynomial.derivative w₁ - w₁ * Polynomial.derivative w₂)) -
      Polynomial.C ((P'.natDegree : ℚ) - Q'.natDegree - 1) *
        (Polynomial.X + Polynomial.C (1 / 2 : ℚ)) * w₁ * w₂) = 0 := by
    calc Polynomial.X ^ (u + v) * _
        = (Polynomial.X + 1) * (Polynomial.X * (q_b * Polynomial.derivative p_a -
            p_a * Polynomial.derivative q_b)) - Polynomial.C ((P'.natDegree : ℚ) -
            Q'.natDegree - 1) * (Polynomial.X + Polynomial.C (1 / 2 : ℚ)) * (p_a * q_b) := by
          rw [h1]; nth_rw 1 [hpa_eq, hqb_eq]; rw [pow_add]; ring
      _ = 0 := by linear_combination htop
  have hev := congrArg (Polynomial.eval 0)
    ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero))
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_C, zero_add, one_mul, zero_mul, add_zero,
    Polynomial.eval_zero] at hev
  have hq_eq : (u : ℚ) - v = ((P'.natDegree : ℚ) - Q'.natDegree - 1) * (1 / 2 : ℚ) := by
    apply mul_right_cancel₀ (mul_ne_zero (fun h ↦ hndvd1 (Polynomial.dvd_iff_isRoot.mpr h))
      (fun h ↦ hndvd2 (Polynomial.dvd_iff_isRoot.mpr h)))
    linear_combination hev
  have hz_eq : 2 * ((u : ℤ) - v) = (P'.natDegree : ℤ) - Q'.natDegree - 1 := by
    exact_mod_cast (by linarith : (2 : ℚ) * ((u : ℚ) - v) = (P'.natDegree : ℚ) - Q'.natDegree - 1)
  omega

private lemma factor2_min_pair (N D : Polynomial ℚ) (hD : D ≠ 0) :
    ∃ u v : Polynomial ℚ, v ≠ 0 ∧ u * D = N * v ∧
      ∀ π : Polynomial ℚ, Irreducible π → ¬ (π ∣ u ∧ π ∣ v) := by
  classical
  have hex : ∃ k : ℕ, ∃ u v : Polynomial ℚ, v ≠ 0 ∧ v.natDegree = k ∧ u * D = N * v :=
    ⟨D.natDegree, N, D, hD, rfl, rfl⟩
  obtain ⟨u, v, hv0, hdeg, huv⟩ := Nat.find_spec hex
  refine ⟨u, v, hv0, huv, fun π hπ ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩ ↦ ?_⟩
  have hv₁0 : v₁ ≠ 0 := fun h0 ↦ hv0 (by simp [hv₁, h0])
  exact Nat.find_min hex (by
    rw [← hdeg, hv₁, Polynomial.natDegree_mul hπ.ne_zero hv₁0]
    exact lt_add_of_pos_left _ hπ.natDegree_pos)
    ⟨u₁, v₁, hv₁0, rfl, mul_left_cancel₀ hπ.ne_zero (by
      calc π * (u₁ * D) = (π * u₁) * D := by ring
        _ = u * D := by rw [← hu₁]
        _ = N * v := huv
        _ = π * (N * v₁) := by rw [hv₁]; ring)⟩

private lemma factor2_no_irred_dvd {L₁ L₂ u v : Polynomial ℚ} {c : ℚ}
    (hv0 : v ≠ 0) (hL₁ : L₁ = Polynomial.X * (Polynomial.X + 1))
    (hL₂ : L₂ = Polynomial.X + Polynomial.C (1 / 2 : ℚ))
    (hcop : ∀ π : Polynomial ℚ, Irreducible π → ¬ (π ∣ u ∧ π ∣ v))
    (hode : L₁ * (v * Polynomial.derivative u - u * Polynomial.derivative v) + L₂ * u * v =
      Polynomial.C c * v ^ 2) :
    ∀ π : Polynomial ℚ, Irreducible π → ¬ π ∣ v := by
  classical
  intro π hπ hπv
  have hπu : ¬ π ∣ u := fun h ↦ hcop π hπ ⟨h, hπv⟩
  have hex : ∃ k : ℕ, ¬ π ^ (k + 1) ∣ v := ⟨v.natDegree,
    Polynomial.not_dvd_of_natDegree_lt hv0 (by
      rw [Polynomial.natDegree_pow]; nlinarith [hπ.natDegree_pos])⟩
  have hne0 : Nat.find hex ≠ 0 := fun h0 ↦ by
    have h1 := Nat.find_spec hex; rw [h0, zero_add, pow_one] at h1; exact h1 hπv
  obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero hne0
  have hpe : π ^ (e + 1) ∣ v := by
    cases e with
    | zero => simpa using hπv
    | succ e => simpa using Nat.find_min hex (show e + 1 < Nat.find hex by omega)
  obtain ⟨w, rfl⟩ := hpe
  have hπw : ¬ π ∣ w := fun ⟨r, hr⟩ ↦ by
    have hspec := Nat.find_spec hex; rw [he] at hspec
    exact hspec ⟨r, by simp only [hr, pow_succ]; ring⟩
  have hdv : Polynomial.derivative (π ^ (e + 1) * w) =
      π ^ e * (Polynomial.C ((e + 1 : ℕ) : ℚ) * Polynomial.derivative π * w +
        π * Polynomial.derivative w) := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow]; push_cast; ring
  have hfac : π ^ e * (L₁ * π * w * Polynomial.derivative u -
      L₁ * u * (Polynomial.C ((e + 1 : ℕ) : ℚ) * Polynomial.derivative π * w +
        π * Polynomial.derivative w) +
      L₂ * u * π * w - Polynomial.C c * π ^ (e + 2) * w ^ 2) = 0 := by
    calc π ^ e * _
        = L₁ * (π ^ (e + 1) * w * Polynomial.derivative u -
            u * Polynomial.derivative (π ^ (e + 1) * w)) +
          L₂ * u * (π ^ (e + 1) * w) - Polynomial.C c * (π ^ (e + 1) * w) ^ 2 := by
          rw [hdv]; ring
      _ = 0 := by rw [hode, sub_self]
  have hcancel := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero e hπ.ne_zero)
  have hprime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ
  have hπL₁ : π ∣ L₁ := by
    have hd : π ∣ L₁ * u * Polynomial.C ((e + 1 : ℕ) : ℚ) * Polynomial.derivative π * w :=
      ⟨L₁ * w * Polynomial.derivative u - L₁ * u * Polynomial.derivative w +
        L₂ * u * w - Polynomial.C c * π ^ (e + 1) * w ^ 2, by linear_combination -hcancel⟩
    rcases hprime.dvd_or_dvd hd with h1 | hw
    · rcases hprime.dvd_or_dvd h1 with h2 | hdπ
      · rcases hprime.dvd_or_dvd h2 with h3 | hec
        · exact (hprime.dvd_or_dvd h3).resolve_right hπu
        · exact absurd hec (fun h ↦ hπ.not_isUnit (isUnit_of_dvd_unit h
            (Polynomial.isUnit_C.mpr (Ne.isUnit (by positivity)))))
      · exact absurd hdπ (Polynomial.not_dvd_of_natDegree_lt
          (Polynomial.derivative_ne_zero.mpr hπ.natDegree_pos.ne')
          (Polynomial.natDegree_derivative_lt hπ.natDegree_pos.ne'))
    · exact absurd hw hπw
  have hα : ∃ α : ℚ, (α = 0 ∨ α = -1) ∧ π ∣ (Polynomial.X - Polynomial.C α) := by
    rw [hL₁] at hπL₁
    rcases hprime.dvd_or_dvd hπL₁ with h | h
    · exact ⟨0, Or.inl rfl, by simpa using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa [sub_neg_eq_add] using h⟩
  obtain ⟨α, hα_cases, q, hq⟩ := hα
  have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ Polynomial.X_sub_C_ne_zero α)
  have hdeg := congrArg Polynomial.natDegree hq
  rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_mul hπ.ne_zero hq0] at hdeg
  have hπpos := hπ.natDegree_pos
  obtain ⟨c₀, rfl⟩ := Polynomial.natDegree_eq_zero.mp (by omega : q.natDegree = 0)
  have hc₀ : c₀ ≠ 0 := fun h ↦ hq0 (by simp [h])
  have hπ_ev : π.eval α = 0 := by
    have h0 := congrArg (Polynomial.eval α) hq; simp at h0; exact h0.resolve_right hc₀
  have hπ'_ev : (Polynomial.derivative π).eval α * c₀ = 1 := by
    have h0 := congrArg (Polynomial.eval α ∘ Polynomial.derivative) hq
    simpa [Polynomial.derivative_mul, Polynomial.derivative_C] using h0.symm
  have hnot_ev : ∀ f : Polynomial ℚ, ¬ π ∣ f → f.eval α ≠ 0 := fun f hnf hf ↦ hnf (by
    obtain ⟨t, ht⟩ := Polynomial.dvd_iff_isRoot.mpr hf
    exact ⟨Polynomial.C c₀ * t, by rw [ht, hq]; ring⟩)
  let L₁' : Polynomial ℚ := Polynomial.X + Polynomial.C (α + 1)
  have hL₁' : L₁ = π * (Polynomial.C c₀ * L₁') := by
    have hL1_α : L₁ = (Polynomial.X - Polynomial.C α) * L₁' := by
      rcases hα_cases with rfl | rfl <;>
        [simp [L₁', hL₁]; (simp [L₁', hL₁, mul_comm])]
    rw [hL1_α, hq]; ring
  have hred : Polynomial.C c₀ * L₁' * π * w * Polynomial.derivative u -
      Polynomial.C c₀ * L₁' * u * (Polynomial.C ((e + 1 : ℕ) : ℚ) * Polynomial.derivative π * w +
        π * Polynomial.derivative w) +
      L₂ * u * w - Polynomial.C c * π ^ (e + 1) * w ^ 2 = 0 := by
    apply mul_left_cancel₀ hπ.ne_zero; rw [mul_zero, ← hcancel, hL₁']; ring
  have hev := congrArg (Polynomial.eval α) hred
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_C, hπ_ev, zero_mul, mul_zero, add_zero,
    zero_pow (Nat.succ_ne_zero _), Polynomial.eval_zero] at hev
  have hlin_ev : -L₁'.eval α * ((e + 1 : ℕ) : ℚ) + L₂.eval α = 0 := by
    apply mul_right_cancel₀ (mul_ne_zero (hnot_ev u hπu) (hnot_ev w hπw))
    linear_combination hev + ((e + 1 : ℕ) : ℚ) * L₁'.eval α * u.eval α * w.eval α * hπ'_ev
  have hk_half : (2 : ℕ) * (e + 1) = 1 := by
    rcases hα_cases with rfl | rfl
    · simp only [L₁', hL₂, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        zero_add] at hlin_ev
      exact_mod_cast (by linarith : (2 : ℚ) * ((e + 1 : ℕ) : ℚ) = 1)
    · simp only [L₁', hL₂, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hlin_ev
      exact_mod_cast (by linarith : (2 : ℚ) * ((e + 1 : ℕ) : ℚ) = 1)
  omega

private lemma factor2_no_integratingFactor :
    ¬ ∃ f : FractionRing (MvPolynomial (Fin 2) ℚ),
      IsIntegratingFactor ℚ 2 (toRatForm ℚ 2 1 factor2CounterexampleForm) f := by
  rintro ⟨f, hf⟩
  obtain ⟨P, Q, ha2, hb2, hPDE⟩ := factor2_pde_of_integratingFactor hf
  let P' := toPolyY P; let Q' := toPolyY Q
  change 2 ≤ P'.natDegree at ha2; change 2 ≤ Q'.natDegree at hb2
  have hP'0 : P' ≠ 0 := fun h ↦ by simp [h] at ha2
  have hQ'0 : Q' ≠ 0 := fun h ↦ by simp [h] at hb2
  let L₁ : Polynomial ℚ := Polynomial.X * (Polynomial.X + 1)
  let L₂ : Polynomial ℚ := Polynomial.X + Polynomial.C (1 / 2 : ℚ)
  have hPDE' := congrArg toPolyY hPDE
  have hA : toPolyY (1 + (X 0 + C (1 / 2 : ℚ)) * X 1) =
      Polynomial.C 1 + Polynomial.C L₂ * Polynomial.X := by
    simp [toPolyY, L₂, Polynomial.algebraMap_eq]
  have hB : toPolyY ((X 0 : MvPolynomial (Fin 2) ℚ) * (X 0 + 1)) = Polynomial.C L₁ := by
    simp [toPolyY, L₁]
  have hL2 : toPolyY (X 0 + C (1 / 2 : ℚ)) = Polynomial.C L₂ := by
    simp [toPolyY, L₂, Polynomial.algebraMap_eq]
  simp only [map_zero, map_add, map_sub, map_mul, hA, hB, hL2, toPolyY_pderiv_one] at hPDE'
  let dP₀ := toPolyY (MvPolynomial.pderiv 0 P); let dQ₀ := toPolyY (MvPolynomial.pderiv 0 Q)
  let a := P'.natDegree; let b := Q'.natDegree
  let p_a := P'.coeff a; let q_b := Q'.coeff b
  let p₁ := P'.coeff (a - 1); let q₁ := Q'.coeff (b - 1)
  have hU_P : ∀ i, a < i → P'.coeff i = 0 := fun _ hi ↦ Polynomial.coeff_eq_zero_of_natDegree_lt hi
  have hU_Q : ∀ j, b < j → Q'.coeff j = 0 := fun _ hj ↦ Polynomial.coeff_eq_zero_of_natDegree_lt hj
  have hU_dP : ∀ i, a < i → dP₀.coeff i = 0 := fun i hi ↦ by
    dsimp [dP₀]; rw [coeff_toPolyY_pderiv_zero, hU_P i hi, Polynomial.derivative_zero]
  have hU_dQ : ∀ j, b < j → dQ₀.coeff j = 0 := fun j hj ↦ by
    dsimp [dQ₀]; rw [coeff_toPolyY_pderiv_zero, hU_Q j hj, Polynomial.derivative_zero]
  have hU_Pd : ∀ i, a - 1 < i → (Polynomial.derivative P').coeff i = 0 := fun i hi ↦ by
    rw [Polynomial.coeff_derivative, hU_P (i + 1) (by omega), zero_mul]
  have hU_Qd : ∀ j, b - 1 < j → (Polynomial.derivative Q').coeff j = 0 := fun j hj ↦ by
    rw [Polynomial.coeff_derivative, hU_Q (j + 1) (by omega), zero_mul]
  have hDc : ∀ (U : Polynomial (Polynomial ℚ)) {k : ℕ}, 1 ≤ k →
      (Polynomial.derivative U).coeff (k - 1) = Polynomial.C (k : ℚ) * U.coeff k :=
    fun U k hk ↦ by
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hk, mul_comm]; congr 1
      rw [Polynomial.C_eq_algebraMap, map_natCast]; exact_mod_cast Nat.sub_add_cancel hk
  let W := Q' * Polynomial.derivative P' - P' * Polynomial.derivative Q'
  have hW_top : W.coeff (a + b) = 0 := by
    have h1 : (Q' * Polynomial.derivative P').coeff (a + b) = 0 :=
      coeff_mul_gt_zero (by omega : b + (a - 1) < a + b) hU_Q hU_Pd
    have h2 : (P' * Polynomial.derivative Q').coeff (a + b) = 0 :=
      coeff_mul_gt_zero (by omega : a + (b - 1) < a + b) hU_P hU_Qd
    simp [W, h1, h2]
  have hW_pred : W.coeff (a + b - 1) = Polynomial.C ((a : ℚ) - b) * p_a * q_b := by
    have h1 : (Q' * Polynomial.derivative P').coeff (a + b - 1) =
        q_b * (Polynomial.C (a : ℚ) * p_a) := by
      rw [show a + b - 1 = b + (a - 1) by omega, coeff_mul_add hU_Q hU_Pd, hDc P' (by omega)]
    have h2 : (P' * Polynomial.derivative Q').coeff (a + b - 1) =
        p_a * (Polynomial.C (b : ℚ) * q_b) := by
      rw [show a + b - 1 = a + (b - 1) by omega, coeff_mul_add hU_P hU_Qd, hDc Q' (by omega)]
    simp only [W, Polynomial.coeff_sub, h1, h2, Polynomial.C_sub]; ring
  have hW_pred2 : W.coeff (a + b - 2) =
      Polynomial.C ((a : ℚ) - b - 1) * q_b * p₁ + Polynomial.C ((a : ℚ) - b + 1) * p_a * q₁ := by
    have hPd2 : (Polynomial.derivative P').coeff (a - 1 - 1) = Polynomial.C ((a : ℚ) - 1) * p₁ := by
      rw [hDc P' (by omega : 1 ≤ a - 1), Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
    have hQd2 : (Polynomial.derivative Q').coeff (b - 1 - 1) = Polynomial.C ((b : ℚ) - 1) * q₁ := by
      rw [hDc Q' (by omega : 1 ≤ b - 1), Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
    have h1 : (Q' * Polynomial.derivative P').coeff (a + b - 2) =
        q_b * (Polynomial.C ((a : ℚ) - 1) * p₁) + q₁ * (Polynomial.C (a : ℚ) * p_a) := by
      rw [show a + b - 2 = b + (a - 1) - 1 by omega,
        coeff_mul_pred (by omega) (by omega) hU_Q hU_Pd, hPd2, hDc P' (by omega)]
    have h2 : (P' * Polynomial.derivative Q').coeff (a + b - 2) =
        p_a * (Polynomial.C ((b : ℚ) - 1) * q₁) + p₁ * (Polynomial.C (b : ℚ) * q_b) := by
      rw [show a + b - 2 = a + (b - 1) - 1 by omega,
        coeff_mul_pred (by omega) (by omega) hU_P hU_Qd, hQd2, hDc Q' (by omega)]
    simp only [W, Polynomial.coeff_sub, h1, h2, Polynomial.C_sub, Polynomial.C_add, Polynomial.C_1]
    ring
  have hXW_top : (Polynomial.X * W).coeff (a + b) = Polynomial.C ((a : ℚ) - b) * p_a * q_b := by
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ a + b), Polynomial.coeff_X_mul]; exact hW_pred
  have hXW_pred : (Polynomial.X * W).coeff (a + b - 1) =
      Polynomial.C ((a : ℚ) - b - 1) * q_b * p₁ + Polynomial.C ((a : ℚ) - b + 1) * p_a * q₁ := by
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ a + b - 1), Polynomial.coeff_X_mul,
      show a + b - 1 - 1 = a + b - 2 by omega]; exact hW_pred2
  have hPDE_rw : Polynomial.C L₁ * (Q' * dP₀ - P' * dQ₀) -
      (Polynomial.C 1 + Polynomial.C L₂ * Polynomial.X) * W + Polynomial.C L₂ * P' * Q' = 0 := by
    simpa only [W, P', Q', dP₀, dQ₀] using hPDE'
  have htop_0 : L₁ * (q_b * Polynomial.derivative p_a - p_a * Polynomial.derivative q_b) -
      Polynomial.C ((a : ℚ) - b - 1) * L₂ * p_a * q_b = 0 := by
    have hcoeff := congrArg (fun f : Polynomial (Polynomial ℚ) ↦ f.coeff (a + b)) hPDE_rw
    have hprod : ((Polynomial.C 1 + Polynomial.C L₂ * Polynomial.X) * W).coeff (a + b) =
        L₂ * (Polynomial.C ((a : ℚ) - b) * p_a * q_b) := by
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, one_mul, hW_top, zero_add,
        mul_assoc (Polynomial.C L₂), Polynomial.coeff_C_mul, hXW_top]
    rw [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_sub, show (Q' * dP₀).coeff (a + b) = q_b * Polynomial.derivative p_a by
        rw [add_comm a b, coeff_mul_add hU_Q hU_dP, coeff_toPolyY_pderiv_zero],
      coeff_mul_add hU_P hU_dQ, coeff_toPolyY_pderiv_zero, mul_assoc (Polynomial.C L₂),
      Polynomial.coeff_C_mul, coeff_mul_add hU_P hU_Q, hprod] at hcoeff
    simp only [Polynomial.C_sub, Polynomial.C_1] at hcoeff ⊢; linear_combination hcoeff
  have hdiff_ne : (a : ℤ) - b ≠ 0 := factor2_diff_deg_odd hP'0 hQ'0 htop_0
  let N : Polynomial ℚ := q_b * p₁ - p_a * q₁; let D : Polynomial ℚ := p_a * q_b
  have hD0 : D ≠ 0 := mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP'0)
    (Polynomial.leadingCoeff_ne_zero.mpr hQ'0)
  have hRiccati : L₁ * (D * Polynomial.derivative N - N * Polynomial.derivative D) +
      L₂ * N * D = Polynomial.C ((a : ℚ) - b) * D ^ 2 := by
    have hcoeff := congrArg (fun f : Polynomial (Polynomial ℚ) ↦ f.coeff (a + b - 1)) hPDE_rw
    have hprod_pred : ((Polynomial.C 1 + Polynomial.C L₂ * Polynomial.X) * W).coeff (a + b - 1) =
        Polynomial.C ((a : ℚ) - b) * p_a * q_b + L₂ * (Polynomial.C ((a : ℚ) - b - 1) * q_b * p₁ +
          Polynomial.C ((a : ℚ) - b + 1) * p_a * q₁) := by
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, one_mul, hW_pred,
        mul_assoc (Polynomial.C L₂), Polynomial.coeff_C_mul, hXW_pred]
    have hqdP : (Q' * dP₀).coeff (a + b - 1) =
        q_b * Polynomial.derivative p₁ + q₁ * Polynomial.derivative p_a := by
      rw [add_comm a b, coeff_mul_pred (by omega) (by omega) hU_Q hU_dP]
      simp only [dP₀, coeff_toPolyY_pderiv_zero]; rfl
    have hpdQ : (P' * dQ₀).coeff (a + b - 1) =
        p_a * Polynomial.derivative q₁ + p₁ * Polynomial.derivative q_b := by
      rw [coeff_mul_pred (by omega) (by omega) hU_P hU_dQ]
      simp only [dQ₀, coeff_toPolyY_pderiv_zero]; rfl
    rw [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_sub, hqdP, hpdQ, mul_assoc (Polynomial.C L₂), Polynomial.coeff_C_mul,
      coeff_mul_pred (by omega) (by omega) hU_P hU_Q, hprod_pred] at hcoeff
    have hN' : Polynomial.derivative N = q_b * Polynomial.derivative p₁ +
        Polynomial.derivative q_b * p₁ - p_a * Polynomial.derivative q₁ -
        Polynomial.derivative p_a * q₁ := by
      dsimp [N]; rw [Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_mul]; ring
    have hD' : Polynomial.derivative D =
        Polynomial.derivative p_a * q_b + p_a * Polynomial.derivative q_b := by
      dsimp [D]; rw [Polynomial.derivative_mul]
    rw [hN', hD']; change _ at hcoeff; dsimp only [N, D]
    simp only [Polynomial.C_sub, Polynomial.C_add, Polynomial.C_1] at hcoeff htop_0 ⊢
    dsimp only [p_a, q_b, p₁, q₁] at hcoeff htop_0 ⊢
    linear_combination P'.coeff a * Q'.coeff b * hcoeff -
      (Q'.coeff b * P'.coeff (a - 1) + P'.coeff a * Q'.coeff (b - 1)) * htop_0
  obtain ⟨u, v, hv0, huv, hcop⟩ := factor2_min_pair N D hD0
  have hode : L₁ * (v * Polynomial.derivative u - u * Polynomial.derivative v) + L₂ * u * v =
      Polynomial.C ((a : ℚ) - b) * v ^ 2 := by
    have huv' : Polynomial.derivative u * D + u * Polynomial.derivative D =
        Polynomial.derivative N * v + N * Polynomial.derivative v := by
      rw [← Polynomial.derivative_mul, ← Polynomial.derivative_mul, huv]
    have hderiv_rel : (v * Polynomial.derivative u - u * Polynomial.derivative v) * D ^ 2 =
        (D * Polynomial.derivative N - N * Polynomial.derivative D) * v ^ 2 := by
      linear_combination v * D * huv' -
        (v * Polynomial.derivative D + D * Polynomial.derivative v) * huv
    have hmul := mul_eq_zero.mp (by
      linear_combination L₁ * hderiv_rel + v ^ 2 * hRiccati + L₂ * v * D * huv :
        (L₁ * (v * Polynomial.derivative u - u * Polynomial.derivative v) + L₂ * u * v -
          Polynomial.C ((a : ℚ) - b) * v ^ 2) * D ^ 2 = 0)
    exact sub_eq_zero.mp (hmul.resolve_right (pow_ne_zero 2 hD0))
  have hv_unit : IsUnit v := by
    by_contra hnu
    obtain ⟨π, hπ, hπv⟩ := WfDvdMonoid.exists_irreducible_factor hnu hv0
    exact factor2_no_irred_dvd hv0 rfl rfl hcop hode π hπ hπv
  obtain ⟨d, hd_unit, hdv⟩ := Polynomial.isUnit_iff.mp hv_unit
  rw [← hdv, Polynomial.derivative_C, mul_zero, sub_zero] at hode
  have hode_u : L₁ * Polynomial.derivative u + L₂ * u = Polynomial.C (((a : ℚ) - b) * d) := by
    apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hd_unit.ne_zero)
    rw [Polynomial.C_mul, mul_add]; linear_combination hode
  by_cases hu0 : u = 0
  · rw [hu0, Polynomial.derivative_zero, mul_zero, mul_zero, add_zero] at hode_u
    have h0 := congrArg (fun f : Polynomial ℚ ↦ f.coeff 0) hode_u
    rw [Polynomial.coeff_zero, Polynomial.coeff_C_zero] at h0
    exact mul_ne_zero (by exact_mod_cast hdiff_ne) hd_unit.ne_zero h0.symm
  · have hcoeff := congrArg (fun f : Polynomial ℚ ↦ f.coeff (u.natDegree + 1)) hode_u
    have hL1 : L₁ = Polynomial.X ^ 2 + Polynomial.X := by simp [L₁]; ring
    have hX2 : (Polynomial.X ^ 2 * Polynomial.derivative u).coeff (u.natDegree + 1) =
        (u.natDegree : ℚ) * u.coeff u.natDegree := by
      cases hk : u.natDegree with
      | zero => rw [Polynomial.derivative_of_natDegree_zero hk]; simp
      | succ m =>
        rw [show m + 1 + 1 = m + 2 by omega, Polynomial.coeff_X_pow_mul,
          Polynomial.coeff_derivative, mul_comm]; push_cast; rfl
    have hud : (Polynomial.derivative u).coeff u.natDegree = 0 := by
      rw [Polynomial.coeff_derivative,
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), zero_mul]
    have hu_succ : u.coeff (u.natDegree + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)
    rw [hL1, show L₂ = Polynomial.X + Polynomial.C (1 / 2 : ℚ) from rfl, add_mul, add_mul,
      Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add, hX2,
      Polynomial.coeff_X_mul, hud, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, hu_succ,
      Polynomial.coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero _),
      mul_zero, add_zero, add_zero] at hcoeff
    apply mul_ne_zero (by positivity : (u.natDegree : ℚ) + 1 ≠ 0)
      (Polynomial.leadingCoeff_ne_zero.mpr hu0)
    rw [Polynomial.leadingCoeff]; linear_combination hcoeff

attribute [-instance] DivisionRing.toRatAlgebra Rat.commRing in
/-- Disproof of Proposition 6.3 (`main.tex:813-842`) over `ℚ[x₀, x₁]`: for
`ω = (1 + (x₀ + 1/2)x₁) dx₀ + x₀(x₀ + 1) dx₁`, `F = ![x₀, x₀ + 1]`, and `δ = ![-1/2, -1/2]`,
the cofactor identity `∑ i, δ_i Θ_{F_i} = dω` holds while `ω` admits no rational integrating
factor. -/
theorem proposition_factor2_disproof_rat :
    let ω := factor2CounterexampleForm
    let F : Fin 2 → MvPolynomial (Fin 2) ℚ := ![X 0, X 0 + 1]
    let δ : Fin 2 → ℚ := ![(-1 / 2 : ℚ), (-1 / 2 : ℚ)]
    (∀ i : Fin 2, Irreducible (F i)) ∧
      DistinctIrreds ℚ 2 (F 0) (F 1) ∧
      (∀ i : Fin 2, IsInvariantPoly ℚ 2 ω (F i)) ∧
      δ ≠ 0 ∧
      (∑ i : Fin 2, algebraMap ℚ (FractionRing (MvPolynomial (Fin 2) ℚ)) (δ i) •
          (toRatForm ℚ 2 2 (cofactor ℚ 2 ω (F i)) : ExteriorAlgebra _ _)) =
        deRhamDiff ℚ (FractionRing (MvPolynomial (Fin 2) ℚ))
          (toRatForm ℚ 2 1 ω : ExteriorAlgebra _ _) ∧
      ¬ ∃ f : FractionRing (MvPolynomial (Fin 2) ℚ),
        IsIntegratingFactor ℚ 2 (toRatForm ℚ 2 1 ω) f := by
  intro ω F δ
  have hirr0 : Irreducible (X 0 : MvPolynomial (Fin 2) ℚ) := by simpa using irred_X0_add_C 0
  have hirr1 : Irreducible ((X 0 : MvPolynomial (Fin 2) ℚ) + 1) := by
    simpa using irred_X0_add_C 1
  have hcof0 : IsInvariantPoly ℚ 2 ω (X 0) ∧
      (cofactor ℚ 2 ω (X 0) :
          ExteriorAlgebra (MvPolynomial (Fin 2) ℚ) Ω[MvPolynomial (Fin 2) ℚ⁄ℚ]) =
        (-((X 0 : MvPolynomial (Fin 2) ℚ) + 1)) •
          (ExteriorAlgebra.ι _ (D ℚ (MvPolynomial (Fin 2) ℚ) (X 0)) *
            ExteriorAlgebra.ι _ (D ℚ (MvPolynomial (Fin 2) ℚ) (X 1))) :=
    twoVar_oneForm_cofactor ℚ (coe_factor2CounterexampleForm) (D_X_ne_zero ℚ 0) (by
      simp only [MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      ring)
  have hcof1 : IsInvariantPoly ℚ 2 ω (X 0 + 1) ∧
      (cofactor ℚ 2 ω (X 0 + 1) :
          ExteriorAlgebra (MvPolynomial (Fin 2) ℚ) Ω[MvPolynomial (Fin 2) ℚ⁄ℚ]) =
        (-(X 0 : MvPolynomial (Fin 2) ℚ)) •
          (ExteriorAlgebra.ι _ (D ℚ (MvPolynomial (Fin 2) ℚ) (X 0)) *
            ExteriorAlgebra.ι _ (D ℚ (MvPolynomial (Fin 2) ℚ) (X 1))) :=
    twoVar_oneForm_cofactor ℚ (coe_factor2CounterexampleForm)
      (by simpa [map_add, Derivation.map_one_eq_zero] using D_X_ne_zero ℚ 0) (by
      simp only [map_add, Derivation.map_one_eq_zero, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      ring)
  refine ⟨fun i ↦ by fin_cases i <;> [exact hirr0; exact hirr1], ?_, ?_, ?_, ?_,
    factor2_no_integratingFactor⟩
  · rw [distinctIrreds_iff]; rintro ⟨u, hu⟩
    have h0 := congrArg (MvPolynomial.eval ![0, 0]) hu; simp [F] at h0
  · intro i; fin_cases i <;> [exact hcof0.1; exact hcof1.1]
  · intro h0; have h := congrFun h0 0; norm_num [δ] at h
  · refine twoVar_oneForm_deRham_eq ℚ (coe_factor2CounterexampleForm)
      F ![-(X 0 + 1), -X 0] δ (fun i ↦ ?_) ?_
    · fin_cases i
      · exact hcof0.2
      · exact hcof1.2
    · simp only [δ, Matrix.cons_val_zero, Matrix.cons_val_one, map_add,
        Derivation.map_one_eq_zero, MvPolynomial.pderiv_C, Derivation.leibniz,
        MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        mul_zero, smul_eq_mul, mul_one, zero_add, add_zero]
      have hhalf : (C (1 / 2 : ℚ) : MvPolynomial (Fin 2) ℚ) = -(C (-1 / 2 : ℚ)) := by
        rw [← map_neg]; congr 1; norm_num
      have h2z : (2 : MvPolynomial (Fin 2) ℚ) * (C (-1 / 2 : ℚ)) + 1 = 0 := by
        rw [← map_ofNat (C : ℚ →+* MvPolynomial (Fin 2) ℚ) 2, ← map_mul,
          ← map_one (C : ℚ →+* MvPolynomial (Fin 2) ℚ), ← map_add,
          show (2 : ℚ) * (-1 / 2) + 1 = 0 by norm_num, map_zero]
      rw [hhalf]; linear_combination -(1 + X 0) * h2z

end Factor2Disproof

end Papers.arxiv_2102_00520
