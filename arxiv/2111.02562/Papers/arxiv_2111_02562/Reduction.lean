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

public import Papers.arxiv_2111_02562.Defs
public import Papers.arxiv_2111_02562.LocalCount
public import Papers.arxiv_2111_02562.SerreCondition
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount

import Mathlib.FieldTheory.SeparableClosure
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Reduction
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.FrobeniusPrimeCount
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField
import TauCeti.RingTheory.Ideal.LiesOver

/-!
# Reduction from `R_E` to `gcd(#E(𝔽_p), p - 1) = 1` for `arXiv:2111.02562`

This file formalizes the reduction in the introduction (`main.tex:329-334`) of Nuno Arala's paper
*"On the density of a set of primes associated to an elliptic curve"* (`arXiv:2111.02562v3`,
*Journal of Number Theory*, 2023):

1. **Hasse-bound elimination (`frobeniusTraceAt_eq_one_of_prime_dvd_cardModP`)**: for a prime
   `p ≥ 7` of good reduction for `E`, `p ∣ #E(𝔽_p)` forces the Frobenius trace `a_p` to equal `1`.
2. **Trace-one density zero (`hasNaturalDensity_traceOnePrimeSet_of_isSerreCurve`)**:
   unconditional proof for Serre curves via Cayley–Hamilton (`map_map_eq_of_nsmul_eq_zero`),
   Frobenius trace identification (`trace_galRepDivisionField_eq_frobeniusTraceAt`), and
   `IsSerreCurve.surjective_galRepMod_prime` that `{p ∤ 𝒩_E : a_p = 1}` has natural density `0`.
3. **Density equivalence (`hasNaturalDensity_ramifiedDensityPrimeSet_iff_coprimePrimeSet`)**:
   `ramifiedDensityPrimeSet E` and `coprimePrimeSet E` have the same natural density for every
   Serre curve `E/ℚ` (as well as conditionally for any curve with density-zero `traceOnePrimeSet`).
-/

namespace Papers.arxiv_2111_02562

open IsDedekindDomain NumberField TauCeti WeierstrassCurve
open scoped Papers.arxiv_2111_02562 WeierstrassCurve

public section

noncomputable section

local instance instNumberFieldDivisionFieldRed (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (N : ℕ) [NeZero N] : NumberField (E.divisionField N) :=
  NumberField.of_module_finite ℚ (E.divisionField N)

/-- Frobenius trace `(p : ℤ) + 1 - #E(𝔽_p)` of the mod-`p` reduction of `minimalIntegralModel E`. -/
def frobeniusTraceAt (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ) : ℤ :=
  (p : ℤ) + 1 - (cardModP E p : ℤ)

theorem frobeniusTraceAt_def (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ) :
    frobeniusTraceAt E p = (p : ℤ) + 1 - (cardModP E p : ℤ) := by
  rfl

theorem frobeniusTraceAt_eq_frobeniusTrace (E : WeierstrassCurve ℚ) [E.IsElliptic] {p : ℕ}
    [Fact p.Prime] (hpN : ¬ p ∣ conductor E) :
    frobeniusTraceAt E p =
      ((minimalIntegralModel E).map (Int.castRingHom (ZMod p))).frobeniusTrace := by
  have := isElliptic_minimalIntegralModel_map_zmod E Fact.out hpN
  rw [frobeniusTraceAt_def, WeierstrassCurve.frobeniusTrace_eq_card_point, Nat.card_zmod,
    cardModP_def]

/-- Places `p ∤ conductor E` where the Frobenius trace `a_p` equals `1`. -/
def traceOnePrimeSet (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {v | ¬ Ideal.absNorm v.asIdeal ∣ conductor E ∧
    frobeniusTraceAt E (Ideal.absNorm v.asIdeal) = 1}

theorem traceOnePrimeSet_def (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    traceOnePrimeSet E =
      {v | ¬ Ideal.absNorm v.asIdeal ∣ conductor E ∧
        frobeniusTraceAt E (Ideal.absNorm v.asIdeal) = 1} := by
  rfl

@[simp]
theorem mem_traceOnePrimeSet_iff (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {v : HeightOneSpectrum (𝓞 ℚ)} :
    v ∈ traceOnePrimeSet E ↔
      ¬ Ideal.absNorm v.asIdeal ∣ conductor E ∧
        frobeniusTraceAt E (Ideal.absNorm v.asIdeal) = 1 :=
  Iff.rfl

theorem ramifiedDensityPrimeSet_subset_coprimePrimeSet (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ramifiedDensityPrimeSet E ⊆ coprimePrimeSet E := by
  intro v hv
  rw [mem_ramifiedDensityPrimeSet_iff, mem_ramifiedDensitySet_iff] at hv
  rw [mem_coprimePrimeSet_iff]
  exact hv.2.2.coprime_dvd_left (dvd_mul_left _ _)

/-- **Hasse-bound step (`main.tex:332-333`)**: for a prime `p ≥ 7` of good reduction for `E`,
if `p ∣ #E(𝔽_p)` then `a_p = 1`. -/
theorem frobeniusTraceAt_eq_one_of_prime_dvd_cardModP (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hpN : ¬ p ∣ conductor E) (hdvd : p ∣ cardModP E p) :
    frobeniusTraceAt E p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let Cp := (minimalIntegralModel E).map (Int.castRingHom (ZMod p))
  have hhasse := Cp.frobeniusTrace_sq_le_four_mul_card
  rw [Nat.card_zmod, ← frobeniusTraceAt_eq_frobeniusTrace E hpN] at hhasse
  have hdiv : (p : ℤ) ∣ (frobeniusTraceAt E p) - 1 := by
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨1 - (m : ℤ), ?_⟩
    have hm' : (cardModP E p : ℤ) = (p : ℤ) * (m : ℤ) := by exact_mod_cast hm
    rw [frobeniusTraceAt_def, hm']
    ring
  obtain ⟨k, hk⟩ := hdiv
  have hk0 : k = 0 := by
    by_contra hne
    have hpk : (p : ℤ) ^ 2 ≤ (k * (p : ℤ)) ^ 2 := by
      have hk1 : (1 : ℤ) ≤ k ^ 2 := by
        rcases lt_or_gt_of_ne hne with hneg | hpos <;> nlinarith
      nlinarith [sq_nonneg (p : ℤ)]
    have ha : frobeniusTraceAt E p = (p : ℤ) * k + 1 := by linarith
    have hpz : (7 : ℤ) ≤ p := by exact_mod_cast hp7
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hk_le : k ≤ -1 := by omega
      have h1 : frobeniusTraceAt E p ≤ 1 - (p : ℤ) := by nlinarith
      nlinarith
    · have hk_ge : 1 ≤ k := by omega
      have h1 : (p : ℤ) + 1 ≤ frobeniusTraceAt E p := by nlinarith
      nlinarith
  rw [hk0, mul_zero, sub_eq_zero] at hk
  exact hk

/-- Symmetric difference between `ramifiedDensityPrimeSet E` and `coprimePrimeSet E`
(`main.tex:331-334`). -/
theorem symmDiff_ramifiedDensityPrimeSet_coprimePrimeSet_subset (E : WeierstrassCurve ℚ)
    [E.IsElliptic] :
    symmDiff (ramifiedDensityPrimeSet E) (coprimePrimeSet E) ⊆
      traceOnePrimeSet E ∪ {v | Ideal.absNorm v.asIdeal ∣ conductor E} ∪
        {v | Ideal.absNorm v.asIdeal < 7} := by
  intro v hv
  rcases hv with ⟨hR, hC⟩ | ⟨hC, hR⟩
  · exact absurd (ramifiedDensityPrimeSet_subset_coprimePrimeSet E hR) hC
  · rw [mem_coprimePrimeSet_iff] at hC
    rw [mem_ramifiedDensityPrimeSet_iff, mem_ramifiedDensitySet_iff] at hR
    let p := Ideal.absNorm v.asIdeal
    have hp : p.Prime := by
      simpa [p, Rat.HeightOneSpectrum.absNorm_asIdeal] using
        Rat.HeightOneSpectrum.prime_natGenerator v
    by_cases hpN : p ∣ conductor E
    · left; right; exact hpN
    · by_cases hp7 : p < 7
      · right; exact hp7
      · left; left
        refine ⟨hpN, frobeniusTraceAt_eq_one_of_prime_dvd_cardModP E hp (by omega) hpN ?_⟩
        have hncop : ¬ Nat.Coprime (p * (p - 1)) (cardModP E p) := by
          intro hc; exact hR ⟨hp, hpN, hc⟩
        by_contra hnd
        exact hncop ((hp.coprime_iff_not_dvd.mpr hnd).mul_left hC)

/-- Conditional reduction from `ramifiedDensityPrimeSet E` to `coprimePrimeSet E`
(`main.tex:331-334`) whenever `traceOnePrimeSet E` has natural density `0`. -/
theorem hasNaturalDensity_ramifiedDensityPrimeSet_iff_coprimePrimeSet_of_traceOne_zero
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (htrace : NumberField.Set.HasNaturalDensity (traceOnePrimeSet E) 0) (δ : ℝ) :
    NumberField.Set.HasNaturalDensity (ramifiedDensityPrimeSet E) δ ↔
      NumberField.Set.HasNaturalDensity (coprimePrimeSet E) δ := by
  have hfin1 : {v : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm v.asIdeal ∣ conductor E}.Finite :=
    Set.Finite.subset (TauCeti.primesLE ℚ (conductor E)).finite_toSet fun v hv ↦ by
      rw [Finset.mem_coe, TauCeti.mem_normLE]
      exact_mod_cast Nat.le_of_dvd (conductor_pos E) hv
  have hfin2 : {v : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm v.asIdeal < 7}.Finite :=
    Set.Finite.subset (TauCeti.primesLE ℚ 7).finite_toSet fun v hv ↦ by
      rw [Finset.mem_coe, TauCeti.mem_normLE]
      exact_mod_cast le_of_lt hv
  have hfin : NumberField.Set.HasNaturalDensity
      (traceOnePrimeSet E ∪ {v | Ideal.absNorm v.asIdeal ∣ conductor E} ∪
        {v | Ideal.absNorm v.asIdeal < 7}) 0 := by
    have h12 : NumberField.Set.HasNaturalDensity
        (traceOnePrimeSet E ∪ {v | Ideal.absNorm v.asIdeal ∣ conductor E}) 0 :=
      htrace.of_finite_symmDiff <|
        Set.Finite.subset hfin1 fun v hv ↦ by
          rcases hv with h | h
          · rcases h.1 with h' | h'
            · exact absurd h' h.2
            · exact h'
          · exact absurd (Set.mem_union_left _ h.1) h.2
    exact h12.of_finite_symmDiff <|
      Set.Finite.subset hfin2 fun v hv ↦ by
        rcases hv with h | h
        · rcases h.1 with h' | h'
          · exact absurd h' h.2
          · exact h'
        · exact absurd (Set.mem_union_left _ h.1) h.2
  exact NumberField.Set.hasNaturalDensity_iff_of_symmDiff
    (hfin.zero_of_subset (symmDiff_ramifiedDensityPrimeSet_coprimePrimeSet_subset E))

private lemma mul_eq_sub_of_char_poly {R : Type*} [CommRing R] (A : GL (Fin 2) R)
    (a d : R) (hdet : (A.det : R) = d)
    (hpoly : A.1 * A.1 = a • A.1 - d • (1 : Matrix (Fin 2) (Fin 2) R)) :
    A.1 0 0 + A.1 1 1 = a := by
  have hch : A.1 * A.1 = (A.1 0 0 + A.1 1 1) • A.1 - d • (1 : Matrix (Fin 2) (Fin 2) R) := by
    have hdet' : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = d := by
      rwa [← Matrix.det_fin_two, ← Matrix.GeneralLinearGroup.val_det_apply]
    ext i j
    fin_cases i <;> fin_cases j
    · change (A.1 * A.1) 0 0 = (A.1 0 0 + A.1 1 1) * A.1 0 0 - d * 1
      rw [Matrix.mul_apply, Fin.sum_univ_two, ← hdet']; ring
    · change (A.1 * A.1) 0 1 = (A.1 0 0 + A.1 1 1) * A.1 0 1 - d * 0
      rw [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · change (A.1 * A.1) 1 0 = (A.1 0 0 + A.1 1 1) * A.1 1 0 - d * 0
      rw [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · change (A.1 * A.1) 1 1 = (A.1 0 0 + A.1 1 1) * A.1 1 1 - d * 1
      rw [Matrix.mul_apply, Fin.sum_univ_two, ← hdet']; ring
  have heq : (A.1 0 0 + A.1 1 1) • A.1 - d • (1 : Matrix (Fin 2) (Fin 2) R) = a • A.1 - d • 1 :=
    hch.symm.trans hpoly
  have hsm : (A.1 0 0 + A.1 1 1) • A.1 = a • A.1 := by
    simpa [sub_add_cancel] using congrArg (· + d • (1 : Matrix (Fin 2) (Fin 2) R)) heq
  have hsub : (A.1 0 0 + A.1 1 1 - a) • A.1 = 0 := by
    rw [sub_smul, hsm, sub_self]
  have hmul : (A.1 0 0 + A.1 1 1 - a) • (1 : Matrix (Fin 2) (Fin 2) R) = 0 := by
    calc (A.1 0 0 + A.1 1 1 - a) • (1 : Matrix (Fin 2) (Fin 2) R)
        = (A.1 0 0 + A.1 1 1 - a) • (A.1 * (A⁻¹).1) := by
            rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
              Matrix.GeneralLinearGroup.coe_one]
      _ = ((A.1 0 0 + A.1 1 1 - a) • A.1) * (A⁻¹).1 := (smul_mul_assoc _ _ _).symm
      _ = 0 := by rw [hsub, Matrix.zero_mul]
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 0) hmul
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Matrix.zero_apply] at h00
  exact sub_eq_zero.mp h00

private lemma isArithFrobAt_valuation_sub_pow {L : Type*} [Field L] [NumberField L]
    {p : ℕ} (v : HeightOneSpectrum (𝓞 ℚ)) (hv : Ideal.absNorm v.asIdeal = p)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal]
    {σ : Gal(L/ℚ)} (hσ : IsArithFrobAt (𝓞 ℚ) σ Q) :
    let w : HeightOneSpectrum (𝓞 L) :=
      ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
    ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (σ x - x ^ p) < 1 := by
  intro w x hx
  have hcard : Nat.card (𝓞 ℚ ⧸ Q.under (𝓞 ℚ)) = p := by
    rw [← Q.over_def v.asIdeal, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hv]
  have hfrob : ∀ a : 𝓞 L, σ • a - a ^ p ∈ Q := fun a ↦ by
    have h := hσ a; rwa [hcard, MulSemiringAction.toAlgHom_apply] at h
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer w x hx
  have hdp_notMem : (d : 𝓞 L) ^ p ∉ Q :=
    fun h ↦ d.2 ((inferInstance : Q.IsPrime).mem_of_pow_mem p h)
  have hσd_notMem : σ • (d : 𝓞 L) ∉ Q := fun h ↦
    hdp_notMem (by simpa only [sub_sub_cancel] using Q.sub_mem h (hfrob (d : 𝓞 L)))
  have hden_val : w.valuation L (algebraMap (𝓞 L) L ((σ • (d : 𝓞 L)) * (d : 𝓞 L) ^ p)) = 1 :=
    (w.valuation_eq_one_iff_notMem).mpr
      ((inferInstance : Q.IsPrime).mul_notMem hσd_notMem hdp_notMem)
  have hnum_mem : (d : 𝓞 L) ^ p * (σ • n) - (σ • (d : 𝓞 L)) * n ^ p ∈ Q := by
    have hsub := Q.sub_mem (Q.mul_mem_left ((d : 𝓞 L) ^ p) (hfrob n))
      (Q.mul_mem_right (n ^ p) (hfrob (d : 𝓞 L)))
    convert hsub using 1; ring
  have heq : algebraMap (𝓞 L) L ((σ • (d : 𝓞 L)) * (d : 𝓞 L) ^ p) * (σ x - x ^ p) =
      algebraMap (𝓞 L) L ((d : 𝓞 L) ^ p * (σ • n) - (σ • (d : 𝓞 L)) * n ^ p) := by
    have hxd : σ x * algebraMap (𝓞 L) L (σ • (d : 𝓞 L)) = algebraMap (𝓞 L) L (σ • n) := by
      have h' := congrArg σ hnd; simpa only [map_mul, algebraMap_smul_eq_apply] using h'
    have hxdp : x ^ p * (algebraMap (𝓞 L) L (d : 𝓞 L)) ^ p = (algebraMap (𝓞 L) L n) ^ p := by
      have h' := congrArg (· ^ p) hnd; simpa only [mul_pow] using h'
    simp only [map_mul, map_sub, map_pow]
    linear_combination (algebraMap (𝓞 L) L (d : 𝓞 L)) ^ p * hxd -
      algebraMap (𝓞 L) L (σ • (d : 𝓞 L)) * hxdp
  have hval := congrArg (w.valuation L) heq
  rw [map_mul, hden_val, one_mul] at hval
  rw [hval]
  exact (w.valuation_lt_one_iff_mem _).mpr hnum_mem

private lemma integralModel_congr_red {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    {W₁ W₂ : WeierstrassCurve K} (h₁ : W₁.IsIntegral R)
    (h₂ : W₂.IsIntegral R) (h : W₁ = W₂) :
    @WeierstrassCurve.integralModel R _ K _ _ W₁ h₁ =
      @WeierstrassCurve.integralModel R _ K _ _ W₂ h₂ := by
  subst h
  exact congrArg _ (Subsingleton.elim _ _)

private lemma torsionBy_cast_point_equiv {F : Type*} [Field F] (W : WeierstrassCurve F)
    (d₁ d₂ : DecidableEq F) (N : ℤ) (P : W.toAffine.Point) :
    @Membership.mem _ _ _ (@AddSubgroup.torsionBy W.toAffine.Point
      (@WeierstrassCurve.Affine.Point.instAddCommGroup F _ W.toAffine d₁) N) P ↔
    @Membership.mem _ _ _ (@AddSubgroup.torsionBy W.toAffine.Point
      (@WeierstrassCurve.Affine.Point.instAddCommGroup F _ W.toAffine d₂) N) P := by
  cases Subsingleton.elim d₁ d₂; rfl

private lemma goodRed_charPoly_of_arithFrob {L : Type*} [Field L] [DecidableEq L]
    [NumberField L] [Algebra ℚ L] {p ℓ : ℕ} [Fact p.Prime]
    (w : HeightOneSpectrum (𝓞 L)) (hℓ_notMem : (ℓ : 𝓞 L) ∉ w.asIdeal)
    (M : WeierstrassCurve ℚ)
    [WeierstrassCurve.IsIntegral (w.valuation L).valuationSubring (M⁄L)]
    [(WeierstrassCurve.integralModel (w.valuation L).valuationSubring (M⁄L)).IsElliptic]
    (Cp : WeierstrassCurve (ZMod p)) (σ : L →ₐ[ℚ] L)
    (hτ : ∀ x : L, w.valuation L x ≤ 1 →
      w.valuation L (σ x - x ^ Fintype.card (ZMod p)) < 1)
    [Algebra (ZMod p) (IsLocalRing.ResidueField (w.valuation L).valuationSubring)]
    (hC_red : (WeierstrassCurve.integralModel (w.valuation L).valuationSubring (M⁄L)).map
        (IsLocalRing.residue (w.valuation L).valuationSubring) =
      Cp.baseChange (IsLocalRing.ResidueField (w.valuation L).valuationSubring))
    {Q : (M⁄L).toAffine.Point} (hQ : ℓ • Q = 0) :
    Affine.Point.map σ (Affine.Point.map σ Q) =
      Cp.frobeniusTrace • Affine.Point.map σ Q - p • Q := by
  have h := Affine.Point.map_map_eq_of_nsmul_eq_zero w hC_red hτ hℓ_notMem hQ
  rwa [Nat.card_zmod] at h

private lemma lift_charPoly_of_divisionField (E : WeierstrassCurve ℚ)
    {ℓ p : ℕ} (L : IntermediateField ℚ (SeparableClosure ℚ)) [Normal ℚ L]
    (hle : E.divisionField ℓ ≤ L) (τ : Gal(L/ℚ)) (σtilde : Gal(SeparableClosure ℚ/ℚ))
    (hres : AlgEquiv.restrictNormalHom L σtilde = τ) (a : ℤ)
    (hrel_L : ∀ Q₀ : (E⁄L).toAffine.Point, ℓ • Q₀ = 0 →
      Affine.Point.map τ.toAlgHom (Affine.Point.map τ.toAlgHom Q₀) =
        a • Affine.Point.map τ.toAlgHom Q₀ - (p : ℕ) • Q₀)
    (P : AddSubgroup.torsionBy (E⁄(SeparableClosure ℚ)).toAffine.Point (ℓ : ℤ)) :
    Affine.Point.map σtilde.toAlgHom (Affine.Point.map σtilde.toAlgHom P.1) =
      a • Affine.Point.map σtilde.toAlgHom P.1 - (p : ℕ) • P.1 := by
  subst hres
  have hmap_res : ∀ Q : (E⁄L).toAffine.Point,
      Affine.Point.map (W' := E) L.val
        (Affine.Point.map (AlgEquiv.restrictNormalHom L σtilde).toAlgHom Q) =
        Affine.Point.map σtilde.toAlgHom (Affine.Point.map L.val Q) := by
    intro Q
    cases Q with
    | zero => simp [← Affine.Point.zero_def]
    | some x y h =>
      simp only [Affine.Point.map_some]
      congr 1 <;> exact AlgEquiv.restrictNormalHom_apply L σtilde _
  obtain ⟨Q₀, hQ₀⟩ := WeierstrassCurve.divisionField_le_iff_forall_exists_map_eq.1 hle P.1
    ((torsionBy_cast_point_equiv (E⁄(SeparableClosure ℚ)) _ _ (ℓ : ℤ) P.1).mp P.2)
  have hQ₀' : Affine.Point.map L.val Q₀ = P.1 := hQ₀
  have hQ₀_tor : ℓ • Q₀ = 0 := by
    apply Affine.Point.map_injective (W' := E) L.val
    change Affine.Point.map L.val (ℓ • Q₀) = Affine.Point.map L.val 0
    rw [map_nsmul, hQ₀', Affine.Point.map_zero, ← natCast_zsmul]
    exact P.2
  have hQ₀_char := hrel_L Q₀ hQ₀_tor
  have h2 := congrArg (Affine.Point.map (W' := E) L.val) hQ₀_char
  rw [map_sub, map_zsmul, AddMonoidHom.map_nsmul] at h2
  simp only [hmap_res, hQ₀'] at h2
  exact h2

private lemma charPoly_galRepMod_of_torsion (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {ℓ p : ℕ} [NeZero ℓ] (σtilde : Gal(SeparableClosure ℚ/ℚ)) (a : ℤ)
    (hrel_pt : ∀ P : AddSubgroup.torsionBy (E⁄(SeparableClosure ℚ)).toAffine.Point (ℓ : ℤ),
      Affine.Point.map σtilde.toAlgHom (Affine.Point.map σtilde.toAlgHom P.1) =
        a • Affine.Point.map σtilde.toAlgHom P.1 - (p : ℕ) • P.1) :
    (galRepMod E ℓ σtilde).1 * (galRepMod E ℓ σtilde).1 =
      (a : ZMod ℓ) • (galRepMod E ℓ σtilde).1 -
        (p : ZMod ℓ) • (1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) := by
  let b := torsionBasis E ℓ
  let T := torsionActionLinearEquiv E ℓ σtilde
  have hTmat : LinearMap.toMatrix b b (T : _ →ₗ[ZMod ℓ] _) = (galRepMod E ℓ σtilde).1 := by
    rw [galRepMod_eq_toGL, Module.Basis.coe_toGL]
  have hTT : ∀ j : Fin 2, T (T (b j)) = (a : ZMod ℓ) • T (b j) - (p : ZMod ℓ) • b j := by
    intro j
    apply Subtype.ext
    rw [torsionActionLinearEquiv_apply_coe, torsionActionLinearEquiv_apply_coe,
      AddSubgroup.coe_sub]
    have hsmul1 : (((a : ZMod ℓ) • T (b j) :
        AddSubgroup.torsionBy _ (ℓ : ℤ)) : (E⁄(SeparableClosure ℚ)).toAffine.Point) =
        a • Affine.Point.map σtilde.toAlgHom (b j).1 := by
      rw [← torsionActionLinearEquiv_apply_coe E ℓ σtilde (b j)]
      have hz : ((a : ZMod ℓ) • T (b j)) = a • T (b j) := by
        rw [← Int.cast_smul_eq_zsmul (ZMod ℓ)]
      rw [hz, AddSubgroup.coe_zsmul]
    have hsmul2 : (((p : ZMod ℓ) • b j :
        AddSubgroup.torsionBy _ (ℓ : ℤ)) : (E⁄(SeparableClosure ℚ)).toAffine.Point) =
        p • (b j).1 := by
      have hn : ((p : ZMod ℓ) • b j) = p • b j := by
        rw [← Nat.cast_smul_eq_nsmul (ZMod ℓ)]
      rw [hn, AddSubgroup.coe_nsmul]
    rw [hsmul1, hsmul2]
    exact hrel_pt (b j)
  rw [← hTmat, ← LinearMap.toMatrix_comp]
  ext i j
  have hrepr := congrArg (fun x ↦ b.repr x i) (hTT j)
  rw [LinearMap.toMatrix_apply, LinearMap.comp_apply]
  change (b.repr (T (T (b j)))) i =
    (a : ZMod ℓ) * (LinearMap.toMatrix b b (T : _ →ₗ[ZMod ℓ] _) i j) -
      (p : ZMod ℓ) * (1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) i j
  rw [hrepr, map_sub, map_smul, map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Finsupp.coe_smul,
    Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Module.Basis.repr_self, LinearMap.toMatrix_apply]
  simp [Finsupp.single_apply, Matrix.one_apply, eq_comm]

private lemma trace_galRepDivisionField_eq_frobeniusTraceAt (E : WeierstrassCurve ℚ)
    [E.IsElliptic] {ℓ p : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (hp : p.Prime) (hpℓ : p ≠ ℓ)
    (hpN : ¬ p ∣ conductor E) (v : HeightOneSpectrum (𝓞 ℚ)) (hv : Ideal.absNorm v.asIdeal = p)
    (Q : Ideal (𝓞 (E.divisionField ℓ))) [Q.IsPrime] [Q.LiesOver v.asIdeal]
    (σ : Gal(E.divisionField ℓ/ℚ)) (hσ : IsArithFrobAt (𝓞 ℚ) σ Q) :
    (galRepDivisionField E ℓ σ).1 0 0 + (galRepDivisionField E ℓ σ).1 1 1 =
      (frobeniusTraceAt E p : ZMod ℓ) := by
  classical
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : Fact p.Prime := ⟨hp⟩
  let L := E.divisionField ℓ
  let M := minimalModel E
  let Mℤ := minimalIntegralModel E
  let w : HeightOneSpectrum (𝓞 L) :=
    ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  let O := (w.valuation L).valuationSubring
  let k := IsLocalRing.ResidueField O
  have : Q.LiesOver (Ideal.span {(p : ℤ)}) := by
    rw [← hv]; exact Rat.HeightOneSpectrum.liesOver_span_absNorm v Q
  have hchar : CharP k p := by
    rw [charP_iff]
    intro x
    rw [HeightOneSpectrum.natCast_residueField_valuationSubring_eq_zero_iff w x]
    change algebraMap ℤ (𝓞 L) (x : ℤ) ∈ Q ↔ p ∣ x
    rw [Ideal.algebraMap_mem_iff_dvd_of_liesOver (a := (p : ℤ)) Q (x : ℤ),
      Int.natCast_dvd_natCast]
  have : Algebra (ZMod p) k := ZMod.algebra' k p dvd_rfl
  let Cp := Mℤ.map (Int.castRingHom (ZMod p))
  have hM_eq : M = Mℤ.baseChange ℚ := (minimalIntegralModel_baseChange E).symm
  have hML_eq : M⁄L = Mℤ.baseChange L := by
    rw [hM_eq]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map,
      ← IsScalarTower.algebraMap_eq ℤ ℚ L]
  have ist : @IsScalarTower ℤ O L Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  have : IsScalarTower ℤ O L := ⟨fun n a x ↦ by
    simp only [Algebra.smul_def, map_mul, map_intCast, eq_intCast, mul_assoc]⟩
  have hFaith : FaithfulSMul O L :=
    ⟨fun h ↦ Subtype.ext (by simpa [Algebra.smul_def] using h 1)⟩
  have hInt_ML : WeierstrassCurve.IsIntegral O (M⁄L) := by rw [hML_eq]; infer_instance
  have hIM_eq : WeierstrassCurve.integralModel O (M⁄L) = Mℤ.map (algebraMap ℤ O) :=
    (integralModel_congr_red hInt_ML inferInstance hML_eq).trans
      (@WeierstrassCurve.integralModel_baseChange_eq_map ℤ O L _ _ _ _ _ _ ist hFaith Mℤ)
  have hIM_ell : (WeierstrassCurve.integralModel O (M⁄L)).IsElliptic := by
    rw [hIM_eq, WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ,
      ← IsLocalRing.notMem_maximalIdeal, Valuation.mem_maximalIdeal_iff,
      ← ValuationSubring.algebraMap_apply O, ← IsScalarTower.algebraMap_apply ℤ O L,
      IsScalarTower.algebraMap_apply ℤ (𝓞 L) L, w.valuation_lt_one_iff_mem]
    change algebraMap ℤ (𝓞 L) Mℤ.Δ ∉ Q
    rw [Ideal.algebraMap_mem_iff_dvd_of_liesOver (a := (p : ℤ)) Q Mℤ.Δ]
    exact (not_dvd_conductor_iff_not_dvd_Δ E hp).mp hpN
  have hC_red : (WeierstrassCurve.integralModel O (M⁄L)).map (IsLocalRing.residue O) =
      Cp.baseChange k := by
    rw [hIM_eq, WeierstrassCurve.map_map]
    dsimp only [Cp]
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    exact congrArg (Mℤ.map ·) (RingHom.ext_int _ _)
  have hℓ_notMem : (ℓ : 𝓞 L) ∉ w.asIdeal := by
    change algebraMap ℤ (𝓞 L) (ℓ : ℤ) ∉ Q
    rw [Ideal.algebraMap_mem_iff_dvd_of_liesOver (a := (p : ℤ)) Q (ℓ : ℤ),
      Int.natCast_dvd_natCast]
    exact fun hd ↦ hpℓ ((hℓ.dvd_iff_eq hp.ne_one).mp hd).symm
  have hτ : ∀ x : L, w.valuation L x ≤ 1 →
      w.valuation L (σ.toAlgHom x - x ^ Fintype.card (ZMod p)) < 1 := by
    rw [ZMod.card]; exact isArithFrobAt_valuation_sub_pow v hv Q hσ
  have : M.IsElliptic := isElliptic_minimalModel E
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_smul_eq_reducedMinimalModel E
  have hC' : C • E = M := hC.trans (minimalModel_def E).symm
  let e_ML : (M⁄L).toAffine.Point ≃+ (E⁄L).toAffine.Point :=
    (AddEquiv.cast (M := fun V : WeierstrassCurve L ↦ V.toAffine.Point)
      (congrArg (fun V : WeierstrassCurve ℚ ↦ V.baseChange L) hC'.symm)).trans
      (E.pointEquivVariableChange L C)
  have he_map : ∀ P : (M⁄L).toAffine.Point,
      e_ML (Affine.Point.map σ.toAlgHom P) = Affine.Point.map σ.toAlgHom (e_ML P) := by
    intro P
    have hcast : ∀ {W₁ W₂ : WeierstrassCurve ℚ} (h : W₁ = W₂) (f : L →ₐ[ℚ] L)
        (R : (W₁⁄L).toAffine.Point),
        AddEquiv.cast (M := fun V : WeierstrassCurve L ↦ V.toAffine.Point)
          (congrArg (fun V : WeierstrassCurve ℚ ↦ V.baseChange L) h) (Affine.Point.map f R) =
          Affine.Point.map f (AddEquiv.cast (M := fun V : WeierstrassCurve L ↦ V.toAffine.Point)
            (congrArg (fun V : WeierstrassCurve ℚ ↦ V.baseChange L) h) R) := by
      rintro _ _ rfl _ _; rfl
    simp only [e_ML, AddEquiv.trans_apply]
    rw [hcast hC'.symm σ.toAlgHom P, WeierstrassCurve.map_pointEquivVariableChange]
  have hrel_L : ∀ Q₀ : (E⁄L).toAffine.Point, ℓ • Q₀ = 0 →
      Affine.Point.map σ.toAlgHom (Affine.Point.map σ.toAlgHom Q₀) =
        Cp.frobeniusTrace • Affine.Point.map σ.toAlgHom Q₀ - (p : ℕ) • Q₀ := by
    intro Q₀ hQ₀_tor
    let Q := e_ML.symm Q₀
    have hQ_tor : ℓ • Q = 0 := by dsimp [Q]; rw [← map_nsmul, hQ₀_tor, map_zero]
    have hchar_Q := goodRed_charPoly_of_arithFrob w hℓ_notMem M Cp σ.toAlgHom hτ hC_red hQ_tor
    have h1 := congrArg e_ML hchar_Q
    rw [he_map, he_map, e_ML.apply_symm_apply, map_sub, map_zsmul, he_map,
      e_ML.apply_symm_apply, map_nsmul, e_ML.apply_symm_apply] at h1
    exact h1
  obtain ⟨σtilde, hres⟩ := AlgEquiv.restrictNormalHom_surjective (SeparableClosure ℚ) σ
  have hcomp : galRepDivisionField E ℓ σ = galRepMod E ℓ σtilde := by
    rw [← hres]
    exact DFunLike.congr_fun (galRepDivisionField_comp_restrictNormalHom E ℓ) σtilde
  have hrel_pt := lift_charPoly_of_divisionField E L le_rfl σ σtilde hres Cp.frobeniusTrace hrel_L
  have hpoly_mat := charPoly_galRepMod_of_torsion E σtilde Cp.frobeniusTrace hrel_pt
  have hdet : ((galRepMod E ℓ σtilde).det : ZMod ℓ) = (p : ZMod ℓ) := by
    rw [← hcomp]
    exact galRepDivisionField_det_arithFrobAt E hp ((Nat.coprime_primes hp hℓ).mpr hpℓ) v hv Q hσ
  rw [← frobeniusTraceAt_eq_frobeniusTrace E hpN] at hpoly_mat
  have hres_eq := mul_eq_sub_of_char_poly (galRepMod E ℓ σtilde) (frobeniusTraceAt E p : ZMod ℓ)
    (p : ZMod ℓ) hdet hpoly_mat
  change (galRepDivisionField E ℓ σ).1 0 0 + (galRepDivisionField E ℓ σ).1 1 1 =
    (frobeniusTraceAt E p : ZMod ℓ)
  rw [hcomp]
  exact hres_eq

private theorem card_trace_eq_one_le (ℓ : ℕ) [Fact ℓ.Prime] :
    Nat.card {M : GL (Fin 2) (ZMod ℓ) // M.1 0 0 + M.1 1 1 = 1} ≤ ℓ ^ 3 := by
  let f : {M : GL (Fin 2) (ZMod ℓ) // M.1 0 0 + M.1 1 1 = 1} →
      ZMod ℓ × ZMod ℓ × ZMod ℓ := fun M ↦ (M.1.1 0 0, M.1.1 0 1, M.1.1 1 0)
  have hf_inj : Function.Injective f := by
    intro M₁ M₂ h
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨h00, h01, h10⟩
    have h11 : M₁.1.1 1 1 = M₂.1.1 1 1 := by
      have hm1 := M₁.2; have hm2 := M₂.2
      linear_combination hm1 - hm2 - h00
    apply Subtype.ext; apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> assumption
  calc Nat.card {M : GL (Fin 2) (ZMod ℓ) // M.1 0 0 + M.1 1 1 = 1}
      ≤ Nat.card (ZMod ℓ × ZMod ℓ × ZMod ℓ) := Nat.card_le_card_of_injective f hf_inj
    _ = ℓ ^ 3 := by rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod]; ring

/-- **Serre-curve `a_p = 1` density zero (`main.tex:333`)**: for every Serre curve `E/ℚ`,
the set of good primes with Frobenius trace `1` has natural density `0`. -/
theorem hasNaturalDensity_traceOnePrimeSet_of_isSerreCurve (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hserre : IsSerreCurve E) :
    NumberField.Set.HasNaturalDensity (traceOnePrimeSet E) 0 := by
  classical
  rw [NumberField.Set.hasNaturalDensity_def, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨ℓ, hℓ_gt, hℓ⟩ := Nat.exists_infinite_primes (Nat.ceil (8 / ε) + 1)
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  let P : GL (Fin 2) (ZMod ℓ) → Prop := fun M ↦ M.1 0 0 + M.1 1 1 = 1
  have hP_conj : ∀ g M : GL (Fin 2) (ZMod ℓ), P (g * M * g⁻¹) ↔ P M := by
    have htr : ∀ A B : GL (Fin 2) (ZMod ℓ),
        (A * B).1 0 0 + (A * B).1 1 1 = (B * A).1 0 0 + (B * A).1 1 1 := by
      intro A B
      simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    intro g M
    have heq : (g * M * g⁻¹).1 0 0 + (g * M * g⁻¹).1 1 1 = M.1 0 0 + M.1 1 1 :=
      (htr (g * M) g⁻¹).trans (by simp [← mul_assoc])
    simp only [P, heq]
  have hT_dens := hasNaturalDensity_frobeniusGLSet_of_surjective E ℓ hP_conj
    (IsSerreCurve.surjective_galRepMod_prime E hserre hℓ)
  let L := E.divisionField ℓ
  let bad : Set (HeightOneSpectrum (𝓞 ℚ)) :=
    (NumberField.Chebotarev.ramifiedPrimes ℚ L : Set (HeightOneSpectrum (𝓞 ℚ))) ∪
      {v | Ideal.absNorm v.asIdeal = ℓ}
  have hbad_fin : bad.Finite := by
    refine (Finset.finite_toSet _).union ?_
    refine Set.Finite.subset (TauCeti.primesLE ℚ ℓ).finite_toSet fun v hv ↦ ?_
    rw [Finset.mem_coe, TauCeti.mem_normLE]
    exact_mod_cast le_of_eq hv
  have hsub : traceOnePrimeSet E ⊆ frobeniusGLSet E ℓ P ∪ bad := by
    intro v hv
    by_cases hbad : v ∈ bad
    · exact Or.inr hbad
    · left
      simp only [Set.mem_union, Finset.mem_coe, Set.mem_ofPred_eq, not_or, bad] at hbad
      have hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal],
          Algebra.IsUnramifiedAt (𝓞 ℚ) Q := by
        by_contra hnot
        exact hbad.1 ((NumberField.Chebotarev.mem_ramifiedPrimes_iff v).mpr hnot)
      obtain ⟨Q⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) v.asIdeal
      obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt ℚ Q.1
        (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q.1)
      rw [mem_frobeniusGLSet_iff_of_isArithFrobAt E ℓ hP_conj hur Q.1 hσ]
      have hp : (Ideal.absNorm v.asIdeal).Prime := by
        simpa [Rat.HeightOneSpectrum.absNorm_asIdeal] using
          Rat.HeightOneSpectrum.prime_natGenerator v
      have htr := trace_galRepDivisionField_eq_frobeniusTraceAt E hℓ hp hbad.2 hv.1 v rfl Q.1 σ hσ
      dsimp [P]
      rw [htr, hv.2, Int.cast_one]
  have hd_lt : (Nat.card {M : GL (Fin 2) (ZMod ℓ) // P M} : ℝ) /
      Nat.card (GL (Fin 2) (ZMod ℓ)) < ε / 2 := by
    have hGL : (Nat.card (GL (Fin 2) (ZMod ℓ)) : ℝ) =
        ((ℓ : ℝ) - 1) ^ 2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by
      rw [TauCeti.natCard_GL_fin_two, Nat.card_zmod]
      have h2 : 2 ≤ ℓ := hℓ.two_le
      push_cast [Nat.cast_sub (by omega : 1 ≤ ℓ)]
      ring
    have hnum_le : (Nat.card {M : GL (Fin 2) (ZMod ℓ) // P M} : ℝ) ≤ (ℓ : ℝ) ^ 3 := by
      exact_mod_cast card_trace_eq_one_le ℓ
    have hℓ_ge : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
    have hℓp_pos : (0 : ℝ) < (ℓ : ℝ) + 1 := by linarith
    have hGL_pos : (0 : ℝ) < Nat.card (GL (Fin 2) (ZMod ℓ)) := by
      rw [hGL]; nlinarith [sq_pos_of_pos (by linarith : (0 : ℝ) < (ℓ : ℝ) - 1)]
    have h1 : (ℓ : ℝ) ≤ 2 * ((ℓ : ℝ) - 1) := by linarith
    have h1sq : (ℓ : ℝ) ^ 2 ≤ (2 * ((ℓ : ℝ) - 1)) ^ 2 := by nlinarith
    have h2 : (ℓ : ℝ) ^ 3 / (((ℓ : ℝ) - 1) ^ 2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1)) ≤
        4 / ((ℓ : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by
        have : 0 < ((ℓ : ℝ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
        nlinarith) hℓp_pos]
      calc (ℓ : ℝ) ^ 3 * ((ℓ : ℝ) + 1)
          = (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) := by ring
        _ ≤ (2 * ((ℓ : ℝ) - 1)) ^ 2 * ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) := by gcongr
        _ = 4 * (((ℓ : ℝ) - 1) ^ 2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1)) := by ring
    have hceil : 8 / ε ≤ Nat.ceil (8 / ε) := Nat.le_ceil _
    have hℓ_ge_nat : (Nat.ceil (8 / ε) : ℝ) + 1 ≤ ℓ := by exact_mod_cast hℓ_gt
    have hℓ_big : 8 / ε < (ℓ : ℝ) + 1 := by linarith
    have h3 : 4 / ((ℓ : ℝ) + 1) < ε / 2 := by
      rw [div_lt_div_iff₀ hℓp_pos (by norm_num)]
      have h8 : 8 < ((ℓ : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp hℓ_big
      linarith
    calc (Nat.card {M : GL (Fin 2) (ZMod ℓ) // P M} : ℝ) / Nat.card (GL (Fin 2) (ZMod ℓ))
        ≤ (ℓ : ℝ) ^ 3 / Nat.card (GL (Fin 2) (ZMod ℓ)) :=
          div_le_div_of_nonneg_right hnum_le hGL_pos.le
      _ = (ℓ : ℝ) ^ 3 / (((ℓ : ℝ) - 1) ^ 2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1)) := by rw [hGL]
      _ ≤ 4 / ((ℓ : ℝ) + 1) := h2
      _ < ε / 2 := h3
  have hT_bad : NumberField.Set.HasNaturalDensity (frobeniusGLSet E ℓ P ∪ bad)
      ((Nat.card {M : GL (Fin 2) (ZMod ℓ) // P M} : ℝ) / Nat.card (GL (Fin 2) (ZMod ℓ))) :=
    hT_dens.of_finite_symmDiff <| Set.Finite.subset hbad_fin fun v hv ↦ by
      rcases hv with h | h
      · exact (Set.mem_union _ _ _).mp h.1 |>.resolve_left h.2
      · exact absurd (Set.mem_union_left _ h.1) h.2
  rw [NumberField.Set.hasNaturalDensity_def, Metric.tendsto_atTop] at hT_bad
  obtain ⟨N, hN⟩ := hT_bad (ε / 2) (half_pos hε)
  refine ⟨N, fun x hx ↦ ?_⟩
  have hx' := hN x hx
  rw [Real.dist_eq, abs_lt] at hx'
  have hnonneg : 0 ≤ TauCeti.primeCount ℚ (traceOnePrimeSet E) x /
      TauCeti.primeCount ℚ (Set.univ : Set (HeightOneSpectrum (𝓞 ℚ))) x :=
    div_nonneg (TauCeti.primeCount_nonneg _ x) (TauCeti.primeCount_nonneg _ x)
  have hmono : TauCeti.primeCount ℚ (traceOnePrimeSet E) x /
      TauCeti.primeCount ℚ (Set.univ : Set (HeightOneSpectrum (𝓞 ℚ))) x ≤
      TauCeti.primeCount ℚ (frobeniusGLSet E ℓ P ∪ bad) x /
      TauCeti.primeCount ℚ (Set.univ : Set (HeightOneSpectrum (𝓞 ℚ))) x :=
    div_le_div_of_nonneg_right (TauCeti.primeCount_mono_set hsub x)
      (TauCeti.primeCount_nonneg _ x)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

/-- Unconditional Serre-curve reduction from `ramifiedDensityPrimeSet E` to `coprimePrimeSet E`
(`main.tex:331-334`). -/
theorem hasNaturalDensity_ramifiedDensityPrimeSet_iff_coprimePrimeSet (E : WeierstrassCurve ℚ)
    [E.IsElliptic] (hserre : IsSerreCurve E) (δ : ℝ) :
    NumberField.Set.HasNaturalDensity (ramifiedDensityPrimeSet E) δ ↔
      NumberField.Set.HasNaturalDensity (coprimePrimeSet E) δ :=
  hasNaturalDensity_ramifiedDensityPrimeSet_iff_coprimePrimeSet_of_traceOne_zero E
    (hasNaturalDensity_traceOnePrimeSet_of_isSerreCurve E hserre) δ

end

end

end Papers.arxiv_2111_02562
