module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stéphane Fischler, "Linear independence of
   odd zeta values using Siegel's lemma", arXiv:2109.10136 (v3), https://arxiv.org/abs/2109.10136,
   DOI: https://doi.org/10.1112/jlms.70535. Original paper copyright (c) 2026 Stéphane Fischler,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.RingTheory.Derivation.Wronskian
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.LaurentSeries.Derivative

/-!
# Differential Polynomial Ring `ℂ((t))[L]` and Logarithmic Order

This module constructs the formal logarithmic-Laurent differential algebra
`LogLaurent := (LaurentSeries ℂ)[X]` (`ℂ((t))[L]`) under standard Lean axioms, equipped with the
derivations `logDeriv` (`L' = t⁻¹`, modeling `d/dz` at a finite point `z = σ + t`) and
`inftyDeriv` (`-t² logDeriv`, modeling `d/dz` in the coordinate `t = 1/z` at `∞`), together with
the minimal `t`-adic valuation `logOrder`, Wronskian order lower bounds, formal integration for
series of order at least `-1`, the power-series embedding `ofPowerSeriesLog`, and differentiation
and valuation identities for divided logarithmic powers `X^k / k!` and `(-X)^k / k!`.

## Main declarations

* `Papers.arxiv_2109_10136.LogLaurent`, `Papers.arxiv_2109_10136.laurentDeriv`,
  `Papers.arxiv_2109_10136.logDeriv`, `Papers.arxiv_2109_10136.logDeriv_eq_zero_iff`,
  `Papers.arxiv_2109_10136.logDeriv_div_mem_laurent`:
  the differential ring `ℂ((t))[L]` with `L' = t⁻¹`, its constants `ℂ`, and logarithmic-derivative
  residue extraction.
* `Papers.arxiv_2109_10136.logOrder`, `Papers.arxiv_2109_10136.logOrder_wronskian_ge`,
  `Papers.arxiv_2109_10136.exists_logDeriv_eq_of_neg_one_le`,
  `Papers.arxiv_2109_10136.ofPowerSeriesLog`:
  minimal Laurent order on `LogLaurent`, Wronskian order lower bounds, solvability of
  `logDeriv f = g` when `-1 ≤ logOrder g`, and the power-series embedding `ℂ⟦t⟧ →+* LogLaurent`.
* `Papers.arxiv_2109_10136.inftyDeriv`, `Papers.arxiv_2109_10136.inftyDeriv_eq_zero_iff`,
  `Papers.arxiv_2109_10136.wronskian_smul_derivation`,
  `Papers.arxiv_2109_10136.wronskian_inftyDeriv_eq`:
  coordinate change at `∞` (`-t² logDeriv`), its constants `ℂ`, and Wronskian scaling.
* `Papers.arxiv_2109_10136.logDeriv_inv_factorial_smul_neg_X_pow_succ`,
  `Papers.arxiv_2109_10136.inftyDeriv_inv_factorial_smul_X_pow_succ`,
  `Papers.arxiv_2109_10136.logOrder_C_mul_X_pow`,
  `Papers.arxiv_2109_10136.logOrder_C_mul_neg_X_pow`:
  divided-power differentiation and valuation formulas for `X^k` and `(-X)^k`.

## Source correspondence

* `siegel_arxiv_v3.tex` (`arXiv:2109.10136v3`, Section 2.3 (Theorem 3) and Section 4.5,
  lines 569–596 and 1684–1695): formal logarithmic-Laurent solutions, valuation orders, and
  local derivations at finite points and at `∞`.

## Formalization notes

None.
-/

public section

open scoped Polynomial LaurentSeries PowerSeries Matrix

namespace Papers.arxiv_2109_10136

/-! ### Differential algebra `ℂ((t))[L]` -/

/-- The polynomial ring `ℂ((t))[L]` over formal Laurent series, modeling logarithmic-Laurent
expansions at finite points and at `∞`. -/
abbrev LogLaurent := Polynomial (LaurentSeries ℂ)

/-- Coefficientwise formal derivative on `LaurentSeries ℂ` as a `ℂ`-derivation. -/
noncomputable def laurentDeriv : Derivation ℂ (LaurentSeries ℂ) (LaurentSeries ℂ) :=
  TauCeti.laurentSeriesDerivation ℂ

/-- Definitional equality for `laurentDeriv`. -/
theorem laurentDeriv_def : laurentDeriv = TauCeti.laurentSeriesDerivation ℂ := by rfl

/-- Coefficient formula for `laurentDeriv`. -/
@[simp, grind =] theorem laurentDeriv_coeff (f : LaurentSeries ℂ) (n : ℤ) :
    (laurentDeriv f).coeff n = (n + 1 : ℂ) * f.coeff (n + 1) := by simp [laurentDeriv]

/-- The residue of `laurentDeriv f` at `t⁻¹` vanishes. -/
theorem laurentDeriv_coeff_neg_one (f : LaurentSeries ℂ) :
    (laurentDeriv f).coeff (-1) = 0 := by simp [laurentDeriv_coeff]

/-- Constant series are precisely the constants of `laurentDeriv`. -/
theorem laurentDeriv_eq_zero_iff (f : LaurentSeries ℂ) :
    laurentDeriv f = 0 ↔ ∃ c : ℂ, HahnSeries.C c = f := by
  simpa [laurentDeriv] using (LaurentSeries.derivative_eq_zero_iff_exists_C (R := ℂ) (f := f))

/-- Quotient rule for `laurentDeriv` on formal Laurent series. -/
theorem laurentDeriv_div (f g : LaurentSeries ℂ) :
    laurentDeriv (f / g) = (laurentDeriv f * g - f * laurentDeriv g) / g ^ 2 := by
  simpa [laurentDeriv] using (LaurentSeries.derivative_div (K := ℂ) f g)

/-- The canonical `ℂ`-algebra map into `LogLaurent` sends `c` to
`Polynomial.C (HahnSeries.C c)`. -/
theorem algebraMap_logLaurent_eq (c : ℂ) :
    algebraMap ℂ LogLaurent c = Polynomial.C (HahnSeries.C c) := by
  rw [Polynomial.algebraMap_apply, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, HahnSeries.ofPowerSeries_C]

/-- Scalar multiplication in `LogLaurent` by `c : ℂ` coincides with
`algebraMap ℂ LogLaurent c *`. -/
theorem algebraMap_mul_eq_smul_logLaurent (c : ℂ) (P : LogLaurent) :
    algebraMap ℂ LogLaurent c * P = c • P := by
  rw [Polynomial.algebraMap_apply, ← Polynomial.smul_eq_C_mul,
    IsScalarTower.algebraMap_smul (LaurentSeries ℂ) c P]

/-- Coefficient extraction commutes with `ℂ`-scalar multiplication on `LogLaurent`. -/
theorem coeff_smul_logLaurent (c : ℂ) (P : LogLaurent) (k : ℕ) :
    (c • P).coeff k = c • P.coeff k := by
  ext n
  rw [← algebraMap_mul_eq_smul_logLaurent, algebraMap_logLaurent_eq, Polynomial.coeff_C_mul,
    HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]

private noncomputable def mapLaurentDeriv (P : LogLaurent) : LogLaurent :=
  P.sum fun k f ↦ Polynomial.monomial k (laurentDeriv f)

private theorem mapLaurentDeriv_coeff (P : LogLaurent) (k : ℕ) :
    (mapLaurentDeriv P).coeff k = laurentDeriv (P.coeff k) := by
  classical
  change (P.support.sum fun i ↦ Polynomial.monomial i (laurentDeriv (P.coeff i))).coeff k = _
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
    Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hk, map_zero]

private theorem mapLaurentDeriv_add (P Q : LogLaurent) :
    mapLaurentDeriv (P + Q) = mapLaurentDeriv P + mapLaurentDeriv Q := by
  ext k; simp [mapLaurentDeriv_coeff]

private theorem mapLaurentDeriv_smul (c : ℂ) (P : LogLaurent) :
    mapLaurentDeriv (c • P) = c • mapLaurentDeriv P := by
  ext k n
  simp only [mapLaurentDeriv_coeff, coeff_smul_logLaurent, HahnSeries.coeff_smul,
    laurentDeriv_coeff, smul_eq_mul]
  ring

private theorem mapLaurentDeriv_monomial (n : ℕ) (f : LaurentSeries ℂ) :
    mapLaurentDeriv (Polynomial.monomial n f) = Polynomial.monomial n (laurentDeriv f) := by
  ext k
  by_cases hk : n = k <;> simp [mapLaurentDeriv_coeff, Polynomial.coeff_monomial, hk]

private theorem mapLaurentDeriv_mul (P Q : LogLaurent) :
    mapLaurentDeriv (P * Q) = P * mapLaurentDeriv Q + mapLaurentDeriv P * Q := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ => simp only [add_mul, mapLaurentDeriv_add, h₁, h₂]; abel
  | monomial n a =>
    induction Q using Polynomial.induction_on' with
    | add Q₁ Q₂ h₁ h₂ => simp only [mul_add, mapLaurentDeriv_add, h₁, h₂]; abel
    | monomial m b =>
      simp only [Polynomial.monomial_mul_monomial, mapLaurentDeriv_monomial,
        laurentDeriv.leibniz, smul_eq_mul, map_add]
      rw [mul_comm a (laurentDeriv b), mul_comm b (laurentDeriv a), add_comm]

/-- Extension of `laurentDeriv` to `LogLaurent = ℂ((t))[L]` satisfying `logDeriv L = t⁻¹`. -/
noncomputable def logDeriv :
    @Derivation ℂ LogLaurent LogLaurent _ _ _ _ _ Algebra.toModule :=
  @Derivation.mk ℂ LogLaurent LogLaurent _ _ _ _ Semiring.toModule Algebra.toModule
    (@LinearMap.mk ℂ ℂ _ _ (RingHom.id ℂ) LogLaurent LogLaurent _ _
      Algebra.toModule Algebra.toModule
      (@AddHom.mk LogLaurent LogLaurent _ _
        (fun P ↦ (P.sum fun k f ↦ Polynomial.monomial k (laurentDeriv f)) +
          Polynomial.C (HahnSeries.single (-1 : ℤ) (1 : ℂ)) * P.derivative)
        (fun P Q ↦ by
          change mapLaurentDeriv (P + Q) +
              Polynomial.C (HahnSeries.single (-1 : ℤ) (1 : ℂ)) * (P + Q).derivative =
            (mapLaurentDeriv P +
                Polynomial.C (HahnSeries.single (-1 : ℤ) (1 : ℂ)) * P.derivative) +
              (mapLaurentDeriv Q +
                Polynomial.C (HahnSeries.single (-1 : ℤ) (1 : ℂ)) * Q.derivative)
          simp only [mapLaurentDeriv_add, Polynomial.derivative_add, mul_add]; abel_nf))
      (fun c P ↦ by
        dsimp only [RingHom.id_apply]
        rw [@Algebra.smul_def ℂ LogLaurent _ _ _ c P, @Algebra.smul_def ℂ LogLaurent _ _ _ c _]
        change mapLaurentDeriv (algebraMap ℂ LogLaurent c * P) +
            Polynomial.C (HahnSeries.single (-1 : ℤ) (1 : ℂ)) *
              (algebraMap ℂ LogLaurent c * P).derivative =
          algebraMap ℂ LogLaurent c * (mapLaurentDeriv P +
            Polynomial.C (HahnSeries.single (-1 : ℤ) (1 : ℂ)) * P.derivative)
        nth_rw 1 [algebraMap_mul_eq_smul_logLaurent]
        rw [mapLaurentDeriv_smul, ← algebraMap_mul_eq_smul_logLaurent,
          Polynomial.algebraMap_apply, Polynomial.derivative_C_mul]; ring))
    (by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
      change (mapLaurentDeriv 1 + Polynomial.C (HahnSeries.single (-1 : ℤ) (1 : ℂ)) *
        (1 : LogLaurent).derivative).coeff k = 0
      rw [Polynomial.derivative_one, mul_zero, add_zero, mapLaurentDeriv_coeff]
      by_cases hk : k = 0
      · subst hk; simp
      · rw [Polynomial.coeff_one, ite_eq_right hk, map_zero])
    (fun P Q ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      change mapLaurentDeriv (P * Q) +
          Polynomial.C (HahnSeries.single (-1 : ℤ) (1 : ℂ)) * (P * Q).derivative =
        P • (mapLaurentDeriv Q +
            Polynomial.C (HahnSeries.single (-1 : ℤ) (1 : ℂ)) * Q.derivative) +
          Q • (mapLaurentDeriv P +
            Polynomial.C (HahnSeries.single (-1 : ℤ) (1 : ℂ)) * P.derivative)
      rw [mapLaurentDeriv_mul, Polynomial.derivative_mul, smul_eq_mul, smul_eq_mul]; ring)

/-- Explicit formula for `logDeriv P`. -/
theorem logDeriv_def (P : LogLaurent) :
    logDeriv P = (P.sum fun k f ↦ Polynomial.monomial k (laurentDeriv f)) +
      Polynomial.C (HahnSeries.single (-1 : ℤ) (1 : ℂ)) * P.derivative := by rfl

/-- `logDeriv` obeys the Leibniz product rule. -/
theorem logDeriv_mul (P Q : LogLaurent) :
    logDeriv (P * Q) = P * logDeriv Q + Q * logDeriv P := by
  change mapLaurentDeriv (P * Q) +
      Polynomial.C (HahnSeries.single (-1 : ℤ) (1 : ℂ)) * (P * Q).derivative =
    P * (mapLaurentDeriv Q +
        Polynomial.C (HahnSeries.single (-1 : ℤ) (1 : ℂ)) * Q.derivative) +
      Q * (mapLaurentDeriv P +
        Polynomial.C (HahnSeries.single (-1 : ℤ) (1 : ℂ)) * P.derivative)
  rw [mapLaurentDeriv_mul, Polynomial.derivative_mul]; ring

/-- `logDeriv` acts on constant polynomials `Polynomial.C f` by `laurentDeriv`. -/
@[simp] theorem logDeriv_C (f : LaurentSeries ℂ) :
    logDeriv (Polynomial.C f) = Polynomial.C (laurentDeriv f) := by
  change mapLaurentDeriv (Polynomial.C f) +
      Polynomial.C (HahnSeries.single (-1 : ℤ) (1 : ℂ)) * (Polynomial.C f).derivative = _
  rw [Polynomial.derivative_C, mul_zero, add_zero, ← Polynomial.monomial_zero_left,
    mapLaurentDeriv_monomial, Polynomial.monomial_zero_left]

/-- `logDeriv` sends the logarithmic variable `X` (`L`) to `t⁻¹`. -/
@[simp] theorem logDeriv_X :
    logDeriv (Polynomial.X : LogLaurent) = Polynomial.C (HahnSeries.single (-1 : ℤ) (1 : ℂ)) := by
  change mapLaurentDeriv Polynomial.X + Polynomial.C (HahnSeries.single (-1 : ℤ) (1 : ℂ)) *
      (Polynomial.X : LogLaurent).derivative = _
  rw [← Polynomial.monomial_one_one_eq_X, mapLaurentDeriv_monomial, laurentDeriv.map_one_eq_zero,
    Polynomial.monomial_zero_right, zero_add, Polynomial.monomial_one_one_eq_X,
    Polynomial.derivative_X, mul_one]

/-- `logDeriv` obeys the power rule. -/
theorem logDeriv_pow (P : LogLaurent) (n : ℕ) :
    logDeriv (P ^ n) = n • (P ^ (n - 1) * logDeriv P) := by
  induction n with
  | zero =>
    simp only [zero_smul]
    rw [pow_zero, ← Polynomial.C_1, logDeriv_C, laurentDeriv.map_one_eq_zero, Polynomial.C_0]
  | succ n ih =>
    rw [pow_succ, logDeriv_mul, ih, Nat.add_sub_cancel]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ, add_smul, one_smul]; ring

/-- `logDeriv` vanishes on complex scalars `algebraMap ℂ LogLaurent c`. -/
theorem logDeriv_algebraMap (c : ℂ) : logDeriv (algebraMap ℂ LogLaurent c) = 0 := by
  rw [algebraMap_logLaurent_eq, logDeriv_C, (laurentDeriv_eq_zero_iff _).mpr ⟨c, rfl⟩,
    Polynomial.C_0]

/-- `logDeriv` preserves coefficientwise `ℂ`-scalar multiplication. -/
theorem logDeriv_smul (c : ℂ) (P : LogLaurent) : logDeriv (c • P) = c • logDeriv P := by
  rw [← algebraMap_mul_eq_smul_logLaurent, ← algebraMap_mul_eq_smul_logLaurent,
    logDeriv_mul, logDeriv_algebraMap, mul_zero, add_zero]

/-- Coefficient formula for `logDeriv P` in `LogLaurent`. -/
theorem logDeriv_coeff (P : LogLaurent) (k : ℕ) :
    (logDeriv P).coeff k =
      laurentDeriv (P.coeff k) +
        ((k + 1 : ℕ) : ℂ) • (HahnSeries.single (-1 : ℤ) (1 : ℂ) * P.coeff (k + 1)) := by
  change (mapLaurentDeriv P +
      Polynomial.C (HahnSeries.single (-1 : ℤ) (1 : ℂ)) * P.derivative).coeff k = _
  rw [Polynomial.coeff_add, mapLaurentDeriv_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_derivative]
  congr 1
  have hcast : (k : LaurentSeries ℂ) + 1 = ((k + 1 : ℕ) : LaurentSeries ℂ) := by push_cast; rfl
  rw [hcast, mul_left_comm, mul_comm (P.coeff (k + 1)), ← HahnSeries.single_zero_natCast,
    ← HahnSeries.C_apply, mul_comm (HahnSeries.single (-1 : ℤ) (1 : ℂ)), mul_assoc,
    HahnSeries.C_mul_eq_smul]

/-- If `P` is monic of positive degree, `natDegree (logDeriv P) < natDegree P`. -/
theorem natDegree_logDeriv_lt_of_monic {P : LogLaurent} (hP : P.Monic) (hdeg : 0 < P.natDegree) :
    (logDeriv P).natDegree < P.natDegree := by
  have hle : (logDeriv P).natDegree ≤ P.natDegree :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [logDeriv_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk,
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_lt hk),
        map_zero, mul_zero, smul_zero, add_zero]
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hlead : (logDeriv P).coeff P.natDegree = 0 := by
    rw [logDeriv_coeff, show P.coeff P.natDegree = 1 from hP.leadingCoeff,
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _),
      laurentDeriv.map_one_eq_zero, mul_zero, smul_zero, add_zero]
  have hlog0 : logDeriv P = 0 :=
    Polynomial.leadingCoeff_eq_zero.mp (by rw [Polynomial.leadingCoeff, heq, hlead])
  rw [hlog0, Polynomial.natDegree_zero] at heq; exact hdeg.ne heq

/-- The constants of `logDeriv` on `LogLaurent` are precisely the complex numbers `ℂ`. -/
theorem logDeriv_eq_zero_iff (P : LogLaurent) :
    logDeriv P = 0 ↔ ∃ c : ℂ, P = Polynomial.C (HahnSeries.C c) := by
  constructor
  · intro h
    by_cases hP : P = 0
    · exact ⟨0, by simp [hP]⟩
    by_cases hd : P.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hd] at h ⊢; rw [logDeriv_C] at h
      obtain ⟨c, hc⟩ := (laurentDeriv_eq_zero_iff _).mp
        (Polynomial.C_injective (h.trans Polynomial.C_0.symm))
      exact ⟨c, by rw [hc]⟩
    · have htop : (logDeriv P).coeff P.natDegree = 0 := by rw [h, Polynomial.coeff_zero]
      rw [logDeriv_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _),
        mul_zero, smul_zero, add_zero] at htop
      obtain ⟨c, hc⟩ := (laurentDeriv_eq_zero_iff _).mp htop
      have hc0 : c ≠ 0 := fun hc0 ↦ hP <| by
        rw [← Polynomial.leadingCoeff_eq_zero, Polynomial.leadingCoeff, ← hc, hc0, map_zero]
      have hsub : (logDeriv P).coeff (P.natDegree - 1) = 0 := by rw [h, Polynomial.coeff_zero]
      rw [logDeriv_coeff, Nat.sub_add_cancel (Nat.pos_of_ne_zero hd), ← hc] at hsub
      have hneg := congrArg (fun f : LaurentSeries ℂ ↦ f.coeff (-1)) hsub
      rw [HahnSeries.coeff_zero, HahnSeries.coeff_add, laurentDeriv_coeff_neg_one, zero_add,
        HahnSeries.coeff_smul, smul_eq_mul, mul_comm (HahnSeries.single (-1 : ℤ) (1 : ℂ)),
        HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_single_same,
        smul_eq_mul, mul_one] at hneg
      exact (hd (Nat.cast_eq_zero.mp ((mul_eq_zero.mp hneg).resolve_right hc0))).elim
  · rintro ⟨c, rfl⟩
    rw [← algebraMap_logLaurent_eq, logDeriv_algebraMap]

/-- If `W ≠ 0` satisfies `logDeriv W = Polynomial.C r * W`, then `W = Polynomial.C w` with `w ≠ 0`
and `r.coeff (-1) = (w.order : ℂ)`. -/
theorem logDeriv_div_mem_laurent {W : LogLaurent} (hW : W ≠ 0) {r : LaurentSeries ℂ}
    (h : logDeriv W = Polynomial.C r * W) :
    ∃ w : LaurentSeries ℂ, w ≠ 0 ∧ W = Polynomial.C w ∧ r.coeff (-1) = (w.order : ℂ) := by
  by_cases hd : W.natDegree = 0
  · have hw0 : W.coeff 0 ≠ 0 := fun hw0 ↦
      hW (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd, hw0, map_zero])
    refine ⟨W.coeff 0, hw0, Polynomial.eq_C_of_natDegree_eq_zero hd, ?_⟩
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, logDeriv_C, ← map_mul] at h
    have hrinv : r = laurentDeriv (W.coeff 0) * (W.coeff 0)⁻¹ := by
      rw [Polynomial.C_injective h, mul_assoc, mul_inv_cancel₀ hw0, mul_one]
    rw [hrinv]
    simpa [laurentDeriv] using
      (LaurentSeries.coeff_neg_one_derivative_mul_inv (K := ℂ) (W.coeff 0))
  · exfalso
    set d := W.natDegree
    have hw_d_ne : W.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hW
    have htop := congrArg (fun P : LogLaurent ↦ P.coeff d) h
    rw [logDeriv_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self d),
      mul_zero, smul_zero, add_zero, Polynomial.coeff_C_mul] at htop
    have hsub := congrArg (fun P : LogLaurent ↦ P.coeff (d - 1)) h
    rw [logDeriv_coeff, Nat.sub_add_cancel (Nat.pos_of_ne_zero hd),
      Polynomial.coeff_C_mul] at hsub
    have hquot : laurentDeriv (W.coeff (d - 1) / W.coeff d) =
        -((d : ℂ) • HahnSeries.single (-1 : ℤ) (1 : ℂ)) := by
      rw [laurentDeriv_div, htop, eq_sub_of_add_eq hsub]
      have hnum : ((r * W.coeff (d - 1) -
            (d : ℂ) • (HahnSeries.single (-1 : ℤ) (1 : ℂ) * W.coeff d)) * W.coeff d -
            W.coeff (d - 1) * (r * W.coeff d)) =
          -((d : ℂ) • HahnSeries.single (-1 : ℤ) (1 : ℂ)) * (W.coeff d) ^ 2 := by
        rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul]; ring
      rw [hnum, mul_div_cancel_right₀ _ (pow_ne_zero 2 hw_d_ne)]
    have hneg := congrArg (fun f : LaurentSeries ℂ ↦ f.coeff (-1)) hquot
    rw [laurentDeriv_coeff_neg_one, HahnSeries.coeff_neg, HahnSeries.coeff_smul,
      HahnSeries.coeff_single_same, smul_eq_mul, mul_one] at hneg
    exact hd (Nat.cast_eq_zero.mp (neg_eq_zero.mp hneg.symm))

/-! ### `logOrder`, Wronskian bounds, and formal integration -/

/-- Minimal Laurent valuation order across all `L`-coefficients of `P : LogLaurent`. -/
noncomputable def logOrder (P : LogLaurent) : WithTop ℤ :=
  P.support.inf fun k ↦ (P.coeff k).orderTop

/-- Definitional formula for `logOrder P`. -/
theorem logOrder_def (P : LogLaurent) :
    logOrder P = P.support.inf fun k ↦ (P.coeff k).orderTop := by rfl

/-- `logOrder` of `0` is `⊤`. -/
@[simp] theorem logOrder_zero : logOrder 0 = ⊤ := by simp [logOrder]

/-- `logOrder` of `Polynomial.C f` equals `f.orderTop`. -/
@[simp] theorem logOrder_C (f : LaurentSeries ℂ) : logOrder (Polynomial.C f) = f.orderTop := by
  classical
  by_cases hf : f = 0 <;> simp [logOrder, hf, Polynomial.support_C]

/-- `logOrder` of a monomial `Polynomial.monomial k f` equals `f.orderTop`. -/
@[simp] theorem logOrder_monomial (k : ℕ) (f : LaurentSeries ℂ) :
    logOrder (Polynomial.monomial k f) = f.orderTop := by
  classical
  by_cases hf : f = 0 <;> simp [logOrder, hf]

/-- Lower-bound characterization for `logOrder P`. -/
theorem le_logOrder_iff {P : LogLaurent} {n : WithTop ℤ} :
    n ≤ logOrder P ↔ ∀ k : ℕ, n ≤ (P.coeff k).orderTop := by
  simp only [logOrder, Finset.le_inf_iff, Polynomial.mem_support_iff]
  refine ⟨fun h k ↦ ?_, fun h k _ ↦ h k⟩
  by_cases hk : P.coeff k = 0
  · simp [hk]
  · exact h k hk

/-- `logOrder P = ⊤` if and only if `P = 0`. -/
@[simp] theorem logOrder_eq_top_iff {P : LogLaurent} : logOrder P = ⊤ ↔ P = 0 := by
  rw [← top_le_iff, le_logOrder_iff, AddMonoidAlgebra.ext_iff, Finsupp.ext_iff]; simp

/-- Ultrametric inequality for `HahnSeries.orderTop` on `LaurentSeries ℂ`. -/
theorem orderTop_add_ge (f g : LaurentSeries ℂ) :
    min f.orderTop g.orderTop ≤ (f + g).orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]; intro j hj
  rw [HahnSeries.coeff_add,
    HahnSeries.coeff_eq_zero_of_lt_orderTop (hj.trans_le (min_le_left _ _)),
    HahnSeries.coeff_eq_zero_of_lt_orderTop (hj.trans_le (min_le_right _ _)), add_zero]

/-- `HahnSeries.orderTop` of a finite sum is at least a common lower bound on the summands. -/
theorem le_orderTop_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries ℂ)
    {n : WithTop ℤ} (h : ∀ i ∈ s, n ≤ (f i).orderTop) : n ≤ (∑ i ∈ s, f i).orderTop := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (le_min (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))) (orderTop_add_ge _ _)

/-- `logOrder` of a sum is at least the minimum of the summands' `logOrder`s. -/
theorem logOrder_add_ge (P Q : LogLaurent) :
    min (logOrder P) (logOrder Q) ≤ logOrder (P + Q) := by
  rw [le_logOrder_iff]; intro k; rw [Polynomial.coeff_add]
  exact le_trans (min_le_min (le_logOrder_iff.mp le_rfl k) (le_logOrder_iff.mp le_rfl k))
    (orderTop_add_ge _ _)

/-- `logOrder` of a finite sum is at least a common lower bound on the summands. -/
theorem le_logOrder_sum {ι : Type*} (s : Finset ι) (f : ι → LogLaurent) {n : WithTop ℤ}
    (h : ∀ i ∈ s, n ≤ logOrder (f i)) : n ≤ logOrder (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (le_min (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))) (logOrder_add_ge _ _)

/-- `logOrder` of a product is at least the sum of the factors' `logOrder`s. -/
theorem logOrder_mul_ge (P Q : LogLaurent) : logOrder P + logOrder Q ≤ logOrder (P * Q) := by
  rw [le_logOrder_iff]; intro k; rw [Polynomial.coeff_mul]
  refine le_orderTop_sum _ _ fun ij _ ↦ ?_
  rw [HahnSeries.orderTop_mul]
  exact add_le_add (le_logOrder_iff.mp le_rfl ij.1) (le_logOrder_iff.mp le_rfl ij.2)

/-- `logOrder` of a finite product is at least the sum of the factors' `logOrder`s. -/
theorem le_logOrder_prod {ι : Type*} (s : Finset ι) (f : ι → LogLaurent) :
    ∑ i ∈ s, logOrder (f i) ≤ logOrder (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    change (0 : WithTop ℤ) ≤ logOrder (Polynomial.C (1 : LaurentSeries ℂ))
    rw [logOrder_C, HahnSeries.orderTop_one]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact le_trans (add_le_add_right ih _) (logOrder_mul_ge _ _)

/-- Negation preserves `logOrder`. -/
@[simp] theorem logOrder_neg (P : LogLaurent) : logOrder (-P) = logOrder P := by
  have hle (Q : LogLaurent) : logOrder Q ≤ logOrder (-Q) := by
    rw [le_logOrder_iff]; intro k
    rw [Polynomial.coeff_neg, HahnSeries.orderTop_neg]
    exact le_logOrder_iff.mp le_rfl k
  exact le_antisymm (by simpa using hle (-P)) (hle P)

/-- Nonzero complex scalar multiplication preserves `logOrder`. -/
theorem logOrder_smul_of_ne_zero {c : ℂ} (hc : c ≠ 0) (P : LogLaurent) :
    logOrder (c • P) = logOrder P := by
  have hord (a : ℂ) (ha : a ≠ 0) (Q : LogLaurent) : logOrder Q ≤ logOrder (a • Q) := by
    rw [le_logOrder_iff]; intro k
    rw [coeff_smul_logLaurent, ← HahnSeries.C_mul_eq_smul, HahnSeries.orderTop_mul,
      HahnSeries.C_apply, HahnSeries.orderTop_single ha, WithTop.coe_zero, zero_add]
    exact le_logOrder_iff.mp le_rfl k
  refine le_antisymm ?_ (hord c hc P)
  have hinv : c⁻¹ • (c • P) = P := by
    rw [← algebraMap_mul_eq_smul_logLaurent, ← algebraMap_mul_eq_smul_logLaurent, ← mul_assoc,
      ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  simpa [hinv] using hord c⁻¹ (inv_ne_zero hc) (c • P)

/-- Every complex scalar in `LogLaurent` has nonnegative `logOrder`. -/
theorem zero_le_logOrder_algebraMap (c : ℂ) :
    ((0 : ℤ) : WithTop ℤ) ≤ logOrder (algebraMap ℂ LogLaurent c) := by
  rw [algebraMap_logLaurent_eq, logOrder_C, HahnSeries.C_apply]
  exact HahnSeries.orderTop_single_le (a := (0 : ℤ))

/-- `logDeriv` drops `logOrder` by at most `1`: `logOrder P ≤ logOrder (logDeriv P) + 1`. -/
theorem logOrder_logDeriv_ge (P : LogLaurent) : logOrder P ≤ logOrder (logDeriv P) + 1 := by
  by_cases hd : logDeriv P = 0
  · simp [hd]
  obtain ⟨k, _, hmin⟩ := Finset.exists_mem_eq_inf _ (Polynomial.support_nonempty.mpr hd)
    fun k ↦ ((logDeriv P).coeff k).orderTop
  change logOrder P ≤ ((logDeriv P).support.inf fun k ↦ ((logDeriv P).coeff k).orderTop) + 1
  rw [hmin, logDeriv_coeff]
  have h1 : logOrder P ≤ (laurentDeriv (P.coeff k)).orderTop + 1 :=
    le_trans (le_logOrder_iff.mp le_rfl k)
      (by simpa [laurentDeriv] using LaurentSeries.orderTop_le_orderTop_derivative_add_one _)
  have h2 : logOrder P ≤
      (((k + 1 : ℕ) : ℂ) • (HahnSeries.single (-1 : ℤ) (1 : ℂ) * P.coeff (k + 1))).orderTop +
        1 := by
    have hsm : ((k + 1 : ℕ) : ℂ) • (HahnSeries.single (-1 : ℤ) (1 : ℂ) * P.coeff (k + 1)) =
        HahnSeries.single (-1 : ℤ) ((k + 1 : ℕ) : ℂ) * P.coeff (k + 1) := by
      ext n
      rw [HahnSeries.coeff_smul, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul,
        smul_eq_mul, one_mul]
    rw [hsm, HahnSeries.orderTop_mul,
      HahnSeries.orderTop_single (by exact_mod_cast Nat.succ_ne_zero k)]
    refine le_trans (le_logOrder_iff.mp le_rfl (k + 1)) ?_
    cases (P.coeff (k + 1)).orderTop with
    | top => simp
    | coe m =>
      rw [← WithTop.coe_one, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]; omega
  have hmin12 := orderTop_add_ge (laurentDeriv (P.coeff k))
    (((k + 1 : ℕ) : ℂ) • (HahnSeries.single (-1 : ℤ) (1 : ℂ) * P.coeff (k + 1)))
  rcases le_total (laurentDeriv (P.coeff k)).orderTop
      (((k + 1 : ℕ) : ℂ) •
        (HahnSeries.single (-1 : ℤ) (1 : ℂ) * P.coeff (k + 1))).orderTop with hab | hab
  · exact le_trans h1 (add_le_add (le_trans (le_min le_rfl hab) hmin12) le_rfl)
  · exact le_trans h2 (add_le_add (le_trans (le_min hab le_rfl) hmin12) le_rfl)

private theorem le_logOrder_iterate_logDeriv {P : LogLaurent} {m : ℤ}
    (hm : (m : WithTop ℤ) ≤ logOrder P) :
    ∀ k : ℕ, ((m - k : ℤ) : WithTop ℤ) ≤ logOrder ((logDeriv : LogLaurent → LogLaurent)^[k] P)
  | 0 => by simpa using hm
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    have h := (le_logOrder_iterate_logDeriv hm k).trans (logOrder_logDeriv_ge _)
    cases ho : logOrder (logDeriv ((logDeriv : LogLaurent → LogLaurent)^[k] P)) with
    | top => simp
    | coe n =>
      rw [ho, ← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_le_coe] at h
      exact WithTop.coe_le_coe.mpr (by omega)

/-- Lower bound on `logOrder (logDeriv.wronskian f)` from lower bounds on `logOrder (f j)`. -/
theorem logOrder_wronskian_ge {μ : ℕ} (f : Fin μ → LogLaurent) (o : Fin μ → ℤ)
    (ho : ∀ j, (o j : WithTop ℤ) ≤ logOrder (f j)) :
    (((∑ j, o j) - ((μ * (μ - 1) / 2 : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
      logOrder (logDeriv.wronskian f) := by
  classical
  rw [logDeriv.wronskian_def, Matrix.det_apply]
  refine le_logOrder_sum Finset.univ _ fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have hsign : ((0 : ℤ) : WithTop ℤ) ≤ logOrder (((Equiv.Perm.sign σ : ℤ) : LogLaurent)) := by
    rw [← Polynomial.C_eq_intCast, logOrder_C, ← HahnSeries.single_zero_intCast]
    exact HahnSeries.orderTop_single_le (a := (0 : ℤ))
  have hsum_fin : (∑ i : Fin μ, (i.val : ℤ)) = ((μ * (μ - 1) / 2 : ℕ) : ℤ) := by
    exact_mod_cast (by rw [Fin.sum_univ_eq_sum_range (fun i ↦ i) μ, Finset.sum_range_id] :
      (∑ i : Fin μ, i.val) = μ * (μ - 1) / 2)
  have hprod : (((∑ j, o j) - ((μ * (μ - 1) / 2 : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
      logOrder (∏ i : Fin μ, (Matrix.of fun i j : Fin μ ↦
        (logDeriv : LogLaurent → LogLaurent)^[i.val] (f j)) (σ i) i) := by
    rw [show (((∑ j, o j) - ((μ * (μ - 1) / 2 : ℕ) : ℤ) : ℤ) : WithTop ℤ) =
        ∑ i : Fin μ, ((o i - ((σ i).val : ℤ) : ℤ) : WithTop ℤ) by
      rw [← WithTop.coe_sum, WithTop.coe_inj, Finset.sum_sub_distrib,
        Equiv.sum_comp σ (fun i : Fin μ ↦ (i.val : ℤ)), hsum_fin]]
    refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (le_logOrder_prod Finset.univ _)
    rw [Matrix.of_apply]; exact le_logOrder_iterate_logDeriv (ho i) (σ i).val
  have hmul := le_trans (add_le_add hsign hprod) (logOrder_mul_ge _ _)
  rwa [WithTop.coe_zero, zero_add] at hmul

/-- When every `f j` is a power series (`f j = Polynomial.C (g j)` with `0 ≤ (g j).orderTop`),
`logDeriv.wronskian f` has nonnegative `logOrder`. -/
theorem zero_le_logOrder_wronskian_of_nonneg {μ : ℕ} (g : Fin μ → LaurentSeries ℂ)
    (hg : ∀ j, (0 : WithTop ℤ) ≤ (g j).orderTop) :
    ((0 : ℤ) : WithTop ℤ) ≤ logOrder (logDeriv.wronskian fun j ↦ Polynomial.C (g j)) := by
  classical
  have hiter : ∀ (k : ℕ) (h : LaurentSeries ℂ), (0 : WithTop ℤ) ≤ h.orderTop →
      (logDeriv : LogLaurent → LogLaurent)^[k] (Polynomial.C h) =
        Polynomial.C ((laurentDeriv : LaurentSeries ℂ → LaurentSeries ℂ)^[k] h) ∧
      (0 : WithTop ℤ) ≤ ((laurentDeriv : LaurentSeries ℂ → LaurentSeries ℂ)^[k] h).orderTop := by
    intro k; induction k with
    | zero => intro h hh; exact ⟨rfl, hh⟩
    | succ k ih =>
      intro h hh
      obtain ⟨heq, hord⟩ := ih h hh
      refine ⟨by rw [Function.iterate_succ_apply', heq, logDeriv_C, Function.iterate_succ_apply'],
        ?_⟩
      rw [Function.iterate_succ_apply', HahnSeries.le_orderTop_iff_forall]
      intro j hj
      have hj0 : j < 0 := by exact_mod_cast hj
      rw [laurentDeriv_coeff]
      rcases lt_or_eq_of_le (show j + 1 ≤ 0 by omega) with hlt | h0
      · rw [HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hlt).trans_le hord),
          mul_zero]
      · simp [show (j + 1 : ℂ) = 0 by exact_mod_cast h0]
  rw [logDeriv.wronskian_def, Matrix.det_apply]
  refine le_logOrder_sum Finset.univ _ fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have hsign : ((0 : ℤ) : WithTop ℤ) ≤ logOrder (((Equiv.Perm.sign σ : ℤ) : LogLaurent)) := by
    rw [← Polynomial.C_eq_intCast, logOrder_C, ← HahnSeries.single_zero_intCast]
    exact HahnSeries.orderTop_single_le (a := (0 : ℤ))
  have hprod : ((0 : ℤ) : WithTop ℤ) ≤ logOrder (∏ i : Fin μ,
      (Matrix.of fun r j : Fin μ ↦ (logDeriv : LogLaurent → LogLaurent)^[r.val]
        (Polynomial.C (g j))) (σ i) i) := by
    rw [show ((0 : ℤ) : WithTop ℤ) = ∑ _i : Fin μ, (0 : WithTop ℤ) by simp]
    refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (le_logOrder_prod Finset.univ _)
    rw [Matrix.of_apply, (hiter (σ i).val (g i) (hg i)).1, logOrder_C]
    exact (hiter (σ i).val (g i) (hg i)).2
  have hmul := le_trans (add_le_add hsign hprod) (logOrder_mul_ge _ _)
  rwa [WithTop.coe_zero, zero_add] at hmul

/-- Formal integration of a power series (`0 ≤ g.orderTop`) inside `LaurentSeries ℂ`. -/
theorem exists_laurentDeriv_eq_of_nonneg {g : LaurentSeries ℂ}
    (hg : (0 : WithTop ℤ) ≤ g.orderTop) :
    ∃ f : LaurentSeries ℂ, (1 : WithTop ℤ) ≤ f.orderTop ∧ laurentDeriv f = g := by
  let coeffFn : ℤ → ℂ := fun n ↦ if n ≤ 0 then 0 else (n : ℂ)⁻¹ * g.coeff (n - 1)
  have hb : BddBelow (Function.support coeffFn) :=
    ⟨1, fun n hn ↦ by by_contra hlt; exact hn (ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim)⟩
  refine ⟨HahnSeries.ofSuppBddBelow coeffFn hb, ?_, ?_⟩
  · rw [HahnSeries.le_orderTop_iff_forall]; intro j hj
    have hj1 : j < (1 : ℤ) := by exact_mod_cast hj
    simp [coeffFn, show j ≤ 0 by omega]
  · ext m
    rw [laurentDeriv_coeff, HahnSeries.coeff_ofSuppBddBelow]
    by_cases hm : m < 0
    · simp only [coeffFn, show m + 1 ≤ 0 by omega, ↓reduceIte, mul_zero]
      exact (HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr hm).trans_le hg)).symm
    · have hne : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast (by omega : (0 : ℤ) < m + 1).ne'
      simp only [coeffFn, show ¬ m + 1 ≤ 0 by omega, ↓reduceIte, Int.cast_add, Int.cast_one,
        add_sub_cancel_right]
      field_simp [hne]

/-- For any `g : LogLaurent` with `-1 ≤ logOrder g`, there exists `f : LogLaurent` with
`0 ≤ logOrder f` and `logDeriv f = g`. -/
theorem exists_logDeriv_eq_of_neg_one_le {g : LogLaurent}
    (hg : ((-1 : ℤ) : WithTop ℤ) ≤ logOrder g) :
    ∃ f : LogLaurent, ((0 : ℤ) : WithTop ℤ) ≤ logOrder f ∧ logDeriv f = g := by
  have hmono : ∀ (k : ℕ) (a : LaurentSeries ℂ), ((-1 : ℤ) : WithTop ℤ) ≤ a.orderTop →
      ∃ f : LogLaurent, ((0 : ℤ) : WithTop ℤ) ≤ logOrder f ∧
        logDeriv f = Polynomial.monomial k a := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro a ha
      let c : ℂ := a.coeff (-1)
      have ha₀ : (0 : WithTop ℤ) ≤ (a - HahnSeries.single (-1 : ℤ) c).orderTop := by
        rw [HahnSeries.le_orderTop_iff_forall]; intro j hj
        have hj0 : j < 0 := by exact_mod_cast hj
        rw [HahnSeries.coeff_sub]
        rcases lt_or_eq_of_le (show j ≤ -1 by omega) with hlt | rfl
        · rw [HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hlt).trans_le ha),
            HahnSeries.coeff_single_of_ne hlt.ne, sub_zero]
        · rw [HahnSeries.coeff_single_same, sub_self]
      obtain ⟨b₀, hb₀_ord, hb₀_deriv⟩ := exists_laurentDeriv_eq_of_nonneg ha₀
      let f₁ : LogLaurent := Polynomial.monomial k b₀ +
        Polynomial.monomial (k + 1) (HahnSeries.C (c / ((k + 1 : ℕ) : ℂ)))
      have hf₁_ord : ((0 : ℤ) : WithTop ℤ) ≤ logOrder f₁ :=
        le_trans (le_min
          (by rw [logOrder_monomial]; exact le_trans (by decide : (0 : WithTop ℤ) ≤ 1) hb₀_ord)
          (by rw [logOrder_monomial, HahnSeries.C_apply]; exact HahnSeries.orderTop_single_le))
          (logOrder_add_ge _ _)
      have hderiv_C : logDeriv (Polynomial.monomial (k + 1)
          (HahnSeries.C (c / ((k + 1 : ℕ) : ℂ)))) =
          Polynomial.monomial k (HahnSeries.single (-1 : ℤ) c) := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, logDeriv_mul, logDeriv_C, logDeriv_pow,
          logDeriv_X, (laurentDeriv_eq_zero_iff _).mpr ⟨_, rfl⟩, Polynomial.C_0, mul_zero,
          add_zero, Nat.add_sub_cancel]
        have hk0 : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        ext m
        rw [nsmul_eq_mul, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul,
          Polynomial.coeff_C_mul, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow,
          Polynomial.coeff_monomial, Finsupp.single_apply]
        by_cases hm : k = m
        · subst hm; simp only [↓reduceIte, one_mul, HahnSeries.C_apply]
          rw [← HahnSeries.single_zero_natCast, HahnSeries.single_mul_single, zero_add, mul_one,
            HahnSeries.single_mul_single, zero_add, div_mul_cancel₀ c hk0]
        · simp [hm, Ne.symm hm]
      cases k with
      | zero =>
        refine ⟨f₁, hf₁_ord, ?_⟩
        dsimp only [f₁]
        rw [map_add, Polynomial.monomial_zero_left, logDeriv_C, hb₀_deriv, hderiv_C,
          Polynomial.monomial_zero_left, ← map_add, sub_add_cancel, Polynomial.monomial_zero_left]
      | succ k' =>
        let r_rem : LaurentSeries ℂ :=
          -((k' + 1 : ℕ) : ℂ) • (HahnSeries.single (-1 : ℤ) (1 : ℂ) * b₀)
        have hr_rem : ((-1 : ℤ) : WithTop ℤ) ≤ r_rem.orderTop := by
          have hr_zero :
              (0 : WithTop ℤ) ≤ (HahnSeries.single (-1 : ℤ) (1 : ℂ) * b₀).orderTop := by
            rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_single one_ne_zero]
            have h1 : (0 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) + (1 : WithTop ℤ) := rfl
            rw [h1]; exact add_le_add_right hb₀_ord _
          rw [HahnSeries.le_orderTop_iff_forall]; intro j hj
          have hcoeff : r_rem.coeff j =
              -(((k' + 1 : ℕ) : ℂ) * (HahnSeries.single (-1 : ℤ) (1 : ℂ) * b₀).coeff j) := by
            simp [r_rem]
          rw [hcoeff, HahnSeries.coeff_eq_zero_of_lt_orderTop
            (hj.trans_le (le_trans (by decide : ((-1 : ℤ) : WithTop ℤ) ≤ 0) hr_zero)),
            mul_zero, neg_zero]
        obtain ⟨f₂, hf₂_ord, hf₂_deriv⟩ := ih k' (Nat.lt_succ_self k') r_rem hr_rem
        refine ⟨f₁ + f₂, le_trans (le_min hf₁_ord hf₂_ord) (logOrder_add_ge _ _), ?_⟩
        rw [map_add, hf₂_deriv]
        have hf₁_deriv : logDeriv f₁ = Polynomial.monomial (k' + 1) a -
            Polynomial.monomial k' r_rem := by
          simp only [f₁, map_add, hderiv_C]
          refine AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_)
          rw [Polynomial.coeff_add, Polynomial.coeff_sub, logDeriv_coeff]
          simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
          by_cases hm1 : k' + 1 = m
          · subst hm1
            simp only [↓reduceIte, show k' + 1 ≠ k' + 1 + 1 by omega, show k' ≠ k' + 1 by omega,
              mul_zero, smul_zero, add_zero, hb₀_deriv, sub_zero]
            exact sub_add_cancel a (HahnSeries.single (-1 : ℤ) c)
          · by_cases hm0 : k' = m
            · subst hm0
              simp only [show k' + 1 ≠ k' by omega, ↓reduceIte, map_zero, zero_add, add_zero,
                zero_sub]
              dsimp only [r_rem]; rw [neg_smul, neg_neg]
            · simp [hm1, hm0]
        rw [hf₁_deriv, sub_add_cancel]
  have hsum : ∀ s : Finset ℕ, (∀ k ∈ s, ((-1 : ℤ) : WithTop ℤ) ≤ (g.coeff k).orderTop) →
      ∃ f : LogLaurent, ((0 : ℤ) : WithTop ℤ) ≤ logOrder f ∧
        logDeriv f = ∑ k ∈ s, Polynomial.monomial k (g.coeff k) := by
    intro s hs; induction s using Finset.induction with
    | empty => exact ⟨0, by simp, by simp⟩
    | insert k s hk ih =>
      obtain ⟨f₁, hf₁_ord, hf₁_eq⟩ := hmono k (g.coeff k) (hs k (Finset.mem_insert_self k s))
      obtain ⟨f₂, hf₂_ord, hf₂_eq⟩ := ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
      exact ⟨f₁ + f₂, le_trans (le_min hf₁_ord hf₂_ord) (logOrder_add_ge _ _),
        by rw [map_add, hf₁_eq, hf₂_eq, Finset.sum_insert hk]⟩
  obtain ⟨f, hf_ord, hf_eq⟩ := hsum g.support fun k _ ↦ le_logOrder_iff.mp hg k
  exact ⟨f, hf_ord, hf_eq.trans (by simpa [Polynomial.sum_def] using g.sum_monomial_eq)⟩

/-- Ring homomorphism embedding formal power series `ℂ⟦t⟧` into `LogLaurent`. -/
noncomputable def ofPowerSeriesLog : PowerSeries ℂ →+* LogLaurent :=
  Polynomial.C.comp (HahnSeries.ofPowerSeries ℤ ℂ)

/-- Definitional formula for `ofPowerSeriesLog`. -/
theorem ofPowerSeriesLog_def :
    ofPowerSeriesLog = Polynomial.C.comp (HahnSeries.ofPowerSeries ℤ ℂ) := by rfl

/-- Evaluation of `ofPowerSeriesLog` on a formal power series `f`. -/
theorem ofPowerSeriesLog_apply (f : PowerSeries ℂ) :
    ofPowerSeriesLog f = Polynomial.C (HahnSeries.ofPowerSeries ℤ ℂ f) := by rfl

/-- `logDeriv` intertwines `ofPowerSeriesLog` with `PowerSeries.derivative`. -/
theorem logDeriv_ofPowerSeriesLog (f : PowerSeries ℂ) :
    logDeriv (ofPowerSeriesLog f) = ofPowerSeriesLog (PowerSeries.derivative f) := by
  simp only [ofPowerSeriesLog, RingHom.coe_comp, Function.comp_apply, logDeriv_C]; congr 1
  change laurentDeriv (f : LaurentSeries ℂ) =
    ((PowerSeries.derivative f : PowerSeries ℂ) : LaurentSeries ℂ)
  rw [PowerSeries.coe_derivative, laurentDeriv, TauCeti.laurentSeriesDerivation_apply]

/-- `logOrder` of `ofPowerSeriesLog f` equals `f.order` mapped to `WithTop ℤ`. -/
theorem logOrder_ofPowerSeriesLog (f : PowerSeries ℂ) :
    logOrder (ofPowerSeriesLog f) = f.order.map ((↑) : ℕ → ℤ) := by
  simp [ofPowerSeriesLog, PowerSeries.orderTop_coe]

/-- Every power series image in `LogLaurent` has nonnegative `logOrder`. -/
theorem zero_le_logOrder_ofPowerSeriesLog (f : PowerSeries ℂ) :
    (0 : WithTop ℤ) ≤ logOrder (ofPowerSeriesLog f) := by
  rw [logOrder_ofPowerSeriesLog]; cases f.order with | top => simp | coe n => simp

/-! ### Coordinate change at `∞` (`inftyDeriv`) and Wronskian transformation -/

/-- The derivation `-t² logDeriv` representing `d/dz` in the local coordinate `t = 1/z` at `∞`. -/
noncomputable def inftyDeriv :
    @Derivation ℂ LogLaurent LogLaurent _ _ _ _ _ Algebra.toModule :=
  -(Polynomial.C (HahnSeries.single (2 : ℤ) (1 : ℂ))) • logDeriv

/-- Definitional formula for `inftyDeriv`. -/
theorem inftyDeriv_def :
    inftyDeriv = -(Polynomial.C (HahnSeries.single (2 : ℤ) (1 : ℂ))) • logDeriv := by rfl

/-- Evaluation formula for `inftyDeriv P` in terms of `logDeriv P`. -/
theorem inftyDeriv_apply (P : LogLaurent) :
    inftyDeriv P = -(Polynomial.C (HahnSeries.single (2 : ℤ) (1 : ℂ))) * logDeriv P := by rfl

/-- `inftyDeriv` obeys the Leibniz product rule. -/
theorem inftyDeriv_mul (P Q : LogLaurent) :
    inftyDeriv (P * Q) = P * inftyDeriv Q + Q * inftyDeriv P := by
  simp only [inftyDeriv_apply, logDeriv_mul]; ring

/-- `inftyDeriv` acts on `Polynomial.C f` by `-t² * laurentDeriv f`. -/
@[simp] theorem inftyDeriv_C (f : LaurentSeries ℂ) :
    inftyDeriv (Polynomial.C f) =
      -Polynomial.C (HahnSeries.single (2 : ℤ) (1 : ℂ) * laurentDeriv f) := by
  rw [inftyDeriv_apply, logDeriv_C, neg_mul, Polynomial.C_mul]

/-- `inftyDeriv` sends `X` (`\log(1/z) = -\log z`) to `-t` (`-1/z`). -/
@[simp] theorem inftyDeriv_X :
    inftyDeriv (Polynomial.X : LogLaurent) =
      -Polynomial.C (HahnSeries.single (1 : ℤ) (1 : ℂ)) := by
  rw [inftyDeriv_apply, logDeriv_X, neg_mul, ← Polynomial.C_mul, HahnSeries.single_mul_single]
  simp

/-- `inftyDeriv` obeys the power rule. -/
theorem inftyDeriv_pow (P : LogLaurent) (n : ℕ) :
    inftyDeriv (P ^ n) = n • (P ^ (n - 1) * inftyDeriv P) := by
  induction n with
  | zero =>
    simp only [zero_smul]
    rw [pow_zero, ← Polynomial.C_1, inftyDeriv_C, laurentDeriv.map_one_eq_zero, mul_zero,
      Polynomial.C_0, neg_zero]
  | succ n ih =>
    rw [pow_succ, inftyDeriv_mul, ih, Nat.add_sub_cancel]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ, add_smul, one_smul]; ring

/-- `inftyDeriv` vanishes on complex scalars `algebraMap ℂ LogLaurent c`. -/
theorem inftyDeriv_algebraMap (c : ℂ) : inftyDeriv (algebraMap ℂ LogLaurent c) = 0 := by
  rw [inftyDeriv_apply, logDeriv_algebraMap, mul_zero]

/-- `inftyDeriv` commutes with `ℂ`-scalar multiplication. -/
theorem inftyDeriv_smul (c : ℂ) (P : LogLaurent) :
    inftyDeriv (c • P) = c • inftyDeriv P := by
  rw [← algebraMap_mul_eq_smul_logLaurent, ← algebraMap_mul_eq_smul_logLaurent,
    inftyDeriv_mul, inftyDeriv_algebraMap, mul_zero, add_zero]

/-- The constants of `inftyDeriv` on `LogLaurent` are precisely the complex numbers `ℂ`. -/
theorem inftyDeriv_eq_zero_iff (P : LogLaurent) :
    inftyDeriv P = 0 ↔ ∃ c : ℂ, P = Polynomial.C (HahnSeries.C c) := by
  rw [← logDeriv_eq_zero_iff]
  constructor
  · intro h
    have hmul := congrArg (-(Polynomial.C (HahnSeries.single (-2 : ℤ) (1 : ℂ))) * ·) h
    rw [mul_zero, inftyDeriv_apply, ← mul_assoc, neg_mul_neg, ← Polynomial.C_mul,
      HahnSeries.single_mul_single, neg_add_cancel, mul_one, HahnSeries.single_zero_one,
      Polynomial.C_1, one_mul] at hmul
    exact hmul
  · intro h; rw [inftyDeriv_apply, h, mul_zero]

private noncomputable def smulDerivCoeff {k A : Type*} [CommSemiring k] [CommRing A] [Algebra k A]
    (D : Derivation k A A) (h : A) : ℕ → ℕ → A
  | 0, r => if r = 0 then 1 else 0
  | i + 1, r => h * D (smulDerivCoeff D h i r) +
      (if 0 < r then h * smulDerivCoeff D h i (r - 1) else 0)

private theorem smulDerivCoeff_gt {k A : Type*} [CommSemiring k] [CommRing A] [Algebra k A]
    (D : Derivation k A A) (h : A) : ∀ i r : ℕ, i < r → smulDerivCoeff D h i r = 0 := by
  intro i; induction i with
  | zero => intro r hr; simp [smulDerivCoeff, hr.ne']
  | succ i ih =>
    intro r hr
    simp only [smulDerivCoeff, show 0 < r by omega, ↓reduceIte]
    rw [ih r (by omega), ih (r - 1) (by omega), map_zero, mul_zero, add_zero]

private theorem smulDerivCoeff_diag {k A : Type*} [CommSemiring k] [CommRing A] [Algebra k A]
    (D : Derivation k A A) (h : A) : ∀ i : ℕ, smulDerivCoeff D h i i = h ^ i := by
  intro i; induction i with
  | zero => simp [smulDerivCoeff]
  | succ i ih =>
    simp only [smulDerivCoeff, Nat.succ_pos i, ↓reduceIte, Nat.add_sub_cancel]
    rw [smulDerivCoeff_gt D h i (i + 1) (Nat.lt_succ_self i), map_zero, mul_zero, zero_add, ih,
      pow_succ']

/-- General scaling law for the Wronskian of `h • D` over any commutative ring. -/
theorem wronskian_smul_derivation {k A : Type*} [CommSemiring k] [CommRing A] [Algebra k A]
    (D : Derivation k A A) (h : A) {μ : ℕ} (f : Fin μ → A) :
    (h • D).wronskian f = h ^ (μ * (μ - 1) / 2) * D.wronskian f := by
  have hiter : ∀ (i : ℕ) (u : A),
      ((h • D : Derivation k A A) : A → A)^[i] u =
        ∑ r ∈ Finset.range (i + 1), smulDerivCoeff D h i r * (D : A → A)^[r] u := by
    intro i u; induction i with
    | zero => simp [smulDerivCoeff]
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, smul_apply, smul_eq_mul, map_sum, Finset.mul_sum]
      simp_rw [D.leibniz, smul_eq_mul, mul_add]; rw [Finset.sum_add_distrib]
      have h1 : ∑ x ∈ Finset.range (i + 1),
            h * (smulDerivCoeff D h i x * D ((D : A → A)^[x] u)) =
          ∑ r ∈ Finset.range (i + 2),
            (if 0 < r then h * smulDerivCoeff D h i (r - 1) else 0) * (D : A → A)^[r] u := by
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [Nat.not_lt_zero, ↓reduceIte, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [ite_eq_left (Nat.succ_pos r), Nat.add_sub_cancel, Function.iterate_succ_apply',
          mul_assoc]
      have h2 : ∑ x ∈ Finset.range (i + 1),
            h * ((D : A → A)^[x] u * D (smulDerivCoeff D h i x)) =
          ∑ r ∈ Finset.range (i + 2), (h * D (smulDerivCoeff D h i r)) * (D : A → A)^[r] u := by
        rw [Finset.sum_range_succ (fun r ↦ (h * D (smulDerivCoeff D h i r)) * (D : A → A)^[r] u)
            (i + 1), smulDerivCoeff_gt D h i (i + 1) (Nat.lt_succ_self i), map_zero, mul_zero,
          zero_mul, add_zero]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← add_mul]; congr 1; simp only [smulDerivCoeff, add_comm]
  let L : Matrix (Fin μ) (Fin μ) A := Matrix.of fun i j ↦ smulDerivCoeff D h i.val j.val
  have hmat : (h • D).wronskianMatrix f = L * D.wronskianMatrix f := by
    ext i j
    rw [Derivation.wronskianMatrix_apply, hiter i.val (f j), Matrix.mul_apply]
    simp only [L, Matrix.of_apply, Derivation.wronskianMatrix_apply]
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ smulDerivCoeff D h i.val r * (D : A → A)^[r] (f j)) μ,
      ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt i.isLt))]
    intro r _ hri
    rw [smulDerivCoeff_gt D h i.val r (by simp only [Finset.mem_range] at hri; omega), zero_mul]
  rw [← (h • D).det_wronskianMatrix, ← D.det_wronskianMatrix, hmat, Matrix.det_mul,
    Matrix.det_of_isLowerTriangular L fun i j hij ↦ smulDerivCoeff_gt D h i.val j.val hij,
    Finset.prod_congr rfl fun i _ ↦ smulDerivCoeff_diag D h i.val,
    Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun i ↦ i) μ, Finset.sum_range_id]

/-- Wronskian transformation under `inftyDeriv = -t² logDeriv`. -/
theorem wronskian_inftyDeriv_eq {μ : ℕ} (f : Fin μ → LogLaurent) :
    inftyDeriv.wronskian f =
      Polynomial.C (HahnSeries.single (μ * (μ - 1) : ℤ) ((-1 : ℂ) ^ (μ * (μ - 1) / 2))) *
        logDeriv.wronskian f := by
  rw [inftyDeriv_def, wronskian_smul_derivation]; congr 1
  set k := μ * (μ - 1) / 2
  have hk2 : 2 * k = μ * (μ - 1) := Nat.mul_div_cancel' (Nat.even_mul_pred_self μ).two_dvd
  have hneg : (-1 : LogLaurent) ^ k = Polynomial.C (HahnSeries.C ((-1 : ℂ) ^ k)) := by
    rw [map_pow, map_neg, map_one, map_pow, map_neg, map_one]
  rw [neg_pow, hneg, ← Polynomial.C_pow, ← map_mul, HahnSeries.single_pow, one_pow, nsmul_eq_mul,
    HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]; congr 1
  have hexp : (k : ℤ) * 2 = (μ : ℤ) * ((μ : ℤ) - 1) := by
    rcases μ with _ | μ
    · simp [k]
    · have hcast : ((2 * k : ℕ) : ℤ) = (((μ + 1) * μ : ℕ) : ℤ) := congrArg Nat.cast hk2
      push_cast at hcast ⊢; linarith
  rw [hexp]

/-! ### Divided powers of `Polynomial.X` and `-Polynomial.X` -/

/-- Coefficient extraction for `Polynomial.C f * X ^ k` in `LogLaurent`. -/
theorem coeff_C_mul_X_pow (f : LaurentSeries ℂ) (k m : ℕ) :
    (Polynomial.C f * (Polynomial.X : LogLaurent) ^ k).coeff m = if k = m then f else 0 := by
  rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Finsupp.single_apply]

/-- Coefficient extraction for `Polynomial.C f * (-X) ^ k` in `LogLaurent`. -/
theorem coeff_C_mul_neg_X_pow (f : LaurentSeries ℂ) (k m : ℕ) :
    (Polynomial.C f * (-Polynomial.X : LogLaurent) ^ k).coeff m =
      if k = m then ((-1 : ℂ) ^ k) • f else 0 := by
  have hneg : (-Polynomial.X : LogLaurent) ^ k =
      ((-1 : ℂ) ^ k) • (Polynomial.X : LogLaurent) ^ k := by
    rw [neg_eq_neg_one_mul, mul_pow, ← algebraMap_mul_eq_smul_logLaurent, map_pow, map_neg,
      map_one]
  rw [hneg, mul_smul_comm, coeff_smul_logLaurent, coeff_C_mul_X_pow]
  split_ifs <;> simp

/-- `logOrder` of `Polynomial.C f * X ^ k` equals `f.orderTop`. -/
theorem logOrder_C_mul_X_pow (f : LaurentSeries ℂ) (k : ℕ) :
    logOrder (Polynomial.C f * (Polynomial.X : LogLaurent) ^ k) = f.orderTop := by
  rw [Polynomial.C_mul_X_pow_eq_monomial, logOrder_monomial]

/-- `logOrder` of `Polynomial.C f * (-X) ^ k` equals `f.orderTop`. -/
theorem logOrder_C_mul_neg_X_pow (f : LaurentSeries ℂ) (k : ℕ) :
    logOrder (Polynomial.C f * (-Polynomial.X : LogLaurent) ^ k) = f.orderTop := by
  have hneg : Polynomial.C f * (-Polynomial.X : LogLaurent) ^ k =
      ((-1 : ℂ) ^ k) • (Polynomial.C f * (Polynomial.X : LogLaurent) ^ k) := by
    rw [neg_eq_neg_one_mul, mul_pow, ← algebraMap_mul_eq_smul_logLaurent, map_pow, map_neg,
      map_one]; ring
  rw [hneg, logOrder_smul_of_ne_zero (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero)),
    logOrder_C_mul_X_pow]

/-- `logOrder` of `X ^ k` is `0`. -/
@[simp] theorem logOrder_X_pow (k : ℕ) : logOrder ((Polynomial.X : LogLaurent) ^ k) = 0 := by
  simpa using logOrder_C_mul_X_pow 1 k

/-- `logOrder` of `(-X) ^ k` is `0`. -/
theorem logOrder_neg_X_pow (k : ℕ) : logOrder ((-Polynomial.X : LogLaurent) ^ k) = 0 := by
  simpa using logOrder_C_mul_neg_X_pow 1 k

private theorem algebraMap_inv_factorial_mul_succ (k : ℕ) :
    algebraMap ℂ LogLaurent ((Nat.factorial (k + 1) : ℂ)⁻¹) * ((k + 1 : ℕ) : LogLaurent) =
      algebraMap ℂ LogLaurent ((Nat.factorial k : ℂ)⁻¹) := by
  have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [← map_natCast (algebraMap ℂ LogLaurent), ← map_mul]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul]; field_simp [hk1]

/-- Derivative of `(-X) ^ (k + 1)` under `logDeriv`. -/
theorem logDeriv_neg_X_pow_succ (k : ℕ) :
    logDeriv ((-Polynomial.X : LogLaurent) ^ (k + 1)) =
      -((k + 1 : ℕ) • (Polynomial.C (HahnSeries.single (-1 : ℤ) (1 : ℂ)) *
        (-Polynomial.X : LogLaurent) ^ k)) := by
  rw [logDeriv_pow, Nat.add_sub_cancel, map_neg, logDeriv_X, mul_neg, smul_neg, mul_comm]

/-- Divided-power identity for `logDeriv` on `(X ^ (k + 1)) / (k + 1)!`. -/
theorem logDeriv_inv_factorial_smul_X_pow_succ (k : ℕ) :
    logDeriv (((Nat.factorial (k + 1) : ℂ)⁻¹) • (Polynomial.X : LogLaurent) ^ (k + 1)) =
      Polynomial.C (HahnSeries.single (-1 : ℤ) (1 : ℂ)) *
        (((Nat.factorial k : ℂ)⁻¹) • (Polynomial.X : LogLaurent) ^ k) := by
  rw [logDeriv_smul, logDeriv_pow, Nat.add_sub_cancel, logDeriv_X, nsmul_eq_mul,
    ← algebraMap_mul_eq_smul_logLaurent, ← algebraMap_mul_eq_smul_logLaurent,
    ← mul_assoc, algebraMap_inv_factorial_mul_succ]
  ring

/-- Divided-power identity for `logDeriv` on `((-X) ^ (k + 1)) / (k + 1)!`, matching
`(d/dz)((-\log z)^{k+1}/(k+1)!) = -(1/z)((-\log z)^k / k!)` at `z = 0`. -/
theorem logDeriv_inv_factorial_smul_neg_X_pow_succ (k : ℕ) :
    logDeriv (((Nat.factorial (k + 1) : ℂ)⁻¹) • (-Polynomial.X : LogLaurent) ^ (k + 1)) =
      -Polynomial.C (HahnSeries.single (-1 : ℤ) (1 : ℂ)) *
        (((Nat.factorial k : ℂ)⁻¹) • (-Polynomial.X : LogLaurent) ^ k) := by
  rw [logDeriv_smul, logDeriv_neg_X_pow_succ, nsmul_eq_mul,
    ← algebraMap_mul_eq_smul_logLaurent, ← algebraMap_mul_eq_smul_logLaurent,
    mul_neg, ← mul_assoc, algebraMap_inv_factorial_mul_succ]
  ring

/-- Derivative of `X ^ (k + 1)` under `inftyDeriv`. -/
theorem inftyDeriv_X_pow_succ (k : ℕ) :
    inftyDeriv ((Polynomial.X : LogLaurent) ^ (k + 1)) =
      -((k + 1 : ℕ) • (Polynomial.C (HahnSeries.single (1 : ℤ) (1 : ℂ)) *
        (Polynomial.X : LogLaurent) ^ k)) := by
  rw [inftyDeriv_pow, Nat.add_sub_cancel, inftyDeriv_X, mul_neg, smul_neg, mul_comm]

/-- Divided-power identity for `inftyDeriv` on `(X ^ (k + 1)) / (k + 1)!`, matching
`(d/dz)((-\log z)^{k+1}/(k+1)!) = -(1/z)((-\log z)^k / k!)` in `t = 1/z`. -/
theorem inftyDeriv_inv_factorial_smul_X_pow_succ (k : ℕ) :
    inftyDeriv (((Nat.factorial (k + 1) : ℂ)⁻¹) • (Polynomial.X : LogLaurent) ^ (k + 1)) =
      -Polynomial.C (HahnSeries.single (1 : ℤ) (1 : ℂ)) *
        (((Nat.factorial k : ℂ)⁻¹) • (Polynomial.X : LogLaurent) ^ k) := by
  rw [inftyDeriv_smul, inftyDeriv_X_pow_succ, nsmul_eq_mul,
    ← algebraMap_mul_eq_smul_logLaurent, ← algebraMap_mul_eq_smul_logLaurent,
    mul_neg, ← mul_assoc, algebraMap_inv_factorial_mul_succ]
  ring

/-- Divided-power identity for `inftyDeriv` on `((-X) ^ (k + 1)) / (k + 1)!`. -/
theorem inftyDeriv_inv_factorial_smul_neg_X_pow_succ (k : ℕ) :
    inftyDeriv (((Nat.factorial (k + 1) : ℂ)⁻¹) • (-Polynomial.X : LogLaurent) ^ (k + 1)) =
      Polynomial.C (HahnSeries.single (1 : ℤ) (1 : ℂ)) *
        (((Nat.factorial k : ℂ)⁻¹) • (-Polynomial.X : LogLaurent) ^ k) := by
  rw [inftyDeriv_smul, inftyDeriv_pow, Nat.add_sub_cancel, map_neg, inftyDeriv_X, neg_neg,
    nsmul_eq_mul, ← algebraMap_mul_eq_smul_logLaurent, ← algebraMap_mul_eq_smul_logLaurent,
    ← mul_assoc, algebraMap_inv_factorial_mul_succ]
  ring

end Papers.arxiv_2109_10136
