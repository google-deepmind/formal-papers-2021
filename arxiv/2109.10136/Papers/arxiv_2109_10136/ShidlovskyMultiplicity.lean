module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stéphane Fischler, "Linear independence of
   odd zeta values using Siegel's lemma", arXiv:2109.10136 (v3), https://arxiv.org/abs/2109.10136,
   DOI: https://doi.org/10.1112/jlms.70535. Original paper copyright (c) 2026 Stéphane Fischler,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.FieldTheory.DifferentialGalois.System
public import Papers.arxiv_2109_10136.RatFuncResidue

import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Algebraic Multiplicity Estimate for Strictly Lower-Triangular Fuchsian Systems

This module proves the pure-algebraic multi-point, multi-solution multiplicity estimate
(Shidlovsky's lemma) under standard Lean axioms for strictly lower-triangular Fuchsian
differential systems `Y' = A Y` with simple poles over `ℂ(z)`, working in the formal
logarithmic-Laurent differential ring `LogLaurent = ℂ((t))[L]` simultaneously across arbitrary
finite evaluation sets `S_fin` and at `∞`.

## Main declarations

* `Papers.arxiv_2109_10136.wronskian_logDeriv_ne_zero`,
  `Papers.arxiv_2109_10136.wronskian_inftyDeriv_ne_zero`:
  non-vanishing of Wronskians in `LogLaurent` for `ℂ`-linearly independent tuples.
* `Papers.arxiv_2109_10136.exists_lowerUnitriangular_sol_log`,
  `Papers.arxiv_2109_10136.solution_eq_fundamental_mul_const`:
  existence of formal fundamental matrices in `GL_N(LogLaurent)` for strictly lower-triangular
  systems with simple poles and constant-vector parameterization of all `LogLaurent` solutions.
* `Papers.arxiv_2109_10136.diffRowVec`,
  `Papers.arxiv_2109_10136.exists_minimal_rowVec_relation`:
  iterated row-vector operator `v_{k+1} = v_k' + v_k A` over `RatFunc ℂ` and minimal scalar
  differential operator construction of order `1 ≤ μ ≤ N`.
* `Papers.arxiv_2109_10136.unipotent_fuchsian_multiplicity_estimate_multipoint`,
  `Papers.arxiv_2109_10136.unipotent_fuchsian_multiplicity_estimate_multipoint_le_N`,
  `Papers.arxiv_2109_10136.unipotent_fuchsian_multiplicity_estimate`:
  multi-point multi-solution multiplicity estimate (retaining the sharp `(μ - d_inf) * δ` factor
  at `∞`) and its `(N - d_inf) * δ` and single-point corollaries.

## Source correspondence

* `siegel_arxiv_v3.tex` (`arXiv:2109.10136v3`, Theorem 3 lines 588–594,
  Proposition 3 lines 1690–1735): Shidlovsky multiplicity estimate specialized to
  strictly lower-triangular Fuchsian systems with simple poles and multiple linearly independent
  formal solutions at finite points and at `∞`.

## Formalization notes

None.
-/

public section

open scoped Polynomial LaurentSeries PowerSeries Matrix

namespace Papers.arxiv_2109_10136

/-! ### Differential fraction field `Frac(ℂ((t))[L])` and Wronskian non-vanishing -/

/-- The fraction field `Frac(ℂ((t))[L]) = RatFunc (LaurentSeries ℂ)`. -/
abbrev FracLogLaurent := RatFunc (LaurentSeries ℂ)

private noncomputable def logDerivToFrac :
    @Derivation ℂ LogLaurent FracLogLaurent _ _ _ _ _ _ :=
  @Derivation.mk ℂ LogLaurent FracLogLaurent _ _ _ _ _ _
    (@LinearMap.mk ℂ ℂ _ _ (RingHom.id ℂ) LogLaurent FracLogLaurent _ _ Algebra.toModule _
      (@AddHom.mk LogLaurent FracLogLaurent _ _
        (fun P ↦ algebraMap LogLaurent FracLogLaurent (logDeriv P))
        (fun P Q ↦ by rw [map_add, map_add]))
      (fun c P ↦ by
        dsimp only [RingHom.id_apply]
        rw [@Algebra.smul_def ℂ LogLaurent _ _ _ c P, Algebra.smul_def,
          algebraMap_mul_eq_smul_logLaurent, logDeriv_smul, ← algebraMap_mul_eq_smul_logLaurent,
          map_mul, ← IsScalarTower.algebraMap_apply]))
    (by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← Polynomial.C_1, logDeriv_C, laurentDeriv.map_one_eq_zero, Polynomial.C_0, map_zero])
    (fun P Q ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [logDeriv_mul, map_add, map_mul, map_mul, Algebra.smul_def, Algebra.smul_def])

private noncomputable def fracLogDeriv : Derivation ℂ FracLogLaurent FracLogLaurent :=
  logDerivToFrac.extendOfIsLocalization (nonZeroDivisors LogLaurent)

private theorem fracLogDeriv_algebraMap (P : LogLaurent) :
    fracLogDeriv (algebraMap LogLaurent FracLogLaurent P) =
      algebraMap LogLaurent FracLogLaurent (logDeriv P) := by
  simp [fracLogDeriv, logDerivToFrac]

private theorem fracLogDeriv_eq_zero_iff (q : FracLogLaurent) (hq : fracLogDeriv q = 0) :
    ∃ c : ℂ, algebraMap ℂ FracLogLaurent c = q := by
  classical
  have hex : ∃ n : ℕ, ∃ p t : LogLaurent, t.Monic ∧ t.natDegree = n ∧
      q * algebraMap LogLaurent FracLogLaurent t = algebraMap LogLaurent FracLogLaurent p := by
    obtain ⟨⟨p, t⟩, hpt⟩ := IsLocalization.surj (nonZeroDivisors LogLaurent) q
    have hlc : (t : LogLaurent).leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (nonZeroDivisors.ne_zero t.2)
    let invC : LogLaurent := Polynomial.C (t : LogLaurent).leadingCoeff⁻¹
    refine ⟨(invC * (t : LogLaurent)).natDegree, invC * p, invC * (t : LogLaurent), ?_, rfl, ?_⟩
    · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ hlc]
    · rw [map_mul, map_mul, ← mul_assoc, mul_comm q, mul_assoc, hpt, mul_comm]
  set n := Nat.find hex
  obtain ⟨p, t, ht_monic, ht_deg, hpt⟩ := Nat.find_spec hex
  by_cases hn : n = 0
  · rw [Polynomial.eq_one_of_monic_natDegree_zero ht_monic (ht_deg.trans hn), map_one,
      mul_one] at hpt
    have hdp : logDeriv p = 0 := by
      apply RatFunc.algebraMap_injective (LaurentSeries ℂ)
      rw [map_zero, ← fracLogDeriv_algebraMap, ← hpt, hq]
    obtain ⟨c, rfl⟩ := (logDeriv_eq_zero_iff p).mp hdp
    refine ⟨c, ?_⟩
    rw [IsScalarTower.algebraMap_apply ℂ LogLaurent FracLogLaurent, hpt, algebraMap_logLaurent_eq]
  · exfalso
    have hpos : 0 < t.natDegree := ht_deg ▸ Nat.pos_of_ne_zero hn
    have hdt0 : logDeriv t ≠ 0 := fun h0 ↦ by
      obtain ⟨c, rfl⟩ := (logDeriv_eq_zero_iff t).mp h0; simp at hpos
    have hdiff := congrArg fracLogDeriv hpt
    rw [fracLogDeriv.leibniz, hq, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      fracLogDeriv_algebraMap, fracLogDeriv_algebraMap] at hdiff
    have hlc : (logDeriv t).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hdt0
    let invC : LogLaurent := Polynomial.C (logDeriv t).leadingCoeff⁻¹
    have hmon' : (invC * logDeriv t).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ hlc]
    have hdeg' : (invC * logDeriv t).natDegree < Nat.find hex := by
      rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc), ← ht_deg]
      exact natDegree_logDeriv_lt_of_monic ht_monic hpos
    refine Nat.find_min hex hdeg' ⟨invC * logDeriv p, invC * logDeriv t, hmon', rfl, ?_⟩
    rw [map_mul, map_mul, ← mul_assoc, mul_comm q, mul_assoc, hdiff, mul_comm]

private theorem module_smul_eq_smul (c : ℂ) (P : LogLaurent) :
    @HSMul.hSMul ℂ LogLaurent LogLaurent
      (@instHSMul ℂ LogLaurent (inferInstance : Module ℂ LogLaurent).toSMul) c P = c • P := by
  ext k n
  rw [coeff_smul_logLaurent, AddMonoidAlgebra.coeff_smul_apply]

private theorem sum_module_smul_eq_sum_smul {ι : Type*} (s : Finset ι) (g : ι → ℂ)
    (f : ι → LogLaurent) :
    ∑ i ∈ s, @HSMul.hSMul ℂ LogLaurent LogLaurent
      (@instHSMul ℂ LogLaurent (inferInstance : Module ℂ LogLaurent).toSMul) (g i) (f i) =
    ∑ i ∈ s, g i • f i :=
  Finset.sum_congr rfl fun i _ ↦ module_smul_eq_smul (g i) (f i)

private theorem linearIndependent_algebraMap_frac {ι : Type*} {f : ι → LogLaurent}
    (hf : LinearIndependent ℂ f) :
    LinearIndependent ℂ (fun i ↦ algebraMap LogLaurent FracLogLaurent (f i)) := by
  rw [linearIndependent_iff'] at hf ⊢; intro s g hg i hi
  refine hf s g ?_ i hi
  apply RatFunc.algebraMap_injective (LaurentSeries ℂ)
  rw [map_zero, map_sum, ← hg]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ LogLaurent FracLogLaurent, ← map_mul,
    algebraMap_mul_eq_smul_logLaurent, module_smul_eq_smul]

/-- If `f : Fin μ → LogLaurent` is `ℂ`-linearly independent, `logDeriv.wronskian f ≠ 0`. -/
theorem wronskian_logDeriv_ne_zero {μ : ℕ} {f : Fin μ → LogLaurent}
    (hf : LinearIndependent ℂ f) : logDeriv.wronskian f ≠ 0 := by
  intro h0
  have hiter (k : ℕ) (P : LogLaurent) :
      (fracLogDeriv : FracLogLaurent → FracLogLaurent)^[k]
          (algebraMap LogLaurent FracLogLaurent P) =
        algebraMap LogLaurent FracLogLaurent ((logDeriv : LogLaurent → LogLaurent)^[k] P) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, fracLogDeriv_algebraMap, Function.iterate_succ_apply']
  have hw : fracLogDeriv.wronskian (fun j ↦ algebraMap LogLaurent FracLogLaurent (f j)) = 0 := by
    rw [fracLogDeriv.wronskian_def]
    have hmat : (Matrix.of fun i j : Fin μ ↦
          (fracLogDeriv : FracLogLaurent → FracLogLaurent)^[i.val]
            (algebraMap LogLaurent FracLogLaurent (f j))) =
        (algebraMap LogLaurent FracLogLaurent).mapMatrix (logDeriv.wronskianMatrix f) := by
      ext i j; simp [hiter, Derivation.wronskianMatrix_apply]
    rw [hmat, ← RingHom.map_det, logDeriv.det_wronskianMatrix, h0, map_zero]
  exact fracLogDeriv.wronskian_ne_zero_of_linearIndependent fracLogDeriv_eq_zero_iff
    (linearIndependent_algebraMap_frac hf) hw

/-- If `f : Fin μ → LogLaurent` is `ℂ`-linearly independent, `inftyDeriv.wronskian f ≠ 0`. -/
theorem wronskian_inftyDeriv_ne_zero {μ : ℕ} {f : Fin μ → LogLaurent}
    (hf : LinearIndependent ℂ f) : inftyDeriv.wronskian f ≠ 0 := by
  rw [wronskian_inftyDeriv_eq]
  refine mul_ne_zero (fun h0 ↦ ?_) (wronskian_logDeriv_ne_zero hf)
  have h1 := congrArg (fun f : LaurentSeries ℂ ↦ f.coeff (μ * (μ - 1) : ℤ))
    (Polynomial.C_injective (h0.trans Polynomial.C_0.symm))
  simp at h1

/-! ### Formal fundamental matrices and solution-space parameterization -/

/-- Strictly lower-triangular Laurent systems with poles of order at most `1` admit a lower
unitriangular fundamental matrix `Z ∈ GL_N(LogLaurent)` with nonnegative `logOrder` entries,
which consists of pure Laurent power series whenever `B` has nonnegative Laurent order. -/
theorem exists_lowerUnitriangular_sol_log {N : ℕ}
    (B : Matrix (Fin N) (Fin N) (LaurentSeries ℂ))
    (htri : ∀ i j : Fin N, i ≤ j → B i j = 0)
    (hord : ∀ i j : Fin N, ((-1 : ℤ) : WithTop ℤ) ≤ (B i j).orderTop) :
    ∃ Z : Matrix.GeneralLinearGroup (Fin N) LogLaurent,
      (∀ i j : Fin N, logDeriv ((Z : Matrix (Fin N) (Fin N) LogLaurent) i j) =
        ∑ k : Fin N, Polynomial.C (B i k) * (Z : Matrix (Fin N) (Fin N) LogLaurent) k j) ∧
      (∀ i j : Fin N, ((0 : ℤ) : WithTop ℤ) ≤
        logOrder ((Z : Matrix (Fin N) (Fin N) LogLaurent) i j)) ∧
      ((∀ i j : Fin N, (0 : WithTop ℤ) ≤ (B i j).orderTop) →
        ∀ i j : Fin N, ∃ g : LaurentSeries ℂ,
          (Z : Matrix (Fin N) (Fin N) LogLaurent) i j = Polynomial.C g ∧
          (0 : WithTop ℤ) ≤ g.orderTop) := by
  have hcol : ∀ (j : Fin N) (m : ℕ), m ≤ N →
      ∃ y : Fin N → LogLaurent,
        (∀ i : Fin N, i.val < m → logDeriv (y i) = ∑ r : Fin N, Polynomial.C (B i r) * y r) ∧
        (∀ i : Fin N, ((0 : ℤ) : WithTop ℤ) ≤ logOrder (y i)) ∧
        (∀ i : Fin N, i < j → y i = 0) ∧ y j = 1 ∧
        ((∀ a b : Fin N, (0 : WithTop ℤ) ≤ (B a b).orderTop) →
          ∀ i : Fin N, ∃ g : LaurentSeries ℂ,
            y i = Polynomial.C g ∧ (0 : WithTop ℤ) ≤ g.orderTop) := by
    intro j m; induction m with
    | zero =>
      intro _
      refine ⟨fun i ↦ if i = j then 1 else 0, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, fun i ↦ ?_,
        fun i hi ↦ ite_eq_right hi.ne, ite_eq_left rfl, fun _ i ↦ ?_⟩
      · dsimp only; split_ifs
        · change ((0 : ℤ) : WithTop ℤ) ≤ logOrder (Polynomial.C (1 : LaurentSeries ℂ))
          rw [logOrder_C, HahnSeries.orderTop_one, WithTop.coe_zero]
        · simp
      · dsimp only; split_ifs
        · exact ⟨1, Polynomial.C_1.symm, by simp⟩
        · exact ⟨0, Polynomial.C_0.symm, by simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨y, hy_sol, hy_ord, hy_lt, hy_diag, hy_reg⟩ := ih (Nat.le_of_succ_le hm)
      let i₀ : Fin N := ⟨m, hm⟩
      by_cases hij : i₀ ≤ j
      · refine ⟨y, fun i hi ↦ ?_, hy_ord, hy_lt, hy_diag, hy_reg⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
        · exact hy_sol i hlt
        · have hi0 : i = i₀ := Fin.ext heq; subst hi0
          have hlhs : logDeriv (y i₀) = 0 := by
            rcases lt_or_eq_of_le hij with hlt | rfl
            · rw [hy_lt i₀ hlt, map_zero]
            · rw [hy_diag, ← Polynomial.C_1, logDeriv_C, laurentDeriv.map_one_eq_zero,
                Polynomial.C_0]
          rw [hlhs, eq_comm]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          rcases lt_or_ge r i₀ with hr | hr
          · rw [hy_lt r (hr.trans_le hij), mul_zero]
          · rw [htri i₀ r hr, map_zero, zero_mul]
      · have hji : j < i₀ := lt_of_not_ge hij
        have hstep : ∃ f : LogLaurent, ((0 : ℤ) : WithTop ℤ) ≤ logOrder f ∧
            logDeriv f = ∑ r : Fin N, Polynomial.C (B i₀ r) * y r ∧
            ((∀ a b : Fin N, (0 : WithTop ℤ) ≤ (B a b).orderTop) →
              ∃ g : LaurentSeries ℂ, f = Polynomial.C g ∧ (0 : WithTop ℤ) ≤ g.orderTop) := by
          by_cases hreg : ∀ a b : Fin N, (0 : WithTop ℤ) ≤ (B a b).orderTop
          · choose yr hyr_eq hyr_ord using hy_reg hreg
            have hsum_ord : (0 : WithTop ℤ) ≤ (∑ r : Fin N, B i₀ r * yr r).orderTop :=
              le_orderTop_sum Finset.univ _ fun r _ ↦ by
                rw [HahnSeries.orderTop_mul]; simpa using add_le_add (hreg i₀ r) (hyr_ord r)
            obtain ⟨f₀, hf₀_ord, hf₀_eq⟩ := exists_laurentDeriv_eq_of_nonneg hsum_ord
            refine ⟨Polynomial.C f₀, ?_, ?_, fun _ ↦ ⟨f₀, rfl, le_trans (by decide) hf₀_ord⟩⟩
            · rw [logOrder_C, WithTop.coe_zero]; exact le_trans (by decide) hf₀_ord
            · rw [logDeriv_C, hf₀_eq, map_sum]
              exact Finset.sum_congr rfl fun r _ ↦ by rw [hyr_eq r, map_mul]
          · have hg : ((-1 : ℤ) : WithTop ℤ) ≤
                logOrder (∑ r : Fin N, Polynomial.C (B i₀ r) * y r) :=
              le_logOrder_sum Finset.univ _ fun r _ ↦ by
                have h1 := add_le_add (hord i₀ r) (hy_ord r)
                rw [← WithTop.coe_add, add_zero] at h1
                exact h1.trans
                  (by simpa [logOrder_C] using logOrder_mul_ge (Polynomial.C (B i₀ r)) (y r))
            obtain ⟨f, hf_ord, hf_eq⟩ := exists_logDeriv_eq_of_neg_one_le hg
            exact ⟨f, hf_ord, hf_eq, fun h ↦ (hreg h).elim⟩
        obtain ⟨f, hf_ord, hf_eq, hf_reg⟩ := hstep
        let y' : Fin N → LogLaurent := Function.update y i₀ f
        have hsum_eq (i : Fin N) (hi : i ≤ i₀) :
            ∑ r : Fin N, Polynomial.C (B i r) * y' r =
              ∑ r : Fin N, Polynomial.C (B i r) * y r :=
          Finset.sum_congr rfl fun r _ ↦ by
            by_cases hr : r = i₀
            · subst hr; rw [htri i i₀ hi, map_zero, zero_mul, zero_mul]
            · simp [y', hr]
        refine ⟨y', fun i hi ↦ ?_, fun i ↦ ?_, fun i hi ↦ ?_, by simp [y', hji.ne, hy_diag],
          fun hreg i ↦ ?_⟩
        · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
          · have hne : i ≠ i₀ := fun h ↦ hlt.ne (congrArg Fin.val h)
            rw [hsum_eq i (le_of_lt hlt), show y' i = y i by simp [y', hne]]
            exact hy_sol i hlt
          · have hi0 : i = i₀ := Fin.ext heq; subst hi0
            rw [hsum_eq i₀ le_rfl, show y' i₀ = f by simp [y']]; exact hf_eq
        · by_cases hi : i = i₀
          · subst hi; simpa [y'] using hf_ord
          · simpa [y', hi] using hy_ord i
        · simp [y', (hi.trans hji).ne, hy_lt i hi]
        · by_cases hi : i = i₀
          · subst hi; simpa [y'] using hf_reg hreg
          · simpa [y', hi] using hy_reg hreg i
  choose Y hY using fun j : Fin N ↦ hcol j N le_rfl
  let M : Matrix (Fin N) (Fin N) LogLaurent := Matrix.of fun i j ↦ Y j i
  have hdetM : M.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular M fun i j hij ↦ (hY j).2.2.1 i hij]
    exact Finset.prod_eq_one fun i _ ↦ (hY i).2.2.2.1
  have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (by rw [hdetM]; exact isUnit_one)
  exact ⟨hunit.unit, fun i j ↦ by simpa [M] using (hY j).1 i i.isLt,
    fun i j ↦ by simpa [M] using (hY j).2.1 i,
    fun hreg i j ↦ by simpa [M] using (hY j).2.2.2.2 hreg i⟩

/-- Every solution `y : Fin N → LogLaurent` of `D (y i) = ∑ k, B i k * y k` (for a derivation `D`
whose constants are `ℂ`) is of the form `y = Z * c` for a constant vector `c : Fin N → ℂ`. -/
theorem solution_eq_fundamental_mul_const {N : ℕ}
    {D : @Derivation ℂ LogLaurent LogLaurent _ _ _ _ _ Algebra.toModule}
    (hD_mul : ∀ P Q : LogLaurent, D (P * Q) = P * D Q + Q * D P)
    (hD_const : ∀ P : LogLaurent, D P = 0 → ∃ c : ℂ, P = Polynomial.C (HahnSeries.C c))
    {B : Matrix (Fin N) (Fin N) LogLaurent}
    {Z : Matrix.GeneralLinearGroup (Fin N) LogLaurent}
    (hZ : ∀ i j, D ((Z : Matrix (Fin N) (Fin N) LogLaurent) i j) =
      ∑ k, B i k * (Z : Matrix (Fin N) (Fin N) LogLaurent) k j)
    {y : Fin N → LogLaurent} (hy : ∀ i, D (y i) = ∑ k, B i k * y k) :
    ∃ c : Fin N → ℂ, ∀ i, y i = ∑ r, c r • (Z : Matrix (Fin N) (Fin N) LogLaurent) i r := by
  let ZM : Matrix (Fin N) (Fin N) LogLaurent := Z
  let Zinv : Matrix (Fin N) (Fin N) LogLaurent :=
    (Z⁻¹ : Matrix.GeneralLinearGroup (Fin N) LogLaurent)
  have hmul1 : ZM * Zinv = 1 := Units.mul_inv Z
  have hmul2 : Zinv * ZM = 1 := Units.inv_mul Z
  let v : Fin N → LogLaurent := Zinv *ᵥ y
  have hZMv_apply (i : Fin N) : ∑ r, ZM i r * v r = y i := by
    have h := congrFun (show ZM *ᵥ v = y by
      simp only [v, Matrix.mulVec_mulVec, hmul1, Matrix.one_mulVec]) i
    simpa [Matrix.mulVec, dotProduct] using h
  have hdv : ∀ r, D (v r) = 0 := by
    have hZdv : ∀ i, ∑ r, ZM i r * D (v r) = 0 := fun i ↦ by
      have h1 : D (y i) = D (∑ r, ZM i r * v r) := congrArg D (hZMv_apply i).symm
      rw [hy i, map_sum] at h1
      have hsum_d : ∑ r, D (ZM i r * v r) =
          (∑ r, ZM i r * D (v r)) + ∑ r, ∑ k, B i k * ZM k r * v r := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hD_mul, show D (ZM i r) = ∑ k, B i k * ZM k r from hZ i r, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum_d] at h1
      have h2 : ∑ r, ∑ k, B i k * ZM k r * v r = ∑ k, B i k * y k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← hZMv_apply k, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [h2] at h1
      have hsub := eq_sub_of_add_eq h1.symm
      simpa using hsub
    intro j
    have hsum : ∑ i, Zinv j i * (∑ r, ZM i r * D (v r)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hZdv i, mul_zero]
    have hcomm : ∑ i, Zinv j i * (∑ r, ZM i r * D (v r)) =
        ∑ r, (∑ i, Zinv j i * ZM i r) * D (v r) := by
      trans ∑ i, ∑ r, Zinv j i * (ZM i r * D (v r))
      · exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hcomm] at hsum
    have hmul' (r : Fin N) : ∑ i, Zinv j i * ZM i r = if j = r then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hmul2 j) r
    simpa [hmul'] using hsum
  choose c hc using fun r ↦ hD_const (v r) (hdv r)
  refine ⟨c, fun i ↦ ?_⟩
  rw [← hZMv_apply i]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hc r, mul_comm, ← algebraMap_logLaurent_eq, algebraMap_mul_eq_smul_logLaurent]

/-! ### Iterated row-vector operator and scalar differential operator of order `μ` -/

/-- Iterated row-vector operator `v₀ = P`, `v_{k+1} = v_k' + v_k A` over `RatFunc ℂ`. -/
noncomputable def diffRowVec {N : ℕ} (A : Matrix (Fin N) (Fin N) (RatFunc ℂ))
    (v₀ : Fin N → RatFunc ℂ) : ℕ → Fin N → RatFunc ℂ
  | 0 => v₀
  | k + 1 => fun j ↦ ratFuncDeriv (diffRowVec A v₀ k j) + ∑ i, diffRowVec A v₀ k i * A i j

/-- Base step `k = 0` for `diffRowVec`. -/
@[simp] theorem diffRowVec_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) (RatFunc ℂ))
    (v₀ : Fin N → RatFunc ℂ) : diffRowVec A v₀ 0 = v₀ := by rfl

/-- Step `k + 1` for `diffRowVec`. -/
@[simp] theorem diffRowVec_succ {N : ℕ} (A : Matrix (Fin N) (Fin N) (RatFunc ℂ))
    (v₀ : Fin N → RatFunc ℂ) (k : ℕ) (j : Fin N) :
    diffRowVec A v₀ (k + 1) j =
      ratFuncDeriv (diffRowVec A v₀ k j) + ∑ i, diffRowVec A v₀ k i * A i j := by rfl

private theorem iterate_diffRowVec_eval {N : ℕ} (A : Matrix (Fin N) (Fin N) (RatFunc ℂ))
    (v₀ : Fin N → RatFunc ℂ)
    {D : @Derivation ℂ LogLaurent LogLaurent _ _ _ _ _ Algebra.toModule}
    (φ : RatFunc ℂ →+* LaurentSeries ℂ)
    (hD_φ : ∀ r : RatFunc ℂ, D (Polynomial.C (φ r)) = Polynomial.C (φ (ratFuncDeriv r)))
    (hD_mul : ∀ P Q : LogLaurent, D (P * Q) = P * D Q + Q * D P)
    {y : Fin N → LogLaurent}
    (hy : ∀ i, D (y i) = ∑ j, Polynomial.C (φ (A i j)) * y j) :
    ∀ k : ℕ, (D : LogLaurent → LogLaurent)^[k] (∑ j, Polynomial.C (φ (v₀ j)) * y j) =
      ∑ j, Polynomial.C (φ (diffRowVec A v₀ k j)) * y j
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', iterate_diffRowVec_eval A v₀ φ hD_φ hD_mul hy k, map_sum]
    have hlhs : ∑ i, D (Polynomial.C (φ (diffRowVec A v₀ k i)) * y i) =
        (∑ j, Polynomial.C (φ (ratFuncDeriv (diffRowVec A v₀ k j))) * y j) +
          ∑ i, ∑ j, Polynomial.C (φ (diffRowVec A v₀ k i)) *
            (Polynomial.C (φ (A i j)) * y j) := by
      trans ∑ i, (Polynomial.C (φ (ratFuncDeriv (diffRowVec A v₀ k i))) * y i +
        ∑ j, Polynomial.C (φ (diffRowVec A v₀ k i)) * (Polynomial.C (φ (A i j)) * y j))
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hD_mul, hD_φ, hy i, Finset.mul_sum, add_comm]
        congr 1; ring
      · exact Finset.sum_add_distrib
    rw [hlhs, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j ↦ Polynomial.C (φ (diffRowVec A v₀ k i)) *
        (Polynomial.C (φ (A i j)) * y j)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [diffRowVec_succ, map_add, map_add, add_mul, map_sum, map_sum, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, map_mul, mul_assoc]

/-- Given a nonzero initial row vector `v₀ : Fin N → RatFunc ℂ`, there exists a minimal order
`1 ≤ μ ≤ N` such that `v₀, ..., v_{μ-1}` are `RatFunc ℂ`-linearly independent and `v_μ` is a
`RatFunc ℂ`-linear combination of `v₀, ..., v_{μ-1}`. -/
theorem exists_minimal_rowVec_relation {N : ℕ} (A : Matrix (Fin N) (Fin N) (RatFunc ℂ))
    (v₀ : Fin N → RatFunc ℂ) (hv₀ : v₀ ≠ 0) :
    ∃ μ : ℕ, 0 < μ ∧ μ ≤ N ∧
      LinearIndependent (RatFunc ℂ) (fun k : Fin μ ↦ diffRowVec A v₀ k.val) ∧
      ∃ a : Fin μ → RatFunc ℂ,
        diffRowVec A v₀ μ = ∑ k : Fin μ, a k • diffRowVec A v₀ k.val := by
  classical
  have hex : ∃ m : ℕ,
      ¬ LinearIndependent (RatFunc ℂ) (fun k : Fin (m + 1) ↦ diffRowVec A v₀ k.val) := by
    refine ⟨N, fun hli ↦ ?_⟩
    have hle := hli.fintype_card_le_finrank
    simp at hle
  set m := Nat.find hex
  have hm_dep :
      ¬ LinearIndependent (RatFunc ℂ) (fun k : Fin (m + 1) ↦ diffRowVec A v₀ k.val) :=
    Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0] at hm_dep
    refine hm_dep (Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_)
    have h0' : g 0 • v₀ = 0 := by simpa [diffRowVec] using hg
    rw [Fin.eq_zero i]; exact (smul_eq_zero.mp h0').resolve_right hv₀
  have hm_le : m ≤ N := by
    by_contra hgt
    have hlt : N < m := lt_of_not_ge hgt
    exact Nat.find_min hex hlt (fun hli ↦ by
      have hle := hli.fintype_card_le_finrank; simp at hle)
  have hm_ind : LinearIndependent (RatFunc ℂ) (fun k : Fin m ↦ diffRowVec A v₀ k.val) := by
    obtain ⟨m', hm'_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    have hlt : m' < m := by omega
    have hnot := Nat.find_min hex hlt
    push Not at hnot
    exact hm'_eq ▸ hnot
  have hmem : diffRowVec A v₀ m ∈ Submodule.span (RatFunc ℂ)
      (Set.range fun k : Fin m ↦ diffRowVec A v₀ k.val) := by
    by_contra hnot
    refine hm_dep (Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_)
    have hlast : g (Fin.last m) = 0 := by
      by_contra hne
      rw [Fin.sum_univ_castSucc] at hg
      have hsub : diffRowVec A v₀ m =
          ∑ k : Fin m, (-(g (Fin.last m))⁻¹ * g k.castSucc) • diffRowVec A v₀ k.val := by
        have h1 : g (Fin.last m) • diffRowVec A v₀ m =
            -(∑ k : Fin m, g k.castSucc • diffRowVec A v₀ k.val) :=
          eq_neg_of_add_eq_zero_right hg
        rw [← inv_smul_smul₀ hne (diffRowVec A v₀ m), h1, smul_neg, Finset.smul_sum,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ext j; simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hsub] at hnot
      exact hnot (Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
    rw [Fin.sum_univ_castSucc, hlast, zero_smul, add_zero] at hg
    have hg' := Fintype.linearIndependent_iff.mp hm_ind (fun k : Fin m ↦ g k.castSucc) hg
    intro i; refine Fin.lastCases hlast (fun k ↦ hg' k) i
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨a, ha⟩ := hmem
  exact ⟨m, hm_pos, hm_le, hm_ind, a, ha.symm⟩

/-- Basis extension inside `Fin μ → ℂ` for a `ℂ`-linearly independent tuple of length `d₀`. -/
private theorem extend_linearIndependent_pi {d₀ μ : ℕ}
    {u : Fin d₀ → Fin μ → ℂ} (hu : LinearIndependent ℂ u) :
    ∃ hd₀ : d₀ ≤ μ, ∃ w : Fin μ → Fin μ → ℂ,
      (∀ k : Fin d₀, w (Fin.castLE hd₀ k) = u k) ∧ LinearIndependent ℂ w := by
  classical
  have hd₀_le : d₀ ≤ μ := by
    have hcard := hu.fintype_card_le_finrank
    simpa using hcard
  let S₁ : Submodule ℂ (Fin μ → ℂ) := Submodule.span ℂ (Set.range u)
  obtain ⟨S₂, hS₂⟩ := S₁.exists_isCompl
  have hfin1 : Module.finrank ℂ S₁ = d₀ := by
    rw [finrank_span_eq_card hu, Fintype.card_fin]
  have hfin2 : μ - d₀ ≤ Module.finrank ℂ S₂ := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hS₂
    have htot : Module.finrank ℂ (Fin μ → ℂ) = μ := by simp
    omega
  let b₂ := Module.finBasis ℂ S₂
  let emb2 : Fin (μ - d₀) ↪ Fin (Module.finrank ℂ S₂) := Fin.castLEEmb hfin2
  let w : Fin μ → Fin μ → ℂ := fun j ↦
    if hj : j.val < d₀ then u ⟨j.val, hj⟩ else (b₂ (emb2 ⟨j.val - d₀, by omega⟩) : Fin μ → ℂ)
  let e : Fin d₀ ⊕ Fin (μ - d₀) ≃ Fin μ :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hd₀_le))
  have he_inl (k : Fin d₀) : w (e (Sum.inl k)) = u k := by
    have hval : (e (Sum.inl k)).val = k.val := by simp [e]
    simp only [w, hval, k.isLt, ↓reduceDIte]
  have he_inr (m : Fin (μ - d₀)) : w (e (Sum.inr m)) = (b₂ (emb2 m) : Fin μ → ℂ) := by
    have hval : (e (Sum.inr m)).val = d₀ + m.val := by simp [e]
    have hnot : ¬ (e (Sum.inr m)).val < d₀ := by omega
    simp only [w, hnot, ↓reduceDIte]
    have hidx : (⟨(e (Sum.inr m)).val - d₀, by omega⟩ : Fin (μ - d₀)) = m := by
      ext; simp [hval]
    rw [hidx]
  refine ⟨hd₀_le, w, fun k ↦ by simp [w, k.isLt], ?_⟩
  rw [Fintype.linearIndependent_iff]; intro g hg
  rw [← e.sum_comp, Fintype.sum_sum_type] at hg
  simp only [he_inl, he_inr] at hg
  have hmem1 : (∑ k : Fin d₀, g (e (Sum.inl k)) • u k) ∈ S₁ :=
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hmem2 : (∑ m : Fin (μ - d₀), g (e (Sum.inr m)) • (b₂ (emb2 m) : Fin μ → ℂ)) ∈ S₂ :=
    Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (b₂ (emb2 m)).2
  have hzero1 : ∑ k : Fin d₀, g (e (Sum.inl k)) • u k = 0 := by
    have hmem2' : (∑ k : Fin d₀, g (e (Sum.inl k)) • u k) ∈ S₂ := by
      rw [eq_neg_of_add_eq_zero_left hg]; exact S₂.neg_mem hmem2
    exact Submodule.disjoint_def.mp hS₂.disjoint _ hmem1 hmem2'
  rw [hzero1, zero_add] at hg
  have hzero2 : ∑ m : Fin (μ - d₀), g (e (Sum.inr m)) • b₂ (emb2 m) = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hg]
    exact Finset.sum_congr rfl fun m _ ↦ SetLike.val_smul S₂ _ _
  have hgk := Fintype.linearIndependent_iff.mp hu (fun k ↦ g (e (Sum.inl k))) hzero1
  have hgm := Fintype.linearIndependent_iff.mp
    (b₂.linearIndependent.comp emb2 emb2.injective) (fun m ↦ g (e (Sum.inr m))) hzero2
  intro j
  obtain ⟨x, rfl⟩ := e.surjective j
  rcases x with k | m
  · exact hgk k
  · exact hgm m

private theorem coe_sum_smul_submodule {ι : Type*} (W : Submodule ℂ LogLaurent)
    (s : Finset ι) (g : ι → ℂ) (x : ι → W) :
    ((∑ i ∈ s, g i • x i : W) : LogLaurent) = ∑ i ∈ s, g i • (x i : LogLaurent) := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add, ih]
    exact congrArg (· + _) (module_smul_eq_smul (g a) (x a))

/-- The `ℂ`-span of local fundamental remainder forms has dimension `μ`, is annihilated by the
minimal scalar differential operator of order `μ`, and extends any `ℂ`-linearly independent
tuple of size `d₀` inside the span to a `μ`-element `ℂ`-basis. -/
theorem exists_basis_from_rowVec {N μ : ℕ}
    {φ : RatFunc ℂ →+* LaurentSeries ℂ}
    {D : @Derivation ℂ LogLaurent LogLaurent _ _ _ _ _ Algebra.toModule}
    (hD_φ : ∀ r, D (Polynomial.C (φ r)) = Polynomial.C (φ (ratFuncDeriv r)))
    (hD_mul : ∀ P Q, D (P * Q) = P * D Q + Q * D P)
    (hD_alg : ∀ c : ℂ, D (algebraMap ℂ LogLaurent c) = 0)
    (hW_ne : ∀ {m : ℕ} {f : Fin m → LogLaurent}, LinearIndependent ℂ f → D.wronskian f ≠ 0)
    {A : Matrix (Fin N) (Fin N) (RatFunc ℂ)} {v₀ : Fin N → RatFunc ℂ}
    (hli : LinearIndependent (RatFunc ℂ) (fun k : Fin μ ↦ diffRowVec A v₀ k.val))
    {a : Fin μ → RatFunc ℂ}
    (hrel : diffRowVec A v₀ μ = ∑ k : Fin μ, a k • diffRowVec A v₀ k.val)
    {Z : Matrix.GeneralLinearGroup (Fin N) LogLaurent}
    (hZ : ∀ i j, D ((Z : Matrix (Fin N) (Fin N) LogLaurent) i j) =
      ∑ k, Polynomial.C (φ (A i k)) * (Z : Matrix (Fin N) (Fin N) LogLaurent) k j) :
    let F : Fin N → LogLaurent := fun r ↦
      ∑ i, Polynomial.C (φ (v₀ i)) * (Z : Matrix (Fin N) (Fin N) LogLaurent) i r
    (∀ c : Fin N → ℂ, (D : LogLaurent → LogLaurent)^[μ] (∑ r, c r • F r) =
      ∑ k : Fin μ, Polynomial.C (φ (a k)) *
        (D : LogLaurent → LogLaurent)^[k.val] (∑ r, c r • F r)) ∧
    (∀ {d₀ : ℕ} (v : Fin d₀ → LogLaurent),
      (∀ k : Fin d₀, v k ∈ Submodule.span ℂ (Set.range F)) →
      LinearIndependent ℂ v →
      ∃ hd₀ : d₀ ≤ μ, ∃ c : Fin μ → Fin N → ℂ,
        (∀ k : Fin d₀, ∑ r, c (Fin.castLE hd₀ k) r • F r = v k) ∧
        LinearIndependent ℂ (fun j : Fin μ ↦ ∑ r, c j r • F r)) := by
  classical
  intro F
  let ZM : Matrix (Fin N) (Fin N) LogLaurent := Z
  let Zinv : Matrix (Fin N) (Fin N) LogLaurent :=
    (Z⁻¹ : Matrix.GeneralLinearGroup (Fin N) LogLaurent)
  have hZM_inv : ZM * Zinv = 1 := Units.mul_inv Z
  have hD_smul (α : ℂ) (P : LogLaurent) : D (α • P) = α • D P := by
    rw [← algebraMap_mul_eq_smul_logLaurent, ← algebraMap_mul_eq_smul_logLaurent, hD_mul, hD_alg,
      mul_zero, add_zero]
  have hsol_lin (c : Fin N → ℂ) :
      ∀ i, D (∑ r, c r • ZM i r) =
        ∑ k, Polynomial.C (φ (A i k)) * (∑ r, c r • ZM k r) := fun i ↦ by
    rw [map_sum]
    trans ∑ r, ∑ k, algebraMap ℂ LogLaurent (c r) * (Polynomial.C (φ (A i k)) * ZM k r)
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hD_smul, ← algebraMap_mul_eq_smul_logLaurent,
        show D (ZM i r) = ∑ k, Polynomial.C (φ (A i k)) * ZM k r from hZ i r, Finset.mul_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← algebraMap_mul_eq_smul_logLaurent]; ring
  have hF_lin (c : Fin N → ℂ) :
      ∑ r, c r • F r = ∑ i, Polynomial.C (φ (v₀ i)) * (∑ r, c r • ZM i r) := by
    trans ∑ r, ∑ i, algebraMap ℂ LogLaurent (c r) * (Polynomial.C (φ (v₀ i)) * ZM i r)
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← algebraMap_mul_eq_smul_logLaurent]
      exact Finset.mul_sum Finset.univ (fun i ↦ Polynomial.C (φ (v₀ i)) * ZM i r) _
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← algebraMap_mul_eq_smul_logLaurent]; ring
  have hode (c : Fin N → ℂ) : (D : LogLaurent → LogLaurent)^[μ] (∑ r, c r • F r) =
      ∑ k : Fin μ, Polynomial.C (φ (a k)) *
        (D : LogLaurent → LogLaurent)^[k.val] (∑ r, c r • F r) := by
    have hrhs : ∑ k : Fin μ, Polynomial.C (φ (a k)) *
          (D : LogLaurent → LogLaurent)^[k.val] (∑ r, c r • F r) =
        ∑ k : Fin μ, ∑ j : Fin N, Polynomial.C (φ (a k)) *
          (Polynomial.C (φ (diffRowVec A v₀ k.val j)) * (∑ r, c r • ZM j r)) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [hF_lin c, iterate_diffRowVec_eval A v₀ φ hD_φ hD_mul (hsol_lin c) k.val,
          Finset.mul_sum]
    rw [hrhs, Finset.sum_comm]
    conv_lhs => rw [hF_lin c, iterate_diffRowVec_eval A v₀ φ hD_φ hD_mul (hsol_lin c) μ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrel_j := congrFun hrel j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hrel_j
    rw [hrel_j, map_sum, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, map_mul, mul_assoc]
  -- Let `W := span ℂ (range F)` and prove `Module.finrank ℂ W = μ`.
  let W : Submodule ℂ LogLaurent := Submodule.span ℂ (Set.range F)
  have hW_fin : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range F)
  let d := Module.finrank ℂ W
  have hd_ge : μ ≤ d := by
    by_contra hlt
    have hdl : d < μ := lt_of_not_ge hlt
    let b := Module.finBasis ℂ W
    have hW_eq : ∀ r : Fin N, ∃ β : Fin d → ℂ,
        F r = ∑ j : Fin d, β j • (b j : LogLaurent) := fun r ↦ by
      have hr : F r ∈ W := Submodule.subset_span (Set.mem_range_self r)
      refine ⟨fun j ↦ b.repr ⟨F r, hr⟩ j, ?_⟩
      have hrepr := congrArg (fun x : W ↦ (x : LogLaurent)) (b.sum_repr ⟨F r, hr⟩).symm
      exact hrepr.trans (coe_sum_smul_submodule W Finset.univ (fun j ↦ b.repr ⟨F r, hr⟩ j) b)
    choose β hβ using hW_eq
    let U : Matrix (Fin d) (Fin N) LogLaurent :=
      Matrix.of fun j r ↦ algebraMap ℂ LogLaurent (β r j)
    let M : Matrix (Fin μ) (Fin d) LogLaurent :=
      Matrix.of fun k j ↦ (D : LogLaurent → LogLaurent)^[k.val] (b j : LogLaurent)
    let V0 : Matrix (Fin μ) (Fin N) (RatFunc ℂ) := Matrix.of fun k j ↦ diffRowVec A v₀ k.val j
    let emb : RatFunc ℂ →+* LogLaurent := Polynomial.C.comp φ
    let V : Matrix (Fin μ) (Fin N) LogLaurent := V0.map emb
    have hVZM : V * ZM = M * U := by
      refine Matrix.ext fun k r ↦ ?_
      simp only [Matrix.mul_apply, V, V0, ZM, M, U, emb, Matrix.map_apply, Matrix.of_apply,
        RingHom.coe_comp, Function.comp_apply]
      rw [← iterate_diffRowVec_eval A v₀ φ hD_φ hD_mul (fun i ↦ hZ i r) k.val]
      change (D : LogLaurent → LogLaurent)^[k.val] (F r) = _
      rw [hβ r]
      have hD_lin : ∀ n : ℕ,
          (D : LogLaurent → LogLaurent)^[n] (∑ j : Fin d, β r j • (b j : LogLaurent)) =
            ∑ j : Fin d, (D : LogLaurent → LogLaurent)^[n] (b j : LogLaurent) *
              algebraMap ℂ LogLaurent (β r j) := by
        intro n; induction n with
        | zero =>
          simp only [Function.iterate_zero, id_eq]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [mul_comm, algebraMap_mul_eq_smul_logLaurent]
        | succ n ih =>
          rw [Function.iterate_succ_apply', ih, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hD_mul, hD_alg, mul_zero, zero_add, mul_comm, Function.iterate_succ_apply']
      exact hD_lin k.val
    let S_row : Submodule (RatFunc ℂ) (Fin N → RatFunc ℂ) :=
      Submodule.span (RatFunc ℂ) (Set.range fun k : Fin μ ↦ diffRowVec A v₀ k.val)
    obtain ⟨Q_comp, hQ_comp⟩ := S_row.exists_isCompl
    let b_row : Module.Basis (Fin μ) (RatFunc ℂ) S_row := Module.Basis.span hli
    let proj : (Fin N → RatFunc ℂ) →ₗ[RatFunc ℂ] (Fin μ → RatFunc ℂ) :=
      b_row.equivFun.toLinearMap.comp (S_row.projectionOnto Q_comp hQ_comp)
    let R0 : Matrix (Fin N) (Fin μ) (RatFunc ℂ) := Matrix.of fun j k ↦ proj (Pi.single j 1) k
    have hVR0 : V0 * R0 = 1 := by
      refine Matrix.ext fun k l ↦ ?_
      have hproj_k : proj (diffRowVec A v₀ k.val) = Pi.single k 1 := by
        have hmem : diffRowVec A v₀ k.val ∈ S_row :=
          Submodule.subset_span (Set.mem_range_self k)
        have h1 : S_row.projectionOnto Q_comp hQ_comp (diffRowVec A v₀ k.val) =
            ⟨diffRowVec A v₀ k.val, hmem⟩ :=
          Submodule.projectionOnto_apply_left hQ_comp ⟨diffRowVec A v₀ k.val, hmem⟩
        ext m
        simp only [proj, LinearMap.comp_apply, LinearEquiv.coe_coe, h1,
          Module.Basis.equivFun_apply]
        have hb_eq : (⟨diffRowVec A v₀ k.val, hmem⟩ : S_row) = b_row k :=
          (Module.Basis.span_apply hli k).symm
        rw [hb_eq, b_row.repr_self, Finsupp.single_apply, Pi.single_apply]
        by_cases hkm : k = m <;> simp [hkm, eq_comm]
      have hdecomp :
          diffRowVec A v₀ k.val = ∑ j : Fin N, diffRowVec A v₀ k.val j • Pi.single j 1 := by
        ext j; simp [Pi.single_apply]
      have hcalc := congrFun hproj_k l
      conv_lhs at hcalc => rw [hdecomp, map_sum]
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply] at hcalc
      simpa [Matrix.mul_apply, Matrix.one_apply, V0, R0, eq_comm] using hcalc
    let R_log : Matrix (Fin N) (Fin μ) LogLaurent := R0.map emb
    have hId : M * (U * Zinv * R_log) = (1 : Matrix (Fin μ) (Fin μ) LogLaurent) := by
      have hV_eq : V = M * (U * Zinv) := by
        rw [← Matrix.mul_assoc, ← hVZM, Matrix.mul_assoc, hZM_inv, Matrix.mul_one]
      have hVR : V * R_log = 1 := by
        simpa [V, R_log] using congrArg (RingHom.mapMatrix emb) hVR0
      rw [← hVR, hV_eq]; simp only [Matrix.mul_assoc]
    let Mf : Matrix (Fin μ) (Fin d) FracLogLaurent :=
      M.map (algebraMap LogLaurent FracLogLaurent)
    let Nf : Matrix (Fin d) (Fin μ) FracLogLaurent :=
      (U * Zinv * R_log).map (algebraMap LogLaurent FracLogLaurent)
    have hMN : Mf * Nf = 1 := by
      simpa [Mf, Nf] using congrArg (RingHom.mapMatrix (algebraMap LogLaurent FracLogLaurent)) hId
    have hsurj : Function.Surjective (Matrix.mulVecLin Mf) := fun y ↦
      ⟨Nf *ᵥ y, by simp [Matrix.mulVec_mulVec, hMN]⟩
    have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
    simp at hle; omega
  have hd_le : d ≤ μ := by
    by_contra hgt
    have hlt : μ + 1 ≤ d := Nat.succ_le_of_lt (lt_of_not_ge hgt)
    let b := Module.finBasis ℂ W
    let emb1 : Fin (μ + 1) ↪ Fin d := Fin.castLEEmb hlt
    let u : Fin (μ + 1) → LogLaurent := fun j ↦ (b (emb1 j) : LogLaurent)
    have hu_li : LinearIndependent ℂ u := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hgW : ∑ j : Fin (μ + 1), g j • b (emb1 j) = 0 := by
        apply Subtype.ext
        rw [coe_sum_smul_submodule W Finset.univ g (fun j ↦ b (emb1 j)), ZeroMemClass.coe_zero,
          ← sum_module_smul_eq_sum_smul]
        exact hg
      exact Fintype.linearIndependent_iff.mp
        (b.linearIndependent.comp emb1 emb1.injective) g hgW
    have hu_ode : ∀ j : Fin (μ + 1),
        (D : LogLaurent → LogLaurent)^[μ] (u j) =
          ∑ k : Fin μ, Polynomial.C (φ (a k)) *
            (D : LogLaurent → LogLaurent)^[k.val] (u j) := fun j ↦ by
      obtain ⟨cj, hcj⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (b (emb1 j)).2
      have huj : u j = ∑ r, cj r • F r :=
        hcj.symm.trans (sum_module_smul_eq_sum_smul Finset.univ cj F)
      rw [huj]; exact hode cj
    let WM : Matrix (Fin (μ + 1)) (Fin (μ + 1)) LogLaurent := D.wronskianMatrix u
    let WMf : Matrix (Fin (μ + 1)) (Fin (μ + 1)) FracLogLaurent :=
      (algebraMap LogLaurent FracLogLaurent).mapMatrix WM
    let w : Fin (μ + 1) → FracLogLaurent :=
      Fin.lastCases 1 (fun k ↦ -algebraMap LogLaurent FracLogLaurent (Polynomial.C (φ (a k))))
    have hw_mul : Matrix.vecMul w WMf = 0 := by
      ext j
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, Fin.sum_univ_castSucc, w,
        Fin.lastCases_last, Fin.lastCases_castSucc, WMf, WM, RingHom.mapMatrix_apply,
        Matrix.map_apply, Derivation.wronskianMatrix_apply, Fin.val_castSucc, Fin.val_last,
        one_mul, neg_mul]
      rw [hu_ode j, map_sum, Finset.sum_neg_distrib]
      have hsum_eq :
          ∑ k : Fin μ, algebraMap LogLaurent FracLogLaurent (Polynomial.C (φ (a k))) *
              algebraMap LogLaurent FracLogLaurent ((D : LogLaurent → LogLaurent)^[k.val] (u j)) =
            ∑ k : Fin μ, algebraMap LogLaurent FracLogLaurent
              (Polynomial.C (φ (a k)) * (D : LogLaurent → LogLaurent)^[k.val] (u j)) :=
        Finset.sum_congr rfl fun k _ ↦ (map_mul _ _ _).symm
      rw [hsum_eq, neg_add_cancel]
    have hdet_ne : WMf.det ≠ 0 := by
      rw [← RingHom.map_det]
      dsimp only [WM]; rw [D.det_wronskianMatrix]
      exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective (LaurentSeries ℂ))).mpr
        (hW_ne hu_li)
    have hinv : WMf * WMf⁻¹ = 1 := Matrix.mul_nonsing_inv WMf (isUnit_iff_ne_zero.mpr hdet_ne)
    have hw0 : w = 0 := by
      calc w = Matrix.vecMul w 1 := (Matrix.vecMul_one w).symm
        _ = Matrix.vecMul w (WMf * WMf⁻¹) := by rw [hinv]
        _ = Matrix.vecMul (Matrix.vecMul w WMf) WMf⁻¹ := (Matrix.vecMul_vecMul w WMf WMf⁻¹).symm
        _ = 0 := by rw [hw_mul, Matrix.zero_vecMul]
    exact one_ne_zero (show (1 : FracLogLaurent) = 0 by simpa [w] using congrFun hw0 (Fin.last μ))
  have hd_eq : Module.finrank ℂ W = μ := le_antisymm hd_le hd_ge
  refine ⟨hode, fun {d₀} v hvW hv_li ↦ ?_⟩
  let bW : Module.Basis (Fin μ) ℂ W := (Module.finBasis ℂ W).reindex (finCongr hd_eq)
  let u_pi : Fin d₀ → Fin μ → ℂ := fun k ↦ bW.equivFun ⟨v k, hvW k⟩
  have hu_pi_li : LinearIndependent ℂ u_pi := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    refine Fintype.linearIndependent_iff.mp hv_li g ?_
    have hW_zero : ∑ k : Fin d₀, g k • (⟨v k, hvW k⟩ : W) = 0 := by
      apply bW.equivFun.injective
      rw [map_zero, map_sum]
      exact (Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _).trans hg
    have hval := congrArg (fun x : W ↦ (x : LogLaurent)) hW_zero
    rw [coe_sum_smul_submodule W Finset.univ g (fun k ↦ ⟨v k, hvW k⟩),
      ZeroMemClass.coe_zero] at hval
    exact (sum_module_smul_eq_sum_smul Finset.univ g v).trans hval
  obtain ⟨hd₀_le, w_pi, hw_pi_first, hw_pi_li⟩ := extend_linearIndependent_pi hu_pi_li
  let wW : Fin μ → W := fun j ↦ bW.equivFun.symm (w_pi j)
  choose c hc₀ using fun j : Fin μ ↦ (Submodule.mem_span_range_iff_exists_fun ℂ).mp (wW j).2
  have hc : ∀ j : Fin μ, ∑ r, c j r • F r = (wW j : LogLaurent) := fun j ↦
    (sum_module_smul_eq_sum_smul Finset.univ (c j) F).symm.trans (hc₀ j)
  refine ⟨hd₀_le, c, fun k ↦ ?_, ?_⟩
  · refine (hc (Fin.castLE hd₀_le k)).trans ?_
    have hw_eq : wW (Fin.castLE hd₀_le k) = ⟨v k, hvW k⟩ := by
      simp only [wW, hw_pi_first k, u_pi, LinearEquiv.symm_apply_apply]
    exact congrArg Subtype.val hw_eq
  · rw [Fintype.linearIndependent_iff]; intro g hg
    rw [sum_module_smul_eq_sum_smul] at hg
    refine Fintype.linearIndependent_iff.mp hw_pi_li g ?_
    have hwW_zero : ∑ j : Fin μ, g j • wW j = 0 := by
      apply Subtype.ext
      rw [coe_sum_smul_submodule W Finset.univ g wW, ZeroMemClass.coe_zero, ← hg]
      exact Finset.sum_congr rfl fun j _ ↦ congrArg (g j • ·) (hc j).symm
    have hpi := congrArg bW.equivFun hwW_zero
    rw [map_zero, map_sum] at hpi
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hpi
    dsimp only [wW]
    rw [map_smul, LinearEquiv.apply_symm_apply]

/-! ### Multi-point, multi-solution Shidlovsky multiplicity estimate -/

/-- **Multi-point, multi-solution pure-algebraic multiplicity estimate for strictly
lower-triangular Fuchsian systems with simple poles**.

Given a strictly lower-triangular `N × N` system `Y' = A Y` over `ℂ(z)` with simple finite poles
contained in `S_sing` and `intDegree (A i j) ≤ -1` for nonzero `A i j` at `∞`, a nonzero polynomial
tuple `P` of degrees `≤ δ`, `d_fin σ` formal logarithmic-Laurent solutions at each `σ ∈ S_fin` with
`ℂ`-linearly independent remainders `R_fin σ j` of `logOrder ≥ m_fin σ j`, and `d_inf` formal
logarithmic-Laurent solutions at `∞` with `ℂ`-linearly independent remainders `R_inf j` of
`logOrder ≥ m_inf j`, there exists `1 ≤ μ ≤ N` with `d_inf ≤ μ` and `d_fin σ ≤ μ` (`σ ∈ S_fin`)
such that the total vanishing order is bounded above by
`(μ - d_inf) * δ + (N * (N - 1) / 2) * (S_sing ∪ S_fin).card`. -/
theorem unipotent_fuchsian_multiplicity_estimate_multipoint {N : ℕ}
    (A : Matrix (Fin N) (Fin N) (RatFunc ℂ))
    (htri : ∀ i j : Fin N, i ≤ j → A i j = 0)
    (S_sing : Finset ℂ)
    (hpoles_fin : ∀ i j : Fin N, ∀ σ ∉ S_sing, (A i j).denom.eval σ ≠ 0)
    (hsimple : ∀ i j : Fin N, ∀ σ ∈ S_sing,
      ((RatFunc.X - RatFunc.C σ) * A i j).denom.eval σ ≠ 0)
    (hpoles_inf : ∀ i j : Fin N, A i j ≠ 0 → (A i j).intDegree ≤ -1)
    (P : Fin N → ℂ[X]) (hP_ne : ∃ i : Fin N, P i ≠ 0)
    (δ : ℕ) (hdegP : ∀ i : Fin N, (P i).natDegree ≤ δ)
    (S_fin : Finset ℂ) (d_fin : ℂ → ℕ)
    (y_fin : ∀ σ : ℂ, Fin (d_fin σ) → Fin N → LogLaurent)
    (m_fin : ∀ σ : ℂ, Fin (d_fin σ) → ℤ)
    (hy_fin_sol : ∀ σ ∈ S_fin, ∀ (j : Fin (d_fin σ)) (i : Fin N),
      logDeriv (y_fin σ j i) =
        ∑ k : Fin N, Polynomial.C (laurentAtFinite σ (A i k)) * y_fin σ j k)
    (hR_fin_li : ∀ σ ∈ S_fin, LinearIndependent ℂ (fun j : Fin (d_fin σ) ↦
      ∑ i : Fin N, Polynomial.C (laurentAtFinite σ (algebraMap ℂ[X] (RatFunc ℂ) (P i))) *
        y_fin σ j i))
    (hm_fin_ord : ∀ σ ∈ S_fin, ∀ j : Fin (d_fin σ),
      (m_fin σ j : WithTop ℤ) ≤ logOrder (∑ i : Fin N,
        Polynomial.C (laurentAtFinite σ (algebraMap ℂ[X] (RatFunc ℂ) (P i))) * y_fin σ j i))
    (d_inf : ℕ) (y_inf : Fin d_inf → Fin N → LogLaurent) (m_inf : Fin d_inf → ℤ)
    (hy_inf_sol : ∀ (j : Fin d_inf) (i : Fin N),
      inftyDeriv (y_inf j i) =
        ∑ k : Fin N, Polynomial.C (laurentAtInfty (A i k)) * y_inf j k)
    (hR_inf_li : LinearIndependent ℂ (fun j : Fin d_inf ↦
      ∑ i : Fin N, Polynomial.C (laurentAtInfty (algebraMap ℂ[X] (RatFunc ℂ) (P i))) *
        y_inf j i))
    (hm_inf_ord : ∀ j : Fin d_inf,
      (m_inf j : WithTop ℤ) ≤ logOrder (∑ i : Fin N,
        Polynomial.C (laurentAtInfty (algebraMap ℂ[X] (RatFunc ℂ) (P i))) * y_inf j i)) :
    d_inf ≤ N ∧
      ∃ μ : ℕ, 1 ≤ μ ∧ μ ≤ N ∧ d_inf ≤ μ ∧ (∀ σ ∈ S_fin, d_fin σ ≤ μ) ∧
        (∑ σ ∈ S_fin, ∑ j : Fin (d_fin σ), m_fin σ j) + (∑ j : Fin d_inf, m_inf j) ≤
          (((μ - d_inf) * δ : ℕ) : ℤ) +
            (((N * (N - 1) / 2) * (S_sing ∪ S_fin).card : ℕ) : ℤ) := by
  classical
  let v₀ : Fin N → RatFunc ℂ := fun i ↦ algebraMap ℂ[X] (RatFunc ℂ) (P i)
  have hv₀_ne : v₀ ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := hP_ne
    intro h0
    exact hi₀ ((map_eq_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mp (congrFun h0 i₀))
  obtain ⟨μ, hμ_pos, hμN, hli_row, a, hrel⟩ := exists_minimal_rowVec_relation A v₀ hv₀_ne
  obtain ⟨μ', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hμ_pos.ne'
  set μ := μ' + 1
  let r_top : RatFunc ℂ := a (Fin.last μ')
  obtain ⟨S_res, _, hS_res_sum⟩ := sum_ratFuncRes_eq_zero r_top
  let S_all : Finset ℂ := (S_sing ∪ S_fin) ∪ S_res
  have hS_union_sub : S_sing ∪ S_fin ⊆ S_all := Finset.subset_union_left
  have hS_res_sub : S_res ⊆ S_all := Finset.subset_union_right
  have hsum_res : (∑ σ ∈ S_all, ratFuncResFinite r_top σ) + ratFuncResInfty r_top = 0 :=
    hS_res_sum S_all hS_res_sub
  -- 1. Finite point analysis at every `σ : ℂ`.
  have hfin : ∀ σ : ℂ, ∃ n : ℤ, ratFuncResFinite r_top σ = (n : ℂ) ∧
      (σ ∈ S_fin → d_fin σ ≤ μ ∧
        (∑ j : Fin (d_fin σ), m_fin σ j) - ((μ * (μ - 1) / 2 : ℕ) : ℤ) ≤ n) ∧
      (σ ∉ S_fin → σ ∈ S_sing → -((μ * (μ - 1) / 2 : ℕ) : ℤ) ≤ n) ∧
      (σ ∉ S_sing ∪ S_fin → (0 : ℤ) ≤ n) := by
    intro σ
    let B : Matrix (Fin N) (Fin N) (LaurentSeries ℂ) :=
      Matrix.of fun i j ↦ laurentAtFinite σ (A i j)
    have htriB : ∀ i j, i ≤ j → B i j = 0 := fun i j hij ↦ by simp [B, htri i j hij]
    have hordB : ∀ i j, ((-1 : ℤ) : WithTop ℤ) ≤ (B i j).orderTop := fun i j ↦ by
      by_cases hσ : σ ∈ S_sing
      · exact neg_one_le_orderTop_laurentAtFinite_of_simple_pole (hsimple i j σ hσ)
      · exact le_trans (by decide : ((-1 : ℤ) : WithTop ℤ) ≤ 0)
          (zero_le_orderTop_laurentAtFinite_of_eval_ne_zero (hpoles_fin i j σ hσ))
    obtain ⟨Z, hZ_sol, hZ_ord, hZ_reg⟩ := exists_lowerUnitriangular_sol_log B htriB hordB
    have hZ_sol' : ∀ i j, logDeriv ((Z : Matrix (Fin N) (Fin N) LogLaurent) i j) =
        ∑ k, Polynomial.C (laurentAtFinite σ (A i k)) *
          (Z : Matrix (Fin N) (Fin N) LogLaurent) k j := fun i j ↦ by simpa [B] using hZ_sol i j
    have hD_φ : ∀ r, logDeriv (Polynomial.C (laurentAtFinite σ r)) =
        Polynomial.C (laurentAtFinite σ (ratFuncDeriv r)) := fun r ↦ by
      rw [logDeriv_C, laurentAtFinite_ratFuncDeriv]
    obtain ⟨hode, hex_ext⟩ := exists_basis_from_rowVec hD_φ logDeriv_mul logDeriv_algebraMap
      (fun hf ↦ wronskian_logDeriv_ne_zero hf) hli_row hrel hZ_sol'
    let F : Fin N → LogLaurent := fun r ↦ ∑ i, Polynomial.C (laurentAtFinite σ (v₀ i)) *
      (Z : Matrix (Fin N) (Fin N) LogLaurent) i r
    have h_ord_comb (c : Fin N → ℂ) : ((0 : ℤ) : WithTop ℤ) ≤ logOrder (∑ r, c r • F r) :=
      le_logOrder_sum Finset.univ _ fun r _ ↦ by
        rw [← algebraMap_mul_eq_smul_logLaurent]
        have h0c := zero_le_logOrder_algebraMap (c r)
        have hFr : ((0 : ℤ) : WithTop ℤ) ≤ logOrder (F r) :=
          le_logOrder_sum Finset.univ _ fun i _ ↦ by
            have hP_ord : ((0 : ℤ) : WithTop ℤ) ≤
                logOrder (Polynomial.C (laurentAtFinite σ (v₀ i))) := by
              rw [logOrder_C]; exact zero_le_orderTop_laurentAtFinite_algebraMap σ (P i)
            simpa using (add_le_add hP_ord (hZ_ord i r)).trans (logOrder_mul_ge _ _)
        simpa using (add_le_add h0c hFr).trans (logOrder_mul_ge _ _)
    have h_wronsk_op (c : Fin μ → Fin N → ℂ) :
        logDeriv (logDeriv.wronskian fun j ↦ ∑ r, c j r • F r) =
          Polynomial.C (laurentAtFinite σ r_top) *
            logDeriv.wronskian (fun j ↦ ∑ r, c j r • F r) :=
      logDeriv.apply_wronskian_of_mem_ker_scalarDiffOp
        (a := fun k ↦ Polynomial.C (laurentAtFinite σ (a k)))
        (u := fun j ↦ ∑ r, c j r • F r) fun j ↦
          show logDeriv.scalarDiffOp (fun k ↦ Polynomial.C (laurentAtFinite σ (a k)))
              (∑ r, c j r • F r) = 0 by
            rw [logDeriv.scalarDiffOp_apply, sub_eq_zero]; exact hode (c j)
    by_cases hσ_in : σ ∈ S_fin
    · let Rσ : Fin (d_fin σ) → LogLaurent := fun j ↦
        ∑ i, Polynomial.C (laurentAtFinite σ (v₀ i)) * y_fin σ j i
      have hRσ_mem : ∀ j : Fin (d_fin σ), Rσ j ∈ Submodule.span ℂ (Set.range F) := fun j ↦ by
        obtain ⟨c₀, hc₀⟩ := solution_eq_fundamental_mul_const logDeriv_mul
          (fun Q hQ ↦ (logDeriv_eq_zero_iff Q).mp hQ) hZ_sol' (hy_fin_sol σ hσ_in j)
        have hR_eq : Rσ j = ∑ r, c₀ r • F r := by
          trans ∑ i, ∑ r, Polynomial.C (laurentAtFinite σ (v₀ i)) *
            (algebraMap ℂ LogLaurent (c₀ r) * (Z : Matrix (Fin N) (Fin N) LogLaurent) i r)
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hc₀ i, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ ↦ by rw [← algebraMap_mul_eq_smul_logLaurent]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [← algebraMap_mul_eq_smul_logLaurent]
            change _ = algebraMap ℂ LogLaurent (c₀ r) * ∑ i, _
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hR_eq, ← sum_module_smul_eq_sum_smul]
        exact Submodule.sum_mem _ fun r _ ↦
          Submodule.smul_mem _ (c₀ r) (Submodule.subset_span (Set.mem_range_self r))
      obtain ⟨hd_le, c, hc_first, hc_ind⟩ := hex_ext Rσ hRσ_mem (hR_fin_li σ hσ_in)
      let f : Fin μ → LogLaurent := fun j ↦ ∑ r, c j r • F r
      obtain ⟨w, hw0, hw_eq, hw_res⟩ :=
        logDeriv_div_mem_laurent (wronskian_logDeriv_ne_zero hc_ind) (h_wronsk_op c)
      refine ⟨w.order, (ratFuncResFinite_def r_top σ).trans hw_res, fun _ ↦ ⟨hd_le, ?_⟩,
        fun hnot ↦ (hnot hσ_in).elim, fun hnot ↦ (hnot (Finset.mem_union_right _ hσ_in)).elim⟩
      let o : Fin μ → ℤ := fun j ↦ if hj : j.val < d_fin σ then m_fin σ ⟨j.val, hj⟩ else 0
      have ho : ∀ j : Fin μ, (o j : WithTop ℤ) ≤ logOrder (f j) := fun j ↦ by
        dsimp only [o]; split_ifs with hj
        · have hfj : f j = Rσ ⟨j.val, hj⟩ := hc_first ⟨j.val, hj⟩
          rw [hfj]; exact hm_fin_ord σ hσ_in ⟨j.val, hj⟩
        · exact h_ord_comb (c j)
      have hge := logOrder_wronskian_ge f o ho
      let e : Fin (d_fin σ) ⊕ Fin (μ - d_fin σ) ≃ Fin μ :=
        finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hd_le))
      have hsum_o : ∑ j : Fin μ, o j = ∑ k : Fin (d_fin σ), m_fin σ k := by
        rw [← e.sum_comp, Fintype.sum_sum_type]
        have h1 : ∑ k : Fin (d_fin σ), o (e (Sum.inl k)) = ∑ k : Fin (d_fin σ), m_fin σ k :=
          Finset.sum_congr rfl fun k _ ↦ by
            have hval : (e (Sum.inl k)).val = k.val := by simp [e]
            simp [o, hval, k.isLt]
        have h2 : ∑ k : Fin (μ - d_fin σ), o (e (Sum.inr k)) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            have hval : (e (Sum.inr k)).val = d_fin σ + k.val := by simp [e]
            simp [o, hval, show ¬ d_fin σ + k.val < d_fin σ by omega]
        rw [h1, h2, add_zero]
      rw [hsum_o, hw_eq, logOrder_C, ← HahnSeries.order_eq_orderTop_of_ne_zero hw0,
        WithTop.coe_le_coe] at hge
      exact hge
    · obtain ⟨_, c, _, hc_ind⟩ := hex_ext Fin.elim0 (fun k ↦ k.elim0) linearIndependent_empty_type
      let f : Fin μ → LogLaurent := fun j ↦ ∑ r, c j r • F r
      obtain ⟨w, hw0, hw_eq, hw_res⟩ :=
        logDeriv_div_mem_laurent (wronskian_logDeriv_ne_zero hc_ind) (h_wronsk_op c)
      refine ⟨w.order, (ratFuncResFinite_def r_top σ).trans hw_res, fun h ↦ (hσ_in h).elim,
        fun _ _ ↦ ?_, fun hnotU ↦ ?_⟩
      · have hge := logOrder_wronskian_ge f (fun _ ↦ 0) (fun j ↦ h_ord_comb (c j))
        rw [hw_eq, logOrder_C, ← HahnSeries.order_eq_orderTop_of_ne_zero hw0,
          Finset.sum_const_zero, zero_sub, WithTop.coe_le_coe] at hge
        exact hge
      · have hnotS : σ ∉ S_sing := fun hS ↦ hnotU (Finset.mem_union_left _ hS)
        have hB0 : ∀ i j, (0 : WithTop ℤ) ≤ (B i j).orderTop := fun i j ↦
          zero_le_orderTop_laurentAtFinite_of_eval_ne_zero (hpoles_fin i j σ hnotS)
        choose gZ hgZ_eq hgZ_ord using hZ_reg hB0
        let gf : Fin μ → LaurentSeries ℂ := fun j ↦ ∑ r, HahnSeries.C (c j r) *
          ∑ i, laurentAtFinite σ (v₀ i) * gZ i r
        have hf_eq : ∀ j, f j = Polynomial.C (gf j) := fun j ↦ by
          dsimp only [f, gf, F]
          rw [map_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← algebraMap_mul_eq_smul_logLaurent, algebraMap_logLaurent_eq, map_mul, map_sum]
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hgZ_eq i r, map_mul]
        have hgf_ord : ∀ j, (0 : WithTop ℤ) ≤ (gf j).orderTop := fun j ↦
          le_orderTop_sum Finset.univ _ fun r _ ↦ by
            rw [HahnSeries.orderTop_mul]
            have hcr : (0 : WithTop ℤ) ≤ (HahnSeries.C (c j r)).orderTop := by
              rw [HahnSeries.C_apply]; exact HahnSeries.orderTop_single_le (a := (0 : ℤ))
            have hs : (0 : WithTop ℤ) ≤ (∑ i, laurentAtFinite σ (v₀ i) * gZ i r).orderTop :=
              le_orderTop_sum Finset.univ _ fun i _ ↦ by
                rw [HahnSeries.orderTop_mul]
                have hPi := zero_le_orderTop_laurentAtFinite_algebraMap σ (P i)
                have hadd := add_le_add hPi (hgZ_ord i r)
                rwa [zero_add] at hadd
            simpa using add_le_add hcr hs
        have hge := zero_le_logOrder_wronskian_of_nonneg gf hgf_ord
        have hfeq' : (fun j ↦ Polynomial.C (gf j)) = f := funext fun j ↦ (hf_eq j).symm
        rw [hfeq', hw_eq, logOrder_C, ← HahnSeries.order_eq_orderTop_of_ne_zero hw0,
          WithTop.coe_le_coe] at hge
        exact hge
  -- 2. Analysis at `∞` with `d_inf` linearly independent solutions.
  have hinf : ∃ (_ : d_inf ≤ μ) (n_inf : ℤ), ratFuncResInfty r_top = (n_inf : ℂ) ∧
      (∑ j : Fin d_inf, m_inf j) - (((μ - d_inf) * δ : ℕ) : ℤ) +
        ((μ * (μ - 1) / 2 : ℕ) : ℤ) ≤ n_inf := by
    let B : Matrix (Fin N) (Fin N) (LaurentSeries ℂ) := Matrix.of fun i j ↦
      HahnSeries.single (-2 : ℤ) (-1 : ℂ) * laurentAtInfty (A i j)
    have htriB : ∀ i j, i ≤ j → B i j = 0 := fun i j hij ↦ by simp [B, htri i j hij]
    have hordB : ∀ i j, ((-1 : ℤ) : WithTop ℤ) ≤ (B i j).orderTop := fun i j ↦ by
      by_cases hA0 : A i j = 0
      · simp [B, hA0]
      · simp only [B, Matrix.of_apply, HahnSeries.orderTop_mul,
          HahnSeries.orderTop_single (neg_ne_zero.mpr one_ne_zero)]
        have h1 := one_le_orderTop_laurentAtInfty_of_intDegree (hpoles_inf i j hA0)
        have hadd : ((-1 : ℤ) : WithTop ℤ) = ((-2 : ℤ) : WithTop ℤ) + (1 : WithTop ℤ) := rfl
        rw [hadd]; exact add_le_add_right h1 _
    obtain ⟨Z, hZ_sol, hZ_ord, _⟩ := exists_lowerUnitriangular_sol_log B htriB hordB
    have hZ_inf : ∀ i j, inftyDeriv ((Z : Matrix (Fin N) (Fin N) LogLaurent) i j) =
        ∑ k, Polynomial.C (laurentAtInfty (A i k)) *
          (Z : Matrix (Fin N) (Fin N) LogLaurent) k j := fun i j ↦ by
      rw [inftyDeriv_apply, hZ_sol i j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc, neg_mul, ← Polynomial.C_mul, ← Polynomial.C_neg]
      congr 2
      simp only [B, Matrix.of_apply, ← mul_assoc]
      rw [HahnSeries.single_mul_single]; simp
    have hD_φ : ∀ r, inftyDeriv (Polynomial.C (laurentAtInfty r)) =
        Polynomial.C (laurentAtInfty (ratFuncDeriv r)) := fun r ↦ by
      rw [inftyDeriv_apply, logDeriv_C, laurentAtInfty_ratFuncDeriv, ← Polynomial.C_neg,
        ← Polynomial.C_mul, neg_mul]
    obtain ⟨hode, hex_ext⟩ := exists_basis_from_rowVec hD_φ inftyDeriv_mul inftyDeriv_algebraMap
      (fun hf ↦ wronskian_inftyDeriv_ne_zero hf) hli_row hrel hZ_inf
    let F : Fin N → LogLaurent := fun r ↦ ∑ i, Polynomial.C (laurentAtInfty (v₀ i)) *
      (Z : Matrix (Fin N) (Fin N) LogLaurent) i r
    let R_inf : Fin d_inf → LogLaurent := fun j ↦
      ∑ i, Polynomial.C (laurentAtInfty (v₀ i)) * y_inf j i
    have hR_inf_mem : ∀ j : Fin d_inf, R_inf j ∈ Submodule.span ℂ (Set.range F) := fun j ↦ by
      obtain ⟨c₀, hc₀⟩ := solution_eq_fundamental_mul_const inftyDeriv_mul
        (fun Q hQ ↦ (inftyDeriv_eq_zero_iff Q).mp hQ) hZ_inf (hy_inf_sol j)
      have hR_eq : R_inf j = ∑ r, c₀ r • F r := by
        trans ∑ i, ∑ r, Polynomial.C (laurentAtInfty (v₀ i)) *
          (algebraMap ℂ LogLaurent (c₀ r) * (Z : Matrix (Fin N) (Fin N) LogLaurent) i r)
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hc₀ i, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ by rw [← algebraMap_mul_eq_smul_logLaurent]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← algebraMap_mul_eq_smul_logLaurent]
          change _ = algebraMap ℂ LogLaurent (c₀ r) * ∑ i, _
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hR_eq, ← sum_module_smul_eq_sum_smul]
      exact Submodule.sum_mem _ fun r _ ↦
        Submodule.smul_mem _ (c₀ r) (Submodule.subset_span (Set.mem_range_self r))
    obtain ⟨hd_inf_le, c, hc_first, hc_ind⟩ := hex_ext R_inf hR_inf_mem hR_inf_li
    let f : Fin μ → LogLaurent := fun j ↦ ∑ r, c j r • F r
    have hW_eq : inftyDeriv (inftyDeriv.wronskian f) =
        Polynomial.C (laurentAtInfty r_top) * inftyDeriv.wronskian f :=
      inftyDeriv.apply_wronskian_of_mem_ker_scalarDiffOp
        (a := fun k ↦ Polynomial.C (laurentAtInfty (a k))) (u := f) fun j ↦
          show inftyDeriv.scalarDiffOp (fun k ↦ Polynomial.C (laurentAtInfty (a k))) (f j) = 0 by
            rw [inftyDeriv.scalarDiffOp_apply, sub_eq_zero]; exact hode (c j)
    obtain ⟨w, hw0, hw_eq, hw_res⟩ :=
      inftyDeriv_div_mem_laurent (wronskian_inftyDeriv_ne_zero hc_ind) hW_eq
    have hf_gen_ord (j : Fin μ) : (-(δ : ℤ) : WithTop ℤ) ≤ logOrder (f j) :=
      le_logOrder_sum Finset.univ _ fun r _ ↦ by
        rw [← algebraMap_mul_eq_smul_logLaurent]
        have h0c := zero_le_logOrder_algebraMap (c j r)
        have hFr : (-(δ : ℤ) : WithTop ℤ) ≤ logOrder (F r) :=
          le_logOrder_sum Finset.univ _ fun i _ ↦ by
            have hP_ord : (-(δ : ℤ) : WithTop ℤ) ≤
                logOrder (Polynomial.C (laurentAtInfty (v₀ i))) := by
              rw [logOrder_C]
              have hdeg_i : (-(δ : ℤ)) ≤ -((P i).natDegree : ℤ) :=
                Int.neg_le_neg (Nat.cast_le.mpr (hdegP i))
              exact le_trans (WithTop.coe_le_coe.mpr hdeg_i)
                (neg_natDegree_le_orderTop_laurentAtInfty_algebraMap (P i))
            have hmul := (add_le_add hP_ord (hZ_ord i r)).trans (logOrder_mul_ge _ _)
            rwa [WithTop.coe_zero, add_zero] at hmul
        have hmul := (add_le_add h0c hFr).trans (logOrder_mul_ge _ _)
        rwa [WithTop.coe_zero, zero_add] at hmul
    let o : Fin μ → ℤ := fun j ↦ if hj : j.val < d_inf then m_inf ⟨j.val, hj⟩ else -(δ : ℤ)
    have ho : ∀ j : Fin μ, (o j : WithTop ℤ) ≤ logOrder (f j) := fun j ↦ by
      dsimp only [o]; split_ifs with hj
      · have hfj : f j = R_inf ⟨j.val, hj⟩ := hc_first ⟨j.val, hj⟩
        rw [hfj]; exact hm_inf_ord ⟨j.val, hj⟩
      · exact hf_gen_ord j
    have hge_log := logOrder_wronskian_ge f o ho
    let e : Fin d_inf ⊕ Fin (μ - d_inf) ≃ Fin μ :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hd_inf_le))
    have hsum_o : ∑ j : Fin μ, o j =
        (∑ k : Fin d_inf, m_inf k) - (((μ - d_inf) * δ : ℕ) : ℤ) := by
      rw [← e.sum_comp, Fintype.sum_sum_type]
      have h1 : ∑ k : Fin d_inf, o (e (Sum.inl k)) = ∑ k : Fin d_inf, m_inf k :=
        Finset.sum_congr rfl fun k _ ↦ by
          have hval : (e (Sum.inl k)).val = k.val := by simp [e]
          simp [o, hval, k.isLt]
      have h2 : ∑ k : Fin (μ - d_inf), o (e (Sum.inr k)) = -(((μ - d_inf) * δ : ℕ) : ℤ) := by
        trans ∑ _k : Fin (μ - d_inf), -(δ : ℤ)
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hval : (e (Sum.inr k)).val = d_inf + k.val := by simp [e]
          simp [o, hval, show ¬ d_inf + k.val < d_inf by omega]
        · simp
      rw [h1, h2, sub_eq_add_neg]
    have hW_inf : logOrder (inftyDeriv.wronskian f) = (w.order : WithTop ℤ) := by
      rw [hw_eq, logOrder_C, ← HahnSeries.order_eq_orderTop_of_ne_zero hw0]
    have hord_tr :
        ((((μ * (μ - 1) : ℕ) : ℤ) : WithTop ℤ) + logOrder (logDeriv.wronskian f)) ≤
          logOrder (inftyDeriv.wronskian f) := by
      rw [wronskian_inftyDeriv_eq f]
      have hsing : (((μ * (μ - 1) : ℕ) : ℤ) : WithTop ℤ) =
          logOrder (Polynomial.C (HahnSeries.single (μ * (μ - 1) : ℤ)
            ((-1 : ℂ) ^ (μ * (μ - 1) / 2)))) := by
        rw [logOrder_C, HahnSeries.orderTop_single (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))]
        congr 1; dsimp only [μ]; push_cast; ring
      rw [hsing]; exact logOrder_mul_ge _ _
    have hcomb := le_trans (add_le_add_right hge_log _) hord_tr
    rw [hW_inf, hsum_o, ← WithTop.coe_add, WithTop.coe_le_coe] at hcomb
    have hk2 : 2 * (μ * (μ - 1) / 2) = μ * (μ - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self μ).two_dvd
    have hk2_int : 2 * ((μ * (μ - 1) / 2 : ℕ) : ℤ) = ((μ * (μ - 1) : ℕ) : ℤ) := by
      exact_mod_cast hk2
    exact ⟨hd_inf_le, w.order, hw_res, by omega⟩
  -- 3. Global residue balance across `S_all` and `∞`.
  choose n_fin hn_res hn_Sfin hn_S hn_reg using hfin
  obtain ⟨hd_inf_le, n_inf, hn_inf_res, hn_inf_ge⟩ := hinf
  have hsum_int : (∑ σ ∈ S_all, n_fin σ) + n_inf = 0 := by
    have hC : (((∑ σ ∈ S_all, n_fin σ) + n_inf : ℤ) : ℂ) = 0 := by
      push_cast
      rw [← hn_inf_res, ← Finset.sum_congr rfl fun σ _ ↦ hn_res σ]
      exact hsum_res
    exact Int.cast_eq_zero.mp hC
  let K_μ : ℤ := ((μ * (μ - 1) / 2 : ℕ) : ℤ)
  have hK_nonneg : 0 ≤ K_μ := Nat.cast_nonneg _
  have hsum_fin_ge :
      (∑ σ ∈ S_fin, ∑ j : Fin (d_fin σ), m_fin σ j) -
        ((S_sing ∪ S_fin).card : ℤ) * K_μ ≤ ∑ σ ∈ S_all, n_fin σ := by
    have hsplit1 : ∑ σ ∈ S_all, n_fin σ =
        (∑ σ ∈ S_all \ (S_sing ∪ S_fin), n_fin σ) + ∑ σ ∈ S_sing ∪ S_fin, n_fin σ :=
      (Finset.sum_sdiff hS_union_sub).symm
    have hSfin_sub : S_fin ⊆ S_sing ∪ S_fin := Finset.subset_union_right
    have hsplit2 : ∑ σ ∈ S_sing ∪ S_fin, n_fin σ =
        (∑ σ ∈ (S_sing ∪ S_fin) \ S_fin, n_fin σ) + ∑ σ ∈ S_fin, n_fin σ :=
      (Finset.sum_sdiff hSfin_sub).symm
    have hcard_split : ((S_sing ∪ S_fin).card : ℤ) =
        (((S_sing ∪ S_fin) \ S_fin).card : ℤ) + (S_fin.card : ℤ) := by
      exact_mod_cast (Finset.card_sdiff_add_card_eq_card hSfin_sub).symm
    have hreg_ge : (0 : ℤ) ≤ ∑ σ ∈ S_all \ (S_sing ∪ S_fin), n_fin σ :=
      Finset.sum_nonneg fun σ hσ ↦ hn_reg σ (Finset.mem_sdiff.mp hσ).2
    have hS_ge : -((((S_sing ∪ S_fin) \ S_fin).card : ℤ) * K_μ) ≤
        ∑ σ ∈ (S_sing ∪ S_fin) \ S_fin, n_fin σ := by
      have hle := Finset.sum_le_sum fun σ (hσ : σ ∈ (S_sing ∪ S_fin) \ S_fin) ↦ by
        obtain ⟨hU, hnotSfin⟩ := Finset.mem_sdiff.mp hσ
        exact hn_S σ hnotSfin ((Finset.mem_union.mp hU).resolve_right hnotSfin)
      simpa [Finset.sum_const, nsmul_eq_mul, mul_neg, K_μ] using hle
    have hSfin_ge : (∑ σ ∈ S_fin, ∑ j : Fin (d_fin σ), m_fin σ j) - (S_fin.card : ℤ) * K_μ ≤
        ∑ σ ∈ S_fin, n_fin σ := by
      have hle := Finset.sum_le_sum fun σ (hσ : σ ∈ S_fin) ↦ (hn_Sfin σ hσ).2
      simpa [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, K_μ] using hle
    rw [hsplit1, hsplit2, hcard_split, add_mul]
    linarith
  have hK_mono : μ * (μ - 1) / 2 ≤ N * (N - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hμN (Nat.sub_le_sub_right hμN 1))
  have hcard_mono : ((S_sing ∪ S_fin).card : ℤ) * K_μ ≤
      (((N * (N - 1) / 2) * (S_sing ∪ S_fin).card : ℕ) : ℤ) := by
    have hnat : (S_sing ∪ S_fin).card * (μ * (μ - 1) / 2) ≤
        (N * (N - 1) / 2) * (S_sing ∪ S_fin).card := by
      rw [mul_comm]; exact Nat.mul_le_mul_right _ hK_mono
    simpa [K_μ] using (Nat.cast_le (α := ℤ)).mpr hnat
  refine ⟨hd_inf_le.trans hμN, μ, Nat.succ_pos μ', hμN, hd_inf_le,
    fun σ hσ ↦ (hn_Sfin σ hσ).1, ?_⟩
  linarith

/-- Immediate `(N - d_inf) * δ` corollary of
`unipotent_fuchsian_multiplicity_estimate_multipoint`. -/
theorem unipotent_fuchsian_multiplicity_estimate_multipoint_le_N {N : ℕ}
    (A : Matrix (Fin N) (Fin N) (RatFunc ℂ))
    (htri : ∀ i j : Fin N, i ≤ j → A i j = 0)
    (S_sing : Finset ℂ)
    (hpoles_fin : ∀ i j : Fin N, ∀ σ ∉ S_sing, (A i j).denom.eval σ ≠ 0)
    (hsimple : ∀ i j : Fin N, ∀ σ ∈ S_sing,
      ((RatFunc.X - RatFunc.C σ) * A i j).denom.eval σ ≠ 0)
    (hpoles_inf : ∀ i j : Fin N, A i j ≠ 0 → (A i j).intDegree ≤ -1)
    (P : Fin N → ℂ[X]) (hP_ne : ∃ i : Fin N, P i ≠ 0)
    (δ : ℕ) (hdegP : ∀ i : Fin N, (P i).natDegree ≤ δ)
    (S_fin : Finset ℂ) (d_fin : ℂ → ℕ)
    (y_fin : ∀ σ : ℂ, Fin (d_fin σ) → Fin N → LogLaurent)
    (m_fin : ∀ σ : ℂ, Fin (d_fin σ) → ℤ)
    (hy_fin_sol : ∀ σ ∈ S_fin, ∀ (j : Fin (d_fin σ)) (i : Fin N),
      logDeriv (y_fin σ j i) =
        ∑ k : Fin N, Polynomial.C (laurentAtFinite σ (A i k)) * y_fin σ j k)
    (hR_fin_li : ∀ σ ∈ S_fin, LinearIndependent ℂ (fun j : Fin (d_fin σ) ↦
      ∑ i : Fin N, Polynomial.C (laurentAtFinite σ (algebraMap ℂ[X] (RatFunc ℂ) (P i))) *
        y_fin σ j i))
    (hm_fin_ord : ∀ σ ∈ S_fin, ∀ j : Fin (d_fin σ),
      (m_fin σ j : WithTop ℤ) ≤ logOrder (∑ i : Fin N,
        Polynomial.C (laurentAtFinite σ (algebraMap ℂ[X] (RatFunc ℂ) (P i))) * y_fin σ j i))
    (d_inf : ℕ) (y_inf : Fin d_inf → Fin N → LogLaurent) (m_inf : Fin d_inf → ℤ)
    (hy_inf_sol : ∀ (j : Fin d_inf) (i : Fin N),
      inftyDeriv (y_inf j i) =
        ∑ k : Fin N, Polynomial.C (laurentAtInfty (A i k)) * y_inf j k)
    (hR_inf_li : LinearIndependent ℂ (fun j : Fin d_inf ↦
      ∑ i : Fin N, Polynomial.C (laurentAtInfty (algebraMap ℂ[X] (RatFunc ℂ) (P i))) *
        y_inf j i))
    (hm_inf_ord : ∀ j : Fin d_inf,
      (m_inf j : WithTop ℤ) ≤ logOrder (∑ i : Fin N,
        Polynomial.C (laurentAtInfty (algebraMap ℂ[X] (RatFunc ℂ) (P i))) * y_inf j i)) :
    d_inf ≤ N ∧ (∀ σ ∈ S_fin, d_fin σ ≤ N) ∧
      (∑ σ ∈ S_fin, ∑ j : Fin (d_fin σ), m_fin σ j) + (∑ j : Fin d_inf, m_inf j) ≤
        (((N - d_inf) * δ : ℕ) : ℤ) +
          (((N * (N - 1) / 2) * (S_sing ∪ S_fin).card : ℕ) : ℤ) := by
  obtain ⟨hd_inf_N, μ, _, hμN, _, hd_fin_μ, hbound⟩ :=
    unipotent_fuchsian_multiplicity_estimate_multipoint A htri S_sing hpoles_fin hsimple
      hpoles_inf P hP_ne δ hdegP S_fin d_fin y_fin m_fin hy_fin_sol hR_fin_li hm_fin_ord
      d_inf y_inf m_inf hy_inf_sol hR_inf_li hm_inf_ord
  have hsub : (((μ - d_inf) * δ : ℕ) : ℤ) ≤ (((N - d_inf) * δ : ℕ) : ℤ) :=
    Nat.cast_le.mpr (Nat.mul_le_mul_right δ (Nat.sub_le_sub_right hμN d_inf))
  exact ⟨hd_inf_N, fun σ hσ ↦ (hd_fin_μ σ hσ).trans hμN, by linarith⟩

/-- Single-point specialization at `σ = 0` for a formal power-series solution `y₀` when
`0 ∉ S`. -/
theorem unipotent_fuchsian_multiplicity_estimate {N : ℕ}
    (A : Matrix (Fin N) (Fin N) (RatFunc ℂ))
    (htri : ∀ i j : Fin N, i ≤ j → A i j = 0)
    (S : Finset ℂ) (h0S : (0 : ℂ) ∉ S)
    (hpoles_fin : ∀ i j : Fin N, ∀ σ ∉ S, (A i j).denom.eval σ ≠ 0)
    (hsimple : ∀ i j : Fin N, ∀ σ ∈ S, ((RatFunc.X - RatFunc.C σ) * A i j).denom.eval σ ≠ 0)
    (hpoles_inf : ∀ i j : Fin N, A i j ≠ 0 → (A i j).intDegree ≤ -1)
    (P : Fin N → ℂ[X]) (δ : ℕ) (hdegP : ∀ i : Fin N, (P i).natDegree ≤ δ)
    (y₀ : Fin N → PowerSeries ℂ)
    (hy₀_sol : ∀ i : Fin N,
      logDeriv (ofPowerSeriesLog (y₀ i)) =
        ∑ k : Fin N, Polynomial.C (laurentAtFinite 0 (A i k)) * ofPowerSeriesLog (y₀ k))
    (hR_ne : (∑ i : Fin N, Polynomial.C (laurentAtFinite 0 (algebraMap ℂ[X] (RatFunc ℂ) (P i))) *
      ofPowerSeriesLog (y₀ i)) ≠ 0) :
    let R := ∑ i : Fin N, Polynomial.C (laurentAtFinite 0 (algebraMap ℂ[X] (RatFunc ℂ) (P i))) *
      ofPowerSeriesLog (y₀ i)
    logOrder R ≤ ((N * δ + (N * (N - 1) / 2) * (S.card + 1) : ℕ) : WithTop ℤ) := by
  classical
  intro R
  have hP_ne : ∃ i : Fin N, P i ≠ 0 := by
    by_contra hnot
    push Not at hnot
    exact hR_ne (Finset.sum_eq_zero fun i _ ↦ by simp [hnot i])
  have hR_ne_top : logOrder R ≠ ⊤ := fun htop ↦ hR_ne (logOrder_eq_top_iff.mp htop)
  cases hm_eq : logOrder R with
  | top => exact (hR_ne_top hm_eq).elim
  | coe m =>
    have hli_0 : LinearIndependent ℂ (fun _ : Fin 1 ↦ R) := by
      rw [Fintype.linearIndependent_iff]; intro g hg i
      rw [Fin.eq_zero i]
      rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hg
      exact (smul_eq_zero.mp hg).resolve_right hR_ne
    have hbound := (unipotent_fuchsian_multiplicity_estimate_multipoint_le_N
      A htri S hpoles_fin hsimple hpoles_inf P hP_ne δ hdegP
      {0} (fun _ ↦ 1) (fun _ _ i ↦ ofPowerSeriesLog (y₀ i)) (fun _ _ ↦ m)
      (fun σ hσ _ i ↦ by rw [Finset.mem_singleton.mp hσ]; exact hy₀_sol i)
      (fun σ hσ ↦ by rw [Finset.mem_singleton.mp hσ]; exact hli_0)
      (fun σ hσ _ ↦ by rw [Finset.mem_singleton.mp hσ]; exact hm_eq.symm.le)
      0 Fin.elim0 Fin.elim0 (fun j ↦ j.elim0) linearIndependent_empty_type (fun j ↦ j.elim0)).2.2
    have hcard : (S ∪ {0}).card = S.card + 1 := by
      rw [Finset.union_comm, Finset.card_union_of_disjoint (by simp [h0S]),
        Finset.card_singleton, add_comm]
    simp only [Finset.sum_singleton, Finset.univ_unique, Fin.default_eq_zero,
      Fintype.sum_empty, add_zero, Nat.sub_zero, hcard] at hbound
    exact WithTop.coe_le_coe.mpr (by rw [Nat.cast_add]; exact hbound)

end Papers.arxiv_2109_10136
