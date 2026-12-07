module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Kömbe, S. Bakım, R. Tellioğlu Balekoğlu,
   "Several Weighted Hardy, Hardy-Sobolev-Maz'ya and Related Inequalities", arXiv:2108.04522 (v1),
   https://arxiv.org/abs/2108.04522. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04522.MonomialSobolev
public import Mathlib.Analysis.Distribution.TestFunction

import PaperLib.Analysis.Sobolev.SharpEuclidean.Inequality
import PaperLib.Analysis.Sobolev.SharpEuclidean.PowerApprox
import PaperLib.Analysis.Sobolev.SharpEuclidean.Rigidity
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Mass-Transport Proof of the Cabré--Ros-Oton Monomial-Weight Sobolev Inequality

This module proves the sharp Cabré--Ros-Oton monomial-weight Sobolev inequality on
`monomialDomain A` (`1 ≤ n`, `∀ i, 0 ≤ A i`, `1 < p < monomialDim A`) in Lean with standard axioms
following Nguyen's optimal mass-transport method:

1. **Beta calibration at the weighted trace exponent** `q_A = (D - 1) p / (D - p)`:
   exact identity connecting `∫ x^A U_{A,p}(x) ^ q_A` to `monomialSobolevConst A p` and the
   weighted `p'`-moment of `U_{A,p} ^ p*`.
2. **Weighted operator AM--GM inequality**: for any positive operator `B` on
   `EuclideanSpace ℝ (Fin n)`, `x ∈ monomialDomain A`, and `T ∈ closure (monomialDomain A)`,
   `((T^A / x^A) * det B) ^ (1 / D) ≤ (1 / D) * (tr B + ∑ i, A_i * T_i / x_i)`.
3. **McCann transport with Fenchel--Moreau subgradient confinement**: pushing the source probability
   density `x^A (max u 0) ^ p*` on `monomialDomain A` to `y^A U_{A,p}(y) ^ p*` via a proper convex
   potential `φ` whose subgradients lie in `closure (monomialDomain A)`.
4. **Alexandrov trace integration by parts** applied to the `C¹` compactly supported weight
   `v(x) = x^A (max u(x) 0) ^ q_A` (`tsupport u ⊆ monomialDomain A`), canceling the logarithmic
   weight derivative `∑ i, A_i T_i / x_i` and closing via Hölder's inequality and `(max u 0)` /
   `(max (-u) 0)` subadditivity.

## Main declarations

* `Papers.arxiv_2108_04522.cabre_ros_oton_sobolev_contDiff`:
  sharp Cabré--Ros-Oton inequality for compactly supported `C¹` functions `u` with
  `tsupport u ⊆ monomialDomain A`.
* `Papers.arxiv_2108_04522.cabre_ros_oton_sobolev`:
  sharp Cabré--Ros-Oton inequality for test functions `φ : 𝓓(monomialDomain A, ℝ)`.
* `Papers.arxiv_2108_04522.cabre_ros_oton_sobolev_subdomain`:
  sharp Cabré--Ros-Oton inequality for test functions `φ : 𝓓(Ω, ℝ)` on any open subset
  `Ω ≤ monomialDomain A`.

## Source correspondence

* I. Kömbe, S. Bakım, R. Tellioğlu Balekoğlu, *Several Weighted Hardy, Hardy-Sobolev-Maz'ya and
  Related Inequalities*, arXiv:2108.04522v1: Section 1 (Eq. (1.15)), Section 2 (Corollary (2.6)),
  Section 3 (Theorem 3.1), and Section 4 (Lemma (4.1), Theorem 4.1, Corollaries (4.10)--(4.11)).
* X. Cabré, X. Ros-Oton, *Sobolev and isoperimetric inequalities with monomial weights*,
  J. Differential Equations 255 (2013), 4312--4336, Theorem 1.3.
* V. H. Nguyen, *Sharp weighted Sobolev and Gagliardo--Nirenberg inequalities on half-spaces via
  mass transport*, Proc. Lond. Math. Soc. 111 (2015), 127--148, Proposition 1.1.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module ProbabilityTheory Real Set
  TopologicalSpace Topology
open scoped Distributions ENNReal Gradient NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2108_04522

/-! ### 1. Weighted trace exponent, Beta calibration, and weighted operator AM--GM -/

/-- Weighted CENV exponent `q_A = p* * (1 - 1 / D) = (D - 1) * p / (D - p)`. -/
private def monomialCenvExp (D p : ℝ) : ℝ :=
  (D - 1) * p / (D - p)

private theorem one_lt_monomialCenvExp {D p : ℝ} (hp : 1 < p) (hpD : p < D) :
    1 < monomialCenvExp D p := by
  rw [monomialCenvExp, one_lt_div (sub_pos.mpr hpD)]
  nlinarith

private theorem monomialCenvExp_sub_one_mul_conj {D p : ℝ} (hp : 1 < p) (hpD : p < D) :
    (monomialCenvExp D p - 1) * (p / (p - 1)) = monomialConjugate D p := by
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have hDp : D - p ≠ 0 := (sub_pos.mpr hpD).ne'
  rw [monomialCenvExp, monomialConjugate_def]
  field_simp [hp1, hDp]
  ring

private theorem monomialCenvExp_add_div_dim {D p : ℝ} (hD : 0 < D) (hpD : p < D) :
    monomialCenvExp D p + monomialConjugate D p / D = monomialConjugate D p := by
  have hDp : D - p ≠ 0 := (sub_pos.mpr hpD).ne'
  rw [monomialCenvExp, monomialConjugate_def]
  field_simp [hD.ne', hDp]
  ring

/-- Exact Beta calibration identity for `U_{A,p} ^ q_A` on `monomialDomain A`:
`∫_{monomialDomain A} x^A * U_{A,p}(x) ^ q_A =
  (q_A / D) * monomialSobolevConst A p *
    (∫_{monomialDomain A} x^A * U_{A,p}(x) ^ p* * ‖x‖ ^ (p / (p - 1))) ^ ((p - 1) / p)`. -/
private theorem setIntegral_monomialWeight_mul_profile_rpow_cenvExp {n : ℕ} (hn : 1 ≤ n)
    {A : Fin n → ℝ} (hA : ∀ i, 0 ≤ A i) {p : ℝ} (hp : 1 < p) (hpD : p < monomialDim A) :
    let D := monomialDim A
    let q := monomialCenvExp D p
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
      monomialWeight A y * monomialProfile A p y ^ q) (monomialDomain A) ∧
    (∫ y in (monomialDomain A : Set (EuclideanSpace ℝ (Fin n))),
      monomialWeight A y * monomialProfile A p y ^ q) =
      q / D * monomialSobolevConst A p *
        (∫ y in (monomialDomain A : Set (EuclideanSpace ℝ (Fin n))),
          monomialWeight A y * monomialProfile A p y ^ monomialConjugate D p *
            ‖y‖ ^ (p / (p - 1))) ^ ((p - 1) / p) := by
  intro D q
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hD : 0 < D := monomialDim_pos hn hA
  have hDp : 0 < D - p := sub_pos.mpr hpD
  have hD1 : 0 < D - 1 := by linarith
  set r := p / (p - 1)
  have hr : 0 < r := div_pos hp0 hp1
  have hpt : ∀ y : EuclideanSpace ℝ (Fin n),
      monomialProfile A p y ^ q =
        monomialNormConst A p ^ q * (1 + ‖y‖ ^ r) ^ (-(D - 1)) := fun y ↦ by
    have hpos : 0 < 1 + ‖y‖ ^ r :=
      add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg (norm_nonneg y) _)
    rw [monomialProfile_def,
      Real.mul_rpow (monomialNormConst_pos hn hA hp).le (Real.rpow_nonneg hpos.le _),
      ← Real.rpow_mul hpos.le]
    congr 2
    change -(D - p) / p * ((D - 1) * p / (D - p)) = -(D - 1)
    field_simp [hp0.ne', hDp.ne']
  have hτ : D / r < D - 1 := by
    rw [show D / r = D * (p - 1) / p by dsimp [r]; field_simp, div_lt_iff₀ hp0]
    nlinarith
  have hrad_int := (TauCeti.integrableOn_rpow_mul_one_add_rpow_neg hr hD hτ).const_mul
    (monomialNormConst A p ^ q)
  have hrad_int' : IntegrableOn (fun s : ℝ ↦ s ^ (D - 1) *
      (monomialNormConst A p ^ q * (1 + s ^ r) ^ (-(D - 1)))) (Ioi 0) :=
    IntegrableOn.congr_fun hrad_int (fun s _ ↦ by ring) measurableSet_Ioi
  have hint : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
      monomialWeight A y * monomialProfile A p y ^ q) (monomialDomain A) :=
    (integrableOn_monomialWeight_mul_norm_comp hn hA hrad_int').congr_fun
      (fun y _ ↦ by dsimp only; rw [hpt y]) (monomialDomain A).isOpen.measurableSet
  refine ⟨hint, ?_⟩
  simp_rw [hpt]
  rw [setIntegral_monomialWeight_mul_norm_comp hn hA
    (fun s ↦ monomialNormConst A p ^ q * (1 + s ^ r) ^ (-(D - 1)))]
  have hpull : (fun s : ℝ ↦ s ^ (D - 1) *
      (monomialNormConst A p ^ q * (1 + s ^ r) ^ (-(D - 1)))) =
      fun s ↦ monomialNormConst A p ^ q * (s ^ (D - 1) * (1 + s ^ r) ^ (-(D - 1))) := by
    ext s; ring
  rw [hpull, integral_const_mul, TauCeti.integral_rpow_mul_one_add_rpow_neg hr hD hτ,
    show r⁻¹ = (p - 1) / p from inv_div p (p - 1)]
  have hDr : D / r = D * (p - 1) / p := by dsimp [r]; field_simp
  have hDsub : D - 1 - D * (p - 1) / p = (D - p) / p := by field_simp [hp0.ne']; ring
  rw [hDr, hDsub]
  have hb_pos : 0 < (D - p) / p := div_pos hDp hp0
  have hbeta_rel : beta (D * (p - 1) / p) ((D - p) / p) =
      q * beta (D * (p - 1) / p) (D / p) := by
    have hb1 : (D - p) / p + 1 = D / p := by field_simp [hp0.ne']; ring
    have hba : (D - p) / p + D * (p - 1) / p = D - 1 := by field_simp [hp0.ne']; ring
    have hstep := beta_add_one_left hb_pos.ne' (by rw [hba]; exact hD1.ne')
    rw [hb1, hba, beta_comm (D / p), beta_comm ((D - p) / p)] at hstep
    rw [hstep]
    change _ = (D - 1) * p / (D - p) * _
    field_simp [hp0.ne', hDp.ne', hD1.ne']
  set M := monomialMassFactor A p
  have hM : 0 < M := monomialMassFactor_pos hn hA hp
  have hLHS_val : monomialSphereConst A *
      (monomialNormConst A p ^ q *
        ((p - 1) / p * beta (D * (p - 1) / p) ((D - p) / p))) =
      q * M ^ (1 / D) := by
    rw [hbeta_rel]
    have h1 : monomialSphereConst A *
        (monomialNormConst A p ^ q * ((p - 1) / p * (q * beta (D * (p - 1) / p) (D / p)))) =
        q * (monomialNormConst A p ^ q * M) := by
      change monomialSphereConst A *
          (monomialNormConst A p ^ q * ((p - 1) / p * (q * beta (D * (p - 1) / p) (D / p)))) =
          q * (monomialNormConst A p ^ q *
            (monomialSphereConst A * ((p - 1) / p) * beta (D * (p - 1) / p) (D / p)))
      ring
    rw [h1]
    congr 1
    have hκ : monomialNormConst A p = M ^ (-(D - p) / (D * p)) := rfl
    rw [hκ, ← Real.rpow_mul hM.le, ← Real.rpow_add_one hM.ne']
    congr 1
    change -(D - p) / (D * p) * ((D - 1) * p / (D - p)) + 1 = 1 / D
    field_simp [hD.ne', hp0.ne', hDp.ne']
    ring
  rw [hLHS_val, (setIntegral_monomialWeight_mul_profile_rpow_mul_norm hn hA hp hpD).2,
    monomialSobolevConst_def, ← monomialMassFactor_def]
  change q * M ^ (1 / D) =
    q / D * ((D - p) / (p - 1) * (D * (p - 1) / (D - p)) ^ (1 / p) * M ^ (1 / D)) *
      (D * (p - 1) / (D - p)) ^ ((p - 1) / p)
  set K := D * (p - 1) / (D - p)
  have hK : 0 < K := by dsimp [K]; positivity
  have hK_comb : K ^ (1 / p) * K ^ ((p - 1) / p) = K := by
    rw [← Real.rpow_add hK, show 1 / p + (p - 1) / p = 1 by field_simp [hp0.ne']; ring,
      Real.rpow_one]
  calc
    q * M ^ (1 / D)
        = q / D * ((D - p) / (p - 1) * K) * M ^ (1 / D) := by
          dsimp [K]; field_simp [hD.ne', hp1.ne', hDp.ne']
    _ = q / D * ((D - p) / (p - 1) * (K ^ (1 / p) * K ^ ((p - 1) / p))) * M ^ (1 / D) := by
          rw [hK_comb]
    _ = _ := by ring

/-- Weighted AM--GM inequality combining the positive-operator AM--GM bound with the monomial
ratios `T_i / x_i`: for `1 ≤ n`, `∀ i, 0 ≤ A i`, `x ∈ monomialDomain A`,
`∀ i, 0 < A i → 0 ≤ T i`, and a positive operator `B` on `EuclideanSpace ℝ (Fin n)`,
`((monomialWeight A T / monomialWeight A x) * B.det) ^ (1 / D) ≤
  (1 / D) * (B.trace + ∑ i, A i * (T i / x i))`. -/
private theorem monomial_amgm_operator_le {n : ℕ} (hn : 1 ≤ n) {A : Fin n → ℝ}
    (hA : ∀ i, 0 ≤ A i) {x T : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ monomialDomain A)
    (hT : ∀ i : Fin n, 0 < A i → 0 ≤ T i)
    {B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hB : B.IsPositive) :
    let D := monomialDim A
    ((monomialWeight A T / monomialWeight A x) * B.det) ^ (1 / D) ≤
      (1 / D) * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) B.toLinearMap +
        ∑ i : Fin n, A i * (T i / x i)) := by
  intro D
  have hD : 0 < D := monomialDim_pos hn hA
  have hwx_pos : 0 < monomialWeight A x := monomialWeight_pos_of_mem_monomialDomain hA hx
  have hwT_nn : 0 ≤ monomialWeight A T := monomialWeight_nonneg A T
  have hsym : B.toLinearMap.IsSymmetric := hB.isSymmetric
  have hdet_eq : B.det =
      ∏ i : Fin n, hsym.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ)) i := by
    rw [ContinuousLinearMap.det, hsym.det_eq_prod_eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ))]
    rfl
  have hdet_nn : 0 ≤ B.det := by
    rw [hdet_eq]
    exact Finset.prod_nonneg fun i _ ↦ TauCeti.eigenvalues_nonneg_of_isPositive hB i
  let w : Fin n ⊕ Fin n → ℝ := Sum.elim (fun _ ↦ 1 / D) (fun i ↦ A i / D)
  let z : Fin n ⊕ Fin n → ℝ := Sum.elim
    (fun i ↦ hsym.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ)) i)
    (fun i ↦ if 0 < A i then T i / x i else 1)
  have hw_nn : ∀ s ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)), 0 ≤ w s := by
    rintro (i | i) _ <;> dsimp [w]
    · positivity
    · exact div_nonneg (hA i) hD.le
  have hw_sum : ∑ s ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)), w s = 1 := by
    rw [Fintype.sum_sum_type]
    dsimp [w]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
    rw [show (n : ℝ) * (1 / D) + (∑ i : Fin n, A i) / D = ((n : ℝ) + ∑ i : Fin n, A i) / D by ring,
      ← monomialDim_apply, show monomialDim A = D from rfl, div_self hD.ne']
  have hz_nn : ∀ s ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)), 0 ≤ z s := by
    rintro (i | i) _ <;> dsimp [z]
    · exact TauCeti.eigenvalues_nonneg_of_isPositive hB i
    · split_ifs with hAi
      · exact div_nonneg (hT i hAi) (hx i hAi).le
      · exact zero_le_one
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w z hw_nn hw_sum hz_nn
  have hprod_left : (∏ i : Fin n, z (Sum.inl i) ^ w (Sum.inl i)) = B.det ^ (1 / D) := by
    dsimp [w, z]
    rw [Real.finsetProd_rpow Finset.univ _
      (fun i _ ↦ TauCeti.eigenvalues_nonneg_of_isPositive hB i), ← hdet_eq]
  have hprod_right : (∏ i : Fin n, z (Sum.inr i) ^ w (Sum.inr i)) =
      (monomialWeight A T / monomialWeight A x) ^ (1 / D) := by
    have hratio : monomialWeight A T / monomialWeight A x =
        ∏ i : Fin n, (if 0 < A i then T i / x i else 1) ^ A i := by
      rw [monomialWeight_apply, monomialWeight_apply, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rcases eq_or_lt_of_le (hA i) with h0 | hpos
      · rw [← h0]; simp
      · rw [ite_eq_left hpos, abs_of_nonneg (hT i hpos), abs_of_pos (hx i hpos),
          Real.div_rpow (hT i hpos) (hx i hpos).le]
    have hbase_nn : ∀ j : Fin n, 0 ≤ (if 0 < A j then T j / x j else 1) := fun j ↦ by
      split_ifs with hAj
      · exact div_nonneg (hT j hAj) (hx j hAj).le
      · exact zero_le_one
    rw [hratio, ← Real.finsetProd_rpow Finset.univ _
      (fun j _ ↦ Real.rpow_nonneg (hbase_nn j) _)]
    dsimp [w, z]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [← Real.rpow_mul (hbase_nn j), mul_one_div]
  have hLHS : ∏ s : Fin n ⊕ Fin n, z s ^ w s =
      ((monomialWeight A T / monomialWeight A x) * B.det) ^ (1 / D) := by
    rw [Fintype.prod_sum_type, hprod_left, hprod_right, mul_comm,
      Real.mul_rpow (div_nonneg hwT_nn hwx_pos.le) hdet_nn]
  have hRHS : ∑ s : Fin n ⊕ Fin n, w s * z s =
      (1 / D) * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) B.toLinearMap +
        ∑ i : Fin n, A i * (T i / x i)) := by
    rw [Fintype.sum_sum_type]
    dsimp [w, z]
    rw [← Finset.mul_sum, ← TauCeti.trace_eq_sum_eigenvalues hsym]
    have hsum_A : (∑ i : Fin n, A i / D * (if 0 < A i then T i / x i else 1)) =
        (1 / D) * ∑ i : Fin n, A i * (T i / x i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases eq_or_lt_of_le (hA i) with h0 | hpos
      · rw [← h0]; simp
      · rw [ite_eq_left hpos]; ring
    rw [hsum_A, ← mul_add]
  linarith

/-! ### 2. Smooth power nonlinearity, weight gradient on `monomialDomain A`, and mollification -/

/-- Closed convex cone `{y ∈ ℝⁿ | ∀ i, 0 < A i → 0 ≤ y i}` containing `monomialDomain A`. -/
private def closedMonomialCone {n : ℕ} (A : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∀ i : Fin n, 0 < A i → 0 ≤ y i}

private theorem convex_closedMonomialCone {n : ℕ} (A : Fin n → ℝ) :
    Convex ℝ (closedMonomialCone A) := by
  intro x hx y hy a b ha hb _ i hi
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx i hi)) (mul_nonneg hb (hy i hi))

private theorem isClosed_closedMonomialCone {n : ℕ} (A : Fin n → ℝ) :
    IsClosed (closedMonomialCone A) := by
  have heq : closedMonomialCone A = ⋂ i : Fin n, {y | 0 < A i → 0 ≤ y i} := by
    ext y; simp [closedMonomialCone]
  rw [heq]
  refine isClosed_iInter fun i ↦ ?_
  by_cases hAi : 0 < A i
  · have h1 : {y : EuclideanSpace ℝ (Fin n) | 0 < A i → 0 ≤ y i} = {y | 0 ≤ y i} := by
      ext y; simp [hAi]
    rw [h1]
    exact isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)
  · have h1 : {y : EuclideanSpace ℝ (Fin n) | 0 < A i → 0 ≤ y i} = univ := by
      ext y; simp [hAi]
    rw [h1]
    exact isClosed_univ

private theorem monomialDomain_subset_closedMonomialCone {n : ℕ} (A : Fin n → ℝ) :
    (monomialDomain A : Set (EuclideanSpace ℝ (Fin n))) ⊆ closedMonomialCone A :=
  fun _ hx i hi ↦ (hx i hi).le

/-- Smooth `C¹` power nonlinearity `t ↦ max t 0 ^ q` (`q > 1`). -/
private def posPartRpow (q t : ℝ) : ℝ :=
  max t 0 ^ q

private theorem hasDerivAt_posPartRpow {q : ℝ} (hq : 1 < q) (t : ℝ) :
    HasDerivAt (posPartRpow q) (q * max t 0 ^ (q - 1)) t := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : posPartRpow q =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds ht] with s hs
      rw [posPartRpow, max_eq_right hs.le, Real.zero_rpow (zero_lt_one.trans hq).ne']
    rw [max_eq_right ht.le, Real.zero_rpow hq1.ne', mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, Real.zero_rpow hq1.ne', mul_zero, hasDerivAt_iff_isLittleO]
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    have hδ : 0 < ε ^ (1 / (q - 1)) := Real.rpow_pos_of_pos hε _
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    have h0 : posPartRpow q 0 = 0 := by
      rw [posPartRpow, max_self, Real.zero_rpow (zero_lt_one.trans hq).ne']
    simp only [sub_zero, h0, smul_zero, Real.norm_eq_abs]
    rcases le_or_gt s 0 with hs0 | hs0
    · rw [posPartRpow, max_eq_right hs0, Real.zero_rpow (zero_lt_one.trans hq).ne', abs_zero]
      exact mul_nonneg hε.le (abs_nonneg s)
    · rw [posPartRpow, max_eq_left hs0.le, abs_of_pos (Real.rpow_pos_of_pos hs0 q),
        abs_of_pos hs0, show s ^ q = s ^ (q - 1) * s by
          rw [← Real.rpow_add_one hs0.ne', sub_add_cancel]]
      refine mul_le_mul_of_nonneg_right ?_ hs0.le
      calc s ^ (q - 1) ≤ (ε ^ (1 / (q - 1))) ^ (q - 1) :=
            Real.rpow_le_rpow hs0.le (abs_of_pos hs0 ▸ hs.le) hq1.le
        _ = ε := by rw [← Real.rpow_mul hε.le, one_div_mul_cancel hq1.ne', Real.rpow_one]
  · have hev : posPartRpow q =ᶠ[𝓝 t] fun s ↦ s ^ q := by
      filter_upwards [lt_mem_nhds ht] with s hs
      rw [posPartRpow, max_eq_left hs.le]
    rw [max_eq_left ht.le]
    exact (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).congr_of_eventuallyEq hev

private theorem contDiff_posPartRpow {q : ℝ} (hq : 1 < q) :
    ContDiff ℝ 1 (posPartRpow q) := by
  have hderiv : deriv (posPartRpow q) = fun t ↦ q * max t 0 ^ (q - 1) :=
    funext fun t ↦ (hasDerivAt_posPartRpow hq t).deriv
  rw [contDiff_one_iff_deriv, hderiv]
  exact ⟨fun t ↦ (hasDerivAt_posPartRpow hq t).differentiableAt,
    continuous_const.mul
      ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (sub_pos.mpr hq).le)⟩

/-- Smoothness and explicit gradient of `monomialWeight A` at any `x ∈ monomialDomain A`
(`∀ i, 0 ≤ A i`). -/
private theorem contDiffOn_and_hasGradientAt_monomialWeight {n : ℕ} {A : Fin n → ℝ}
    (hA : ∀ i, 0 ≤ A i) :
    ContDiffOn ℝ 1 (monomialWeight A) (monomialDomain A) ∧
    ∀ x ∈ monomialDomain A,
      HasGradientAt (monomialWeight A)
        (monomialWeight A x •
          ∑ i : Fin n, (A i / x i) • EuclideanSpace.basisFun (Fin n) ℝ i) x := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let fi : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i z ↦ |z i| ^ A i
  have hfi_at : ∀ x ∈ monomialDomain A, ∀ i : Fin n,
      ContDiffAt ℝ 1 (fi i) x ∧
      HasFDerivAt (fi i)
        ((A i / x i * fi i x) • (innerSL ℝ (b i))) x := by
    intro x hx i
    have hproj_cd : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    have hproj_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z i)
        (innerSL ℝ (b i)) x := by
      have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x)
      refine h1.congr_fderiv ?_
      ext v
      change v i = ⟪b i, v⟫_ℝ
      rw [real_inner_comm, EuclideanSpace.inner_basisFun_real]
    rcases eq_or_lt_of_le (hA i) with h0 | hpos
    · have hconst : fi i = fun _ ↦ (1 : ℝ) := by ext z; simp [fi, ← h0]
      rw [hconst, ← h0, zero_div, zero_mul, zero_smul]
      exact ⟨contDiffAt_const, hasFDerivAt_const (1 : ℝ) x⟩
    · have hxi : 0 < x i := hx i hpos
      have hev : fi i =ᶠ[𝓝 x] fun z ↦ (z i) ^ A i := by
        filter_upwards [(PiLp.continuous_apply 2 _ i).tendsto x (lt_mem_nhds hxi)] with z hz
        simp [fi, abs_of_pos hz]
      have hcd_loc : ContDiffAt ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) ↦ (z i) ^ A i) x :=
        (hproj_cd.contDiffAt (x := x)).rpow_const_of_ne hxi.ne'
      have hfd_loc : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (z i) ^ A i)
          ((A i * (x i) ^ (A i - 1)) • innerSL ℝ (b i)) x := by
        exact (Real.hasDerivAt_rpow_const (p := A i) (Or.inl hxi.ne')).comp_hasFDerivAt x hproj_fd
      have hcoef : A i * (x i) ^ (A i - 1) = A i / x i * fi i x := by
        dsimp [fi]
        rw [abs_of_pos hxi, Real.rpow_sub_one hxi.ne']
        ring
      rw [hcoef] at hfd_loc
      exact ⟨hcd_loc.congr_of_eventuallyEq hev, hfd_loc.congr_of_eventuallyEq hev⟩
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hprod : ContDiffAt ℝ 1 (fun z ↦ ∏ i : Fin n, fi i z) x := by
      have hrec : ∀ s : Finset (Fin n),
          ContDiffAt ℝ 1 (fun z ↦ ∏ i ∈ s, fi i z) x := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using (contDiffAt_const (c := (1 : ℝ)))
        | insert j s hj ih =>
          simpa only [Finset.prod_insert hj] using (hfi_at x hx j).1.mul ih
      exact hrec Finset.univ
    exact hprod.contDiffWithinAt
  · have hfd_prod := HasFDerivAt.finsetProd (u := (Finset.univ : Finset (Fin n)))
      (g := fi) (x := x) fun i _ ↦ (hfi_at x hx i).2
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hfd_prod.congr_fderiv ?_
    ext v
    simp only [sum_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
      map_smul, sum_inner, inner_smul_left, RCLike.conj_to_real, innerSL_apply_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have herase : (∏ j ∈ Finset.univ.erase i, fi j x) * fi i x = monomialWeight A x := by
      rw [Finset.prod_erase_mul _ _ (Finset.mem_univ i), monomialWeight_apply]
    calc (∏ j ∈ Finset.univ.erase i, fi j x) * (A i / x i * fi i x * ⟪b i, v⟫_ℝ)
        = ((∏ j ∈ Finset.univ.erase i, fi j x) * fi i x) * (A i / x i * ⟪b i, v⟫_ℝ) := by ring
      _ = _ := by rw [herase]

/-- Given a compactly supported `C¹` function `v : ℝⁿ → ℝ`, regularized test functions `wseq k`
converge to `v` in `L^1` with gradients converging in `L^1`. -/
private theorem exists_testFunction_L1_approx_of_contDiff_one {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv_cd : ContDiff ℝ (1 : ℕ∞) v)
    (hv_supp : HasCompactSupport v) :
    ∃ wseq : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
      Tendsto (fun k ↦ ∫⁻ x : EuclideanSpace ℝ (Fin n), ‖wseq k x - v x‖ₑ) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫⁻ x : EuclideanSpace ℝ (Fin n),
        ‖gradient (wseq k : EuclideanSpace ℝ (Fin n) → ℝ) x - gradient v x‖ₑ) atTop (𝓝 0) := by
  have hex : ∀ k : ℕ, ∃ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
      eLpNorm ((ψ : EuclideanSpace ℝ (Fin n) → ℝ) - v) (ENNReal.ofReal 1) volume ≤
        ENNReal.ofReal (1 / ((k : ℝ) + 1)) ∧
      eLpNorm (gradient (ψ : EuclideanSpace ℝ (Fin n) → ℝ) - gradient v)
        (ENNReal.ofReal 1) volume ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) := fun k ↦
    TauCeti.exists_testFunction_close_in_Lp_and_grad_Lp le_rfl le_rfl (by positivity) hv_cd hv_supp
  choose wseq hwseq using hex
  have hlim_rhs : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨wseq, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
      (fun _ ↦ zero_le) fun k ↦ ?_
    have h1 := (hwseq k).1
    rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm
      ((wseq k).continuous.aestronglyMeasurable.sub hv_cd.continuous.aestronglyMeasurable)] at h1
    simpa only [Pi.sub_apply] using h1
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
      (fun _ ↦ zero_le) fun k ↦ ?_
    have hm_grad : AEStronglyMeasurable
        (gradient (wseq k : EuclideanSpace ℝ (Fin n) → ℝ) - gradient v) volume :=
      (((InnerProductSpace.toDual ℝ _).symm.continuous.comp
        ((wseq k).contDiff.continuous_fderiv (by simp))).sub
        ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
          ((hv_cd.of_le (by simp)).continuous_fderiv one_ne_zero))).aestronglyMeasurable
    have h2 := (hwseq k).2
    rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm hm_grad] at h2
    simpa only [Pi.sub_apply] using h2

/-! ### 3. Mass-transport proof of the Cabré--Ros-Oton inequality for positive parts -/

private theorem gradient_eq_zero_of_notMem_tsupport {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ tsupport f) :
    gradient f x = 0 := by
  have hf0 : fderiv ℝ f x = 0 := by
    by_contra hne
    exact hx (tsupport_fderiv_subset ℝ (subset_tsupport _ (Function.mem_support.mpr hne)))
  simp [gradient, hf0]

private theorem integrable_of_continuous_eq_zero_off {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] {g : EuclideanSpace ℝ (Fin n) → F}
    (hg : Continuous g) {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (h0 : ∀ x ∉ K, g x = 0) : Integrable g volume :=
  hg.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ by
      by_contra hnot; exact Function.mem_support.mp hx (h0 x hnot))

/-- Hölder inequality `∫_D fA * fB ≤ (∫_D fA^p)^(1/p) * (∫_D fB^{p'})^(1/p')` for nonnegative
functions on `D` via `ENNReal.lintegral_mul_le_Lp_mul_Lq`. -/
private theorem setIntegral_mul_le_rpow_mul_rpow {n : ℕ} {p pConj : ℝ}
    (hHolder : p.HolderConjugate pConj) {D : Set (EuclideanSpace ℝ (Fin n))}
    {fA fB : EuclideanSpace ℝ (Fin n) → ℝ}
    (hA_nn : ∀ x, 0 ≤ fA x) (hB_nn : ∀ x, 0 ≤ fB x)
    (hA_meas : AEStronglyMeasurable fA (volume.restrict D))
    (hB_meas : AEStronglyMeasurable fB (volume.restrict D))
    (hAp_int : IntegrableOn (fun x ↦ fA x ^ p) D)
    (hBp_int : IntegrableOn (fun x ↦ fB x ^ pConj) D)
    (hAB_int : IntegrableOn (fun x ↦ fA x * fB x) D) :
    (∫ x in D, fA x * fB x) ≤
      (∫ x in D, fA x ^ p) ^ (1 / p) * (∫ x in D, fB x ^ pConj) ^ (1 / pConj) := by
  have hI_A : 0 ≤ ∫ x in D, fA x ^ p := integral_nonneg fun x ↦ Real.rpow_nonneg (hA_nn x) _
  have hI_B : 0 ≤ ∫ x in D, fB x ^ pConj :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (hB_nn x) _
  rw [← ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (Real.rpow_nonneg hI_A _) (Real.rpow_nonneg hI_B _)),
    ofReal_integral_eq_lintegral_ofReal hAB_int (.of_forall fun x ↦ mul_nonneg (hA_nn x) (hB_nn x)),
    ENNReal.ofReal_mul (Real.rpow_nonneg hI_A _),
    ← ENNReal.ofReal_rpow_of_nonneg hI_A hHolder.one_div_nonneg,
    ← ENNReal.ofReal_rpow_of_nonneg hI_B hHolder.symm.one_div_nonneg,
    ofReal_integral_eq_lintegral_ofReal hAp_int (.of_forall fun x ↦ Real.rpow_nonneg (hA_nn x) _),
    ofReal_integral_eq_lintegral_ofReal hBp_int (.of_forall fun x ↦ Real.rpow_nonneg (hB_nn x) _)]
  simp_rw [ENNReal.ofReal_mul (hA_nn _), ← ENNReal.ofReal_rpow_of_nonneg (hA_nn _) hHolder.nonneg,
    ← ENNReal.ofReal_rpow_of_nonneg (hB_nn _) hHolder.symm.nonneg]
  exact ENNReal.lintegral_mul_le_Lp_mul_Lq _ hHolder hA_meas.aemeasurable.ennreal_ofReal
    hB_meas.aemeasurable.ennreal_ofReal

/-- Core Nguyen optimal-transport inequality for a unit-normalized positive part:
if `u : ℝⁿ → ℝ` is `C¹` with compact support `tsupport u ⊆ monomialDomain A` and
`∫_{monomialDomain A} x^A * max (u x) 0 ^ p* = 1`, then
`monomialSobolevConst A p ^ p ≤ ∫_{x ∈ monomialDomain A | 0 < u x} x^A * ‖∇u x‖ ^ p`. -/
private theorem cabre_ros_oton_normalized_posPart {n : ℕ} (hn : 1 ≤ n) {A : Fin n → ℝ}
    (hA : ∀ i, 0 ≤ A i) {p : ℝ} (hp : 1 < p) (hpD : p < monomialDim A)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cd : ContDiff ℝ 1 u)
    (hu_supp : HasCompactSupport u)
    (hu_tsupp : tsupport u ⊆ monomialDomain A)
    (hnorm : (∫ x in (monomialDomain A : Set (EuclideanSpace ℝ (Fin n))),
      monomialWeight A x * max (u x) 0 ^ monomialConjugate (monomialDim A) p) = 1) :
    monomialSobolevConst A p ^ p ≤
      ∫ x in (monomialDomain A : Set (EuclideanSpace ℝ (Fin n))) ∩ {x | 0 < u x},
        monomialWeight A x * ‖gradient u x‖ ^ p := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  set Ddim := monomialDim A
  set pStar := monomialConjugate Ddim p
  set q := monomialCenvExp Ddim p
  set pConj := p / (p - 1)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hD0 : 0 < Ddim := monomialDim_pos hn hA
  have hDp : 0 < Ddim - p := sub_pos.mpr hpD
  have hpStar0 : 0 < pStar := monomialConjugate_pos hp0 hpD
  have hq1 : 1 < q := one_lt_monomialCenvExp hp hpD
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq1
  have hpConj0 : 0 < pConj := div_pos hp0 hp1
  have hHolder : p.HolderConjugate pConj :=
    Real.holderConjugate_iff.mpr ⟨hp, by dsimp [pConj]; field_simp [hp0.ne', hp1.ne']; ring⟩
  let f : E → ℝ := (monomialDomain A : Set E).indicator fun x ↦
    monomialWeight A x * max (u x) 0 ^ pStar
  let g : E → ℝ := (monomialDomain A : Set E).indicator fun y ↦
    monomialWeight A y * monomialProfile A p y ^ pStar
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦
    indicator_nonneg (fun z _ ↦ mul_nonneg (monomialWeight_nonneg A z)
      (Real.rpow_nonneg (le_max_right _ _) _)) x
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦
    indicator_nonneg (fun z _ ↦ mul_nonneg (monomialWeight_nonneg A z)
      (Real.rpow_nonneg (monomialProfile_pos hn hA hp z).le _)) y
  have hf_cont_global : Continuous fun x : E ↦ monomialWeight A x * max (u x) 0 ^ pStar :=
    (continuous_monomialWeight hA).mul
      (((hu_cd.continuous.max continuous_const).rpow_const fun _ ↦ Or.inr hpStar0.le))
  have hf_eq_global : f = fun x : E ↦ monomialWeight A x * max (u x) 0 ^ pStar := by
    ext x
    dsimp [f]
    by_cases hx : x ∈ monomialDomain A
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      have hux0 : u x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hu_tsupp h)
      rw [hux0, max_self, Real.zero_rpow hpStar0.ne', mul_zero]
  have hf_int : Integrable f volume := by
    rw [hf_eq_global]
    refine Continuous.integrable_of_hasCompactSupport hf_cont_global
      (HasCompactSupport.of_support_subset_isCompact hu_supp fun x hx ↦ ?_)
    rw [Function.mem_support] at hx
    refine subset_tsupport u (Function.mem_support.mpr fun hux0 ↦ hx ?_)
    rw [hux0, max_self, Real.zero_rpow hpStar0.ne', mul_zero]
  have hg_meas : Measurable g :=
    ((continuous_monomialWeight hA).mul
      (((contDiff_monomialProfile A hp).continuous.rpow_const fun _ ↦
        Or.inr hpStar0.le))).measurable.indicator (monomialDomain A).isOpen.measurableSet
  have hg_int : Integrable g volume :=
    (integrable_indicator_iff (monomialDomain A).isOpen.measurableSet).mpr
      (integrableOn_monomialWeight_mul_profile_rpow hn hA hp hpD)
  let μ : Measure E := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  let ν : Measure E := volume.withDensity fun y ↦ ENNReal.ofReal (g y)
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (.of_forall hf_nn),
      integral_indicator (monomialDomain A).isOpen.measurableSet, hnorm, ENNReal.ofReal_one]
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int (.of_forall hg_nn),
      integral_indicator (monomialDomain A).isOpen.measurableSet,
      setIntegral_monomialWeight_mul_profile_rpow hn hA hp hpD, ENNReal.ofReal_one]
  have hμ_ac : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hν_ac : ν ≪ volume := withDensity_absolutelyContinuous _ _
  obtain ⟨φ₀, hconv₀, _, hbot₀, hdiff₀, hlaw₀, _, _, _, _⟩ :=
    TauCeti.exists_mccann_transport_and_rnDeriv_ae_eq hμ_ac hν_ac
  set Kcone : Set E := closedMonomialCone A
  have hKc : Convex ℝ Kcone := convex_closedMonomialCone A
  have hKcl : IsClosed Kcone := isClosed_closedMonomialCone A
  have hνK : ν Kconeᶜ = 0 := by
    rw [withDensity_apply _ hKcl.isOpen_compl.measurableSet,
      setLIntegral_eq_zero_iff hKcl.isOpen_compl.measurableSet hg_meas.ennreal_ofReal]
    refine .of_forall fun y hy ↦ ?_
    have hynot : y ∉ monomialDomain A :=
      fun hyD ↦ hy (monomialDomain_subset_closedMonomialCone A hyD)
    simp [g, indicator_of_notMem hynot]
  obtain ⟨φ, hconv, _, hφ_le_φ₀, hsub_K, hkeep⟩ :=
    TauCeti.exists_le_subdifferential_subset φ₀ hKc hKcl
  have hT₀_K : ∀ᵐ x ∂μ, (∇ fun z ↦ (φ₀ z).toReal) x ∈ Kcone :=
    ae_of_ae_map hlaw₀.aemeasurable (by rw [hlaw₀.map_eq]; exact mem_ae_iff.mpr hνK)
  have hsub_φ : ∀ᵐ x ∂μ,
      (∇ fun z ↦ (φ₀ z).toReal) x ∈ TauCeti.subdifferential (innerₗ E) φ x := by
    filter_upwards [hdiff₀, hT₀_K] with x hx hxK
    exact hkeep x
      ⟨TauCeti.gradient_toReal_mem_subdifferential hconv₀ hbot₀ hx.1.self_of_nhds hx.2, hxK⟩
  have hD_μ : ∀ᵐ x ∂μ, x ∈ interior {z : E | φ z ≠ ⊤} := by
    filter_upwards [hdiff₀] with x hx
    exact mem_interior_iff_mem_nhds.mpr
      (hx.1.mono fun z hz ↦ ne_top_of_le_ne_top hz (hφ_le_φ₀ z))
  have hbot : ∀ x, φ x ≠ ⊥ := by
    have : (ae μ).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero μ)
    obtain ⟨_, hx₀⟩ := hsub_φ.exists
    exact TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ E) hx₀
  have hgrad_eq : (∇ fun z ↦ (φ z).toReal) =ᵐ[μ] ∇ fun z ↦ (φ₀ z).toReal := by
    filter_upwards [hμ_ac.ae_le
      (TauCeti.ae_eventually_ne_top_and_differentiableAt_toReal hconv hbot), hD_μ, hsub_φ]
      with x hx hxD hxs
    have hdom : ∀ᶠ z in 𝓝 x, φ z ≠ ⊤ := mem_interior_iff_mem_nhds.mp hxD
    exact TauCeti.gradient_toReal_eq_of_mem_subdifferential hxs hdom (hx hdom.self_of_nhds).2
  have hlaw : HasLaw (∇ fun z ↦ (φ z).toReal) ν μ := hlaw₀.congr hgrad_eq
  have hMA : TauCeti.mongeAmpereMeasure ν φ = μ :=
    ((TauCeti.hasLaw_gradient_and_ae_ne_top_iff_mongeAmpereMeasure_eq_and_ae_mem_subgradientImage
      hconv hbot hμ_ac hν_ac).mp ⟨hlaw, hD_μ.mono fun _ hx ↦ interior_subset hx⟩).1
  obtain ⟨H, hH, -⟩ :=
    TauCeti.exists_mongeAmpereMeasure_eq_singularPart_add_withDensity volume hconv hbot
  have hrn := TauCeti.rnDeriv_ae_eq_indicator_ofReal_det_mul_rnDeriv_of_mongeAmpereMeasure_eq
    volume hconv hbot
    (by filter_upwards [hH] with x hx hxD; exact ⟨_, (hx (interior_subset hxD)).2⟩)
    hν_ac hMA
  set D : Set E := interior {z : E | φ z ≠ ⊤}
  set F : E → ℝ := fun z ↦ (φ z).toReal
  set T : E → E := gradient F
  have hD_open : IsOpen D := isOpen_interior
  have hF_weak : TauCeti.HasWeakFDerivOn volume ⟨D, hD_open⟩ F (fderiv ℝ F) :=
    (((TauCeti.convexOn_toReal hconv hbot).subset interior_subset
      (TauCeti.convex_setOf_ne_top hconv).interior).locallyLipschitzOn
        hD_open).hasWeakFDerivOn_fderiv
  have hT_meas_D : AEStronglyMeasurable T (volume.restrict D) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_aestronglyMeasurable
      hF_weak.locallyIntegrableOn_deriv.aestronglyMeasurable
  have hT_Kcone_ae : ∀ᵐ x ∂volume.restrict D, ∀ i : Fin n, 0 < A i → 0 ≤ (T x) i := by
    rw [ae_restrict_iff' hD_open.measurableSet]
    filter_upwards [TauCeti.ae_eventually_ne_top_and_differentiableAt_toReal hconv hbot]
      with x hx hxD
    have hmem_sub : T x ∈ TauCeti.subdifferential (innerₗ E) φ x :=
      TauCeti.gradient_toReal_mem_subdifferential hconv hbot (interior_subset hxD)
        (hx (interior_subset hxD)).2
    exact hsub_K x hmem_sub
  have hμ_rn : μ.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (f x) :=
    Measure.rnDeriv_withDensity₀ volume hf_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hν_rn : ν.rnDeriv volume =ᵐ[volume] fun y ↦ ENNReal.ofReal (g y) :=
    Measure.rnDeriv_withDensity₀ volume hg_meas.ennreal_ofReal.aemeasurable
  have hf_zero_compl : ∀ᵐ x : E, x ∉ D → f x = 0 := by
    rw [ae_withDensity_iff' hf_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal] at hD_μ
    refine hD_μ.mono fun x hx hxnotD ↦ ?_
    by_contra hne
    exact hxnotD (hx (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (hf_nn x) (Ne.symm hne))).ne')
  have hMA_pos : ∀ᵐ x ∂volume.restrict D, 0 < f x → f x = (H x).det * g (T x) := by
    have hμmap : ∀ᵐ y ∂μ.map T, ν.rnDeriv volume y = ENNReal.ofReal (g y) := by
      rw [hlaw.map_eq]; exact hν_ac hν_rn
    have hν_rn_T_μ : ∀ᵐ x ∂μ, ν.rnDeriv volume (T x) = ENNReal.ofReal (g (T x)) :=
      ae_of_ae_map (p := fun y ↦ ν.rnDeriv volume y = ENNReal.ofReal (g y))
        hlaw.aemeasurable hμmap
    rw [ae_withDensity_iff' hf_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal] at hν_rn_T_μ
    rw [ae_restrict_iff' hD_open.measurableSet]
    filter_upwards [hμ_rn, hrn, hH, hν_rn_T_μ] with x hμx hrnx hHx hνx hxD hfx_pos
    have hHpos : (H x).IsPositive := (hHx (interior_subset hxD)).1
    have hdet_nn : 0 ≤ (H x).det := by
      rw [ContinuousLinearMap.det,
        hHpos.isSymmetric.det_eq_prod_eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ))]
      exact Finset.prod_nonneg fun i _ ↦ TauCeti.eigenvalues_nonneg_of_isPositive hHpos i
    have h1 : ENNReal.ofReal (f x) = ENNReal.ofReal (H x).det * ENNReal.ofReal (g (T x)) := by
      rw [← hμx, hrnx, indicator_of_mem hxD, hνx (ENNReal.ofReal_pos.mpr hfx_pos).ne']
    rw [← ENNReal.ofReal_mul hdet_nn] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff hfx_pos.le (mul_nonneg hdet_nn (hg_nn _))).mp h1
  have hlpush : ∀ {ψ : E → ℝ}, (∀ y, 0 ≤ ψ y) → Measurable ψ →
      ∫⁻ x in D, ENNReal.ofReal (f x * ψ (T x)) =
        ∫⁻ y : E, ENNReal.ofReal (g y * ψ y) := fun {ψ} hψ_nn hψ_m ↦ by
    have h1 : ∫⁻ x in D, ENNReal.ofReal (f x * ψ (T x)) =
        ∫⁻ x : E, ENNReal.ofReal (f x) * ENNReal.ofReal (ψ (T x)) := by
      rw [← lintegral_indicator hD_open.measurableSet]
      refine lintegral_congr_ae (hf_zero_compl.mono fun x hx ↦ ?_)
      by_cases hxD : x ∈ D
      · rw [indicator_of_mem hxD, ENNReal.ofReal_mul (hf_nn x)]
      · rw [indicator_of_notMem hxD]; dsimp only
        rw [hx hxD, ENNReal.ofReal_zero, zero_mul]
    have h2 : ∫⁻ x : E, ENNReal.ofReal (f x) * ENNReal.ofReal (ψ (T x)) =
        ∫⁻ y : E, ENNReal.ofReal (g y) * ENNReal.ofReal (ψ y) := by
      calc ∫⁻ x : E, ENNReal.ofReal (f x) * ENNReal.ofReal (ψ (T x))
          = ∫⁻ x : E, ENNReal.ofReal (ψ (T x)) ∂μ :=
            (lintegral_withDensity_eq_lintegral_mul₀'
              hf_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
              (hψ_m.ennreal_ofReal.comp_aemeasurable hlaw.aemeasurable)).symm
        _ = ∫⁻ y : E, ENNReal.ofReal (ψ y) ∂μ.map T :=
            (lintegral_map' hψ_m.ennreal_ofReal.aemeasurable hlaw.aemeasurable).symm
        _ = ∫⁻ y : E, ENNReal.ofReal (ψ y) ∂ν := by rw [hlaw.map_eq]
        _ = ∫⁻ y : E, ENNReal.ofReal (g y) * ENNReal.ofReal (ψ y) :=
            lintegral_withDensity_eq_lintegral_mul₀' hg_meas.ennreal_ofReal.aemeasurable
              hψ_m.ennreal_ofReal.aemeasurable
    exact h1.trans (h2.trans (lintegral_congr fun y ↦ (ENNReal.ofReal_mul (hg_nn y)).symm))
  let v : E → ℝ := fun x ↦ monomialWeight A x * posPartRpow q (u x)
  have hv_nn : ∀ x, 0 ≤ v x := fun x ↦
    mul_nonneg (monomialWeight_nonneg A x) (Real.rpow_nonneg (le_max_right _ _) _)
  have hv_supp : HasCompactSupport v := by
    refine HasCompactSupport.of_support_subset_isCompact hu_supp fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    refine subset_tsupport u (Function.mem_support.mpr fun hux0 ↦ hx ?_)
    simp [v, posPartRpow, hux0, Real.zero_rpow hq0.ne']
  have hv_tsupp : tsupport v ⊆ monomialDomain A :=
    (closure_mono fun x hx ↦ Function.mem_support.mpr fun hux0 ↦
      Function.mem_support.mp hx (by simp [v, posPartRpow, hux0, Real.zero_rpow hq0.ne'])).trans
      hu_tsupp
  obtain ⟨hw_cdOn, hw_gradAt⟩ := contDiffOn_and_hasGradientAt_monomialWeight hA
  have hv_cd : ContDiff ℝ (1 : ℕ∞) v := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ monomialDomain A
    · have hw_cdAt : ContDiffAt ℝ 1 (monomialWeight A) x :=
        (hw_cdOn x hx).contDiffAt ((monomialDomain A).isOpen.mem_nhds hx)
      have hpos_cdAt : ContDiffAt ℝ 1 (fun z ↦ posPartRpow q (u z)) x :=
        ((contDiff_posPartRpow hq1).comp hu_cd).contDiffAt
      exact hw_cdAt.mul hpos_cdAt
    · have hnot : x ∉ tsupport u := fun h ↦ hx (hu_tsupp h)
      have hev : v =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hnot] with z hz
        have huz0 : u z = 0 := image_eq_zero_of_notMem_tsupport hz
        simp [v, posPartRpow, huz0, Real.zero_rpow hq0.ne']
      exact contDiffAt_const.congr_of_eventuallyEq hev
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hv_grad_eq : ∀ x : E,
      gradient v x =
        if x ∈ monomialDomain A then
          posPartRpow q (u x) •
            (monomialWeight A x • ∑ i : Fin n, (A i / x i) • b i) +
          (monomialWeight A x * (q * max (u x) 0 ^ (q - 1))) • gradient u x
        else 0 := fun x ↦ by
    by_cases hx : x ∈ monomialDomain A
    · rw [ite_eq_left hx]
      have hg1 := hw_gradAt x hx
      have hg2 : HasGradientAt (fun z ↦ posPartRpow q (u z))
          ((q * max (u x) 0 ^ (q - 1)) • gradient u x) x := by
        rw [hasGradientAt_iff_hasFDerivAt]
        have hd1 := (hu_cd.differentiable one_ne_zero x).hasGradientAt.hasFDerivAt
        have hd2 := hasDerivAt_posPartRpow hq1 (u x)
        refine (hd2.comp_hasFDerivAt x hd1).congr_fderiv ?_
        ext w; simp
      have hmul : HasGradientAt v
          (posPartRpow q (u x) •
            (monomialWeight A x • ∑ i : Fin n, (A i / x i) • b i) +
          monomialWeight A x • ((q * max (u x) 0 ^ (q - 1)) • gradient u x)) x := by
        rw [hasGradientAt_iff_hasFDerivAt] at hg1 hg2 ⊢
        refine (hg1.mul hg2).congr_fderiv ?_
        ext w; dsimp only [E, b]; simp; ring
      rw [hmul.gradient, smul_smul (monomialWeight A x)]
    · rw [ite_eq_right hx]
      exact gradient_eq_zero_of_notMem_tsupport fun h ↦ hx (hv_tsupp h)
  have hv_zero_of_f : ∀ x : E, f x = 0 → v x = 0 := fun x hfx ↦ by
    rw [hf_eq_global] at hfx
    by_cases hxDom : x ∈ monomialDomain A
    · have hwx := monomialWeight_pos_of_mem_monomialDomain hA hxDom
      have hm0 : max (u x) 0 = 0 := by
        rcases mul_eq_zero.mp hfx with hw0 | hp0'
        · exact absurd hw0 hwx.ne'
        · by_contra hne
          exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (le_max_right _ _) (Ne.symm hne)) _).ne' hp0'
      simp [v, posPartRpow, hm0, Real.zero_rpow hq0.ne']
    · simp [v, posPartRpow, image_eq_zero_of_notMem_tsupport fun h ↦ hxDom (hu_tsupp h),
        Real.zero_rpow hq0.ne']
  have hv_zero_compl : ∀ᵐ x : E, x ∉ D → v x = 0 :=
    hf_zero_compl.mono fun x hx hxnotD ↦ hv_zero_of_f x (hx hxnotD)
  obtain ⟨hprof_q_int, hprof_q_eq⟩ :=
    setIntegral_monomialWeight_mul_profile_rpow_cenvExp hn hA hp hpD
  obtain ⟨hprof_mom_int, _⟩ :=
    setIntegral_monomialWeight_mul_profile_rpow_mul_norm hn hA hp hpD
  have hdet_ident : ∀ᵐ x ∂volume.restrict D,
      v x * ((if x ∈ monomialDomain A then monomialWeight A (T x) / monomialWeight A x else 0) *
        (H x).det) ^ (1 / Ddim) =
        f x * monomialProfile A p (T x) ^ (-pStar / Ddim) := by
    filter_upwards [hMA_pos] with x hMAx
    rcases eq_or_lt_of_le (hf_nn x) with hfx0 | hfx_pos
    · rw [← hfx0, hv_zero_of_f x hfx0.symm, zero_mul, zero_mul]
    · have hxDom : x ∈ monomialDomain A := by
        by_contra hnot; simp [f, indicator_of_notMem hnot] at hfx_pos
      have hwx_pos : 0 < monomialWeight A x := monomialWeight_pos_of_mem_monomialDomain hA hxDom
      have hm_pos : 0 < max (u x) 0 := by
        by_contra hle; push Not at hle
        simp [f, indicator_of_mem hxDom, le_antisymm hle (le_max_right _ _),
          Real.zero_rpow hpStar0.ne'] at hfx_pos
      have hMA_eq := hMAx hfx_pos
      have hgTx_pos : 0 < g (T x) := by
        by_contra hle; push Not at hle
        rw [le_antisymm hle (hg_nn _), mul_zero] at hMA_eq; linarith
      have hTxDom : T x ∈ monomialDomain A := by
        by_contra hnot; simp [g, indicator_of_notMem hnot] at hgTx_pos
      have hwT_pos : 0 < monomialWeight A (T x) :=
        monomialWeight_pos_of_mem_monomialDomain hA hTxDom
      have hprof_pos : 0 < monomialProfile A p (T x) := monomialProfile_pos hn hA hp (T x)
      have hgTx_val : g (T x) = monomialWeight A (T x) * monomialProfile A p (T x) ^ pStar :=
        indicator_of_mem hTxDom _
      have hfx_val : f x = monomialWeight A x * max (u x) 0 ^ pStar := indicator_of_mem hxDom _
      rw [ite_eq_left hxDom]
      have hprod_eq : monomialWeight A (T x) / monomialWeight A x * (H x).det =
          max (u x) 0 ^ pStar * monomialProfile A p (T x) ^ (-pStar) := by
        rw [(eq_div_iff hgTx_pos.ne').mpr hMA_eq.symm, hfx_val, hgTx_val,
          Real.rpow_neg hprof_pos.le]
        field_simp [hwx_pos.ne', hwT_pos.ne', (Real.rpow_pos_of_pos hprof_pos pStar).ne']
      rw [hprod_eq, Real.mul_rpow (Real.rpow_nonneg hm_pos.le _) (Real.rpow_nonneg hprof_pos.le _),
        ← Real.rpow_mul hm_pos.le, ← Real.rpow_mul hprof_pos.le,
        show -pStar * (1 / Ddim) = -pStar / Ddim by ring]
      dsimp only [v, posPartRpow]
      have hexp_sum : max (u x) 0 ^ q * max (u x) 0 ^ (pStar * (1 / Ddim)) =
          max (u x) 0 ^ pStar := by
        rw [← Real.rpow_add hm_pos, mul_one_div, monomialCenvExp_add_div_dim hD0 hpD]
      rw [hfx_val, show monomialWeight A x * max (u x) 0 ^ q *
          (max (u x) 0 ^ (pStar * (1 / Ddim)) * monomialProfile A p (T x) ^ (-pStar / Ddim)) =
          monomialWeight A x * (max (u x) 0 ^ q * max (u x) 0 ^ (pStar * (1 / Ddim))) *
            monomialProfile A p (T x) ^ (-pStar / Ddim) by ring, hexp_sum]
  have hU_cont : Continuous fun y : E ↦ monomialProfile A p y ^ (-pStar / Ddim) :=
    (contDiff_monomialProfile A hp).continuous.rpow_const fun y ↦
      Or.inl (monomialProfile_pos hn hA hp y).ne'
  have hLHS_lint : ∫⁻ x in D, ENNReal.ofReal
      (v x * ((if x ∈ monomialDomain A then monomialWeight A (T x) / monomialWeight A x else 0) *
        (H x).det) ^ (1 / Ddim)) =
      ENNReal.ofReal (∫ y in (monomialDomain A : Set E),
        monomialWeight A y * monomialProfile A p y ^ q) := by
    rw [lintegral_congr_ae (hdet_ident.mono fun x hx ↦ congrArg ENNReal.ofReal hx),
      hlpush (fun y ↦ Real.rpow_nonneg (monomialProfile_pos hn hA hp y).le _) hU_cont.measurable,
      ofReal_integral_eq_lintegral_ofReal hprof_q_int
        (.of_forall fun y ↦ mul_nonneg (monomialWeight_nonneg A y)
          (Real.rpow_nonneg (monomialProfile_pos hn hA hp y).le _)),
      ← lintegral_indicator (monomialDomain A).isOpen.measurableSet]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ monomialDomain A
    · dsimp only [g]
      rw [indicator_of_mem hy, indicator_of_mem hy]
      congr 1
      rw [mul_assoc, ← Real.rpow_add (monomialProfile_pos hn hA hp y)]
      congr 2
      have hadd := monomialCenvExp_add_div_dim hD0 hpD
      change pStar + -pStar / Ddim = q
      linarith [show pStar / Ddim + -pStar / Ddim = 0 by ring]
    · dsimp only [g]
      rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_mul, ENNReal.ofReal_zero]
  let lhsFn : E → ℝ := fun x ↦
    v x * ((if x ∈ monomialDomain A then monomialWeight A (T x) / monomialWeight A x else 0) *
      (H x).det) ^ (1 / Ddim)
  have hlhs_meas : AEStronglyMeasurable lhsFn (volume.restrict D) :=
    (hf_int.aestronglyMeasurable.restrict.mul (hU_cont.comp_aestronglyMeasurable hT_meas_D)).congr
      (hdet_ident.mono fun _ hx ↦ hx.symm)
  have hlhs_nn : 0 ≤ᵐ[volume.restrict D] lhsFn :=
    hdet_ident.mono fun x hx ↦ by
      dsimp only [lhsFn]; rw [hx]
      exact mul_nonneg (hf_nn x) (Real.rpow_nonneg (monomialProfile_pos hn hA hp _).le _)
  have hlhs_int : IntegrableOn lhsFn D :=
    ⟨hlhs_meas, (hasFiniteIntegral_iff_ofReal hlhs_nn).mpr
      (hLHS_lint.trans_lt ENNReal.ofReal_lt_top)⟩
  have hlhs_val : (∫ x in D, lhsFn x) =
      ∫ y in (monomialDomain A : Set E), monomialWeight A y * monomialProfile A p y ^ q := by
    rw [integral_eq_lintegral_of_nonneg_ae hlhs_nn hlhs_meas, hLHS_lint,
      ENNReal.toReal_ofReal (integral_nonneg fun y ↦ mul_nonneg (monomialWeight_nonneg A y)
        (Real.rpow_nonneg (monomialProfile_pos hn hA hp y).le _))]
  let fB : E → ℝ := fun x ↦ monomialWeight A x ^ (1 / pConj) * max (u x) 0 ^ (q - 1) * ‖T x‖
  have hfB_nn : ∀ x, 0 ≤ fB x := fun x ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (monomialWeight_nonneg A x) _)
      (Real.rpow_nonneg (le_max_right _ _) _)) (norm_nonneg _)
  have hfB_pow_eq : ∀ x : E, fB x ^ pConj = f x * ‖T x‖ ^ pConj := fun x ↦ by
    dsimp only [fB]
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (monomialWeight_nonneg A x) _)
        (Real.rpow_nonneg (le_max_right _ _) _)) (norm_nonneg _),
      Real.mul_rpow (Real.rpow_nonneg (monomialWeight_nonneg A x) _)
        (Real.rpow_nonneg (le_max_right _ _) _),
      ← Real.rpow_mul (monomialWeight_nonneg A x), one_div_mul_cancel hpConj0.ne', Real.rpow_one,
      ← Real.rpow_mul (le_max_right _ _),
      show (q - 1) * pConj = pStar from monomialCenvExp_sub_one_mul_conj hp hpD, hf_eq_global]
  have hfB_lint : ∫⁻ x in D, ENNReal.ofReal (fB x ^ pConj) =
      ENNReal.ofReal (∫ y in (monomialDomain A : Set E),
        monomialWeight A y * monomialProfile A p y ^ pStar * ‖y‖ ^ pConj) := by
    simp_rw [hfB_pow_eq]
    rw [hlpush (fun y ↦ Real.rpow_nonneg (norm_nonneg y) _)
        ((continuous_norm.rpow_const fun _ ↦ Or.inr hpConj0.le).measurable),
      ofReal_integral_eq_lintegral_ofReal hprof_mom_int
        (.of_forall fun y ↦ mul_nonneg (mul_nonneg (monomialWeight_nonneg A y)
          (Real.rpow_nonneg (monomialProfile_pos hn hA hp y).le _))
          (Real.rpow_nonneg (norm_nonneg y) _)),
      ← lintegral_indicator (monomialDomain A).isOpen.measurableSet]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ monomialDomain A
    · dsimp only [g]; rw [indicator_of_mem hy, indicator_of_mem hy, mul_assoc]
    · dsimp only [g]
      rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_mul, ENNReal.ofReal_zero]
  have hfB_meas_D : AEStronglyMeasurable fB (volume.restrict D) :=
    ((((continuous_monomialWeight hA).rpow_const fun _ ↦ Or.inr (by positivity)).mul
      ((hu_cd.continuous.max continuous_const).rpow_const
        fun _ ↦ Or.inr hq1_pos.le)).aestronglyMeasurable.restrict).mul hT_meas_D.norm
  have hfBp_meas_D : AEStronglyMeasurable (fun x ↦ fB x ^ pConj) (volume.restrict D) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hpConj0.le).comp_aestronglyMeasurable hfB_meas_D
  have hfBp_int_D : IntegrableOn (fun x ↦ fB x ^ pConj) D :=
    ⟨hfBp_meas_D, by
      rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦ Real.rpow_nonneg (hfB_nn x) _), hfB_lint]
      exact ENNReal.ofReal_lt_top⟩
  have hfBp_val : (∫ x in D, fB x ^ pConj) =
      ∫ y in (monomialDomain A : Set E),
        monomialWeight A y * monomialProfile A p y ^ pStar * ‖y‖ ^ pConj := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ Real.rpow_nonneg (hfB_nn x) _)
        hfBp_meas_D, hfB_lint,
      ENNReal.toReal_ofReal (integral_nonneg fun y ↦ mul_nonneg (mul_nonneg
        (monomialWeight_nonneg A y) (Real.rpow_nonneg (monomialProfile_pos hn hA hp y).le _))
        (Real.rpow_nonneg (norm_nonneg y) _))]
  let Spos : Set E := (monomialDomain A : Set E) ∩ {x | 0 < u x}
  have hSpos_meas : MeasurableSet Spos :=
    (monomialDomain A).isOpen.measurableSet.inter
      (isOpen_lt continuous_const hu_cd.continuous).measurableSet
  let fA : E → ℝ := Spos.indicator fun x ↦ monomialWeight A x ^ (1 / p) * ‖gradient u x‖
  have hfA_nn : ∀ x, 0 ≤ fA x := fun x ↦
    indicator_nonneg (fun z _ ↦ mul_nonneg (Real.rpow_nonneg (monomialWeight_nonneg A z) _)
      (norm_nonneg _)) x
  have hgradu_cont : Continuous (gradient u) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hu_cd.continuous_fderiv one_ne_zero)
  have hgradu_int : Integrable (fun x : E ↦ monomialWeight A x * ‖gradient u x‖ ^ p) volume :=
    integrable_of_continuous_eq_zero_off
      ((continuous_monomialWeight hA).mul (hgradu_cont.norm.rpow_const fun _ ↦ Or.inr hp0.le))
      hu_supp fun x hx ↦ by
        simp [gradient_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp0.ne']
  have hfA_meas : Measurable fA :=
    (((continuous_monomialWeight hA).rpow_const fun _ ↦ Or.inr (by positivity)).mul
      hgradu_cont.norm).measurable.indicator hSpos_meas
  have hfAp_int_all : Integrable (fun x ↦ fA x ^ p) volume := by
    refine hgradu_int.mono' (hfA_meas.pow_const p).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hfA_nn x) _)]
    dsimp only [fA]
    by_cases hx : x ∈ Spos
    · rw [indicator_of_mem hx,
        Real.mul_rpow (Real.rpow_nonneg (monomialWeight_nonneg A x) _) (norm_nonneg _),
        ← Real.rpow_mul (monomialWeight_nonneg A x), one_div_mul_cancel hp0.ne', Real.rpow_one]
    · rw [indicator_of_notMem hx, Real.zero_rpow hp0.ne']
      exact mul_nonneg (monomialWeight_nonneg A x) (Real.rpow_nonneg (norm_nonneg _) _)
  have hfAp_int_D : IntegrableOn (fun x ↦ fA x ^ p) D := hfAp_int_all.integrableOn
  have hfAB_int_D : IntegrableOn (fun x ↦ fA x * fB x) D :=
    ((hfAp_int_D.div_const p).add (hfBp_int_D.div_const pConj)).mono'
      (hfA_meas.aestronglyMeasurable.restrict.mul hfB_meas_D) (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hfA_nn x) (hfB_nn x))]
        exact Real.young_inequality_of_nonneg (hfA_nn x) (hfB_nn x) hHolder)
  have hm_vec : Measurable fun x : E ↦ ∑ i : Fin n, (A i / x i) • b i :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_const.div (PiLp.continuous_apply 2 _ i).measurable).smul_const (b i)
  let fW : E → ℝ := Spos.indicator fun x ↦
    monomialWeight A x ^ (1 / p) * max (u x) 0 * ‖∑ i : Fin n, (A i / x i) • b i‖
  have hfW_nn : ∀ x, 0 ≤ fW x := fun x ↦
    indicator_nonneg (fun z _ ↦ mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (monomialWeight_nonneg A z) _) (le_max_right _ _))
      (norm_nonneg _)) x
  have hfW_meas : Measurable fW :=
    ((((continuous_monomialWeight hA).rpow_const fun _ ↦ Or.inr (by positivity)).mul
      (hu_cd.continuous.max continuous_const)).measurable.mul hm_vec.norm).indicator hSpos_meas
  have hfWp_int_all : Integrable (fun x ↦ fW x ^ p) volume := by
    let wCont : E → ℝ := fun x ↦ monomialWeight A x ^ (1 / p) * max (u x) 0 *
      ‖∑ i : Fin n, (if 0 < A i then A i / x i else 0) • b i‖
    have hwCont_on : ContinuousOn wCont (tsupport u) := by
      refine (((continuous_monomialWeight hA).rpow_const fun _ ↦ Or.inr (by positivity)).mul
        (hu_cd.continuous.max continuous_const)).continuousOn.mul ?_
      refine (continuousOn_finsetSum Finset.univ fun i _ ↦ ?_).norm
      by_cases hAi : 0 < A i
      · simp only [hAi, ↓reduceIte]
        exact (continuousOn_const.div (PiLp.continuous_apply 2 _ i).continuousOn
          fun x hx ↦ (hu_tsupp hx i hAi).ne').smul continuousOn_const
      · simp only [hAi, ↓reduceIte, zero_smul]; exact continuousOn_const
    obtain ⟨Mw, hMw⟩ := hu_supp.exists_bound_of_continuousOn hwCont_on
    have hdom : Integrable ((tsupport u).indicator fun _ : E ↦ (max Mw 0) ^ p) volume :=
      (integrable_indicator_iff (isClosed_tsupport u).measurableSet).mpr
        (integrableOn_const hu_supp.measure_lt_top.ne)
    refine hdom.mono' (hfW_meas.pow_const p).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hfW_nn x) _)]
    by_cases hxS : x ∈ tsupport u
    · rw [indicator_of_mem hxS]
      refine Real.rpow_le_rpow (hfW_nn x) ?_ hp0.le
      dsimp only [fW]
      by_cases hxP : x ∈ Spos
      · rw [indicator_of_mem hxP]
        have hsum_eq : (∑ i : Fin n, (A i / x i) • b i) =
            ∑ i : Fin n, (if 0 < A i then A i / x i else 0) • b i :=
          Finset.sum_congr rfl fun i _ ↦ by
            rcases eq_or_lt_of_le (hA i) with h0 | hpos
            · rw [← h0, zero_div, ite_eq_right (lt_irrefl 0)]
            · rw [ite_eq_left hpos]
        rw [hsum_eq]
        exact ((le_abs_self (wCont x)).trans (by simpa [Real.norm_eq_abs] using hMw x hxS)).trans
          (le_max_left _ _)
      · rw [indicator_of_notMem hxP]; exact le_max_right _ _
    · have hux0 : u x = 0 := image_eq_zero_of_notMem_tsupport hxS
      have hxnotP : x ∉ Spos := fun h ↦ by have : 0 < u x := h.2; linarith
      simp [hxS, fW, indicator_of_notMem hxnotP, Real.zero_rpow hp0.ne']
  have hfWB_int_D : IntegrableOn (fun x ↦ fW x * fB x) D :=
    ((hfWp_int_all.integrableOn.div_const p).add (hfBp_int_D.div_const pConj)).mono'
      (hfW_meas.aestronglyMeasurable.restrict.mul hfB_meas_D) (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hfW_nn x) (hfB_nn x))]
        exact Real.young_inequality_of_nonneg (hfW_nn x) (hfB_nn x) hHolder)
  have hw_split : ∀ x : E,
      monomialWeight A x ^ (1 / p) * monomialWeight A x ^ (1 / pConj) = monomialWeight A x :=
    fun x ↦ by
      rcases eq_or_lt_of_le (monomialWeight_nonneg A x) with hw0 | hw_pos
      · rw [← hw0, Real.zero_rpow (one_div_ne_zero hp0.ne'), zero_mul]
      · rw [← Real.rpow_add hw_pos, show 1 / p + 1 / pConj = 1 by
          simpa [one_div] using hHolder.inv_add_inv_eq_one, Real.rpow_one]
  have hq_split : ∀ x : E, 0 < u x →
      posPartRpow q (u x) = max (u x) 0 * max (u x) 0 ^ (q - 1) := fun x hux ↦ by
    dsimp [posPartRpow]
    rw [← Real.rpow_one_add' (lt_of_lt_of_le hux (le_max_left _ _)).le (by linarith)]
    congr 1; ring
  have hmDv : Continuous (gradient v) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((hv_cd.of_le (by simp)).continuous_fderiv one_ne_zero)
  have hDvT_int_D : IntegrableOn (fun x ↦ ‖gradient v x‖ * ‖T x‖) D := by
    refine (hfWB_int_D.add (hfAB_int_D.const_mul q)).mono'
      (hmDv.norm.aestronglyMeasurable.restrict.mul hT_meas_D.norm) (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), hv_grad_eq x]
    by_cases hxDom : x ∈ monomialDomain A
    · rw [ite_eq_left hxDom]
      by_cases hux : 0 < u x
      · have hxP : x ∈ Spos := ⟨hxDom, hux⟩
        have htri : ‖posPartRpow q (u x) •
              (monomialWeight A x • ∑ i : Fin n, (A i / x i) • b i) +
            (monomialWeight A x * (q * max (u x) 0 ^ (q - 1))) • gradient u x‖ ≤
            posPartRpow q (u x) * monomialWeight A x * ‖∑ i : Fin n, (A i / x i) • b i‖ +
              monomialWeight A x * (q * max (u x) 0 ^ (q - 1)) * ‖gradient u x‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · dsimp only [posPartRpow]
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _),
              Real.norm_of_nonneg (monomialWeight_nonneg A x), mul_assoc]
          · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (monomialWeight_nonneg A x)
              (mul_nonneg hq0.le (Real.rpow_nonneg (le_max_right _ _) _)))]
        refine (mul_le_mul_of_nonneg_right htri (norm_nonneg _)).trans_eq ?_
        rw [Pi.add_apply, hq_split x hux, ← hw_split x]
        dsimp only [fW, fA, fB]; rw [indicator_of_mem hxP, indicator_of_mem hxP]; ring
      · have hxnotP : x ∉ Spos := fun h ↦ hux h.2
        have hm0 : max (u x) 0 = 0 := max_eq_right (not_lt.mp hux)
        have hp0' : posPartRpow q (u x) = 0 := by simp [posPartRpow, hm0, Real.zero_rpow hq0.ne']
        simp [hp0', hm0, Real.zero_rpow hq1_pos.ne', fW, fA, indicator_of_notMem hxnotP]
    · rw [ite_eq_right hxDom, norm_zero, zero_mul]
      exact add_nonneg (mul_nonneg (hfW_nn x) (hfB_nn x))
        (mul_nonneg hq0.le (mul_nonneg (hfA_nn x) (hfB_nn x)))
  obtain ⟨wseq, hw_lim, hDw_lim⟩ := exists_testFunction_L1_approx_of_contDiff_one hv_cd hv_supp
  have hv_int_1 : Integrable (fun x : E ↦ |v x| ^ (1 : ℝ)) volume := by
    simpa using hv_cd.continuous.integrable_of_hasCompactSupport hv_supp |>.abs
  have hDv_int : Integrable (gradient v) volume :=
    integrable_of_continuous_eq_zero_off hmDv hv_supp fun _ ↦ gradient_eq_zero_of_notMem_tsupport
  have hw_lim1 : Tendsto (fun k ↦ ∫⁻ x : E, ‖wseq k x - v x‖ₑ ^ (1 : ℝ)) atTop (𝓝 0) := by
    simpa using hw_lim
  obtain ⟨hvtr_int, hibp_le, _⟩ := TauCeti.alexandrov_trace_ibp hconv hbot hH le_rfl
    hv_cd.continuous.aestronglyMeasurable hv_int_1 hDv_int hw_lim1 hDw_lim
    (.of_forall hv_nn) hv_zero_compl hDvT_int_D b
  let logFn : E → ℝ := (monomialDomain A : Set E).indicator fun x ↦
    v x * ∑ i : Fin n, A i * ((T x) i / x i)
  let graduFn : E → ℝ := (monomialDomain A : Set E).indicator fun x ↦
    -((monomialWeight A x * (q * max (u x) 0 ^ (q - 1))) * ⟪gradient u x, T x⟫_ℝ)
  have hbi_inner : ∀ (x : E) (i : Fin n), ⟪b i, T x⟫_ℝ = (T x) i := fun x i ↦ by
    rw [real_inner_comm, EuclideanSpace.inner_basisFun_real]
  have hvec_inner : ∀ x : E,
      ⟪∑ i : Fin n, (A i / x i) • b i, T x⟫_ℝ = ∑ i : Fin n, A i * ((T x) i / x i) := fun x ↦ by
    rw [sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [inner_smul_left, RCLike.conj_to_real, hbi_inner x i]; ring
  have hinner_split : ∀ x : E, -⟪gradient v x, T x⟫_ℝ = -logFn x + graduFn x := fun x ↦ by
    dsimp only [logFn, graduFn]
    rw [hv_grad_eq x]
    by_cases hxDom : x ∈ monomialDomain A
    · rw [ite_eq_left hxDom, indicator_of_mem hxDom, indicator_of_mem hxDom,
        inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
        RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real, hvec_inner x]
      dsimp only [v]; ring
    · rw [ite_eq_right hxDom, indicator_of_notMem hxDom, indicator_of_notMem hxDom, inner_zero_left]
      ring
  have hlog_meas_D : AEStronglyMeasurable logFn (volume.restrict D) :=
    ((hv_cd.continuous.aestronglyMeasurable.restrict.mul
      (hm_vec.aestronglyMeasurable.restrict.inner hT_meas_D)).congr
      (.of_forall fun x ↦ by rw [Pi.mul_apply, hvec_inner x])).indicator
      (monomialDomain A).isOpen.measurableSet
  have hlog_int_D : IntegrableOn logFn D := by
    refine hfWB_int_D.mono' hlog_meas_D (.of_forall fun x ↦ ?_)
    dsimp only [logFn]
    by_cases hxDom : x ∈ monomialDomain A
    · rw [indicator_of_mem hxDom]
      by_cases hux : 0 < u x
      · have hxP : x ∈ Spos := ⟨hxDom, hux⟩
        have hcs : |∑ i : Fin n, A i * ((T x) i / x i)| ≤
            ‖∑ i : Fin n, (A i / x i) • b i‖ * ‖T x‖ := by
          rw [← hvec_inner x]; exact abs_real_inner_le_norm _ _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hv_nn x)]
        refine (mul_le_mul_of_nonneg_left hcs (hv_nn x)).trans_eq ?_
        dsimp only [v]; rw [hq_split x hux, ← hw_split x]
        dsimp only [fW, fB]; rw [indicator_of_mem hxP]; ring
      · have hv0 : v x = 0 := by
          simp [v, posPartRpow, max_eq_right (not_lt.mp hux), Real.zero_rpow hq0.ne']
        rw [hv0, zero_mul, norm_zero]; exact mul_nonneg (hfW_nn x) (hfB_nn x)
    · rw [indicator_of_notMem hxDom, norm_zero]; exact mul_nonneg (hfW_nn x) (hfB_nn x)
  have hgradu_meas_D : AEStronglyMeasurable graduFn (volume.restrict D) :=
    ((((continuous_monomialWeight hA).mul
      (continuous_const.mul ((hu_cd.continuous.max continuous_const).rpow_const
        fun _ ↦ Or.inr hq1_pos.le))).aestronglyMeasurable.restrict.mul
      (hgradu_cont.aestronglyMeasurable.restrict.inner hT_meas_D)).neg).indicator
      (monomialDomain A).isOpen.measurableSet
  have hgradu_le_qAB : ∀ x : E, ‖graduFn x‖ ≤ q * (fA x * fB x) := fun x ↦ by
    dsimp only [graduFn]
    by_cases hxDom : x ∈ monomialDomain A
    · have hcoef_nn : 0 ≤ monomialWeight A x * (q * max (u x) 0 ^ (q - 1)) :=
        mul_nonneg (monomialWeight_nonneg A x)
          (mul_nonneg hq0.le (Real.rpow_nonneg (le_max_right _ _) _))
      rw [indicator_of_mem hxDom, norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg hcoef_nn]
      by_cases hux : 0 < u x
      · have hxP : x ∈ Spos := ⟨hxDom, hux⟩
        refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hcoef_nn).trans_eq ?_
        rw [← hw_split x]; dsimp only [fA, fB]; rw [indicator_of_mem hxP]; ring
      · rw [max_eq_right (not_lt.mp hux), Real.zero_rpow hq1_pos.ne', mul_zero, mul_zero, zero_mul]
        exact mul_nonneg hq0.le (mul_nonneg (hfA_nn x) (hfB_nn x))
    · rw [indicator_of_notMem hxDom, norm_zero]
      exact mul_nonneg hq0.le (mul_nonneg (hfA_nn x) (hfB_nn x))
  have hgradu_int_D : IntegrableOn graduFn D :=
    (hfAB_int_D.const_mul q).mono' hgradu_meas_D (.of_forall hgradu_le_qAB)
  have hAMGM_ae : ∀ᵐ x ∂volume.restrict D,
      lhsFn x ≤ (1 / Ddim) * (v x * LinearMap.trace ℝ E (H x).toLinearMap + logFn x) := by
    have hH_D : ∀ᵐ x ∂volume.restrict D, (H x).IsPositive := by
      rw [ae_restrict_iff' hD_open.measurableSet]
      exact hH.mono fun x hx hxD ↦ (hx (interior_subset hxD)).1
    filter_upwards [hH_D, hT_Kcone_ae] with x hHpos hTx_cone
    dsimp only [lhsFn, logFn]
    by_cases hxDom : x ∈ monomialDomain A
    · rw [ite_eq_left hxDom, indicator_of_mem hxDom]
      have hamgm := monomial_amgm_operator_le hn hA hxDom hTx_cone hHpos
      dsimp only at hamgm
      exact (mul_le_mul_of_nonneg_left hamgm (hv_nn x)).trans_eq (by ring)
    · have hvx0 : v x = 0 := by
        simp [v, posPartRpow, image_eq_zero_of_notMem_tsupport fun h ↦ hxDom (hu_tsupp h),
          Real.zero_rpow hq0.ne']
      rw [ite_eq_right hxDom, indicator_of_notMem hxDom, hvx0, zero_mul, zero_mul, add_zero,
        mul_zero]
  have hstep1 : (∫ x in D, lhsFn x) ≤
      (1 / Ddim) * ((∫ x in D, v x * LinearMap.trace ℝ E (H x).toLinearMap) +
        ∫ x in D, logFn x) := by
    have hrhs_int : IntegrableOn
        (fun x ↦ (1 / Ddim) * (v x * LinearMap.trace ℝ E (H x).toLinearMap + logFn x)) D :=
      (hvtr_int.add hlog_int_D).const_mul (1 / Ddim)
    have hint : (∫ x in D, lhsFn x) ≤
        ∫ x in D, (1 / Ddim) * (v x * LinearMap.trace ℝ E (H x).toLinearMap + logFn x) :=
      integral_mono_ae hlhs_int hrhs_int hAMGM_ae
    rwa [integral_const_mul, integral_add hvtr_int hlog_int_D] at hint
  have hneg_inner_eq : (-∫ x in D, ⟪gradient v x, T x⟫_ℝ) =
      -(∫ x in D, logFn x) + ∫ x in D, graduFn x := by
    rw [← integral_neg]; simp_rw [hinner_split]
    have hlog_neg_int : IntegrableOn (fun x ↦ -logFn x) D := hlog_int_D.neg
    rw [integral_add hlog_neg_int hgradu_int_D, integral_neg]
  have hstep2 : (∫ x in D, lhsFn x) ≤ (1 / Ddim) * ∫ x in D, graduFn x :=
    hstep1.trans (mul_le_mul_of_nonneg_left (by linarith [hibp_le, hneg_inner_eq]) (by positivity))
  have hstep3 : (∫ x in D, graduFn x) ≤ q * ∫ x in D, fA x * fB x :=
    (integral_mono hgradu_int_D (hfAB_int_D.const_mul q) fun x ↦
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (hgradu_le_qAB x))).trans_eq
      (integral_const_mul _ _)
  have hholder := setIntegral_mul_le_rpow_mul_rpow hHolder hfA_nn hfB_nn
    hfA_meas.aestronglyMeasurable.restrict hfB_meas_D hfAp_int_D hfBp_int_D hfAB_int_D
  have hfAp_le : (∫ x in D, fA x ^ p) ≤
      ∫ x in Spos, monomialWeight A x * ‖gradient u x‖ ^ p := by
    calc (∫ x in D, fA x ^ p) ≤ ∫ x : E, fA x ^ p :=
          setIntegral_le_integral hfAp_int_all (.of_forall fun x ↦ Real.rpow_nonneg (hfA_nn x) _)
      _ = ∫ x : E, Spos.indicator (fun x ↦ monomialWeight A x * ‖gradient u x‖ ^ p) x := by
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          dsimp only [fA]
          by_cases hx : x ∈ Spos
          · rw [indicator_of_mem hx, indicator_of_mem hx,
              Real.mul_rpow (Real.rpow_nonneg (monomialWeight_nonneg A x) _) (norm_nonneg _),
              ← Real.rpow_mul (monomialWeight_nonneg A x), one_div_mul_cancel hp0.ne',
              Real.rpow_one]
          · rw [indicator_of_notMem hx, indicator_of_notMem hx, Real.zero_rpow hp0.ne']
      _ = ∫ x in Spos, monomialWeight A x * ‖gradient u x‖ ^ p := integral_indicator hSpos_meas
  set Mmom := ∫ y in (monomialDomain A : Set E),
    monomialWeight A y * monomialProfile A p y ^ pStar * ‖y‖ ^ pConj
  have hMmom_pos : 0 < Mmom := by
    dsimp only [Mmom]; rw [(setIntegral_monomialWeight_mul_profile_rpow_mul_norm hn hA hp hpD).2]
    positivity
  have h1pConj : 1 / pConj = (p - 1) / p := by dsimp [pConj]; rw [one_div_div]
  have hchain : (q / Ddim * monomialSobolevConst A p) * Mmom ^ ((p - 1) / p) ≤
      (q / Ddim) * ((∫ x in Spos, monomialWeight A x * ‖gradient u x‖ ^ p) ^ (1 / p) *
        Mmom ^ ((p - 1) / p)) := by
    calc (q / Ddim * monomialSobolevConst A p) * Mmom ^ ((p - 1) / p)
        = ∫ x in D, lhsFn x := by rw [hlhs_val, hprof_q_eq]
      _ ≤ (1 / Ddim) * (q * ∫ x in D, fA x * fB x) :=
          hstep2.trans (mul_le_mul_of_nonneg_left hstep3 (by positivity))
      _ = (q / Ddim) * ∫ x in D, fA x * fB x := by ring
      _ ≤ (q / Ddim) * ((∫ x in D, fA x ^ p) ^ (1 / p) * (∫ x in D, fB x ^ pConj) ^ (1 / pConj)) :=
          mul_le_mul_of_nonneg_left hholder (by positivity)
      _ ≤ (q / Ddim) * ((∫ x in Spos, monomialWeight A x * ‖gradient u x‖ ^ p) ^ (1 / p) *
            Mmom ^ ((p - 1) / p)) := by
          rw [hfBp_val, h1pConj]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (integral_nonneg fun x ↦ Real.rpow_nonneg (hfA_nn x) _)
              hfAp_le (by positivity)) (by positivity)) (by positivity)
  have hS_le : monomialSobolevConst A p ≤
      (∫ x in Spos, monomialWeight A x * ‖gradient u x‖ ^ p) ^ (1 / p) := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (q / Ddim) * Mmom ^ ((p - 1) / p))
    linarith [hchain]
  have hgrad_nn : 0 ≤ ∫ x in Spos, monomialWeight A x * ‖gradient u x‖ ^ p :=
    integral_nonneg fun x ↦ mul_nonneg (monomialWeight_nonneg A x)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hpow := Real.rpow_le_rpow (monomialSobolevConst_pos hn hA hp hpD).le hS_le hp0.le
  rwa [← Real.rpow_mul hgrad_nn, one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow

/-! ### 4. Scaling, positive/negative part synthesis, and main Cabré--Ros-Oton theorems -/

/-- Cabré--Ros-Oton inequality for the positive part `max u 0` of any compactly supported `C¹`
function `u` with `tsupport u ⊆ monomialDomain A`. -/
private theorem cabre_ros_oton_posPart {n : ℕ} (hn : 1 ≤ n) {A : Fin n → ℝ}
    (hA : ∀ i, 0 ≤ A i) {p : ℝ} (hp : 1 < p) (hpD : p < monomialDim A)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cd : ContDiff ℝ 1 u)
    (hu_supp : HasCompactSupport u) (hu_tsupp : tsupport u ⊆ monomialDomain A) :
    let D := monomialDim A
    let pStar := monomialConjugate D p
    monomialSobolevConst A p ^ p *
        (∫ x in (monomialDomain A : Set (EuclideanSpace ℝ (Fin n))),
          monomialWeight A x * max (u x) 0 ^ pStar) ^ (p / pStar) ≤
      ∫ x in (monomialDomain A : Set (EuclideanSpace ℝ (Fin n))) ∩ {x | 0 < u x},
        monomialWeight A x * ‖gradient u x‖ ^ p := by
  intro D pStar
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpStar0 : 0 < pStar := monomialConjugate_pos hp0 hpD
  set Ipos := ∫ x in (monomialDomain A : Set (EuclideanSpace ℝ (Fin n))),
    monomialWeight A x * max (u x) 0 ^ pStar
  have hI_nn : 0 ≤ Ipos := integral_nonneg fun x ↦ mul_nonneg (monomialWeight_nonneg A x)
    (Real.rpow_nonneg (le_max_right _ _) _)
  rcases eq_or_lt_of_le hI_nn with hI0 | hI_pos
  · rw [← hI0, Real.zero_rpow (div_pos hp0 hpStar0).ne', mul_zero]
    exact integral_nonneg fun x ↦ mul_nonneg (monomialWeight_nonneg A x)
      (Real.rpow_nonneg (norm_nonneg _) _)
  · set c : ℝ := Ipos ^ (-1 / pStar)
    have hc : 0 < c := Real.rpow_pos_of_pos hI_pos _
    let cu : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ c * u x
    have hcu_cd : ContDiff ℝ 1 cu := contDiff_const.mul hu_cd
    have hcu_supp : HasCompactSupport cu := hu_supp.comp_left (mul_zero c)
    have hcu_tsupp : tsupport cu ⊆ monomialDomain A :=
      (closure_mono (Function.support_mul_subset_right _ _)).trans hu_tsupp
    have hcu_norm : (∫ x in (monomialDomain A : Set (EuclideanSpace ℝ (Fin n))),
        monomialWeight A x * max (cu x) 0 ^ pStar) = 1 := by
      have hpt : ∀ x, monomialWeight A x * max (cu x) 0 ^ pStar =
          c ^ pStar * (monomialWeight A x * max (u x) 0 ^ pStar) := fun x ↦ by
        dsimp [cu]
        rw [← mul_zero c, ← mul_max_of_nonneg _ _ hc.le, mul_zero,
          Real.mul_rpow hc.le (le_max_right _ _)]; ring
      simp_rw [hpt]; rw [integral_const_mul]; change c ^ pStar * Ipos = 1; dsimp [c]
      rw [← Real.rpow_mul hI_pos.le, neg_div, neg_mul, one_div_mul_cancel hpStar0.ne',
        Real.rpow_neg_one, inv_mul_cancel₀ hI_pos.ne']
    have hcore := cabre_ros_oton_normalized_posPart hn hA hp hpD hcu_cd hcu_supp hcu_tsupp hcu_norm
    have hset_eq : {x : EuclideanSpace ℝ (Fin n) | 0 < cu x} = {x | 0 < u x} := by
      ext x; simp [cu, mul_pos_iff_of_pos_left hc]
    have hgrad_cu : ∀ x, gradient cu x = c • gradient u x := fun x ↦ by
      simp only [gradient, cu, fderiv_const_mul (hu_cd.differentiable one_ne_zero x), map_smul]
    rw [hset_eq] at hcore
    have hgrad_scale : (∫ x in (monomialDomain A : Set (EuclideanSpace ℝ (Fin n))) ∩ {x | 0 < u x},
        monomialWeight A x * ‖gradient cu x‖ ^ p) =
        c ^ p * ∫ x in (monomialDomain A : Set (EuclideanSpace ℝ (Fin n))) ∩ {x | 0 < u x},
          monomialWeight A x * ‖gradient u x‖ ^ p := by
      have hpt : ∀ x, monomialWeight A x * ‖gradient cu x‖ ^ p =
          c ^ p * (monomialWeight A x * ‖gradient u x‖ ^ p) := fun x ↦ by
        rw [hgrad_cu x, norm_smul, Real.norm_of_nonneg hc.le, Real.mul_rpow hc.le (norm_nonneg _)]
        ring
      simp_rw [hpt]; exact integral_const_mul _ _
    rw [hgrad_scale] at hcore
    have hcp : c ^ p * Ipos ^ (p / pStar) = 1 := by
      dsimp [c]
      rw [← Real.rpow_mul hI_pos.le, ← Real.rpow_add hI_pos,
        show -1 / pStar * p + p / pStar = 0 by ring, Real.rpow_zero]
    exact (mul_le_mul_of_nonneg_right hcore (Real.rpow_nonneg hI_pos.le _)).trans_eq
      (by rw [show (c ^ p * ∫ x in (monomialDomain A : Set (EuclideanSpace ℝ (Fin n))) ∩
          {x | 0 < u x}, monomialWeight A x * ‖gradient u x‖ ^ p) * Ipos ^ (p / pStar) =
          (c ^ p * Ipos ^ (p / pStar)) * ∫ x in
            (monomialDomain A : Set (EuclideanSpace ℝ (Fin n))) ∩ {x | 0 < u x},
            monomialWeight A x * ‖gradient u x‖ ^ p by ring, hcp, one_mul])

/-- **Sharp Cabré--Ros-Oton monomial-weight Sobolev inequality** for compactly supported `C¹`
functions `u` with `tsupport u ⊆ monomialDomain A` (`1 ≤ n`, `∀ i, 0 ≤ A i`,
`1 < p < monomialDim A`). -/
theorem cabre_ros_oton_sobolev_contDiff {n : ℕ} (hn : 1 ≤ n) {A : Fin n → ℝ}
    (hA : ∀ i, 0 ≤ A i) {p : ℝ} (hp : 1 < p) (hpD : p < monomialDim A)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cd : ContDiff ℝ 1 u)
    (hu_supp : HasCompactSupport u) (hu_tsupp : tsupport u ⊆ monomialDomain A) :
    let pStar := monomialConjugate (monomialDim A) p
    monomialSobolevConst A p *
        (∫ x in (monomialDomain A : Set (EuclideanSpace ℝ (Fin n))),
          monomialWeight A x * |u x| ^ pStar) ^ (1 / pStar) ≤
      (∫ x in (monomialDomain A : Set (EuclideanSpace ℝ (Fin n))),
        monomialWeight A x * ‖gradient u x‖ ^ p) ^ (1 / p) := by
  intro pStar
  let E := EuclideanSpace ℝ (Fin n)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpStar0 : 0 < pStar := monomialConjugate_pos hp0 hpD
  have hθ0 : 0 < p / pStar := div_pos hp0 hpStar0
  have hθ1 : p / pStar < 1 := (div_lt_one hpStar0).mpr (lt_monomialConjugate hp0 hpD)
  have hpos_int : IntegrableOn (fun x : E ↦ monomialWeight A x * max (u x) 0 ^ pStar)
      (monomialDomain A) :=
    (integrable_of_continuous_eq_zero_off
      ((continuous_monomialWeight hA).mul
        ((hu_cd.continuous.max continuous_const).rpow_const fun _ ↦ Or.inr hpStar0.le))
      hu_supp fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hpStar0.ne']).integrableOn
  have hneg_int : IntegrableOn (fun x : E ↦ monomialWeight A x * max (-u x) 0 ^ pStar)
      (monomialDomain A) :=
    (integrable_of_continuous_eq_zero_off
      ((continuous_monomialWeight hA).mul
        ((hu_cd.continuous.neg.max continuous_const).rpow_const fun _ ↦ Or.inr hpStar0.le))
      hu_supp fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hpStar0.ne']).integrableOn
  have hgradu_cont : Continuous (gradient u) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hu_cd.continuous_fderiv one_ne_zero)
  have hgrad_int : IntegrableOn (fun x : E ↦ monomialWeight A x * ‖gradient u x‖ ^ p)
      (monomialDomain A) :=
    (integrable_of_continuous_eq_zero_off
      ((continuous_monomialWeight hA).mul (hgradu_cont.norm.rpow_const fun _ ↦ Or.inr hp0.le))
      hu_supp fun x hx ↦ by
        simp [gradient_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp0.ne']).integrableOn
  have habs_split : (∫ x in (monomialDomain A : Set E), monomialWeight A x * |u x| ^ pStar) =
      (∫ x in (monomialDomain A : Set E), monomialWeight A x * max (u x) 0 ^ pStar) +
        ∫ x in (monomialDomain A : Set E), monomialWeight A x * max (-u x) 0 ^ pStar := by
    rw [← integral_add hpos_int hneg_int]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rcases le_total 0 (u x) with hx | hx
    · rw [abs_of_nonneg hx, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx),
        Real.zero_rpow hpStar0.ne', mul_zero, add_zero]
    · rw [abs_of_nonpos hx, max_eq_right hx, max_eq_left (neg_nonneg.mpr hx),
        Real.zero_rpow hpStar0.ne', mul_zero, zero_add]
  have hpos_ineq := cabre_ros_oton_posPart hn hA hp hpD hu_cd hu_supp hu_tsupp
  have hneg_tsupp : tsupport (fun x ↦ -u x) ⊆ monomialDomain A := by
    simpa [Function.support_neg, tsupport] using hu_tsupp
  have hneg_ineq_raw := cabre_ros_oton_posPart hn hA hp hpD hu_cd.neg hu_supp.neg hneg_tsupp
  have hgrad_neg : ∀ x : E, ‖gradient (fun z ↦ -u z) x‖ = ‖gradient u x‖ := fun x ↦ by
    change ‖gradient (-u) x‖ = ‖gradient u x‖
    rw [gradient, fderiv_neg, map_neg, norm_neg, ← gradient]
  have hneg_ineq : monomialSobolevConst A p ^ p *
        (∫ x in (monomialDomain A : Set E), monomialWeight A x * max (-u x) 0 ^ pStar) ^
          (p / pStar) ≤
      ∫ x in (monomialDomain A : Set E) ∩ {x | u x < 0},
        monomialWeight A x * ‖gradient u x‖ ^ p := by
    have hset : ({x : E | 0 < -u x} : Set E) = {x | u x < 0} := by ext x; exact neg_pos
    have hraw : monomialSobolevConst A p ^ p *
        (∫ x in (monomialDomain A : Set E), monomialWeight A x * max (-u x) 0 ^ pStar) ^
          (p / pStar) ≤
        ∫ x in (monomialDomain A : Set E) ∩ {x | 0 < -u x},
          monomialWeight A x * ‖gradient (fun z ↦ -u z) x‖ ^ p := hneg_ineq_raw
    rw [hset] at hraw
    simpa only [hgrad_neg] using hraw
  have hdisj : Disjoint ((monomialDomain A : Set E) ∩ {x | 0 < u x})
      ((monomialDomain A : Set E) ∩ {x | u x < 0}) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ lt_asymm (a := (0 : ℝ)) (b := u x) h1.2 h2.2
  have hm_neg : MeasurableSet ((monomialDomain A : Set E) ∩ {x | u x < 0}) :=
    (monomialDomain A).isOpen.measurableSet.inter
      (isOpen_lt hu_cd.continuous continuous_const).measurableSet
  have hgrad_sum :
      (∫ x in (monomialDomain A : Set E) ∩ {x | 0 < u x},
          monomialWeight A x * ‖gradient u x‖ ^ p) +
        (∫ x in (monomialDomain A : Set E) ∩ {x | u x < 0},
          monomialWeight A x * ‖gradient u x‖ ^ p) ≤
      ∫ x in (monomialDomain A : Set E), monomialWeight A x * ‖gradient u x‖ ^ p := by
    rw [← setIntegral_union hdisj hm_neg (hgrad_int.mono_set inter_subset_left)
      (hgrad_int.mono_set inter_subset_left)]
    exact setIntegral_mono_set hgrad_int
      (.of_forall fun x ↦ mul_nonneg (monomialWeight_nonneg A x)
        (Real.rpow_nonneg (norm_nonneg _) _))
      (Eventually.of_forall fun _ hx ↦ hx.elim And.left And.left)
  have hS_pos : 0 < monomialSobolevConst A p := monomialSobolevConst_pos hn hA hp hpD
  have hsubadd := TauCeti.rpow_add_le_add_rpow_of_lt_one
    (integral_nonneg (μ := volume.restrict (monomialDomain A : Set E)) fun x : E ↦
      mul_nonneg (monomialWeight_nonneg A x) (Real.rpow_nonneg (le_max_right (u x) 0) pStar))
    (integral_nonneg (μ := volume.restrict (monomialDomain A : Set E)) fun x : E ↦
      mul_nonneg (monomialWeight_nonneg A x) (Real.rpow_nonneg (le_max_right (-u x) 0) pStar))
    hθ0 hθ1
  have hp_ineq : monomialSobolevConst A p ^ p *
        (∫ x in (monomialDomain A : Set E), monomialWeight A x * |u x| ^ pStar) ^ (p / pStar) ≤
      ∫ x in (monomialDomain A : Set E), monomialWeight A x * ‖gradient u x‖ ^ p := by
    rw [habs_split]
    exact (mul_le_mul_of_nonneg_left hsubadd (Real.rpow_nonneg hS_pos.le _)).trans
      (by linarith [hpos_ineq, hneg_ineq, hgrad_sum])
  have hval_nn : 0 ≤ ∫ x in (monomialDomain A : Set E), monomialWeight A x * |u x| ^ pStar :=
    integral_nonneg fun x ↦ mul_nonneg (monomialWeight_nonneg A x)
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hlhs_pow : (monomialSobolevConst A p *
      (∫ x in (monomialDomain A : Set E), monomialWeight A x * |u x| ^ pStar) ^ (1 / pStar)) ^ p =
      monomialSobolevConst A p ^ p *
        (∫ x in (monomialDomain A : Set E), monomialWeight A x * |u x| ^ pStar) ^ (p / pStar) := by
    rw [Real.mul_rpow hS_pos.le (Real.rpow_nonneg hval_nn _), ← Real.rpow_mul hval_nn,
      one_div_mul_eq_div]
  rw [← hlhs_pow] at hp_ineq
  have hbase_nn : 0 ≤ monomialSobolevConst A p *
      (∫ x in (monomialDomain A : Set E), monomialWeight A x * |u x| ^ pStar) ^ (1 / pStar) :=
    mul_nonneg hS_pos.le (Real.rpow_nonneg hval_nn _)
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn p) hp_ineq (by positivity : 0 ≤ 1 / p)
  rwa [← Real.rpow_mul hbase_nn, mul_one_div_cancel hp0.ne', Real.rpow_one] at hrpow

/-- **Cabré--Ros-Oton sharp monomial-weight Sobolev inequality** on `𝓓(monomialDomain A, ℝ)`
(`1 ≤ n`, `∀ i, 0 ≤ A i`, `1 < p < monomialDim A`):
`monomialSobolevConst A p * (∫_{monomialDomain A} x^A |φ x|^{p*}) ^ (1 / p*) ≤
  (∫_{monomialDomain A} x^A ‖∇φ x‖^p) ^ (1 / p)`. -/
theorem cabre_ros_oton_sobolev {n : ℕ} (hn : 1 ≤ n) {A : Fin n → ℝ}
    (hA : ∀ i, 0 ≤ A i) {p : ℝ} (hp : 1 < p) (hpD : p < monomialDim A)
    (φ : 𝓓(monomialDomain A, ℝ)) :
    let pStar := monomialConjugate (monomialDim A) p
    monomialSobolevConst A p *
        (∫ x in (monomialDomain A : Set (EuclideanSpace ℝ (Fin n))),
          monomialWeight A x * |φ x| ^ pStar) ^ (1 / pStar) ≤
      (∫ x in (monomialDomain A : Set (EuclideanSpace ℝ (Fin n))),
        monomialWeight A x * ‖gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p) ^ (1 / p) :=
  cabre_ros_oton_sobolev_contDiff hn hA hp hpD (φ.contDiff.of_le (by simp))
    φ.hasCompactSupport φ.tsupport_subset

/-- **Cabré--Ros-Oton sharp monomial-weight Sobolev inequality on open subdomains**
`Ω ≤ monomialDomain A`: for any test function `φ : 𝓓(Ω, ℝ)` (`1 ≤ n`, `∀ i, 0 ≤ A i`,
`1 < p < monomialDim A`),
`monomialSobolevConst A p * (∫_Ω x^A |φ x|^{p*}) ^ (1 / p*) ≤ (∫_Ω x^A ‖∇φ x‖^p) ^ (1 / p)`. -/
theorem cabre_ros_oton_sobolev_subdomain {n : ℕ} (hn : 1 ≤ n) {A : Fin n → ℝ}
    (hA : ∀ i, 0 ≤ A i) {p : ℝ} (hp : 1 < p) (hpD : p < monomialDim A)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : Ω ≤ monomialDomain A)
    (φ : 𝓓(Ω, ℝ)) :
    let pStar := monomialConjugate (monomialDim A) p
    monomialSobolevConst A p *
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          monomialWeight A x * |φ x| ^ pStar) ^ (1 / pStar) ≤
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        monomialWeight A x * ‖gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p) ^ (1 / p) := by
  intro pStar
  let E := EuclideanSpace ℝ (Fin n)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpStar0 : 0 < pStar := monomialConjugate_pos hp0 hpD
  have hmain := cabre_ros_oton_sobolev_contDiff hn hA hp hpD (φ.contDiff.of_le (by simp))
    φ.hasCompactSupport (φ.tsupport_subset.trans hΩ)
  have hval_eq : (∫ x in (monomialDomain A : Set E), monomialWeight A x * |φ x| ^ pStar) =
      ∫ x in (Ω : Set E), monomialWeight A x * |φ x| ^ pStar := by
    rw [← integral_indicator (monomialDomain A).isOpen.measurableSet,
      ← integral_indicator Ω.isOpen.measurableSet]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hxΩ : x ∈ Ω
    · rw [indicator_of_mem hxΩ, indicator_of_mem (hΩ hxΩ)]
    · simp [hxΩ, φ.zero_on_compl hxΩ, Real.zero_rpow hpStar0.ne']
  have hgrad_eq : (∫ x in (monomialDomain A : Set E),
      monomialWeight A x * ‖gradient (φ : E → ℝ) x‖ ^ p) =
      ∫ x in (Ω : Set E), monomialWeight A x * ‖gradient (φ : E → ℝ) x‖ ^ p := by
    rw [← integral_indicator (monomialDomain A).isOpen.measurableSet,
      ← integral_indicator Ω.isOpen.measurableSet]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hxΩ : x ∈ Ω
    · rw [indicator_of_mem hxΩ, indicator_of_mem (hΩ hxΩ)]
    · simp [hxΩ, gradient_eq_zero_of_notMem_tsupport fun h ↦ hxΩ (φ.tsupport_subset h),
        Real.zero_rpow hp0.ne']
  dsimp only at hmain
  rwa [hval_eq, hgrad_eq] at hmain

end Papers.arxiv_2108_04522
