module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emir Syahreza Fadhilla, Bobby Eka Gunara,
   Ardian Nata Atmaja, "BPS Skyrmions of Generalized Skyrme Model In Higher Dimensions",
   arXiv:2108.08694 (v3), https://arxiv.org/abs/2108.08694. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.Geometry.Riemannian.PolysphericalCoordinates
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Papers.arxiv_2108_08694.ChiralAndStrain
public import Papers.arxiv_2108_08694.FieldEquationsAndStressTensor
public import Papers.arxiv_2108_08694.FirstSubmodelSolutions
public import Papers.arxiv_2108_08694.HedgehogAnsatz
public import Papers.arxiv_2108_08694.HedgehogWindingAndLagrangian
public import Papers.arxiv_2108_08694.SkyrmeModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
import TauCeti.LinearAlgebra.Matrix.Divisibility

/-!
# Full Spatial and Static Spacetime Stress-Energy Tensor

Formalization of the full tensorial stress-energy tensor `T_{ij}` and `T_{μν}` from Sections 2,
3.2, and Appendix C (lines 66, 98, 102, 107, 357–363, 391–399, 428, 432, 614, 621, 633, 672)
of Fadhilla–Gunara–Atmaja (`arXiv:2108.08694v3`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2108_08694

open Finset Set
open scoped InnerProductSpace Matrix Topology

private lemma sin_two_mul_arctan_aux (u : ℝ) :
    Real.sin (2 * Real.arctan u) = 2 * u / (1 + u ^ 2) := by
  have hden : 0 < 1 + u ^ 2 := by positivity
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan, mul_assoc, div_mul_div_comm, mul_one,
    ← sq, Real.sq_sqrt hden.le]; ring

private lemma hasDerivAt_arctanProfile {α r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) :
    HasDerivAt (fun t : ℝ ↦ 2 * Real.arctan ((r₀ / t) ^ α))
      (-(α * (Real.sin (2 * Real.arctan ((r₀ / r) ^ α)) / r))) r := by
  have hdiv : HasDerivAt (fun t : ℝ ↦ r₀ / t) (-(r₀ / r ^ 2)) r := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_inv hr.ne').const_mul r₀).congr_deriv (by ring)
  have hu : HasDerivAt (fun t : ℝ ↦ (r₀ / t) ^ α)
      (α * (r₀ / r) ^ (α - 1) * (-(r₀ / r ^ 2))) r :=
    ((Real.hasDerivAt_rpow_const (p := α) (Or.inl (div_pos hr₀ hr).ne')).comp r hdiv).congr_deriv
      (by ring)
  refine (hu.arctan.const_mul 2).congr_deriv ?_; rw [sin_two_mul_arctan_aux]
  set u : ℝ := (r₀ / r) ^ α; have h1u : 1 + u ^ 2 ≠ 0 := by positivity
  have hsub : (r₀ / r) ^ (α - 1) * (r₀ / r) = u := by
    rw [← Real.rpow_add_one (div_pos hr₀ hr).ne', sub_add_cancel]
  calc 2 * (1 / (1 + u ^ 2) * (α * (r₀ / r) ^ (α - 1) * (-(r₀ / r ^ 2))))
      = -(α * (2 * ((r₀ / r) ^ (α - 1) * (r₀ / r)) / ((1 + u ^ 2) * r))) := by
        field_simp [hr.ne', h1u]
    _ = -(α * (2 * u / (1 + u ^ 2) / r)) := by rw [hsub]; field_simp [hr.ne', h1u]

private lemma esymm_top_eval_prod {d : ℕ} (f : Fin d → ℝ) :
    (MvPolynomial.esymm (Fin d) ℝ d).eval f = ∏ i : Fin d, f i := by
  simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X]
  rw [show (Finset.univ : Finset (Fin d)).powersetCard d = {Finset.univ} by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.powersetCard_self (Finset.univ : Finset (Fin d)), Finset.sum_singleton]

private lemma firstSubmodel_sat_of_esymm {N d : ℕ} (hd : 1 ≤ d) (hdiv : N = d / 2)
    {σ γ₀ s r : ℝ} {γ : ℕ → ℝ} (hσ : σ ^ 2 = 1) (hγ₀ : 0 ≤ γ₀) (hγd : 0 < γ d)
    (w : Fin N → ℤ) (ξ : ℝ → ℝ) (lam : Fin d → ℝ)
    (heig : (MvPolynomial.esymm (Fin d) ℝ d).eval lam =
      (Real.sin (ξ r) / r) ^ (2 * (d - 1)) * deriv ξ r ^ 2 *
        windingK d (d - 1) (w ∘ Fin.cast hdiv.symm) +
        (Real.sin (ξ r) / r) ^ (2 * d) * windingK d d (w ∘ Fin.cast hdiv.symm))
    (hbog : IsFirstSubmodelBogomolnyiPm σ d (∏ j : Fin N, (w j : ℝ)) γ₀ (γ d) s ξ r) :
    γ₀ * pionMassPotential s (ξ r) = γ d * ∏ i : Fin d, lam i := by
  have hkin := (firstSubmodelPm_energyDensity_equipartition hσ hγ₀ hγd hbog).1
  rw [firstSubmodelKineticDensity_apply, firstSubmodelPotentialDensity_apply] at hkin
  rw [← esymm_top_eval_prod, heig, windingK_top_eq_zero hd, windingK_pred_eq_prod_sq hd,
    mul_zero, add_zero, show (∏ j : Fin (d / 2), ((w ∘ Fin.cast hdiv.symm) j : ℝ) ^ 2) =
      (∏ j : Fin N, (w j : ℝ)) ^ 2 by
      rw [← Finset.prod_pow]; exact Fintype.prod_equiv (finCongr hdiv.symm) _ _ fun _ ↦ rfl]
  linarith

section FullSpatialAndSpacetimeStress

open scoped Matrix.Norms.Elementwise

private noncomputable def skyrmeTermGen {t m : ℕ} (n : ℕ)
    (gInvMat : Matrix (Fin m) (Fin m) ℝ) (J : Matrix (Fin t) (Fin m) ℝ) : ℝ :=
  (Nat.factorial n : ℝ) ^ (-2 : ℤ) * ∑ I : Fin n → Fin m, ∑ K : Fin n → Fin m,
    (∏ p : Fin n, gInvMat (I p) (K p)) *
      ∑ A : Fin n → Fin t, (J.submatrix A I).det * (J.submatrix A K).det

private noncomputable def skyrmeStressTermGen {t m : ℕ} (n : ℕ)
    (gInvMat : Matrix (Fin m) (Fin m) ℝ) (J : Matrix (Fin t) (Fin m) ℝ) (i j : Fin m) : ℝ :=
  match n with
  | 0 => 0
  | k + 1 => (2 * ((k + 1 : ℕ) : ℝ) / (Nat.factorial (k + 1) : ℝ) ^ 2) *
      ∑ I' : Fin k → Fin m, ∑ K' : Fin k → Fin m, (∏ p : Fin k, gInvMat (I' p) (K' p)) *
        ∑ A : Fin (k + 1) → Fin t,
          (J.submatrix A (Fin.cons i I')).det * (J.submatrix A (Fin.cons j K')).det

private noncomputable def skyrmeLagGen {t m : ℕ} (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (gInvMat : Matrix (Fin m) (Fin m) ℝ) (J : Matrix (Fin t) (Fin m) ℝ) : ℝ :=
  -(γ₀ * V + ∑ n ∈ Finset.Icc 1 d, γ n * skyrmeTermGen n gInvMat J)

private noncomputable def skyrmeStressGen {t m : ℕ} (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (g gInvMat : Matrix (Fin m) (Fin m) ℝ) (J : Matrix (Fin t) (Fin m) ℝ) (i j : Fin m) : ℝ :=
  (∑ n ∈ Finset.Icc 1 d, γ n * skyrmeStressTermGen n gInvMat J i j) +
    g i j * skyrmeLagGen d γ₀ γ V gInvMat J

private noncomputable def matrixEntryCLM (m : ℕ) (a b : Fin m) :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) b).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ Fin m → ℝ) a)

private lemma matrixEntryCLM_apply (m : ℕ) (a b : Fin m) (H : Matrix (Fin m) (Fin m) ℝ) :
    matrixEntryCLM m a b H = H a b := rfl

private lemma perm_sign_sq_one {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Equiv.Perm ι) :
    ((Equiv.Perm.sign s : ℤ) : ℝ) * ((Equiv.Perm.sign s : ℤ) : ℝ) = 1 := by
  exact_mod_cast (by rw [← sq, ← Units.val_pow_eq_pow_val, Int.units_sq]; rfl :
    (Equiv.Perm.sign s : ℤ) * (Equiv.Perm.sign s : ℤ) = 1)

private noncomputable def minorPairSum {t k m : ℕ} (J : Matrix (Fin t) (Fin m) ℝ)
    (I K : Fin k → Fin m) : ℝ :=
  ∑ A : Fin k → Fin t, (J.submatrix A I).det * (J.submatrix A K).det

private lemma skyrmeTermGen_fderiv_eval {t m : ℕ} (k : ℕ)
    (gInvMat H : Matrix (Fin m) (Fin m) ℝ) (J : Matrix (Fin t) (Fin m) ℝ) :
    ((Nat.factorial (k + 1) : ℝ) ^ (-2 : ℤ)) *
        ∑ I : Fin (k + 1) → Fin m, ∑ K : Fin (k + 1) → Fin m, minorPairSum J I K *
          ∑ p : Fin (k + 1),
            (∏ q ∈ (Finset.univ : Finset (Fin (k + 1))).erase p, gInvMat (I q) (K q)) *
              H (I p) (K p) =
      ∑ i : Fin m, ∑ j : Fin m,
        ((1 / 2 : ℝ) * skyrmeStressTermGen (k + 1) gInvMat J i j) * H i j := by
  have hp_eq (p : Fin (k + 1)) :
      (∑ I : Fin (k + 1) → Fin m, ∑ K : Fin (k + 1) → Fin m, minorPairSum J I K *
        ((∏ q ∈ (Finset.univ : Finset (Fin (k + 1))).erase p, gInvMat (I q) (K q)) *
          H (I p) (K p))) =
      ∑ I : Fin (k + 1) → Fin m, ∑ K : Fin (k + 1) → Fin m, minorPairSum J I K *
        ((∏ q ∈ (Finset.univ : Finset (Fin (k + 1))).erase 0, gInvMat (I q) (K q)) *
          H (I 0) (K 0)) := by
    let s := Equiv.swap (0 : Fin (k + 1)) p
    let e : (Fin (k + 1) → Fin m) ≃ (Fin (k + 1) → Fin m) :=
      ⟨(· ∘ s), (· ∘ s), fun _ ↦ by ext; simp [s], fun _ ↦ by ext; simp [s]⟩
    refine Fintype.sum_equiv e _ _ fun I ↦ Fintype.sum_equiv e _ _ fun K ↦ ?_
    have hC : minorPairSum J (e I) (e K) = minorPairSum J I K :=
      Finset.sum_congr rfl fun A _ ↦ by
        rw [show J.submatrix A (e I) = (J.submatrix A I).submatrix id s from rfl,
          show J.submatrix A (e K) = (J.submatrix A K).submatrix id s from rfl,
          Matrix.det_permute', Matrix.det_permute']
        linear_combination (J.submatrix A I).det * (J.submatrix A K).det * perm_sign_sq_one s
    have hprod' : (∏ q ∈ (Finset.univ : Finset (Fin (k + 1))).erase p, gInvMat (I q) (K q)) =
        ∏ q ∈ (Finset.univ : Finset (Fin (k + 1))).erase 0, gInvMat ((e I) q) ((e K) q) :=
      Finset.prod_bij (fun q _ ↦ s q) (fun q hq ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ Finset.ne_of_mem_erase hq (by simpa [s] using congrArg s h), Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ s.injective h)
        (fun r hr ↦ ⟨s r, Finset.mem_erase.mpr ⟨fun h ↦ Finset.ne_of_mem_erase hr
          (by simpa [s] using congrArg s h), Finset.mem_univ _⟩, by simp [s]⟩)
        (fun _ _ ↦ by simp [e, s])
    rw [hC, hprod', show (e I) 0 = I p by simp [e, s], show (e K) 0 = K p by simp [e, s]]
  have hconsSum (f : (Fin (k + 1) → Fin m) → ℝ) : ∑ I : Fin (k + 1) → Fin m, f I =
      ∑ i : Fin m, ∑ I' : Fin k → Fin m, f (Fin.cons i I') := by
    let e : Fin m × (Fin k → Fin m) ≃ (Fin (k + 1) → Fin m) :=
      ⟨fun p ↦ Fin.cons p.1 p.2, fun I ↦ (I 0, fun r ↦ I r.succ),
        fun _ ↦ by ext <;> simp, fun I ↦ by ext r; refine Fin.cases (by simp) (fun _ ↦ by simp) r⟩
    rw [← Fintype.sum_equiv e (fun p ↦ f (Fin.cons p.1 p.2)) f (fun _ ↦ rfl),
      Fintype.sum_prod_type]
  have hprodCons (i j : Fin m) (I' K' : Fin k → Fin m) :
      (∏ q ∈ (Finset.univ : Finset (Fin (k + 1))).erase 0,
        gInvMat (Fin.cons (α := fun _ ↦ Fin m) i I' q)
          (Fin.cons (α := fun _ ↦ Fin m) j K' q)) = ∏ p : Fin k, gInvMat (I' p) (K' p) :=
    (Finset.prod_bij (fun (p : Fin k) _ ↦ p.succ)
      (fun p _ ↦ Finset.mem_erase.mpr ⟨p.succ_ne_zero, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.succ_inj.mp h) (fun q hq ↦ by
        rcases Fin.eq_zero_or_eq_succ q with rfl | ⟨p, rfl⟩
        · exact (Finset.ne_of_mem_erase hq rfl).elim
        · exact ⟨p, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ by simp)).symm
  have hswap :
      (∑ I : Fin (k + 1) → Fin m, ∑ K : Fin (k + 1) → Fin m, minorPairSum J I K *
          ∑ p : Fin (k + 1), (∏ q ∈ (Finset.univ : Finset (Fin (k + 1))).erase p,
            gInvMat (I q) (K q)) * H (I p) (K p)) =
      ∑ p : Fin (k + 1), ∑ I : Fin (k + 1) → Fin m, ∑ K : Fin (k + 1) → Fin m,
        minorPairSum J I K * ((∏ q ∈ (Finset.univ : Finset (Fin (k + 1))).erase p,
          gInvMat (I q) (K q)) * H (I p) (K p)) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  rw [hswap]; simp_rw [hp_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hconsSum]; simp_rw [hconsSum]
  have hcomm_fn (f : (Fin k → Fin m) → Fin m → ℝ) :
      (∑ I' : Fin k → Fin m, ∑ j : Fin m, f I' j) = ∑ j : Fin m, ∑ I' : Fin k → Fin m, f I' j :=
    Finset.sum_comm
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun _ _ ↦ hcomm_fn _]
  simp only [skyrmeStressTermGen, zpow_neg, zpow_two, ← sq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun I' _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun K' _ ↦ ?_
  rw [hprodCons, Fin.cons_zero, Fin.cons_zero]
  rw [show (∑ A : Fin (k + 1) → Fin t,
      (J.submatrix A (Fin.cons i I')).det * (J.submatrix A (Fin.cons j K')).det) =
    minorPairSum J (Fin.cons i I') (Fin.cons j K') from rfl]
  ring

private lemma hasFDerivAt_skyrmeTermGen {t m : ℕ} (n : ℕ)
    (gInvMat : Matrix (Fin m) (Fin m) ℝ) (J : Matrix (Fin t) (Fin m) ℝ) :
    HasFDerivAt (fun gI : Matrix (Fin m) (Fin m) ℝ ↦ skyrmeTermGen n gI J)
      (∑ i : Fin m, ∑ j : Fin m,
        ((1 / 2 : ℝ) * skyrmeStressTermGen n gInvMat J i j) • matrixEntryCLM m i j) gInvMat := by
  rcases n with _ | k
  · have hc : (fun gI : Matrix (Fin m) (Fin m) ℝ ↦ skyrmeTermGen 0 gI J) =
        fun _ ↦ skyrmeTermGen 0 gInvMat J := funext fun _ ↦ by simp [skyrmeTermGen]
    have hz : (∑ i : Fin m, ∑ j : Fin m,
        ((1 / 2 : ℝ) * skyrmeStressTermGen 0 gInvMat J i j) • matrixEntryCLM m i j) = 0 := by
      simp [skyrmeStressTermGen]
    rw [hc, hz]; exact hasFDerivAt_const _ gInvMat
  have hprod (I K : Fin (k + 1) → Fin m) :
      HasFDerivAt (fun gI : Matrix (Fin m) (Fin m) ℝ ↦ ∏ p : Fin (k + 1), gI (I p) (K p))
        (∑ p : Fin (k + 1),
          (∏ q ∈ (Finset.univ : Finset (Fin (k + 1))).erase p, gInvMat (I q) (K q)) •
            matrixEntryCLM m (I p) (K p)) gInvMat :=
    HasFDerivAt.finsetProd fun p _ ↦ (matrixEntryCLM m (I p) (K p)).hasFDerivAt
  have hF : HasFDerivAt
      (fun gI : Matrix (Fin m) (Fin m) ℝ ↦ ((Nat.factorial (k + 1) : ℝ) ^ (-2 : ℤ)) *
        ∑ I : Fin (k + 1) → Fin m, ∑ K : Fin (k + 1) → Fin m,
          (∏ p : Fin (k + 1), gI (I p) (K p)) * minorPairSum J I K)
      (((Nat.factorial (k + 1) : ℝ) ^ (-2 : ℤ)) •
        ∑ I : Fin (k + 1) → Fin m, ∑ K : Fin (k + 1) → Fin m, minorPairSum J I K •
          ∑ p : Fin (k + 1),
            (∏ q ∈ (Finset.univ : Finset (Fin (k + 1))).erase p, gInvMat (I q) (K q)) •
              matrixEntryCLM m (I p) (K p)) gInvMat :=
    (HasFDerivAt.fun_sum fun I _ ↦ HasFDerivAt.fun_sum fun K _ ↦
      (hprod I K).mul_const (minorPairSum J I K)).const_mul _
  have hFeq : (fun gI : Matrix (Fin m) (Fin m) ℝ ↦ skyrmeTermGen (k + 1) gI J) =
      fun gI ↦ ((Nat.factorial (k + 1) : ℝ) ^ (-2 : ℤ)) * ∑ I : Fin (k + 1) → Fin m,
        ∑ K : Fin (k + 1) → Fin m, (∏ p : Fin (k + 1), gI (I p) (K p)) * minorPairSum J I K :=
    funext fun gI ↦ by simp only [skyrmeTermGen, minorPairSum]
  rw [hFeq]; refine hF.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, matrixEntryCLM_apply]
  exact skyrmeTermGen_fderiv_eval k gInvMat H J

private lemma hasFDerivAt_skyrmeLagGen {t m : ℕ} (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (gInvMat : Matrix (Fin m) (Fin m) ℝ) (J : Matrix (Fin t) (Fin m) ℝ) :
    HasFDerivAt (fun gI : Matrix (Fin m) (Fin m) ℝ ↦ skyrmeLagGen d γ₀ γ V gI J)
      (-(∑ n ∈ Finset.Icc 1 d, γ n • ∑ i : Fin m, ∑ j : Fin m,
        ((1 / 2 : ℝ) * skyrmeStressTermGen n gInvMat J i j) • matrixEntryCLM m i j))
      gInvMat :=
  ((HasFDerivAt.fun_sum fun n _ ↦
    (hasFDerivAt_skyrmeTermGen n gInvMat J).const_mul (γ n)).const_add (γ₀ * V)).fun_neg

private lemma clm_sum_single_eval {m : ℕ} (f : Fin m → Fin m → ℝ) (i j : Fin m) :
    (∑ a : Fin m, ∑ b : Fin m, ((1 / 2 : ℝ) * f a b) • matrixEntryCLM m a b)
        (Matrix.single i j (1 : ℝ)) = (1 / 2 : ℝ) * f i j := by
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    matrixEntryCLM_apply]
  rw [Finset.sum_eq_single i (fun a _ hai ↦ Finset.sum_eq_zero fun b _ ↦ by simp [hai.symm])
    (fun hi ↦ (hi (Finset.mem_univ _)).elim), Finset.sum_eq_single j
    (fun b _ hbj ↦ by simp [hbj.symm]) (fun hj ↦ (hj (Finset.mem_univ _)).elim)]
  simp [Matrix.single_apply_same]

private lemma skyrmeStressGen_eq_metricVariation {t m : ℕ} (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (g gInvMat : Matrix (Fin m) (Fin m) ℝ) (J : Matrix (Fin t) (Fin m) ℝ) (i j : Fin m) :
    -2 * deriv (fun u : ℝ ↦
        skyrmeLagGen d γ₀ γ V (gInvMat + u • Matrix.single i j 1) J) 0 +
        g i j * skyrmeLagGen d γ₀ γ V gInvMat J =
      skyrmeStressGen d γ₀ γ V g gInvMat J i j := by
  have hf := hasFDerivAt_skyrmeLagGen d γ₀ γ V gInvMat J
  have hline : HasDerivAt (fun u : ℝ ↦ gInvMat + u • Matrix.single i j (1 : ℝ))
      (Matrix.single i j (1 : ℝ)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (Matrix.single i j (1 : ℝ))).const_add gInvMat)
      |>.congr_deriv (by simp)
  have hd : deriv (fun u : ℝ ↦ skyrmeLagGen d γ₀ γ V
      (gInvMat + u • Matrix.single i j (1 : ℝ)) J) 0 =
      (-(∑ n ∈ Finset.Icc 1 d, γ n • ∑ a : Fin m, ∑ b : Fin m,
        ((1 / 2 : ℝ) * skyrmeStressTermGen n gInvMat J a b) • matrixEntryCLM m a b))
        (Matrix.single i j (1 : ℝ)) :=
    (hf.comp_hasDerivAt_of_eq 0 hline (by simp)).deriv
  rw [hd]
  have hneg : (-(∑ n ∈ Finset.Icc 1 d, γ n • ∑ a : Fin m, ∑ b : Fin m,
        ((1 / 2 : ℝ) * skyrmeStressTermGen n gInvMat J a b) • matrixEntryCLM m a b))
        (Matrix.single i j (1 : ℝ)) =
      -(∑ n ∈ Finset.Icc 1 d, γ n *
        (∑ a : Fin m, ∑ b : Fin m,
          ((1 / 2 : ℝ) * skyrmeStressTermGen n gInvMat J a b) • matrixEntryCLM m a b)
          (Matrix.single i j (1 : ℝ))) := by
    simp [_root_.sum_apply, _root_.smul_apply]
  rw [hneg]; simp_rw [clm_sum_single_eval, skyrmeStressGen, ← mul_assoc _ (1 / 2 : ℝ),
    mul_comm _ (1 / 2 : ℝ), mul_assoc, ← Finset.mul_sum]
  ring

private lemma sum_det_submatrix_eq_rcg {d n : ℕ} (J : Matrix (Fin (d + 1)) (Fin d) ℝ)
    (I K : Fin n → Fin d) :
    ∑ A : Fin n → Fin (d + 1), (J.submatrix A I).det * (J.submatrix A K).det =
      (Nat.factorial n : ℝ) * ((Matrix.rightCauchyGreen J).submatrix I K).det := by
  classical
  let X : Matrix (Fin n) (Fin (d + 1)) ℝ := fun r a ↦ J a (I r)
  let Y : Matrix (Fin (d + 1)) (Fin n) ℝ := fun a c ↦ J a (K c)
  have hXY : X * Y = (Matrix.rightCauchyGreen J).submatrix I K := by
    ext r c; rw [Matrix.mul_apply]; simp [X, Y, Matrix.rightCauchyGreen_apply]
  have hpull : (∑ A : Fin n → Fin (d + 1), (J.submatrix A I).det * (J.submatrix A K).det) =
      ∑ A : Fin n → Fin (d + 1), (X.submatrix id A).det * (Y.submatrix A id).det :=
    Finset.sum_congr rfl fun A _ ↦ by
      rw [show (X.submatrix id A).det = (J.submatrix A I).det by rw [← Matrix.det_transpose]; rfl]
      rfl
  rw [hpull, ← hXY]
  have hperm (σ : Equiv.Perm (Fin n)) :
      (∑ A : Fin n → Fin (d + 1), (∏ r : Fin n, X r (A (σ r))) *
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * (Y.submatrix A id).det)) = (X * Y).det := by
    rw [Matrix.det_mul_eq_sum_prod_mul_det_submatrix X Y]
    let e : (Fin n → Fin (d + 1)) ≃ (Fin n → Fin (d + 1)) :=
      ⟨(· ∘ σ.symm), (· ∘ σ), fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩
    refine (Fintype.sum_equiv e _ _ fun A ↦ ?_).symm
    have hdet : (Y.submatrix (e A) id).det =
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (Y.submatrix A id).det := by
      rw [show Y.submatrix (e A) id = (Y.submatrix A id).submatrix σ.symm id from rfl,
        Matrix.det_permute, Equiv.Perm.sign_symm]
    simp only [e, Equiv.coe_fn_mk, Function.comp_apply, Equiv.symm_apply_apply] at hdet ⊢
    rw [hdet, ← mul_assoc ((Equiv.Perm.sign σ : ℤ) : ℝ), perm_sign_sq_one σ, one_mul]
  rw [← (by simp_rw [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul] :
    (∑ σ : Equiv.Perm (Fin n), ∑ A : Fin n → Fin (d + 1), (∏ r : Fin n, X r (A (σ r))) *
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * (Y.submatrix A id).det)) =
      (Nat.factorial n : ℝ) * (X * Y).det), Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  simp_rw [show ∀ σ : Equiv.Perm (Fin n), (∏ r, X r (A (σ r))) *
    (((Equiv.Perm.sign σ : ℤ) : ℝ) * (Y.submatrix A id).det) =
      (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r, X r (A (σ r))) * (Y.submatrix A id).det from
    fun _ ↦ by ring, ← Finset.sum_mul]
  congr 1; rw [Matrix.det_apply (X.submatrix id A)]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ ↦ ?_
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Units.smul_def, zsmul_eq_mul]
  congr 1; exact Fintype.prod_equiv σ _ _ fun r ↦ by simp

private lemma sum_inj_prod_eq_factorial_mul_esymm {d n : ℕ} (lam : Fin d → ℝ) :
    ∑ I : Fin n → Fin d, (if Function.Injective I then ∏ p : Fin n, lam (I p) else 0) =
      (Nat.factorial n : ℝ) * (MvPolynomial.esymm (Fin d) ℝ n).eval lam := by
  classical
  rw [← Finset.sum_filter]
  let img (I : Fin n → Fin d) : Finset (Fin d) := Finset.univ.image I
  have hmap : ∀ I ∈ (Finset.univ : Finset (Fin n → Fin d)).filter Function.Injective,
      img I ∈ (Finset.univ : Finset (Fin d)).powersetCard n := fun I hI ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective Finset.univ (Finset.mem_filter.mp hI).2,
        Finset.card_univ, Fintype.card_fin]⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun I ↦ ∏ p : Fin n, lam (I p))]
  simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hScard : S.card = n := (Finset.mem_powersetCard.mp hS).2
  have hconst : (∑ I ∈ ((Finset.univ : Finset (Fin n → Fin d)).filter
      Function.Injective).filter (fun I ↦ img I = S), ∏ p : Fin n, lam (I p)) =
      (((Finset.univ : Finset (Fin n → Fin d)).filter Function.Injective).filter
        (fun I ↦ img I = S)).card * ∏ x ∈ S, lam x := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]; refine Finset.sum_congr rfl fun I hI ↦ ?_
    rw [Finset.mem_filter, Finset.mem_filter] at hI
    rw [← hI.2, Finset.prod_image fun _ _ _ _ hab ↦ hI.1.2 hab]
  let P := {I : Fin n → Fin d // Function.Injective I ∧ img I = S}
  have hbij (I : P) : Function.Bijective (fun p : Fin n ↦ (⟨I.1 p,
      Eq.mp (congrArg (I.1 p ∈ ·) I.2.2) (Finset.mem_image_of_mem I.1 (Finset.mem_univ p))⟩ : S)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ I.2.1 (congrArg Subtype.val h), by simp [hScard]⟩
  let eS : (Fin n ≃ S) ≃ P :=
    { toFun := fun e ↦ ⟨fun p ↦ (e p).1, Subtype.val_injective.comp e.injective, by
        ext x; simp only [img, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ (e p).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩⟩
      invFun := fun I ↦ Equiv.ofBijective _ (hbij I)
      left_inv := fun _ ↦ Equiv.ext fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
  have hcard : (((Finset.univ : Finset (Fin n → Fin d)).filter Function.Injective).filter
      (fun I ↦ img I = S)).card = Nat.factorial n := by
    rw [Finset.filter_filter, ← Fintype.card_subtype,
      show Fintype.card {x : Fin n → Fin d // Function.Injective x ∧ img x = S} =
        Fintype.card P from rfl,
      ← Fintype.card_congr eS, Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin n))
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard]))),
      Fintype.card_perm, Fintype.card_fin]
  rw [hconst, hcard]

private lemma sum_inj_cons_prod_eq_factorial_mul_esymm {d m : ℕ} (lam : Fin d → ℝ) (i : Fin d) :
    ∑ I' : Fin m → Fin d,
        (if Function.Injective (Fin.cons i I') then ∏ p : Fin m, lam (I' p) else 0) =
      (Nat.factorial m : ℝ) * (MvPolynomial.esymm (Fin d) ℝ m).eval (Function.update lam i 0) := by
  rw [← sum_inj_prod_eq_factorial_mul_esymm]; refine Finset.sum_congr rfl fun I' _ ↦ ?_
  by_cases hI' : Function.Injective I'
  · by_cases hi : ∃ p : Fin m, I' p = i
    · rcases hi with ⟨p, rfl⟩
      have hnot : ¬ Function.Injective (Fin.cons (I' p) I') :=
        fun h ↦ Fin.succ_ne_zero p (h (by simp))
      rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hI').elim),
        Finset.prod_eq_zero (Finset.mem_univ p) (Function.update_self _ 0 lam)]
    · push Not at hi
      have hcons : Function.Injective (Fin.cons i I') := fun a b hab ↦ by
        rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
        · rfl
        · exact (hi b' (by simpa using hab.symm)).elim
        · exact (hi a' (by simpa using hab)).elim
        · exact congrArg Fin.succ (hI' (by simpa using hab))
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hcons).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hI').elim)]
      exact Finset.prod_congr rfl fun p _ ↦ (Function.update_of_ne (hi p) 0 lam).symm
  · have hnot : ¬ Function.Injective (Fin.cons i I') := fun h ↦
      hI' fun a b hab ↦ Fin.succ_injective _ (h (by simpa using hab))
    rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), ite_eq_right_iff.mpr (fun h ↦ (hI' h).elim)]

/-- Full inverse-metric antisymmetrized `2n`-derivative Skyrme term (line 98):
`(n!)⁻² ∑_{I, K} (∏_p g^{I_p K_p}) ∑_A det J[A, I] det J[A, K]`. -/
noncomputable def skyrmeTermAntisymMetricFull {d : ℕ} (n : ℕ)
    (gInvMat : Matrix (Fin d) (Fin d) ℝ) (J : Matrix (Fin (d + 1)) (Fin d) ℝ) : ℝ :=
  skyrmeTermGen n gInvMat J

/-- Definitional equation for `skyrmeTermAntisymMetricFull`. -/
theorem skyrmeTermAntisymMetricFull_def {d : ℕ} (n : ℕ)
    (gInvMat : Matrix (Fin d) (Fin d) ℝ) (J : Matrix (Fin (d + 1)) (Fin d) ℝ) :
    skyrmeTermAntisymMetricFull n gInvMat J = (Nat.factorial n : ℝ) ^ (-2 : ℤ) *
      ∑ I : Fin n → Fin d, ∑ K : Fin n → Fin d, (∏ p : Fin n, gInvMat (I p) (K p)) *
        ∑ A : Fin n → Fin (d + 1), (J.submatrix A I).det * (J.submatrix A K).det := by rfl

/-- At `n = 0`, `skyrmeTermAntisymMetricFull 0 gInvMat J = 1`. -/
@[simp] theorem skyrmeTermAntisymMetricFull_zero {d : ℕ} (gInvMat : Matrix (Fin d) (Fin d) ℝ)
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) :
    skyrmeTermAntisymMetricFull 0 gInvMat J = 1 := by simp [skyrmeTermAntisymMetricFull_def]

/-- For a diagonal inverse metric `Matrix.diagonal gInv`, `skyrmeTermAntisymMetricFull` coincides
with `skyrmeTermAntisymMetric`. -/
theorem skyrmeTermAntisymMetricFull_diagonal {d : ℕ} (n : ℕ) (gInv : Fin d → ℝ)
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) :
    skyrmeTermAntisymMetricFull n (Matrix.diagonal gInv) J = skyrmeTermAntisymMetric n J gInv := by
  rw [skyrmeTermAntisymMetricFull_def, skyrmeTermAntisymMetric_def]
  congr 1; refine Finset.sum_congr rfl fun I _ ↦ ?_; rw [Finset.sum_eq_single I]
  · simp_rw [Matrix.diagonal_apply_eq, sq]
  · intro K _ hKI; obtain ⟨p, hp⟩ := Function.ne_iff.mp hKI
    rw [Finset.prod_eq_zero (Finset.mem_univ p) (Matrix.diagonal_apply_ne gInv hp.symm), zero_mul]
  · intro hI; exact (hI (Finset.mem_univ I)).elim

/-- For the flat inverse metric `1 : Matrix (Fin d) (Fin d) ℝ`, `skyrmeTermAntisymMetricFull`
equals `skyrmeTermAntisym`. -/
@[simp] theorem skyrmeTermAntisymMetricFull_one_metric {d : ℕ} (n : ℕ)
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) :
    skyrmeTermAntisymMetricFull n (1 : Matrix (Fin d) (Fin d) ℝ) J = skyrmeTermAntisym n J := by
  rw [← Matrix.diagonal_one, skyrmeTermAntisymMetricFull_diagonal,
    skyrmeTermAntisymMetric_one_metric]

/-- Full inverse-metric Skyrme Lagrangian `ℒ(g⁻¹, J) = -(γ₀ V + ∑_{n=1}^d γ_n ℒ_{2n})`
(line 102 (`\eqref{2}`)). -/
noncomputable def skyrmeLagrangianFull (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (gInvMat : Matrix (Fin d) (Fin d) ℝ) (J : Matrix (Fin (d + 1)) (Fin d) ℝ) : ℝ :=
  skyrmeLagGen d γ₀ γ V gInvMat J

/-- Definitional equation for `skyrmeLagrangianFull`. -/
theorem skyrmeLagrangianFull_def (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (gInvMat : Matrix (Fin d) (Fin d) ℝ) (J : Matrix (Fin (d + 1)) (Fin d) ℝ) :
    skyrmeLagrangianFull d γ₀ γ V gInvMat J =
      -(γ₀ * V + ∑ n ∈ Finset.Icc 1 d, γ n * skyrmeTermAntisymMetricFull n gInvMat J) := by rfl

/-- Full static Skyrme energy density `ε = γ₀ V + ∑_{n=1}^d γ_n ℒ_{2n}`. -/
noncomputable def skyrmeEnergyDensityFull (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (gInvMat : Matrix (Fin d) (Fin d) ℝ) (J : Matrix (Fin (d + 1)) (Fin d) ℝ) : ℝ :=
  γ₀ * V + ∑ n ∈ Finset.Icc 1 d, γ n * skyrmeTermAntisymMetricFull n gInvMat J

/-- Definitional equation for `skyrmeEnergyDensityFull`. -/
theorem skyrmeEnergyDensityFull_def (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (gInvMat : Matrix (Fin d) (Fin d) ℝ) (J : Matrix (Fin (d + 1)) (Fin d) ℝ) :
    skyrmeEnergyDensityFull d γ₀ γ V gInvMat J =
      γ₀ * V + ∑ n ∈ Finset.Icc 1 d, γ n * skyrmeTermAntisymMetricFull n gInvMat J := by rfl

/-- Relation between `skyrmeLagrangianFull` and `skyrmeEnergyDensityFull`: `ℒ = -ε`. -/
theorem skyrmeLagrangianFull_eq_neg_energyDensityFull (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (gInvMat : Matrix (Fin d) (Fin d) ℝ) (J : Matrix (Fin (d + 1)) (Fin d) ℝ) :
    skyrmeLagrangianFull d γ₀ γ V gInvMat J = -skyrmeEnergyDensityFull d γ₀ γ V gInvMat J := by
  rw [skyrmeLagrangianFull_def, skyrmeEnergyDensityFull_def]

/-- Metric-variation contraction term `2 ∂ℒ_{2n}/∂g^{ij}` appearing in `T_{ij}`
(lines 358 (`\eqref{EnMomTen1}`), 392 (`\eqref{EnMomTen2}`)). -/
noncomputable def skyrmeStressTermFull {d : ℕ} (n : ℕ)
    (gInvMat : Matrix (Fin d) (Fin d) ℝ) (J : Matrix (Fin (d + 1)) (Fin d) ℝ)
    (i j : Fin d) : ℝ :=
  skyrmeStressTermGen n gInvMat J i j

/-- Definitional equation for `skyrmeStressTermFull`. -/
theorem skyrmeStressTermFull_def {d : ℕ} (n : ℕ) (gInvMat : Matrix (Fin d) (Fin d) ℝ)
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) (i j : Fin d) :
    skyrmeStressTermFull n gInvMat J i j = match n with
      | 0 => 0
      | k + 1 => (2 * ((k + 1 : ℕ) : ℝ) / (Nat.factorial (k + 1) : ℝ) ^ 2) *
          ∑ I' : Fin k → Fin d, ∑ K' : Fin k → Fin d, (∏ p : Fin k, gInvMat (I' p) (K' p)) *
            ∑ A : Fin (k + 1) → Fin (d + 1),
              (J.submatrix A (Fin.cons i I')).det * (J.submatrix A (Fin.cons j K')).det := by rfl

/-- Evaluation of `skyrmeStressTermFull` at `n = k + 1`. -/
theorem skyrmeStressTermFull_succ {d : ℕ} (k : ℕ) (gInvMat : Matrix (Fin d) (Fin d) ℝ)
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) (i j : Fin d) :
    skyrmeStressTermFull (k + 1) gInvMat J i j =
      (2 * ((k + 1 : ℕ) : ℝ) / (Nat.factorial (k + 1) : ℝ) ^ 2) *
        ∑ I' : Fin k → Fin d, ∑ K' : Fin k → Fin d, (∏ p : Fin k, gInvMat (I' p) (K' p)) *
          ∑ A : Fin (k + 1) → Fin (d + 1),
            (J.submatrix A (Fin.cons i I')).det * (J.submatrix A (Fin.cons j K')).det := by rfl

/-- Full spatial stress-energy tensor `T_{ij} = -2 ∂ℒ/∂g^{ij} + g_{ij} ℒ` for arbitrary metrics
`g, gInvMat` and Jacobian `J` (lines 358 (`\eqref{EnMomTen1}`), 392 (`\eqref{EnMomTen2}`),
614). -/
noncomputable def skyrmeStressSpatial (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (g gInvMat : Matrix (Fin d) (Fin d) ℝ) (J : Matrix (Fin (d + 1)) (Fin d) ℝ)
    (i j : Fin d) : ℝ :=
  skyrmeStressGen d γ₀ γ V g gInvMat J i j

/-- Definitional equation for `skyrmeStressSpatial`. -/
theorem skyrmeStressSpatial_def (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (g gInvMat : Matrix (Fin d) (Fin d) ℝ) (J : Matrix (Fin (d + 1)) (Fin d) ℝ) (i j : Fin d) :
    skyrmeStressSpatial d γ₀ γ V g gInvMat J i j =
      (∑ n ∈ Finset.Icc 1 d, γ n * skyrmeStressTermFull n gInvMat J i j) +
        g i j * skyrmeLagrangianFull d γ₀ γ V gInvMat J := by rfl

/-- Evaluation formula for `skyrmeStressSpatial`. -/
@[simp] theorem skyrmeStressSpatial_apply (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (g gInvMat : Matrix (Fin d) (Fin d) ℝ) (J : Matrix (Fin (d + 1)) (Fin d) ℝ) (i j : Fin d) :
    skyrmeStressSpatial d γ₀ γ V g gInvMat J i j =
      (∑ n ∈ Finset.Icc 1 d, γ n * skyrmeStressTermFull n gInvMat J i j) +
        g i j * skyrmeLagrangianFull d γ₀ γ V gInvMat J := by rfl

/-- Fréchet derivative of `gInvMat ↦ skyrmeLagrangianFull d γ₀ γ V gInvMat J` matching the
metric variation `-2 ∂ℒ/∂g^{ij} + g_{ij} ℒ = skyrmeStressSpatial`. -/
theorem hasFDerivAt_skyrmeLagrangianFull (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (gInvMat : Matrix (Fin d) (Fin d) ℝ) (J : Matrix (Fin (d + 1)) (Fin d) ℝ) :
    ∃ L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun gI : Matrix (Fin d) (Fin d) ℝ ↦ skyrmeLagrangianFull d γ₀ γ V gI J)
        L gInvMat ∧
      ∀ (g : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d),
        -2 * L (Matrix.single i j 1) + g i j * skyrmeLagrangianFull d γ₀ γ V gInvMat J =
          skyrmeStressSpatial d γ₀ γ V g gInvMat J i j := by
  refine ⟨_, hasFDerivAt_skyrmeLagGen d γ₀ γ V gInvMat J, fun g i j ↦ ?_⟩
  have hneg : (-(∑ n ∈ Finset.Icc 1 d, γ n • ∑ a : Fin d, ∑ b : Fin d,
        ((1 / 2 : ℝ) * skyrmeStressTermGen n gInvMat J a b) • matrixEntryCLM d a b))
        (Matrix.single i j (1 : ℝ)) =
      -(∑ n ∈ Finset.Icc 1 d, γ n *
        (∑ a : Fin d, ∑ b : Fin d,
          ((1 / 2 : ℝ) * skyrmeStressTermGen n gInvMat J a b) • matrixEntryCLM d a b)
          (Matrix.single i j (1 : ℝ))) := by
    simp [_root_.sum_apply, _root_.smul_apply]
  rw [hneg]; simp_rw [clm_sum_single_eval, skyrmeStressSpatial_apply, skyrmeStressTermFull,
    ← mul_assoc _ (1 / 2 : ℝ), mul_comm _ (1 / 2 : ℝ), mul_assoc, ← Finset.mul_sum]; ring

/-- Directional metric-variation formula `-2 d/du|_{u=0} ℒ(g⁻¹ + u E_{ij}) + g_{ij} ℒ = T_{ij}`
(line 614). -/
theorem skyrmeStressSpatial_eq_metricVariation (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (g gInvMat : Matrix (Fin d) (Fin d) ℝ) (J : Matrix (Fin (d + 1)) (Fin d) ℝ) (i j : Fin d) :
    -2 * deriv (fun u : ℝ ↦
        skyrmeLagrangianFull d γ₀ γ V (gInvMat + u • Matrix.single i j 1) J) 0 +
        g i j * skyrmeLagrangianFull d γ₀ γ V gInvMat J =
      skyrmeStressSpatial d γ₀ γ V g gInvMat J i j :=
  skyrmeStressGen_eq_metricVariation d γ₀ γ V g gInvMat J i j

private lemma sum_Icc_single {d m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ d) (γ : ℕ → ℝ)
    (hγ : ∀ n ∈ Finset.Icc 1 d, n ≠ m → γ n = 0) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 d, γ n * f n = γ m * f m :=
  Finset.sum_eq_single m (fun n hn hne ↦ by rw [hγ n hn hne, zero_mul])
    (fun h ↦ (h (Finset.mem_Icc.mpr ⟨hm1, hmd⟩)).elim)

/-- Explicit tensor contraction formula for the first BPS submodel stress-energy tensor
`T^{(1)}_{ij}` (line 358 (`\eqref{EnMomTen1}`)). -/
theorem firstSubmodel_skyrmeStressSpatial_eq {d : ℕ} (hd : 1 ≤ d) (γ₀ : ℝ) (γ : ℕ → ℝ)
    (hγ : ∀ n ∈ Finset.Ico 1 d, γ n = 0) (V : ℝ)
    (g gInvMat : Matrix (Fin d) (Fin d) ℝ) (J : Matrix (Fin (d + 1)) (Fin d) ℝ) (i j : Fin d) :
    skyrmeStressSpatial d γ₀ γ V g gInvMat J i j =
      (2 * (d : ℝ) * γ d / (Nat.factorial d : ℝ) ^ 2) *
          ∑ I' : Fin (d - 1) → Fin d, ∑ K' : Fin (d - 1) → Fin d,
            (∏ p : Fin (d - 1), gInvMat (I' p) (K' p)) *
              ∑ A : Fin d → Fin (d + 1),
                (J.submatrix A (Fin.cons i I' ∘ finCongr (Nat.sub_add_cancel hd).symm)).det *
                  (J.submatrix A (Fin.cons j K' ∘ finCongr (Nat.sub_add_cancel hd).symm)).det -
        g i j * γ₀ * V - g i j * (γ d * skyrmeTermAntisymMetricFull d gInvMat J) := by
  have hγ' : ∀ n ∈ Finset.Icc 1 d, n ≠ d → γ n = 0 := fun n hn hne ↦ by
    rw [Finset.mem_Icc] at hn; exact hγ n (Finset.mem_Ico.mpr ⟨hn.1, lt_of_le_of_ne hn.2 hne⟩)
  rw [skyrmeStressSpatial_apply, skyrmeLagrangianFull_def,
    sum_Icc_single hd le_rfl γ hγ', sum_Icc_single hd le_rfl γ hγ']
  rcases d with _ | k; · omega
  simp only [finCongr_refl, Equiv.coe_refl, Function.comp_id, skyrmeStressTermFull_succ]
  set S : ℝ := ∑ I' : Fin k → Fin (k + 1), ∑ K' : Fin k → Fin (k + 1),
    (∏ p : Fin k, gInvMat (I' p) (K' p)) * ∑ A : Fin (k + 1) → Fin (k + 1 + 1),
      (J.submatrix A (Fin.cons i I')).det * (J.submatrix A (Fin.cons j K')).det
  change γ (k + 1) * ((2 * ((k + 1 : ℕ) : ℝ) / (Nat.factorial (k + 1) : ℝ) ^ 2) * S) +
    g i j * -(γ₀ * V + γ (k + 1) * skyrmeTermAntisymMetricFull (k + 1) gInvMat J) =
    (2 * ((k + 1 : ℕ) : ℝ) * γ (k + 1) / (Nat.factorial (k + 1) : ℝ) ^ 2) * S -
      g i j * γ₀ * V - g i j * (γ (k + 1) * skyrmeTermAntisymMetricFull (k + 1) gInvMat J)
  ring

/-- Explicit tensor contraction formula for the second BPS submodel stress-energy tensor
`T^{(2)}_{ij}` (line 392 (`\eqref{EnMomTen2}`)). -/
theorem secondSubmodel_skyrmeStressSpatial_eq {N : ℕ} (hN : 1 ≤ N) (γ : ℕ → ℝ)
    (hγ : ∀ n ∈ Finset.Icc 1 (2 * N), n ≠ N → γ n = 0)
    (g gInvMat : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)
    (J : Matrix (Fin (2 * N + 1)) (Fin (2 * N)) ℝ) (i j : Fin (2 * N)) :
    skyrmeStressSpatial (2 * N) 0 γ 0 g gInvMat J i j =
      (((2 * N : ℕ) : ℝ) * γ N / (Nat.factorial N : ℝ) ^ 2) *
          ∑ I' : Fin (N - 1) → Fin (2 * N), ∑ K' : Fin (N - 1) → Fin (2 * N),
            (∏ p : Fin (N - 1), gInvMat (I' p) (K' p)) *
              ∑ A : Fin N → Fin (2 * N + 1),
                (J.submatrix A (Fin.cons i I' ∘ finCongr (Nat.sub_add_cancel hN).symm)).det *
                  (J.submatrix A (Fin.cons j K' ∘ finCongr (Nat.sub_add_cancel hN).symm)).det -
        g i j * (γ N * skyrmeTermAntisymMetricFull N gInvMat J) := by
  rw [skyrmeStressSpatial_apply, skyrmeLagrangianFull_def,
    sum_Icc_single hN (by omega) γ hγ, sum_Icc_single hN (by omega) γ hγ, zero_mul, zero_add]
  rcases N with _ | m; · omega
  simp only [finCongr_refl, Equiv.coe_refl, Function.comp_id, skyrmeStressTermFull_succ]
  set S : ℝ := ∑ I' : Fin m → Fin (2 * (m + 1)), ∑ K' : Fin m → Fin (2 * (m + 1)),
    (∏ p : Fin m, gInvMat (I' p) (K' p)) * ∑ A : Fin (m + 1) → Fin (2 * (m + 1) + 1),
      (J.submatrix A (Fin.cons i I')).det * (J.submatrix A (Fin.cons j K')).det
  change γ (m + 1) * ((2 * ((m + 1 : ℕ) : ℝ) / (Nat.factorial (m + 1) : ℝ) ^ 2) * S) +
    g i j * -(γ (m + 1) * skyrmeTermAntisymMetricFull (m + 1) gInvMat J) =
    (((2 * (m + 1) : ℕ) : ℝ) * γ (m + 1) / (Nat.factorial (m + 1) : ℝ) ^ 2) * S -
      g i j * (γ (m + 1) * skyrmeTermAntisymMetricFull (m + 1) gInvMat J)
  push_cast; ring

private lemma skyrmeTermAntisymMetricFull_diag_of_orth {d : ℕ} (n : ℕ)
    (gInvDiag : Fin d → ℝ) (J : Matrix (Fin (d + 1)) (Fin d) ℝ)
    (horth : ∀ a b : Fin d, a ≠ b → Matrix.rightCauchyGreen J a b = 0) :
    skyrmeTermAntisymMetricFull n (Matrix.diagonal gInvDiag) J =
      (MvPolynomial.esymm (Fin d) ℝ n).eval
        (fun k ↦ gInvDiag k * Matrix.rightCauchyGreen J k k) := by
  let s : Fin d → ℝ := fun k ↦ Matrix.rightCauchyGreen J k k
  let lam : Fin d → ℝ := fun k ↦ gInvDiag k * s k
  rw [skyrmeTermAntisymMetricFull_diagonal, skyrmeTermAntisymMetric_def]
  have hinner (I : Fin n → Fin d) :
      (∏ m : Fin n, gInvDiag (I m)) * ∑ A : Fin n → Fin (d + 1), (J.submatrix A I).det ^ 2 =
        (Nat.factorial n : ℝ) * (if Function.Injective I then ∏ m : Fin n, lam (I m) else 0) := by
    rw [show ∑ A : Fin n → Fin (d + 1), (J.submatrix A I).det ^ 2 =
      ∑ A : Fin n → Fin (d + 1), (J.submatrix A I).det * (J.submatrix A I).det by simp_rw [sq],
      sum_det_submatrix_eq_rcg]
    by_cases hI : Function.Injective I
    · have hsub : (Matrix.rightCauchyGreen J).submatrix I I =
          Matrix.diagonal (fun m ↦ s (I m)) := by
        ext r c; by_cases hrc : r = c
        · subst hrc; simp [s]
        · simpa [Matrix.rightCauchyGreen_apply, hrc] using horth (I r) (I c) (hI.ne hrc)
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hI).elim), hsub, Matrix.det_diagonal, ← mul_assoc,
        mul_comm (∏ m, gInvDiag (I m)), mul_assoc, ← Finset.prod_mul_distrib]
    · obtain ⟨r₁, r₂, heq, hne⟩ := Function.not_injective_iff.mp hI
      rw [ite_eq_right_iff.mpr (fun h ↦ (hI h).elim),
        Matrix.det_zero_of_row_eq hne (by ext c; simp [heq]), mul_zero, mul_zero]
  simp_rw [hinner, ← Finset.mul_sum, sum_inj_prod_eq_factorial_mul_esymm]
  have hfn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [zpow_neg, zpow_two, ← sq]; field_simp [hfn]; rfl

private lemma skyrmeStressTermFull_diag_of_orth {d : ℕ} (n : ℕ)
    (gInvDiag : Fin d → ℝ) (J : Matrix (Fin (d + 1)) (Fin d) ℝ)
    (horth : ∀ a b : Fin d, a ≠ b → Matrix.rightCauchyGreen J a b = 0) (i j : Fin d) :
    skyrmeStressTermFull n (Matrix.diagonal gInvDiag) J i j =
      if i = j then
        match n with
        | 0 => 0
        | k + 1 => 2 * Matrix.rightCauchyGreen J i i *
            (MvPolynomial.esymm (Fin d) ℝ k).eval
              (Function.update (fun m ↦ gInvDiag m * Matrix.rightCauchyGreen J m m) i 0)
      else 0 := by
  rcases n with _ | k; · simp [skyrmeStressTermFull_def]
  let s : Fin d → ℝ := fun m ↦ Matrix.rightCauchyGreen J m m
  let lam : Fin d → ℝ := fun m ↦ gInvDiag m * s m
  have hdiag (I' K' : Fin k → Fin d) (hne : I' ≠ K') :
      (∏ p : Fin k, Matrix.diagonal gInvDiag (I' p) (K' p)) = 0 := by
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hne
    exact Finset.prod_eq_zero (Finset.mem_univ p) (Matrix.diagonal_apply_ne gInvDiag hp)
  rw [skyrmeStressTermFull_succ]
  have hcol (I' : Fin k → Fin d) :
      (∑ K' : Fin k → Fin d, (∏ p : Fin k, Matrix.diagonal gInvDiag (I' p) (K' p)) *
        ∑ A : Fin (k + 1) → Fin (d + 1),
          (J.submatrix A (Fin.cons i I')).det * (J.submatrix A (Fin.cons j K')).det) =
      (∏ p : Fin k, gInvDiag (I' p)) * (Nat.factorial (k + 1) : ℝ) *
        ((Matrix.rightCauchyGreen J).submatrix (Fin.cons i I') (Fin.cons j I')).det := by
    rw [Finset.sum_eq_single I' (fun K' _ hKI ↦ by rw [hdiag I' K' hKI.symm, zero_mul])
      (fun h ↦ (h (Finset.mem_univ I')).elim), sum_det_submatrix_eq_rcg]
    simp only [Matrix.diagonal_apply_eq]; ring
  simp_rw [hcol]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    have hterm (I' : Fin k → Fin d) :
        (∏ p : Fin k, gInvDiag (I' p)) * (Nat.factorial (k + 1) : ℝ) *
            ((Matrix.rightCauchyGreen J).submatrix (Fin.cons i I') (Fin.cons i I')).det =
          ((Nat.factorial (k + 1) : ℝ) * s i) *
            (if Function.Injective (Fin.cons i I') then ∏ p : Fin k, lam (I' p) else 0) := by
      by_cases hcons : Function.Injective (Fin.cons i I')
      · have hsub : (Matrix.rightCauchyGreen J).submatrix (Fin.cons i I') (Fin.cons i I') =
            Matrix.diagonal (fun q ↦ s (Fin.cons (α := fun _ ↦ Fin d) i I' q)) := by
          ext r c; by_cases hrc : r = c
          · subst hrc; simp [s]
          · simpa [Matrix.rightCauchyGreen_apply, hrc] using horth _ _ (hcons.ne hrc)
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hcons).elim), hsub, Matrix.det_diagonal,
          Fin.prod_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        rw [show (∏ x : Fin k, gInvDiag (I' x)) * ↑(k + 1).factorial *
            (s i * ∏ x : Fin k, s (I' x)) =
          ↑(k + 1).factorial * s i * ((∏ x : Fin k, gInvDiag (I' x)) * ∏ x : Fin k, s (I' x))
          by ring, ← Finset.prod_mul_distrib]
      · obtain ⟨r₁, r₂, heq, hne⟩ := Function.not_injective_iff.mp hcons
        rw [ite_eq_right_iff.mpr (fun h ↦ (hcons h).elim),
          Matrix.det_zero_of_row_eq hne (by ext c; simp [heq]), mul_zero, mul_zero]
    simp_rw [hterm, ← Finset.mul_sum, sum_inj_cons_prod_eq_factorial_mul_esymm]
    have hfac1 : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (Nat.succ_ne_zero k)).symm
    have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hfac1]; field_simp [hfk, hfk1]; rfl
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hij h).elim)]
    have hzero (I' : Fin k → Fin d) :
        ((Matrix.rightCauchyGreen J).submatrix (Fin.cons i I') (Fin.cons j I')).det = 0 := by
      by_cases hi : ∃ p : Fin k, I' p = i
      · rcases hi with ⟨p, hp⟩
        exact Matrix.det_zero_of_row_eq (Fin.succ_ne_zero p).symm (by ext c; simp [hp])
      · push Not at hi
        refine Matrix.det_eq_zero_of_row_eq_zero 0 (Fin.cases ?_ (fun p ↦ ?_))
        · simpa [Matrix.rightCauchyGreen_apply] using horth i j hij
        · simpa [Matrix.rightCauchyGreen_apply] using horth i (I' p) (hi p).symm
    simp [hzero]

/-- **Off-diagonal vanishing of the spatial stress-energy tensor** (Section C, line 621): whenever
`g`, `gInvMat`, and `Jᵀ * J` are diagonal, `T_{ij} = 0` for all `i ≠ j`. -/
theorem skyrmeStressSpatial_off_diag_eq_zero {d : ℕ} (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (gDiag gInvDiag : Fin d → ℝ) (J : Matrix (Fin (d + 1)) (Fin d) ℝ)
    (horth : ∀ a b : Fin d, a ≠ b → Matrix.rightCauchyGreen J a b = 0)
    {i j : Fin d} (hij : i ≠ j) :
    skyrmeStressSpatial d γ₀ γ V (Matrix.diagonal gDiag) (Matrix.diagonal gInvDiag) J i j = 0 := by
  rw [skyrmeStressSpatial_apply, Matrix.diagonal_apply_ne gDiag hij, zero_mul, add_zero]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [skyrmeStressTermFull_diag_of_orth n gInvDiag J horth i j,
    ite_eq_right_iff.mpr (fun h ↦ (hij h).elim), mul_zero]

/-- **Diagonal reduction to `skyrmeStressDiag`**: when `g = diagonal gDiag`,
`gInvMat = diagonal gInvDiag` (`gDiag k * gInvDiag k = 1`), and `Jᵀ * J` is diagonal,
`T_{kk} = skyrmeStressDiag d γ₀ γ V gDiag (fun m ↦ gInvDiag m * (Jᵀ * J) m m) k`. -/
theorem skyrmeStressSpatial_diag_eq_skyrmeStressDiag {d : ℕ} (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (gDiag gInvDiag : Fin d → ℝ) (J : Matrix (Fin (d + 1)) (Fin d) ℝ)
    (hg : ∀ k : Fin d, gDiag k * gInvDiag k = 1)
    (horth : ∀ a b : Fin d, a ≠ b → Matrix.rightCauchyGreen J a b = 0) (k : Fin d) :
    skyrmeStressSpatial d γ₀ γ V (Matrix.diagonal gDiag) (Matrix.diagonal gInvDiag) J k k =
      skyrmeStressDiag d γ₀ γ V gDiag (fun m ↦ gInvDiag m * Matrix.rightCauchyGreen J m m) k := by
  let lam : Fin d → ℝ := fun m ↦ gInvDiag m * Matrix.rightCauchyGreen J m m
  rw [skyrmeStressSpatial_apply, skyrmeLagrangianFull_def, skyrmeStressDiag_apply,
    Matrix.diagonal_apply_eq]
  simp_rw [skyrmeTermAntisymMetricFull_diag_of_orth _ gInvDiag J horth,
    skyrmeStressTermFull_diag_of_orth _ gInvDiag J horth k k]
  simp only [↓reduceIte]
  have hterm : ∀ n ∈ Finset.Icc 1 d,
      γ n * (match n with
        | 0 => 0
        | m + 1 => 2 * Matrix.rightCauchyGreen J k k *
            (MvPolynomial.esymm (Fin d) ℝ m).eval (Function.update lam k 0)) -
        gDiag k * (γ n * (MvPolynomial.esymm (Fin d) ℝ n).eval lam) =
      -gDiag k * (γ n * (MvPolynomial.esymm (Fin d) ℝ n).eval (Function.update lam k (-lam k))) :=
    fun n hn ↦ by
      rcases n with _ | m; · exact absurd (Finset.mem_Icc.mp hn).1 (by decide)
      have hflip : (MvPolynomial.esymm (Fin d) ℝ (m + 1)).eval (Function.update lam k (-lam k)) =
          (MvPolynomial.esymm (Fin d) ℝ (m + 1)).eval lam -
            2 * lam k * (MvPolynomial.esymm (Fin d) ℝ m).eval (Function.update lam k 0) :=
        esymm_update_neg_eq_sub m lam k
      have hmul : gDiag k * lam k = Matrix.rightCauchyGreen J k k := by
        dsimp only [lam]; linear_combination Matrix.rightCauchyGreen J k k * hg k
      rw [hflip]; dsimp only; linear_combination -2 * γ (m + 1) *
        (MvPolynomial.esymm (Fin d) ℝ m).eval (Function.update lam k 0) * hmul
  have hsum : (∑ n ∈ Finset.Icc 1 d, γ n * (match n with
        | 0 => 0
        | m + 1 => 2 * Matrix.rightCauchyGreen J k k *
            (MvPolynomial.esymm (Fin d) ℝ m).eval (Function.update lam k 0))) -
      gDiag k * ∑ n ∈ Finset.Icc 1 d, γ n * (MvPolynomial.esymm (Fin d) ℝ n).eval lam =
      -gDiag k * ∑ n ∈ Finset.Icc 1 d,
        γ n * (MvPolynomial.esymm (Fin d) ℝ n).eval (Function.update lam k (-lam k)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl hterm
  linarith

private lemma hedgehogEven_strain_orth_diag {N : ℕ} (ξ : ℝ → ℝ) (w : Fin N → ℤ)
    (r : ℝ) (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ)
    (hr : r ≠ 0) (hsin : ∀ a, Real.sin (θ a) ≠ 0) (hcos : ∀ a, Real.cos (θ a) ≠ 0)
    (hξ : DifferentiableAt ℝ ξ r) :
    (∀ a b : Fin (2 * N), a ≠ b →
        Matrix.rightCauchyGreen (hedgehogJacobianEven N ξ w r θ φ) a b = 0) ∧
      (∀ k : Fin (2 * N), Geometry.Polyspherical.polysphericalInvMetricEvenDiag N r θ k *
          Matrix.rightCauchyGreen (hedgehogJacobianEven N ξ w r θ φ) k k =
        hedgehogStrainEigenvaluesEven N w (deriv ξ r) (Real.sin (ξ r) / r) k) := by
  have hM := metricStrainTensor_hedgehogJacobianEven_of_inv (ξ := ξ) (w := w) (r := r) (θ := θ) φ
    (gInv := Geometry.Polyspherical.polysphericalInvMetricEvenDiag N r θ)
    (fun k ↦ by simp [Geometry.Polyspherical.polysphericalInvMetricEvenDiag_apply,
      Geometry.Polyspherical.polysphericalMetricEvenDiag_def])
    hr hsin hcos hξ
  have hg_nn : ∀ k, 0 ≤ Geometry.Polyspherical.polysphericalInvMetricEvenDiag N r θ k := by
    intro k
    rw [Geometry.Polyspherical.polysphericalInvMetricEvenDiag_apply]
    exact inv_nonneg.mpr
      (Geometry.Polyspherical.polysphericalMetricEvenDiag_pos hr hsin hcos k).le
  refine ⟨fun a b hab ↦ ?_, fun k ↦ ?_⟩
  · have hrcg : Matrix.rightCauchyGreen (hedgehogJacobianEven N ξ w r θ φ) a b =
        ⟪hedgehogFieldEvenTangent N ξ w r θ φ a, hedgehogFieldEvenTangent N ξ w r θ φ b⟫_ℝ := by
      rw [Matrix.rightCauchyGreen_apply, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun c _ ↦ by simp [RCLike.inner_apply, mul_comm]
    rw [hrcg, inner_hedgehogFieldEvenTangent N w hξ θ φ a b,
      ite_eq_right_iff.mpr (fun h ↦ (hab h).elim)]
  · have hkk := congrFun (congrFun hM k) k
    rw [metricStrainTensor_diag _ hg_nn k, Matrix.diagonal_apply_eq] at hkk; exact hkk

private lemma hedgehogOdd_strain_orth_diag {N : ℕ} (ξ : ℝ → ℝ) (w : Fin N → ℤ)
    (r : ℝ) (θ : Fin N → ℝ) (φ : Fin N → ℝ)
    (hr : r ≠ 0) (hsin : ∀ a, Real.sin (θ a) ≠ 0)
    (hcos : ∀ a : Fin N, a.val ≠ 0 → Real.cos (θ a) ≠ 0) (hξ : DifferentiableAt ℝ ξ r) :
    (∀ a b : Fin (2 * N + 1), a ≠ b →
        Matrix.rightCauchyGreen (hedgehogJacobianOdd N ξ w r θ φ) a b = 0) ∧
      (∀ k : Fin (2 * N + 1), Geometry.Polyspherical.polysphericalInvMetricOddDiag N r θ k *
          Matrix.rightCauchyGreen (hedgehogJacobianOdd N ξ w r θ φ) k k =
        hedgehogStrainEigenvaluesOdd N w (deriv ξ r) (Real.sin (ξ r) / r) k) := by
  have hM := metricStrainTensor_hedgehogJacobianOdd_of_inv (ξ := ξ) (w := w) (r := r) (θ := θ) φ
    (gInv := Geometry.Polyspherical.polysphericalInvMetricOddDiag N r θ)
    (fun k ↦ by simp [Geometry.Polyspherical.polysphericalInvMetricOddDiag_apply,
      Geometry.Polyspherical.polysphericalMetricOddDiag_def])
    hr hsin hcos hξ
  have hg_nn : ∀ k, 0 ≤ Geometry.Polyspherical.polysphericalInvMetricOddDiag N r θ k := by
    intro k
    rw [Geometry.Polyspherical.polysphericalInvMetricOddDiag_apply]
    exact inv_nonneg.mpr
      (Geometry.Polyspherical.polysphericalMetricOddDiag_pos hr hsin hcos k).le
  refine ⟨fun a b hab ↦ ?_, fun k ↦ ?_⟩
  · have hrcg : Matrix.rightCauchyGreen (hedgehogJacobianOdd N ξ w r θ φ) a b =
        ⟪hedgehogFieldOddTangent N ξ w r θ φ a, hedgehogFieldOddTangent N ξ w r θ φ b⟫_ℝ := by
      rw [Matrix.rightCauchyGreen_apply, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun c _ ↦ by simp [RCLike.inner_apply, mul_comm]
    rw [hrcg, inner_hedgehogFieldOddTangent N w hξ θ φ a b,
      ite_eq_right_iff.mpr (fun h ↦ (hab h).elim)]
  · have hkk := congrFun (congrFun hM k) k
    rw [metricStrainTensor_diag _ hg_nn k, Matrix.diagonal_apply_eq] at hkk; exact hkk

/-- On the regular even polyspherical locus, the full spatial stress-energy tensor
`skyrmeStressSpatial` for `hedgehogJacobianEven` vanishes off the diagonal and matches
`skyrmeStressDiag` on the diagonal. -/
theorem skyrmeStressSpatial_hedgehogEven_eq {N : ℕ} (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (ξ : ℝ → ℝ) (w : Fin N → ℤ) {r : ℝ} (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ)
    (hr : r ≠ 0) (hsin : ∀ a, Real.sin (θ a) ≠ 0) (hcos : ∀ a, Real.cos (θ a) ≠ 0)
    (hξ : DifferentiableAt ℝ ξ r) (i j : Fin (2 * N)) :
    skyrmeStressSpatial (2 * N) γ₀ γ V
        (Matrix.diagonal (Geometry.Polyspherical.polysphericalMetricEvenDiag N r θ))
        (Matrix.diagonal (Geometry.Polyspherical.polysphericalInvMetricEvenDiag N r θ))
        (hedgehogJacobianEven N ξ w r θ φ) i j =
      if i = j then
        skyrmeStressDiag (2 * N) γ₀ γ V
          (Geometry.Polyspherical.polysphericalMetricEvenDiag N r θ)
          (hedgehogStrainEigenvaluesEven N w (deriv ξ r) (Real.sin (ξ r) / r)) i
      else 0 := by
  obtain ⟨horth, hdiag⟩ := hedgehogEven_strain_orth_diag ξ w r θ φ hr hsin hcos hξ
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    rw [skyrmeStressSpatial_diag_eq_skyrmeStressDiag γ₀ γ V _ _ _
      (Geometry.Polyspherical.polysphericalMetricEvenDiag_mul_inv hr hsin hcos) horth i,
      funext hdiag]
  · simp only [hij, ↓reduceIte]
    exact skyrmeStressSpatial_off_diag_eq_zero γ₀ γ V _ _ _ horth hij

/-- On the regular odd polyspherical locus, the full spatial stress-energy tensor
`skyrmeStressSpatial` for `hedgehogJacobianOdd` vanishes off the diagonal and matches
`skyrmeStressDiag` on the diagonal. -/
theorem skyrmeStressSpatial_hedgehogOdd_eq {N : ℕ} (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (ξ : ℝ → ℝ) (w : Fin N → ℤ) {r : ℝ} (θ : Fin N → ℝ) (φ : Fin N → ℝ)
    (hr : r ≠ 0) (hsin : ∀ a, Real.sin (θ a) ≠ 0)
    (hcos : ∀ a : Fin N, a.val ≠ 0 → Real.cos (θ a) ≠ 0)
    (hξ : DifferentiableAt ℝ ξ r) (i j : Fin (2 * N + 1)) :
    skyrmeStressSpatial (2 * N + 1) γ₀ γ V
        (Matrix.diagonal (Geometry.Polyspherical.polysphericalMetricOddDiag N r θ))
        (Matrix.diagonal (Geometry.Polyspherical.polysphericalInvMetricOddDiag N r θ))
        (hedgehogJacobianOdd N ξ w r θ φ) i j =
      if i = j then
        skyrmeStressDiag (2 * N + 1) γ₀ γ V
          (Geometry.Polyspherical.polysphericalMetricOddDiag N r θ)
          (hedgehogStrainEigenvaluesOdd N w (deriv ξ r) (Real.sin (ξ r) / r)) i
      else 0 := by
  obtain ⟨horth, hdiag⟩ := hedgehogOdd_strain_orth_diag ξ w r θ φ hr hsin hcos hξ
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    rw [skyrmeStressSpatial_diag_eq_skyrmeStressDiag γ₀ γ V _ _ _
      (Geometry.Polyspherical.polysphericalMetricOddDiag_mul_inv hr hsin hcos) horth i,
      funext hdiag]
  · simp only [hij, ↓reduceIte]
    exact skyrmeStressSpatial_off_diag_eq_zero γ₀ γ V _ _ _ horth hij

/-- Static `(d + 1) × (d + 1)` spacetime metric `ds² = -dt² + g_{ij} dx^i dx^j` (line 66). -/
def skyrmeSpacetimeMetric {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun μ ν ↦
    Fin.cases (Fin.cases (-1) (fun _ ↦ 0) ν) (fun i ↦ Fin.cases 0 (fun j ↦ g i j) ν) μ

/-- Temporal entry `(0, 0)` of `skyrmeSpacetimeMetric`. -/
@[simp] theorem skyrmeSpacetimeMetric_zero_zero {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ) :
    skyrmeSpacetimeMetric g 0 0 = -1 := by rw [skyrmeSpacetimeMetric]; simp
/-- Mixed entry `(0, j + 1)` of `skyrmeSpacetimeMetric`. -/
@[simp] theorem skyrmeSpacetimeMetric_zero_succ {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ)
    (j : Fin d) : skyrmeSpacetimeMetric g 0 j.succ = 0 := by rw [skyrmeSpacetimeMetric]; simp
/-- Mixed entry `(i + 1, 0)` of `skyrmeSpacetimeMetric`. -/
@[simp] theorem skyrmeSpacetimeMetric_succ_zero {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ)
    (i : Fin d) : skyrmeSpacetimeMetric g i.succ 0 = 0 := by rw [skyrmeSpacetimeMetric]; simp
/-- Spatial block entry `(i + 1, j + 1)` of `skyrmeSpacetimeMetric`. -/
@[simp] theorem skyrmeSpacetimeMetric_succ_succ {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) : skyrmeSpacetimeMetric g i.succ j.succ = g i j := by
  rw [skyrmeSpacetimeMetric]; simp
/-- Static `(d + 1) × (d + 1)` inverse spacetime metric `g^{00} = -1`, `g^{0j} = 0`,
`g^{ij} = gInvMat i j`. -/
def skyrmeSpacetimeInvMetric {d : ℕ} (gInvMat : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  skyrmeSpacetimeMetric gInvMat
/-- Temporal entry `(0, 0)` of `skyrmeSpacetimeInvMetric`. -/
@[simp] theorem skyrmeSpacetimeInvMetric_zero_zero {d : ℕ} (gInvMat : Matrix (Fin d) (Fin d) ℝ) :
    skyrmeSpacetimeInvMetric gInvMat 0 0 = -1 := skyrmeSpacetimeMetric_zero_zero gInvMat
/-- Mixed entry `(0, j + 1)` of `skyrmeSpacetimeInvMetric`. -/
@[simp] theorem skyrmeSpacetimeInvMetric_zero_succ {d : ℕ} (gInvMat : Matrix (Fin d) (Fin d) ℝ)
    (j : Fin d) : skyrmeSpacetimeInvMetric gInvMat 0 j.succ = 0 :=
  skyrmeSpacetimeMetric_zero_succ gInvMat j
/-- Mixed entry `(i + 1, 0)` of `skyrmeSpacetimeInvMetric`. -/
@[simp] theorem skyrmeSpacetimeInvMetric_succ_zero {d : ℕ} (gInvMat : Matrix (Fin d) (Fin d) ℝ)
    (i : Fin d) : skyrmeSpacetimeInvMetric gInvMat i.succ 0 = 0 :=
  skyrmeSpacetimeMetric_succ_zero gInvMat i
/-- Spatial block entry `(i + 1, j + 1)` of `skyrmeSpacetimeInvMetric`. -/
@[simp] theorem skyrmeSpacetimeInvMetric_succ_succ {d : ℕ} (gInvMat : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) : skyrmeSpacetimeInvMetric gInvMat i.succ j.succ = gInvMat i j :=
  skyrmeSpacetimeMetric_succ_succ gInvMat i j
/-- Static spacetime `(d + 1) × (d + 1)` Jacobian with `∂_0 φ^a = 0` (line 109) and spatial
columns `J a i`. -/
def skyrmeStaticJacobian {d : ℕ} (J : Matrix (Fin (d + 1)) (Fin d) ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun a μ ↦ Fin.cases 0 (fun i ↦ J a i) μ
/-- Temporal column `(a, 0)` of `skyrmeStaticJacobian`. -/
@[simp] theorem skyrmeStaticJacobian_apply_zero {d : ℕ} (J : Matrix (Fin (d + 1)) (Fin d) ℝ)
    (a : Fin (d + 1)) : skyrmeStaticJacobian J a 0 = 0 := by rw [skyrmeStaticJacobian]; simp
/-- Spatial columns `(a, i + 1)` of `skyrmeStaticJacobian`. -/
@[simp] theorem skyrmeStaticJacobian_apply_succ {d : ℕ} (J : Matrix (Fin (d + 1)) (Fin d) ℝ)
    (a : Fin (d + 1)) (i : Fin d) : skyrmeStaticJacobian J a i.succ = J a i := by
  rw [skyrmeStaticJacobian]; simp

/-- Full spacetime Skyrme Lagrangian `ℒ_{d+1}(g_{(d+1)}^{-1}, J_{(d+1)})`
(line 107 (`\eqref{SkyrmeAction}`)). -/
noncomputable def skyrmeSpacetimeLagrangian (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (gInvSt JSt : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : ℝ :=
  skyrmeLagGen d γ₀ γ V gInvSt JSt

/-- Definitional equation for `skyrmeSpacetimeLagrangian`. -/
theorem skyrmeSpacetimeLagrangian_def (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (gInvSt JSt : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    skyrmeSpacetimeLagrangian d γ₀ γ V gInvSt JSt =
      -(γ₀ * V + ∑ n ∈ Finset.Icc 1 d, γ n * (Nat.factorial n : ℝ) ^ (-2 : ℤ) *
        ∑ I : Fin n → Fin (d + 1), ∑ K : Fin n → Fin (d + 1),
          (∏ p : Fin n, gInvSt (I p) (K p)) *
            ∑ A : Fin n → Fin (d + 1), (JSt.submatrix A I).det * (JSt.submatrix A K).det) := by
  rw [skyrmeSpacetimeLagrangian, skyrmeLagGen]; simp_rw [skyrmeTermGen, mul_assoc]

/-- Full static `(d + 1) × (d + 1)` spacetime stress-energy tensor
`T_{μν} = -2 ∂ℒ_{d+1}/∂g_{(d+1)}^{μν} + g_{(d+1), μν} ℒ_{d+1}` (lines 363, 614). -/
noncomputable def skyrmeSpacetimeStress (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (g gInvMat : Matrix (Fin d) (Fin d) ℝ) (J : Matrix (Fin (d + 1)) (Fin d) ℝ)
    (μ ν : Fin (d + 1)) : ℝ :=
  skyrmeStressGen d γ₀ γ V (skyrmeSpacetimeMetric g) (skyrmeSpacetimeInvMetric gInvMat)
    (skyrmeStaticJacobian J) μ ν

/-- Definitional equation for `skyrmeSpacetimeStress`. -/
theorem skyrmeSpacetimeStress_def (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (g gInvMat : Matrix (Fin d) (Fin d) ℝ) (J : Matrix (Fin (d + 1)) (Fin d) ℝ)
    (μ ν : Fin (d + 1)) :
    skyrmeSpacetimeStress d γ₀ γ V g gInvMat J μ ν =
      (∑ n ∈ Finset.Icc 1 d,
          γ n * (match n with
          | 0 => 0
          | k + 1 => (2 * ((k + 1 : ℕ) : ℝ) / (Nat.factorial (k + 1) : ℝ) ^ 2) *
            ∑ I' : Fin k → Fin (d + 1), ∑ K' : Fin k → Fin (d + 1),
              (∏ p : Fin k, skyrmeSpacetimeInvMetric gInvMat (I' p) (K' p)) *
                ∑ A : Fin (k + 1) → Fin (d + 1),
                  ((skyrmeStaticJacobian J).submatrix A (Fin.cons μ I')).det *
                    ((skyrmeStaticJacobian J).submatrix A (Fin.cons ν K')).det)) +
        skyrmeSpacetimeMetric g μ ν * skyrmeSpacetimeLagrangian d γ₀ γ V
          (skyrmeSpacetimeInvMetric gInvMat) (skyrmeStaticJacobian J) := by rfl

/-- Static spacetime metric-variation formula
`-2 d/du|_{u=0} ℒ_{d+1}(g_{(d+1)}^{-1} + u E_{μν}) + g_{(d+1), μν} ℒ_{d+1} = T_{μν}`. -/
theorem skyrmeSpacetimeStress_eq_metricVariation (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (g gInvMat : Matrix (Fin d) (Fin d) ℝ) (J : Matrix (Fin (d + 1)) (Fin d) ℝ)
    (μ ν : Fin (d + 1)) :
    -2 * deriv (fun u : ℝ ↦
        skyrmeSpacetimeLagrangian d γ₀ γ V
          (skyrmeSpacetimeInvMetric gInvMat + u • Matrix.single μ ν 1)
          (skyrmeStaticJacobian J)) 0 +
        skyrmeSpacetimeMetric g μ ν *
          skyrmeSpacetimeLagrangian d γ₀ γ V (skyrmeSpacetimeInvMetric gInvMat)
            (skyrmeStaticJacobian J) =
      skyrmeSpacetimeStress d γ₀ γ V g gInvMat J μ ν :=
  skyrmeStressGen_eq_metricVariation d γ₀ γ V (skyrmeSpacetimeMetric g)
    (skyrmeSpacetimeInvMetric gInvMat) (skyrmeStaticJacobian J) μ ν

private lemma sum_fin_succ_of_eq_zero {d k : ℕ} (f : (Fin k → Fin (d + 1)) → ℝ)
    (hf : ∀ I : Fin k → Fin (d + 1), (∃ p, I p = 0) → f I = 0) :
    ∑ I : Fin k → Fin (d + 1), f I = ∑ I' : Fin k → Fin d, f (fun p ↦ (I' p).succ) := by
  classical
  have hz : (∑ I : {I : Fin k → Fin (d + 1) // ¬ ∀ p, I p ≠ 0}, f I.1) = 0 :=
    Finset.sum_eq_zero fun I _ ↦ hf I.1 (by simpa using I.2)
  rw [← Fintype.sum_subtype_add_sum_subtype (fun I : Fin k → Fin (d + 1) ↦ ∀ p, I p ≠ 0) f,
    hz, add_zero]
  let e : (Fin k → Fin d) ≃ {I : Fin k → Fin (d + 1) // ∀ p, I p ≠ 0} :=
    ⟨fun I' ↦ ⟨fun p ↦ (I' p).succ, fun p ↦ Fin.succ_ne_zero _⟩,
     fun I p ↦ Fin.pred (I.1 p) (I.2 p), fun _ ↦ funext fun _ ↦ Fin.pred_succ _,
     fun I ↦ Subtype.ext (funext fun p ↦ Fin.succ_pred (I.1 p) (I.2 p))⟩
  exact (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm

private lemma skyrmeTermGen_static_eq {d : ℕ} (n : ℕ) (gInvMat : Matrix (Fin d) (Fin d) ℝ)
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) :
    skyrmeTermGen n (skyrmeSpacetimeInvMetric gInvMat) (skyrmeStaticJacobian J) =
      skyrmeTermAntisymMetricFull n gInvMat J := by
  have hz_det {k : ℕ} {I : Fin k → Fin (d + 1)} (p : Fin k) (hp : I p = 0)
      (A : Fin k → Fin (d + 1)) : ((skyrmeStaticJacobian J).submatrix A I).det = 0 := by
    rw [← Matrix.det_transpose]; exact Matrix.det_eq_zero_of_row_eq_zero p (fun _ ↦ by simp [hp])
  rw [skyrmeTermAntisymMetricFull, skyrmeTermGen, skyrmeTermGen]; congr 1
  rw [sum_fin_succ_of_eq_zero _ fun I ⟨p, hp⟩ ↦ Finset.sum_eq_zero fun K _ ↦ by simp [hz_det p hp]]
  refine Finset.sum_congr rfl fun I' _ ↦ ?_
  rw [sum_fin_succ_of_eq_zero _ fun K ⟨p, hp⟩ ↦ by simp [hz_det p hp]]
  exact Finset.sum_congr rfl fun K' _ ↦ congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun p _ ↦ by simp) rfl

private lemma skyrmeStressTermGen_static_eq {d : ℕ} (n : ℕ) (gInvMat : Matrix (Fin d) (Fin d) ℝ)
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) (μ ν : Fin (d + 1)) :
    skyrmeStressTermGen n (skyrmeSpacetimeInvMetric gInvMat) (skyrmeStaticJacobian J) μ ν =
      Fin.cases (fun _ ↦ 0)
        (fun i ↦ Fin.cases 0 (fun j ↦ skyrmeStressTermFull n gInvMat J i j)) μ ν := by
  rcases n with _ | k
  · refine Fin.cases (by simp [skyrmeStressTermGen])
      (fun i ↦ Fin.cases (by simp [skyrmeStressTermGen])
        (fun j ↦ by simp [skyrmeStressTermGen, skyrmeStressTermFull_def]) ν) μ
  have hz0 (A : Fin (k + 1) → Fin (d + 1)) (I' : Fin k → Fin (d + 1)) :
      ((skyrmeStaticJacobian J).submatrix A (Fin.cons 0 I')).det = 0 := by
    rw [← Matrix.det_transpose]; exact Matrix.det_eq_zero_of_row_eq_zero 0 (fun _ ↦ by simp)
  refine Fin.cases (by simp [skyrmeStressTermGen, hz0])
    (fun i ↦ Fin.cases (by simp [skyrmeStressTermGen, hz0]) (fun j ↦ ?_) ν) μ
  simp only [skyrmeStressTermFull_succ, skyrmeStressTermGen, Fin.cases_succ]; congr 1
  have hzp (i₀ : Fin d) (I' : Fin k → Fin (d + 1)) (hI' : ∃ p, I' p = 0)
      (A : Fin (k + 1) → Fin (d + 1)) :
      ((skyrmeStaticJacobian J).submatrix A (Fin.cons i₀.succ I')).det = 0 := by
    rcases hI' with ⟨p, hp⟩; rw [← Matrix.det_transpose]
    exact Matrix.det_eq_zero_of_row_eq_zero p.succ (fun _ ↦ by simp [hp])
  rw [sum_fin_succ_of_eq_zero _ fun I' hI' ↦ Finset.sum_eq_zero fun K' _ ↦ by simp [hzp i I' hI']]
  refine Finset.sum_congr rfl fun I'' _ ↦ ?_
  rw [sum_fin_succ_of_eq_zero _ fun K' hK' ↦ by simp [hzp j K' hK']]
  refine Finset.sum_congr rfl fun K'' _ ↦ congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun p _ ↦ by simp) (Finset.sum_congr rfl fun A _ ↦ by
      rw [show (skyrmeStaticJacobian J).submatrix A (Fin.cons i.succ (fun p ↦ (I'' p).succ)) =
          J.submatrix A (Fin.cons i I'') from by ext r c; refine Fin.cases (by simp) (by simp) c,
        show (skyrmeStaticJacobian J).submatrix A (Fin.cons j.succ (fun p ↦ (K'' p).succ)) =
          J.submatrix A (Fin.cons j K'') from by ext r c; refine Fin.cases (by simp) (by simp) c])

/-- Static spacetime Lagrangian reduces to the static spatial Lagrangian `-ε`. -/
theorem skyrmeSpacetimeLagrangian_static_eq (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (gInvMat : Matrix (Fin d) (Fin d) ℝ) (J : Matrix (Fin (d + 1)) (Fin d) ℝ) :
    skyrmeSpacetimeLagrangian d γ₀ γ V (skyrmeSpacetimeInvMetric gInvMat)
        (skyrmeStaticJacobian J) =
      skyrmeLagrangianFull d γ₀ γ V gInvMat J := by
  rw [skyrmeSpacetimeLagrangian, skyrmeLagrangianFull, skyrmeLagGen, skyrmeLagGen]
  congr 2; exact Finset.sum_congr rfl fun n _ ↦ by
    rw [skyrmeTermGen_static_eq, skyrmeTermAntisymMetricFull]

/-- Temporal energy component `T_{00} = ε` (lines 363, 397 (`\eqref{EnergDenSUb2}`), 428). -/
theorem skyrmeSpacetimeStress_zero_zero (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (g gInvMat : Matrix (Fin d) (Fin d) ℝ) (J : Matrix (Fin (d + 1)) (Fin d) ℝ) :
    skyrmeSpacetimeStress d γ₀ γ V g gInvMat J 0 0 =
      skyrmeEnergyDensityFull d γ₀ γ V gInvMat J := by
  rw [skyrmeSpacetimeStress, skyrmeStressGen]
  simp only [skyrmeStressTermGen_static_eq, Fin.cases_zero, mul_zero, Finset.sum_const_zero,
    zero_add, skyrmeSpacetimeMetric_zero_zero]
  have hlag := skyrmeSpacetimeLagrangian_static_eq d γ₀ γ V gInvMat J
  rw [skyrmeSpacetimeLagrangian, skyrmeLagrangianFull_eq_neg_energyDensityFull] at hlag
  rw [hlag]; ring

/-- Mixed time-space stress components vanish: `T_{0, j+1} = 0` (lines 363, 428). -/
theorem skyrmeSpacetimeStress_zero_succ (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (g gInvMat : Matrix (Fin d) (Fin d) ℝ) (J : Matrix (Fin (d + 1)) (Fin d) ℝ) (j : Fin d) :
    skyrmeSpacetimeStress d γ₀ γ V g gInvMat J 0 j.succ = 0 := by
  rw [skyrmeSpacetimeStress, skyrmeStressGen]; simp [skyrmeStressTermGen_static_eq]

/-- Mixed space-time stress components vanish: `T_{i+1, 0} = 0` (lines 363, 428). -/
theorem skyrmeSpacetimeStress_succ_zero (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (g gInvMat : Matrix (Fin d) (Fin d) ℝ) (J : Matrix (Fin (d + 1)) (Fin d) ℝ) (i : Fin d) :
    skyrmeSpacetimeStress d γ₀ γ V g gInvMat J i.succ 0 = 0 := by
  rw [skyrmeSpacetimeStress, skyrmeStressGen]; simp [skyrmeStressTermGen_static_eq]

/-- Spatial block of `skyrmeSpacetimeStress` coincides with `skyrmeStressSpatial`. -/
theorem skyrmeSpacetimeStress_succ_succ (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (g gInvMat : Matrix (Fin d) (Fin d) ℝ) (J : Matrix (Fin (d + 1)) (Fin d) ℝ) (i j : Fin d) :
    skyrmeSpacetimeStress d γ₀ γ V g gInvMat J i.succ j.succ =
      skyrmeStressSpatial d γ₀ γ V g gInvMat J i j := by
  rw [skyrmeSpacetimeStress, skyrmeStressGen]
  have hlag := skyrmeSpacetimeLagrangian_static_eq d γ₀ γ V gInvMat J
  rw [skyrmeSpacetimeLagrangian, skyrmeLagrangianFull] at hlag
  simp [skyrmeStressTermGen_static_eq, hlag, skyrmeStressSpatial_apply, skyrmeLagrangianFull]

private lemma firstSubmodel_skyrmeSpacetimeStress_of_orth {N d : ℕ} (hd1 : 1 ≤ d) (hdiv : N = d / 2)
    {σ γ₀ s r : ℝ} {γ : ℕ → ℝ} (hγ : ∀ n ∈ Finset.Ico 1 d, γ n = 0)
    (hσ : σ ^ 2 = 1) (hγ₀ : 0 ≤ γ₀) (hγd : 0 < γ d) (w : Fin N → ℤ) (ξ : ℝ → ℝ)
    (gDiag gInvDiag : Fin d → ℝ) (J : Matrix (Fin (d + 1)) (Fin d) ℝ)
    (hg : ∀ k : Fin d, gDiag k * gInvDiag k = 1)
    (horth : ∀ a b : Fin d, a ≠ b → Matrix.rightCauchyGreen J a b = 0)
    (hprod_lam : (MvPolynomial.esymm (Fin d) ℝ d).eval
        (fun k ↦ gInvDiag k * Matrix.rightCauchyGreen J k k) =
      (Real.sin (ξ r) / r) ^ (2 * (d - 1)) * deriv ξ r ^ 2 *
        windingK d (d - 1) (w ∘ Fin.cast hdiv.symm) +
        (Real.sin (ξ r) / r) ^ (2 * d) * windingK d d (w ∘ Fin.cast hdiv.symm))
    (hbog : IsFirstSubmodelBogomolnyiPm σ d (∏ j : Fin N, (w j : ℝ)) γ₀ (γ d) s ξ r) :
    let g := Matrix.diagonal gDiag; let gInv := Matrix.diagonal gInvDiag
    let V := pionMassPotential s (ξ r)
    skyrmeSpacetimeStress d γ₀ γ V g gInv J 0 0 =
        firstSubmodelEnergyDensity d (∏ j : Fin N, (w j : ℝ)) γ₀ (γ d) s ξ r ∧
      skyrmeSpacetimeStress d γ₀ γ V g gInv J 0 0 = 2 * (γ₀ * V) ∧
      (∀ j : Fin d, skyrmeSpacetimeStress d γ₀ γ V g gInv J 0 j.succ = 0) ∧
      (∀ i : Fin d, skyrmeSpacetimeStress d γ₀ γ V g gInv J i.succ 0 = 0) ∧
      (∀ i j : Fin d, skyrmeSpacetimeStress d γ₀ γ V g gInv J i.succ j.succ = 0) := by
  intro g gInv V
  have hsat := firstSubmodel_sat_of_esymm hd1 hdiv hσ hγ₀ hγd w ξ _ hprod_lam hbog
  have heps : skyrmeEnergyDensityFull d γ₀ γ V gInv J = 2 * (γ₀ * V) := by
    rw [skyrmeEnergyDensityFull_def, sum_Icc_single hd1 le_rfl γ (fun n hn hne ↦ by
        rw [Finset.mem_Icc] at hn; exact hγ n (Finset.mem_Ico.mpr ⟨hn.1, lt_of_le_of_ne hn.2 hne⟩)),
      skyrmeTermAntisymMetricFull_diag_of_orth d gInvDiag J horth, esymm_top_eval_prod] at *
    linarith
  have heq := (firstSubmodelPm_energyDensity_equipartition hσ hγ₀ hγd hbog).2
  refine ⟨?_, ?_, fun j ↦ skyrmeSpacetimeStress_zero_succ _ _ _ _ _ _ _ j,
      fun i ↦ skyrmeSpacetimeStress_succ_zero _ _ _ _ _ _ _ i, fun i j ↦ ?_⟩
  · rw [skyrmeSpacetimeStress_zero_zero, heps, heq]
  · rw [skyrmeSpacetimeStress_zero_zero, heps]
  · rw [skyrmeSpacetimeStress_succ_succ]
    by_cases hij : i = j
    · subst hij; rw [skyrmeStressSpatial_diag_eq_skyrmeStressDiag γ₀ γ V _ _ J hg horth i]
      exact firstSubmodel_skyrmeStressDiag_eq_zero_of_sat hd1 γ₀ γ hγ V _ _ hsat i
    · exact skyrmeStressSpatial_off_diag_eq_zero γ₀ γ V _ _ J horth hij

/-- Complete spacetime stress-energy tensor for the first BPS submodel in even dimension `2 * N`
along an `IsFirstSubmodelBogomolnyiPm` solution (lines 363, 633):
`T_{00} = ε = 2 γ₀ V`, `T_{0, j+1} = T_{i+1, 0} = 0`, and `T_{i+1, j+1} = 0`. -/
theorem firstSubmodel_skyrmeSpacetimeStress_hedgehogEven {N : ℕ} (hN : 1 ≤ N)
    {σ γ₀ s r : ℝ} {γ : ℕ → ℝ} (hγ : ∀ n ∈ Finset.Ico 1 (2 * N), γ n = 0)
    (hσ : σ ^ 2 = 1) (hγ₀ : 0 ≤ γ₀) (hγd : 0 < γ (2 * N))
    (w : Fin N → ℤ) {ξ : ℝ → ℝ} (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ)
    (hr : r ≠ 0) (hsin : ∀ a, Real.sin (θ a) ≠ 0) (hcos : ∀ a, Real.cos (θ a) ≠ 0)
    (hξ : DifferentiableAt ℝ ξ r)
    (hbog : IsFirstSubmodelBogomolnyiPm σ (2 * N) (∏ j : Fin N, (w j : ℝ)) γ₀ (γ (2 * N)) s ξ r) :
    let g := Matrix.diagonal (Geometry.Polyspherical.polysphericalMetricEvenDiag N r θ);
    let gInv := Matrix.diagonal (Geometry.Polyspherical.polysphericalInvMetricEvenDiag N r θ);
    let J := hedgehogJacobianEven N ξ w r θ φ;
    let V := pionMassPotential s (ξ r);
    skyrmeSpacetimeStress (2 * N) γ₀ γ V g gInv J 0 0 =
        firstSubmodelEnergyDensity (2 * N) (∏ j : Fin N, (w j : ℝ)) γ₀ (γ (2 * N)) s ξ r ∧
      skyrmeSpacetimeStress (2 * N) γ₀ γ V g gInv J 0 0 = 2 * (γ₀ * V) ∧
      (∀ j : Fin (2 * N), skyrmeSpacetimeStress (2 * N) γ₀ γ V g gInv J 0 j.succ = 0) ∧
      (∀ i : Fin (2 * N), skyrmeSpacetimeStress (2 * N) γ₀ γ V g gInv J i.succ 0 = 0) ∧
      (∀ i j : Fin (2 * N), skyrmeSpacetimeStress (2 * N) γ₀ γ V g gInv J i.succ j.succ = 0) := by
  obtain ⟨horth, hdiag⟩ := hedgehogEven_strain_orth_diag ξ w r θ φ hr hsin hcos hξ
  exact firstSubmodel_skyrmeSpacetimeStress_of_orth (by omega) (by omega) hγ hσ hγ₀ hγd w ξ _ _ _
    (Geometry.Polyspherical.polysphericalMetricEvenDiag_mul_inv hr hsin hcos) horth
    (by rw [funext hdiag]; simpa [mul_comm] using
      esymm_hedgehogStrainEigenvaluesEven (n := 2 * N) hN (by omega) w _ _) hbog

/-- Complete spacetime stress-energy tensor for the first BPS submodel in odd dimension `2 * N + 1`
along an `IsFirstSubmodelBogomolnyiPm` solution (lines 363, 633). -/
theorem firstSubmodel_skyrmeSpacetimeStress_hedgehogOdd {N : ℕ}
    {σ γ₀ s r : ℝ} {γ : ℕ → ℝ} (hγ : ∀ n ∈ Finset.Ico 1 (2 * N + 1), γ n = 0)
    (hσ : σ ^ 2 = 1) (hγ₀ : 0 ≤ γ₀) (hγd : 0 < γ (2 * N + 1))
    (w : Fin N → ℤ) {ξ : ℝ → ℝ} (θ : Fin N → ℝ) (φ : Fin N → ℝ)
    (hr : r ≠ 0) (hsin : ∀ a, Real.sin (θ a) ≠ 0)
    (hcos : ∀ a : Fin N, a.val ≠ 0 → Real.cos (θ a) ≠ 0)
    (hξ : DifferentiableAt ℝ ξ r)
    (hbog : IsFirstSubmodelBogomolnyiPm σ (2 * N + 1) (∏ j : Fin N, (w j : ℝ))
      γ₀ (γ (2 * N + 1)) s ξ r) :
    let g := Matrix.diagonal (Geometry.Polyspherical.polysphericalMetricOddDiag N r θ);
    let gInv := Matrix.diagonal (Geometry.Polyspherical.polysphericalInvMetricOddDiag N r θ);
    let J := hedgehogJacobianOdd N ξ w r θ φ;
    let V := pionMassPotential s (ξ r);
    skyrmeSpacetimeStress (2 * N + 1) γ₀ γ V g gInv J 0 0 =
        firstSubmodelEnergyDensity (2 * N + 1) (∏ j : Fin N, (w j : ℝ)) γ₀ (γ (2 * N + 1)) s ξ r ∧
      skyrmeSpacetimeStress (2 * N + 1) γ₀ γ V g gInv J 0 0 = 2 * (γ₀ * V) ∧
      (∀ j : Fin (2 * N + 1), skyrmeSpacetimeStress (2 * N + 1) γ₀ γ V g gInv J 0 j.succ = 0) ∧
      (∀ i : Fin (2 * N + 1), skyrmeSpacetimeStress (2 * N + 1) γ₀ γ V g gInv J i.succ 0 = 0) ∧
      (∀ i j : Fin (2 * N + 1),
        skyrmeSpacetimeStress (2 * N + 1) γ₀ γ V g gInv J i.succ j.succ = 0) := by
  obtain ⟨horth, hdiag⟩ := hedgehogOdd_strain_orth_diag ξ w r θ φ hr hsin hcos hξ
  exact firstSubmodel_skyrmeSpacetimeStress_of_orth (by omega) (by omega) hγ hσ hγ₀ hγd w ξ _ _ _
    (Geometry.Polyspherical.polysphericalMetricOddDiag_mul_inv hr hsin hcos) horth
    (by rw [funext hdiag]; simpa [mul_comm] using
      esymm_hedgehogStrainEigenvaluesOdd (n := 2 * N + 1) (by omega) w _ _) hbog

/-- Spacetime trace identity `T_μ^μ = -ε` for the second BPS submodel in even spatial dimension
`2 * N` (`1 ≤ N`) on any diagonal metric and orthogonal Jacobian (`gInvSpacetime 0 = -1`,
`gInvSpacetime (k + 1) = gInvDiag k`) (line 397 (`\eqref{EnergDenSUb2}`)). -/
theorem secondSubmodel_skyrmeSpacetimeStress_trace {N : ℕ} (hN : 1 ≤ N) (γ : ℕ → ℝ)
    (hγ : ∀ n ∈ Finset.Icc 1 (2 * N), n ≠ N → γ n = 0)
    (gDiag gInvDiag : Fin (2 * N) → ℝ) (J : Matrix (Fin (2 * N + 1)) (Fin (2 * N)) ℝ)
    (hg : ∀ k : Fin (2 * N), gDiag k * gInvDiag k = 1)
    (horth : ∀ a b : Fin (2 * N), a ≠ b → Matrix.rightCauchyGreen J a b = 0) :
    let g := Matrix.diagonal gDiag;
    let gInv := Matrix.diagonal gInvDiag;
    let gInvSpacetime : Fin (2 * N + 1) → ℝ := Fin.cases (-1) gInvDiag;
    ∑ μ : Fin (2 * N + 1),
        gInvSpacetime μ * skyrmeSpacetimeStress (2 * N) 0 γ 0 g gInv J μ μ =
      -skyrmeEnergyDensityFull (2 * N) 0 γ 0 gInv J := by
  intro g gInv gInvSpacetime
  have hg_ne : ∀ k : Fin (2 * N), gDiag k ≠ 0 := fun k hk ↦ by
    have h1 := hg k; rw [hk, zero_mul] at h1; exact one_ne_zero h1.symm
  have hg_inv : ∀ k : Fin (2 * N), gInvDiag k = (gDiag k)⁻¹ := fun k ↦
    eq_inv_of_mul_eq_one_right (hg k)
  rw [Fin.sum_univ_succ]
  simp only [gInvSpacetime, Fin.cases_zero, Fin.cases_succ, skyrmeSpacetimeStress_zero_zero,
    skyrmeSpacetimeStress_succ_succ]
  have hspatial : (∑ k : Fin (2 * N),
      gInvDiag k * skyrmeStressSpatial (2 * N) 0 γ 0 g gInv J k k) = 0 := by
    dsimp only [g, gInv]
    simp_rw [skyrmeStressSpatial_diag_eq_skyrmeStressDiag 0 γ 0 gDiag gInvDiag J hg horth,
      hg_inv]
    exact secondSubmodel_skyrmeStressDiag_trace_free hN γ hγ hg_ne _
  rw [hspatial, add_zero, neg_one_mul]

/-- Complete spacetime stress-energy tensor for any self-dual second-submodel configuration
(`∀ k, gInvDiag k * (Jᵀ J) k k = c`) with orthogonal Jacobian and diagonal metric (line 428):
`T_{00} = γ_N C(2N, N) c^N`, `T_{0, j+1} = T_{i+1, 0} = 0`, and `T_{i+1, j+1} = 0`. -/
theorem secondSubmodel_selfDual_skyrmeSpacetimeStress {N : ℕ} (hN : 1 ≤ N) (γ : ℕ → ℝ)
    (hγ : ∀ n ∈ Finset.Icc 1 (2 * N), n ≠ N → γ n = 0)
    (gDiag gInvDiag : Fin (2 * N) → ℝ) (J : Matrix (Fin (2 * N + 1)) (Fin (2 * N)) ℝ)
    (hg : ∀ k : Fin (2 * N), gDiag k * gInvDiag k = 1)
    (horth : ∀ a b : Fin (2 * N), a ≠ b → Matrix.rightCauchyGreen J a b = 0)
    (c : ℝ) (hc : ∀ k : Fin (2 * N), gInvDiag k * Matrix.rightCauchyGreen J k k = c) :
    let g := Matrix.diagonal gDiag; let gInv := Matrix.diagonal gInvDiag;
    skyrmeSpacetimeStress (2 * N) 0 γ 0 g gInv J 0 0 =
        γ N * (Nat.choose (2 * N) N : ℝ) * c ^ N ∧
      (∀ j : Fin (2 * N), skyrmeSpacetimeStress (2 * N) 0 γ 0 g gInv J 0 j.succ = 0) ∧
      (∀ i : Fin (2 * N), skyrmeSpacetimeStress (2 * N) 0 γ 0 g gInv J i.succ 0 = 0) ∧
      (∀ i j : Fin (2 * N), skyrmeSpacetimeStress (2 * N) 0 γ 0 g gInv J i.succ j.succ = 0) := by
  intro g gInv
  refine ⟨?_, fun j ↦ skyrmeSpacetimeStress_zero_succ _ _ _ _ _ _ _ j,
      fun i ↦ skyrmeSpacetimeStress_succ_zero _ _ _ _ _ _ _ i, fun i j ↦ ?_⟩
  · rw [skyrmeSpacetimeStress_zero_zero, skyrmeEnergyDensityFull_def, zero_mul, zero_add,
      sum_Icc_single hN (by omega) γ hγ,
      skyrmeTermAntisymMetricFull_diag_of_orth N gInvDiag J horth, funext hc]
    simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X]
    rw [Finset.sum_congr rfl fun x hx ↦ by
        rw [Finset.prod_const, (Finset.mem_powersetCard.mp hx).2],
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · rw [skyrmeSpacetimeStress_succ_succ]
    by_cases hij : i = j
    · subst hij
      rw [skyrmeStressSpatial_diag_eq_skyrmeStressDiag 0 γ 0 gDiag gInvDiag J hg horth i]
      exact (secondSubmodel_skyrmeStressDiag_selfDual_eq_zero hN γ hγ gDiag c hc i).2
    · exact skyrmeStressSpatial_off_diag_eq_zero 0 γ 0 gDiag gInvDiag J horth hij

/-- Complete spacetime stress-energy tensor for the `B = ±1` self-dual hedgehog profile
`ξ(r) = 2 * arctan (r₀ / r)` in even dimension `2 * N` (`1 ≤ N`), reproducing lines 428 and 432:
`T_{00} = γ_N C(2N, N) 2^{2N} (r₀ / (r₀² + r²))^{2N}`, `T_{0j} = T_{j0} = T_{ij} = 0`. -/
theorem secondSubmodel_hedgehogEven_unit_skyrmeSpacetimeStress {N : ℕ} (hN : 1 ≤ N)
    (γ : ℕ → ℝ) (hγ : ∀ n ∈ Finset.Icc 1 (2 * N), n ≠ N → γ n = 0)
    {w : Fin N → ℤ} (hw : ∀ k, w k ^ 2 = 1) {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r)
    (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ)
    (hsin : ∀ a, Real.sin (θ a) ≠ 0) (hcos : ∀ a, Real.cos (θ a) ≠ 0) :
    let ξ : ℝ → ℝ := fun t ↦ 2 * Real.arctan (r₀ / t);
    let g := Matrix.diagonal (Geometry.Polyspherical.polysphericalMetricEvenDiag N r θ);
    let gInv := Matrix.diagonal (Geometry.Polyspherical.polysphericalInvMetricEvenDiag N r θ);
    let J := hedgehogJacobianEven N ξ w r θ φ;
    skyrmeSpacetimeStress (2 * N) 0 γ 0 g gInv J 0 0 =
        γ N * (Nat.choose (2 * N) N : ℝ) * (2 : ℝ) ^ (2 * N) *
          (r₀ / (r₀ ^ 2 + r ^ 2)) ^ (2 * N) ∧
      (∀ j : Fin (2 * N), skyrmeSpacetimeStress (2 * N) 0 γ 0 g gInv J 0 j.succ = 0) ∧
      (∀ i : Fin (2 * N), skyrmeSpacetimeStress (2 * N) 0 γ 0 g gInv J i.succ 0 = 0) ∧
      (∀ i j : Fin (2 * N), skyrmeSpacetimeStress (2 * N) 0 γ 0 g gInv J i.succ j.succ = 0) := by
  intro ξ g gInv J
  have hξ_hd : HasDerivAt ξ (-(1 * (Real.sin (ξ r) / r))) r := by
    simpa [ξ, Real.rpow_one] using hasDerivAt_arctanProfile (α := 1) hr₀ hr
  have hsin_r : Real.sin (ξ r) / r = 2 * r₀ / (r₀ ^ 2 + r ^ 2) := by
    have hden : r₀ ^ 2 + r ^ 2 ≠ 0 := by positivity
    dsimp only [ξ]; rw [sin_two_mul_arctan_aux, div_pow]; field_simp [hr.ne', hden]; ring
  obtain ⟨horth, hdiag⟩ := hedgehogEven_strain_orth_diag ξ w r θ φ hr.ne' hsin hcos
    hξ_hd.differentiableAt
  have hconst (k : Fin (2 * N)) :
      Geometry.Polyspherical.polysphericalInvMetricEvenDiag N r θ k *
          Matrix.rightCauchyGreen J k k =
        (2 * r₀ / (r₀ ^ 2 + r ^ 2)) ^ 2 := by
    rw [hdiag k, hedgehogStrainEigenvaluesEven_apply]; split_ifs
    · rw [hξ_hd.deriv, neg_sq, one_mul, hsin_r]
    · rw [hsin_r]
    · have hw1 : (w ⟨k.val - N, by omega⟩ : ℝ) ^ 2 = 1 := by exact_mod_cast hw _
      rw [hw1, one_mul, hsin_r]
  rcases secondSubmodel_selfDual_skyrmeSpacetimeStress hN γ hγ _ _ J
    (Geometry.Polyspherical.polysphericalMetricEvenDiag_mul_inv hr.ne' hsin hcos)
    horth _ hconst with ⟨h00, h0s, hs0, hss⟩
  refine ⟨?_, h0s, hs0, hss⟩; rw [h00, ← pow_mul, mul_div_assoc, mul_pow, mul_comm 2 N]; ring

/-- Complete spacetime stress-energy tensor for the `d = 2` (`N = 1`) second BPS submodel along
`ξ(r) = 2 * arctan ((r₀ / r) ^ |n₁|)` for **arbitrary** `n₁ : ℤ`
(lines 397 (`\eqref{EnergDenSUb2}`), 672):
`T_{00} = 2 γ₁ n₁² (sin(ξ r) / r)²`, `T_{0j} = T_{j0} = T_{ij} = 0`. -/
theorem secondSubmodel_dimTwo_skyrmeSpacetimeStress (γ : ℕ → ℝ) (hγ2 : γ 2 = 0)
    (n₁ : ℤ) {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) (θ : Fin 0 → ℝ) (φ : Fin 1 → ℝ) :
    let ξ : ℝ → ℝ := fun t ↦ 2 * Real.arctan ((r₀ / t) ^ |(n₁ : ℝ)|);
    let g := Matrix.diagonal (Geometry.Polyspherical.polysphericalMetricEvenDiag 1 r θ);
    let gInv := Matrix.diagonal (Geometry.Polyspherical.polysphericalInvMetricEvenDiag 1 r θ);
    let J := hedgehogJacobianEven 1 ξ (fun _ ↦ n₁) r θ φ;
    skyrmeSpacetimeStress 2 0 γ 0 g gInv J 0 0 =
        2 * γ 1 * (n₁ : ℝ) ^ 2 * (Real.sin (ξ r) / r) ^ 2 ∧
      (∀ j : Fin 2, skyrmeSpacetimeStress 2 0 γ 0 g gInv J 0 j.succ = 0) ∧
      (∀ i : Fin 2, skyrmeSpacetimeStress 2 0 γ 0 g gInv J i.succ 0 = 0) ∧
      (∀ i j : Fin 2, skyrmeSpacetimeStress 2 0 γ 0 g gInv J i.succ j.succ = 0) := by
  intro ξ g gInv J
  have hξ_hd := hasDerivAt_arctanProfile (α := |(n₁ : ℝ)|) hr₀ hr
  have hsin : ∀ a : Fin 0, Real.sin (θ a) ≠ 0 := fun a ↦ Fin.elim0 a
  have hcos : ∀ a : Fin 0, Real.cos (θ a) ≠ 0 := fun a ↦ Fin.elim0 a
  obtain ⟨horth, hdiag⟩ := hedgehogEven_strain_orth_diag ξ (fun _ ↦ n₁) r θ φ hr.ne' hsin hcos
    hξ_hd.differentiableAt
  have hconst (k : Fin 2) :
      Geometry.Polyspherical.polysphericalInvMetricEvenDiag 1 r θ k *
          Matrix.rightCauchyGreen J k k =
        (n₁ : ℝ) ^ 2 * (Real.sin (ξ r) / r) ^ 2 := by
    rw [hdiag k, hedgehogStrainEigenvaluesEven_apply]; fin_cases k
    · dsimp; rw [hξ_hd.deriv, neg_sq, mul_pow, sq_abs]
    · simp
  have hγ' : ∀ n ∈ Finset.Icc 1 (2 * 1), n ≠ 1 → γ n = 0 := fun n hn _ ↦ by
    rw [Finset.mem_Icc] at hn; rw [show n = 2 by omega, hγ2]
  rcases secondSubmodel_selfDual_skyrmeSpacetimeStress (N := 1) le_rfl γ hγ' _ _ J
    (Geometry.Polyspherical.polysphericalMetricEvenDiag_mul_inv hr.ne' hsin hcos)
    horth _ hconst with ⟨h00, h0s, hs0, hss⟩
  refine ⟨?_, h0s, hs0, hss⟩; rw [h00]; norm_num; ring

end FullSpatialAndSpacetimeStress
end Papers.arxiv_2108_08694
