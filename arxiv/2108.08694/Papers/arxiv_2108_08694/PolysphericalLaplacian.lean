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

public import PaperLib.Geometry.Riemannian.PolysphericalCoordinates
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Polyspherical Coordinate Calculus and Spherical Laplacian

Analytic infrastructure for unit-sphere differential operators in polyspherical coordinates:

- Coordinate partial derivatives via 1D coordinate slices (`fderiv_single_eq_deriv`) and local
  nonzero-constant cancellation under `√(∏ g_k)` (`inv_mul_deriv_mul_eventuallyEq`,
  `sqrt_const_mul_pow_even_eventuallyEq`).
- Telescoping unit-sphere polar Laplacian identities (`polysphericalPolarLaplacian_even`,
  `polysphericalPolarLaplacian_odd_zero`, `polysphericalPolarLaplacian_odd_succ`).
-/

public section

noncomputable section

open Finset Set
open scoped Topology

namespace Papers.arxiv_2108_08694

open Geometry.Polyspherical

/-! ### 1. Coordinate Slice Derivatives and Local Sign Cancellation -/

/-- The directional Frechet derivative along `EuclideanSpace.single j 1` equals the 1D
derivative along the coordinate slice `t ↦ G (WithLp.toLp 2 (Function.update x.ofLp j t))`. -/
theorem fderiv_single_eq_deriv {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : EuclideanSpace ℝ (Fin d) → E} {x : EuclideanSpace ℝ (Fin d)}
    (hG : DifferentiableAt ℝ G x) (j : Fin d) {L : E}
    (hc : HasDerivAt (fun t : ℝ ↦ G (WithLp.toLp 2 (Function.update x.ofLp j t))) L (x j)) :
    fderiv ℝ G x (EuclideanSpace.single j 1) = L := by
  have hcurve : (fun t : ℝ ↦ WithLp.toLp 2 (Function.update x.ofLp j t)) =
      fun t : ℝ ↦ x + (t - x j) • EuclideanSpace.single j 1 := by
    ext t k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  have hline : HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 (Function.update x.ofLp j t))
      (EuclideanSpace.single j (1 : ℝ)) (x j) := by
    rw [hcurve]
    simpa using (((hasDerivAt_id (x j)).sub_const (x j)).smul_const
      (EuclideanSpace.single j (1 : ℝ))).const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ G (WithLp.toLp 2 (Function.update x.ofLp j t)))
      (fderiv ℝ G x (EuclideanSpace.single j (1 : ℝ))) (x j) := by
    have hGx : HasFDerivAt G (fderiv ℝ G x)
        (WithLp.toLp 2 (Function.update x.ofLp j (x.ofLp j))) := by
      simpa only [Function.update_eq_self, WithLp.toLp_ofLp] using hG.hasFDerivAt
    exact hGx.comp_hasDerivAt (x j) hline
  exact hcomp.unique hc

/-- Cancelling a nonzero locally constant factor `c` from `(f t₀)⁻¹ * deriv (fun t ↦ f t * X t) t₀`
when `f =ᶠ[𝓝 t₀] fun t ↦ c * g t`. -/
theorem inv_mul_deriv_mul_eventuallyEq {f g X : ℝ → ℝ} {c t₀ : ℝ} (hc : c ≠ 0)
    (heq : f =ᶠ[𝓝 t₀] fun t ↦ c * g t) :
    (f t₀)⁻¹ * deriv (fun t ↦ f t * X t) t₀ = (g t₀)⁻¹ * deriv (fun t ↦ g t * X t) t₀ := by
  have hf₀ : f t₀ = c * g t₀ := heq.eq_of_nhds
  have hprod : (fun t ↦ f t * X t) =ᶠ[𝓝 t₀] fun t ↦ c * (g t * X t) := by
    filter_upwards [heq] with t ht; rw [ht, mul_assoc]
  rw [hf₀, hprod.deriv_eq, deriv_const_mul_field]
  by_cases hg₀ : g t₀ = 0
  · simp [hg₀]
  · field_simp [hc, hg₀]

/-- Along `𝓝 t₀` with `g t₀ ≠ 0`, `√(g t ^ 2)` pulls out a nonzero locally constant sign `±1`
multiplied by `g t`. -/
theorem sqrt_sq_eventuallyEq_sign_mul {g : ℝ → ℝ} {t₀ : ℝ} (hg : ContinuousAt g t₀)
    (hne : g t₀ ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      (fun t ↦ Real.sqrt (g t ^ 2)) =ᶠ[𝓝 t₀] fun t ↦ s * g t := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨-1, Or.inr rfl, ?_⟩
    filter_upwards [hg.eventually (isOpen_Iio.mem_nhds hlt)] with t (ht : g t < 0)
    rw [Real.sqrt_sq_eq_abs, abs_of_neg ht]; ring
  · refine ⟨1, Or.inl rfl, ?_⟩
    filter_upwards [hg.eventually (isOpen_Ioi.mem_nhds hgt)] with t (ht : 0 < g t)
    rw [Real.sqrt_sq_eq_abs, abs_of_pos ht, one_mul]

/-- Local product sign-cancellation for `√(C * (a t ^ (2 * e) * b t ^ (2 * k)))`:
for `C > 0`, `a t₀ ≠ 0`, `b t₀ ≠ 0`, `√(...) =ᶠ[𝓝 t₀] c * (a t ^ e * b t ^ k)` for some `c ≠ 0`. -/
theorem sqrt_const_mul_pow_even_eventuallyEq {a b : ℝ → ℝ} {t₀ C : ℝ} {e k : ℕ}
    (hC : 0 < C) (ha : ContinuousAt a t₀) (hb : ContinuousAt b t₀)
    (ha0 : a t₀ ≠ 0) (hb0 : b t₀ ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧
      (fun t ↦ Real.sqrt (C * (a t ^ (2 * e) * b t ^ (2 * k)))) =ᶠ[𝓝 t₀]
        fun t ↦ c * (a t ^ e * b t ^ k) := by
  obtain ⟨sa, hsa, ha_ev⟩ := sqrt_sq_eventuallyEq_sign_mul ha ha0
  obtain ⟨sb, hsb, hb_ev⟩ := sqrt_sq_eventuallyEq_sign_mul hb hb0
  have hcsa : sa ^ e ≠ 0 := by rcases hsa with rfl | rfl <;> simp
  have hcsb : sb ^ k ≠ 0 := by rcases hsb with rfl | rfl <;> simp
  refine ⟨Real.sqrt C * sa ^ e * sb ^ k,
    mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr hC).ne' hcsa) hcsb, ?_⟩
  filter_upwards [ha_ev, hb_ev] with t hta htb
  have ha_sq : Real.sqrt ((a t ^ 2) ^ e) = Real.sqrt (a t ^ 2) ^ e := by
    rw [← pow_mul, mul_comm 2 e, pow_mul, Real.sqrt_sq_eq_abs, abs_pow, ← Real.sqrt_sq_eq_abs]
  have hb_sq : Real.sqrt ((b t ^ 2) ^ k) = Real.sqrt (b t ^ 2) ^ k := by
    rw [← pow_mul, mul_comm 2 k, pow_mul, Real.sqrt_sq_eq_abs, abs_pow, ← Real.sqrt_sq_eq_abs]
  rw [show a t ^ (2 * e) = (a t ^ 2) ^ e by rw [← pow_mul, mul_comm],
    show b t ^ (2 * k) = (b t ^ 2) ^ k by rw [← pow_mul, mul_comm],
    Real.sqrt_mul hC.le, Real.sqrt_mul (pow_nonneg (sq_nonneg _) _),
    ha_sq, hb_sq, hta, htb, mul_pow, mul_pow]
  ring

/-! ### 2. Telescoping Unit-Sphere Polar Laplacian on `hypersphericalDirection` -/

private lemma hypersphericalDirection_update_eq {m : ℕ} (θ : Fin m → ℝ) (b : Fin m)
    (i₀ : Fin (m + 1)) (t : ℝ) :
    hypersphericalDirection m (Function.update θ b t) i₀ =
      if i₀.val < b.val then hypersphericalDirection m θ i₀
      else if i₀.val = b.val then
        (∏ c : Fin m with c.val < b.val, Real.sin (θ c)) * Real.cos t
      else
        ((∏ c ∈ (Finset.univ.erase b).filter (fun c : Fin m ↦ c.val < i₀.val), Real.sin (θ c)) *
          (if hi : i₀.val < m then Real.cos (θ ⟨i₀.val, hi⟩) else 1)) * Real.sin t := by
  rcases Nat.lt_trichotomy i₀.val b.val with hlt | heq | hgt
  · simp only [hlt, ↓reduceIte]
    have hi₀m : i₀.val < m := lt_trans hlt b.isLt
    rw [hypersphericalDirection_eq_prod_of_lt _ hi₀m, hypersphericalDirection_eq_prod_of_lt _ hi₀m]
    have hne : (⟨i₀.val, hi₀m⟩ : Fin m) ≠ b := Fin.ne_of_val_ne hlt.ne
    rw [Function.update_of_ne hne]; congr 1
    refine Finset.prod_congr rfl fun c hc ↦ ?_
    have hcb : c ≠ b := Fin.ne_of_val_ne (ne_of_lt ((Finset.mem_filter.mp hc).2.trans hlt))
    rw [Function.update_of_ne hcb]
  · simp only [heq, lt_irrefl, ↓reduceIte]
    have hi₀m : i₀.val < m := heq ▸ b.isLt
    rw [hypersphericalDirection_eq_prod_of_lt _ hi₀m,
      show (⟨i₀.val, hi₀m⟩ : Fin m) = b from Fin.ext heq, Function.update_self]
    simp_rw [heq]
    refine congrArg (· * Real.cos t) (Finset.prod_congr rfl fun c hc ↦ ?_)
    exact congrArg Real.sin
      (Function.update_of_ne (Fin.ne_of_val_ne (ne_of_lt (Finset.mem_filter.mp hc).2)) t θ)
  · simp only [not_lt.mpr hgt.le, ↓reduceIte, ne_of_gt hgt]
    have hsep : (Finset.univ.filter fun c : Fin m ↦ c.val < i₀.val) =
        insert b ((Finset.univ.erase b).filter fun c : Fin m ↦ c.val < i₀.val) := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_erase]
      constructor
      · intro hc; by_cases hcb : c = b <;> [exact Or.inl hcb; exact Or.inr ⟨⟨hcb, trivial⟩, hc⟩]
      · rintro (rfl | ⟨_, hc⟩) <;> [exact hgt; exact hc]
    have hnotin : b ∉ (Finset.univ.erase b).filter fun c : Fin m ↦ c.val < i₀.val := by simp
    have hprod : (∏ c ∈ Finset.univ.filter (fun c : Fin m ↦ c.val < i₀.val),
        Real.sin (Function.update θ b t c)) =
        Real.sin t * ∏ c ∈ (Finset.univ.erase b).filter fun c : Fin m ↦ c.val < i₀.val,
          Real.sin (θ c) := by
      rw [hsep, Finset.prod_insert hnotin, Function.update_self]; congr 1
      refine Finset.prod_congr rfl fun c hc ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_filter.mp hc).1).1]
    rcases Nat.lt_or_ge i₀.val m with hi₀m | hi₀ge
    · simp only [hi₀m, ↓reduceDIte]
      rw [hypersphericalDirection_eq_prod_of_lt _ hi₀m,
        Function.update_of_ne (Fin.ne_of_val_ne (ne_of_gt hgt)), hprod]
      ring
    · have hi₀val : i₀.val = m := by have := i₀.isLt; omega
      have hi₀eq : i₀ = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hi₀val
      simp only [not_lt.mpr hi₀ge, ↓reduceDIte, mul_one]
      have hlast : hypersphericalDirection m (Function.update θ b t) i₀ =
          ∏ c : Fin m, Real.sin (Function.update θ b t c) := by
        rw [hi₀eq, hypersphericalDirection_last]
      have hbi : (∏ c : Fin m, Real.sin (Function.update θ b t c)) =
          ∏ c ∈ Finset.univ.filter (fun c : Fin m ↦ c.val < i₀.val),
            Real.sin (Function.update θ b t c) :=
        Finset.prod_congr (by ext c; simp [hi₀val]) fun _ _ ↦ rfl
      rw [hlast, hbi, hprod]; ring

private lemma deriv_hypersphericalDirection_update {m : ℕ} (θ : Fin m → ℝ) (b : Fin m)
    (i₀ : Fin (m + 1)) (t : ℝ) :
    deriv (fun s ↦ hypersphericalDirection m (Function.update θ b s) i₀) t =
      if i₀.val < b.val then 0
      else if i₀.val = b.val then
        -(∏ c : Fin m with c.val < b.val, Real.sin (θ c)) * Real.sin t
      else
        ((∏ c ∈ (Finset.univ.erase b).filter (fun c : Fin m ↦ c.val < i₀.val), Real.sin (θ c)) *
          (if hi : i₀.val < m then Real.cos (θ ⟨i₀.val, hi⟩) else 1)) * Real.cos t := by
  have heq : (fun s ↦ hypersphericalDirection m (Function.update θ b s) i₀) =
      fun s ↦ if i₀.val < b.val then hypersphericalDirection m θ i₀
        else if i₀.val = b.val then
          (∏ c : Fin m with c.val < b.val, Real.sin (θ c)) * Real.cos s
        else ((∏ c ∈ (Finset.univ.erase b).filter (fun c : Fin m ↦ c.val < i₀.val),
            Real.sin (θ c)) *
          (if hi : i₀.val < m then Real.cos (θ ⟨i₀.val, hi⟩) else 1)) * Real.sin s :=
    funext (hypersphericalDirection_update_eq θ b i₀)
  rw [heq]; split_ifs
  · exact deriv_const t _
  · exact ((Real.hasDerivAt_cos t).const_mul _ |>.congr_deriv (by ring)).deriv
  · exact ((Real.hasDerivAt_sin t).const_mul _ |>.congr_deriv (by ring)).deriv
  · exact ((Real.hasDerivAt_sin t).const_mul _ |>.congr_deriv (by ring)).deriv

private lemma polarTerm_eq {m : ℕ} (isOdd : Bool) (θ : Fin m → ℝ) (hsin : ∀ a, Real.sin (θ a) ≠ 0)
    (hcos : ∀ a : Fin m, (isOdd && a.val == 0) = false → Real.cos (θ a) ≠ 0)
    (b : Fin m) (i₀ : Fin (m + 1)) :
    let e : Fin m → ℕ := fun c ↦ if isOdd && c.val == 0 then 0 else 1
    let k : Fin m → ℕ := fun c ↦ 2 * m - 2 * c.val - 1
    let gPolar : Fin m → ℝ := fun c ↦ ∏ d : Fin m with d.val < c.val, Real.sin (θ d) ^ 2
    let μ := hypersphericalDirection m θ i₀
    (gPolar b)⁻¹ * (Real.cos (θ b) ^ e b * Real.sin (θ b) ^ k b)⁻¹ *
        deriv (fun t ↦ (Real.cos t ^ e b * Real.sin t ^ k b) *
          deriv (fun s ↦ hypersphericalDirection m (Function.update θ b s) i₀) t) (θ b) =
      if i₀.val < b.val then 0
      else if i₀.val = b.val then
        if isOdd && b.val == 0 then -((k b + 1 : ℕ) : ℝ) * μ
        else μ * (1 / μ ^ 2 - ((k b + 2 : ℕ) : ℝ) / gPolar b)
      else
        let gNext := ∏ d : Fin m with d.val < b.val + 1, Real.sin (θ d) ^ 2
        if isOdd && b.val == 0 then
          μ * ((k b : ℝ) / gNext - ((k b + 1 : ℕ) : ℝ) / gPolar b)
        else μ * ((k b : ℝ) / gNext - ((k b + 2 : ℕ) : ℝ) / gPolar b) := by
  intro e k gPolar μ
  have hk_pos : 1 ≤ k b := by have := b.isLt; dsimp [k]; omega
  have hfun : (fun t ↦ (Real.cos t ^ e b * Real.sin t ^ k b) *
        deriv (fun s ↦ hypersphericalDirection m (Function.update θ b s) i₀) t) =
      fun t ↦
        if i₀.val < b.val then 0
        else if i₀.val = b.val then
          -(∏ c : Fin m with c.val < b.val, Real.sin (θ c)) *
            (Real.cos t ^ e b * Real.sin t ^ (k b + 1))
        else
          ((∏ c ∈ (Finset.univ.erase b).filter (fun c : Fin m ↦ c.val < i₀.val), Real.sin (θ c)) *
            (if hi : i₀.val < m then Real.cos (θ ⟨i₀.val, hi⟩) else 1)) *
            (Real.cos t ^ (e b + 1) * Real.sin t ^ k b) := by
    ext t; rw [deriv_hypersphericalDirection_update]; split_ifs <;> ring
  rw [hfun]
  have hsinb : Real.sin (θ b) ≠ 0 := hsin b
  have hgP : gPolar b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun c _ ↦ pow_ne_zero 2 (hsin c)
  rcases Nat.lt_trichotomy i₀.val b.val with hlt | heq | hgt
  · simp [hlt]
  · simp only [lt_irrefl, ↓reduceIte, heq]
    have hμ : μ = (∏ c : Fin m with c.val < b.val, Real.sin (θ c)) * Real.cos (θ b) := by
      simpa [μ, heq] using hypersphericalDirection_update_eq θ b i₀ (θ b)
    have hgb : gPolar b = (∏ c : Fin m with c.val < b.val, Real.sin (θ c)) ^ 2 := by
      dsimp [gPolar]; rw [Finset.prod_pow]
    by_cases hodd : isOdd && b.val == 0
    · have heb : e b = 0 := by simp only [e, hodd, ↓reduceIte]
      simp only [hodd, ↓reduceIte, heb]
      have hd : HasDerivAt (fun t ↦ -(∏ c : Fin m with c.val < b.val, Real.sin (θ c)) *
            (Real.cos t ^ 0 * Real.sin t ^ (k b + 1)))
          (-(∏ c : Fin m with c.val < b.val, Real.sin (θ c)) *
            (((k b + 1 : ℕ) : ℝ) * Real.sin (θ b) ^ k b * Real.cos (θ b))) (θ b) := by
        simpa [pow_zero, one_mul, Nat.add_sub_cancel] using
          ((Real.hasDerivAt_sin (θ b)).pow (k b + 1)).const_mul
            (-(∏ c : Fin m with c.val < b.val, Real.sin (θ c)))
      have hg1 : gPolar b = 1 := by
        have hbval : b.val = 0 := by simpa using (Bool.and_eq_true_iff.mp hodd).2
        dsimp [gPolar]; simp [hbval]
      rw [hd.deriv, hg1, hμ]; field_simp [hsinb]
    · have hfalse : (isOdd && b.val == 0) = false := (Bool.not_eq_true _).mp hodd
      have heb : e b = 1 := by simp only [e, hfalse]; decide
      have hcosb : Real.cos (θ b) ≠ 0 := hcos b hfalse
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd, heb]
      have hd : HasDerivAt (fun t ↦ -(∏ c : Fin m with c.val < b.val, Real.sin (θ c)) *
            (Real.cos t ^ 1 * Real.sin t ^ (k b + 1)))
          (-(∏ c : Fin m with c.val < b.val, Real.sin (θ c)) *
            (-Real.sin (θ b) * Real.sin (θ b) ^ (k b + 1) + Real.cos (θ b) *
              (((k b + 1 : ℕ) : ℝ) * Real.sin (θ b) ^ k b * Real.cos (θ b)))) (θ b) := by
        simpa [pow_one, Nat.add_sub_cancel] using
          ((Real.hasDerivAt_cos (θ b)).mul ((Real.hasDerivAt_sin (θ b)).pow (k b + 1))).const_mul
            (-(∏ c : Fin m with c.val < b.val, Real.sin (θ c)))
      have hsc : Real.sin (θ b) ^ 2 = 1 - Real.cos (θ b) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (θ b)]
      have hP_ne : (∏ c : Fin m with c.val < b.val, Real.sin (θ c)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun c _ ↦ hsin c
      have hS_ne : Real.sin (θ b) ^ k b ≠ 0 := pow_ne_zero (k b) hsinb
      rw [hd.deriv, hμ, hgb, pow_one,
        show Real.sin (θ b) ^ (k b + 1) = Real.sin (θ b) ^ k b * Real.sin (θ b) from
          pow_succ _ _,
        show ((k b + 1 : ℕ) : ℝ) = (k b : ℝ) + 1 by push_cast; ring,
        show ((k b + 2 : ℕ) : ℝ) = (k b : ℝ) + 2 by push_cast; ring]
      calc
        ((∏ c : Fin m with c.val < b.val, Real.sin (θ c)) ^ 2)⁻¹ *
              (Real.cos (θ b) * Real.sin (θ b) ^ k b)⁻¹ *
            (-(∏ c : Fin m with c.val < b.val, Real.sin (θ c)) *
              (-Real.sin (θ b) * (Real.sin (θ b) ^ k b * Real.sin (θ b)) +
                Real.cos (θ b) * (((k b : ℝ) + 1) * Real.sin (θ b) ^ k b * Real.cos (θ b)))) =
            ((∏ c : Fin m with c.val < b.val, Real.sin (θ c)) * Real.cos (θ b))⁻¹ *
              (Real.sin (θ b) ^ 2 - ((k b : ℝ) + 1) * Real.cos (θ b) ^ 2) := by
          field_simp [hP_ne, hsinb, hcosb, hS_ne]; ring
        _ = ((∏ c : Fin m with c.val < b.val, Real.sin (θ c)) * Real.cos (θ b))⁻¹ *
              (1 - ((k b : ℝ) + 2) * Real.cos (θ b) ^ 2) := by
          rw [hsc]; ring
        _ = (∏ c : Fin m with c.val < b.val, Real.sin (θ c)) * Real.cos (θ b) *
              (1 / ((∏ c : Fin m with c.val < b.val, Real.sin (θ c)) * Real.cos (θ b)) ^ 2 -
                ((k b : ℝ) + 2) / (∏ c : Fin m with c.val < b.val, Real.sin (θ c)) ^ 2) := by
          field_simp [hP_ne, hcosb]
  · simp only [not_lt.mpr hgt.le, ↓reduceIte, ne_of_gt hgt]
    set Q := (∏ c ∈ (Finset.univ.erase b).filter (fun c : Fin m ↦ c.val < i₀.val), Real.sin (θ c)) *
      (if hi : i₀.val < m then Real.cos (θ ⟨i₀.val, hi⟩) else 1)
    have hμ : μ = Q * Real.sin (θ b) := by
      simpa [μ, Q, not_lt.mpr hgt.le, ne_of_gt hgt] using
        hypersphericalDirection_update_eq θ b i₀ (θ b)
    have hgNext : (∏ d : Fin m with d.val < b.val + 1, Real.sin (θ d) ^ 2) =
        gPolar b * Real.sin (θ b) ^ 2 := by
      have hset : (Finset.univ.filter fun d : Fin m ↦ d.val < b.val + 1) =
          insert b (Finset.univ.filter fun d : Fin m ↦ d.val < b.val) := by
        ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hd; rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hd) with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr h
        · rintro (rfl | hd) <;> omega
      rw [hset, Finset.prod_insert (by simp), mul_comm]
    have hS_pow : Real.sin (θ b) ^ k b = Real.sin (θ b) ^ (k b - 1) * Real.sin (θ b) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ]
    have hcos_sq : Real.cos (θ b) ^ 2 = 1 - Real.sin (θ b) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (θ b)]
    by_cases hodd : isOdd && b.val == 0
    · have heb : e b = 0 := by simp only [e, hodd]; decide
      simp only [hodd, ↓reduceIte, heb]
      have hd : HasDerivAt (fun t ↦ Q * (Real.cos t ^ (0 + 1) * Real.sin t ^ k b))
          (Q * (-Real.sin (θ b) * Real.sin (θ b) ^ k b + Real.cos (θ b) *
            ((k b : ℝ) * Real.sin (θ b) ^ (k b - 1) * Real.cos (θ b)))) (θ b) := by
        simpa [zero_add, pow_one] using
          ((Real.hasDerivAt_cos (θ b)).mul ((Real.hasDerivAt_sin (θ b)).pow (k b))).const_mul Q
      rw [hd.deriv, pow_zero, one_mul, hgNext, hμ, hS_pow,
        show ((k b + 1 : ℕ) : ℝ) = (k b : ℝ) + 1 by push_cast; ring]
      have hS_ne : Real.sin (θ b) ^ (k b - 1) ≠ 0 := pow_ne_zero (k b - 1) hsinb
      calc
        (gPolar b)⁻¹ * (Real.sin (θ b) ^ (k b - 1) * Real.sin (θ b))⁻¹ *
            (Q * (-Real.sin (θ b) * (Real.sin (θ b) ^ (k b - 1) * Real.sin (θ b)) +
              Real.cos (θ b) * ((k b : ℝ) * Real.sin (θ b) ^ (k b - 1) * Real.cos (θ b)))) =
            Q * (gPolar b)⁻¹ * (Real.sin (θ b))⁻¹ *
              (-(Real.sin (θ b) ^ 2) + (k b : ℝ) * Real.cos (θ b) ^ 2) := by
          field_simp [hsinb, hgP, hS_ne]
        _ = Q * (gPolar b)⁻¹ * (Real.sin (θ b))⁻¹ *
              ((k b : ℝ) - Real.sin (θ b) ^ 2 * ((k b : ℝ) + 1)) := by
          rw [hcos_sq]; ring
        _ = Q * Real.sin (θ b) *
              ((k b : ℝ) / (gPolar b * Real.sin (θ b) ^ 2) - ((k b : ℝ) + 1) / gPolar b) := by
          field_simp [hsinb, hgP]
    · have hfalse : (isOdd && b.val == 0) = false := (Bool.not_eq_true _).mp hodd
      have heb : e b = 1 := by simp only [e, hfalse]; decide
      have hcosb : Real.cos (θ b) ≠ 0 := hcos b hfalse
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd, heb]
      have hd : HasDerivAt (fun t ↦ Q * (Real.cos t ^ (1 + 1) * Real.sin t ^ k b))
          (Q * (2 * Real.cos (θ b) * (-Real.sin (θ b)) * Real.sin (θ b) ^ k b +
            Real.cos (θ b) ^ 2 * ((k b : ℝ) * Real.sin (θ b) ^ (k b - 1) * Real.cos (θ b))))
          (θ b) := by
        have hcos2 : HasDerivAt (fun t : ℝ ↦ Real.cos t ^ 2)
            (2 * Real.cos (θ b) * (-Real.sin (θ b))) (θ b) :=
          (((Real.hasDerivAt_cos (θ b)).pow 2).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
            (show ((2 : ℕ) : ℝ) * Real.cos (θ b) ^ (2 - 1) * (-Real.sin (θ b)) =
              2 * Real.cos (θ b) * (-Real.sin (θ b)) by norm_num)
        have hsink : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ k b)
            ((k b : ℝ) * Real.sin (θ b) ^ (k b - 1) * Real.cos (θ b)) (θ b) :=
          (Real.hasDerivAt_sin (θ b)).pow (k b)
        refine (((hcos2.mul hsink).const_mul Q).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ by
            simp only [Pi.mul_apply, show (1 + 1 : ℕ) = 2 by rfl])).congr_deriv ?_
        ring
      rw [hd.deriv, pow_one, hgNext, hμ, hS_pow,
        show ((k b + 2 : ℕ) : ℝ) = (k b : ℝ) + 2 by push_cast; ring]
      have hS_ne : Real.sin (θ b) ^ (k b - 1) ≠ 0 := pow_ne_zero (k b - 1) hsinb
      calc
        (gPolar b)⁻¹ * (Real.cos (θ b) * (Real.sin (θ b) ^ (k b - 1) * Real.sin (θ b)))⁻¹ *
            (Q * (2 * Real.cos (θ b) * -Real.sin (θ b) *
                (Real.sin (θ b) ^ (k b - 1) * Real.sin (θ b)) +
              Real.cos (θ b) ^ 2 * ((k b : ℝ) * Real.sin (θ b) ^ (k b - 1) * Real.cos (θ b)))) =
            Q * (gPolar b)⁻¹ * (Real.sin (θ b))⁻¹ *
              (-2 * Real.sin (θ b) ^ 2 + (k b : ℝ) * Real.cos (θ b) ^ 2) := by
          field_simp [hsinb, hcosb, hgP, hS_ne]
        _ = Q * (gPolar b)⁻¹ * (Real.sin (θ b))⁻¹ *
              ((k b : ℝ) - Real.sin (θ b) ^ 2 * ((k b : ℝ) + 2)) := by
          rw [hcos_sq]; ring
        _ = Q * Real.sin (θ b) *
              ((k b : ℝ) / (gPolar b * Real.sin (θ b) ^ 2) - ((k b : ℝ) + 2) / gPolar b) := by
          field_simp [hsinb, hgP]

private lemma sum_polar_telescope {m : ℕ} (p : ℕ → ℝ) (K : ℕ → ℝ) (b : ℕ) (hbm : b + 1 ≤ m)
    (hK : ∀ c, c < b → K (c + 1) = K c - 2) :
    ∑ c ∈ Finset.univ.filter (fun c : Fin m ↦ c.val < b + 1),
        (K c.val * p (c.val + 1) - (K c.val + 2) * p c.val) =
      K b * p (b + 1) - (K 0 + 2) * p 0 := by
  induction b with
  | zero =>
    have hflt : (Finset.univ.filter fun c : Fin m ↦ c.val < 0 + 1) = {⟨0, hbm⟩} := by
      ext c; simp [Fin.ext_iff]
    rw [hflt, Finset.sum_singleton]
  | succ b' ih =>
    have hsplit : (Finset.univ.filter fun c : Fin m ↦ c.val < b' + 1 + 1) =
        insert ⟨b' + 1, by omega⟩ (Finset.univ.filter fun c : Fin m ↦ c.val < b' + 1) := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih (by omega) (fun c hc ↦ hK c (by omega))]
    have hKb := hK b' (Nat.lt_succ_self b')
    dsimp; rw [hKb]; ring

/-- Unit-sphere polar Laplacian in `Fin (m + 1)` (`m = N - 1` for even dimension `2 * (m + 1)`):
`∑ b, polarDiv_b(μ_{i₀}) = (1 / μ_{i₀}^2 - (2 * m + 1)) * μ_{i₀}`. -/
theorem polysphericalPolarLaplacian_even_aux (m : ℕ) (θ : Fin m → ℝ)
    (hsin : ∀ a, Real.sin (θ a) ≠ 0) (hcos : ∀ a, Real.cos (θ a) ≠ 0) (i₀ : Fin (m + 1)) :
    let k : Fin m → ℕ := fun c ↦ 2 * m - 2 * c.val - 1
    let gPolar : Fin m → ℝ := fun c ↦ ∏ d : Fin m with d.val < c.val, Real.sin (θ d) ^ 2
    let μ := hypersphericalDirection m θ i₀
    ∑ b : Fin m, (gPolar b)⁻¹ * (Real.cos (θ b) * Real.sin (θ b) ^ k b)⁻¹ *
        deriv (fun t ↦ (Real.cos t * Real.sin t ^ k b) *
          deriv (fun s ↦ hypersphericalDirection m (Function.update θ b s) i₀) t) (θ b) =
      (1 / μ ^ 2 - (2 * (m : ℝ) + 1)) * μ := by
  intro k gPolar μ
  have hterm : ∀ b : Fin m,
      (gPolar b)⁻¹ * (Real.cos (θ b) * Real.sin (θ b) ^ k b)⁻¹ *
        deriv (fun t ↦ (Real.cos t * Real.sin t ^ k b) *
          deriv (fun s ↦ hypersphericalDirection m (Function.update θ b s) i₀) t) (θ b) =
      if i₀.val < b.val then 0
      else if i₀.val = b.val then
        μ * (1 / μ ^ 2 - ((k b + 2 : ℕ) : ℝ) / gPolar b)
      else
        let gNext := ∏ d : Fin m with d.val < b.val + 1, Real.sin (θ d) ^ 2
        μ * ((k b : ℝ) / gNext - ((k b + 2 : ℕ) : ℝ) / gPolar b) := fun b ↦ by
    simpa [k, gPolar, μ] using polarTerm_eq false θ hsin (fun a _ ↦ hcos a) b i₀
  simp_rw [hterm]
  let p : ℕ → ℝ := fun n ↦ (∏ d : Fin m with d.val < n, Real.sin (θ d) ^ 2)⁻¹
  let K : ℕ → ℝ := fun n ↦ ((2 * m - 2 * n - 1 : ℕ) : ℝ)
  have hp0 : p 0 = 1 := by simp [p]
  have hpg : ∀ b : Fin m, (gPolar b)⁻¹ = p b.val := fun _ ↦ rfl
  have hpgn : ∀ b : Fin m,
      (∏ d : Fin m with d.val < b.val + 1, Real.sin (θ d) ^ 2)⁻¹ = p (b.val + 1) := fun _ ↦ rfl
  have hK_eq : ∀ b : Fin m, (k b : ℝ) = K b.val := fun _ ↦ rfl
  have hK_step : ∀ j, j + 1 < m → K (j + 1) = K j - 2 := fun j hj ↦ by
    dsimp [K]; have h1 : 2 * m - 2 * (j + 1) - 1 + 2 = 2 * m - 2 * j - 1 := by omega
    rw [← h1, Nat.cast_add]; ring
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ i₀.isLt) with hi_eq | hi_lt
  · rcases m with _ | m'
    · have : μ = 1 := by simp [μ]
      simp [this]
    · have hsplit : ∀ b : Fin (m' + 1),
          (if i₀.val < b.val then (0 : ℝ) else if i₀.val = b.val then
              μ * (1 / μ ^ 2 - ((k b + 2 : ℕ) : ℝ) / gPolar b)
            else μ * ((k b : ℝ) / (∏ d : Fin (m' + 1) with d.val < b.val + 1, Real.sin (θ d) ^ 2) -
              ((k b + 2 : ℕ) : ℝ) / gPolar b)) =
          μ * (K b.val * p (b.val + 1) - (K b.val + 2) * p b.val) := fun b ↦ by
        have hb := b.isLt
        have hn1 : ¬ i₀.val < b.val := by omega
        have hn2 : i₀.val ≠ b.val := by omega
        simp only [hn1, hn2, ↓reduceIte]
        rw [div_eq_mul_inv, div_eq_mul_inv, hpg, hpgn, hK_eq]; push_cast; ring
      simp_rw [hsplit, ← Finset.mul_sum]
      have hflt_eq : (Finset.univ : Finset (Fin (m' + 1))) =
          Finset.univ.filter (fun b : Fin (m' + 1) ↦ b.val < m' + 1) := by
        ext b; simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]; exact b.isLt
      rw [hflt_eq, sum_polar_telescope p K m' le_rfl (fun c hc ↦ hK_step c (by omega))]
      have hKm : K m' = 1 := by
        dsimp [K]; rw [show 2 * (m' + 1) - 2 * m' - 1 = 1 by omega, Nat.cast_one]
      have hK0 : K 0 + 2 = 2 * ((m' + 1 : ℕ) : ℝ) + 1 := by
        dsimp [K]
        have h1 : 2 * (m' + 1) - 1 + 2 = 2 * (m' + 1) + 1 := by omega
        calc
          ((2 * (m' + 1) - 1 : ℕ) : ℝ) + 2 = ((2 * (m' + 1) - 1 + 2 : ℕ) : ℝ) := by
            push_cast; rfl
          _ = ((2 * (m' + 1) + 1 : ℕ) : ℝ) := by rw [h1]
          _ = 2 * ((m' + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hpm : p (m' + 1) = 1 / μ ^ 2 := by
        have hμp : μ ^ 2 = ∏ d : Fin (m' + 1), Real.sin (θ d) ^ 2 := by
          rw [show μ = hypersphericalDirection (m' + 1) θ ⟨m' + 1, Nat.lt_succ_self _⟩ from
            congrArg _ (Fin.ext hi_eq), hypersphericalDirection_last, Finset.prod_pow]
        have hset : (Finset.univ.filter fun d : Fin (m' + 1) ↦ d.val < m' + 1) = Finset.univ := by
          ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact d.isLt
        dsimp [p]; rw [one_div, hμp, hset]
      rw [hKm, one_mul, hpm, hK0, hp0, mul_one]; ring
  · have hsum_split : (Finset.univ : Finset (Fin m)) =
        insert ⟨i₀.val, hi_lt⟩ (Finset.univ.filter fun b : Fin m ↦ b.val < i₀.val) ∪
        Finset.univ.filter fun b : Fin m ↦ i₀.val < b.val := by
      ext b; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_filter,
        true_and, Fin.ext_iff, true_iff]
      rcases lt_trichotomy b.val i₀.val with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    have hdisj : Disjoint
        (insert (⟨i₀.val, hi_lt⟩ : Fin m) (Finset.univ.filter fun b : Fin m ↦ b.val < i₀.val))
        (Finset.univ.filter fun b : Fin m ↦ i₀.val < b.val) := by
      rw [Finset.disjoint_left]; intro b hb1 hb2
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.ext_iff] at hb1 hb2
      rcases hb1 with h | h <;> omega
    have hnot : (⟨i₀.val, hi_lt⟩ : Fin m) ∉
        Finset.univ.filter (fun b : Fin m ↦ b.val < i₀.val) := by
      simp
    let f : Fin m → ℝ := fun b ↦
      if i₀.val < b.val then 0 else if i₀.val = b.val then
        μ * (1 / μ ^ 2 - ((k b + 2 : ℕ) : ℝ) / gPolar b) else
        μ * ((k b : ℝ) / (∏ d : Fin m with d.val < b.val + 1, Real.sin (θ d) ^ 2) -
          ((k b + 2 : ℕ) : ℝ) / gPolar b)
    have hsplit_sum : ∑ b : Fin m, f b =
        (f ⟨i₀.val, hi_lt⟩ +
            ∑ b ∈ Finset.univ.filter (fun b : Fin m ↦ b.val < i₀.val), f b) +
          ∑ b ∈ Finset.univ.filter (fun b : Fin m ↦ i₀.val < b.val), f b := by
      calc
        ∑ b : Fin m, f b =
            ∑ b ∈ insert ⟨i₀.val, hi_lt⟩
                (Finset.univ.filter fun b : Fin m ↦ b.val < i₀.val) ∪
              Finset.univ.filter fun b : Fin m ↦ i₀.val < b.val, f b := by
          congr 1
        _ = (∑ b ∈ insert ⟨i₀.val, hi_lt⟩
                (Finset.univ.filter fun b : Fin m ↦ b.val < i₀.val), f b) +
            ∑ b ∈ Finset.univ.filter (fun b : Fin m ↦ i₀.val < b.val), f b :=
          Finset.sum_union hdisj
        _ = _ := by rw [Finset.sum_insert hnot]
    have h0_tail : ∑ b ∈ Finset.univ.filter (fun b : Fin m ↦ i₀.val < b.val), f b = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by
        dsimp only [f]; rw [ite_eq_left_iff]; intro h; exact absurd (Finset.mem_filter.mp hb).2 h
    have hdiag : f ⟨i₀.val, hi_lt⟩ =
        μ * (1 / μ ^ 2 - (K i₀.val + 2) * p i₀.val) := by
      dsimp only [f]; simp only [lt_irrefl, ↓reduceIte, div_eq_mul_inv, hpg]; push_cast; rfl
    have hpref : ∑ b ∈ Finset.univ.filter (fun b : Fin m ↦ b.val < i₀.val), f b =
        μ * ∑ b ∈ Finset.univ.filter (fun b : Fin m ↦ b.val < i₀.val),
          (K b.val * p (b.val + 1) - (K b.val + 2) * p b.val) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hblt := (Finset.mem_filter.mp hb).2
      have hn1 : ¬ i₀.val < b.val := by omega
      have hn2 : i₀.val ≠ b.val := by omega
      dsimp only [f]; simp only [hn1, hn2, ↓reduceIte]
      rw [div_eq_mul_inv, div_eq_mul_inv, hpg, hpgn, hK_eq]; push_cast; ring
    have hK0 : K 0 + 2 = 2 * (m : ℝ) + 1 := by
      dsimp [K]
      have h1 : 2 * m - 1 + 2 = 2 * m + 1 := by omega
      calc
        ((2 * m - 1 : ℕ) : ℝ) + 2 = ((2 * m - 1 + 2 : ℕ) : ℝ) := by push_cast; rfl
        _ = ((2 * m + 1 : ℕ) : ℝ) := by rw [h1]
        _ = 2 * (m : ℝ) + 1 := by push_cast; ring
    change ∑ b : Fin m, f b = (1 / μ ^ 2 - (2 * (m : ℝ) + 1)) * μ
    rw [hsplit_sum, h0_tail, add_zero, hdiag, hpref]
    rcases Nat.eq_zero_or_pos i₀.val with hi0 | hipos
    · have hempty : (Finset.univ.filter fun b : Fin m ↦ b.val < i₀.val) = ∅ := by
        ext b; simp [hi0]
      rw [hempty, Finset.sum_empty, mul_zero, add_zero, hi0, hp0, hK0]; ring
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hipos.ne'
      have hp_eq : p i₀.val = p (j + 1) := congrArg p (by omega)
      rw [hj, sum_polar_telescope p K j (by omega) (fun c hc ↦ hK_step c (by omega))]
      have hKj : K j = K i₀.val + 2 := by
        dsimp [K]
        have h1 : 2 * m - 2 * j - 1 = 2 * m - 2 * i₀.val - 1 + 2 := by omega
        rw [h1, Nat.cast_add]; norm_num
      rw [hKj, ← hj, hp_eq, hK0, hp0, mul_one]; ring

/-- Unit-sphere polar Laplacian in even dimension `2 * N` (`1 ≤ N`):
`∑ b, polarDiv_b(μ_{i₀}) = (1 / μ_{i₀}^2 - (2 * N - 1)) * μ_{i₀}`. -/
theorem polysphericalPolarLaplacian_even {N : ℕ} (hN : 1 ≤ N) (θ : Fin (N - 1) → ℝ)
    (hsin : ∀ a, Real.sin (θ a) ≠ 0) (hcos : ∀ a, Real.cos (θ a) ≠ 0) (i₀ : Fin N) :
    let m := N - 1
    let k : Fin m → ℕ := fun c ↦ 2 * m - 2 * c.val - 1
    let gPolar : Fin m → ℝ := fun c ↦ ∏ d : Fin m with d.val < c.val, Real.sin (θ d) ^ 2
    let μ := hypersphericalDirection m θ ⟨i₀.val, by omega⟩
    ∑ b : Fin m, (gPolar b)⁻¹ * (Real.cos (θ b) * Real.sin (θ b) ^ k b)⁻¹ *
        deriv (fun t ↦ (Real.cos t * Real.sin t ^ k b) *
          deriv (fun s ↦ hypersphericalDirection m (Function.update θ b s)
            ⟨i₀.val, by omega⟩) t) (θ b) =
      (1 / μ ^ 2 - (2 * (N : ℝ) - 1)) * μ := by
  have h := polysphericalPolarLaplacian_even_aux (N - 1) θ hsin hcos ⟨i₀.val, by omega⟩
  have hm : 2 * ((N - 1 : ℕ) : ℝ) + 1 = 2 * (N : ℝ) - 1 := by
    rw [Nat.cast_sub hN, Nat.cast_one]; ring
  simpa [hm] using h

/-- Unit-sphere polar Laplacian for `μ₀ = cos θ₀` in odd dimension `2 * N + 1`:
`∑ b, polarDiv_b(μ₀) = -(2 * N) * μ₀`. -/
theorem polysphericalPolarLaplacian_odd_zero (N : ℕ) (θ : Fin N → ℝ)
    (hsin : ∀ a, Real.sin (θ a) ≠ 0) (hcos : ∀ a : Fin N, a.val ≠ 0 → Real.cos (θ a) ≠ 0) :
    let k : Fin N → ℕ := fun c ↦ 2 * N - 2 * c.val - 1
    let e : Fin N → ℕ := fun c ↦ if c.val = 0 then 0 else 1
    let gPolar : Fin N → ℝ := fun c ↦ ∏ d : Fin N with d.val < c.val, Real.sin (θ d) ^ 2
    let μ := hypersphericalDirection N θ 0
    ∑ b : Fin N, (gPolar b)⁻¹ * (Real.cos (θ b) ^ e b * Real.sin (θ b) ^ k b)⁻¹ *
        deriv (fun t ↦ (Real.cos t ^ e b * Real.sin t ^ k b) *
          deriv (fun s ↦ hypersphericalDirection N (Function.update θ b s) 0) t) (θ b) =
      -(2 * (N : ℝ)) * μ := by
  intro k e gPolar μ
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hterm : ∀ b : Fin N,
      (gPolar b)⁻¹ * (Real.cos (θ b) ^ e b * Real.sin (θ b) ^ k b)⁻¹ *
        deriv (fun t ↦ (Real.cos t ^ e b * Real.sin t ^ k b) *
          deriv (fun s ↦ hypersphericalDirection N (Function.update θ b s) 0) t) (θ b) =
      if b.val = 0 then -(2 * (N : ℝ)) * μ else 0 := fun b ↦ by
    have hp := polarTerm_eq true θ hsin (fun a ha ↦ hcos a (by simpa using ha)) b 0
    have heq : (fun c : Fin N ↦ if true && c.val == 0 then 0 else 1) = e := by
      ext c; simp [e]
    rw [heq] at hp; rw [hp]
    by_cases hb0 : b.val = 0
    · simp only [Fin.val_zero, hb0, lt_self_iff_false, ↓reduceIte, Bool.true_and,
        beq_self_eq_true]
      have hk0 : ((2 * N - 2 * 0 - 1 + 1 : ℕ) : ℝ) = 2 * (N : ℝ) := by
        rw [show 2 * N - 2 * 0 - 1 + 1 = 2 * N by omega, Nat.cast_mul, Nat.cast_ofNat]
      dsimp only [μ]; rw [hk0]
    · simp only [Fin.val_zero, Nat.pos_of_ne_zero hb0, ↓reduceIte, hb0]
  simp_rw [hterm]
  rw [Finset.sum_eq_single ⟨0, hN⟩ (fun b _ hb ↦ by
      rw [ite_eq_right_iff]; intro h; exact absurd (Fin.ext h) hb)
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp

/-- Unit-sphere polar Laplacian for `μ_{i.succ}` (`i : Fin N`) in odd dimension `2 * N + 1`:
`∑ b, polarDiv_b(μ_{i.succ}) = (1 / μ_{i.succ}^2 - (2 * N)) * μ_{i.succ}`. -/
theorem polysphericalPolarLaplacian_odd_succ {N : ℕ} (θ : Fin N → ℝ)
    (hsin : ∀ a, Real.sin (θ a) ≠ 0) (hcos : ∀ a : Fin N, a.val ≠ 0 → Real.cos (θ a) ≠ 0)
    (i : Fin N) :
    let k : Fin N → ℕ := fun c ↦ 2 * N - 2 * c.val - 1
    let e : Fin N → ℕ := fun c ↦ if c.val = 0 then 0 else 1
    let gPolar : Fin N → ℝ := fun c ↦ ∏ d : Fin N with d.val < c.val, Real.sin (θ d) ^ 2
    let μ := hypersphericalDirection N θ i.succ
    ∑ b : Fin N, (gPolar b)⁻¹ * (Real.cos (θ b) ^ e b * Real.sin (θ b) ^ k b)⁻¹ *
        deriv (fun t ↦ (Real.cos t ^ e b * Real.sin t ^ k b) *
          deriv (fun s ↦ hypersphericalDirection N (Function.update θ b s) i.succ) t) (θ b) =
      (1 / μ ^ 2 - 2 * (N : ℝ)) * μ := by
  intro k e gPolar μ
  have hN : 1 ≤ N := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have hterm : ∀ b : Fin N,
      (gPolar b)⁻¹ * (Real.cos (θ b) ^ e b * Real.sin (θ b) ^ k b)⁻¹ *
        deriv (fun t ↦ (Real.cos t ^ e b * Real.sin t ^ k b) *
          deriv (fun s ↦ hypersphericalDirection N (Function.update θ b s) i.succ) t) (θ b) =
      if i.succ.val < b.val then 0
      else if i.succ.val = b.val then
        μ * (1 / μ ^ 2 - ((k b + 2 : ℕ) : ℝ) / gPolar b)
      else if b.val = 0 then
        μ * ((k b : ℝ) / (∏ d : Fin N with d.val < b.val + 1, Real.sin (θ d) ^ 2) -
          ((k b + 1 : ℕ) : ℝ) / gPolar b)
      else
        μ * ((k b : ℝ) / (∏ d : Fin N with d.val < b.val + 1, Real.sin (θ d) ^ 2) -
          ((k b + 2 : ℕ) : ℝ) / gPolar b) := fun b ↦ by
    have hp := polarTerm_eq true θ hsin (fun a ha ↦ hcos a (by simpa using ha)) b i.succ
    have heq : (fun c : Fin N ↦ if true && c.val == 0 then 0 else 1) = e := by
      ext c; simp [e]
    rw [heq] at hp; rw [hp]
    by_cases hlt : i.succ.val < b.val
    · simp only [hlt, ↓reduceIte]
    · by_cases heq' : i.succ.val = b.val
      · have hb0 : b.val ≠ 0 := by rw [← heq']; exact Nat.succ_ne_zero _
        simp only [heq', lt_irrefl, ↓reduceIte, Bool.true_and, beq_iff_eq, hb0]
        rfl
      · by_cases hb0 : b.val = 0
        · have hne0 : i.succ.val ≠ 0 := Nat.succ_ne_zero _
          have hgp1 : gPolar b = 1 := by dsimp [gPolar]; simp [hb0]
          have hflt_false : (Finset.univ.filter fun _ : Fin N ↦ False) = ∅ := by ext x; simp
          simp only [hb0, hne0, Nat.not_lt_zero, ↓reduceIte, Bool.true_and, beq_self_eq_true]
          dsimp only [μ, k]
          rw [hgp1, div_one, hflt_false, Finset.prod_empty, div_one, hb0]
        · simp only [hlt, heq', hb0, ↓reduceIte, Bool.true_and, beq_iff_eq]
          rfl
  simp_rw [hterm]
  let p : ℕ → ℝ := fun n ↦ (∏ d : Fin N with d.val < n, Real.sin (θ d) ^ 2)⁻¹
  let K : ℕ → ℝ := fun n ↦ ((2 * N - 2 * n - 1 : ℕ) : ℝ)
  let c₀ : ℕ → ℝ := fun n ↦ if n = 0 then 2 * (N : ℝ) else K n + 2
  have hp0 : p 0 = 1 := by simp [p]
  have hpg : ∀ b : Fin N, (gPolar b)⁻¹ = p b.val := fun _ ↦ rfl
  have hpgn : ∀ b : Fin N,
      (∏ d : Fin N with d.val < b.val + 1, Real.sin (θ d) ^ 2)⁻¹ = p (b.val + 1) := fun _ ↦ rfl
  have hK_eq : ∀ b : Fin N, (k b : ℝ) = K b.val := fun _ ↦ rfl
  have hstep : ∀ (b : ℕ) (hb : b + 1 ≤ N),
      ∑ c ∈ Finset.univ.filter (fun c : Fin N ↦ c.val < b + 1),
          (K c.val * p (c.val + 1) - c₀ c.val * p c.val) =
        K b * p (b + 1) - 2 * (N : ℝ) * p 0 := by
    intro b hb
    induction b with
    | zero =>
      have hflt : (Finset.univ.filter fun c : Fin N ↦ c.val < 0 + 1) = {⟨0, hN⟩} := by
        ext c; simp [Fin.ext_iff]
      rw [hflt, Finset.sum_singleton]; dsimp [c₀]
    | succ b' ih =>
      have hsplit : (Finset.univ.filter fun c : Fin N ↦ c.val < b' + 1 + 1) =
          insert ⟨b' + 1, by omega⟩ (Finset.univ.filter fun c : Fin N ↦ c.val < b' + 1) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih (by omega)]
      have hK_b : K b' = c₀ (b' + 1) := by
        dsimp [c₀, K]
        have h1 : 2 * N - 2 * b' - 1 = 2 * N - 2 * (b' + 1) - 1 + 2 := by omega
        rw [h1, Nat.cast_add]; norm_num
      dsimp; rw [hK_b]; ring
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt i.isLt) with hi_eq | hi_lt
  · have his : i.succ.val = N := hi_eq
    have hsplit : ∀ b : Fin N,
        (if i.succ.val < b.val then (0 : ℝ) else if i.succ.val = b.val then
            μ * (1 / μ ^ 2 - ((k b + 2 : ℕ) : ℝ) / gPolar b)
          else if b.val = 0 then
            μ * ((k b : ℝ) / (∏ d : Fin N with d.val < b.val + 1, Real.sin (θ d) ^ 2) -
              ((k b + 1 : ℕ) : ℝ) / gPolar b)
          else
            μ * ((k b : ℝ) / (∏ d : Fin N with d.val < b.val + 1, Real.sin (θ d) ^ 2) -
              ((k b + 2 : ℕ) : ℝ) / gPolar b)) =
        μ * (K b.val * p (b.val + 1) - c₀ b.val * p b.val) := fun b ↦ by
      have hb := b.isLt
      have hn1 : ¬ i.succ.val < b.val := by omega
      have hn2 : i.succ.val ≠ b.val := by omega
      simp only [hn1, hn2, ↓reduceIte]
      by_cases hb0 : b.val = 0
      · have hk0 : ((k b + 1 : ℕ) : ℝ) = c₀ b.val := by
          simp only [c₀, hb0, ↓reduceIte, k]
          have h1 : 2 * N - 2 * 0 - 1 + 1 = 2 * N := by omega
          rw [h1, Nat.cast_mul, Nat.cast_ofNat]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hb0 h, div_eq_mul_inv, div_eq_mul_inv, hpg,
          hpgn, hK_eq, hk0, hb0]
      · have hkb : ((k b + 2 : ℕ) : ℝ) = c₀ b.val := by
          simp only [c₀, ite_eq_right_iff.mpr fun h ↦ absurd h hb0, K, k, Nat.cast_add]
          norm_num
        simp only [hb0, ↓reduceIte, div_eq_mul_inv, hpg, hpgn, hK_eq, hkb]
    simp_rw [hsplit, ← Finset.mul_sum]
    have hflt_eq : (Finset.univ : Finset (Fin N)) =
        Finset.univ.filter (fun b : Fin N ↦ b.val < N) := by
      ext b; simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]; exact b.isLt
    obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    rw [hflt_eq, hstep N' le_rfl]
    have hKN : K N' = 1 := by
      dsimp [K]; rw [show 2 * (N' + 1) - 2 * N' - 1 = 1 by omega, Nat.cast_one]
    have hpN : p (N' + 1) = 1 / μ ^ 2 := by
      have hμp : μ ^ 2 = ∏ d : Fin (N' + 1), Real.sin (θ d) ^ 2 := by
        rw [show μ = hypersphericalDirection (N' + 1) θ ⟨N' + 1, Nat.lt_succ_self _⟩ from
          congrArg _ (Fin.ext his), hypersphericalDirection_last, Finset.prod_pow]
      have hset : (Finset.univ.filter fun d : Fin (N' + 1) ↦ d.val < N' + 1) = Finset.univ := by
        ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact d.isLt
      dsimp [p]; rw [one_div, hμp, hset]
    rw [hKN, one_mul, hpN, hp0, mul_one]; ring
  · have hsum_split : (Finset.univ : Finset (Fin N)) =
        insert ⟨i.succ.val, hi_lt⟩ (Finset.univ.filter fun b : Fin N ↦ b.val < i.succ.val) ∪
        Finset.univ.filter fun b : Fin N ↦ i.succ.val < b.val := by
      ext b; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_filter,
        true_and, Fin.ext_iff, true_iff]
      rcases lt_trichotomy b.val i.succ.val with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    have hdisj : Disjoint
        (insert (⟨i.succ.val, hi_lt⟩ : Fin N)
          (Finset.univ.filter fun b : Fin N ↦ b.val < i.succ.val))
        (Finset.univ.filter fun b : Fin N ↦ i.succ.val < b.val) := by
      rw [Finset.disjoint_left]; intro b hb1 hb2
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.ext_iff] at hb1 hb2
      rcases hb1 with h | h <;> omega
    have hnot : (⟨i.succ.val, hi_lt⟩ : Fin N) ∉
        Finset.univ.filter (fun b : Fin N ↦ b.val < i.succ.val) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; exact le_rfl
    let f : Fin N → ℝ := fun b ↦
      if i.succ.val < b.val then 0 else if i.succ.val = b.val then
        μ * (1 / μ ^ 2 - ((k b + 2 : ℕ) : ℝ) / gPolar b)
      else if b.val = 0 then
        μ * ((k b : ℝ) / (∏ d : Fin N with d.val < b.val + 1, Real.sin (θ d) ^ 2) -
          ((k b + 1 : ℕ) : ℝ) / gPolar b)
      else
        μ * ((k b : ℝ) / (∏ d : Fin N with d.val < b.val + 1, Real.sin (θ d) ^ 2) -
          ((k b + 2 : ℕ) : ℝ) / gPolar b)
    have hsplit_sum : ∑ b : Fin N, f b =
        (f ⟨i.succ.val, hi_lt⟩ +
            ∑ b ∈ Finset.univ.filter (fun b : Fin N ↦ b.val < i.succ.val), f b) +
          ∑ b ∈ Finset.univ.filter (fun b : Fin N ↦ i.succ.val < b.val), f b := by
      calc
        ∑ b : Fin N, f b =
            ∑ b ∈ insert ⟨i.succ.val, hi_lt⟩
                (Finset.univ.filter fun b : Fin N ↦ b.val < i.succ.val) ∪
              Finset.univ.filter fun b : Fin N ↦ i.succ.val < b.val, f b := by
          congr 1
        _ = (∑ b ∈ insert ⟨i.succ.val, hi_lt⟩
                (Finset.univ.filter fun b : Fin N ↦ b.val < i.succ.val), f b) +
            ∑ b ∈ Finset.univ.filter (fun b : Fin N ↦ i.succ.val < b.val), f b :=
          Finset.sum_union hdisj
        _ = _ := by rw [Finset.sum_insert hnot]
    have h0_tail : ∑ b ∈ Finset.univ.filter (fun b : Fin N ↦ i.succ.val < b.val), f b = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by
        dsimp only [f]; rw [ite_eq_left_iff]; intro h; exact absurd (Finset.mem_filter.mp hb).2 h
    have hdiag : f ⟨i.succ.val, hi_lt⟩ = μ * (1 / μ ^ 2 - (K i.succ.val + 2) * p i.succ.val) := by
      dsimp only [f]; simp only [lt_irrefl, ↓reduceIte, div_eq_mul_inv, hpg]; push_cast; rfl
    have hpref : ∑ b ∈ Finset.univ.filter (fun b : Fin N ↦ b.val < i.succ.val), f b =
        μ * ∑ b ∈ Finset.univ.filter (fun b : Fin N ↦ b.val < i.succ.val),
          (K b.val * p (b.val + 1) - c₀ b.val * p b.val) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hblt := (Finset.mem_filter.mp hb).2
      have hn1 : ¬ i.succ.val < b.val := by omega
      have hn2 : i.succ.val ≠ b.val := by omega
      dsimp only [f]; simp only [hn1, hn2, ↓reduceIte]
      by_cases hb0 : b.val = 0
      · have hk0 : ((k b + 1 : ℕ) : ℝ) = c₀ b.val := by
          simp only [c₀, hb0, ↓reduceIte, k]
          have h1 : 2 * N - 2 * 0 - 1 + 1 = 2 * N := by omega
          rw [h1, Nat.cast_mul, Nat.cast_ofNat]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hb0 h, div_eq_mul_inv, div_eq_mul_inv, hpg,
          hpgn, hK_eq, hk0, hb0]
      · have hkb : ((k b + 2 : ℕ) : ℝ) = c₀ b.val := by
          simp only [c₀, ite_eq_right_iff.mpr fun h ↦ absurd h hb0, K, k, Nat.cast_add]
          norm_num
        simp only [hb0, ↓reduceIte, div_eq_mul_inv, hpg, hpgn, hK_eq, hkb]
    have his : i.succ.val = i.val + 1 := rfl
    change ∑ b : Fin N, f b = (1 / μ ^ 2 - 2 * (N : ℝ)) * μ
    rw [hsplit_sum, h0_tail, add_zero, hdiag, hpref, his, hstep i.val (by omega)]
    have hKi : K i.val = K (i.val + 1) + 2 := by
      dsimp [K]; have h1 : 2 * N - 2 * i.val - 1 = 2 * N - 2 * (i.val + 1) - 1 + 2 := by omega
      rw [h1, Nat.cast_add]; norm_num
    rw [hKi, hp0, mul_one]; ring

end Papers.arxiv_2108_08694
