module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Mera, Tomoki Ozawa, "Engineering
   geometrically flat Chern bands with Fubini-Study K\"ahler structure", arXiv:2107.09039 (v2),
   https://arxiv.org/abs/2107.09039, DOI: https://doi.org/10.1103/PhysRevB.104.115160. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09039.ThetaMaps
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import PaperLib.Analysis.Harmonic.KelvinTransform
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.LeviForm
import TauCeti.Analysis.Complex.Wirtinger.LeviForm
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Doubly Periodic `∂∂̄`-Kernel and Holomorphic Theta Bundle Sections

Formalization of the torus harmonicity and holomorphic line-bundle section dimension results in
Appendix C of Mera and Ozawa (`arXiv:2107.09039v2`), verified completely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Doubly periodic `∂∂̄`-kernel constancy**: `IsDoublyPeriodic`, `∂_z ∂_{\bar z} u = (1/4) Δ u`,
   and constancy of doubly periodic `C²` solutions to `∂_z ∂_{\bar z} (log F) = 0`.
2. **Fourier completeness of the theta basis (`dim H⁰(BZ², L^{⊗ C}) = C`)**: unconditional proof
   via 1D Fourier series, Cauchy's rectangle theorem, and the identity principle that every
   holomorphic section of `L^{⊗ C}` (`C ≥ 1`) is a unique linear combination of
   `{thetaBasisSection C l τ}_{l=0}^{C-1}`, with flat-twist reduction and redundancy for `n > C`.
-/

public section

namespace Papers.arxiv_2107_09039

open scoped ComplexConjugate

noncomputable section

/-! ### 1. Doubly Periodic Functions, Complex `∂∂̄`, and Harmonic Constancy -/

/-- Double periodicity under the reciprocal lattice `2π ℤ + 2π τ ℤ` on `ℂ`. -/
def IsDoublyPeriodic {α : Type*} (τ : UpperHalfPlane) (f : ℂ → α) : Prop :=
  (∀ z : ℂ, f (z + 2 * Real.pi) = f z) ∧ (∀ z : ℂ, f (z + 2 * Real.pi * (τ : ℂ)) = f z)

theorem isDoublyPeriodic_iff {α : Type*} (τ : UpperHalfPlane) (f : ℂ → α) :
    IsDoublyPeriodic τ f ↔
      (∀ z : ℂ, f (z + 2 * Real.pi) = f z) ∧
        (∀ z : ℂ, f (z + 2 * Real.pi * (τ : ℂ)) = f z) := by rw [IsDoublyPeriodic]

private lemma periodic_int_mul {α : Type*} {f : ℂ → α} {p : ℂ} (hp : ∀ z : ℂ, f (z + p) = f z)
    (u : ℂ) (k : ℤ) : f (u + (k : ℂ) * p) = f u := by
  induction k using Int.induction_on with
  | zero => simp
  | succ r ih =>
    push_cast at ih ⊢; rw [show u + ((r : ℂ) + 1) * p = (u + (r : ℂ) * p) + p by ring, hp, ih]
  | pred r ih =>
    push_cast at ih ⊢
    have hsub := hp (u + -(r : ℂ) * p - p); rw [sub_add_cancel] at hsub
    rw [show u + (-(r : ℂ) - 1) * p = u + -(r : ℂ) * p - p by ring, ← hsub, ih]

/-- Full lattice invariance `f (z + 2π m + 2π n τ) = f z` for `m, n : ℤ`. -/
theorem IsDoublyPeriodic.add_int_lattice {α : Type*} {τ : UpperHalfPlane} {f : ℂ → α}
    (hf : IsDoublyPeriodic τ f) (z : ℂ) (m n : ℤ) :
    f (z + 2 * Real.pi * (m : ℂ) + 2 * Real.pi * (n : ℂ) * (τ : ℂ)) = f z := by
  rw [show z + 2 * Real.pi * (m : ℂ) + 2 * Real.pi * (n : ℂ) * (τ : ℂ) =
    z + (m : ℂ) * (2 * Real.pi) + (n : ℂ) * (2 * Real.pi * (τ : ℂ)) by ring,
    periodic_int_mul hf.2, periodic_int_mul hf.1]

/-- Any continuous doubly periodic function on `ℂ` has bounded range. -/
theorem IsDoublyPeriodic.isBounded_range {E : Type*} [NormedAddCommGroup E] {τ : UpperHalfPlane}
    {f : ℂ → E} (hf_per : IsDoublyPeriodic τ f) (hf_cont : Continuous f) :
    Bornology.IsBounded (Set.range f) := by
  let φ : ℝ × ℝ → ℂ := fun p ↦ 2 * Real.pi * (p.1 : ℂ) + 2 * Real.pi * (p.2 : ℂ) * (τ : ℂ)
  have hK : IsCompact (φ '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
    (isCompact_Icc.prod isCompact_Icc).image (by unfold φ; fun_prop)
  refine (hK.image hf_cont).isBounded.subset ?_
  rintro _ ⟨u, rfl⟩
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have h2pi_tau : 2 * Real.pi * τ.im ≠ 0 := mul_ne_zero h2pi τ.im_pos.ne'
  let t₂ : ℝ := u.im / (2 * Real.pi * τ.im)
  let t₁ : ℝ := (u.re - 2 * Real.pi * t₂ * τ.re) / (2 * Real.pi)
  let p : ℝ × ℝ := (t₁ - (⌊t₁⌋ : ℝ), t₂ - (⌊t₂⌋ : ℝ))
  refine ⟨φ p, ⟨p, ⟨⟨sub_nonneg.mpr (Int.floor_le t₁), by linarith [Int.lt_floor_add_one t₁]⟩,
    ⟨sub_nonneg.mpr (Int.floor_le t₂), by linarith [Int.lt_floor_add_one t₂]⟩⟩, rfl⟩, ?_⟩
  have hu : u = φ p + 2 * Real.pi * (⌊t₁⌋ : ℂ) + 2 * Real.pi * (⌊t₂⌋ : ℂ) * (τ : ℂ) := by
    apply Complex.ext
    · simpa [φ, Complex.add_re, Complex.mul_re] using (by
        dsimp only [p, t₁, t₂]; field_simp [h2pi, h2pi_tau]; ring :
        u.re = 2 * Real.pi * p.1 + 2 * Real.pi * p.2 * τ.re +
          2 * Real.pi * (⌊t₁⌋ : ℝ) + 2 * Real.pi * (⌊t₂⌋ : ℝ) * τ.re)
    · simpa [φ, Complex.add_im, Complex.mul_im] using (by
        dsimp only [p, t₂]; field_simp [h2pi_tau]; ring :
        u.im = 2 * Real.pi * p.2 * τ.im + 2 * Real.pi * (⌊t₂⌋ : ℝ) * τ.im)
  rw [hu, hf_per.add_int_lattice]

/-- Every doubly periodic harmonic real-valued function on `ℂ` is constant. -/
theorem doublyPeriodic_harmonic_const {τ : UpperHalfPlane} {u : ℂ → ℝ}
    (hper : IsDoublyPeriodic τ u) (hu : InnerProductSpace.HarmonicOnNhd u Set.univ) (z w : ℂ) :
    u z = u w :=
  InnerProductSpace.HarmonicOnNhd.eq_of_bddAbove hu
    (hper.isBounded_range (continuousOn_univ.mp hu.continuousOn)).bddAbove z w

/-- Complex `∂_z ∂_{\bar z}` equals `(1 / 4) Δ` for `C²` real-valued functions on `ℂ`. -/
theorem wirtinger_conjWirtinger_eq_quarter_laplacian {u : ℂ → ℝ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) :
    TauCeti.wirtingerDeriv (fun w ↦ TauCeti.conjWirtingerDeriv (fun y ↦ (u y : ℂ)) w 1) z 1 =
      ((Laplacian.laplacian u z / 4 : ℝ) : ℂ) := by
  rw [TauCeti.wirtingerDeriv_conjWirtingerDeriv_eq_leviForm hu 1 1,
    TauCeti.leviForm_apply_self hu 1, smul_eq_mul, mul_one]
  have hdiff : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfa (v : ℂ) : fderiv ℝ (fun w ↦ fderiv ℝ u w v) z v = fderiv ℝ (fderiv ℝ u) z v v := by
    simpa [ContinuousLinearMap.flip_apply] using
      DFunLike.congr_fun (hu.hasFDerivAt_fderiv_apply (by norm_num) v).fderiv v
  rw [TauCeti.hessianQuadraticForm_apply, TauCeti.hessianQuadraticForm_apply, ← hfa 1,
    ← hfa Complex.I, ← TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hdiff]

/-- Vanishing of `∂_z ∂_{\bar z} u` everywhere on `ℂ` is equivalent to harmonicity on `ℂ`. -/
theorem ddbar_eq_zero_iff_harmonicOnNhd {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) :
    (∀ z : ℂ,
      TauCeti.wirtingerDeriv (fun w ↦ TauCeti.conjWirtingerDeriv (fun y ↦ (u y : ℂ)) w 1) z 1 =
        0) ↔ InnerProductSpace.HarmonicOnNhd u Set.univ := by
  refine ⟨fun hdd z _ ↦ ⟨hu.contDiffAt, Filter.Eventually.of_forall fun w ↦ ?_⟩, fun hharm z ↦ ?_⟩
  · have hw := hdd w
    rw [wirtinger_conjWirtinger_eq_quarter_laplacian hu.contDiffAt, Complex.ofReal_eq_zero] at hw
    simp only [Pi.zero_apply]; linarith
  · rw [wirtinger_conjWirtinger_eq_quarter_laplacian hu.contDiffAt,
      (hharm z (Set.mem_univ z)).2.eq_of_nhds]; simp

/-- Any doubly periodic positive `C²` function `F : ℂ → ℝ` satisfying `∂_z ∂_{\bar z} log F = 0`
is constant on `ℂ`. -/
theorem doublyPeriodic_ddbar_log_zero_const {τ : UpperHalfPlane} {F : ℂ → ℝ}
    (hF_smooth : ContDiff ℝ 2 F) (hF_pos : ∀ z : ℂ, 0 < F z) (hF_per : IsDoublyPeriodic τ F)
    (hddbar : ∀ z : ℂ,
      TauCeti.wirtingerDeriv
        (fun w ↦ TauCeti.conjWirtingerDeriv (fun y ↦ (Real.log (F y) : ℂ)) w 1) z 1 = 0)
    (z w : ℂ) :
    F z = F w :=
  (Real.log_injOn_pos (hF_pos z) (hF_pos w)) <| doublyPeriodic_harmonic_const
    ⟨fun x ↦ congrArg Real.log (hF_per.1 x), fun x ↦ congrArg Real.log (hF_per.2 x)⟩
    ((ddbar_eq_zero_iff_harmonicOnNhd (hF_smooth.log fun x ↦ (hF_pos x).ne')).mp hddbar) z w

/-! ### 2. Fourier Completeness and Dimension of Holomorphic Sections of `L^{⊗ C}` -/

/-- Canonical holomorphic sections of `L^{⊗ C}` (`C ≥ 1`) over `ℂ / (2πℤ + 2πτℤ)`. -/
def IsThetaBundleSection (C : ℕ+) (τ : UpperHalfPlane) (ψ : ℂ → ℂ) : Prop :=
  Differentiable ℂ ψ ∧ (∀ z : ℂ, ψ (z + 2 * Real.pi) = ψ z) ∧
    (∀ z : ℂ, ψ (z + 2 * Real.pi * (τ : ℂ)) =
      Complex.exp (-Real.pi * Complex.I * (τ : ℂ) * (C : ℂ) - Complex.I * (C : ℂ) * z) * ψ z)

theorem isThetaBundleSection_iff (C : ℕ+) (τ : UpperHalfPlane) (ψ : ℂ → ℂ) :
    IsThetaBundleSection C τ ψ ↔
      Differentiable ℂ ψ ∧ (∀ z : ℂ, ψ (z + 2 * Real.pi) = ψ z) ∧
        (∀ z : ℂ, ψ (z + 2 * Real.pi * (τ : ℂ)) =
          Complex.exp (-Real.pi * Complex.I * (τ : ℂ) * (C : ℂ) -
            Complex.I * (C : ℂ) * z) * ψ z) := by rw [IsThetaBundleSection]

private def cTau (C : ℕ+) (τ : UpperHalfPlane) : UpperHalfPlane :=
  ⟨(C : ℂ) * (τ : ℂ), by
    simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr C.pos) τ.im_pos⟩

private noncomputable def thetaTerm (C : ℕ+) (l : Fin C) (τ : UpperHalfPlane) (z : ℂ) (m : ℤ) :
    ℂ :=
  Complex.exp (Complex.I * Real.pi * (τ : ℂ) * (((C : ℤ) * m + (l : ℤ) : ℤ) : ℂ) ^ 2 / (C : ℂ) +
    Complex.I * (((C : ℤ) * m + (l : ℤ) : ℤ) : ℂ) * z)

private lemma thetaBasisSection_hasSum_term (C : ℕ+) (l : Fin C) (τ : UpperHalfPlane) (z : ℂ) :
    HasSum (thetaTerm C l τ z) (thetaBasisSection C l τ z) := by
  have hC : (C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr C.ne_zero
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
  rw [thetaBasisSection_apply]
  refine (hasSum_thetaChar ((l : ℝ) / (C : ℝ)) 0 ((C : ℂ) * z / (2 * Real.pi))
    (cTau C τ)).congr_fun fun n ↦ ?_
  dsimp only [thetaTerm]; congr 1
  simp only [cTau, UpperHalfPlane.coe_mk, Complex.ofReal_zero, add_zero, Complex.ofReal_div,
    Complex.ofReal_natCast]
  push_cast; field_simp [hC, h2pi]

private lemma differentiable_thetaBasisSection (C : ℕ+) (l : ℕ) (τ : UpperHalfPlane) :
    Differentiable ℂ (thetaBasisSection C l τ) := by
  have hfun : thetaBasisSection C l τ = fun z ↦
      thetaChar ((l : ℝ) / (C : ℝ)) 0 ((C : ℂ) * z / (2 * Real.pi)) (cTau C τ) := by
    ext z; exact thetaBasisSection_apply C l τ z
  rw [hfun]
  have hd := differentiable_thetaChar ((l : ℝ) / (C : ℝ)) 0 (cTau C τ)
  exact fun z ↦ (hd _).comp z ((differentiableAt_id.const_mul _).div_const _)

/-- Every `thetaBasisSection C l τ` belongs to `H⁰(BZ², L^{⊗ C})`. -/
theorem thetaBasisSection_isThetaBundleSection (C : ℕ+) (l : ℕ) (τ : UpperHalfPlane) :
    IsThetaBundleSection C τ (thetaBasisSection C l τ) :=
  ⟨differentiable_thetaBasisSection C l τ,
    fun z ↦ by simpa using thetaBasisSection_quasiPeriodic C l τ z 1 0,
    fun z ↦ by simpa using thetaBasisSection_quasiPeriodic C l τ z 0 1⟩

private def intSplitEquiv (C : ℕ+) : ℤ × Fin C ≃ ℤ where
  toFun p := (C : ℤ) * p.1 + (p.2 : ℤ)
  invFun m := (m / (C : ℤ), ⟨(m % (C : ℤ)).toNat, by
    have hCpos : (0 : ℤ) < (C : ℤ) := Int.natCast_pos.mpr C.pos
    have h0 : 0 ≤ m % (C : ℤ) := Int.emod_nonneg m hCpos.ne'
    have hlt : m % (C : ℤ) < (C : ℤ) := Int.emod_lt_of_pos m hCpos
    omega⟩)
  left_inv p := by
    have hCpos : (0 : ℤ) < (C : ℤ) := Int.natCast_pos.mpr C.pos
    have h0 : 0 ≤ (p.2 : ℤ) := Int.natCast_nonneg _
    have hlt : (p.2 : ℤ) < (C : ℤ) := Int.ofNat_lt.mpr p.2.isLt
    ext
    · dsimp only
      rw [Int.mul_comm, Int.mul_add_ediv_right _ _ hCpos.ne', Int.ediv_eq_zero_of_lt h0 hlt,
        add_zero]
    · simp [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 hlt]
  right_inv m := by
    have hCpos : (0 : ℤ) < (C : ℤ) := Int.natCast_pos.mpr C.pos
    dsimp only; rw [Int.toNat_of_nonneg (Int.emod_nonneg m hCpos.ne')]
    exact Int.mul_ediv_add_emod m (C : ℤ)

private lemma fourier_two_pi_apply (m : ℤ) (x : ℝ) :
    fourier (T := 2 * Real.pi) m (x : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) := by
  rw [fourier_coe_apply]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
  congr 1; push_cast; field_simp [hpi]

private lemma norm_fourier_two_pi (m : ℤ) (x : ℝ) :
    ‖fourier (T := 2 * Real.pi) m (x : AddCircle (2 * Real.pi))‖ = 1 := by
  rw [fourier_two_pi_apply,
    show Complex.I * (m : ℂ) * (x : ℂ) = (((m : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma hasSum_split_fin {C : ℕ+} (g : ℤ × Fin C → ℂ) {a : Fin C → ℂ}
    (hg : ∀ l : Fin C, HasSum (fun n : ℤ ↦ g (n, l)) (a l)) :
    HasSum g (∑ l : Fin C, a l) := by
  have hG : ∀ l : Fin C, HasSum (fun p : ℤ × Fin C ↦ if p.2 = l then g p else 0) (a l) := fun l ↦
    (Function.Injective.hasSum_iff (f := fun p : ℤ × Fin C ↦ if p.2 = l then g p else 0)
      (g := fun n : ℤ ↦ (n, l)) (fun _ _ h ↦ (Prod.mk.inj h).1) (by
        rintro ⟨n, k⟩ hne; simp [show k ≠ l from fun h ↦ hne ⟨n, h ▸ rfl⟩])).mp
      (by simpa [Function.comp_def] using hg l)
  exact (hasSum_sum fun l _ ↦ hG l).congr_fun fun p ↦ by simp

private lemma summable_exp_neg_sq {a : ℝ} (ha : 0 < a) (y : ℝ) :
    Summable (fun m : ℤ ↦ Real.exp (-a * (m : ℝ) ^ 2 + |(m : ℝ)| * |y|)) := by
  refine (summable_pow_mul_jacobiTheta₂_term_bound (|y| / (2 * Real.pi))
    (div_pos ha Real.pi_pos) 0).congr fun m ↦ ?_
  simp only [pow_zero, one_mul, Int.cast_abs]; congr 1; field_simp [Real.pi_ne_zero]; ring

private lemma intCast_sq_re_im (q : ℤ) :
    ((q : ℂ) ^ 2).re = (q : ℝ) ^ 2 ∧ ((q : ℂ) ^ 2).im = 0 := by norm_cast

private lemma summable_fourierCoeff_of_entire_periodic {ψ : ℂ → ℂ} (hdiff : Differentiable ℂ ψ)
    (hper : ∀ z : ℂ, ψ (z + 2 * Real.pi) = ψ z) :
    let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    let hperR : Function.Periodic (fun x : ℝ ↦ ψ (x : ℂ)) (2 * Real.pi) :=
      fun x ↦ by simpa [Complex.ofReal_add, Complex.ofReal_mul] using hper (x : ℂ)
    Summable (fourierCoeff hperR.lift) := by
  intro _ hperR
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hψ_an : AnalyticOnNhd ℂ ψ Set.univ :=
    (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr hdiff.differentiableOn
  have hd1 : Differentiable ℂ (deriv ψ) :=
    (hψ_an.contDiff.iterate_deriv 1).differentiable (by norm_num)
  have hd2 : Differentiable ℂ (deriv (deriv ψ)) :=
    (hψ_an.contDiff.iterate_deriv 2).differentiable (by norm_num)
  have hper1 : ∀ z : ℂ, deriv ψ (z + 2 * Real.pi) = deriv ψ z := fun z ↦ by
    have hcomp : HasDerivAt (fun w ↦ ψ (w + 2 * Real.pi)) (deriv ψ (z + 2 * Real.pi)) z := by
      simpa [Function.comp_def] using
        (hdiff (z + 2 * Real.pi)).hasDerivAt.comp z ((hasDerivAt_id z).add_const (2 * Real.pi : ℂ))
    rw [show (fun w ↦ ψ (w + 2 * Real.pi)) = ψ from funext hper] at hcomp
    exact hcomp.unique (hdiff z).hasDerivAt
  have hf₁_cont : Continuous (fun x : ℝ ↦ deriv ψ (x : ℂ)) :=
    hd1.continuous.comp Complex.continuous_ofReal
  have hf₂_cont : Continuous (fun x : ℝ ↦ deriv (deriv ψ) (x : ℂ)) :=
    hd2.continuous.comp Complex.continuous_ofReal
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) (2 * Real.pi)) hf₂_cont.continuousOn
  have hbound : ∀ n : ℤ, ‖fourierCoeff hperR.lift n‖ ≤
      if n = 0 then ‖fourierCoeff hperR.lift 0‖ else M * (1 / (n : ℝ) ^ 2) := fun n ↦ by
    split_ifs with hn
    · subst hn; exact le_rfl
    · have hcoeff_eq :
          fourierCoeff hperR.lift n = fourierCoeffOn h2pi_pos (fun x : ℝ ↦ ψ (x : ℂ)) n := by
        rw [fourierCoeff_eq_intervalIntegral _ n 0, zero_add, fourierCoeffOn_eq_integral, sub_zero]
        rfl
      have h1 := fourierCoeffOn_of_hasDerivAt h2pi_pos hn
        (fun x _ ↦ (hdiff (x : ℂ)).hasDerivAt.comp_ofReal)
        (hf₁_cont.intervalIntegrable 0 (2 * Real.pi))
      have h2 := fourierCoeffOn_of_hasDerivAt h2pi_pos hn
        (fun x _ ↦ (hd1 (x : ℂ)).hasDerivAt.comp_ofReal)
        (hf₂_cont.intervalIntegrable 0 (2 * Real.pi))
      have hp0 : ψ ((2 * Real.pi : ℝ) : ℂ) = ψ ((0 : ℝ) : ℂ) := by simpa using hper 0
      have hp1 : deriv ψ ((2 * Real.pi : ℝ) : ℂ) = deriv ψ ((0 : ℝ) : ℂ) := by
        simpa using hper1 0
      rw [hp0, sub_self, mul_zero, zero_sub] at h1
      rw [hp1, sub_self, mul_zero, zero_sub] at h2
      have hstep : fourierCoeffOn h2pi_pos (fun x : ℝ ↦ ψ (x : ℂ)) n =
          ((2 * Real.pi : ℂ) / (2 * Real.pi * Complex.I * (n : ℂ))) ^ 2 *
            fourierCoeffOn h2pi_pos (fun x : ℝ ↦ deriv (deriv ψ) (x : ℂ)) n := by
        rw [h1, h2]; push_cast; ring
      have h2piC : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
      have hfrac : ‖(2 * Real.pi : ℂ) / (2 * Real.pi * Complex.I * (n : ℂ))‖ = 1 / |(n : ℝ)| := by
        rw [show (2 * Real.pi : ℂ) / (2 * Real.pi * Complex.I * (n : ℂ)) =
          1 / (Complex.I * (n : ℂ)) by field_simp [h2piC], norm_div, norm_one, norm_mul,
          Complex.norm_I, one_mul, Complex.norm_intCast]
      have hint_bound : ‖fourierCoeffOn h2pi_pos (fun x : ℝ ↦ deriv (deriv ψ) (x : ℂ)) n‖ ≤ M := by
        rw [fourierCoeffOn_eq_integral, sub_zero, norm_smul, Real.norm_eq_abs,
          abs_of_pos (one_div_pos.mpr h2pi_pos)]
        have hint_le : ‖∫ x in (0 : ℝ)..(2 * Real.pi),
              fourier (T := 2 * Real.pi) (-n) (x : AddCircle (2 * Real.pi)) •
                deriv (deriv ψ) (x : ℂ)‖ ≤ M * (2 * Real.pi) := by
          refine (intervalIntegral.norm_integral_le_integral_norm h2pi_pos.le).trans ?_
          calc ∫ x in (0 : ℝ)..(2 * Real.pi),
                ‖fourier (T := 2 * Real.pi) (-n) (x : AddCircle (2 * Real.pi)) •
                  deriv (deriv ψ) (x : ℂ)‖
              = ∫ x in (0 : ℝ)..(2 * Real.pi), ‖deriv (deriv ψ) (x : ℂ)‖ :=
                intervalIntegral.integral_congr fun x _ ↦ by
                  rw [smul_eq_mul, norm_mul, norm_fourier_two_pi, one_mul]
            _ ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), M :=
                intervalIntegral.integral_mono_on h2pi_pos.le
                  (hf₂_cont.norm.intervalIntegrable _ _) intervalIntegrable_const fun x hx ↦
                    hM x (by simpa [Set.uIcc_of_le h2pi_pos.le] using hx)
            _ = M * (2 * Real.pi) := by simp [mul_comm]
        calc (1 / (2 * Real.pi)) * _ ≤ (1 / (2 * Real.pi)) * (M * (2 * Real.pi)) := by gcongr
          _ = M := by field_simp [h2pi_pos.ne']
      rw [hcoeff_eq, hstep, norm_mul, norm_pow, hfrac, one_div, inv_pow, sq_abs]
      calc ((n : ℝ) ^ 2)⁻¹ * ‖fourierCoeffOn h2pi_pos (fun x : ℝ ↦ deriv (deriv ψ) (x : ℂ)) n‖
          ≤ ((n : ℝ) ^ 2)⁻¹ * M := by gcongr
        _ = M * (1 / (n : ℝ) ^ 2) := by ring
  have hsum_if : Summable (fun n : ℤ ↦
      if n = 0 then ‖fourierCoeff hperR.lift 0‖ else M * (1 / (n : ℝ) ^ 2)) := by
    refine ((Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).mul_left M).congr_cofinite ?_
    filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with n hn
    simp [Set.mem_compl_iff, Set.mem_singleton_iff] at hn; simp [hn]
  exact Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hsum_if)

/-- Every holomorphic section of `L^{⊗ C}` (`C ≥ 1`) is a linear combination of the `C` Jacobi
theta basis sections `{thetaBasisSection C l τ}_{l=0}^{C-1}`. -/
theorem isThetaBundleSection_eq_sum_thetaBasisSection {C : ℕ+} {τ : UpperHalfPlane}
    {ψ : ℂ → ℂ} (hψ : IsThetaBundleSection C τ ψ) :
    ∃ c : Fin C → ℂ, ∀ z : ℂ, ψ z = ∑ l : Fin C, c l * thetaBasisSection C l τ z := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hperR : Function.Periodic (fun x : ℝ ↦ ψ (x : ℂ)) (2 * Real.pi) :=
    fun x ↦ by simpa [Complex.ofReal_add, Complex.ofReal_mul] using hψ.2.1 (x : ℂ)
  have hsum_d : Summable (fourierCoeff hperR.lift) :=
    summable_fourierCoeff_of_entire_periodic hψ.1 hψ.2.1
  let fC : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨hperR.lift, Continuous.quotient_lift (hψ.1.continuous.comp Complex.continuous_ofReal) _⟩
  let d : ℤ → ℂ := fun m ↦ (1 / (2 * Real.pi : ℂ)) *
    ∫ x in (0 : ℝ)..(2 * Real.pi), ψ (x : ℂ) * Complex.exp (-Complex.I * (m : ℂ) * (x : ℂ))
  have hd_eq : ∀ m : ℤ, fourierCoeff hperR.lift m = d m := fun m ↦ by
    rw [fourierCoeff_eq_intervalIntegral _ m 0, zero_add, Complex.real_smul]
    simp only [d, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1; refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [smul_eq_mul, fourier_two_pi_apply]
    change Complex.exp (Complex.I * ↑(-m) * ↑x) * ψ ↑x = ψ ↑x * Complex.exp (-Complex.I * ↑m * ↑x)
    rw [mul_comm]; congr 2; push_cast; ring
  have hd_rec : ∀ m : ℤ,
      d (m + (C : ℤ)) =
        Complex.exp (Real.pi * Complex.I * (τ : ℂ) * (2 * (m : ℂ) + (C : ℂ))) * d m := by
    intro m
    let h : ℂ → ℂ := fun w ↦ ψ w * Complex.exp (-Complex.I * (m : ℂ) * w)
    have hh_per : ∀ w : ℂ, h (w + 2 * Real.pi) = h w := fun w ↦ by
      dsimp only [h]; rw [hψ.2.1]; congr 1
      rw [show -Complex.I * (m : ℂ) * (w + 2 * Real.pi) =
        -Complex.I * (m : ℂ) * w + ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h 0
      ((2 * Real.pi : ℝ) + (2 * Real.pi * τ.im : ℝ) * Complex.I)
      (hψ.1.mul ((differentiable_id.const_mul _).cexp)).differentiableOn
    have hvert :
        (∫ y in (0 : ℝ)..(2 * Real.pi * τ.im), h ((2 * Real.pi : ℝ) + (y : ℂ) * Complex.I)) =
          ∫ y in (0 : ℝ)..(2 * Real.pi * τ.im), h ((0 : ℝ) + (y : ℂ) * Complex.I) :=
      intervalIntegral.integral_congr fun y _ ↦ by
        simpa [Complex.ofReal_mul, add_comm] using hh_per ((y : ℂ) * Complex.I)
    simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, zero_add] at hcauchy
    rw [hvert, add_sub_cancel_right] at hcauchy
    have hbot_top : (∫ x in (0 : ℝ)..(2 * Real.pi), h (x : ℂ)) =
        ∫ x in (0 : ℝ)..(2 * Real.pi), h ((x : ℂ) + (2 * Real.pi * τ.im : ℂ) * Complex.I) := by
      simpa using sub_eq_zero.mp hcauchy
    let g : ℝ → ℂ := fun x ↦ h ((x : ℂ) + (2 * Real.pi * τ.im : ℂ) * Complex.I)
    have hg_per : Function.Periodic g (2 * Real.pi) := fun x ↦ by
      simpa [g, Complex.ofReal_add, Complex.ofReal_mul, add_assoc, add_comm, add_left_comm] using
        hh_per ((x : ℂ) + (2 * Real.pi * τ.im : ℂ) * Complex.I)
    have hshift : (∫ x in (0 : ℝ)..(2 * Real.pi), g x) =
        ∫ x in (0 : ℝ)..(2 * Real.pi), g (x + 2 * Real.pi * τ.re) := by
      rw [intervalIntegral.integral_comp_add_right g (2 * Real.pi * τ.re),
        add_comm (2 * Real.pi) (2 * Real.pi * τ.re)]
      simpa using hg_per.intervalIntegral_add_eq 0 (2 * Real.pi * τ.re)
    have htop_eval : (∫ x in (0 : ℝ)..(2 * Real.pi), g x) =
        Complex.exp (-Real.pi * Complex.I * (τ : ℂ) * (C : ℂ) -
            2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ)) *
          ∫ x in (0 : ℝ)..(2 * Real.pi),
            ψ (x : ℂ) * Complex.exp (-Complex.I * ((m + (C : ℤ) : ℤ) : ℂ) * (x : ℂ)) := by
      rw [hshift, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp only [g, h]
      rw [show ((x + 2 * Real.pi * τ.re : ℝ) : ℂ) + (2 * Real.pi * τ.im : ℂ) * Complex.I =
        (x : ℂ) + 2 * Real.pi * (τ : ℂ) by
          apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, Complex.mul_re,
            Complex.mul_im],
        hψ.2.2 (x : ℂ),
        show Complex.exp (-Real.pi * Complex.I * (τ : ℂ) * (C : ℂ) -
            Complex.I * (C : ℂ) * (x : ℂ)) * ψ (x : ℂ) *
            Complex.exp (-Complex.I * (m : ℂ) * ((x : ℂ) + 2 * Real.pi * (τ : ℂ))) =
          ψ (x : ℂ) * (Complex.exp (-Real.pi * Complex.I * (τ : ℂ) * (C : ℂ) -
            Complex.I * (C : ℂ) * (x : ℂ)) *
            Complex.exp (-Complex.I * (m : ℂ) * ((x : ℂ) + 2 * Real.pi * (τ : ℂ)))) by ring,
        mul_left_comm _ (ψ (x : ℂ)), ← Complex.exp_add, ← Complex.exp_add]
      congr 2; push_cast; ring
    have h2piC : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
    have hd_rel : d m = Complex.exp (-Real.pi * Complex.I * (τ : ℂ) * (C : ℂ) -
        2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ)) * d (m + (C : ℤ)) := by
      apply mul_left_cancel₀ h2piC
      have hbot_eq : ∫ x in (0 : ℝ)..(2 * Real.pi), h (x : ℂ) = 2 * Real.pi * d m := by
        dsimp only [d, h]; field_simp [h2piC]
      have htop_eq : ∫ x in (0 : ℝ)..(2 * Real.pi), g x =
          Complex.exp (-Real.pi * Complex.I * (τ : ℂ) * (C : ℂ) -
            2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ)) * (2 * Real.pi * d (m + (C : ℤ))) := by
        rw [htop_eval]; dsimp only [d]; field_simp [h2piC]
      calc 2 * Real.pi * d m = ∫ x in (0 : ℝ)..(2 * Real.pi), h (x : ℂ) := hbot_eq.symm
        _ = ∫ x in (0 : ℝ)..(2 * Real.pi), g x := hbot_top
        _ = Complex.exp (-Real.pi * Complex.I * (τ : ℂ) * (C : ℂ) -
            2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ)) * (2 * Real.pi * d (m + (C : ℤ))) :=
          htop_eq
        _ = 2 * Real.pi * (Complex.exp (-Real.pi * Complex.I * (τ : ℂ) * (C : ℂ) -
            2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ)) * d (m + (C : ℤ))) := by ring
    apply mul_left_cancel₀ (Complex.exp_ne_zero
      (-Real.pi * Complex.I * (τ : ℂ) * (C : ℂ) - 2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ)))
    rw [← hd_rel, ← mul_assoc, ← Complex.exp_add, show
      (-Real.pi * Complex.I * (τ : ℂ) * (C : ℂ) - 2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ)) +
        Real.pi * Complex.I * (τ : ℂ) * (2 * (m : ℂ) + (C : ℂ)) = 0 by ring,
      Complex.exp_zero, one_mul]
  have hd_formula : ∀ (l : Fin C) (n : ℤ),
      d ((C : ℤ) * n + (l : ℤ)) =
        d (l : ℤ) * Complex.exp (-Real.pi * Complex.I * (τ : ℂ) * (l : ℂ) ^ 2 / (C : ℂ)) *
          Complex.exp
            (Complex.I * Real.pi * (τ : ℂ) * (((C : ℤ) * n + (l : ℤ) : ℤ) : ℂ) ^ 2 / (C : ℂ)) := by
    intro l n
    have hC : (C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr C.ne_zero
    have hrearr (a b c e : ℂ) : e * (a * b * c) = a * b * (e * c) := by ring
    induction n using Int.induction_on with
    | zero =>
      simp only [mul_zero, zero_add]
      rw [mul_assoc, ← Complex.exp_add, show -Real.pi * Complex.I * (τ : ℂ) * (l : ℂ) ^ 2 /
        (C : ℂ) + Complex.I * Real.pi * (τ : ℂ) * ((l : ℤ) : ℂ) ^ 2 / (C : ℂ) = 0 by
          push_cast; ring, Complex.exp_zero, mul_one]
    | succ k ih =>
      rw [show (C : ℤ) * ((k : ℤ) + 1) + (l : ℤ) = ((C : ℤ) * k + (l : ℤ)) + (C : ℤ) by ring,
        hd_rec, ih, hrearr, ← Complex.exp_add]
      congr 2; push_cast; field_simp [hC]; ring
    | pred k ih =>
      have harg : ((C : ℤ) * (-k - 1) + (l : ℤ)) + (C : ℤ) = (C : ℤ) * (-k) + (l : ℤ) := by ring
      apply mul_left_cancel₀ (Complex.exp_ne_zero
        (Real.pi * Complex.I * (τ : ℂ) * (2 * (((C : ℤ) * (-k - 1) + (l : ℤ) : ℤ) : ℂ) + (C : ℂ))))
      rw [← hd_rec, harg, ih, hrearr, ← Complex.exp_add]
      congr 2; push_cast; field_simp [hC]; ring
  let c : Fin C → ℂ := fun l ↦
    d (l : ℤ) * Complex.exp (-Real.pi * Complex.I * (τ : ℂ) * (l : ℂ) ^ 2 / (C : ℂ))
  let Φ : ℂ → ℂ := fun z ↦ ∑ l : Fin C, c l * thetaBasisSection C l τ z
  refine ⟨c, fun z ↦ ?_⟩
  have hreal_eq : ∀ x : ℝ, Φ (x : ℂ) = ψ (x : ℂ) := fun x ↦ by
    let g : ℤ × Fin C → ℂ := fun p ↦ d ((C : ℤ) * p.1 + (p.2 : ℤ)) *
      Complex.exp (Complex.I * (((C : ℤ) * p.1 + (p.2 : ℤ) : ℤ) : ℂ) * (x : ℂ))
    have hprod_hasSum := hasSum_split_fin g fun l : Fin C ↦
      ((thetaBasisSection_hasSum_term C l τ (x : ℂ)).mul_left (c l)).congr_fun fun n ↦ by
        dsimp only [g, thetaTerm]; rw [hd_formula l n, mul_assoc, ← Complex.exp_add]
    have hm_hasSum : HasSum (fun m : ℤ ↦ d m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)))
        (Φ (x : ℂ)) := by rw [← (intSplitEquiv C).hasSum_iff]; exact hprod_hasSum
    have hm_psi : HasSum (fun m : ℤ ↦ d m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)))
        (ψ (x : ℂ)) := by
      refine (has_pointwise_sum_fourier_series_of_summable (f := fC) hsum_d
        (x : AddCircle (2 * Real.pi))).congr_fun fun m ↦ ?_
      change d m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) =
        fourierCoeff hperR.lift m • fourier (T := 2 * Real.pi) m (x : AddCircle (2 * Real.pi))
      rw [hd_eq m, smul_eq_mul, fourier_two_pi_apply]
    exact hm_hasSum.unique hm_psi
  have hΦ_an : AnalyticOnNhd ℂ Φ Set.univ :=
    (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
      (Differentiable.fun_sum fun (l : Fin C) _ ↦
        (differentiable_thetaBasisSection C l τ).const_mul (c l)).differentiableOn
  have hψ_an : AnalyticOnNhd ℂ ψ Set.univ :=
    (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr hψ.1.differentiableOn
  have htend : Filter.Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ))
      Filter.atTop (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto 0).comp ?_)
      (Filter.Eventually.of_forall fun n ↦ by simp [Nat.cast_add_one_ne_zero])
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
  have hfreq : ∃ᶠ w : ℂ in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ, Φ w = ψ w :=
    htend.frequently
      (Filter.Eventually.of_forall (f := Filter.atTop) fun n : ℕ ↦
        hreal_eq (1 / ((n : ℝ) + 1))).frequently
  exact (hΦ_an.eqOn_of_preconnected_of_frequently_eq hψ_an isPreconnected_univ
    (Set.mem_univ 0) hfreq (Set.mem_univ z)).symm

/-- Linear independence of `{thetaBasisSection C l τ}_{l=0}^{C-1}`. -/
theorem thetaBasisSection_linearIndependent (C : ℕ+) (τ : UpperHalfPlane) :
    LinearIndependent ℂ (fun l : Fin C ↦ thetaBasisSection C l τ) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [linearIndependent_iff']
  intro s c hs l hl
  let cfull : Fin C → ℂ := fun i ↦ if i ∈ s then c i else 0
  have hzero' : ∀ x : ℝ, (∑ i : Fin C, cfull i * thetaBasisSection C i τ (x : ℂ)) = 0 := fun x ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi ↦ by simp [cfull, hi])]
    have hfun := congr_fun hs (x : ℂ)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hfun
    rw [← hfun]; exact Finset.sum_congr rfl fun i hi ↦ by simp [cfull, hi]
  let coeff : ℤ → ℂ := fun m ↦ cfull ((intSplitEquiv C).symm m).2 *
    Complex.exp (Complex.I * Real.pi * (τ : ℂ) * (m : ℂ) ^ 2 / (C : ℂ))
  have hcoeff_norm_sum : Summable (fun m : ℤ ↦ ‖coeff m‖) := by
    let M : ℝ := ∑ i : Fin C, ‖cfull i‖
    have hle : ∀ m : ℤ,
        ‖coeff m‖ ≤ M * Real.exp (-Real.pi * τ.im / (C : ℝ) * (m : ℝ) ^ 2) := fun m ↦ by
      dsimp only [coeff]; rw [norm_mul, Complex.norm_exp]
      have hc_le : ‖cfull ((intSplitEquiv C).symm m).2‖ ≤ M :=
        Finset.single_le_sum (fun i _ ↦ norm_nonneg (cfull i)) (Finset.mem_univ _)
      have hre : (Complex.I * Real.pi * (τ : ℂ) * (m : ℂ) ^ 2 / (C : ℂ)).re =
          -Real.pi * τ.im / (C : ℝ) * (m : ℝ) ^ 2 := by
        have hm2 := intCast_sq_re_im m
        rw [show Complex.I * Real.pi * (τ : ℂ) * (m : ℂ) ^ 2 / (C : ℂ) =
          Complex.I * Real.pi * (τ : ℂ) * (m : ℂ) ^ 2 * (((C : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; ring]
        simp [Complex.mul_re, hm2.1, hm2.2]; ring
      rw [hre]; exact mul_le_mul_of_nonneg_right hc_le (Real.exp_nonneg _)
    have hgauss : Summable (fun m : ℤ ↦ Real.exp (-Real.pi * τ.im / (C : ℝ) * (m : ℝ) ^ 2)) := by
      simpa [neg_div, neg_mul] using summable_exp_neg_sq
        (div_pos (mul_pos Real.pi_pos τ.im_pos) (Nat.cast_pos.mpr C.pos)) 0
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle (hgauss.mul_left M)
  have hsum_eq : ∀ x : AddCircle (2 * Real.pi),
      (∑' m : ℤ, fourier (T := 2 * Real.pi) m x • coeff m) = 0 := fun x ↦ by
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
    let g : ℤ × Fin C → ℂ := fun p ↦
      fourier (T := 2 * Real.pi) ((C : ℤ) * p.1 + (p.2 : ℤ)) (r : AddCircle (2 * Real.pi)) •
        coeff ((C : ℤ) * p.1 + (p.2 : ℤ))
    have hprod_hasSum := hasSum_split_fin g fun i : Fin C ↦
      ((thetaBasisSection_hasSum_term C i τ (r : ℂ)).mul_left (cfull i)).congr_fun fun n ↦ by
        dsimp only [g, coeff, thetaTerm]
        have hsymm : (intSplitEquiv C).symm ((C : ℤ) * n + (i : ℤ)) = (n, i) :=
          (intSplitEquiv C).symm_apply_apply (n, i)
        rw [hsymm, smul_eq_mul, fourier_two_pi_apply, Complex.exp_add]; ring
    rw [hzero' r] at hprod_hasSum
    exact ((intSplitEquiv C).hasSum_iff (f := fun m : ℤ ↦
      fourier (T := 2 * Real.pi) m (r : AddCircle (2 * Real.pi)) • coeff m)).mp
        hprod_hasSum |>.tsum_eq
  have hfc := congr_arg (fun f : AddCircle (2 * Real.pi) → ℂ ↦ fourierCoeff f (l : ℤ))
    (funext hsum_eq)
  rw [fourierCoeff_tsum_fourier_smul hcoeff_norm_sum, fourierCoeff_const, Pi.single_zero,
    Pi.zero_apply] at hfc
  have hpair : (intSplitEquiv C).symm (l : ℤ) = (0, l) :=
    (Equiv.symm_apply_eq _).mpr (by simp [intSplitEquiv])
  dsimp only [coeff] at hfc; rw [hpair] at hfc
  simpa [cfull, hl] using (mul_eq_zero.mp hfc).resolve_right (Complex.exp_ne_zero _)

/-- Uniqueness of the theta-basis expansion of any holomorphic section of `L^{⊗ C}`. -/
theorem existsUnique_coeffs_isThetaBundleSection {C : ℕ+} {τ : UpperHalfPlane} {ψ : ℂ → ℂ}
    (hψ : IsThetaBundleSection C τ ψ) :
    ∃! c : Fin C → ℂ, ∀ z : ℂ, ψ z = ∑ l : Fin C, c l * thetaBasisSection C l τ z := by
  obtain ⟨c, hc⟩ := isThetaBundleSection_eq_sum_thetaBasisSection hψ
  refine ⟨c, hc, fun c' hc' ↦ ?_⟩
  have hdiff : (∑ l : Fin C, (c' l - c l) • thetaBasisSection C l τ) = 0 := by
    ext z; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib, ← hc z, ← hc' z, sub_self]
  have hlin := (linearIndependent_iff.mp (thetaBasisSection_linearIndependent C τ))
    (Finsupp.equivFunOnFinite.symm (fun l ↦ c' l - c l)) (by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using hdiff)
  ext l; exact sub_eq_zero.mp (by simpa using congr_arg (fun f : Fin C →₀ ℂ ↦ f l) hlin)

/-- Submodule `H⁰(BZ², L^{⊗ C}) ⊆ (ℂ → ℂ)` spanned by holomorphic sections of `L^{⊗ C}`. -/
def thetaSectionSubspace (C : ℕ+) (τ : UpperHalfPlane) : Submodule ℂ (ℂ → ℂ) :=
  Submodule.span ℂ (Set.range (fun l : Fin C ↦ thetaBasisSection C l τ))

@[simp]
theorem mem_thetaSectionSubspace_iff {C : ℕ+} {τ : UpperHalfPlane} {ψ : ℂ → ℂ} :
    ψ ∈ thetaSectionSubspace C τ ↔ IsThetaBundleSection C τ ψ := by
  rw [thetaSectionSubspace, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    rw [show (∑ i : Fin C, c i • thetaBasisSection C i τ) =
      fun z ↦ ∑ i : Fin C, c i * thetaBasisSection C i τ z by
        ext z; simp [Finset.sum_apply, smul_eq_mul]]
    refine ⟨Differentiable.fun_sum fun i _ ↦
        (differentiable_thetaBasisSection C i τ).const_mul (c i), fun z ↦ ?_, fun z ↦ ?_⟩
    · simp_rw [(thetaBasisSection_isThetaBundleSection C _ τ).2.1 z]
    · simp_rw [(thetaBasisSection_isThetaBundleSection C _ τ).2.2 z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
  · intro hψ; obtain ⟨c, hc⟩ := isThetaBundleSection_eq_sum_thetaBasisSection hψ
    exact ⟨c, funext fun z ↦ by simp [Finset.sum_apply, smul_eq_mul, hc z]⟩

/-- Dimension formula `dim_ℂ H⁰(BZ², L^{⊗ C}) = C` (`main.tex:744`). -/
theorem finrank_thetaSectionSubspace (C : ℕ+) (τ : UpperHalfPlane) :
    Module.finrank ℂ (thetaSectionSubspace C τ) = C := by
  rw [thetaSectionSubspace, finrank_span_eq_card (thetaBasisSection_linearIndependent C τ),
    Fintype.card_fin]

/-- Flat-twisted holomorphic sections of `L^{⊗ C} ⊗ L_{(α, β)}` with unitary holonomy `(α, β)`. -/
def IsTwistedThetaBundleSection (C : ℕ+) (τ : UpperHalfPlane) (α β : ℝ) (ψ : ℂ → ℂ) : Prop :=
  Differentiable ℂ ψ ∧
    (∀ z : ℂ, ψ (z + 2 * Real.pi) = Complex.exp (Complex.I * (α : ℂ)) * ψ z) ∧
    (∀ z : ℂ, ψ (z + 2 * Real.pi * (τ : ℂ)) = Complex.exp (Complex.I * (β : ℂ)) *
      Complex.exp (-Real.pi * Complex.I * (τ : ℂ) * (C : ℂ) - Complex.I * (C : ℂ) * z) * ψ z)

theorem isTwistedThetaBundleSection_iff (C : ℕ+) (τ : UpperHalfPlane) (α β : ℝ) (ψ : ℂ → ℂ) :
    IsTwistedThetaBundleSection C τ α β ψ ↔
      Differentiable ℂ ψ ∧
        (∀ z : ℂ, ψ (z + 2 * Real.pi) = Complex.exp (Complex.I * (α : ℂ)) * ψ z) ∧
        (∀ z : ℂ, ψ (z + 2 * Real.pi * (τ : ℂ)) = Complex.exp (Complex.I * (β : ℂ)) *
          Complex.exp (-Real.pi * Complex.I * (τ : ℂ) * (C : ℂ) -
            Complex.I * (C : ℂ) * z) * ψ z) := by rw [IsTwistedThetaBundleSection]

/-- Every flat-twisted holomorphic section reduces to a canonical `L^{⊗ C}` section via phase
twisting and translation on the torus. -/
theorem isTwistedThetaBundleSection_reduction {C : ℕ+} {τ : UpperHalfPlane} {α β : ℝ}
    {ψ : ℂ → ℂ} (hψ : IsTwistedThetaBundleSection C τ α β ψ) :
    let γ : ℝ := -α / (2 * Real.pi)
    let w₀ : ℂ := ((β : ℂ) - (α : ℂ) * (τ : ℂ)) / (C : ℂ)
    IsThetaBundleSection C τ (fun z ↦ Complex.exp (Complex.I * (γ : ℂ) * z) * ψ (z + w₀)) := by
  intro γ w₀
  have hC : (C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr C.ne_zero
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
  refine ⟨((differentiable_id.const_mul _).cexp).mul
    (hψ.1.comp (differentiable_id.add_const w₀)), fun z ↦ ?_, fun z ↦ ?_⟩
  · dsimp only
    rw [show (z + 2 * Real.pi) + w₀ = (z + w₀) + 2 * Real.pi by ring, hψ.2.1,
      mul_left_comm, ← mul_assoc, ← Complex.exp_add]
    congr 2; dsimp only [γ]; push_cast; field_simp [h2pi]; ring
  · dsimp only
    rw [show (z + 2 * Real.pi * (τ : ℂ)) + w₀ = (z + w₀) + 2 * Real.pi * (τ : ℂ) by ring, hψ.2.2,
      show Complex.exp (Complex.I * (γ : ℂ) * (z + 2 * Real.pi * (τ : ℂ))) *
        (Complex.exp (Complex.I * (β : ℂ)) *
          Complex.exp (-Real.pi * Complex.I * (τ : ℂ) * (C : ℂ) -
            Complex.I * (C : ℂ) * (z + w₀)) * ψ (z + w₀)) =
        (Complex.exp (Complex.I * (γ : ℂ) * (z + 2 * Real.pi * (τ : ℂ))) *
          Complex.exp (Complex.I * (β : ℂ)) *
          Complex.exp (-Real.pi * Complex.I * (τ : ℂ) * (C : ℂ) -
            Complex.I * (C : ℂ) * (z + w₀))) * ψ (z + w₀) by ring,
      ← Complex.exp_add, ← Complex.exp_add]
    have hmul : Complex.exp (Complex.I * (γ : ℂ) * (z + 2 * Real.pi * (τ : ℂ)) +
        Complex.I * (β : ℂ) + (-Real.pi * Complex.I * (τ : ℂ) * (C : ℂ) -
          Complex.I * (C : ℂ) * (z + w₀))) =
        Complex.exp (-Real.pi * Complex.I * (τ : ℂ) * (C : ℂ) - Complex.I * (C : ℂ) * z +
          Complex.I * (γ : ℂ) * z) := by
      congr 1; dsimp only [γ, w₀]; push_cast; field_simp [hC, h2pi]; ring
    rw [hmul, Complex.exp_add, mul_assoc]

/-- Redundancy of the expansion matrix `A : Fin n → Fin C → ℂ` for `n > C` (`main.tex:757`). -/
theorem matrix_rows_linearDependent_of_gt {n : ℕ} {C : ℕ+} (hn : (C : ℕ) < n)
    (A : Fin n → Fin C → ℂ) : ¬ LinearIndependent ℂ A := by
  intro hlin; have hle := hlin.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fin_fun] at hle; omega

end

end Papers.arxiv_2107_09039
