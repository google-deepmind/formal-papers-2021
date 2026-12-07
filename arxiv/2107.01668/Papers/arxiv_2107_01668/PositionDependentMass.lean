module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rahul Ghosh,
"Position-dependent mass Dirac equation and local Fermi velocity",
arXiv:2107.01668 (v2), https://arxiv.org/abs/2107.01668,
DOI: https://doi.org/10.1088/1751-8121/ac3ce0.
Original paper copyright (c) 2021 Rahul Ghosh, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2107_01668.DiracHamiltonian

/-!
# Position-Dependent Mass (PDM) Kinetic Operator and Fermi Velocity Correspondence

This module formalizes Section 4 (and the ambiguity-parameter schemes introduced in Section 2,
line 103) of Rahul Ghosh, *Position-dependent mass Dirac equation and local Fermi velocity*
(`arXiv:2107.01668v2`, `main.tex`, lines 103–106 and 172–211):

1. Von Roos ambiguity-parameter triples $(\eta, \beta, \gamma)$ subject to the balance constraint
   $\eta + \beta + \gamma = -1$ (Eq. (4.2)), together with the BenDaniel–Duke, Bastard,
   Zhu–Kroemer, Li–Kuhn redistributed, and Mustafa–Mazharimousavi ordering schemes.
2. The Hermitian von Roos PDM kinetic energy operator (Eq. (4.1)), its formal self-adjointness
   on compact intervals, and a compiled discrepancy/repair pair documenting the printed double
   $-\hbar^2$ factor in Eq. (4.1) when $p = -i\hbar \partial_x$ versus $p = \partial_x$.
3. Exact equivalence between the rescaled von Roos PDM Hamiltonian ($\mu(x) = \mu_0 M(x)$) and
   the effective-mass Schrödinger operator $-\partial_x (M(x)^{-1} \partial_x) + V_{\mathrm{eff}}$
   (Eqs. (4.3)–(4.4), ``, ``), including the BenDaniel–Duke identity
   $V_{\mathrm{eff}}(x) = \mathcal{V}(x)$.
4. The $M(x) = g(x)^{-2}$ operator identity (Eq. (4.5)), documenting both the ordering shift
   $\frac{1}{4}(g')^2 + \frac{1}{2} g g''$ omitted in unshifted Eq. (4.5) and its exact cancellation
   under Mustafa–Mazharimousavi ordering.
5. The inverse-square mass-velocity constraint $M_\pm(x) = 1 / v_f(x)^2$ (Eq. (4.6)), proved both
   as an operator equivalence with Eqs. (3.8)–(3.9) and as a uniqueness theorem.
-/

public section

namespace Papers.arxiv_2107_01668

noncomputable section

open Complex MeasureTheory

/-! ### Ambiguity Parameters and Canonical PDM Ordering Schemes -/

/-- Three-parameter von Roos ordering triple $(\eta, \beta, \gamma)$ for position-dependent mass
kinetic operators (`main.tex`, Section 2 line 103 and Section 4 line 182). -/
structure VonRoosParams where
  /-- Outer exponent $\eta$ (denoted $\alpha$ in Section 2, line 103). -/
  eta : ℝ
  /-- Middle exponent $\beta$. -/
  beta : ℝ
  /-- Complementary outer exponent $\gamma$. -/
  gamma : ℝ

/-- Von Roos ambiguity-parameter balance condition $\eta + \beta + \gamma = -1$
(`main.tex`, Eq. (4.2), line 185). -/
def VonRoosParams.IsBalanced (p : VonRoosParams) : Prop :=
  p.eta + p.beta + p.gamma = -1

@[simp]
theorem VonRoosParams.isBalanced_iff (p : VonRoosParams) :
    p.IsBalanced ↔ p.eta + p.beta + p.gamma = -1 := by
  rfl

/-- BenDaniel–Duke ordering parameters $(\eta = 0, \beta = -1, \gamma = 0)$
(`main.tex`, line 103). -/
def benDanielDukeParams : VonRoosParams :=
  ⟨0, -1, 0⟩

/-- Bastard ordering parameters $(\eta = -1, \beta = 0, \gamma = 0)$ (`main.tex`, line 103). -/
def bastardParams : VonRoosParams :=
  ⟨-1, 0, 0⟩

/-- Zhu–Kroemer ordering parameters $(\eta = -1/2, \beta = 0, \gamma = -1/2)$
(`main.tex`, line 103). -/
def zhuKroemerParams : VonRoosParams :=
  ⟨-1 / 2, 0, -1 / 2⟩

/-- Li–Kuhn redistributed ordering parameters $(\eta = 0, \beta = -1/2, \gamma = -1/2)$
(`main.tex`, line 103). -/
def liKuhnParams : VonRoosParams :=
  ⟨0, -1 / 2, -1 / 2⟩

/-- Mustafa–Mazharimousavi ordering parameters $(\eta = -1/4, \beta = -1/2, \gamma = -1/4)$. -/
def mustafaMazharimousaviParams : VonRoosParams :=
  ⟨-1 / 4, -1 / 2, -1 / 4⟩

/-- Verification that all five canonical PDM ordering schemes satisfy Eq. (4.2)
($\eta + \beta + \gamma = -1$). -/
theorem canonicalVonRoosParams_balanced :
    benDanielDukeParams.IsBalanced ∧
      bastardParams.IsBalanced ∧
      zhuKroemerParams.IsBalanced ∧
      liKuhnParams.IsBalanced ∧
      mustafaMazharimousaviParams.IsBalanced := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [VonRoosParams.IsBalanced, benDanielDukeParams]
  · simp [VonRoosParams.IsBalanced, bastardParams]
  · simp only [VonRoosParams.isBalanced_iff, zhuKroemerParams]; norm_num
  · simp only [VonRoosParams.isBalanced_iff, liKuhnParams]; norm_num
  · simp only [VonRoosParams.isBalanced_iff, mustafaMazharimousaviParams]; norm_num

/-! ### Von Roos Kinetic Energy Operator and Formal Self-Adjointness (Eq. (4.1)) -/

/-- Single real derivative chain
$\mu(x)^a \frac{d}{dx}(\mu(x)^b \frac{d}{dx}(\mu(x)^c \phi(x)))$. -/
def vonRoosDerivChain (a b c : ℝ) (μ : ℝ → ℝ) (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((μ x ^ a : ℝ) : ℂ) *
    deriv (fun y => ((μ y ^ b : ℝ) : ℂ) * deriv (fun z => ((μ z ^ c : ℝ) : ℂ) * φ z) y) x

/-- Standard Hermitian von Roos kinetic energy operator
$\hat{T} = \frac{1}{4}(\mu^\eta p \mu^\beta p \mu^\gamma + \mu^\gamma p \mu^\beta p \mu^\eta)$
with quantum momentum $p = -i\hbar \partial_x$, which equals
$-\frac{\hbar^2}{4}(\mu^\eta \partial_x \mu^\beta \partial_x \mu^\gamma +
\mu^\gamma \partial_x \mu^\beta \partial_x \mu^\eta)$ (`main.tex`, Eq. (4.1), line 180). -/
def vonRoosKineticOp (hbar : ℝ) (p : VonRoosParams) (μ : ℝ → ℝ) (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  (1 / 4 : ℂ) *
    (((μ x ^ p.eta : ℝ) : ℂ) *
        momentumScalarOp hbar (fun y =>
          ((μ y ^ p.beta : ℝ) : ℂ) *
            momentumScalarOp hbar (fun z => ((μ z ^ p.gamma : ℝ) : ℂ) * φ z) y) x +
      ((μ x ^ p.gamma : ℝ) : ℂ) *
        momentumScalarOp hbar (fun y =>
          ((μ y ^ p.beta : ℝ) : ℂ) *
            momentumScalarOp hbar (fun z => ((μ z ^ p.eta : ℝ) : ℂ) * φ z) y) x)

/-- Literally printed expression $-\frac{\hbar^2}{4}(\mu^\eta p \mu^\beta p \mu^\gamma +
\mu^\gamma p \mu^\beta p \mu^\eta)$ in `main.tex`, Eq. (4.1), evaluated with
$p = -i\hbar \partial_x$. -/
def vonRoosLiteralPrintedMomentumOp (hbar : ℝ) (p : VonRoosParams) (μ : ℝ → ℝ)
    (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((hbar ^ 2 : ℝ) : ℂ) * vonRoosKineticOp hbar p μ φ x

/-- Equivalence between `vonRoosKineticOp` (with $p = -i\hbar \partial_x$) and
$-\frac{\hbar^2}{4}(\mu^\eta \partial_x \mu^\beta \partial_x \mu^\gamma +
\mu^\gamma \partial_x \mu^\beta \partial_x \mu^\eta)$ (where $p$ in Eq. (4.1) denotes
$\partial_x$). -/
theorem vonRoosKineticOp_eq_neg_hbar_sq_deriv (hbar : ℝ) (p : VonRoosParams)
    (μ : ℝ → ℝ) (φ : ℝ → ℂ) (x : ℝ) :
    vonRoosKineticOp hbar p μ φ x =
      -(((hbar ^ 2 / 4 : ℝ) : ℂ)) *
        (vonRoosDerivChain p.eta p.beta p.gamma μ φ x +
          vonRoosDerivChain p.gamma p.beta p.eta μ φ x) := by
  have hchain : ∀ a b c : ℝ,
      ((μ x ^ a : ℝ) : ℂ) *
          momentumScalarOp hbar (fun y =>
            ((μ y ^ b : ℝ) : ℂ) *
              momentumScalarOp hbar (fun z => ((μ z ^ c : ℝ) : ℂ) * φ z) y) x =
        -((hbar : ℂ) ^ 2) * vonRoosDerivChain a b c μ φ x := by
    intro a b c
    simp only [momentumScalarOp_apply, vonRoosDerivChain]
    have hpull : (fun y => ((μ y ^ b : ℝ) : ℂ) *
          (-(Complex.I * (hbar : ℂ)) * deriv (fun z => ((μ z ^ c : ℝ) : ℂ) * φ z) y)) =
        fun y => -(Complex.I * (hbar : ℂ)) *
          (((μ y ^ b : ℝ) : ℂ) * deriv (fun z => ((μ z ^ c : ℝ) : ℂ) * φ z) y) := by
      ext y; ring
    rw [hpull, deriv_const_mul_field']
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [vonRoosKineticOp, hchain p.eta p.beta p.gamma, hchain p.gamma p.beta p.eta]
  push_cast
  ring

/-- Compiled discrepancy witness for Eq. (4.1): if $p = -i\hbar \partial_x$ is substituted into
printed $-\frac{\hbar^2}{4}(\mu^\eta p \mu^\beta p \mu^\gamma + \dots)$ with $\hbar = 1$, $\mu = 1$,
and $\phi(x) = \sin x$, the extra $-\hbar^2$ factor yields $-\frac{1}{2}\sin x$ instead of the
positive kinetic energy $+\frac{1}{2}\sin x$ at $x = \pi / 2$. -/
theorem vonRoos_printed_double_hbar_discrepancy :
    vonRoosLiteralPrintedMomentumOp 1 benDanielDukeParams (fun _ => 1)
        (fun x => (Real.sin x : ℂ)) (Real.pi / 2) ≠
      vonRoosKineticOp 1 benDanielDukeParams (fun _ => 1)
        (fun x => (Real.sin x : ℂ)) (Real.pi / 2) := by
  have hsin1 : deriv (fun z : ℝ => (Real.sin z : ℂ)) = fun z => (Real.cos z : ℂ) := by
    ext z
    have hd : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) (Real.cos z : ℂ) z :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z (Real.hasDerivAt_sin z)
    exact hd.deriv
  have hcos1 : deriv (fun z : ℝ => (Real.cos z : ℂ)) (Real.pi / 2) = -(1 : ℂ) := by
    have hd : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ))
        (((-Real.sin (Real.pi / 2) : ℝ) : ℂ)) (Real.pi / 2) :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (Real.pi / 2)
        (Real.hasDerivAt_cos (Real.pi / 2))
    rw [hd.deriv, Real.sin_pi_div_two]
    simp
  have hval : vonRoosKineticOp 1 benDanielDukeParams (fun _ => 1)
      (fun x => (Real.sin x : ℂ)) (Real.pi / 2) = (1 / 2 : ℂ) := by
    rw [vonRoosKineticOp_eq_neg_hbar_sq_deriv]
    simp only [benDanielDukeParams, vonRoosDerivChain, Real.one_rpow, Complex.ofReal_one, one_mul]
    rw [hsin1, hcos1]
    norm_num
  rw [vonRoosLiteralPrintedMomentumOp, hval]
  norm_num

/-- Formal self-adjointness (Hermiticity) of `vonRoosKineticOp` on $[a, b]$ under compact/Dirichlet
endpoint conditions $f(a) = f'(a) = f(b) = f'(b) = 0$ (`main.tex`, line 187). -/
theorem vonRoosKineticOp_hermitian_on_interval (hbar a b : ℝ) (p : VonRoosParams)
    (μ : ℝ → ℝ) (f g : ℝ → ℂ)
    (hμ_pos : ∀ x, 0 < μ x) (hμ : ContDiff ℝ 2 μ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfa : f a = 0) (hfb : f b = 0) (hdf_a : deriv f a = 0) (hdf_b : deriv f b = 0) :
    ∫ x in a..b, starRingEnd ℂ (f x) * vonRoosKineticOp hbar p μ g x =
      ∫ x in a..b, starRingEnd ℂ (vonRoosKineticOp hbar p μ f x) * g x := by
  have hchain_ibp : ∀ α β γ : ℝ,
      ∫ x in a..b, starRingEnd ℂ (f x) * vonRoosDerivChain α β γ μ g x =
        ∫ x in a..b, starRingEnd ℂ (vonRoosDerivChain γ β α μ f x) * g x := by
    intro α β γ
    have hrpow_c2 : ∀ r : ℝ, ContDiff ℝ 2 (fun x => ((μ x ^ r : ℝ) : ℂ)) := fun r =>
      Complex.ofRealCLM.contDiff.comp (hμ.rpow_const_of_ne fun x => (hμ_pos x).ne')
    let Fα : ℝ → ℂ := fun x => ((μ x ^ α : ℝ) : ℂ) * f x
    let Gγ : ℝ → ℂ := fun x => ((μ x ^ γ : ℝ) : ℂ) * g x
    have hFα_c2 : ContDiff ℝ 2 Fα := (hrpow_c2 α).mul hf
    have hGγ_c2 : ContDiff ℝ 2 Gγ := (hrpow_c2 γ).mul hg
    let P : ℝ → ℂ := fun x => ((μ x ^ β : ℝ) : ℂ) * deriv Fα x
    let Q : ℝ → ℂ := fun x => ((μ x ^ β : ℝ) : ℂ) * deriv Gγ x
    have hP_c1 : ContDiff ℝ 1 P :=
      ((hrpow_c2 β).of_le (by decide)).mul (show ContDiff ℝ (1 + 1) Fα from hFα_c2).deriv'
    have hQ_c1 : ContDiff ℝ 1 Q :=
      ((hrpow_c2 β).of_le (by decide)).mul (show ContDiff ℝ (1 + 1) Gγ from hGγ_c2).deriv'
    have hFα_bdry : Fα a = 0 ∧ Fα b = 0 := by simp [Fα, hfa, hfb]
    have hdFα_bdry : deriv Fα a = 0 ∧ deriv Fα b = 0 := by
      have hd : ∀ x, f x = 0 → deriv f x = 0 → deriv Fα x = 0 := by
        intro x hfx hdfx
        have h1 := ((hrpow_c2 α).differentiable two_ne_zero x).hasDerivAt
        have h2 := (hf.differentiable two_ne_zero x).hasDerivAt
        have hprod : HasDerivAt Fα
            (deriv (fun z => ((μ z ^ α : ℝ) : ℂ)) x * f x +
              ((μ x ^ α : ℝ) : ℂ) * deriv f x) x := h1.mul h2
        rw [hprod.deriv, hfx, hdfx]
        simp
      exact ⟨hd a hfa hdf_a, hd b hfb hdf_b⟩
    have hP_bdry : P a = 0 ∧ P b = 0 := by simp [P, hdFα_bdry.1, hdFα_bdry.2]
    have hstarFα_d : ∀ x, HasDerivAt (fun z => starRingEnd ℂ (Fα z))
        (starRingEnd ℂ (deriv Fα x)) x := fun x =>
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
        (hFα_c2.differentiable two_ne_zero x).hasDerivAt
    have hQ_d : ∀ x, HasDerivAt Q (deriv Q x) x := fun x =>
      (hQ_c1.differentiable one_ne_zero x).hasDerivAt
    have hconjFα_int : IntervalIntegrable (fun x => starRingEnd ℂ (deriv Fα x)) volume a b :=
      (Complex.continuous_conj.comp
        (hFα_c2.of_le (by decide)).continuous_deriv_one).intervalIntegrable a b
    have hQ'_int : IntervalIntegrable (deriv Q) volume a b :=
      hQ_c1.continuous_deriv_one.intervalIntegrable a b
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ => hstarFα_d x) (fun x _ => hQ_d x) hconjFα_int hQ'_int
    simp only [hFα_bdry.1, hFα_bdry.2, map_zero, zero_mul, sub_self, zero_sub] at hibp1
    have hstarP_d : ∀ x, HasDerivAt (fun z => starRingEnd ℂ (P z))
        (starRingEnd ℂ (deriv P x)) x := fun x =>
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
        (hP_c1.differentiable one_ne_zero x).hasDerivAt
    have hGγ_d : ∀ x, HasDerivAt Gγ (deriv Gγ x) x := fun x =>
      (hGγ_c2.differentiable two_ne_zero x).hasDerivAt
    have hconjP_int : IntervalIntegrable (fun x => starRingEnd ℂ (deriv P x)) volume a b :=
      (Complex.continuous_conj.comp hP_c1.continuous_deriv_one).intervalIntegrable a b
    have hGγ'_int : IntervalIntegrable (deriv Gγ) volume a b :=
      (hGγ_c2.of_le (by decide)).continuous_deriv_one.intervalIntegrable a b
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ => hstarP_d x) (fun x _ => hGγ_d x) hconjP_int hGγ'_int
    simp only [hP_bdry.1, hP_bdry.2, map_zero, zero_mul, sub_self, zero_sub] at hibp2
    have hlhs_eq : (fun x => starRingEnd ℂ (f x) * vonRoosDerivChain α β γ μ g x) =
        fun x => starRingEnd ℂ (Fα x) * deriv Q x := by
      ext x
      simp only [vonRoosDerivChain, Fα, Q, Gγ, map_mul, Complex.conj_ofReal]
      ring
    have hmid_eq : (fun x => starRingEnd ℂ (deriv Fα x) * Q x) =
        fun x => starRingEnd ℂ (P x) * deriv Gγ x := by
      ext x
      simp only [P, Q, map_mul, Complex.conj_ofReal]
      ring
    have hrhs_eq : (fun x => starRingEnd ℂ (vonRoosDerivChain γ β α μ f x) * g x) =
        fun x => starRingEnd ℂ (deriv P x) * Gγ x := by
      ext x
      simp only [vonRoosDerivChain, P, Fα, Gγ, map_mul, Complex.conj_ofReal]
      ring
    rw [hlhs_eq, hibp1, hmid_eq, hibp2, hrhs_eq, neg_neg]
  let c1 : ℝ → ℂ := fun x => starRingEnd ℂ (f x) * vonRoosDerivChain p.eta p.beta p.gamma μ g x
  let c2 : ℝ → ℂ := fun x => starRingEnd ℂ (f x) * vonRoosDerivChain p.gamma p.beta p.eta μ g x
  let d1 : ℝ → ℂ := fun x => starRingEnd ℂ (vonRoosDerivChain p.eta p.beta p.gamma μ f x) * g x
  let d2 : ℝ → ℂ := fun x => starRingEnd ℂ (vonRoosDerivChain p.gamma p.beta p.eta μ f x) * g x
  have hchain_cont : ∀ α β γ : ℝ, ∀ h : ℝ → ℂ, ContDiff ℝ 2 h →
      Continuous (vonRoosDerivChain α β γ μ h) := by
    intro α β γ h hh
    have hr : ∀ r : ℝ, ContDiff ℝ 2 (fun x => ((μ x ^ r : ℝ) : ℂ)) := fun r =>
      Complex.ofRealCLM.contDiff.comp (hμ.rpow_const_of_ne fun x => (hμ_pos x).ne')
    have h1 : ContDiff ℝ 2 (fun z => ((μ z ^ γ : ℝ) : ℂ) * h z) := (hr γ).mul hh
    have h2 : ContDiff ℝ 1 (fun y => ((μ y ^ β : ℝ) : ℂ) *
        deriv (fun z => ((μ z ^ γ : ℝ) : ℂ) * h z) y) :=
      ((hr β).of_le (by decide)).mul (show ContDiff ℝ (1 + 1) _ from h1).deriv'
    exact (hr α).continuous.mul h2.continuous_deriv_one
  have hc1_int : IntervalIntegrable c1 volume a b :=
    ((Complex.continuous_conj.comp hf.continuous).mul
      (hchain_cont p.eta p.beta p.gamma g hg)).intervalIntegrable a b
  have hc2_int : IntervalIntegrable c2 volume a b :=
    ((Complex.continuous_conj.comp hf.continuous).mul
      (hchain_cont p.gamma p.beta p.eta g hg)).intervalIntegrable a b
  have hd1_int : IntervalIntegrable d1 volume a b :=
    ((Complex.continuous_conj.comp (hchain_cont p.eta p.beta p.gamma f hf)).mul
      hg.continuous).intervalIntegrable a b
  have hd2_int : IntervalIntegrable d2 volume a b :=
    ((Complex.continuous_conj.comp (hchain_cont p.gamma p.beta p.eta f hf)).mul
      hg.continuous).intervalIntegrable a b
  have hl : (fun x => starRingEnd ℂ (f x) * vonRoosKineticOp hbar p μ g x) =
      fun x => -(((hbar ^ 2 / 4 : ℝ) : ℂ)) * (c1 x + c2 x) := by
    ext x
    rw [vonRoosKineticOp_eq_neg_hbar_sq_deriv]
    simp only [c1, c2]
    ring
  have hr : (fun x => starRingEnd ℂ (vonRoosKineticOp hbar p μ f x) * g x) =
      fun x => -(((hbar ^ 2 / 4 : ℝ) : ℂ)) * (d1 x + d2 x) := by
    ext x
    rw [vonRoosKineticOp_eq_neg_hbar_sq_deriv]
    simp only [d1, d2, map_mul, map_neg, map_add, Complex.conj_ofReal]
    ring
  rw [hl, hr, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hc1_int hc2_int,
    intervalIntegral.integral_add hd1_int hd2_int]
  change -(((hbar ^ 2 / 4 : ℝ) : ℂ)) * ((∫ x in a..b, c1 x) + ∫ x in a..b, c2 x) =
    -(((hbar ^ 2 / 4 : ℝ) : ℂ)) * ((∫ x in a..b, d1 x) + ∫ x in a..b, d2 x)
  rw [hchain_ibp p.eta p.beta p.gamma, hchain_ibp p.gamma p.beta p.eta]
  ring

/-! ### Effective-Mass Schrödinger Equation and $V_{\mathrm{eff}}$ (Eqs. (4.3)–(4.4)) -/

/-- Dimensionless rescaled von Roos kinetic operator
$-\frac{1}{2}(M^\eta \partial_x M^\beta \partial_x M^\gamma +
M^\gamma \partial_x M^\beta \partial_x M^\eta)$ obtained from $\mu(x) = \mu_0 M(x)$ on
multiplying by $2\mu_0 / \hbar^2$ (`main.tex`, lines 189–191). -/
def vonRoosRescaledKineticOp (p : VonRoosParams) (M φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(1 / 2) *
    (M x ^ p.eta * deriv (fun y => M y ^ p.beta * deriv (fun z => M z ^ p.gamma * φ z) y) x +
      M x ^ p.gamma * deriv (fun y => M y ^ p.beta * deriv (fun z => M z ^ p.eta * φ z) y) x)

/-- Effective-mass Schrödinger Hamiltonian
$H \phi(x) = [-\frac{d}{dx}(\frac{1}{M(x)} \frac{d}{dx}) + V_{\mathrm{eff}}(x)] \phi(x)$
(`main.tex`, Eq. (4.3), ``). -/
def pdmSchrodingerOp (Veff M φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (fun z => 1 / M z * deriv φ z) x + Veff x * φ x

@[simp]
theorem pdmSchrodingerOp_apply (Veff M φ : ℝ → ℝ) (x : ℝ) :
    pdmSchrodingerOp Veff M φ x = -deriv (fun z => 1 / M z * deriv φ z) x + Veff x * φ x := by
  rfl

/-- Von Roos effective potential
$V_{\mathrm{eff}}(x) = \mathcal{V}(x) + \frac{1}{2}(\beta + 1) \frac{M''}{M^2} -
[\eta(\eta + \beta + 1) + \beta + 1] \frac{(M')^2}{M^3}$
(`main.tex`, Eq. (4.4), ``). -/
def vonRoosEffectivePotential (p : VonRoosParams) (V M : ℝ → ℝ) (x : ℝ) : ℝ :=
  V x + 1 / 2 * (p.beta + 1) * (deriv (deriv M) x / M x ^ 2) -
    (p.eta * (p.eta + p.beta + 1) + p.beta + 1) * (deriv M x ^ 2 / M x ^ 3)

@[simp]
theorem vonRoosEffectivePotential_apply (p : VonRoosParams) (V M : ℝ → ℝ) (x : ℝ) :
    vonRoosEffectivePotential p V M x =
      V x + 1 / 2 * (p.beta + 1) * (deriv (deriv M) x / M x ^ 2) -
        (p.eta * (p.eta + p.beta + 1) + p.beta + 1) * (deriv M x ^ 2 / M x ^ 3) := by
  rfl

private lemma rpow_chain_expansion (a b c : ℝ) (habc : a + b + c = -1) (M φ : ℝ → ℝ) (x : ℝ)
    (hM_pos : ∀ z, 0 < M z) (hM2 : ContDiff ℝ 2 M) (hφ2 : ContDiff ℝ 2 φ) :
    M x ^ a * deriv (fun y => M y ^ b * deriv (fun z => M z ^ c * φ z) y) x =
      1 / M x * deriv (deriv φ) x +
        (b + 2 * c) * (deriv M x / M x ^ 2) * deriv φ x +
        c * (deriv (deriv M) x / M x ^ 2) * φ x +
        c * (b + c - 1) * (deriv M x ^ 2 / M x ^ 3) * φ x := by
  have hM_d1 : Differentiable ℝ M := hM2.differentiable two_ne_zero
  have hM'_d1 : Differentiable ℝ (deriv M) := hM2.differentiable_deriv_two
  have hφ_d1 : Differentiable ℝ φ := hφ2.differentiable two_ne_zero
  have hφ'_d1 : Differentiable ℝ (deriv φ) := hφ2.differentiable_deriv_two
  have hrpow_deriv : ∀ (r z : ℝ), HasDerivAt (fun t => M t ^ r)
      (r * M z ^ (r - 1) * deriv M z) z := by
    intro r z
    exact (Real.hasDerivAt_rpow_const (Or.inl (hM_pos z).ne')).comp z (hM_d1 z).hasDerivAt
  have dinner : ∀ y, deriv (fun z => M z ^ c * φ z) y =
      c * M y ^ (c - 1) * deriv M y * φ y + M y ^ c * deriv φ y := by
    intro y
    exact ((hrpow_deriv c y).mul (hφ_d1 y).hasDerivAt).deriv
  have hmid_eq : (fun y => M y ^ b * deriv (fun z => M z ^ c * φ z) y) = fun y =>
      c * (M y ^ (b + c - 1) * (deriv M y * φ y)) + M y ^ (b + c) * deriv φ y := by
    ext y
    rw [dinner y]
    have hp1 : M y ^ b * M y ^ (c - 1) = M y ^ (b + c - 1) := by
      rw [← Real.rpow_add (hM_pos y)]
      ring_nf
    have hp2 : M y ^ b * M y ^ c = M y ^ (b + c) := (Real.rpow_add (hM_pos y) b c).symm
    calc
      M y ^ b * (c * M y ^ (c - 1) * deriv M y * φ y + M y ^ c * deriv φ y)
        = c * ((M y ^ b * M y ^ (c - 1)) * (deriv M y * φ y)) +
            (M y ^ b * M y ^ c) * deriv φ y := by ring
      _ = c * (M y ^ (b + c - 1) * (deriv M y * φ y)) + M y ^ (b + c) * deriv φ y := by
            rw [hp1, hp2]
  have hd_term1 : HasDerivAt (fun y => c * (M y ^ (b + c - 1) * (deriv M y * φ y)))
      (c * (((b + c - 1) * M x ^ (b + c - 1 - 1) * deriv M x) * (deriv M x * φ x) +
        M x ^ (b + c - 1) * (deriv (deriv M) x * φ x + deriv M x * deriv φ x))) x :=
    ((hrpow_deriv (b + c - 1) x).mul ((hM'_d1 x).hasDerivAt.mul (hφ_d1 x).hasDerivAt)).const_mul c
  have hd_term2 : HasDerivAt (fun y => M y ^ (b + c) * deriv φ y)
      (((b + c) * M x ^ (b + c - 1) * deriv M x) * deriv φ x +
        M x ^ (b + c) * deriv (deriv φ) x) x :=
    (hrpow_deriv (b + c) x).mul (hφ'_d1 x).hasDerivAt
  have hd_mid : deriv (fun y => M y ^ b * deriv (fun z => M z ^ c * φ z) y) x =
      c * (((b + c - 1) * M x ^ (b + c - 1 - 1) * deriv M x) * (deriv M x * φ x) +
        M x ^ (b + c - 1) * (deriv (deriv M) x * φ x + deriv M x * deriv φ x)) +
      (((b + c) * M x ^ (b + c - 1) * deriv M x) * deriv φ x +
        M x ^ (b + c) * deriv (deriv φ) x) := by
    rw [hmid_eq]
    exact (hd_term1.add hd_term2).deriv
  rw [hd_mid]
  have h1 : M x ^ a * M x ^ (b + c) = 1 / M x := by
    rw [← Real.rpow_add (hM_pos x), show a + (b + c) = -1 by linarith, Real.rpow_neg_one, one_div]
  have h2 : M x ^ a * M x ^ (b + c - 1) = 1 / M x ^ 2 := by
    rw [← Real.rpow_add (hM_pos x), show a + (b + c - 1) = -(2 : ℕ) by push_cast; linarith,
      Real.rpow_neg (hM_pos x).le, Real.rpow_natCast, one_div]
  have h3 : M x ^ a * M x ^ (b + c - 1 - 1) = 1 / M x ^ 3 := by
    rw [← Real.rpow_add (hM_pos x), show a + (b + c - 1 - 1) = -(3 : ℕ) by push_cast; linarith,
      Real.rpow_neg (hM_pos x).le, Real.rpow_natCast, one_div]
  calc
    M x ^ a *
        (c * ((b + c - 1) * M x ^ (b + c - 1 - 1) * deriv M x * (deriv M x * φ x) +
            M x ^ (b + c - 1) * (deriv (deriv M) x * φ x + deriv M x * deriv φ x)) +
          ((b + c) * M x ^ (b + c - 1) * deriv M x * deriv φ x +
            M x ^ (b + c) * deriv (deriv φ) x))
      = (M x ^ a * M x ^ (b + c)) * deriv (deriv φ) x +
          (b + 2 * c) * (M x ^ a * M x ^ (b + c - 1)) * deriv M x * deriv φ x +
          c * (M x ^ a * M x ^ (b + c - 1)) * deriv (deriv M) x * φ x +
          c * (b + c - 1) * (M x ^ a * M x ^ (b + c - 1 - 1)) * deriv M x ^ 2 * φ x := by ring
    _ = 1 / M x * deriv (deriv φ) x +
          (b + 2 * c) * (deriv M x / M x ^ 2) * deriv φ x +
          c * (deriv (deriv M) x / M x ^ 2) * φ x +
          c * (b + c - 1) * (deriv M x ^ 2 / M x ^ 3) * φ x := by
          rw [h1, h2, h3]
          ring

/-- Exact equivalence between the rescaled von Roos Hamiltonian ($\mu = \mu_0 M$) and the
effective-mass Schrödinger operator (Eqs. (4.3)–(4.4), ``, ``)
for every balanced parameter triple $\eta + \beta + \gamma = -1$. -/
theorem vonRoosRescaledKineticOp_add_potential_eq_pdmSchrodingerOp (p : VonRoosParams)
    (hp : p.IsBalanced) (V M φ : ℝ → ℝ) (x : ℝ)
    (hM_pos : ∀ z, 0 < M z) (hM2 : ContDiff ℝ 2 M) (hφ2 : ContDiff ℝ 2 φ) :
    vonRoosRescaledKineticOp p M φ x + V x * φ x =
      pdmSchrodingerOp (vonRoosEffectivePotential p V M) M φ x := by
  have h1 := rpow_chain_expansion p.eta p.beta p.gamma hp M φ x hM_pos hM2 hφ2
  have h2 := rpow_chain_expansion p.gamma p.beta p.eta
    (by have hb : p.eta + p.beta + p.gamma = -1 := hp; linarith) M φ x hM_pos hM2 hφ2
  have hM_d1 : Differentiable ℝ M := hM2.differentiable two_ne_zero
  have hφ'_d1 : Differentiable ℝ (deriv φ) := hφ2.differentiable_deriv_two
  have hinvM : HasDerivAt (fun z => 1 / M z) (-deriv M x / M x ^ 2) x := by
    have hq := (hasDerivAt_const x (1 : ℝ)).div (hM_d1 x).hasDerivAt (hM_pos x).ne'
    convert hq using 1
    ring
  have hd_kinetic : deriv (fun z => 1 / M z * deriv φ z) x =
      (-deriv M x / M x ^ 2) * deriv φ x + 1 / M x * deriv (deriv φ) x :=
    (hinvM.mul (hφ'_d1 x).hasDerivAt).deriv
  have hγ : p.gamma = -1 - p.eta - p.beta := by
    have hb : p.eta + p.beta + p.gamma = -1 := hp
    linarith
  rw [vonRoosRescaledKineticOp, h1, h2, pdmSchrodingerOp_apply, hd_kinetic,
    vonRoosEffectivePotential_apply, hγ]
  ring

/-- For BenDaniel–Duke parameters $(\eta = 0, \beta = -1, \gamma = 0)$, the effective potential
$V_{\mathrm{eff}}(x)$ coincides identically with the system potential $\mathcal{V}(x)$
(`main.tex`, line 197). -/
theorem benDanielDuke_effectivePotential_eq (V M : ℝ → ℝ) (x : ℝ) :
    vonRoosEffectivePotential benDanielDukeParams V M x = V x := by
  simp [vonRoosEffectivePotential, benDanielDukeParams]

/-- Explicit effective potentials for the Bastard, Zhu–Kroemer, and Li–Kuhn schemes. -/
theorem otherSchemes_effectivePotential_formulas (V M : ℝ → ℝ) (x : ℝ) :
    vonRoosEffectivePotential bastardParams V M x =
        V x + 1 / 2 * (deriv (deriv M) x / M x ^ 2) - deriv M x ^ 2 / M x ^ 3 ∧
      vonRoosEffectivePotential zhuKroemerParams V M x =
        V x + 1 / 2 * (deriv (deriv M) x / M x ^ 2) - 3 / 4 * (deriv M x ^ 2 / M x ^ 3) ∧
      vonRoosEffectivePotential liKuhnParams V M x =
        V x + 1 / 4 * (deriv (deriv M) x / M x ^ 2) - 1 / 2 * (deriv M x ^ 2 / M x ^ 3) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [vonRoosEffectivePotential, bastardParams]; ring
  · simp only [vonRoosEffectivePotential, zhuKroemerParams]; ring
  · simp only [vonRoosEffectivePotential, liKuhnParams]; ring

/-! ### Bagchi Transformation $M = g^{-2}$ (Eq. (4.5)) and Inverse-Square Velocity (Eq. (4.6)) -/

/-- Iterated square-root derivative operator
$-\left(\sqrt{g(x)} \frac{d}{dx} \sqrt{g(x)}\right)^2 \phi(x)$ appearing in `main.tex`, Eq. (4.5)
(line 202). -/
def sqrtDerivSqOp (g φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(Real.sqrt (g x) *
    deriv (fun y => Real.sqrt (g y) * (Real.sqrt (g y) * deriv (fun z => Real.sqrt (g z) * φ z) y))
      x)

/-- Exact operator relationship between $-\frac{d}{dx}(\frac{1}{g(x)^{-2}} \frac{d\phi}{dx})$ and
$-\left(\sqrt{g(x)} \frac{d}{dx} \sqrt{g(x)}\right)^2 \phi(x)$, exhibiting the ordering term
$+\left(\frac{1}{4}(g')^2 + \frac{1}{2} g g''\right) \phi(x)$. -/
theorem pdmKinetic_invSq_eq_sqrtDerivSqOp_add_ordering (g φ : ℝ → ℝ) (x : ℝ)
    (hg_pos : ∀ z, 0 < g z) (hg2 : ContDiff ℝ 2 g) (hφ2 : ContDiff ℝ 2 φ) :
    -deriv (fun z => 1 / (1 / g z ^ 2) * deriv φ z) x =
      sqrtDerivSqOp g φ x +
        (1 / 4 * deriv g x ^ 2 + 1 / 2 * g x * deriv (deriv g) x) * φ x := by
  have hg_d1 : Differentiable ℝ g := hg2.differentiable two_ne_zero
  have hg'_d1 : Differentiable ℝ (deriv g) := hg2.differentiable_deriv_two
  have hφ_d1 : Differentiable ℝ φ := hφ2.differentiable two_ne_zero
  have hφ'_d1 : Differentiable ℝ (deriv φ) := hφ2.differentiable_deriv_two
  have hlhs_simp : (fun z => 1 / (1 / g z ^ 2) * deriv φ z) = fun z => g z ^ 2 * deriv φ z := by
    ext z
    have hne : g z ^ 2 ≠ 0 := pow_ne_zero 2 (hg_pos z).ne'
    field_simp [hne]
  have hpow2 : HasDerivAt (fun z => g z ^ 2) (2 * g x * deriv g x) x := by
    have hm := (hg_d1 x).hasDerivAt.mul (hg_d1 x).hasDerivAt
    convert hm using 1
    · ext z; simp [sq]
    · ring
  have hlhs : -deriv (fun z => 1 / (1 / g z ^ 2) * deriv φ z) x =
      -g x ^ 2 * deriv (deriv φ) x - 2 * g x * deriv g x * deriv φ x := by
    have hmul1 : HasDerivAt (fun z => g z ^ 2 * deriv φ z)
        ((2 * g x * deriv g x) * deriv φ x + g x ^ 2 * deriv (deriv φ) x) x :=
      hpow2.mul (hφ'_d1 x).hasDerivAt
    rw [hlhs_simp, hmul1.deriv]
    ring
  have dinner : ∀ y, Real.sqrt (g y) * deriv (fun z => Real.sqrt (g z) * φ z) y =
      g y * deriv φ y + 1 / 2 * deriv g y * φ y := by
    intro y
    have hs := (hg_d1 y).hasDerivAt.sqrt (hg_pos y).ne'
    have hmul2 : HasDerivAt (fun z => Real.sqrt (g z) * φ z)
        (deriv g y / (2 * Real.sqrt (g y)) * φ y + Real.sqrt (g y) * deriv φ y) y :=
      hs.mul (hφ_d1 y).hasDerivAt
    rw [hmul2.deriv]
    have hsq_ne : Real.sqrt (g y) ≠ 0 := (Real.sqrt_pos.mpr (hg_pos y)).ne'
    have hsq_pow : Real.sqrt (g y) ^ 2 = g y := Real.sq_sqrt (hg_pos y).le
    field_simp [hsq_ne]
    linear_combination (2 * deriv φ y) * hsq_pow
  have houter_eq : (fun y => Real.sqrt (g y) * deriv (fun z => Real.sqrt (g z) * φ z) y) =
      fun y => g y * deriv φ y + 1 / 2 * (deriv g y * φ y) := by
    ext y; rw [dinner y]; ring
  have hd_mid : HasDerivAt (fun y => Real.sqrt (g y) *
        deriv (fun z => Real.sqrt (g z) * φ z) y)
      ((deriv g x * deriv φ x + g x * deriv (deriv φ) x) +
        1 / 2 * (deriv (deriv g) x * φ x + deriv g x * deriv φ x)) x := by
    rw [houter_eq]
    exact ((hg_d1 x).hasDerivAt.mul (hφ'_d1 x).hasDerivAt).add
      (((hg'_d1 x).hasDerivAt.mul (hφ_d1 x).hasDerivAt).const_mul (1 / 2))
  have hsqrt_outer : Real.sqrt (g x) *
      deriv (fun z => Real.sqrt (g z) *
        (Real.sqrt (g z) * deriv (fun t => Real.sqrt (g t) * φ t) z)) x =
      g x * ((deriv g x * deriv φ x + g x * deriv (deriv φ) x) +
        1 / 2 * (deriv (deriv g) x * φ x + deriv g x * deriv φ x)) +
      1 / 2 * deriv g x * (g x * deriv φ x + 1 / 2 * deriv g x * φ x) := by
    have hs := (hg_d1 x).hasDerivAt.sqrt (hg_pos x).ne'
    have hmul3 : HasDerivAt (fun z => Real.sqrt (g z) *
          (Real.sqrt (g z) * deriv (fun t => Real.sqrt (g t) * φ t) z))
        (deriv g x / (2 * Real.sqrt (g x)) *
            (Real.sqrt (g x) * deriv (fun t => Real.sqrt (g t) * φ t) x) +
          Real.sqrt (g x) * ((deriv g x * deriv φ x + g x * deriv (deriv φ) x) +
            1 / 2 * (deriv (deriv g) x * φ x + deriv g x * deriv φ x))) x :=
      hs.mul hd_mid
    rw [hmul3.deriv, dinner x]
    have hsq_ne : Real.sqrt (g x) ≠ 0 := (Real.sqrt_pos.mpr (hg_pos x)).ne'
    have hsq_pow : Real.sqrt (g x) ^ 2 = g x := Real.sq_sqrt (hg_pos x).le
    field_simp [hsq_ne]
    ring_nf
    simp only [hsq_pow]
    ring
  rw [hlhs, sqrtDerivSqOp, hsqrt_outer]
  ring

/-- Compiled discrepancy theorem for Eq. (4.5) (`main.tex`, line 202): on the spatially varying
profile $g(x) = x^2 + 1$ and constant state $\phi(x) = 1$, the unshifted operator
$[-\left(\sqrt{g}\partial_x\sqrt{g}\right)^2 + V_{\mathrm{eff}}]\phi(0)$ differs from
Eq. (4.3) $[-\partial_x(\frac{1}{g^{-2}}\partial_x) + V_{\mathrm{eff}}]\phi(0)$ by $-1 \neq 0$. -/
theorem bagchiForm_unshifted_discrepancy (Veff : ℝ → ℝ) :
    pdmSchrodingerOp Veff (fun x => 1 / (x ^ 2 + 1) ^ 2) (fun _ => 1) 0 ≠
      sqrtDerivSqOp (fun x => x ^ 2 + 1) (fun _ => 1) 0 + Veff 0 * 1 := by
  have hg_pos : ∀ z : ℝ, 0 < z ^ 2 + 1 := fun z => by positivity
  have hg2 : ContDiff ℝ 2 (fun x : ℝ => x ^ 2 + 1) :=
    (contDiff_id.pow 2).add contDiff_const
  have hk := pdmKinetic_invSq_eq_sqrtDerivSqOp_add_ordering
    (fun x => x ^ 2 + 1) (fun _ => 1) 0 hg_pos hg2 contDiff_const
  have hdg : deriv (fun x : ℝ => x ^ 2 + 1) = fun x => 2 * x := by
    ext x
    have hm := (hasDerivAt_id x).mul (hasDerivAt_id x)
    have ha : HasDerivAt (fun z : ℝ => z ^ 2 + 1) (2 * x) x := by
      convert hm.add_const (1 : ℝ) using 1
      · ext z; simp [sq]
      · simp; ring
    exact ha.deriv
  have hddg : deriv (deriv (fun x : ℝ => x ^ 2 + 1)) 0 = 2 := by
    rw [hdg]
    have hp : HasDerivAt (fun x : ℝ => 2 * x) (2 * 1) 0 := (hasDerivAt_id (0 : ℝ)).const_mul 2
    rw [hp.deriv]
    ring
  have hdg0 : deriv (fun x : ℝ => x ^ 2 + 1) 0 = 0 := by rw [hdg]; ring
  rw [pdmSchrodingerOp_apply, hk, hdg0, hddg]
  intro heq
  linarith

/-- Repaired Eq. (4.5) identity: with $M(x) = 1 / g(x)^2$, the effective-mass Schrödinger operator
equals $-\left(\sqrt{g}\partial_x\sqrt{g}\right)^2 \phi + \widetilde{V}_{\mathrm{eff}} \phi$ where
$\widetilde{V}_{\mathrm{eff}} = V_{\mathrm{eff}} + \frac{1}{4}(g')^2 + \frac{1}{2} g g''$. -/
theorem bagchiForm_repaired_eq (Veff g φ : ℝ → ℝ) (x : ℝ)
    (hg_pos : ∀ z, 0 < g z) (hg2 : ContDiff ℝ 2 g) (hφ2 : ContDiff ℝ 2 φ) :
    pdmSchrodingerOp Veff (fun z => 1 / g z ^ 2) φ x =
      sqrtDerivSqOp g φ x +
        (Veff x + 1 / 4 * deriv g x ^ 2 + 1 / 2 * g x * deriv (deriv g) x) * φ x := by
  rw [pdmSchrodingerOp_apply,
    pdmKinetic_invSq_eq_sqrtDerivSqOp_add_ordering g φ x hg_pos hg2 hφ2]
  ring

/-- Under Mustafa–Mazharimousavi ordering $(\eta, \beta, \gamma) = (-1/4, -1/2, -1/4)$ with
$M(x) = 1 / g(x)^2$, the von Roos mass-derivative potential cancels the ordering shift identically,
giving $H \phi = -\left(\sqrt{g}\partial_x\sqrt{g}\right)^2 \phi + \mathcal{V} \phi$. -/
theorem mustafaMazharimousavi_invSq_eq_sqrtDerivSqOp (V g φ : ℝ → ℝ) (x : ℝ)
    (hg_pos : ∀ z, 0 < g z) (hg2 : ContDiff ℝ 2 g) (hφ2 : ContDiff ℝ 2 φ) :
    vonRoosRescaledKineticOp mustafaMazharimousaviParams (fun z => 1 / g z ^ 2) φ x +
        V x * φ x =
      sqrtDerivSqOp g φ x + V x * φ x := by
  have hM_pos : ∀ z, 0 < 1 / g z ^ 2 := fun z => by
    have hpos := hg_pos z
    positivity
  have hM2 : ContDiff ℝ 2 (fun z => 1 / g z ^ 2) :=
    contDiff_const.div (hg2.pow 2) (fun z => pow_ne_zero 2 (hg_pos z).ne')
  rw [vonRoosRescaledKineticOp_add_potential_eq_pdmSchrodingerOp
      mustafaMazharimousaviParams canonicalVonRoosParams_balanced.2.2.2.2 V
      (fun z => 1 / g z ^ 2) φ x hM_pos hM2 hφ2,
    bagchiForm_repaired_eq _ g φ x hg_pos hg2 hφ2]
  have hg_d1 : Differentiable ℝ g := hg2.differentiable two_ne_zero
  have hg'_d1 : Differentiable ℝ (deriv g) := hg2.differentiable_deriv_two
  have hM'_all : ∀ z, HasDerivAt (fun t => 1 / g t ^ 2) (-2 * deriv g z / g z ^ 3) z := by
    intro z
    have hp2 : HasDerivAt (fun t => g t ^ 2) (2 * g z * deriv g z) z := by
      have hm := (hg_d1 z).hasDerivAt.mul (hg_d1 z).hasDerivAt
      convert hm using 1
      · ext t; simp [sq]
      · ring
    have hne : g z ≠ 0 := (hg_pos z).ne'
    have hq := (hasDerivAt_const z (1 : ℝ)).div hp2 (pow_ne_zero 2 hne)
    convert hq using 1
    field_simp [hne]
    ring
  have hM'_eq : deriv (fun t => 1 / g t ^ 2) = fun z => -2 * deriv g z / g z ^ 3 := by
    ext z; exact (hM'_all z).deriv
  have hp3 : HasDerivAt (fun t => g t ^ 3) (3 * g x ^ 2 * deriv g x) x := by
    have hp2 : HasDerivAt (fun t => g t ^ 2) (2 * g x * deriv g x) x := by
      have hm := (hg_d1 x).hasDerivAt.mul (hg_d1 x).hasDerivAt
      convert hm using 1
      · ext t; simp [sq]
      · ring
    have hm3 := hp2.mul (hg_d1 x).hasDerivAt
    convert hm3 using 1
    · ext t; simp only [Pi.mul_apply]; ring
    · ring
  have hM''_x : deriv (deriv (fun t => 1 / g t ^ 2)) x =
      (-2 * deriv (deriv g) x * g x ^ 3 - (-2 * deriv g x) * (3 * g x ^ 2 * deriv g x)) /
        (g x ^ 3) ^ 2 := by
    rw [hM'_eq]
    exact (((hg'_d1 x).hasDerivAt.const_mul (-2)).div hp3 (pow_ne_zero 3 (hg_pos x).ne')).deriv
  rw [vonRoosEffectivePotential_apply, hM''_x, congr_fun hM'_eq x]
  simp only [mustafaMazharimousaviParams]
  have hne : g x ≠ 0 := (hg_pos x).ne'
  field_simp [hne]
  ring

/-- Inverse-square mass-velocity profile $M_\pm(x) = 1 / v_f(x)^2$ (`main.tex`, Eq. (4.6),
line 208). -/
def inverseVelocitySqMass (vf : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 / vf x ^ 2

@[simp]
theorem inverseVelocitySqMass_apply (vf : ℝ → ℝ) (x : ℝ) :
    inverseVelocitySqMass vf x = 1 / vf x ^ 2 := by
  rfl

/-- Exact identification of both upper and lower uncoupled PDM Dirac operators (Eqs. (3.8)–(3.9))
with the effective-mass Schrödinger operator (Eq. (4.3)) at $M_\pm(x) = 1 / v_f(x)^2$
(`main.tex`, Eq. (4.6), lines 206–210). -/
theorem pdmDirac_eq_pdmSchrodinger_inverseVelocitySq (vf W ψ : ℝ → ℝ) (x : ℝ)
    (hvf1 : DifferentiableAt ℝ vf x) (hψ2 : DifferentiableAt ℝ (deriv ψ) x) :
    pdmDiracUpperRealOp vf W ψ x =
        pdmSchrodingerOp
          (fun z => W z ^ 2 + vf z * deriv W z -
            1 / 4 * deriv vf z ^ 2 - 1 / 2 * vf z * deriv (deriv vf) z)
          (inverseVelocitySqMass vf) ψ x ∧
      pdmDiracLowerRealOp vf W ψ x =
        pdmSchrodingerOp
          (fun z => W z ^ 2 - vf z * deriv W z -
            1 / 4 * deriv vf z ^ 2 - 1 / 2 * vf z * deriv (deriv vf) z)
          (inverseVelocitySqMass vf) ψ x := by
  have hinv_simp : (fun z => 1 / inverseVelocitySqMass vf z * deriv ψ z) =
      fun z => vf z ^ 2 * deriv ψ z := by
    ext z
    simp [inverseVelocitySqMass_apply]
  have hp2 : HasDerivAt (fun z => vf z ^ 2) (deriv (fun z => vf z ^ 2) x) x := by
    have hm := hvf1.hasDerivAt.mul hvf1.hasDerivAt
    have hd : HasDerivAt (fun z => vf z ^ 2) (deriv vf x * vf x + vf x * deriv vf x) x := by
      convert hm using 1
      ext z; simp [sq]
    rw [hd.deriv]
    exact hd
  have hkin : -deriv (fun z => 1 / inverseVelocitySqMass vf z * deriv ψ z) x =
      -vf x ^ 2 * deriv (deriv ψ) x - deriv (fun z => vf z ^ 2) x * deriv ψ x := by
    have hmul : HasDerivAt (fun z => vf z ^ 2 * deriv ψ z)
        (deriv (fun z => vf z ^ 2) x * deriv ψ x + vf x ^ 2 * deriv (deriv ψ) x) x :=
      hp2.mul hψ2.hasDerivAt
    rw [hinv_simp, hmul.deriv]
    ring
  constructor
  · simp only [pdmDiracUpperRealOp_apply, pdmSchrodingerOp_apply, hkin]
    ring
  · simp only [pdmDiracLowerRealOp_apply, pdmSchrodingerOp_apply, hkin]
    ring

/-- Uniqueness of the Eq. (4.6) correspondence: a $C^1$ nowhere-vanishing mass profile $M(x)$
matches the Dirac second-order kinetic operator $-v_f^2 \partial_x^2 - (v_f^2)' \partial_x$ on all
smooth test functions $\phi$ if and only if $M(x) = 1 / v_f(x)^2$ everywhere. -/
theorem pdmKinetic_eq_diracKinetic_iff_inverseVelocitySq (M vf : ℝ → ℝ)
    (hM_ne : ∀ x, M x ≠ 0) (hvf_ne : ∀ x, vf x ≠ 0)
    (hM1 : ContDiff ℝ 1 M) (hvf1 : ContDiff ℝ 1 vf) :
    (∀ (φ : ℝ → ℝ), ContDiff ℝ 2 φ → ∀ x,
        -deriv (fun z => 1 / M z * deriv φ z) x =
          -vf x ^ 2 * deriv (deriv φ) x - deriv (fun z => vf z ^ 2) x * deriv φ x) ↔
      ∀ x, M x = inverseVelocitySqMass vf x := by
  constructor
  · intro hall x
    let φx : ℝ → ℝ := fun z => (z - x) ^ 2
    have hφx_c2 : ContDiff ℝ 2 φx := (contDiff_id.sub contDiff_const).pow 2
    have hd1 : deriv φx = fun z => 2 * (z - x) := by
      ext z
      have hm := ((hasDerivAt_id z).sub_const x).mul ((hasDerivAt_id z).sub_const x)
      have hp : HasDerivAt φx (2 * (z - x)) z := by
        convert hm using 1
        · ext t; simp [φx, sq]
        · simp; ring
      exact hp.deriv
    have hd1_x : deriv φx x = 0 := by rw [hd1]; ring
    have hd2_x : deriv (deriv φx) x = 2 := by
      rw [hd1]
      have hp : HasDerivAt (fun z : ℝ => 2 * (z - x)) (2 * 1) x :=
        ((hasDerivAt_id x).sub_const x).const_mul (2 : ℝ)
      rw [hp.deriv]
      ring
    have hM_d : DifferentiableAt ℝ M x := hM1.differentiable one_ne_zero x
    have hinvM : HasDerivAt (fun z => 1 / M z) (-deriv M x / M x ^ 2) x := by
      have hq := (hasDerivAt_const x (1 : ℝ)).div hM_d.hasDerivAt (hM_ne x)
      convert hq using 1
      ring
    have hφ'_d : HasDerivAt (deriv φx) 2 x := by
      rw [hd1]
      simpa using ((hasDerivAt_id x).sub_const x).const_mul (2 : ℝ)
    have hlhs : -deriv (fun z => 1 / M z * deriv φx z) x = -(2 / M x) := by
      have hmul : HasDerivAt (fun z => 1 / M z * deriv φx z)
          ((-deriv M x / M x ^ 2) * deriv φx x + 1 / M x * 2) x :=
        hinvM.mul hφ'_d
      rw [hmul.deriv, hd1_x]
      ring
    have heq := hall φx hφx_c2 x
    rw [hlhs, hd1_x, hd2_x] at heq
    have h1 : 1 / M x = vf x ^ 2 := by linear_combination -(1 / 2) * heq
    rw [inverseVelocitySqMass_apply, ← h1]
    have hm_ne := hM_ne x
    field_simp [hm_ne]
  · intro hM φ hφ2 x
    have hfun : (fun z => 1 / M z * deriv φ z) = fun z => vf z ^ 2 * deriv φ z := by
      ext z
      rw [hM z, inverseVelocitySqMass_apply]
      have hv_ne := pow_ne_zero 2 (hvf_ne z)
      field_simp [hv_ne]
    have hvf_d : DifferentiableAt ℝ vf x := hvf1.differentiable one_ne_zero x
    have hp2 : HasDerivAt (fun z => vf z ^ 2) (deriv (fun z => vf z ^ 2) x) x := by
      have hm := hvf_d.hasDerivAt.mul hvf_d.hasDerivAt
      have hd : HasDerivAt (fun z => vf z ^ 2) (deriv vf x * vf x + vf x * deriv vf x) x := by
        convert hm using 1
        ext z; simp [sq]
      rw [hd.deriv]
      exact hd
    have hmul : HasDerivAt (fun z => vf z ^ 2 * deriv φ z)
        (deriv (fun z => vf z ^ 2) x * deriv φ x + vf x ^ 2 * deriv (deriv φ) x) x :=
      hp2.mul (hφ2.differentiable_deriv_two x).hasDerivAt
    rw [hfun, hmul.deriv]
    ring

end

end Papers.arxiv_2107_01668

end
