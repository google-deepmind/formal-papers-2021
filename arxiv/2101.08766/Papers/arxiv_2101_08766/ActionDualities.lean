module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Marguet, Elisabeth Agoritsas,
   Léonie Canet, Vivien Lecomte, "Supersymmetries in non-equilibrium Langevin dynamics",
   arXiv:2101.08766 (v4), https://arxiv.org/abs/2101.08766, DOI:
   https://doi.org/10.1103/PhysRevE.104.044120. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_08766.GrassmannActions

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Adjoint Action Dualities, $\mathrm{PS}_2$ Boundary Terms, and Banach Superalgebra Witness

Formalization of the Eq. (19) Lagrangian and action bridge linking $S_{\mathrm{SUSY}}^\dagger$
and $\mathbb{S}_{\mathrm{SUSY}}^\dagger$, the Eq. (13) $\mathrm{PS}_2$ variation and boundary
theorem for $S_{\mathrm{SUSY}}^\dagger$, and a self-contained four-dimensional Banach
superalgebra witness (`arXiv:2101.08766v4`) under standard Lean axioms.

## Main declarations

* **Eq. (19) action bridge**:
  `factorizedAdjointSusyLagrangian_sub_adjointSusyLagrangian`,
  `factorizedAdjointSusyLagrangian_sub_adjointSusyLagrangian_eq_deriv`, and
  `factorizedAdjointSusyAction_eq_adjointSusyAction_add_sub`.
* **Eq. (13) $\mathrm{PS}_2$ on $S_{\mathrm{SUSY}}^\dagger$**:
  `ps2VariationAdjointSusy`, `ps2VariationAdjointSusy_eq_deriv`, and
  `ps2VariationAdjointSusyAction_eq_sub`.
* **Banach superalgebra witness**:
  `banachGrassmannActionWitness`, exhibiting joint satisfiability of `[NormedRing A]`,
  `[NormedAlgebra ℝ A]`, `[CompleteSpace A]`, and `[IsSuperCommutative 𝒜]` with nontrivial odd
  products and non-vanishing boundary terms in Eqs. (12), (13), and (19).

## Source correspondence (`KPZ_symmetries_short_8.tex`)

* Eq. (13) (lines 790–809, 831): `ps2VariationAdjointSusy`,
  `ps2VariationAdjointSusy_eq_deriv`, `ps2VariationAdjointSusyAction_eq_sub`.
* Eq. (19) (lines 966–996, 1090):
  `factorizedAdjointSusyLagrangian_sub_adjointSusyLagrangian`,
  `factorizedAdjointSusyLagrangian_sub_adjointSusyLagrangian_eq_deriv`,
  `factorizedAdjointSusyAction_eq_adjointSusyAction_add_sub`.

## Formalization notes

* **Eq. (19) Grassmann boundary term (`KPZ_symmetries_short_8.tex:968–972`)**: the source
  derivation integrates $\int_0^{t_{\mathrm{f}}} \bar{\Psi}_i \partial_t \Psi_i\,dt$ by parts
  under implicit vanishing or periodic Grassmann boundary conditions. The formalization retains
  the exact boundary contribution `∑ i, (psiBar tf i * ψ tf i - psiBar 0 i * ψ 0 i)` explicitly in
  `factorizedAdjointSusyAction_eq_adjointSusyAction_add_sub`.
-/

public section

open ProbabilityTheory Superalgebra MeasureTheory intervalIntegral

namespace Papers.arxiv_2101_08766

/-! ### 1. Private superalgebra and Banach subalgebra helpers -/

section PrivateActionHelpers
variable {ι : Type*} [Fintype ι] {A : Type*} [Ring A] [Algebra ℝ A]

private lemma sum_symm_mul_odd_eq_zero' {𝒜 : ZMod 2 → Submodule ℝ A} [IsSuperCommutative 𝒜]
    (C : ι → ι → ℝ) (hC : ∀ i j : ι, C i j = C j i) (ξ : ι → A) (hξ : ∀ i : ι, ξ i ∈ 𝒜 1) :
    ∑ i : ι, ∑ j : ι, algebraMap ℝ A (C i j) * (ξ i * ξ j) = 0 := by
  set S : A := ∑ i : ι, ∑ j : ι, algebraMap ℝ A (C i j) * (ξ i * ξ j)
  have hS : (2 : ℝ) • S = 0 := by
    rw [two_smul, add_eq_zero_iff_eq_neg]
    calc S = ∑ j : ι, ∑ i : ι, algebraMap ℝ A (C i j) * (ξ i * ξ j) := Finset.sum_comm
      _ = -S := by
        simp_rw [S, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [hC j i, odd_mul_odd_comm (hξ j) (hξ i), mul_neg]
  simpa [smul_smul] using congr_arg ((2 : ℝ)⁻¹ • ·) hS

omit [Fintype ι] in
private lemma coordPartial_langevinDrift' [DecidableEq ι] (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) (i j : ι)
    (hH : DifferentiableAt ℝ (fun u : ℝ ↦ coordPartial i H (Function.update x j u)) (x j))
    (hg : DifferentiableAt ℝ (fun u : ℝ ↦ g (Function.update x j u) i) (x j)) :
    coordPartial j (fun y ↦ langevinDrift H g y i) x =
      -coordPartial j (coordPartial i H) x + coordPartial j (fun y ↦ g y i) x := by
  rw [show (fun y ↦ langevinDrift H g y i) = fun y ↦ -coordPartial i H y + g y i from
    funext fun y ↦ langevinDrift_apply H g y i, coordPartial_add_at j hH.neg hg,
    coordPartial_neg_at]

private lemma sum_alg_mul_bar' (a : A) (f : ι → ℝ) (bar : ι → A) :
    (∑ j : ι, (a * bar j) * algebraMap ℝ A (f j)) =
      a * ∑ j : ι, algebraMap ℝ A (f j) * bar j := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_assoc a, Algebra.commutes]

private lemma invT_cancel_left' {T : ℝ} (hT : T ≠ 0) (r : ℝ) (eps X : A) :
    algebraMap ℝ A (1 / T) * ((eps * algebraMap ℝ A T * X) * algebraMap ℝ A r) =
      eps * (algebraMap ℝ A r * X) := by
  rw [← mul_assoc (algebraMap ℝ A (1 / T)), ← mul_assoc (algebraMap ℝ A (1 / T)),
    ← mul_assoc (algebraMap ℝ A (1 / T)), Algebra.commutes (1 / T) eps,
    mul_assoc eps (algebraMap ℝ A (1 / T)), ← map_mul, one_div_mul_cancel hT, map_one, mul_one,
    mul_assoc eps, ← Algebra.commutes r]

private lemma invT_cancel_right' {T : ℝ} (hT : T ≠ 0) (r : ℝ) (eps X : A) :
    algebraMap ℝ A (1 / T) * (algebraMap ℝ A r * (eps * algebraMap ℝ A T * X)) =
      eps * (algebraMap ℝ A r * X) := by
  rw [← mul_assoc (algebraMap ℝ A (1 / T)), Algebra.commutes (1 / T) (algebraMap ℝ A r),
    mul_assoc (algebraMap ℝ A r), ← mul_assoc (algebraMap ℝ A (1 / T)),
    ← mul_assoc (algebraMap ℝ A (1 / T)), Algebra.commutes (1 / T) eps,
    mul_assoc eps (algebraMap ℝ A (1 / T)), ← map_mul, one_div_mul_cancel hT, map_one, mul_one,
    ← mul_assoc (algebraMap ℝ A r) eps, Algebra.commutes r eps, mul_assoc eps]

end PrivateActionHelpers

/-! ### 2. Eq. (19) Lagrangian and action bridge -/

section ActionBridge
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pointwise Lagrangian identity underlying Eq. (19):
$\mathbb{L}_{\mathrm{SUSY}}^\dagger(t) - \mathcal{L}_{\mathrm{SUSY}}^\dagger(t) =
-\frac{1}{T}\sum_i \partial_i\mathcal{H}[h(t)]\,\dot{h}_i(t) +
\sum_i (\bar{\Psi}_i(t)\dot{\Psi}_i(t) + \dot{\bar{\Psi}}_i(t)\Psi_i(t))$. -/
theorem factorizedAdjointSusyLagrangian_sub_adjointSusyLagrangian {A : Type*} [Ring A]
    [Algebra ℝ A] {𝒜 : ZMod 2 → Submodule ℝ A} [IsSuperCommutative 𝒜] (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot hHat : ℝ → ι → ℝ)
    (ψ ψDot psiBar psiBarDot : ℝ → ι → A) (t : ℝ)
    (hψ : ∀ i : ι, ψ t i ∈ 𝒜 1) (hpsiBar : ∀ i : ι, psiBar t i ∈ 𝒜 1)
    (hpsiBarDot : ∀ i : ι, psiBarDot t i ∈ 𝒜 1) :
    factorizedAdjointSusyLagrangian H g T h hDot hHat ψ psiBar psiBarDot t -
        adjointSusyLagrangian H g T h hDot hHat ψ ψDot psiBar t =
      -(algebraMap ℝ A ((1 / T) * ∑ i : ι, coordPartial i H (h t) * hDot t i)) +
        ∑ i : ι, (psiBar t i * ψDot t i + psiBarDot t i * ψ t i) := by
  have hferm :=
    sum_psiBar_adjointTransposeFrechetOp_eq_neg_sum_psi_revAdjointFrechetOp H g h ψ ψDot
      psiBar psiBarDot t hψ hpsiBar hpsiBarDot
  have hbos : (∑ i : ι, (hHat t i * forwardNoise H g h hDot t i - T * hHat t i ^ 2 -
      (1 / T) * (hDot t i - g (h t) i) * coordPartial i H (h t))) -
      (∑ i : ι, (hHat t i * forwardNoise H g h hDot t i - T * hHat t i ^ 2 +
        (1 / T) * g (h t) i * coordPartial i H (h t))) =
      -((1 / T) * ∑ i : ι, coordPartial i H (h t) * hDot t i) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [factorizedAdjointSusyLagrangian_apply, adjointSusyLagrangian_apply, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hferm, ← map_sum, ← map_sum]
  rw [show algebraMap ℝ A (∑ i : ι, (hHat t i * forwardNoise H g h hDot t i - T * hHat t i ^ 2 -
      (1 / T) * (hDot t i - g (h t) i) * coordPartial i H (h t))) +
      ∑ i : ι, ψ t i * revAdjointFrechetOp H g h psiBar psiBarDot t i -
      (algebraMap ℝ A (∑ i : ι, (hHat t i * forwardNoise H g h hDot t i - T * hHat t i ^ 2 +
        (1 / T) * g (h t) i * coordPartial i H (h t))) -
        (-(∑ i : ι, ψ t i * revAdjointFrechetOp H g h psiBar psiBarDot t i) +
          ∑ i : ι, (psiBar t i * ψDot t i + psiBarDot t i * ψ t i))) =
      (algebraMap ℝ A (∑ i : ι, (hHat t i * forwardNoise H g h hDot t i - T * hHat t i ^ 2 -
        (1 / T) * (hDot t i - g (h t) i) * coordPartial i H (h t))) -
        algebraMap ℝ A (∑ i : ι, (hHat t i * forwardNoise H g h hDot t i - T * hHat t i ^ 2 +
          (1 / T) * g (h t) i * coordPartial i H (h t)))) +
        ∑ i : ι, (psiBar t i * ψDot t i + psiBarDot t i * ψ t i) by abel,
    ← map_sub, hbos, map_neg]

/-- Pointwise time-derivative form of Eq. (19):
$\mathbb{L}_{\mathrm{SUSY}}^\dagger(t) - \mathcal{L}_{\mathrm{SUSY}}^\dagger(t) =
\frac{d}{dt}\big(-\frac{1}{T}\mathcal{H}[h(t)] + \sum_i \bar{\Psi}_i(t)\Psi_i(t)\big)$. -/
theorem factorizedAdjointSusyLagrangian_sub_adjointSusyLagrangian_eq_deriv {A : Type*}
    [NormedRing A] [NormedAlgebra ℝ A] {𝒜 : ZMod 2 → Submodule ℝ A} [IsSuperCommutative 𝒜]
    (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot hHat : ℝ → ι → ℝ)
    (ψ ψDot psiBar psiBarDot : ℝ → ι → A) (t : ℝ)
    (hψ : ∀ i : ι, ψ t i ∈ 𝒜 1) (hpsiBar : ∀ i : ι, psiBar t i ∈ 𝒜 1)
    (hpsiBarDot : ∀ i : ι, psiBarDot t i ∈ 𝒜 1)
    (hH_chain : HasDerivAt (fun s ↦ H (h s)) (∑ i : ι, coordPartial i H (h t) * hDot t i) t)
    (hpsi_deriv : ∀ i : ι, HasDerivAt (fun s ↦ ψ s i) (ψDot t i) t)
    (hpsiBar_deriv : ∀ i : ι, HasDerivAt (fun s ↦ psiBar s i) (psiBarDot t i) t) :
    HasDerivAt
      (fun s ↦ -(algebraMap ℝ A ((1 / T) * H (h s))) + ∑ i : ι, psiBar s i * ψ s i)
      (factorizedAdjointSusyLagrangian H g T h hDot hHat ψ psiBar psiBarDot t -
        adjointSusyLagrangian H g T h hDot hHat ψ ψDot psiBar t) t := by
  have h1 : HasDerivAt (fun s ↦ -(algebraMap ℝ A ((1 / T) * H (h s))))
      (-(algebraMap ℝ A ((1 / T) * ∑ i : ι, coordPartial i H (h t) * hDot t i))) t := by
    have h1' : HasDerivAt (fun s ↦ -((1 / T * H (h s)) • (1 : A)))
        (-((1 / T * ∑ i : ι, coordPartial i H (h t) * hDot t i) • (1 : A))) t :=
      ((hH_chain.const_mul (1 / T)).smul_const (1 : A)).neg
    simpa only [Algebra.algebraMap_eq_smul_one] using h1'
  have h2 : HasDerivAt (fun s ↦ ∑ i : ι, psiBar s i * ψ s i)
      (∑ i : ι, (psiBar t i * ψDot t i + psiBarDot t i * ψ t i)) t := by
    convert HasDerivAt.fun_sum fun i _ ↦ (hpsiBar_deriv i).fun_mul (hpsi_deriv i) using 2 with i
    exact add_comm _ _
  rw [factorizedAdjointSusyLagrangian_sub_adjointSusyLagrangian H g T h hDot hHat ψ ψDot psiBar
    psiBarDot t hψ hpsiBar hpsiBarDot]
  exact h1.add h2

/-- Action-level Eq. (19) bridge linking `factorizedAdjointSusyAction` and `adjointSusyAction`:
$\mathbb{S}_{\mathrm{SUSY}}^\dagger = S_{\mathrm{SUSY}}^\dagger -
\frac{1}{T}(\mathcal{H}[h(t_{\mathrm{f}})] - \mathcal{H}[h(0)]) +
\sum_i (\bar{\Psi}_i(t_{\mathrm{f}})\Psi_i(t_{\mathrm{f}}) - \bar{\Psi}_i(0)\Psi_i(0))$
(reducing to Eq. (19) when Grassmann boundary terms vanish under periodic or homogeneous
boundary conditions). -/
theorem factorizedAdjointSusyAction_eq_adjointSusyAction_add_sub {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] [CompleteSpace A] {𝒜 : ZMod 2 → Submodule ℝ A} [IsSuperCommutative 𝒜]
    (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T tf : ℝ) (h hDot hHat : ℝ → ι → ℝ)
    (ψ ψDot psiBar psiBarDot : ℝ → ι → A)
    (hψ : ∀ t ∈ Set.uIcc (0 : ℝ) tf, ∀ i : ι, ψ t i ∈ 𝒜 1)
    (hpsiBar : ∀ t ∈ Set.uIcc (0 : ℝ) tf, ∀ i : ι, psiBar t i ∈ 𝒜 1)
    (hpsiBarDot : ∀ t ∈ Set.uIcc (0 : ℝ) tf, ∀ i : ι, psiBarDot t i ∈ 𝒜 1)
    (hH_chain : ∀ t ∈ Set.uIcc (0 : ℝ) tf,
      HasDerivAt (fun s ↦ H (h s)) (∑ i : ι, coordPartial i H (h t) * hDot t i) t)
    (hpsi_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) tf, ∀ i : ι, HasDerivAt (fun s ↦ ψ s i) (ψDot t i) t)
    (hpsiBar_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) tf, ∀ i : ι,
      HasDerivAt (fun s ↦ psiBar s i) (psiBarDot t i) t)
    (hint_fac : IntervalIntegrable
      (factorizedAdjointSusyLagrangian H g T h hDot hHat ψ psiBar psiBarDot) volume 0 tf)
    (hint_adj : IntervalIntegrable
      (adjointSusyLagrangian H g T h hDot hHat ψ ψDot psiBar) volume 0 tf) :
    factorizedAdjointSusyAction H g T tf h hDot hHat ψ psiBar psiBarDot =
      adjointSusyAction H g T tf h hDot hHat ψ ψDot psiBar -
        algebraMap ℝ A ((1 / T) * (H (h tf) - H (h 0))) +
        ∑ i : ι, (psiBar tf i * ψ tf i - psiBar 0 i * ψ 0 i) := by
  have hftc := integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ factorizedAdjointSusyLagrangian_sub_adjointSusyLagrangian_eq_deriv H g T h hDot hHat
      ψ ψDot psiBar psiBarDot t (hψ t ht) (hpsiBar t ht) (hpsiBarDot t ht) (hH_chain t ht)
      (hpsi_deriv t ht) (hpsiBar_deriv t ht))
    (hint_fac.sub hint_adj)
  rw [integral_sub hint_fac hint_adj, ← factorizedAdjointSusyAction_apply,
    ← adjointSusyAction_apply] at hftc
  have halg : algebraMap ℝ A ((1 / T) * (H (h tf) - H (h 0))) =
      algebraMap ℝ A ((1 / T) * H (h tf)) - algebraMap ℝ A ((1 / T) * H (h 0)) := by
    rw [mul_sub, map_sub]
  rw [halg, Finset.sum_sub_distrib, eq_add_of_sub_eq' hftc]; abel

end ActionBridge

/-! ### 3. Eq. (13) $\mathrm{PS}_2$ variation and boundary theorem on $S_{\mathrm{SUSY}}^\dagger$ -/

section Ps2AdjointSusy
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section RingPs2
variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Dual extended Parisi–Sourlas variation $\mathrm{PS}_2$ (Eq. 13) of `adjointSusyLagrangian`,
with $\delta\dot{\Psi}_i =
-\varepsilon\big(\sum_j \partial_j\partial_i\mathcal{H}[h]\dot{h}_j - T\dot{\hat{h}}_i\big)$. -/
noncomputable def ps2VariationAdjointSusy (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ)
    (h hDot hHat hHatDot : ℝ → ι → ℝ) (ψ ψDot psiBar psiBarDot : ℝ → ι → A) (eps : A)
    (t : ℝ) : A :=
  adjointSusyLagrangianVariation H g T h hDot hHat ψ ψDot psiBar
    (fun s i ↦ eps * algebraMap ℝ A T * psiBar s i)
    (fun s i ↦ eps * algebraMap ℝ A T * psiBarDot s i)
    (fun s i ↦ eps * ∑ j : ι, coordPartial i (coordPartial j H) (h s) • psiBar s j)
    (fun s i ↦ -eps * algebraMap ℝ A (coordPartial i H (h s) - T * hHat s i))
    (fun s i ↦ -eps * algebraMap ℝ A
      (∑ j : ι, coordPartial j (coordPartial i H) (h s) * hDot s j - T * hHatDot s i))
    0 t

/-- Function-level unfolding of `ps2VariationAdjointSusy`. -/
theorem ps2VariationAdjointSusy_def (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) :
    ps2VariationAdjointSusy (A := A) H g T = fun h hDot hHat hHatDot ψ ψDot psiBar psiBarDot eps t ↦
      adjointSusyLagrangianVariation H g T h hDot hHat ψ ψDot psiBar
        (fun s i ↦ eps * algebraMap ℝ A T * psiBar s i)
        (fun s i ↦ eps * algebraMap ℝ A T * psiBarDot s i)
        (fun s i ↦ eps * ∑ j : ι, coordPartial i (coordPartial j H) (h s) • psiBar s j)
        (fun s i ↦ -eps * algebraMap ℝ A (coordPartial i H (h s) - T * hHat s i))
        (fun s i ↦ -eps * algebraMap ℝ A
          (∑ j : ι, coordPartial j (coordPartial i H) (h s) * hDot s j - T * hHatDot s i))
        0 t := (rfl)

/-- Pointwise evaluation of `ps2VariationAdjointSusy`. -/
@[simp, grind =] theorem ps2VariationAdjointSusy_apply (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (T : ℝ) (h hDot hHat hHatDot : ℝ → ι → ℝ) (ψ ψDot psiBar psiBarDot : ℝ → ι → A) (eps : A)
    (t : ℝ) :
    ps2VariationAdjointSusy H g T h hDot hHat hHatDot ψ ψDot psiBar psiBarDot eps t =
      adjointSusyLagrangianVariation H g T h hDot hHat ψ ψDot psiBar
        (fun s i ↦ eps * algebraMap ℝ A T * psiBar s i)
        (fun s i ↦ eps * algebraMap ℝ A T * psiBarDot s i)
        (fun s i ↦ eps * ∑ j : ι, coordPartial i (coordPartial j H) (h s) • psiBar s j)
        (fun s i ↦ -eps * algebraMap ℝ A (coordPartial i H (h s) - T * hHat s i))
        (fun s i ↦ -eps * algebraMap ℝ A
          (∑ j : ι, coordPartial j (coordPartial i H) (h s) * hDot s j - T * hHatDot s i))
        0 t := (rfl)

private lemma ps2_adjoint_algebra {𝒜 : ZMod 2 → Submodule ℝ A} [IsSuperCommutative 𝒜]
    {H : (ι → ℝ) → ℝ} {g : (ι → ℝ) → ι → ℝ} {T : ℝ} (hT : T ≠ 0)
    (h hDot hHat hHatDot : ℝ → ι → ℝ) (ψ ψDot psiBar psiBarDot : ℝ → ι → A) (eps : A) (t : ℝ)
    (heps : eps ∈ 𝒜 1) (hpsiBar : ∀ i : ι, psiBar t i ∈ 𝒜 1)
    (hH1 : ∀ i j : ι, DifferentiableAt ℝ (fun u ↦ coordPartial i H (Function.update (h t) j u))
      (h t j))
    (hg1 : ∀ i j : ι, DifferentiableAt ℝ (fun u ↦ g (Function.update (h t) j u) i) (h t j))
    (hHessSymm : ∀ i j : ι,
      coordPartial i (coordPartial j H) (h t) = coordPartial j (coordPartial i H) (h t))
    (hSchwarz : ∀ i j k : ι, coordPartial k (fun y ↦ coordPartial i (coordPartial j H) y +
      coordPartial i (fun z ↦ g z j) y) (h t) = coordPartial i (fun y ↦
      coordPartial k (coordPartial j H) y + coordPartial k (fun z ↦ g z j) y) (h t)) :
    ps2VariationAdjointSusy H g T h hDot hHat hHatDot ψ ψDot psiBar psiBarDot eps t =
      eps * algebraMap ℝ A T * ∑ i : ι,
        (psiBarDot t i * algebraMap ℝ A (hHat t i) +
          psiBar t i * algebraMap ℝ A (hHatDot t i)) := by
  let XH i := ∑ j : ι, algebraMap ℝ A (coordPartial i (coordPartial j H) (h t)) * psiBar t j
  let Xg i := ∑ j : ι, algebraMap ℝ A (coordPartial j (fun y ↦ g y i) (h t)) * psiBar t j
  rw [ps2VariationAdjointSusy_apply, adjointSusyLagrangianVariation_apply]
  simp only [Pi.zero_apply, zero_mul, sub_zero]
  have h2nd : (∑ i : ι, ∑ j : ι, psiBar t i * ((∑ k : ι,
      (eps * algebraMap ℝ A T * psiBar t k) * algebraMap ℝ A (coordPartial k (fun y ↦
        coordPartial i (coordPartial j H) y + coordPartial i (fun z ↦ g z j) y) (h t))) *
      ψ t j)) = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    trans ((-(eps * algebraMap ℝ A T) * ∑ i : ι, ∑ k : ι, algebraMap ℝ A (coordPartial k (fun y ↦
        coordPartial i (coordPartial j H) y + coordPartial i (fun z ↦ g z j) y) (h t)) *
        (psiBar t i * psiBar t k)) * ψ t j)
    · simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc (psiBar t i), ← mul_assoc (psiBar t i), ← mul_assoc (psiBar t i),
        ← mul_assoc (psiBar t i), odd_mul_odd_comm (hpsiBar i) heps, neg_mul, neg_mul, neg_mul,
        neg_mul, mul_assoc eps (psiBar t i) (algebraMap ℝ A T), ← Algebra.commutes T (psiBar t i),
        ← mul_assoc eps (algebraMap ℝ A T) (psiBar t i),
        mul_assoc (eps * algebraMap ℝ A T * psiBar t i) (psiBar t k),
        mul_assoc (eps * algebraMap ℝ A T) (psiBar t i),
        Algebra.commutes _ (psiBar t i * psiBar t k), ← mul_assoc (eps * algebraMap ℝ A T)]
      simp only [neg_mul, mul_assoc]
    · rw [sum_symm_mul_odd_eq_zero' _ (fun i k ↦ hSchwarz i j k) (psiBar t) hpsiBar,
        mul_zero, zero_mul]
  have hd_inner (i : ι) :
      psiBar t i * (-eps * algebraMap ℝ A (∑ j : ι, coordPartial j (coordPartial i H) (h t) *
        hDot t j - T * hHatDot t i) + ∑ j : ι, ((∑ k : ι, (eps * algebraMap ℝ A T * psiBar t k) *
          algebraMap ℝ A (coordPartial k (fun y ↦ coordPartial i (coordPartial j H) y +
            coordPartial i (fun z ↦ g z j) y) (h t))) * ψ t j +
          algebraMap ℝ A (coordPartial i (coordPartial j H) (h t) +
            coordPartial i (fun y ↦ g y j) (h t)) *
            (-eps * algebraMap ℝ A (coordPartial j H (h t) - T * hHat t j)))) =
      psiBar t i * (-eps * algebraMap ℝ A (∑ j : ι, coordPartial j (coordPartial i H) (h t) *
        hDot t j - T * hHatDot t i)) +
      ∑ j : ι, psiBar t i * ((∑ k : ι, (eps * algebraMap ℝ A T * psiBar t k) *
        algebraMap ℝ A (coordPartial k (fun y ↦ coordPartial i (coordPartial j H) y +
          coordPartial i (fun z ↦ g z j) y) (h t))) * ψ t j) +
      ∑ j : ι, psiBar t i * (algebraMap ℝ A (coordPartial i (coordPartial j H) (h t) +
        coordPartial i (fun y ↦ g y j) (h t)) *
          (-eps * algebraMap ℝ A (coordPartial j H (h t) - T * hHat t j))) := by
    rw [Finset.sum_add_distrib, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]; abel
  have hferm_swap : (∑ i : ι, ∑ j : ι, psiBar t i * (algebraMap ℝ A (coordPartial i
      (coordPartial j H) (h t) + coordPartial i (fun y ↦ g y j) (h t)) *
        (-eps * algebraMap ℝ A (coordPartial j H (h t) - T * hHat t j)))) =
      ∑ i : ι, eps * ((XH i + Xg i) * algebraMap ℝ A (coordPartial i H (h t) - T * hHat t i)) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [XH, Xg]
    rw [add_mul, Finset.sum_mul, Finset.sum_mul, mul_add, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hterm (r : ℝ) (c : A) :
        psiBar t i * (algebraMap ℝ A r * (-eps * c)) =
          eps * (algebraMap ℝ A r * psiBar t i * c) :=
      calc psiBar t i * (algebraMap ℝ A r * (-eps * c))
        _ = -((psiBar t i * algebraMap ℝ A r) * (eps * c)) := by
          rw [neg_mul, mul_neg, mul_neg, ← mul_assoc (psiBar t i)]
        _ = -(algebraMap ℝ A r * ((psiBar t i * eps) * c)) := by
          rw [← Algebra.commutes r (psiBar t i), mul_assoc (algebraMap ℝ A r),
            ← mul_assoc (psiBar t i)]
        _ = algebraMap ℝ A r * ((eps * psiBar t i) * c) := by
          rw [odd_mul_odd_comm (hpsiBar i) heps, neg_mul, mul_neg, neg_neg]
        _ = eps * (algebraMap ℝ A r * psiBar t i * c) := by
          rw [← mul_assoc (algebraMap ℝ A r), ← mul_assoc (algebraMap ℝ A r),
            Algebra.commutes r eps, mul_assoc eps, mul_assoc eps]
    rw [map_add, add_mul, mul_add, hterm, hterm, hHessSymm i j]
  have h_hdot_swap : (∑ i : ι, psiBar t i * (-eps * algebraMap ℝ A (∑ j : ι, coordPartial j
      (coordPartial i H) (h t) * hDot t j - T * hHatDot t i))) =
      ∑ i : ι, eps * (XH i * algebraMap ℝ A (hDot t i) -
        algebraMap ℝ A T * (psiBar t i * algebraMap ℝ A (hHatDot t i))) := by
    have hpart1 : (∑ i : ι, eps * (psiBar t i * algebraMap ℝ A
        (∑ j : ι, coordPartial j (coordPartial i H) (h t) * hDot t j))) =
        ∑ i : ι, eps * (XH i * algebraMap ℝ A (hDot t i)) := by
      simp_rw [map_sum, map_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [XH]; rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc (psiBar t i), ← Algebra.commutes _ (psiBar t i)]
    rw [Finset.sum_congr rfl (f := fun i ↦ eps * (XH i * algebraMap ℝ A (hDot t i) -
        algebraMap ℝ A T * (psiBar t i * algebraMap ℝ A (hHatDot t i))))
        fun _ _ ↦ mul_sub _ _ _, Finset.sum_sub_distrib, ← hpart1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [neg_mul, mul_neg, ← mul_assoc (psiBar t i) eps, odd_mul_odd_comm (hpsiBar i) heps,
      neg_mul, neg_neg, map_sub, mul_sub, mul_assoc eps (psiBar t i),
      mul_assoc eps (psiBar t i), map_mul, ← mul_assoc (psiBar t i),
      ← Algebra.commutes T (psiBar t i), mul_assoc (algebraMap ℝ A T)]
  have hper (i : ι) :
      (eps * ∑ j : ι, coordPartial i (coordPartial j H) (h t) • psiBar t j) *
          algebraMap ℝ A (forwardNoise H g h hDot t i) +
        algebraMap ℝ A (hHat t i) * (eps * algebraMap ℝ A T * psiBarDot t i -
          ∑ j : ι, (eps * algebraMap ℝ A T * psiBar t j) *
            algebraMap ℝ A (coordPartial j (fun y ↦ langevinDrift H g y i) (h t))) -
        algebraMap ℝ A (2 * T * hHat t i) *
          (eps * ∑ j : ι, coordPartial i (coordPartial j H) (h t) • psiBar t j) +
        algebraMap ℝ A (1 / T) * ((∑ j : ι, (eps * algebraMap ℝ A T * psiBar t j) *
            algebraMap ℝ A (coordPartial j (fun y ↦ g y i) (h t))) *
            algebraMap ℝ A (coordPartial i H (h t)) +
          algebraMap ℝ A (g (h t) i) * ∑ j : ι, (eps * algebraMap ℝ A T * psiBar t j) *
            algebraMap ℝ A (coordPartial j (coordPartial i H) (h t))) -
        eps * (XH i * algebraMap ℝ A (hDot t i) -
          algebraMap ℝ A T * (psiBar t i * algebraMap ℝ A (hHatDot t i))) -
        eps * ((XH i + Xg i) * algebraMap ℝ A (coordPartial i H (h t) - T * hHat t i)) =
      eps * algebraMap ℝ A T *
        (psiBarDot t i * algebraMap ℝ A (hHat t i) +
          psiBar t i * algebraMap ℝ A (hHatDot t i)) := by
    have hsm : (∑ j : ι, coordPartial i (coordPartial j H) (h t) • psiBar t j) = XH i :=
      Finset.sum_congr rfl fun _ _ ↦ Algebra.smul_def _ _
    have hXH' : (∑ j : ι, (eps * algebraMap ℝ A T * psiBar t j) *
        algebraMap ℝ A (coordPartial j (coordPartial i H) (h t))) =
        (eps * algebraMap ℝ A T) * XH i := by
      rw [sum_alg_mul_bar']; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hHessSymm j i]
    have hXg' : (∑ j : ι, (eps * algebraMap ℝ A T * psiBar t j) *
        algebraMap ℝ A (coordPartial j (fun y ↦ g y i) (h t))) =
        (eps * algebraMap ℝ A T) * Xg i := sum_alg_mul_bar' _ _ _
    have hdrift : (∑ j : ι, (eps * algebraMap ℝ A T * psiBar t j) *
        algebraMap ℝ A (coordPartial j (fun y ↦ langevinDrift H g y i) (h t))) =
        (eps * algebraMap ℝ A T) * (-XH i + Xg i) := by
      simp_rw [coordPartial_langevinDrift' H g (h t) i _ (hH1 i _) (hg1 i _), map_add, map_neg,
        mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, hXH', hXg']
    rw [hsm, hdrift, sum_alg_mul_bar', sum_alg_mul_bar']
    have hXHs : (∑ j : ι, algebraMap ℝ A (coordPartial j (coordPartial i H) (h t)) * psiBar t j) =
        XH i := Finset.sum_congr rfl fun j _ ↦ by rw [hHessSymm j i]
    rw [hXHs, show (∑ j : ι, algebraMap ℝ A (coordPartial j (fun y ↦ g y i) (h t)) * psiBar t j) =
        Xg i from rfl, mul_add (algebraMap ℝ A (1 / T)), invT_cancel_left' hT,
      invT_cancel_right' hT, forwardNoise_apply, langevinDrift_apply, mul_assoc eps (XH i),
      ← Algebra.commutes _ (XH i), ← mul_assoc (algebraMap ℝ A (2 * T * hHat t i)) eps,
      Algebra.commutes _ eps, mul_assoc eps,
      mul_assoc eps (algebraMap ℝ A T) (-XH i + Xg i), ← mul_sub eps,
      ← mul_assoc (algebraMap ℝ A (hHat t i)) eps, Algebra.commutes (hHat t i) eps, mul_assoc eps]
    simp only [← mul_add, ← mul_sub, mul_assoc eps]
    congr 1
    have hcomm : algebraMap ℝ A (hHat t i) * algebraMap ℝ A T =
        algebraMap ℝ A T * algebraMap ℝ A (hHat t i) := by rw [← map_mul, mul_comm, map_mul]
    rw [← Algebra.commutes (hDot t i) (XH i),
      ← Algebra.commutes (coordPartial i H (h t) - T * hHat t i) (XH i + Xg i),
      ← Algebra.commutes (hHat t i) (psiBarDot t i),
      ← Algebra.commutes (hHatDot t i) (psiBar t i),
      ← mul_assoc (algebraMap ℝ A (hHat t i)), hcomm, mul_assoc (algebraMap ℝ A T)]
    simp only [map_add, map_sub, map_neg, map_mul, map_ofNat]
    noncomm_ring
  simp only [hd_inner]
  rw [Finset.sum_congr rfl fun i _ ↦ show
      (eps * ∑ j : ι, coordPartial i (coordPartial j H) (h t) • psiBar t j) *
          algebraMap ℝ A (forwardNoise H g h hDot t i) +
        algebraMap ℝ A (hHat t i) * (eps * algebraMap ℝ A T * psiBarDot t i -
          ∑ j : ι, (eps * algebraMap ℝ A T * psiBar t j) *
            algebraMap ℝ A (coordPartial j (fun y ↦ langevinDrift H g y i) (h t))) -
        algebraMap ℝ A (2 * T * hHat t i) *
          (eps * ∑ j : ι, coordPartial i (coordPartial j H) (h t) • psiBar t j) +
        algebraMap ℝ A (1 / T) * ((∑ j : ι, (eps * algebraMap ℝ A T * psiBar t j) *
            algebraMap ℝ A (coordPartial j (fun y ↦ g y i) (h t))) *
            algebraMap ℝ A (coordPartial i H (h t)) +
          algebraMap ℝ A (g (h t) i) * ∑ j : ι, (eps * algebraMap ℝ A T * psiBar t j) *
            algebraMap ℝ A (coordPartial j (coordPartial i H) (h t))) -
        (psiBar t i * (-eps * algebraMap ℝ A (∑ j : ι, coordPartial j (coordPartial i H) (h t) *
          hDot t j - T * hHatDot t i)) +
          ∑ j : ι, psiBar t i * ((∑ k : ι, (eps * algebraMap ℝ A T * psiBar t k) *
            algebraMap ℝ A (coordPartial k (fun y ↦ coordPartial i (coordPartial j H) y +
              coordPartial i (fun z ↦ g z j) y) (h t))) * ψ t j) +
          ∑ j : ι, psiBar t i * (algebraMap ℝ A (coordPartial i (coordPartial j H) (h t) +
            coordPartial i (fun y ↦ g y j) (h t)) *
              (-eps * algebraMap ℝ A (coordPartial j H (h t) - T * hHat t j)))) =
      ((eps * ∑ j : ι, coordPartial i (coordPartial j H) (h t) • psiBar t j) *
          algebraMap ℝ A (forwardNoise H g h hDot t i) +
        algebraMap ℝ A (hHat t i) * (eps * algebraMap ℝ A T * psiBarDot t i -
          ∑ j : ι, (eps * algebraMap ℝ A T * psiBar t j) *
            algebraMap ℝ A (coordPartial j (fun y ↦ langevinDrift H g y i) (h t))) -
        algebraMap ℝ A (2 * T * hHat t i) *
          (eps * ∑ j : ι, coordPartial i (coordPartial j H) (h t) • psiBar t j) +
        algebraMap ℝ A (1 / T) * ((∑ j : ι, (eps * algebraMap ℝ A T * psiBar t j) *
            algebraMap ℝ A (coordPartial j (fun y ↦ g y i) (h t))) *
            algebraMap ℝ A (coordPartial i H (h t)) +
          algebraMap ℝ A (g (h t) i) * ∑ j : ι, (eps * algebraMap ℝ A T * psiBar t j) *
            algebraMap ℝ A (coordPartial j (coordPartial i H) (h t)))) -
        psiBar t i * (-eps * algebraMap ℝ A (∑ j : ι, coordPartial j (coordPartial i H) (h t) *
          hDot t j - T * hHatDot t i)) -
        ∑ j : ι, psiBar t i * ((∑ k : ι, (eps * algebraMap ℝ A T * psiBar t k) *
          algebraMap ℝ A (coordPartial k (fun y ↦ coordPartial i (coordPartial j H) y +
            coordPartial i (fun z ↦ g z j) y) (h t))) * ψ t j) -
        ∑ j : ι, psiBar t i * (algebraMap ℝ A (coordPartial i (coordPartial j H) (h t) +
          coordPartial i (fun y ↦ g y j) (h t)) *
            (-eps * algebraMap ℝ A (coordPartial j H (h t) - T * hHat t j))) by abel]
  simp_rw [Finset.sum_sub_distrib, h2nd, sub_zero, h_hdot_swap, hferm_swap,
    ← Finset.sum_sub_distrib, hper, ← Finset.mul_sum]

end RingPs2

section NormedPs2
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Pointwise total-derivative identity for the $\mathrm{PS}_2$ variation of
$\mathcal{L}_{\mathrm{SUSY}}^\dagger$ (Eqs. 9 & 13):
$\delta_{\mathrm{PS}_2} \mathcal{L}_{\mathrm{SUSY}}^\dagger(t) =
\varepsilon T \frac{d}{dt} \sum_i \bar{\Psi}_i(t)\hat{h}_i(t)$. -/
theorem ps2VariationAdjointSusy_eq_deriv {𝒜 : ZMod 2 → Submodule ℝ A} [IsSuperCommutative 𝒜]
    {H : (ι → ℝ) → ℝ} {g : (ι → ℝ) → ι → ℝ} {T : ℝ} (hT : T ≠ 0)
    {h hDot hHat hHatDot : ℝ → ι → ℝ} {ψ ψDot psiBar psiBarDot : ℝ → ι → A} (eps : A) {t : ℝ}
    (heps : eps ∈ 𝒜 1) (hpsiBar : ∀ i : ι, psiBar t i ∈ 𝒜 1)
    (hH1 : ∀ i j : ι, DifferentiableAt ℝ (fun u ↦ coordPartial i H (Function.update (h t) j u))
      (h t j))
    (hg1 : ∀ i j : ι, DifferentiableAt ℝ (fun u ↦ g (Function.update (h t) j u) i) (h t j))
    (hHessSymm : ∀ i j : ι,
      coordPartial i (coordPartial j H) (h t) = coordPartial j (coordPartial i H) (h t))
    (hSchwarz : ∀ i j k : ι, coordPartial k (fun y ↦ coordPartial i (coordPartial j H) y +
      coordPartial i (fun z ↦ g z j) y) (h t) = coordPartial i (fun y ↦
      coordPartial k (coordPartial j H) y + coordPartial k (fun z ↦ g z j) y) (h t))
    (hhHat : ∀ i : ι, HasDerivAt (fun s ↦ hHat s i) (hHatDot t i) t)
    (hpsiBar_deriv : ∀ i : ι, HasDerivAt (fun s ↦ psiBar s i) (psiBarDot t i) t) :
    HasDerivAt
      (fun s ↦ eps * algebraMap ℝ A T * ∑ i : ι, psiBar s i * algebraMap ℝ A (hHat s i))
      (ps2VariationAdjointSusy H g T h hDot hHat hHatDot ψ ψDot psiBar psiBarDot eps t) t := by
  have hsum_deriv : HasDerivAt
      (fun s ↦ eps * algebraMap ℝ A T * ∑ i : ι, psiBar s i * algebraMap ℝ A (hHat s i))
      (eps * algebraMap ℝ A T * ∑ i : ι, (psiBarDot t i * algebraMap ℝ A (hHat t i) +
        psiBar t i * algebraMap ℝ A (hHatDot t i))) t := by
    refine HasDerivAt.const_mul (eps * algebraMap ℝ A T) (HasDerivAt.fun_sum fun i _ ↦ ?_)
    exact (hpsiBar_deriv i).fun_mul
      (by simpa only [Algebra.algebraMap_eq_smul_one] using (hhHat i).smul_const (1 : A))
  rw [ps2_adjoint_algebra hT h hDot hHat hHatDot ψ ψDot psiBar psiBarDot eps t heps hpsiBar
    hH1 hg1 hHessSymm hSchwarz]
  exact hsum_deriv

/-- Boundary-term theorem for the $\mathrm{PS}_2$ variation of $S_{\mathrm{SUSY}}^\dagger$ over
$[0, t_f]$ (Eqs. 9 & 13). -/
theorem ps2VariationAdjointSusyAction_eq_sub [CompleteSpace A] {𝒜 : ZMod 2 → Submodule ℝ A}
    [IsSuperCommutative 𝒜] {H : (ι → ℝ) → ℝ} {g : (ι → ℝ) → ι → ℝ} {T : ℝ} (hT : T ≠ 0)
    (tf : ℝ) {h hDot hHat hHatDot : ℝ → ι → ℝ} {ψ ψDot psiBar psiBarDot : ℝ → ι → A} (eps : A)
    (heps : eps ∈ 𝒜 1)
    (hpsiBar : ∀ t ∈ Set.uIcc (0 : ℝ) tf, ∀ i : ι, psiBar t i ∈ 𝒜 1)
    (hH1 : ∀ t ∈ Set.uIcc (0 : ℝ) tf, ∀ i j : ι,
      DifferentiableAt ℝ (fun u ↦ coordPartial i H (Function.update (h t) j u)) (h t j))
    (hg1 : ∀ t ∈ Set.uIcc (0 : ℝ) tf, ∀ i j : ι,
      DifferentiableAt ℝ (fun u ↦ g (Function.update (h t) j u) i) (h t j))
    (hHessSymm : ∀ t ∈ Set.uIcc (0 : ℝ) tf, ∀ i j : ι,
      coordPartial i (coordPartial j H) (h t) = coordPartial j (coordPartial i H) (h t))
    (hSchwarz : ∀ t ∈ Set.uIcc (0 : ℝ) tf, ∀ i j k : ι, coordPartial k (fun y ↦ coordPartial i
      (coordPartial j H) y + coordPartial i (fun z ↦ g z j) y) (h t) = coordPartial i (fun y ↦
      coordPartial k (coordPartial j H) y + coordPartial k (fun z ↦ g z j) y) (h t))
    (hhHat : ∀ t ∈ Set.uIcc (0 : ℝ) tf, ∀ i : ι, HasDerivAt (fun s ↦ hHat s i) (hHatDot t i) t)
    (hpsiBar_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) tf, ∀ i : ι,
      HasDerivAt (fun s ↦ psiBar s i) (psiBarDot t i) t)
    (hint : IntervalIntegrable (ps2VariationAdjointSusy H g T h hDot hHat hHatDot ψ ψDot psiBar
      psiBarDot eps) volume 0 tf) :
    ∫ t in (0 : ℝ)..tf,
        ps2VariationAdjointSusy H g T h hDot hHat hHatDot ψ ψDot psiBar psiBarDot eps t =
      eps * algebraMap ℝ A T * ∑ i : ι, psiBar tf i * algebraMap ℝ A (hHat tf i) -
      eps * algebraMap ℝ A T * ∑ i : ι, psiBar 0 i * algebraMap ℝ A (hHat 0 i) :=
  integral_eq_sub_of_hasDerivAt (fun t ht ↦ ps2VariationAdjointSusy_eq_deriv hT eps heps
    (hpsiBar t ht) (hH1 t ht) (hg1 t ht) (hHessSymm t ht) (hSchwarz t ht) (hhHat t ht)
    (hpsiBar_deriv t ht)) hint

end NormedPs2
end Ps2AdjointSusy

/-! ### 4. Self-contained Banach superalgebra witness -/

section BanachWitness

private noncomputable def bgEps : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).smulRight ![0, 1, 0, 0] +
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).smulRight ![0, 0, 0, 1]

private noncomputable def bgPsi : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).smulRight ![0, 0, 1, 0] -
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).smulRight ![0, 0, 0, 1]

private noncomputable def bgTop : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).smulRight ![0, 0, 0, 1]

private noncomputable def bgOp (v : ℝ × ℝ × ℝ × ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  v.1 • 1 + v.2.1 • bgEps + v.2.2.1 • bgPsi + v.2.2.2 • bgTop

private lemma bgOp_apply_basis (v : ℝ × ℝ × ℝ × ℝ) :
    bgOp v ![1, 0, 0, 0] = ![v.1, v.2.1, v.2.2.1, v.2.2.2] := by
  ext i; fin_cases i <;>
    simp [bgOp, bgEps, bgPsi, bgTop, ContinuousLinearMap.proj_apply]

private lemma bgOp_inj {u v : ℝ × ℝ × ℝ × ℝ} (h : bgOp u = bgOp v) : u = v := by
  have h1 := congr_arg (fun f ↦ f ![1, 0, 0, 0]) h
  rw [bgOp_apply_basis, bgOp_apply_basis] at h1
  ext <;> [exact congr_fun h1 0; exact congr_fun h1 1; exact congr_fun h1 2; exact congr_fun h1 3]

private lemma bgOp_add (u v : ℝ × ℝ × ℝ × ℝ) :
    bgOp u + bgOp v = bgOp (u.1 + v.1, u.2.1 + v.2.1, u.2.2.1 + v.2.2.1, u.2.2.2 + v.2.2.2) := by
  ext x i; fin_cases i <;>
    simp [bgOp, bgEps, bgPsi, bgTop, Matrix.vecHead, Matrix.vecTail] <;> ring

private lemma bgOp_smul (r : ℝ) (v : ℝ × ℝ × ℝ × ℝ) :
    r • bgOp v = bgOp (r * v.1, r * v.2.1, r * v.2.2.1, r * v.2.2.2) := by
  ext x i; fin_cases i <;>
    simp [bgOp, bgEps, bgPsi, bgTop, Matrix.vecHead, Matrix.vecTail] <;> ring

private lemma bgOp_mul (u v : ℝ × ℝ × ℝ × ℝ) :
    bgOp u * bgOp v =
      bgOp (u.1 * v.1, u.1 * v.2.1 + u.2.1 * v.1, u.1 * v.2.2.1 + u.2.2.1 * v.1,
        u.1 * v.2.2.2 + u.2.1 * v.2.2.1 - u.2.2.1 * v.2.1 + u.2.2.2 * v.1) := by
  ext x i; fin_cases i <;>
    simp [bgOp, bgEps, bgPsi, bgTop, ContinuousLinearMap.mul_def,
      Matrix.vecHead, Matrix.vecTail] <;> ring

private noncomputable def bgSubalg : Subalgebra ℝ ((Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) where
  carrier := Set.range bgOp
  mul_mem' := by rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩; exact ⟨_, (bgOp_mul u v).symm⟩
  one_mem' := ⟨(1, 0, 0, 0), by simp [bgOp]⟩
  add_mem' := by rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩; exact ⟨_, (bgOp_add u v).symm⟩
  zero_mem' := ⟨(0, 0, 0, 0), by simp [bgOp]⟩
  algebraMap_mem' r := ⟨(r, 0, 0, 0), by simp [bgOp, Algebra.algebraMap_eq_smul_one]⟩

/-- Concrete Banach superalgebra witness realizing `[NormedRing A]`, `[NormedAlgebra ℝ A]`,
`[CompleteSpace A]`, and `[IsSuperCommutative 𝒜]` on the 4-dimensional exterior subalgebra of
`(Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)`, with nontrivial odd elements and non-vanishing boundary terms
for Eqs. (12), (13), and (19) on `[0, 1]`. -/
theorem banachGrassmannActionWitness :
    ∃ (A : Type) (_ : NormedRing A) (_ : NormedAlgebra ℝ A) (_ : CompleteSpace A)
      (𝒜 : ZMod 2 → Submodule ℝ A) (_ : IsSuperCommutative 𝒜) (ε ψ₀ psiBar₀ : A),
      ε ∈ 𝒜 1 ∧ ψ₀ ∈ 𝒜 1 ∧ psiBar₀ ∈ 𝒜 1 ∧ ε * ψ₀ ≠ 0 ∧ ε * psiBar₀ ≠ 0 ∧
      (let H : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0 ^ 2 / 2
      let g : (Fin 1 → ℝ) → Fin 1 → ℝ := 0
      let h : ℝ → Fin 1 → ℝ := fun s _ ↦ s
      let hDot : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
      let hHat : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
      let ψ : ℝ → Fin 1 → A := fun _ _ ↦ ψ₀
      let psiBar : ℝ → Fin 1 → A := fun s _ ↦ s • psiBar₀
      let psiBarDot : ℝ → Fin 1 → A := fun _ _ ↦ psiBar₀
      (factorizedAdjointSusyAction H g 1 1 h hDot hHat ψ psiBar psiBarDot =
        adjointSusyAction H g 1 1 h hDot hHat ψ 0 psiBar -
          algebraMap ℝ A ((1 / (1 : ℝ)) * (H (h 1) - H (h 0))) +
          ∑ i : Fin 1, (psiBar 1 i * ψ 1 i - psiBar 0 i * ψ 0 i)) ∧
      (∫ t in (0 : ℝ)..1,
          ps1VariationAdjointSusy H g 1 h hDot 0 hHat 0 ψ 0 psiBar psiBarDot ε t =
        ε * ∑ i : Fin 1, psiBar 1 i * algebraMap ℝ A (forwardNoise H g h hDot 1 i - 1 * hHat 1 i) -
        ε * ∑ i : Fin 1,
          psiBar 0 i * algebraMap ℝ A (forwardNoise H g h hDot 0 i - 1 * hHat 0 i)) ∧
      (∫ t in (0 : ℝ)..1,
          ps2VariationAdjointSusy H g 1 h hDot hHat 0 ψ 0 psiBar psiBarDot ε t =
        ε * algebraMap ℝ A 1 * ∑ i : Fin 1, psiBar 1 i * algebraMap ℝ A (hHat 1 i) -
        ε * algebraMap ℝ A 1 * ∑ i : Fin 1, psiBar 0 i * algebraMap ℝ A (hHat 0 i)) ∧
      (ε * algebraMap ℝ A 1 * ∑ i : Fin 1, psiBar 1 i * algebraMap ℝ A (hHat 1 i) -
        ε * algebraMap ℝ A 1 * ∑ i : Fin 1, psiBar 0 i * algebraMap ℝ A (hHat 0 i) ≠ 0)) := by
  let evenSub : Submodule ℝ bgSubalg :=
    { carrier := {x : bgSubalg | ∃ a d : ℝ, (x : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) = bgOp (a, 0, 0, d)}
      add_mem' := by
        rintro x y ⟨a, d, hx⟩ ⟨a', d', hy⟩
        exact ⟨a + a', d + d', by simpa [hx, hy] using bgOp_add (a, 0, 0, d) (a', 0, 0, d')⟩
      zero_mem' := ⟨0, 0, by simp [bgOp]⟩
      smul_mem' := by
        rintro r x ⟨a, d, hx⟩
        exact ⟨r * a, r * d, by simpa [hx] using bgOp_smul r (a, 0, 0, d)⟩ }
  let oddSub : Submodule ℝ bgSubalg :=
    { carrier := {x : bgSubalg | ∃ b c : ℝ, (x : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) = bgOp (0, b, c, 0)}
      add_mem' := by
        rintro x y ⟨b, c, hx⟩ ⟨b', c', hy⟩
        exact ⟨b + b', c + c', by simpa [hx, hy] using bgOp_add (0, b, c, 0) (0, b', c', 0)⟩
      zero_mem' := ⟨0, 0, by simp [bgOp]⟩
      smul_mem' := by
        rintro r x ⟨b, c, hx⟩
        exact ⟨r * b, r * c, by simpa [hx] using bgOp_smul r (0, b, c, 0)⟩ }
  let 𝒜 : ZMod 2 → Submodule ℝ bgSubalg := fun i ↦ if i = 0 then evenSub else oddSub
  have hsc : IsSuperCommutative 𝒜 := ⟨fun i j x y hx hy ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rcases hx with ⟨a, d, hx⟩; rcases hy with ⟨a', d', hy⟩
      simp only [koszulSign_zero_left, one_smul]
      apply Subtype.ext; simp only [Subalgebra.coe_mul, hx, hy, bgOp_mul]; congr 1; ring_nf
    · rcases hx with ⟨a, d, hx⟩; rcases hy with ⟨b', c', hy⟩
      simp only [koszulSign_zero_left, one_smul]
      apply Subtype.ext; simp only [Subalgebra.coe_mul, hx, hy, bgOp_mul]; congr 1; ring_nf
    · rcases hx with ⟨b, c, hx⟩; rcases hy with ⟨a', d', hy⟩
      simp only [koszulSign_zero_right, one_smul]
      apply Subtype.ext; simp only [Subalgebra.coe_mul, hx, hy, bgOp_mul]; congr 1; ring_nf
    · rcases hx with ⟨b, c, hx⟩; rcases hy with ⟨b', c', hy⟩
      simp only [koszulSign_one_one, Units.neg_smul, one_smul]
      apply Subtype.ext
      simp only [Subalgebra.coe_neg, Subalgebra.coe_mul, hx, hy, bgOp_mul, mul_zero, zero_mul,
        add_zero, zero_add]
      rw [show -(bgOp (0, 0, 0, b' * c - c' * b)) = (-1 : ℝ) • bgOp (0, 0, 0, b' * c - c' * b) by
        simp, bgOp_smul]
      congr 1; ring_nf⟩
  let ε : bgSubalg := ⟨bgOp (0, 1, 0, 0), ⟨_, rfl⟩⟩
  let ψ₀ : bgSubalg := ⟨bgOp (0, 0, 1, 0), ⟨_, rfl⟩⟩
  let psiBar₀ : bgSubalg := ⟨bgOp (0, 1, 1, 0), ⟨_, rfl⟩⟩
  have hε_odd : ε ∈ 𝒜 1 := ⟨1, 0, rfl⟩
  have hψ₀_odd : ψ₀ ∈ 𝒜 1 := ⟨0, 1, rfl⟩
  have hpb₀_odd : psiBar₀ ∈ 𝒜 1 := ⟨1, 1, rfl⟩
  have hbg0 : (0 : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) = bgOp (0, 0, 0, 0) := by simp [bgOp]
  have hεψ : ε * ψ₀ ≠ 0 := fun h0 ↦ by
    have h1 := bgOp_inj ((by
      simpa [ε, ψ₀, bgOp_mul] using congr_arg Subtype.val h0 :
        bgOp (0, 0, 0, 1) = (0 : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ))).trans hbg0)
    have h2 : (1 : ℝ) = 0 := congr_arg (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2) h1
    exact one_ne_zero h2
  have hεpb : ε * psiBar₀ ≠ 0 := fun h0 ↦ by
    have h1 := bgOp_inj ((by
      simpa [ε, psiBar₀, bgOp_mul] using congr_arg Subtype.val h0 :
        bgOp (0, 0, 0, 1) = (0 : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ))).trans hbg0)
    have h2 : (1 : ℝ) = 0 := congr_arg (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2) h1
    exact one_ne_zero h2
  refine ⟨bgSubalg, inferInstance, inferInstance, inferInstance, 𝒜, hsc, ε, ψ₀, psiBar₀,
    hε_odd, hψ₀_odd, hpb₀_odd, hεψ, hεpb, ?_⟩
  let H : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0 ^ 2 / 2
  let g : (Fin 1 → ℝ) → Fin 1 → ℝ := 0
  let h : ℝ → Fin 1 → ℝ := fun s _ ↦ s
  let hDot : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
  let hHat : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
  let ψ : ℝ → Fin 1 → bgSubalg := fun _ _ ↦ ψ₀
  let psiBar : ℝ → Fin 1 → bgSubalg := fun s _ ↦ s • psiBar₀
  let psiBarDot : ℝ → Fin 1 → bgSubalg := fun _ _ ↦ psiBar₀
  have hdH (x : Fin 1 → ℝ) : coordPartial (0 : Fin 1) H x = x 0 := by
    rw [coordPartial_eq_deriv_update]
    have hfn : (fun u : ℝ ↦ H (Function.update x 0 u)) = fun u ↦ u * u / 2 := by
      ext u; simp [H, sq]
    change deriv (fun u : ℝ ↦ H (Function.update x 0 u)) (x 0) = x 0
    have hderiv : HasDerivAt (fun u : ℝ ↦ u * u / 2) ((1 * x 0 + x 0 * 1) / 2) (x 0) :=
      ((hasDerivAt_id (x 0)).fun_mul (hasDerivAt_id (x 0))).div_const (2 : ℝ)
    rw [hfn, hderiv.deriv]; ring
  have hH_const : ∀ t (i j : Fin 1), coordPartial i (coordPartial j H) (h t) = 1 := fun t i j ↦ by
    have hi : i = 0 := Subsingleton.elim _ _; have hj : j = 0 := Subsingleton.elim _ _
    subst hi; subst hj
    rw [coordPartial_eq_deriv_update]
    have hfn : (fun u : ℝ ↦ coordPartial 0 H (Function.update (h t) 0 u)) = fun u ↦ u := by
      ext u; simp [hdH]
    change deriv (fun u : ℝ ↦ coordPartial 0 H (Function.update (h t) 0 u)) (h t 0) = 1
    rw [hfn]
    exact (hasDerivAt_id (h t 0)).deriv
  have hH1_all : ∀ t (i j : Fin 1),
      DifferentiableAt ℝ (fun u ↦ coordPartial i H (Function.update (h t) j u)) (h t j) := by
    intro t i j
    have hi : i = 0 := Subsingleton.elim _ _; have hj : j = 0 := Subsingleton.elim _ _
    subst hi; subst hj
    have hfn : (fun u : ℝ ↦ coordPartial 0 H (Function.update (h t) 0 u)) = fun u ↦ u := by
      ext u; simp [hdH]
    rw [hfn]; exact differentiableAt_id
  have hg1_all : ∀ t (i j : Fin 1),
      DifferentiableAt ℝ (fun u ↦ g (Function.update (h t) j u) i) (h t j) :=
    fun _ _ _ ↦ differentiableAt_const (0 : ℝ)
  have hH1 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ∀ i j : Fin 1,
      DifferentiableAt ℝ (fun u ↦ coordPartial i H (Function.update (h t) j u)) (h t j) :=
    fun t _ ↦ hH1_all t
  have hg1 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ∀ i j : Fin 1,
      DifferentiableAt ℝ (fun u ↦ g (Function.update (h t) j u) i) (h t j) :=
    fun t _ ↦ hg1_all t
  have hHessSymm_all : ∀ t (i j : Fin 1),
      coordPartial i (coordPartial j H) (h t) = coordPartial j (coordPartial i H) (h t) :=
    fun _ i j ↦ by
      have hi : i = 0 := Subsingleton.elim _ _; have hj : j = 0 := Subsingleton.elim _ _
      subst hi; subst hj; rfl
  have hHessSymm : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ∀ i j : Fin 1,
      coordPartial i (coordPartial j H) (h t) = coordPartial j (coordPartial i H) (h t) :=
    fun t _ ↦ hHessSymm_all t
  have hSchwarz_all : ∀ t (i j k : Fin 1),
      coordPartial k (fun y ↦ coordPartial i (coordPartial j H) y +
        coordPartial i (fun z ↦ g z j) y) (h t) =
      coordPartial i (fun y ↦ coordPartial k (coordPartial j H) y +
        coordPartial k (fun z ↦ g z j) y) (h t) :=
    fun _ i j k ↦ by
      have hi : i = 0 := Subsingleton.elim _ _; have hk : k = 0 := Subsingleton.elim _ _
      subst hi; subst hk; rfl
  have hSchwarz : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ∀ i j k : Fin 1,
      coordPartial k (fun y ↦ coordPartial i (coordPartial j H) y +
        coordPartial i (fun z ↦ g z j) y) (h t) =
      coordPartial i (fun y ↦ coordPartial k (coordPartial j H) y +
        coordPartial k (fun z ↦ g z j) y) (h t) :=
    fun t _ ↦ hSchwarz_all t
  have hH_chain_all : ∀ t,
      HasDerivAt (fun s ↦ H (h s)) (∑ i : Fin 1, coordPartial i H (h t) * hDot t i) t := by
    intro t
    have hfn : (fun s ↦ H (h s)) = fun s ↦ s * s / 2 := by ext s; simp [H, h, sq]
    rw [hfn, Fin.sum_univ_one, hdH]
    simpa [h, hDot, show (1 * t + t * 1) / 2 = t * 1 by ring] using
      (((hasDerivAt_id t).fun_mul (hasDerivAt_id t)).div_const (2 : ℝ))
  have hdH_chain_all : ∀ t (i : Fin 1),
      HasDerivAt (fun s ↦ coordPartial i H (h s))
        (∑ j : Fin 1, coordPartial j (coordPartial i H) (h t) * hDot t j) t := by
    intro t i; have hi : i = 0 := Subsingleton.elim _ _; subst hi
    have hfn : (fun s ↦ coordPartial 0 H (h s)) = fun s ↦ s := by ext s; simp [hdH, h]
    rw [hfn, Fin.sum_univ_one, hH_const]
    simpa [hDot] using (show HasDerivAt (fun s : ℝ ↦ s) 1 t from hasDerivAt_id t)
  have hg_chain_all : ∀ t (i : Fin 1),
      HasDerivAt (fun s ↦ g (h s) i) (∑ j : Fin 1, coordPartial j (fun y ↦ g y i) (h t) * hDot t j)
        t := by
    intro t i
    rw [Fin.sum_univ_one, show (fun y ↦ g y i) = fun _ ↦ (0 : ℝ) from rfl,
      coordPartial_const, zero_mul]
    exact hasDerivAt_const t (0 : ℝ)
  have hpsi_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ∀ i : Fin 1,
      HasDerivAt (fun s ↦ ψ s i) ((0 : Fin 1 → bgSubalg) i) t :=
    fun _ _ _ ↦ hasDerivAt_const _ ψ₀
  have hpsiBar_deriv_all : ∀ t (i : Fin 1),
      HasDerivAt (fun s ↦ psiBar s i) (psiBarDot t i) t :=
    fun t _ ↦ by simpa [psiBar, psiBarDot] using (hasDerivAt_id t).smul_const psiBar₀
  have hψ_odd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ∀ i : Fin 1, ψ t i ∈ 𝒜 1 :=
    fun _ _ _ ↦ hψ₀_odd
  have hpb_odd_all : ∀ t (i : Fin 1), psiBar t i ∈ 𝒜 1 :=
    fun t _ ↦ (𝒜 1).smul_mem t hpb₀_odd
  have hpb_odd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ∀ i : Fin 1, psiBar t i ∈ 𝒜 1 :=
    fun t _ ↦ hpb_odd_all t
  have hpbDot_odd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ∀ i : Fin 1, psiBarDot t i ∈ 𝒜 1 :=
    fun _ _ _ ↦ hpb₀_odd
  have hint_fac : IntervalIntegrable
      (factorizedAdjointSusyLagrangian H g 1 h hDot hHat ψ psiBar psiBarDot) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    have hcont : (factorizedAdjointSusyLagrangian H g 1 h hDot hHat ψ psiBar psiBarDot) =
        fun s ↦ algebraMap ℝ bgSubalg (1 * (1 - (-s + 0)) - 1 * 1 ^ 2 - 1 / 1 * (1 - 0) * s) +
          ψ₀ * (-(psiBar₀) + (1 : ℝ) • (s • psiBar₀)) := by
      funext s; simp only [factorizedAdjointSusyLagrangian_apply, Fin.sum_univ_one,
        forwardNoise_apply, langevinDrift_apply, revAdjointFrechetOp_apply, g, Pi.zero_apply, hdH,
        h, hDot, hHat, ψ, psiBar, psiBarDot, hH_const, coordPartial_const, add_zero]
    rw [hcont]
    exact ((continuous_algebraMap ℝ bgSubalg).comp
      (((continuous_const.mul (continuous_const.sub (continuous_id.neg.add continuous_const))).sub
        continuous_const).sub (continuous_const.mul continuous_id))).add
      (continuous_const.mul (continuous_const.add
        ((continuous_const_smul (1 : ℝ)).comp (continuous_id.smul continuous_const))))
  have hint_adj : IntervalIntegrable
      (adjointSusyLagrangian H g 1 h hDot hHat ψ 0 psiBar) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    have hcont : (adjointSusyLagrangian H g 1 h hDot hHat ψ 0 psiBar) =
        fun s ↦ algebraMap ℝ bgSubalg s - (s • psiBar₀) * ((1 : ℝ) • ψ₀) := by
      funext s; simp only [adjointSusyLagrangian_apply, Fin.sum_univ_one, forwardNoise_apply,
        langevinDrift_apply, adjointTransposeFrechetOp_apply, g, Pi.zero_apply, hdH, h,
        hDot, hHat, ψ, psiBar, hH_const, coordPartial_const, add_zero, one_mul, mul_one, pow_two,
        zero_add]; congr 2; ring
    rw [hcont]
    exact ((continuous_algebraMap ℝ bgSubalg).comp continuous_id).sub
      ((continuous_id.smul continuous_const).mul continuous_const)
  have hint_ps1 : IntervalIntegrable
      (ps1VariationAdjointSusy H g 1 h hDot 0 hHat 0 ψ 0 psiBar psiBarDot ε) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    have hfn : ps1VariationAdjointSusy H g 1 h hDot 0 hHat 0 ψ 0 psiBar psiBarDot ε =
        fun t ↦ (1 * t + t * 1) • (ε * psiBar₀) := by
      funext t
      have hd1 := ps1VariationAdjointSusy_eq_deriv (T := 1) one_ne_zero (hDDot := 0)
        (hHat := hHat) (hHatDot := 0) (ψ := ψ) (ψDot := 0) (psiBar := psiBar)
        (psiBarDot := psiBarDot) ε hε_odd (hpb_odd_all t) (hH1_all t) (hg1_all t) (hHessSymm_all t)
        (hSchwarz_all t) (fun _ ↦ hasDerivAt_const _ _) (fun _ ↦ hasDerivAt_const _ _)
        (hdH_chain_all t) (hg_chain_all t) (hpsiBar_deriv_all t)
      have hd2 : HasDerivAt (fun s ↦ ε * ∑ i : Fin 1, psiBar s i *
          algebraMap ℝ bgSubalg (forwardNoise H g h hDot s i - 1 * hHat s i))
          ((1 * t + t * 1) • (ε * psiBar₀)) t := by
        have hfeq : (fun s ↦ ε * ∑ i : Fin 1, psiBar s i *
            algebraMap ℝ bgSubalg (forwardNoise H g h hDot s i - 1 * hHat s i)) =
            fun s ↦ (s * s) • (ε * psiBar₀) := by
          funext s
          simp only [Fin.sum_univ_one, psiBar, forwardNoise_apply, langevinDrift_apply, g,
            Pi.zero_apply, add_zero, hDot, hdH, h, hHat, one_mul, sub_neg_eq_add,
            add_sub_cancel_left]
          rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_smul, mul_smul_comm]
        rw [hfeq]
        exact ((hasDerivAt_id t).fun_mul (hasDerivAt_id t)).smul_const (ε * psiBar₀)
      exact hd1.unique hd2
    rw [hfn]
    exact ((continuous_const.mul continuous_id).add
      (continuous_id.mul continuous_const)).smul continuous_const
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact factorizedAdjointSusyAction_eq_adjointSusyAction_add_sub H g 1 1 h hDot hHat ψ 0 psiBar
      psiBarDot hψ_odd hpb_odd hpbDot_odd (fun t _ ↦ hH_chain_all t) hpsi_deriv
      (fun t _ ↦ hpsiBar_deriv_all t) hint_fac hint_adj
  · exact ps1VariationAdjointSusyAction_eq_sub one_ne_zero 1 ε hε_odd hpb_odd hH1 hg1 hHessSymm
      hSchwarz (fun _ _ _ ↦ hasDerivAt_const _ _) (fun _ _ _ ↦ hasDerivAt_const _ _)
      (fun t _ ↦ hdH_chain_all t) (fun t _ ↦ hg_chain_all t) (fun t _ ↦ hpsiBar_deriv_all t)
      hint_ps1
  · have hint_ps2 : IntervalIntegrable
        (ps2VariationAdjointSusy H g 1 h hDot hHat 0 ψ 0 psiBar psiBarDot ε) volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      have hfn : ps2VariationAdjointSusy H g 1 h hDot hHat 0 ψ 0 psiBar psiBarDot ε =
          fun _ ↦ ε * psiBar₀ := by
        funext t
        have hd := ps2_adjoint_algebra (T := 1) one_ne_zero h hDot hHat 0 ψ 0 psiBar psiBarDot ε t
          hε_odd (hpb_odd_all t) (hH1_all t) (hg1_all t) (hHessSymm_all t) (hSchwarz_all t)
        rw [Fin.sum_univ_one] at hd
        change _ = ε * algebraMap ℝ bgSubalg 1 *
          (psiBar₀ * algebraMap ℝ bgSubalg 1 + (t • psiBar₀) * algebraMap ℝ bgSubalg 0) at hd
        rw [map_one, map_zero, mul_one, mul_zero, add_zero, mul_one] at hd
        exact hd
      rw [hfn]; exact continuous_const
    exact ps2VariationAdjointSusyAction_eq_sub one_ne_zero 1 ε hε_odd hpb_odd hH1 hg1 hHessSymm
      hSchwarz (fun _ _ _ ↦ hasDerivAt_const _ _) (fun t _ ↦ hpsiBar_deriv_all t) hint_ps2
  · rw [Fin.sum_univ_one, Fin.sum_univ_one]
    change ε * algebraMap ℝ bgSubalg 1 * ((1 : ℝ) • psiBar₀ * algebraMap ℝ bgSubalg 1) -
      ε * algebraMap ℝ bgSubalg 1 * ((0 : ℝ) • psiBar₀ * algebraMap ℝ bgSubalg 1) ≠ 0
    rw [one_smul, zero_smul, zero_mul, map_one, mul_one, mul_one, mul_zero, sub_zero]
    exact hεpb

end BanachWitness

end Papers.arxiv_2101_08766
