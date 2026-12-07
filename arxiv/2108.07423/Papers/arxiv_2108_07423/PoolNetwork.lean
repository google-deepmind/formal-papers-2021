module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludovic Righetti, Jonas Buchli, Auke J.
   Ijspeert, "Slow-fast dynamics of strongly coupled adaptive frequency oscillators",
   arXiv:2108.07423, https://arxiv.org/abs/2108.07423, DOI: https://doi.org/10.1137/20m1357755.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SingularPerturbation.Asymptotics
public import PaperLib.Dynamics.SingularPerturbation.Basic
public import PaperLib.Dynamics.SingularPerturbation.Charts
public import PaperLib.Dynamics.SingularPerturbation.Persistence
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Pool of $N$ Coupled Adaptive Frequency Oscillators with Negative Feedback

Formalization of Sections 4.1 and 4.3 of Ludovic Righetti, Jonas Buchli, and Auke J. Ijspeert,
*Slow-fast dynamics of strongly coupled adaptive frequency oscillators* (`arXiv:2108.07423`,
DOI `10.1137/20m1357755`):

1. **General $N$-oscillator pool ODE and Remark 1** (`poolError`, `poolPhaseField`,
   `pool_perfect_reconstruction_remark`): negative-feedback coupled system of $N$ adaptive
   frequency-amplitude oscillators and exact global reconstruction for $M \ge N$ oscillators.
2. **Slow-fast system in $\mathbb{R}^{3N+1}$** (`poolNetworkError`, `poolNetworkFast`,
   `poolNetworkSlow`, `finrank_poolNetwork_phaseSpace`,
   `hasDerivAt_poolPhaseField_iff_poolNetwork`, `hasDerivAt_poolNetwork_slow_iff_fast`):
   coordinate change $\Omega_i = \phi_i - \omega_i$ with $K = \epsilon^{-1}$.
3. **Hyperbolic slow manifolds and Theorem 3** (`poolNetworkPiGraph`, `poolNetworkPiResidual`,
   `poolNetworkPiEigval`, `poolNetworkPiFirstOrder`, `poolNetworkStableSubspace`,
   `poolNetworkUnstableSubspace`, `poolNetwork_fderiv_fast_at_pi`,
   `poolNetwork_spectral_splitting`, `poolNetwork_pi_reduced_alpha_deriv`,
   `poolNetwork_pi_slowFlow_tracking`, `poolNetwork_slowManifold_theorem`,
   `poolNetwork_exists_infinitely_many_slowManifolds`): diagonal fast Jacobian, attracting /
   repelling / saddle persistence via Fenichel persistence
   (`Dynamics.fenichel_slowManifold_persistence`), $O(\epsilon^2)$ Taylor expansion,
   $O(|\epsilon|)$-tangent local stable/unstable invariant manifolds along coordinate eigenspaces,
   uniform-$\epsilon_1$ infinite disjoint families, and repaired $O(\epsilon)$ slow-flow tracking.
4. **Non-hyperbolic zero-error locus and $N = 3$ witnesses**
   (`poolNetwork_fderiv_fast_at_errorZero`, `poolNetwork_errorZero_spectrum`,
   `poolNetwork_errorZero_eigenvector`, `poolNetwork_errorZero_not_normallyHyperbolic`,
   `poolNetwork_errorZero_not_nilpotent`, `poolNetwork_threeOsc_witnesses`): rank-one fast
   Jacobian, exact spectrum $\{0, -\sum_i \alpha_i \sin^2(\Omega_i + \omega_i)\}$ for $N \ge 2$,
   explicit eigenvector, non-hyperbolicity, non-nilpotency, and $N = 3$ Fig. 10 witnesses.

All declarations in this module—including the persistence theorems proved via
`Dynamics.fenichel_slowManifold_persistence` from
`PaperLib.Dynamics.SingularPerturbation.Persistence`—depend only on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* Source: `pooloscill.tex` (`arXiv:2108.07423`, Sections 4.1 and
  4.3, lines 613–629 and 717–776): Remark 1, Eqs. (58)–(61), Theorem 3,
  Section 4.3.2, and Figure 10.
* Formalization note: line 744 repeats the unshifted slow-flow integration constant
  $\Omega_i(t) = k_i \pi + \Omega_i(0) e^{-\lambda t} + O(\epsilon)$ and
  $\omega_i(t) = -\Omega_i(0) e^{-\lambda t} + O(\epsilon)$ (false at $t = 0$ when $k_i \ne 0$).
  `poolNetwork_pi_slowFlow_tracking` proves the repaired shifted formula.
-/

public section

namespace Papers.arxiv_2108_07423

open Set Filter Topology Metric Asymptotics Dynamics

/-! ### Private arithmetic, projection, and shift-symmetry helpers -/

private lemma zpow_neg_one_mul_self (k : ℤ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  rw [← mul_zpow]; norm_num
private lemma zpow_neg_one_add_one (k : ℤ) : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]; ring
private lemma zpow_neg_one_add (a b : ℤ) : (-1 : ℝ) ^ (a + b) = (-1 : ℝ) ^ a * (-1 : ℝ) ^ b :=
  zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0) a b
private lemma zpow_neg_one_add_two_mul (k m : ℤ) : (-1 : ℝ) ^ (k + 2 * m) = (-1 : ℝ) ^ k := by
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul]; norm_num
private lemma contDiff_coord {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f : E → Fin N → ℝ} (hf : ContDiff ℝ n f) (i : Fin N) :
    ContDiff ℝ n (fun x ↦ f x i) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).contDiff.of_le le_top).comp hf
private lemma hasDerivAt_net_fst {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F} {a : E} {b : F} {t : ℝ}
    (h : HasDerivAt (fun s ↦ (f s, g s)) (a, b) t) : HasDerivAt f a t :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt t h
private lemma hasDerivAt_net_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F} {a : E} {b : F} {t : ℝ}
    (h : HasDerivAt (fun s ↦ (f s, g s)) (a, b) t) : HasDerivAt g b t :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt t h
private def shiftNetOmega {N : ℕ} (c : ℝ) (y : (Fin N → ℝ) × (Fin N → ℝ) × ℝ) :
    (Fin N → ℝ) × (Fin N → ℝ) × ℝ := (fun i ↦ y.1 i + c, y.2.1, y.2.2)
private lemma contDiff_shiftNetOmega {N : ℕ} (c : ℝ) : ContDiff ℝ ⊤ (shiftNetOmega (N := N) c) :=
  (contDiff_fst.add contDiff_const).prodMk contDiff_snd
private def shiftNetOmegaHomeomorph {N : ℕ} (c : ℝ) :
    ((Fin N → ℝ) × (Fin N → ℝ) × ℝ) ≃ₜ ((Fin N → ℝ) × (Fin N → ℝ) × ℝ) where
  toFun := shiftNetOmega c; invFun := shiftNetOmega (-c)
  left_inv y := by ext <;> simp [shiftNetOmega]
  right_inv y := by ext <;> simp [shiftNetOmega]
  continuous_toFun := (contDiff_shiftNetOmega c).continuous
  continuous_invFun := (contDiff_shiftNetOmega (-c)).continuous
private lemma hasFDerivAt_shiftNetOmega {N : ℕ} (c : ℝ) (y : (Fin N → ℝ) × (Fin N → ℝ) × ℝ) :
    HasFDerivAt (shiftNetOmega c)
      (ContinuousLinearMap.id ℝ ((Fin N → ℝ) × (Fin N → ℝ) × ℝ)) y := by
  refine (((hasFDerivAt_fst (𝕜 := ℝ) (p := y)).add_const (fun _ : Fin N ↦ c)).prodMk
    (hasFDerivAt_snd (𝕜 := ℝ) (p := y))).congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨a, b, d⟩; simp
private lemma shiftNetOmega_neg_cancel {N : ℕ} (c : ℝ) (y : (Fin N → ℝ) × (Fin N → ℝ) × ℝ) :
    shiftNetOmega (-c) (shiftNetOmega c y) = y := by ext <;> simp [shiftNetOmega]
private lemma dist_shiftNetOmega {N : ℕ} (c : ℝ) (y₁ y₂ : (Fin N → ℝ) × (Fin N → ℝ) × ℝ) :
    dist (shiftNetOmega c y₁) (shiftNetOmega c y₂) = dist y₁ y₂ := by
  simp only [shiftNetOmega, Prod.dist_eq]
  rw [show (fun i ↦ y₁.1 i + c) = y₁.1 + fun _ ↦ c from rfl,
    show (fun i ↦ y₂.1 i + c) = y₂.1 + fun _ ↦ c from rfl, dist_add_right]

/-! ### Section 4.1: General $N$-oscillator pool ODE and Remark 1 -/

section PoolPhaseSystem

/-- Negative-feedback error signal $F(t) = I(t) - \sum_{i=1}^N \alpha_i \cos\phi_i$ for a pool
of $N$ adaptive frequency-amplitude oscillators. -/
@[expose] noncomputable def poolError (I : ℝ → ℝ) {N : ℕ} (φ α : Fin N → ℝ) (t : ℝ) : ℝ :=
  I t - ∑ i, α i * Real.cos (φ i)

lemma poolError_def (I : ℝ → ℝ) {N : ℕ} (φ α : Fin N → ℝ) (t : ℝ) :
    poolError I φ α t = I t - ∑ i, α i * Real.cos (φ i) := rfl

@[simp, grind =] lemma poolError_apply (I : ℝ → ℝ) {N : ℕ} (φ α : Fin N → ℝ) (t : ℝ) :
    poolError I φ α t = I t - ∑ i, α i * Real.cos (φ i) := rfl

/-- Phase-space vector field for a pool of $N$ adaptive frequency oscillators coupled through
negative feedback on $(\phi, \omega, \alpha) \in (\mathrm{Fin}\,N \to \mathbb{R})^3$. -/
@[expose] noncomputable def poolPhaseField (I : ℝ → ℝ) {N : ℕ} (lam K eta t : ℝ)
    (s : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :
    (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) :=
  let F := poolError I s.1 s.2.2 t
  (fun i ↦ lam * s.2.1 i - K * F * Real.sin (s.1 i),
    fun i ↦ -K * F * Real.sin (s.1 i), fun i ↦ eta * F * Real.cos (s.1 i))

lemma poolPhaseField_def (I : ℝ → ℝ) {N : ℕ} (lam K eta t : ℝ)
    (s : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :
    poolPhaseField I lam K eta t s =
      (fun i ↦ lam * s.2.1 i - K * poolError I s.1 s.2.2 t * Real.sin (s.1 i),
        fun i ↦ -K * poolError I s.1 s.2.2 t * Real.sin (s.1 i),
        fun i ↦ eta * poolError I s.1 s.2.2 t * Real.cos (s.1 i)) := rfl

@[simp, grind =] lemma poolPhaseField_apply (I : ℝ → ℝ) {N : ℕ} (lam K eta t : ℝ)
    (φ ω α : Fin N → ℝ) :
    poolPhaseField I lam K eta t (φ, ω, α) =
      (fun i ↦ lam * ω i - K * (I t - ∑ j, α j * Real.cos (φ j)) * Real.sin (φ i),
        fun i ↦ -K * (I t - ∑ j, α j * Real.cos (φ j)) * Real.sin (φ i),
        fun i ↦ eta * (I t - ∑ j, α j * Real.cos (φ j)) * Real.cos (φ i)) := rfl

/-- Perfect reconstruction solution for a pool of $M \ge N$ oscillators driven by
$I(t) = \sum_{i=1}^N A_i \cos(\Gamma_i t + \gamma_i)$: setting $\phi_i(t) = \Gamma_i t + \gamma_i$,
$\omega_i = \Gamma_i / \lambda$, $\alpha_i = A_i$ for $i < N$ and $\alpha_i = 0$,
$\omega_i = \omega_{0,i}$, $\phi_i(t) = \lambda \omega_{0,i} t + \phi_{0,i}$ for $i \ge N$ yields
an exact global solution of `poolPhaseField` with zero feedback error. -/
theorem pool_perfect_reconstruction_remark {N M : ℕ} (hNM : N ≤ M)
    (A Γ γ : Fin N → ℝ) {lam : ℝ} (hlam : lam ≠ 0) (K eta : ℝ) (ω₀ φ₀ : Fin M → ℝ) :
    let I : ℝ → ℝ := fun t ↦ ∑ i : Fin N, A i * Real.cos (Γ i * t + γ i)
    let φ : ℝ → Fin M → ℝ := fun t i ↦
      if h : i.val < N then Γ ⟨i.val, h⟩ * t + γ ⟨i.val, h⟩ else lam * ω₀ i * t + φ₀ i
    let ω : ℝ → Fin M → ℝ := fun _ i ↦ if h : i.val < N then Γ ⟨i.val, h⟩ / lam else ω₀ i
    let α : ℝ → Fin M → ℝ := fun _ i ↦ if h : i.val < N then A ⟨i.val, h⟩ else 0
    ∀ t : ℝ, (∑ i : Fin M, α t i * Real.cos (φ t i)) = I t ∧
      poolError I (φ t) (α t) t = 0 ∧
      HasDerivAt (fun s ↦ (φ s, ω s, α s)) (poolPhaseField I lam K eta t (φ t, ω t, α t)) t := by
  intro I φ ω α t
  have hsum : (∑ i : Fin M, α t i * Real.cos (φ t i)) = I t := by
    have hsplit : (∑ i : Fin M, α t i * Real.cos (φ t i)) =
        ∑ i ∈ Finset.univ.filter (fun j : Fin M ↦ j.val < N), α t i * Real.cos (φ t i) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
      simp [α, show ¬ i.val < N by simpa using hi]
    rw [hsplit]
    exact Finset.sum_bij (fun i hi ↦ (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin N))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := N)) h))
      (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hNM⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      (fun i hi ↦ by simp [α, φ, (Finset.mem_filter.mp hi).2])
  have herr : poolError I (φ t) (α t) t = 0 := by rw [poolError_apply, hsum, sub_self]
  have hφ_deriv : HasDerivAt φ
      (fun i ↦ lam * ω t i - K * poolError I (φ t) (α t) t * Real.sin (φ t i)) t := by
    rw [hasDerivAt_pi]; intro i; rw [herr, mul_zero, zero_mul, sub_zero]
    by_cases hlt : i.val < N
    · rw [show (fun s ↦ φ s i) = fun s ↦ Γ ⟨i.val, hlt⟩ * s + γ ⟨i.val, hlt⟩ by
          ext s; simp [φ, hlt],
        show lam * ω t i = Γ ⟨i.val, hlt⟩ by simp [ω, hlt, mul_div_cancel₀ _ hlam]]
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (Γ ⟨i.val, hlt⟩)).add_const _
    · rw [show (fun s ↦ φ s i) = fun s ↦ lam * ω₀ i * s + φ₀ i by ext s; simp [φ, hlt],
        show lam * ω t i = lam * ω₀ i by simp [ω, hlt]]
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (lam * ω₀ i)).add_const _
  have hω_deriv : HasDerivAt ω (fun i ↦ -K * poolError I (φ t) (α t) t * Real.sin (φ t i)) t := by
    rw [hasDerivAt_pi]; intro i
    simpa only [herr, mul_zero, zero_mul] using hasDerivAt_const t (ω t i)
  have hα_deriv : HasDerivAt α (fun i ↦ eta * poolError I (φ t) (α t) t * Real.cos (φ t i)) t := by
    rw [hasDerivAt_pi]; intro i
    simpa only [herr, mul_zero, zero_mul] using hasDerivAt_const t (α t i)
  exact ⟨hsum, herr, by
    simpa only [poolPhaseField_def] using hφ_deriv.prodMk (hω_deriv.prodMk hα_deriv)⟩

end PoolPhaseSystem

/-! ### Section 4.3: Slow-fast $N$-oscillator network in $\mathbb{R}^{3N+1}$ -/

section PoolNetworkDefs

/-- Feedback error signal $I(\theta) - \sum_{j=1}^N \alpha_j \cos(\Omega_j + \omega_j)$ in
slow-fast coordinates $(\omega, (\Omega, \alpha, \theta))$. -/
@[expose] noncomputable def poolNetworkError (I : ℝ → ℝ) {N : ℕ} (ω Ω α : Fin N → ℝ) (θ : ℝ) : ℝ :=
  I θ - ∑ j, α j * Real.cos (Ω j + ω j)
lemma poolNetworkError_def (I : ℝ → ℝ) {N : ℕ} (ω Ω α : Fin N → ℝ) (θ : ℝ) :
    poolNetworkError I ω Ω α θ = I θ - ∑ j, α j * Real.cos (Ω j + ω j) := rfl
@[simp, grind =] lemma poolNetworkError_apply (I : ℝ → ℝ) {N : ℕ} (ω Ω α : Fin N → ℝ) (θ : ℝ) :
    poolNetworkError I ω Ω α θ = I θ - ∑ j, α j * Real.cos (Ω j + ω j) := rfl

/-- Fast component $f_i(\omega, (\Omega, \alpha, \theta), \epsilon) =
-\sin(\Omega_i + \omega_i) (I(\theta) - \sum_j \alpha_j \cos(\Omega_j + \omega_j))$ of the
$N$-oscillator pool slow-fast system. -/
@[expose] noncomputable def poolNetworkFast (I : ℝ → ℝ) {N : ℕ} :
    (Fin N → ℝ) → ((Fin N → ℝ) × (Fin N → ℝ) × ℝ) → ℝ → (Fin N → ℝ) :=
  fun ω y _ i ↦ -Real.sin (y.1 i + ω i) * poolNetworkError I ω y.1 y.2.1 y.2.2
lemma poolNetworkFast_def (I : ℝ → ℝ) {N : ℕ} : poolNetworkFast (N := N) I =
    fun ω y _ i ↦ -Real.sin (y.1 i + ω i) * poolNetworkError I ω y.1 y.2.1 y.2.2 := rfl
@[simp, grind =] lemma poolNetworkFast_apply (I : ℝ → ℝ) {N : ℕ} (ω Ω α : Fin N → ℝ)
    (θ ε : ℝ) (i : Fin N) :
    poolNetworkFast I ω (Ω, α, θ) ε i =
      -Real.sin (Ω i + ω i) * (I θ - ∑ j, α j * Real.cos (Ω j + ω j)) := rfl

/-- Slow component $g(\omega, (\Omega, \alpha, \theta), \epsilon) =
((\lambda \omega_i)_i,\, (\eta \cos(\Omega_i + \omega_i) E)_i,\, 1)$ of the $N$-oscillator pool
slow-fast system. -/
@[expose] noncomputable def poolNetworkSlow (I : ℝ → ℝ) {N : ℕ} (lam eta : ℝ) :
    (Fin N → ℝ) → ((Fin N → ℝ) × (Fin N → ℝ) × ℝ) → ℝ → ((Fin N → ℝ) × (Fin N → ℝ) × ℝ) :=
  fun ω y _ ↦
    (fun i ↦ lam * ω i,
      fun i ↦ eta * Real.cos (y.1 i + ω i) * poolNetworkError I ω y.1 y.2.1 y.2.2, 1)
lemma poolNetworkSlow_def (I : ℝ → ℝ) {N : ℕ} (lam eta : ℝ) :
    poolNetworkSlow (N := N) I lam eta =
      fun ω y _ ↦ (fun i ↦ lam * ω i,
        fun i ↦ eta * Real.cos (y.1 i + ω i) * poolNetworkError I ω y.1 y.2.1 y.2.2, 1) := rfl
@[simp, grind =] lemma poolNetworkSlow_apply (I : ℝ → ℝ) {N : ℕ} (lam eta : ℝ)
    (ω Ω α : Fin N → ℝ) (θ ε : ℝ) :
    poolNetworkSlow I lam eta ω (Ω, α, θ) ε =
      (fun i ↦ lam * ω i,
        fun i ↦ eta * Real.cos (Ω i + ω i) * (I θ - ∑ j, α j * Real.cos (Ω j + ω j)), 1) := rfl

/-- The full state space $(\mathrm{Fin}\,N \to \mathbb{R}) \times ((\mathrm{Fin}\,N \to
\mathbb{R}) \times (\mathrm{Fin}\,N \to \mathbb{R}) \times \mathbb{R})$ has dimension $3N + 1$. -/
theorem finrank_poolNetwork_phaseSpace (N : ℕ) :
    Module.finrank ℝ ((Fin N → ℝ) × ((Fin N → ℝ) × (Fin N → ℝ) × ℝ)) = 3 * N + 1 := by
  simp only [Module.finrank_prod, Module.finrank_pi, Module.finrank_self, Fintype.card_fin]; omega

/-- Exact coordinate-change equivalence ($\Omega_i = \phi_i - \omega_i$, $K = \epsilon^{-1}$)
between solutions of `poolPhaseField` and solutions of
`Dynamics.slowFastField (poolNetworkFast I) (poolNetworkSlow I lam eta) ε`. -/
theorem hasDerivAt_poolPhaseField_iff_poolNetwork {I : ℝ → ℝ} {N : ℕ} {lam eta ε t : ℝ}
    {φ ω α : ℝ → Fin N → ℝ} :
    HasDerivAt (fun s ↦ (φ s, ω s, α s))
        (poolPhaseField I lam ε⁻¹ eta t (φ t, ω t, α t)) t ↔
      HasDerivAt (fun s ↦ (ω s, (φ s - ω s, α s, s)))
        (slowFastField (poolNetworkFast I) (poolNetworkSlow I lam eta) ε
          (ω t, (φ t - ω t, α t, t))) t := by
  have hcancel : ∀ i : Fin N, (φ t - ω t) i + ω t i = φ t i := fun i ↦ sub_add_cancel _ _
  have herr_eq : poolNetworkError I (ω t) (φ t - ω t) (α t) t = poolError I (φ t) (α t) t := by
    simp [poolNetworkError, poolError]
  constructor
  · intro h
    have hφ := hasDerivAt_net_fst h; have hω := hasDerivAt_net_fst (hasDerivAt_net_snd h)
    refine HasDerivAt.prodMk ?_
      (HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ (hasDerivAt_id' t)))
    · convert hω using 1; ext i
      simp only [Pi.smul_apply, smul_eq_mul, poolNetworkFast_def, hcancel, herr_eq]; ring
    · convert hφ.fun_sub hω using 1; ext i; simp only [Pi.sub_apply]; ring
    · convert hasDerivAt_net_snd (hasDerivAt_net_snd h) using 1; ext i
      simp only [hcancel, herr_eq]; ring
  · intro h
    have hω := hasDerivAt_net_fst h
    have hsum := (hasDerivAt_net_fst (hasDerivAt_net_snd h)).fun_add hω
    rw [show (fun s ↦ φ s - ω s + ω s) = φ by ext s i; exact sub_add_cancel _ _] at hsum
    refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ ?_)
    · convert hsum using 1; ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, poolNetworkFast_def, hcancel, herr_eq]
      ring
    · convert hω using 1; ext i
      simp only [Pi.smul_apply, smul_eq_mul, poolNetworkFast_def, hcancel, herr_eq]; ring
    · convert hasDerivAt_net_fst (hasDerivAt_net_snd (hasDerivAt_net_snd h)) using 1; ext i
      simp only [hcancel, herr_eq]; ring

/-- Time-rescaling equivalence ($t = \epsilon \tau$, $\epsilon \neq 0$) between the slow-time
and fast-time $N$-oscillator pool systems. -/
theorem hasDerivAt_poolNetwork_slow_iff_fast {I : ℝ → ℝ} {N : ℕ} {lam eta ε τ : ℝ} (hε : ε ≠ 0)
    {ω : ℝ → Fin N → ℝ} {y : ℝ → (Fin N → ℝ) × (Fin N → ℝ) × ℝ} :
    HasDerivAt (fun t ↦ (ω t, y t))
        (slowFastField (poolNetworkFast I) (poolNetworkSlow I lam eta) ε (ω (ε * τ), y (ε * τ)))
        (ε * τ) ↔
      HasDerivAt (fun s ↦ (ω (ε * s), y (ε * s)))
        (slowFastRescale (poolNetworkFast I) (poolNetworkSlow I lam eta) ε (ω (ε * τ), y (ε * τ)))
        τ :=
  hasDerivAt_slowFastField_iff_slowFastRescale hε

end PoolNetworkDefs

/-! ### Section 4.3.1: Hyperbolic critical manifolds, diagonal Jacobian, and Theorem 3 -/

section HyperbolicPoolManifolds

/-- Critical branch graph $h_{\pi,k}(\Omega, \alpha, \theta)_i = k_i \pi - \Omega_i$. -/
@[expose] noncomputable def poolNetworkPiGraph {N : ℕ} (k : Fin N → ℤ)
    (y : (Fin N → ℝ) × (Fin N → ℝ) × ℝ) : Fin N → ℝ :=
  fun i ↦ k i * Real.pi - y.1 i

lemma poolNetworkPiGraph_def {N : ℕ} (k : Fin N → ℤ) : poolNetworkPiGraph k =
    fun y : (Fin N → ℝ) × (Fin N → ℝ) × ℝ ↦ fun i ↦ k i * Real.pi - y.1 i := rfl

@[simp, grind =] lemma poolNetworkPiGraph_apply {N : ℕ} (k : Fin N → ℤ)
    (Ω α : Fin N → ℝ) (θ : ℝ) (i : Fin N) :
    poolNetworkPiGraph k (Ω, α, θ) i = k i * Real.pi - Ω i := rfl

/-- Critical feedback residual $R_k(\alpha, \theta) = I(\theta) - \sum_{j=1}^N (-1)^{k_j} \alpha_j$
on the critical manifold $\Omega_j + \omega_j = k_j \pi$. -/
@[expose] noncomputable def poolNetworkPiResidual (I : ℝ → ℝ) {N : ℕ} (k : Fin N → ℤ)
    (α : Fin N → ℝ) (θ : ℝ) : ℝ :=
  I θ - ∑ j, (-1 : ℝ) ^ (k j) * α j

lemma poolNetworkPiResidual_def (I : ℝ → ℝ) {N : ℕ} (k : Fin N → ℤ) (α : Fin N → ℝ) (θ : ℝ) :
    poolNetworkPiResidual I k α θ = I θ - ∑ j, (-1 : ℝ) ^ (k j) * α j := rfl

@[simp, grind =] lemma poolNetworkPiResidual_apply (I : ℝ → ℝ) {N : ℕ} (k : Fin N → ℤ)
    (α : Fin N → ℝ) (θ : ℝ) :
    poolNetworkPiResidual I k α θ = I θ - ∑ j, (-1 : ℝ) ^ (k j) * α j := rfl

/-- Fast Jacobian eigenvalue $\mu_i = -(-1)^{k_i} (I(\theta) - \sum_{j=1}^N (-1)^{k_j} \alpha_j)$
on $\Omega_j + \omega_j = k_j \pi$. -/
@[expose] noncomputable def poolNetworkPiEigval (I : ℝ → ℝ) {N : ℕ} (k : Fin N → ℤ)
    (α : Fin N → ℝ) (θ : ℝ) (i : Fin N) : ℝ :=
  -((-1 : ℝ) ^ (k i)) * poolNetworkPiResidual I k α θ

lemma poolNetworkPiEigval_def (I : ℝ → ℝ) {N : ℕ} (k : Fin N → ℤ) (α : Fin N → ℝ) (θ : ℝ) :
    poolNetworkPiEigval I k α θ =
      fun i ↦ -((-1 : ℝ) ^ (k i)) * poolNetworkPiResidual I k α θ := rfl

@[simp, grind =] lemma poolNetworkPiEigval_apply (I : ℝ → ℝ) {N : ℕ} (k : Fin N → ℤ)
    (α : Fin N → ℝ) (θ : ℝ) (i : Fin N) :
    poolNetworkPiEigval I k α θ i =
      -((-1 : ℝ) ^ (k i)) * (I θ - ∑ j, (-1 : ℝ) ^ (k j) * α j) := rfl

/-- First-order $O(\epsilon)$ graph coefficient $h_{1,k}(\Omega, \alpha, \theta)_i =
(k_i \pi - \Omega_i) \frac{\lambda (-1)^{k_i}}{I(\theta) - \sum_j (-1)^{k_j} \alpha_j}$. -/
@[expose] noncomputable def poolNetworkPiFirstOrder (I : ℝ → ℝ) {N : ℕ} (lam : ℝ) (k : Fin N → ℤ)
    (y : (Fin N → ℝ) × (Fin N → ℝ) × ℝ) : Fin N → ℝ :=
  fun i ↦ (k i * Real.pi - y.1 i) * (lam * (-1 : ℝ) ^ (k i) / poolNetworkPiResidual I k y.2.1 y.2.2)

lemma poolNetworkPiFirstOrder_def (I : ℝ → ℝ) {N : ℕ} (lam : ℝ) (k : Fin N → ℤ) :
    poolNetworkPiFirstOrder I lam k = fun y i ↦ (k i * Real.pi - y.1 i) *
      (lam * (-1 : ℝ) ^ (k i) / poolNetworkPiResidual I k y.2.1 y.2.2) := rfl

@[simp, grind =] lemma poolNetworkPiFirstOrder_apply (I : ℝ → ℝ) {N : ℕ} (lam : ℝ) (k : Fin N → ℤ)
    (Ω α : Fin N → ℝ) (θ : ℝ) (i : Fin N) :
    poolNetworkPiFirstOrder I lam k (Ω, α, θ) i = (k i * Real.pi - Ω i) *
      (lam * (-1 : ℝ) ^ (k i) / (I θ - ∑ j, (-1 : ℝ) ^ (k j) * α j)) := rfl

/-- Coordinate stable eigensubspace spanned by standard basis vectors $e_i$ with $\mu_i < 0$. -/
@[expose] noncomputable def poolNetworkStableSubspace (I : ℝ → ℝ) {N : ℕ} (k : Fin N → ℤ)
    (α : Fin N → ℝ) (θ : ℝ) : Submodule ℝ (Fin N → ℝ) :=
  Submodule.span ℝ ((Pi.basisFun ℝ (Fin N)) '' {i : Fin N | poolNetworkPiEigval I k α θ i < 0})

lemma poolNetworkStableSubspace_def (I : ℝ → ℝ) {N : ℕ} (k : Fin N → ℤ)
    (α : Fin N → ℝ) (θ : ℝ) :
    poolNetworkStableSubspace I k α θ = Submodule.span ℝ
      ((Pi.basisFun ℝ (Fin N)) '' {i : Fin N | poolNetworkPiEigval I k α θ i < 0}) := rfl

/-- Coordinate unstable eigensubspace spanned by standard basis vectors $e_i$ with $\mu_i > 0$. -/
@[expose] noncomputable def poolNetworkUnstableSubspace (I : ℝ → ℝ) {N : ℕ} (k : Fin N → ℤ)
    (α : Fin N → ℝ) (θ : ℝ) : Submodule ℝ (Fin N → ℝ) :=
  Submodule.span ℝ ((Pi.basisFun ℝ (Fin N)) '' {i : Fin N | 0 < poolNetworkPiEigval I k α θ i})

lemma poolNetworkUnstableSubspace_def (I : ℝ → ℝ) {N : ℕ} (k : Fin N → ℤ)
    (α : Fin N → ℝ) (θ : ℝ) :
    poolNetworkUnstableSubspace I k α θ = Submodule.span ℝ
      ((Pi.basisFun ℝ (Fin N)) '' {i : Fin N | 0 < poolNetworkPiEigval I k α θ i}) := rfl

/-- Expanded form of the $i$-th fast eigenvalue:
$\mu_i = \alpha_i + (-1)^{k_i + 1} I(\theta) + \sum_{j \ne i} \alpha_j (-1)^{k_j + k_i}$. -/
theorem poolNetworkPiEigval_eq (I : ℝ → ℝ) {N : ℕ} (k : Fin N → ℤ)
    (α : Fin N → ℝ) (θ : ℝ) (i : Fin N) :
    poolNetworkPiEigval I k α θ i =
      α i + (-1 : ℝ) ^ (k i + 1) * I θ +
        ∑ j ∈ Finset.univ.erase i, α j * (-1 : ℝ) ^ (k j + k i) := by
  rw [poolNetworkPiEigval_apply, mul_sub, Finset.mul_sum, ← Finset.add_sum_erase Finset.univ
    (fun j : Fin N ↦ -((-1 : ℝ) ^ (k i)) * ((-1 : ℝ) ^ (k j) * α j)) (Finset.mem_univ i)]
  have hdiag : -((-1 : ℝ) ^ (k i)) * ((-1 : ℝ) ^ (k i) * α i) = -α i := by
    linear_combination -α i * zpow_neg_one_mul_self (k i)
  rw [hdiag, show (∑ j ∈ Finset.univ.erase i, -((-1 : ℝ) ^ (k i)) * ((-1 : ℝ) ^ (k j) * α j)) =
      -(∑ j ∈ Finset.univ.erase i, α j * (-1 : ℝ) ^ (k j + k i)) by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [zpow_neg_one_add]; ring,
    zpow_neg_one_add_one]; ring

/-- Sign characterization for an attracting coordinate eigenvalue:
$\mu_i < 0 \iff \alpha_i < (-1)^{k_i} I(\theta) - \sum_{j \ne i} \alpha_j (-1)^{k_j + k_i}$. -/
theorem poolNetworkPiEigval_lt_zero_iff (I : ℝ → ℝ) {N : ℕ} (k : Fin N → ℤ)
    (α : Fin N → ℝ) (θ : ℝ) (i : Fin N) :
    poolNetworkPiEigval I k α θ i < 0 ↔
      α i < (-1 : ℝ) ^ (k i) * I θ -
        ∑ j ∈ Finset.univ.erase i, α j * (-1 : ℝ) ^ (k j + k i) := by
  rw [poolNetworkPiEigval_eq, zpow_neg_one_add_one]; constructor <;> intro h <;> linarith

/-- Sign characterization for a repelling coordinate eigenvalue:
$\mu_i > 0 \iff \alpha_i > (-1)^{k_i} I(\theta) - \sum_{j \ne i} \alpha_j (-1)^{k_j + k_i}$. -/
theorem poolNetworkPiEigval_gt_zero_iff (I : ℝ → ℝ) {N : ℕ} (k : Fin N → ℤ)
    (α : Fin N → ℝ) (θ : ℝ) (i : Fin N) :
    0 < poolNetworkPiEigval I k α θ i ↔
      (-1 : ℝ) ^ (k i) * I θ -
        ∑ j ∈ Finset.univ.erase i, α j * (-1 : ℝ) ^ (k j + k i) < α i := by
  rw [poolNetworkPiEigval_eq, zpow_neg_one_add_one]; constructor <;> intro h <;> linarith

private lemma poolNetworkError_contDiff {I : ℝ → ℝ} {N : ℕ} {n : WithTop ℕ∞}
    (hI : ContDiff ℝ n I) :
    ContDiff ℝ n (fun q : (Fin N → ℝ) × ((Fin N → ℝ) × (Fin N → ℝ) × ℝ) × ℝ ↦
      poolNetworkError I q.1 q.2.1.1 q.2.1.2.1 q.2.1.2.2) :=
  (hI.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_snd)))).sub
    (ContDiff.sum fun j _ ↦ (contDiff_coord
      (contDiff_fst.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_snd))) j).mul
      ((Real.contDiff_cos.of_le le_top).comp
        ((contDiff_coord (contDiff_fst.comp (contDiff_fst.comp contDiff_snd)) j).add
          (contDiff_coord contDiff_fst j))))

private lemma poolNetworkFast_contDiff {I : ℝ → ℝ} {N : ℕ} {n : WithTop ℕ∞}
    (hI : ContDiff ℝ n I) :
    ContDiff ℝ n (fun q : (Fin N → ℝ) × ((Fin N → ℝ) × (Fin N → ℝ) × ℝ) × ℝ ↦
      poolNetworkFast I q.1 q.2.1 q.2.2) := by
  rw [contDiff_pi]; intro i
  exact ((Real.contDiff_sin.of_le le_top).comp
    ((contDiff_coord (contDiff_fst.comp (contDiff_fst.comp contDiff_snd)) i).add
      (contDiff_coord contDiff_fst i))).neg.mul (poolNetworkError_contDiff hI)

private lemma poolNetworkSlow_contDiff {I : ℝ → ℝ} {N : ℕ} {n : WithTop ℕ∞}
    (hI : ContDiff ℝ n I) (lam eta : ℝ) :
    ContDiff ℝ n (fun q : (Fin N → ℝ) × ((Fin N → ℝ) × (Fin N → ℝ) × ℝ) × ℝ ↦
      poolNetworkSlow I lam eta q.1 q.2.1 q.2.2) :=
  (contDiff_pi.mpr fun i ↦ contDiff_const.mul (contDiff_coord contDiff_fst i)).prodMk
    ((contDiff_pi.mpr fun i ↦ (contDiff_const.mul ((Real.contDiff_cos.of_le le_top).comp
      ((contDiff_coord (contDiff_fst.comp (contDiff_fst.comp contDiff_snd)) i).add
        (contDiff_coord contDiff_fst i)))).mul (poolNetworkError_contDiff hI)).prodMk
      contDiff_const)

private lemma hasFDerivAt_poolNetworkFast_omega (I : ℝ → ℝ) {N : ℕ}
    (y : (Fin N → ℝ) × (Fin N → ℝ) × ℝ) (ω : Fin N → ℝ) :
    HasFDerivAt (fun ω' : Fin N → ℝ ↦ poolNetworkFast I ω' y 0)
      (ContinuousLinearMap.pi fun i : Fin N ↦
        ((-Real.cos (y.1 i + ω i) * poolNetworkError I ω y.1 y.2.1 y.2.2) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i) +
        ((-Real.sin (y.1 i + ω i)) •
          ∑ j : Fin N, (y.2.1 j * Real.sin (y.1 j + ω j)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j)) ω := by
  let proj : Fin N → (Fin N → ℝ) →L[ℝ] ℝ :=
    fun j ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j
  have herr : HasFDerivAt (fun ω' : Fin N → ℝ ↦ poolNetworkError I ω' y.1 y.2.1 y.2.2)
      (∑ j : Fin N, (y.2.1 j * Real.sin (y.1 j + ω j)) • proj j) ω := by
    have hterm : ∀ j : Fin N, HasFDerivAt (fun ω' : Fin N → ℝ ↦ y.2.1 j * Real.cos (y.1 j + ω' j))
        ((-(y.2.1 j * Real.sin (y.1 j + ω j))) • proj j) ω := fun j ↦ by
      have hc := (Real.hasDerivAt_cos (y.1 j + ω j)).comp_hasFDerivAt ω
        ((proj j).hasFDerivAt.const_add (y.1 j))
      exact (hc.const_mul (y.2.1 j)).congr_fderiv (by ext v; simp [proj]; ring)
    refine ((hasFDerivAt_const (I y.2.2) ω).sub
      (HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin N))) fun j _ ↦ hterm j)).congr_fderiv ?_
    ext v; simp [proj, Finset.sum_neg_distrib]
  rw [hasFDerivAt_pi]; intro i
  have hs := (Real.hasDerivAt_sin (y.1 i + ω i)).comp_hasFDerivAt ω
    ((proj i).hasFDerivAt.const_add (y.1 i))
  have hsin : HasFDerivAt (fun ω' : Fin N → ℝ ↦ -Real.sin (y.1 i + ω' i))
      ((-Real.cos (y.1 i + ω i)) • proj i) ω := hs.fun_neg.congr_fderiv (by ext v; simp [proj])
  refine (hsin.mul herr).congr_fderiv ?_
  ext v; simp only [proj, add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]; ring

/-- Diagonal fast Fréchet derivative on $M_{\pi,0}$: at $\omega = h_{\pi,k}(y)$,
$\mathrm{d}_\omega f(h_{\pi,k}(y), y, 0)$ acts diagonally on `Pi.basisFun ℝ (Fin N)` with
eigenvalues `poolNetworkPiEigval I k y.2.1 y.2.2 i`. -/
theorem poolNetwork_fderiv_fast_at_pi (I : ℝ → ℝ) {N : ℕ} (k : Fin N → ℤ)
    (y : (Fin N → ℝ) × (Fin N → ℝ) × ℝ) :
    DifferentiableAt ℝ (fun ω ↦ poolNetworkFast I ω y 0) (poolNetworkPiGraph k y) ∧
      (∀ v : Fin N → ℝ, ∀ i : Fin N,
        fderiv ℝ (fun ω ↦ poolNetworkFast I ω y 0) (poolNetworkPiGraph k y) v i =
          poolNetworkPiEigval I k y.2.1 y.2.2 i * v i) ∧
      (∀ i : Fin N,
        fderiv ℝ (fun ω ↦ poolNetworkFast I ω y 0) (poolNetworkPiGraph k y)
            (Pi.basisFun ℝ (Fin N) i) =
          poolNetworkPiEigval I k y.2.1 y.2.2 i • Pi.basisFun ℝ (Fin N) i) := by
  have hfd := hasFDerivAt_poolNetworkFast_omega I y (poolNetworkPiGraph k y)
  have hang : ∀ j : Fin N, y.1 j + poolNetworkPiGraph k y j = k j * Real.pi :=
    fun j ↦ by simp [poolNetworkPiGraph]
  have herr : poolNetworkError I (poolNetworkPiGraph k y) y.1 y.2.1 y.2.2 =
      poolNetworkPiResidual I k y.2.1 y.2.2 := by
    simp only [poolNetworkError_apply, poolNetworkPiResidual_apply, hang, Real.cos_int_mul_pi]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hact : ∀ v : Fin N → ℝ, ∀ i : Fin N,
      fderiv ℝ (fun ω ↦ poolNetworkFast I ω y 0) (poolNetworkPiGraph k y) v i =
        poolNetworkPiEigval I k y.2.1 y.2.2 i * v i := fun v i ↦ by
    rw [hfd.fderiv]; simp only [ContinuousLinearMap.pi_apply, add_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, hang, Real.sin_int_mul_pi,
      Real.cos_int_mul_pi, neg_zero, zero_mul, add_zero, herr, poolNetworkPiEigval_def]
  refine ⟨hfd.differentiableAt, hact, fun i ↦ ?_⟩
  ext j; rw [hact, Pi.smul_apply, smul_eq_mul, Pi.basisFun_apply]
  by_cases hij : j = i <;> simp [hij]

private lemma poolNetwork_isCritical {I : ℝ → ℝ} {N : ℕ} {k : Fin N → ℤ}
    {Us : Set ((Fin N → ℝ) × (Fin N → ℝ) × ℝ)} (hUs : IsOpen Us) :
    IsSlowFastCriticalManifold (poolNetworkFast I) Set.univ Us (poolNetworkPiGraph k) :=
  ⟨isOpen_univ, hUs, fun _ _ ↦ trivial, fun y _ ↦ by
    ext i; simp [poolNetworkFast, show y.1 i + poolNetworkPiGraph k y i = k i * Real.pi by
      simp [poolNetworkPiGraph], Real.sin_int_mul_pi]⟩

private lemma poolNetwork_pi_spectrum_prop {I : ℝ → ℝ} {N : ℕ} {k : Fin N → ℤ}
    (P : ℝ → Prop) {y : (Fin N → ℝ) × (Fin N → ℝ) × ℝ}
    (hP : ∀ i : Fin N, P (poolNetworkPiEigval I k y.2.1 y.2.2 i)) :
    DifferentiableAt ℝ (fun ω ↦ poolNetworkFast I ω y 0) (poolNetworkPiGraph k y) ∧
      ∀ z ∈ complexifiedSpectrum
        (fderiv ℝ (fun ω ↦ poolNetworkFast I ω y 0) (poolNetworkPiGraph k y)).toLinearMap,
        P z.re := by
  obtain ⟨hdiff, _, hdiag⟩ := poolNetwork_fderiv_fast_at_pi I k y
  refine ⟨hdiff, fun z hz ↦ ?_⟩
  rw [mem_complexifiedSpectrum_iff_of_basis_diagonal (Pi.basisFun ℝ (Fin N)) hdiag] at hz
  rcases hz with ⟨i, rfl⟩; rw [Complex.ofReal_re]; exact hP i

/-- Normal hyperbolicity criterion on $M_{\pi,0}$: nonvanishing critical residual
$I(\theta) - \sum_j (-1)^{k_j} \alpha_j \ne 0$ on open $U_s$ implies fast normal hyperbolicity. -/
theorem poolNetwork_isNormallyHyperbolicFast {I : ℝ → ℝ} {N : ℕ} {k : Fin N → ℤ}
    {Us : Set ((Fin N → ℝ) × (Fin N → ℝ) × ℝ)} (hUs : IsOpen Us)
    (hne : ∀ y ∈ Us, poolNetworkPiResidual I k y.2.1 y.2.2 ≠ 0) :
    IsNormallyHyperbolicFast (poolNetworkFast I) Set.univ Us (poolNetworkPiGraph k) :=
  ⟨poolNetwork_isCritical hUs, fun y hy ↦ poolNetwork_pi_spectrum_prop (· ≠ 0) fun i ↦
    mul_ne_zero (neg_ne_zero.mpr (zpow_ne_zero _ (by norm_num))) (hne y hy)⟩

/-- Fast attraction criterion on $M_{\pi,0}$: all eigenvalues strictly negative on open $U_s$. -/
theorem poolNetwork_isAttractingSlowFastCritical {I : ℝ → ℝ} {N : ℕ} {k : Fin N → ℤ}
    {Us : Set ((Fin N → ℝ) × (Fin N → ℝ) × ℝ)} (hUs : IsOpen Us)
    (hattr : ∀ y ∈ Us, ∀ i : Fin N,
      y.2.1 i < (-1 : ℝ) ^ (k i) * I y.2.2 -
        ∑ j ∈ Finset.univ.erase i, y.2.1 j * (-1 : ℝ) ^ (k j + k i)) :
    IsAttractingSlowFastCritical (poolNetworkFast I) Set.univ Us (poolNetworkPiGraph k) :=
  ⟨poolNetwork_isCritical hUs, fun y hy ↦ poolNetwork_pi_spectrum_prop (· < 0) fun i ↦
    (poolNetworkPiEigval_lt_zero_iff I k y.2.1 y.2.2 i).mpr (hattr y hy i)⟩

/-- Fast repulsion criterion on $M_{\pi,0}$: all eigenvalues strictly positive on open $U_s$. -/
theorem poolNetwork_isRepellingSlowFastCritical {I : ℝ → ℝ} {N : ℕ} {k : Fin N → ℤ}
    {Us : Set ((Fin N → ℝ) × (Fin N → ℝ) × ℝ)} (hUs : IsOpen Us)
    (hrep : ∀ y ∈ Us, ∀ i : Fin N,
      (-1 : ℝ) ^ (k i) * I y.2.2 -
        ∑ j ∈ Finset.univ.erase i, y.2.1 j * (-1 : ℝ) ^ (k j + k i) < y.2.1 i) :
    IsRepellingSlowFastCritical (poolNetworkFast I) Set.univ Us (poolNetworkPiGraph k) :=
  ⟨poolNetwork_isCritical hUs, fun y hy ↦ poolNetwork_pi_spectrum_prop (0 < ·) fun i ↦
    (poolNetworkPiEigval_gt_zero_iff I k y.2.1 y.2.2 i).mpr (hrep y hy i)⟩

/-- Saddle hyperbolicity criterion on $M_{\pi,0}$: nonvanishing critical residual and neither all
eigenvalues negative nor all positive. -/
theorem poolNetwork_isSaddleSlowFastCritical {I : ℝ → ℝ} {N : ℕ} {k : Fin N → ℤ}
    {Us : Set ((Fin N → ℝ) × (Fin N → ℝ) × ℝ)} (hUs : IsOpen Us)
    (hne : ∀ y ∈ Us, poolNetworkPiResidual I k y.2.1 y.2.2 ≠ 0)
    (hnot_attr : ∀ y ∈ Us, ¬ ∀ i : Fin N, poolNetworkPiEigval I k y.2.1 y.2.2 i < 0)
    (hnot_rep : ∀ y ∈ Us, ¬ ∀ i : Fin N, 0 < poolNetworkPiEigval I k y.2.1 y.2.2 i) :
    IsSaddleSlowFastCritical (poolNetworkFast I) Set.univ Us (poolNetworkPiGraph k) := by
  refine ⟨poolNetwork_isNormallyHyperbolicFast hUs hne, fun y hy ↦ ?_⟩
  obtain ⟨_, _, hdiag⟩ := poolNetwork_fderiv_fast_at_pi I k y
  have heig_ne : ∀ i : Fin N, poolNetworkPiEigval I k y.2.1 y.2.2 i ≠ 0 := fun i ↦ by
    rw [poolNetworkPiEigval_def]
    exact mul_ne_zero (neg_ne_zero.mpr (zpow_ne_zero _ (by norm_num))) (hne y hy)
  obtain ⟨i, hi⟩ : ∃ i : Fin N, poolNetworkPiEigval I k y.2.1 y.2.2 i < 0 := by
    by_contra h; push Not at h; exact hnot_rep y hy fun i ↦ lt_of_le_of_ne (h i) (heig_ne i).symm
  obtain ⟨j, hj⟩ : ∃ j : Fin N, 0 < poolNetworkPiEigval I k y.2.1 y.2.2 j := by
    by_contra h; push Not at h; exact hnot_attr y hy fun i ↦ lt_of_le_of_ne (h i) (heig_ne i)
  exact ⟨⟨_, (mem_complexifiedSpectrum_iff_of_basis_diagonal (Pi.basisFun ℝ (Fin N)) hdiag).mpr
      ⟨i, rfl⟩, by rw [Complex.ofReal_re]; exact hi⟩,
    ⟨_, (mem_complexifiedSpectrum_iff_of_basis_diagonal (Pi.basisFun ℝ (Fin N)) hdiag).mpr
      ⟨j, rfl⟩, by rw [Complex.ofReal_re]; exact hj⟩⟩

private lemma mem_span_basisFun_image_iff {N : ℕ} (P : Fin N → Prop) (v : Fin N → ℝ) :
    v ∈ Submodule.span ℝ ((Pi.basisFun ℝ (Fin N)) '' {i : Fin N | P i}) ↔
      ∀ i : Fin N, ¬ P i → v i = 0 := by
  classical
  refine ⟨fun hv ↦ Submodule.span_induction (by
      rintro _ ⟨j, hj, rfl⟩ i hni; simp [Pi.single_eq_of_ne (fun h : i = j ↦ hni (h ▸ hj))])
    (fun _ _ ↦ rfl) (fun _ _ _ _ hx hy i hni ↦ by simp [hx i hni, hy i hni])
    (fun _ _ _ hx i hni ↦ by simp [hx i hni]) hv, fun hv ↦ ?_⟩
  rw [show v = ∑ i : Fin N, v i • Pi.basisFun ℝ (Fin N) i by ext j; simp [Pi.single_apply]]
  exact Submodule.sum_mem _ fun i _ ↦ if hpi : P i then
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hpi, rfl⟩) else by
    rw [hv i hpi, zero_smul]; exact Submodule.zero_mem _

private lemma isInvariantSpectralSubspace_diag_coord {N : ℕ} {L : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)}
    {μ : Fin N → ℝ} (hL : ∀ v i, L v i = μ i * v i)
    (P : Fin N → Prop) (S : Set ℂ) (hPS : ∀ i, P i → (μ i : ℂ) ∈ S) :
    IsInvariantSpectralSubspace L
      (Submodule.span ℝ ((Pi.basisFun ℝ (Fin N)) '' {i : Fin N | P i})) S := by
  classical
  let W := Submodule.span ℝ ((Pi.basisFun ℝ (Fin N)) '' {i : Fin N | P i})
  have hW : ∀ w ∈ W, L w ∈ W := fun w hw ↦ by
    rw [mem_span_basisFun_image_iff] at hw ⊢; intro i hni; rw [hL, hw i hni, mul_zero]
  refine ⟨hW, fun z hz ↦ ?_⟩
  let ι := {i : Fin N // P i}
  let e : W ≃ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun w i ↦ w.1 i.1
      invFun := fun c ↦ ⟨fun j ↦ if h : P j then c ⟨j, h⟩ else 0,
        (mem_span_basisFun_image_iff P _).mpr fun j hnj ↦ by simp [hnj]⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun w ↦ by
        ext j; by_cases hp : P j <;> simp [hp, (mem_span_basisFun_image_iff P w.1).mp w.2 j]
      right_inv := fun c ↦ by ext ⟨j, hj⟩; simp [hj] }
  let b : Module.Basis ι ℝ W := (Pi.basisFun ℝ ι).map e.symm
  have hb_diag : ∀ i : ι, (L.restrict hW) (b i) = μ i.1 • b i := fun i ↦ by
    ext j; change L (b i).1 j = μ i.1 * (b i).1 j; rw [hL]
    by_cases hpj : P j
    · by_cases hj : j = i.1
      · subst hj; simp [b, e, hpj]
      · simp [b, e, hpj, show (⟨j, hpj⟩ : ι) ≠ i from fun h ↦ hj (congrArg Subtype.val h)]
    · simp [b, e, hpj]
  rw [mem_complexifiedSpectrum_iff_of_basis_diagonal b hb_diag] at hz
  rcases hz with ⟨i, rfl⟩; exact hPS i.1 i.2

/-- Exact coordinate-subspace spectral splitting of the fast Jacobian on $M_{\pi,0}$: whenever the
critical residual is nonzero, $\mathbb{R}^N$ splits as `poolNetworkStableSubspace ⊕
poolNetworkUnstableSubspace` of invariant spectral subspaces with strictly negative and strictly
positive real eigenvalues. -/
theorem poolNetwork_spectral_splitting {I : ℝ → ℝ} {N : ℕ} {k : Fin N → ℤ}
    {y : (Fin N → ℝ) × (Fin N → ℝ) × ℝ}
    (hne : poolNetworkPiResidual I k y.2.1 y.2.2 ≠ 0) :
    let L := (fderiv ℝ (fun ω ↦ poolNetworkFast I ω y 0) (poolNetworkPiGraph k y)).toLinearMap
    let Es_s := poolNetworkStableSubspace I k y.2.1 y.2.2
    let Es_u := poolNetworkUnstableSubspace I k y.2.1 y.2.2
    IsCompl Es_s Es_u ∧
      IsInvariantSpectralSubspace L Es_s {z : ℂ | z.re < 0} ∧
      IsInvariantSpectralSubspace L Es_u {z : ℂ | 0 < z.re} := by
  classical
  intro L Es_s Es_u
  have heig_ne : ∀ i : Fin N, poolNetworkPiEigval I k y.2.1 y.2.2 i ≠ 0 := fun i ↦ by
    rw [poolNetworkPiEigval_def]
    exact mul_ne_zero (neg_ne_zero.mpr (zpow_ne_zero _ (by norm_num))) hne
  have hcompl : IsCompl Es_s Es_u := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]; refine ⟨?_, ?_⟩
    · rw [Submodule.eq_bot_iff]; intro v ⟨hvs, hvu⟩; dsimp only [Es_s, Es_u] at hvs hvu
      rw [SetLike.mem_coe, poolNetworkStableSubspace_def, mem_span_basisFun_image_iff] at hvs
      rw [SetLike.mem_coe, poolNetworkUnstableSubspace_def, mem_span_basisFun_image_iff] at hvu
      ext i; rcases lt_or_gt_of_ne (heig_ne i) with hlt | hgt
      · exact hvu i (not_lt.mpr hlt.le)
      · exact hvs i (not_lt.mpr hgt.le)
    · rw [Submodule.eq_top_iff']; intro v
      let vs : Fin N → ℝ := fun i ↦ if poolNetworkPiEigval I k y.2.1 y.2.2 i < 0 then v i else 0
      let vu : Fin N → ℝ := fun i ↦ if 0 < poolNetworkPiEigval I k y.2.1 y.2.2 i then v i else 0
      rw [show v = vs + vu by ext i; rcases lt_or_gt_of_ne (heig_ne i) with h | h <;>
        simp only [Pi.add_apply, vs, vu, h, h.not_gt, ite_true, ite_false, add_zero, zero_add]]
      exact Submodule.add_mem_sup
        ((mem_span_basisFun_image_iff (fun i ↦ poolNetworkPiEigval I k y.2.1 y.2.2 i < 0) vs).mpr
          fun i hni ↦ by simp only [vs, hni, ite_false])
        ((mem_span_basisFun_image_iff (fun i ↦ 0 < poolNetworkPiEigval I k y.2.1 y.2.2 i) vu).mpr
          fun i hni ↦ by simp only [vu, hni, ite_false])
  have hact := (poolNetwork_fderiv_fast_at_pi I k y).2.1
  exact ⟨hcompl,
    isInvariantSpectralSubspace_diag_coord (L := L) hact _ {z : ℂ | z.re < 0}
      (fun _ hi ↦ show ((_ : ℝ) : ℂ).re < 0 from (Complex.ofReal_re _).symm ▸ hi),
    isInvariantSpectralSubspace_diag_coord (L := L) hact _ {z : ℂ | 0 < z.re}
      (fun _ hi ↦ show 0 < ((_ : ℝ) : ℂ).re from (Complex.ofReal_re _).symm ▸ hi)⟩

/-- Reduced amplitude dynamics on $M_{\pi,0}$:
$\dot\alpha_i = \eta (-\alpha_i + (-1)^{k_i}(I(\theta) - \sum_{j \ne i} (-1)^{k_j} \alpha_j)) =
-\eta \mu_i$; when $\eta > 0$, $\dot\alpha_i > 0$ iff $\mu_i < 0$ and $\dot\alpha_i < 0$ iff
$\mu_i > 0$. -/
theorem poolNetwork_pi_reduced_alpha_deriv (I : ℝ → ℝ) {N : ℕ} (lam eta : ℝ) (k : Fin N → ℤ)
    (y : (Fin N → ℝ) × (Fin N → ℝ) × ℝ) (i : Fin N) :
    let dα := (poolNetworkSlow I lam eta (poolNetworkPiGraph k y) y 0).2.1 i
    dα = -eta * poolNetworkPiEigval I k y.2.1 y.2.2 i ∧
      dα = eta * (-y.2.1 i + (-1 : ℝ) ^ (k i) *
        (I y.2.2 - ∑ j ∈ Finset.univ.erase i, (-1 : ℝ) ^ (k j) * y.2.1 j)) ∧
      (0 < eta → (0 < dα ↔ poolNetworkPiEigval I k y.2.1 y.2.2 i < 0)) ∧
      (0 < eta → (dα < 0 ↔ 0 < poolNetworkPiEigval I k y.2.1 y.2.2 i)) := by
  intro dα
  have hang : ∀ j : Fin N, y.1 j + poolNetworkPiGraph k y j = k j * Real.pi :=
    fun j ↦ by simp [poolNetworkPiGraph]
  have herr : poolNetworkError I (poolNetworkPiGraph k y) y.1 y.2.1 y.2.2 =
      poolNetworkPiResidual I k y.2.1 y.2.2 := by
    simp only [poolNetworkError_apply, poolNetworkPiResidual_apply, hang, Real.cos_int_mul_pi]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have h1 : dα = -eta * poolNetworkPiEigval I k y.2.1 y.2.2 i := by
    simp only [dα, poolNetworkSlow_def, hang, herr, poolNetworkPiEigval_def]
    rw [Real.cos_int_mul_pi]; ring
  have h2 : dα = eta * (-y.2.1 i + (-1 : ℝ) ^ (k i) *
      (I y.2.2 - ∑ j ∈ Finset.univ.erase i, (-1 : ℝ) ^ (k j) * y.2.1 j)) := by
    rw [h1, poolNetworkPiEigval_eq, zpow_neg_one_add_one, mul_sub, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ.erase i) ↦
      show (-1 : ℝ) ^ (k i) * ((-1 : ℝ) ^ (k j) * y.2.1 j) =
        y.2.1 j * (-1 : ℝ) ^ (k j + k i) by rw [zpow_neg_one_add]; ring]; ring
  refine ⟨h1, h2, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
    (rw [h1, neg_mul]; constructor <;> intro h <;> nlinarith)

/-- Uniform-in-time $O(\epsilon)$ slow-flow tracking on $M_{\pi,\epsilon}$ (repaired shifted
integration constant): along any slow-time trajectory on $x = h(y, \epsilon)$ over $[0, T]$ with
$\|h(y, \epsilon) - h_{\pi,k}(y)\| \le C_0 |\epsilon|$ and $\lambda > 0$, each $\Omega_i(t)$
tracks $k_i \pi + e^{-\lambda t}(\Omega_i(0) - k_i \pi)$ within $C_0 |\epsilon|$, each
$\omega_i(t)$ tracks $(k_i \pi - \Omega_i(0)) e^{-\lambda t}$ within $2 C_0 |\epsilon|$, and
$\theta(t) = \theta(0) + t$. -/
theorem poolNetwork_pi_slowFlow_tracking {I : ℝ → ℝ} {N : ℕ} {lam eta ε C₀ T : ℝ}
    {k : Fin N → ℤ} {Vs : Set ((Fin N → ℝ) × (Fin N → ℝ) × ℝ)}
    {h : ((Fin N → ℝ) × (Fin N → ℝ) × ℝ) → ℝ → (Fin N → ℝ)}
    (hlam : 0 < lam) (hC₀ : 0 ≤ C₀)
    (hh_bd : ∀ y ∈ Vs, ‖h y ε - poolNetworkPiGraph k y‖ ≤ C₀ * |ε|)
    {ω Ω α : ℝ → Fin N → ℝ} {θ : ℝ → ℝ}
    (htraj : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun s ↦ (ω s, (Ω s, α s, θ s)))
        (slowFastField (poolNetworkFast I) (poolNetworkSlow I lam eta) ε
          (ω t, (Ω t, α t, θ t))) t ∧
      (Ω t, α t, θ t) ∈ Vs ∧ ω t = h (Ω t, α t, θ t) ε)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (∀ i : Fin N,
      |Ω t i - (k i * Real.pi + Real.exp (-lam * t) * (Ω 0 i - k i * Real.pi))| ≤ C₀ * |ε|) ∧
    (∀ i : Fin N,
      |ω t i - (k i * Real.pi - Ω 0 i) * Real.exp (-lam * t)| ≤ 2 * C₀ * |ε|) ∧
    θ t = θ 0 + t := by
  have hΩ_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivAt Ω (fun i ↦ lam * ω s i) s :=
    fun s hs ↦ hasDerivAt_net_fst (hasDerivAt_net_snd (htraj s hs).1)
  have hθ_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivAt θ 1 s :=
    fun s hs ↦ hasDerivAt_net_snd (hasDerivAt_net_snd (hasDerivAt_net_snd (htraj s hs).1))
  let zStar : Fin N → ℝ := fun i ↦ k i * Real.pi
  let r : ℝ → Fin N → ℝ := fun s i ↦ lam * (ω s i - (k i * Real.pi - Ω s i))
  have hM : 0 ≤ lam * C₀ * |ε| := mul_nonneg (mul_nonneg hlam.le hC₀) (abs_nonneg ε)
  have htr := (norm_sub_linearDecay_le_of_perturbation hlam hM (zStar := zStar)
    (fun s hs ↦ (hΩ_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ by
      rw [show -lam • (Ω s - zStar) + r s = fun i ↦ lam * ω s i by
        ext i; simp only [zStar, r, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring]
      exact (hΩ_deriv s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
    (fun s hs ↦ by
      have h1 := hh_bd (Ω s, α s, θ s) (htraj s ⟨hs.1, hs.2.le⟩).2.1
      rw [← (htraj s ⟨hs.1, hs.2.le⟩).2.2] at h1; rw [pi_norm_le_iff_of_nonneg hM]; intro i
      have hi : |ω s i - (k i * Real.pi - Ω s i)| ≤ C₀ * |ε| := by
        simpa [Real.norm_eq_abs, poolNetworkPiGraph_apply] using
          (norm_le_pi_norm (ω s - poolNetworkPiGraph k (Ω s, α s, θ s)) i).trans h1
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hlam, mul_assoc]
      exact mul_le_mul_of_nonneg_left hi hlam.le) ht).2
  rw [show lam * C₀ * |ε| / lam = C₀ * |ε| by field_simp [hlam.ne']] at htr
  have hΩ_coord : ∀ i : Fin N,
      |Ω t i - (k i * Real.pi + Real.exp (-lam * t) * (Ω 0 i - k i * Real.pi))| ≤ C₀ * |ε| :=
    fun i ↦ by simpa [zStar, Real.norm_eq_abs, smul_eq_mul] using
      (norm_le_pi_norm (Ω t - (zStar + Real.exp (-lam * t) • (Ω 0 - zStar))) i).trans htr
  refine ⟨hΩ_coord, fun i ↦ ?_, ?_⟩
  · have h1 := hh_bd (Ω t, α t, θ t) (htraj t ht).2.1; rw [← (htraj t ht).2.2] at h1
    have hdist : |ω t i - (k i * Real.pi - Ω t i)| ≤ C₀ * |ε| := by
      simpa [Real.norm_eq_abs, poolNetworkPiGraph_apply] using
        (norm_le_pi_norm (ω t - poolNetworkPiGraph k (Ω t, α t, θ t)) i).trans h1
    rw [show ω t i - (k i * Real.pi - Ω 0 i) * Real.exp (-lam * t) =
      (ω t i - (k i * Real.pi - Ω t i)) -
        (Ω t i - (k i * Real.pi + Real.exp (-lam * t) * (Ω 0 i - k i * Real.pi))) by ring]
    linarith [abs_sub (ω t i - (k i * Real.pi - Ω t i))
      (Ω t i - (k i * Real.pi + Real.exp (-lam * t) * (Ω 0 i - k i * Real.pi))), hdist, hΩ_coord i]
  · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp
    · have hψ : ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun u ↦ θ u - u) 0 s :=
        fun s hs ↦ by simpa using (hθ_deriv s hs).fun_sub (hasDerivAt_id' s)
      have hconst := (convex_Icc 0 T).is_const_of_fderivWithin_eq_zero
        (fun s hs ↦ (hψ s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by rw [(hψ s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_Icc (lt_of_lt_of_le ht_pos ht.2) s hs)]; simp)
        ⟨le_rfl, le_trans ht.1 ht.2⟩ ht
      linarith [hconst.symm]

/-- Persistence of hyperbolic slow invariant manifolds for the $N$-oscillator pool: invokes
Fenichel persistence (`Dynamics.fenichel_slowManifold_persistence`) once to obtain a single
$C^{r+1}$-invariant slow manifold graph $h$ in $\mathbb{R}^{3N+1}$ over $K_s \subseteq V_s
\subseteq U_s$ with compactness, homeomorphism and simple-connectedness equivalence, coordinatewise
uniform $O(\epsilon^2)$ Taylor expansion, attracting/repelling exponential decay, and local
$C^{r+1}$ stable/unstable invariant manifolds $O(|\epsilon|)$-tangent to
`poolNetworkStableSubspace` and `poolNetworkUnstableSubspace` at every $y_0 \in K_s$. -/
theorem poolNetwork_slowManifold_theorem {I : ℝ → ℝ} {N : ℕ} {lam eta : ℝ} {k : Fin N → ℤ}
    {r : ℕ} {Us Ks : Set ((Fin N → ℝ) × (Fin N → ℝ) × ℝ)}
    (hI : ContDiff ℝ ((r + 2 : ℕ) : WithTop ℕ∞) I) (hr : 1 ≤ r)
    (hUs : IsOpen Us) (hKs_comp : IsCompact Ks) (hKs_sub : Ks ⊆ Us)
    (hne : ∀ y ∈ Us, poolNetworkPiResidual I k y.2.1 y.2.2 ≠ 0) :
    ∃ (Vs : Set ((Fin N → ℝ) × (Fin N → ℝ) × ℝ)) (ε₁ C₀ C₁ μ Cattr δ : ℝ)
      (h : ((Fin N → ℝ) × (Fin N → ℝ) × ℝ) → ℝ → (Fin N → ℝ)),
      IsPersistingSlowManifold (poolNetworkFast I) (poolNetworkSlow I lam eta)
        Set.univ Us Ks Set.univ (poolNetworkPiGraph k) r Vs ε₁ C₀ h ∧
      0 ≤ C₁ ∧
      (∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
        IsCkInvariantSubmanifold (r + 1 : ℕ∞) (Set.univ ×ˢ Vs)
          (partialGraphSet Vs (fun y ↦ h y ε)) (2 * N + 1)
          (slowFastRescale (poolNetworkFast I) (poolNetworkSlow I lam eta) ε)) ∧
      (∀ ε ∈ Metric.ball (0 : ℝ) ε₁, ε ≠ 0 →
        IsCkInvariantSubmanifold (r + 1 : ℕ∞) (Set.univ ×ˢ Vs)
          (partialGraphSet Vs (fun y ↦ h y ε)) (2 * N + 1)
          (slowFastField (poolNetworkFast I) (poolNetworkSlow I lam eta) ε)) ∧
      (∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
        IsCompact (partialGraphSet Ks (fun y ↦ h y ε)) ∧
        Nonempty (partialGraphSet Ks (poolNetworkPiGraph k) ≃ₜ
          partialGraphSet Ks (fun y ↦ h y ε)) ∧
        (IsSimplyConnected (partialGraphSet Ks (fun y ↦ h y ε)) ↔ IsSimplyConnected Ks)) ∧
      (∀ y ∈ Ks, ∀ ε ∈ Metric.ball (0 : ℝ) ε₁, ∀ i : Fin N,
        |h y ε i - (k i * Real.pi - y.1 i) *
          (1 + ε * lam * (-1 : ℝ) ^ (k i) / poolNetworkPiResidual I k y.2.1 y.2.2)| ≤
          C₁ * ε ^ 2) ∧
      (∀ y ∈ Vs,
        (fun ε : ℝ ↦ h y ε - (poolNetworkPiGraph k y + ε • poolNetworkPiFirstOrder I lam k y))
          =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2) ∧
      ((∀ y ∈ Us, ∀ i : Fin N, poolNetworkPiEigval I k y.2.1 y.2.2 i < 0) →
        HasFastAttractingDecay (poolNetworkFast I) (poolNetworkSlow I lam eta)
          Set.univ Vs h ε₁ μ Cattr δ) ∧
      ((∀ y ∈ Us, ∀ i : Fin N, 0 < poolNetworkPiEigval I k y.2.1 y.2.2 i) →
        HasFastRepellingDecay (poolNetworkFast I) (poolNetworkSlow I lam eta)
          Set.univ Vs h ε₁ μ Cattr δ) ∧
      HasLocalInvariantFoliations (poolNetworkFast I) (poolNetworkSlow I lam eta)
        Set.univ Vs Ks (poolNetworkPiGraph k) h r ε₁ μ Cattr ∧
      (∀ y₀ ∈ Ks,
        let Es_s := poolNetworkStableSubspace I k y₀.2.1 y₀.2.2
        let Es_u := poolNetworkUnstableSubspace I k y₀.2.1 y₀.2.2
        ∃ ρ > 0, ∃ ε₂ ∈ Set.Ioo 0 ε₁, ∃ Ctan ≥ 0,
          ∃ σs σu : (Fin N → ℝ) → ((Fin N → ℝ) × (Fin N → ℝ) × ℝ) → ℝ → (Fin N → ℝ),
            Metric.ball y₀ ρ ⊆ Vs ∧
            ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
              (fun q : (Fin N → ℝ) × ((Fin N → ℝ) × (Fin N → ℝ) × ℝ) × ℝ ↦
                σs q.1 q.2.1 q.2.2)
              (Metric.ball 0 ρ ×ˢ Metric.ball y₀ ρ ×ˢ Metric.ball 0 ε₂) ∧
            ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
              (fun q : (Fin N → ℝ) × ((Fin N → ℝ) × (Fin N → ℝ) × ℝ) × ℝ ↦
                σu q.1 q.2.1 q.2.2)
              (Metric.ball 0 ρ ×ˢ Metric.ball y₀ ρ ×ˢ Metric.ball 0 ε₂) ∧
            (∀ s y ε, σs s y ε ∈ Es_u) ∧ (∀ u y ε, σu u y ε ∈ Es_s) ∧
            (∀ ε ∈ Metric.ball (0 : ℝ) ε₂,
              (∀ v ∈ Es_s, ‖fderiv ℝ (fun s' ↦ σs s' y₀ ε) 0 v‖ ≤ Ctan * |ε| * ‖v‖) ∧
              (∀ w ∈ Es_u, ‖fderiv ℝ (fun u' ↦ σu u' y₀ ε) 0 w‖ ≤ Ctan * |ε| * ‖w‖))) := by
  have hnh := poolNetwork_isNormallyHyperbolicFast hUs hne
  have hh0 : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞) (poolNetworkPiGraph k) Us :=
    ((contDiff_pi.mpr fun i ↦ contDiff_const.sub (contDiff_coord contDiff_fst i)).of_le
      le_top).contDiffOn
  obtain ⟨Vs, ε₀, C₀, μ, Cattr, δ, h, hpers, hattr_imp, hrep_imp, hfol⟩ :=
    fenichel_slowManifold_persistence hr isOpen_univ hUs isOpen_univ trivial hKs_comp hKs_sub
      (poolNetworkFast_contDiff hI).contDiffOn
      (poolNetworkSlow_contDiff hI lam eta).contDiffOn hh0 hnh
  rcases hpers with ⟨hVs_open, hKs_subV, hVs_subU, hε₀_pos, hε₀_subI, hC₀_nn,
    hh_cd, hh_zero, hh_mem, hh_pde, hh_dist⟩
  have hh_cd2 := hh_cd.of_le (by exact_mod_cast Nat.succ_le_succ hr : (2 : WithTop ℕ∞) ≤ _)
  have hf_diff : ∀ y ∈ Vs, DifferentiableAt ℝ
      (fun q : (Fin N → ℝ) × ℝ ↦ poolNetworkFast I q.1 y q.2) (poolNetworkPiGraph k y, 0) :=
    fun y _ ↦ ((poolNetworkFast_contDiff hI).comp
      (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))).differentiable (by positivity) _
  have hg_cont : ∀ y ∈ Vs, ContinuousAt
      (fun q : (Fin N → ℝ) × ℝ ↦ poolNetworkSlow I lam eta q.1 y q.2) (poolNetworkPiGraph k y, 0) :=
    fun y _ ↦ ((poolNetworkSlow_contDiff hI lam eta).comp
      (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))).continuous.continuousAt
  have h0_notMem : ∀ y ∈ Vs, (0 : ℂ) ∉ complexifiedSpectrum
      (fderiv ℝ (fun x ↦ poolNetworkFast I x y 0) (poolNetworkPiGraph k y)).toLinearMap :=
    fun y hy h0m ↦ (hnh.2 y (hVs_subU hy)).2 0 h0m Complex.zero_re
  have hh1_eq : ∀ y ∈ Vs, fderiv ℝ (fun x ↦ poolNetworkFast I x y 0) (poolNetworkPiGraph k y)
        (poolNetworkPiFirstOrder I lam k y) +
      deriv (fun ε ↦ poolNetworkFast I (poolNetworkPiGraph k y) y ε) 0 =
      fderiv ℝ (poolNetworkPiGraph k) y
        (poolNetworkSlow I lam eta (poolNetworkPiGraph k y) y 0) := fun y hy ↦ by
    have hfd_h0 : fderiv ℝ (poolNetworkPiGraph k) y =
        -(ContinuousLinearMap.fst ℝ (Fin N → ℝ) ((Fin N → ℝ) × ℝ)) :=
      ((hasFDerivAt_const (fun i : Fin N ↦ k i * Real.pi) y).sub
        (hasFDerivAt_fst (𝕜 := ℝ) (p := y))).congr_fderiv (zero_sub _) |>.fderiv
    have hderiv0 : deriv (fun ε ↦ poolNetworkFast I (poolNetworkPiGraph k y) y ε) 0 = 0 :=
      deriv_const 0 _
    rw [hderiv0, add_zero, hfd_h0]; ext i; rw [(poolNetwork_fderiv_fast_at_pi I k y).2.1]
    change poolNetworkPiEigval I k y.2.1 y.2.2 i * poolNetworkPiFirstOrder I lam k y i =
      -(poolNetworkSlow I lam eta (poolNetworkPiGraph k y) y 0).1 i
    simp only [poolNetworkPiEigval_def, poolNetworkPiFirstOrder_def, poolNetworkSlow_def,
      poolNetworkPiGraph_def]
    let R := poolNetworkPiResidual I k y.2.1 y.2.2
    rw [show -((-1 : ℝ) ^ (k i)) * R * ((k i * Real.pi - y.1 i) * (lam * (-1 : ℝ) ^ (k i) / R)) =
      -((-1 : ℝ) ^ (k i) * (-1 : ℝ) ^ (k i)) * (lam * (k i * Real.pi - y.1 i)) * (R / R) by ring,
      zpow_neg_one_mul_self, div_self (hne y (hVs_subU hy))]; ring
  have hh_deriv1 : ∀ y ∈ Vs, deriv (fun ε ↦ h y ε) 0 = poolNetworkPiFirstOrder I lam k y :=
    fun y hy ↦ eq_of_firstOrderInvariance_of_zero_notMem_spectrum hVs_open hε₀_pos hh_cd2
      hh_zero hh_pde hy (hf_diff y hy) (hg_cont y hy) (h0_notMem y hy) (hh1_eq y hy)
  obtain ⟨ε₁, hε₁, C₁, hC₁, hbd_sq⟩ := exists_uniform_firstOrder_sq_bound_of_isCompact
    hVs_open hKs_comp hKs_subV hε₀_pos hh_cd2 hh_zero hh_deriv1
  have hball_sub := Metric.ball_subset_ball (x := (0 : ℝ)) hε₁.2.le
  have hfin : Module.finrank ℝ ((Fin N → ℝ) × (Fin N → ℝ) × ℝ) = 2 * N + 1 := by
    simp only [Module.finrank_prod, Module.finrank_pi, Module.finrank_self, Fintype.card_fin]; omega
  have hslice_cd : ∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
      ContDiffOn ℝ (r + 1 : ℕ∞) (fun y ↦ h y ε) Vs := fun ε hε ↦
    (hh_cd.comp ((contDiff_id.prodMk contDiff_const).of_le le_top).contDiffOn
      (fun y hy ↦ ⟨hy, hball_sub hε⟩)).of_le (le_of_eq (by push_cast; rfl))
  have hk1 : (1 : ℕ∞) ≤ (r + 1 : ℕ∞) := by simp
  have hfol₁ : HasLocalInvariantFoliations (poolNetworkFast I) (poolNetworkSlow I lam eta)
      Set.univ Vs Ks (poolNetworkPiGraph k) h r ε₁ μ Cattr := by
    rcases hfol with ⟨hμ, hCa, hfol_all⟩; refine ⟨hμ, hCa, fun y₀ hy₀ Es_s Es_u hc hs hu ↦ ?_⟩
    obtain ⟨ρ, hρ, ε₂, hε₂, Ctan, hCtan, σs, σu, hballV, hσs_cd, hσu_cd, hσs_mem, hσu_mem,
      hσ_zero, hσs_U, hσu_U, hpde_s, hpde_u, htan, hdec_s, hdec_u⟩ := hfol_all y₀ hy₀ hc hs hu
    have hsub2 := Metric.ball_subset_ball (x := (0 : ℝ)) (min_le_left ε₂ (ε₁ / 2))
    have hsub := Set.prod_mono (Subset.rfl : Metric.ball (0 : Fin N → ℝ) ρ ⊆ _)
      (Set.prod_mono (Subset.rfl : Metric.ball y₀ ρ ⊆ _) hsub2)
    exact ⟨ρ, hρ, min ε₂ (ε₁ / 2), ⟨lt_min hε₂.1 (half_pos hε₁.1),
      (min_le_right _ _).trans_lt (half_lt_self hε₁.1)⟩, Ctan, hCtan, σs, σu, hballV,
      hσs_cd.mono hsub, hσu_cd.mono hsub, hσs_mem, hσu_mem,
      fun y hy ε hε ↦ hσ_zero y hy ε (hsub2 hε), fun s hs y hy ε hε ↦ hσs_U s hs y hy ε (hsub2 hε),
      fun u hu y hy ε hε ↦ hσu_U u hu y hy ε (hsub2 hε),
      fun s hs y hy ε hε ↦ hpde_s s hs y hy ε (hsub2 hε),
      fun u hu y hy ε hε ↦ hpde_u u hu y hy ε (hsub2 hε),
      fun ε hε ↦ htan ε (hsub2 hε), fun ε hε ↦ hdec_s ε (hsub2 hε), fun ε hε ↦ hdec_u ε (hsub2 hε)⟩
  refine ⟨Vs, ε₁, C₀, C₁, μ, Cattr, δ, h, ⟨hVs_open, hKs_subV, hVs_subU, hε₁.1,
      hball_sub.trans hε₀_subI, hC₀_nn, hh_cd.mono (Set.prod_mono Subset.rfl hball_sub), hh_zero,
      fun y hy ε hε ↦ hh_mem y hy ε (hball_sub hε), fun y hy ε hε ↦ hh_pde y hy ε (hball_sub hε),
      fun y hy ε hε ↦ hh_dist y hy ε (hball_sub hε)⟩, hC₁,
    fun ε hε ↦ by
      rw [← hfin]; exact (isCkInvariantSubmanifold_slowFastRescale_iff hk1 isOpen_univ
        hVs_open ε (hslice_cd ε hε) (fun _ _ ↦ trivial)).mpr
        (fun y hy ↦ hh_pde y hy ε (hball_sub hε)),
    fun ε hε hε_ne ↦ by
      rw [← hfin]; exact (isCkInvariantSubmanifold_slowFastField_iff hk1 isOpen_univ
        hVs_open hε_ne (hslice_cd ε hε) (fun _ _ ↦ trivial)).mpr
        (fun y hy ↦ hh_pde y hy ε (hball_sub hε)),
    fun ε hε ↦ let hh_contK := (hslice_cd ε hε).continuousOn.mono hKs_subV
      ⟨isCompact_partialGraphSet hKs_comp hh_contK,
        ⟨partialGraphHomeomorphBetween (hh0.mono hKs_sub).continuousOn hh_contK⟩,
        isSimplyConnected_partialGraphSet_iff hh_contK⟩,
    fun y hy ε hε i ↦ by
      have hlin : (poolNetworkPiGraph k y + ε • poolNetworkPiFirstOrder I lam k y) i =
          (k i * Real.pi - y.1 i) *
            (1 + ε * lam * (-1 : ℝ) ^ (k i) / poolNetworkPiResidual I k y.2.1 y.2.2) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, poolNetworkPiGraph_def,
          poolNetworkPiFirstOrder_def]; ring
      simpa only [Pi.sub_apply, Real.norm_eq_abs, hlin] using (norm_le_pi_norm
        (h y ε - (poolNetworkPiGraph k y + ε • poolNetworkPiFirstOrder I lam k y)) i).trans
        (hbd_sq y hy ε hε),
    fun y hy ↦ isBigO_sub_firstOrder_sq hVs_open hε₀_pos hh_cd2 hh_zero hh_pde hy
      (hf_diff y hy) (hg_cont y hy) (h0_notMem y hy) (hh1_eq y hy),
    fun hall ↦ let ⟨hμ, hCa, hδ, hdec⟩ := hattr_imp (poolNetwork_isAttractingSlowFastCritical hUs
        (fun y hy i ↦ (poolNetworkPiEigval_lt_zero_iff I k y.2.1 y.2.2 i).mp (hall y hy i)))
      ⟨hμ, hCa, hδ, fun ε hε ↦ hdec ε (hball_sub hε)⟩,
    fun hall ↦ let ⟨hμ, hCa, hδ, hdec⟩ := hrep_imp (poolNetwork_isRepellingSlowFastCritical hUs
        (fun y hy i ↦ (poolNetworkPiEigval_gt_zero_iff I k y.2.1 y.2.2 i).mp (hall y hy i)))
      ⟨hμ, hCa, hδ, fun ε hε ↦ hdec ε (hball_sub hε)⟩,
    hfol₁, fun y₀ hy₀ ↦ by
      obtain ⟨hc, hs, hu⟩ := poolNetwork_spectral_splitting (hne y₀ (hKs_sub hy₀))
      obtain ⟨ρ, hρ, ε₂, hε₂, Ctan, hCtan, σs, σu, hballV, hσs_cd, hσu_cd,
        hσs_mem, hσu_mem, _, _, _, _, _, htan, _, _⟩ := hfol₁.2.2 y₀ hy₀ hc hs hu
      exact ⟨ρ, hρ, ε₂, hε₂, Ctan, hCtan, σs, σu, hballV, hσs_cd, hσu_cd, hσs_mem, hσu_mem, htan⟩⟩

private lemma poolNetworkFast_shift {I : ℝ → ℝ} {N : ℕ} (kshift : ℤ) (ω : Fin N → ℝ)
    (y : (Fin N → ℝ) × (Fin N → ℝ) × ℝ) (ε : ℝ) :
    poolNetworkFast I ω (shiftNetOmega (2 * (kshift : ℝ) * Real.pi) y) ε =
      poolNetworkFast I ω y ε := by
  have ha : ∀ j : Fin N, y.1 j + 2 * (kshift : ℝ) * Real.pi + ω j =
      (y.1 j + ω j) + (kshift : ℝ) * (2 * Real.pi) := fun j ↦ by ring
  ext j; simp [poolNetworkFast_def, shiftNetOmega, ha, Real.sin_add_int_mul_two_pi,
    Real.cos_add_int_mul_two_pi]

private lemma poolNetworkSlow_shift {I : ℝ → ℝ} {N : ℕ} {lam eta : ℝ} (kshift : ℤ)
    (ω : Fin N → ℝ) (y : (Fin N → ℝ) × (Fin N → ℝ) × ℝ) (ε : ℝ) :
    poolNetworkSlow I lam eta ω (shiftNetOmega (2 * (kshift : ℝ) * Real.pi) y) ε =
      poolNetworkSlow I lam eta ω y ε := by
  have ha : ∀ j : Fin N, y.1 j + 2 * (kshift : ℝ) * Real.pi + ω j =
      (y.1 j + ω j) + (kshift : ℝ) * (2 * Real.pi) := fun j ↦ by ring
  ext j <;> simp [poolNetworkSlow_def, shiftNetOmega, ha, Real.cos_add_int_mul_two_pi]

private lemma poolNetwork_shift_rescaled_traj {I : ℝ → ℝ} {N : ℕ} {lam eta ε τ : ℝ}
    (kshift : ℤ) {x : ℝ → Fin N → ℝ} {y : ℝ → (Fin N → ℝ) × (Fin N → ℝ) × ℝ}
    (hd : HasDerivAt (fun s ↦ (x s, y s))
      (slowFastRescale (poolNetworkFast I) (poolNetworkSlow I lam eta) ε (x τ, y τ)) τ) :
    let c : ℝ := 2 * (kshift : ℝ) * Real.pi
    HasDerivAt (fun s ↦ (x s, shiftNetOmega (-c) (y s)))
      (slowFastRescale (poolNetworkFast I) (poolNetworkSlow I lam eta) ε
        (x τ, shiftNetOmega (-c) (y τ))) τ := by
  intro c
  have hy' : y τ = shiftNetOmega c (shiftNetOmega (-c) (y τ)) := by ext <;> simp [shiftNetOmega]
  have hsnd := hasDerivAt_net_snd hd
  dsimp only at hsnd; rw [hy', poolNetworkSlow_shift] at hsnd
  have hf : poolNetworkFast I (x τ) (y τ) ε =
      poolNetworkFast I (x τ) (shiftNetOmega (-c) (y τ)) ε := by
    nth_rw 1 [hy']; exact poolNetworkFast_shift kshift _ _ _
  simpa only [slowFastRescale_apply, Function.comp_def, ContinuousLinearMap.id_apply, hf] using
    (hasDerivAt_net_fst hd).prodMk ((hasFDerivAt_shiftNetOmega (-c) (y τ)).comp_hasDerivAt τ hsnd)

private lemma poolNetwork_shift_foliations {I : ℝ → ℝ} {N : ℕ} {lam eta ε₁ μ Cattr : ℝ}
    {r : ℕ} {k : Fin N → ℤ} {Vs Ks : Set ((Fin N → ℝ) × (Fin N → ℝ) × ℝ)}
    {h : ((Fin N → ℝ) × (Fin N → ℝ) × ℝ) → ℝ → (Fin N → ℝ)} (kshift : ℤ)
    (hVs_open : IsOpen Vs)
    (hh_cd : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) (fun p ↦ h p.1 p.2)
      (Vs ×ˢ Metric.ball 0 ε₁))
    (hfol : HasLocalInvariantFoliations (poolNetworkFast I) (poolNetworkSlow I lam eta)
      Set.univ Vs Ks (poolNetworkPiGraph k) h r ε₁ μ Cattr) :
    let c : ℝ := 2 * (kshift : ℝ) * Real.pi
    HasLocalInvariantFoliations (poolNetworkFast I) (poolNetworkSlow I lam eta)
      Set.univ (shiftNetOmega c '' Vs) (shiftNetOmega c '' Ks)
      (poolNetworkPiGraph fun j ↦ k j + 2 * kshift)
      (fun y ε ↦ h (shiftNetOmega (-c) y) ε) r ε₁ μ Cattr := by
  intro c; rcases hfol with ⟨hμ, hCa, hfol_all⟩; refine ⟨hμ, hCa, ?_⟩
  rintro _ ⟨y₀, hy₀, rfl⟩ Es_s Es_u hc hs hu
  rw [show poolNetworkPiGraph (fun j ↦ k j + 2 * kshift) (shiftNetOmega c y₀) =
      poolNetworkPiGraph k y₀ by ext j; simp [poolNetworkPiGraph, shiftNetOmega, c]; ring,
    show (fun x ↦ poolNetworkFast I x (shiftNetOmega c y₀) 0) =
      fun x ↦ poolNetworkFast I x y₀ 0 from funext fun x ↦ poolNetworkFast_shift kshift x y₀ 0]
    at hs hu
  obtain ⟨ρ, hρ, ε₂, hε₂, Ctan, hCtan, σs, σu, hballV, hσs_cd, hσu_cd,
    hσs_mem, hσu_mem, hσ_zero, _, _, hpde_s, hpde_u, htan, hdec_s, hdec_u⟩ :=
    hfol_all y₀ hy₀ hc hs hu
  let σs' := fun s y ε ↦ σs s (shiftNetOmega (-c) y) ε
  let σu' := fun u y ε ↦ σu u (shiftNetOmega (-c) y) ε
  have hinv : ∀ y : (Fin N → ℝ) × (Fin N → ℝ) × ℝ, shiftNetOmega c (shiftNetOmega (-c) y) = y :=
    fun y ↦ by ext <;> simp [shiftNetOmega]
  have hmem_ball : ∀ y ∈ Metric.ball (shiftNetOmega c y₀) ρ,
      shiftNetOmega (-c) y ∈ Metric.ball y₀ ρ := fun y hy ↦ by
    simpa only [Metric.mem_ball, ← dist_shiftNetOmega c _ y₀, hinv y] using hy
  have hf_shift : ∀ (x : Fin N → ℝ) (y : (Fin N → ℝ) × (Fin N → ℝ) × ℝ) (ε : ℝ),
      poolNetworkFast I x y ε = poolNetworkFast I x (shiftNetOmega (-c) y) ε :=
    fun x y ε ↦ by nth_rw 1 [← hinv y]; exact poolNetworkFast_shift kshift x _ ε
  have hg_shift : ∀ (x : Fin N → ℝ) (y : (Fin N → ℝ) × (Fin N → ℝ) × ℝ) (ε : ℝ),
      poolNetworkSlow I lam eta x y ε = poolNetworkSlow I lam eta x (shiftNetOmega (-c) y) ε :=
    fun x y ε ↦ by nth_rw 1 [← hinv y]; exact poolNetworkSlow_shift kshift x _ ε
  let mapQ : (Fin N → ℝ) × ((Fin N → ℝ) × (Fin N → ℝ) × ℝ) × ℝ →
      (Fin N → ℝ) × ((Fin N → ℝ) × (Fin N → ℝ) × ℝ) × ℝ :=
    fun q ↦ (q.1, shiftNetOmega (-c) q.2.1, q.2.2)
  have hmap_cd : ContDiff ℝ ⊤ mapQ := contDiff_fst.prodMk
    (((contDiff_shiftNetOmega (-c)).comp (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd))
  have hmap_sub : Set.MapsTo mapQ
      (Metric.ball 0 ρ ×ˢ Metric.ball (shiftNetOmega c y₀) ρ ×ˢ Metric.ball 0 ε₂)
      (Metric.ball 0 ρ ×ˢ Metric.ball y₀ ρ ×ˢ Metric.ball 0 ε₂) :=
    fun ⟨_, y, _⟩ ⟨h1, h2, h3⟩ ↦ ⟨h1, hmem_ball y h2, h3⟩
  have hfd_h : ∀ y ∈ Metric.ball (shiftNetOmega c y₀) ρ, ∀ ε ∈ Metric.ball (0 : ℝ) ε₂,
      fderiv ℝ (fun y' ↦ h (shiftNetOmega (-c) y') ε) y =
        fderiv ℝ (fun y' ↦ h y' ε) (shiftNetOmega (-c) y) := fun y hy ε hε ↦ by
    have hcd : ContDiffAt ℝ ((r + 1 : ℕ) : WithTop ℕ∞) (fun p ↦ h p.1 p.2)
        (shiftNetOmega (-c) y, ε) := hh_cd.contDiffAt ((hVs_open.prod Metric.isOpen_ball).mem_nhds
      ⟨hballV (hmem_ball y hy), Metric.ball_subset_ball hε₂.2.le hε⟩)
    have hd : DifferentiableAt ℝ (fun y' ↦ h y' ε) (shiftNetOmega (-c) y) :=
      (hcd.comp (shiftNetOmega (-c) y)
        ((contDiffAt_id.prodMk contDiffAt_const).of_le le_top)).differentiableAt (by positivity)
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
      (hd.hasFDerivAt.comp y (hasFDerivAt_shiftNetOmega (-c) y)).fderiv
  have hfd_σ : ∀ (σ : (Fin N → ℝ) → ((Fin N → ℝ) × (Fin N → ℝ) × ℝ) → ℝ → Fin N → ℝ),
      ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) (fun q ↦ σ q.1 q.2.1 q.2.2)
        (Metric.ball 0 ρ ×ˢ Metric.ball y₀ ρ ×ˢ Metric.ball 0 ε₂) →
      ∀ u ∈ Metric.ball (0 : Fin N → ℝ) ρ, ∀ y ∈ Metric.ball (shiftNetOmega c y₀) ρ,
        ∀ ε ∈ Metric.ball (0 : ℝ) ε₂, fderiv ℝ (fun y' ↦ σ u (shiftNetOmega (-c) y') ε) y =
          fderiv ℝ (fun y' ↦ σ u y' ε) (shiftNetOmega (-c) y) := fun σ hσ u hu y hy ε hε ↦ by
    have hcd : ContDiffAt ℝ ((r + 1 : ℕ) : WithTop ℕ∞) (fun q ↦ σ q.1 q.2.1 q.2.2)
        (u, shiftNetOmega (-c) y, ε) := hσ.contDiffAt ((Metric.isOpen_ball.prod
      (Metric.isOpen_ball.prod Metric.isOpen_ball)).mem_nhds ⟨hu, hmem_ball y hy, hε⟩)
    have hd : DifferentiableAt ℝ (fun y' ↦ σ u y' ε) (shiftNetOmega (-c) y) :=
      (hcd.comp (shiftNetOmega (-c) y)
        ((contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const)).of_le
          le_top)).differentiableAt (by positivity)
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
      (hd.hasFDerivAt.comp y (hasFDerivAt_shiftNetOmega (-c) y)).fderiv
  refine ⟨ρ, hρ, ε₂, hε₂, Ctan, hCtan, σs', σu',
    fun y hy ↦ ⟨shiftNetOmega (-c) y, hballV (hmem_ball y hy), hinv y⟩,
    hσs_cd.comp (hmap_cd.of_le le_top).contDiffOn hmap_sub,
    hσu_cd.comp (hmap_cd.of_le le_top).contDiffOn hmap_sub,
    fun s y ε ↦ hσs_mem s _ ε, fun u y ε ↦ hσu_mem u _ ε,
    fun y hy ε hε ↦ hσ_zero _ (hmem_ball y hy) ε hε,
    fun _ _ _ _ _ _ _ ↦ trivial, fun _ _ _ _ _ _ _ ↦ trivial,
    fun s hs y hy ε hε hsm ↦ by
      dsimp only [σs']; rw [hfd_h y hy ε hε, hfd_σ σs hσs_cd s hs y hy ε hε, hf_shift, hg_shift]
      exact hpde_s s hs _ (hmem_ball y hy) ε hε hsm,
    fun u hu y hy ε hε hum ↦ by
      dsimp only [σu']; rw [hfd_h y hy ε hε, hfd_σ σu hσu_cd u hu y hy ε hε, hf_shift, hg_shift]
      exact hpde_u u hu _ (hmem_ball y hy) ε hε hum,
    fun ε hε ↦ by simpa only [σs', σu', shiftNetOmega_neg_cancel] using htan ε hε,
    fun ε hε _ y _ hsol τ hτ ↦ hdec_s ε hε (fun s hs ↦ let ⟨hd, _, hyb, hpb, hσ⟩ := hsol s hs
      ⟨poolNetwork_shift_rescaled_traj kshift hd, trivial, hmem_ball (y s) hyb, hpb, hσ⟩) τ hτ,
    fun ε hε _ y _ hsol τ hτ ↦ hdec_u ε hε (fun s hs ↦ let ⟨hd, _, hyb, hpb, hσ⟩ := hsol s hs
      ⟨poolNetwork_shift_rescaled_traj kshift hd, trivial, hmem_ball (y s) hyb, hpb, hσ⟩) τ hτ⟩

/-- Uniform-$\epsilon_1$ infinite pairwise-disjoint family of hyperbolic slow invariant manifolds
for a pool of $N \ge 1$ oscillators constructed via $2\pi\mathbb{Z}$ translation symmetry in
$\Omega$. -/
theorem poolNetwork_exists_infinitely_many_slowManifolds {I : ℝ → ℝ} {N : ℕ} (hN : 0 < N)
    {lam eta : ℝ} (hlam : 0 < lam) {k : Fin N → ℤ} {r : ℕ}
    {Us Ks : Set ((Fin N → ℝ) × (Fin N → ℝ) × ℝ)}
    (hI : ContDiff ℝ ((r + 2 : ℕ) : WithTop ℕ∞) I) (hr : 1 ≤ r)
    (hUs : IsOpen Us) (hKs_comp : IsCompact Ks) (hKs_sub : Ks ⊆ Us)
    (hne : ∀ y ∈ Us, poolNetworkPiResidual I k y.2.1 y.2.2 ≠ 0) :
    ∃ (S : ℕ) (ε₁ C₀ C₁ μ Cattr δ : ℝ)
      (V K : ℤ → Set ((Fin N → ℝ) × (Fin N → ℝ) × ℝ))
      (h : ℤ → ((Fin N → ℝ) × (Fin N → ℝ) × ℝ) → ℝ → (Fin N → ℝ)),
      0 < S ∧ 0 < ε₁ ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      (∀ m : ℤ,
        let km : Fin N → ℤ := fun j ↦ k j + 2 * (S * m : ℤ)
        let Um : Set ((Fin N → ℝ) × (Fin N → ℝ) × ℝ) :=
          (fun y ↦ (fun i ↦ y.1 i + 2 * ((S * m : ℤ) : ℝ) * Real.pi, y.2)) '' Us
        K m = (fun y ↦ (fun i ↦ y.1 i + 2 * ((S * m : ℤ) : ℝ) * Real.pi, y.2)) '' Ks ∧
        IsOpen (V m) ∧ K m ⊆ V m ∧ V m ⊆ Um ∧ IsCompact (K m) ∧
        Nonempty (K m ≃ₜ Ks) ∧ ((K m).Nonempty ↔ Ks.Nonempty) ∧
        (IsSimplyConnected (K m) ↔ IsSimplyConnected Ks) ∧
        (∀ y ∈ V m, poolNetworkPiResidual I km y.2.1 y.2.2 ≠ 0) ∧
        IsPersistingSlowManifold (poolNetworkFast I) (poolNetworkSlow I lam eta)
          Set.univ Um (K m) Set.univ (poolNetworkPiGraph km) r (V m) ε₁ C₀ (h m)) ∧
      (∀ m : ℤ, ∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
        IsCkInvariantSubmanifold (r + 1 : ℕ∞) (Set.univ ×ˢ V m)
          (partialGraphSet (V m) (fun y ↦ h m y ε)) (2 * N + 1)
          (slowFastRescale (poolNetworkFast I) (poolNetworkSlow I lam eta) ε) ∧
        (ε ≠ 0 → IsCkInvariantSubmanifold (r + 1 : ℕ∞) (Set.univ ×ˢ V m)
          (partialGraphSet (V m) (fun y ↦ h m y ε)) (2 * N + 1)
          (slowFastField (poolNetworkFast I) (poolNetworkSlow I lam eta) ε)) ∧
        IsCompact (partialGraphSet (K m) (fun y ↦ h m y ε)) ∧
        Nonempty (partialGraphSet (K m)
            (poolNetworkPiGraph fun j ↦ k j + 2 * (S * m : ℤ)) ≃ₜ
          partialGraphSet (K m) (fun y ↦ h m y ε)) ∧
        (IsSimplyConnected (partialGraphSet (K m) (fun y ↦ h m y ε)) ↔
          IsSimplyConnected Ks)) ∧
      (∀ m : ℤ, ∀ y ∈ K m, ∀ ε ∈ Metric.ball (0 : ℝ) ε₁, ∀ i : Fin N,
        let km : Fin N → ℤ := fun j ↦ k j + 2 * (S * m : ℤ)
        |h m y ε i - (km i * Real.pi - y.1 i) *
          (1 + ε * lam * (-1 : ℝ) ^ (km i) / poolNetworkPiResidual I km y.2.1 y.2.2)| ≤
          C₁ * ε ^ 2) ∧
      (∀ ε ∈ Metric.ball (0 : ℝ) ε₁, Pairwise fun m₁ m₂ : ℤ ↦
        Disjoint (partialGraphSet (K m₁) (fun y ↦ h m₁ y ε))
          (partialGraphSet (K m₂) (fun y ↦ h m₂ y ε))) ∧
      ((∀ y ∈ Us, ∀ i : Fin N, poolNetworkPiEigval I k y.2.1 y.2.2 i < 0) →
        ∀ m : ℤ, HasFastAttractingDecay (poolNetworkFast I) (poolNetworkSlow I lam eta)
          Set.univ (V m) (h m) ε₁ μ Cattr δ) ∧
      ((∀ y ∈ Us, ∀ i : Fin N, 0 < poolNetworkPiEigval I k y.2.1 y.2.2 i) →
        ∀ m : ℤ, HasFastRepellingDecay (poolNetworkFast I) (poolNetworkSlow I lam eta)
          Set.univ (V m) (h m) ε₁ μ Cattr δ) ∧
      (∀ m : ℤ, HasLocalInvariantFoliations (poolNetworkFast I) (poolNetworkSlow I lam eta)
        Set.univ (V m) (K m) (poolNetworkPiGraph fun j ↦ k j + 2 * (S * m : ℤ))
        (h m) r ε₁ μ Cattr) := by
  have _ := hlam
  obtain ⟨Vs, ε₁, C₀, C₁, μ, Cattr, δ, h, hpers, hC₁, _, _, _, hsq, _, hattr, hrep, hfol, _⟩ :=
    poolNetwork_slowManifold_theorem (lam := lam) (eta := eta) hI hr hUs hKs_comp hKs_sub hne
  rcases hpers with ⟨hVs_open, hKs_subV, hVs_subU, hε₁_pos, hε₁_subI, hC₀_nn,
    hh_cd, hh_zero, _, hh_pde, hh_dist⟩
  have hh0_cont : ContinuousOn (poolNetworkPiGraph k) Ks :=
    (continuous_pi fun i ↦ (continuous_const (y := (k i : ℝ) * Real.pi)).sub
      ((continuous_apply i).comp continuous_fst)).continuousOn
  let i₀ : Fin N := ⟨0, hN⟩
  obtain ⟨R₀, hR₀⟩ := hKs_comp.exists_bound_of_continuousOn
    ((continuous_apply i₀).comp continuous_fst).continuousOn
  let R : ℝ := max R₀ 0 + 1; let S : ℕ := ⌈R / Real.pi⌉₊ + 1
  have hR_lt : ∀ y ∈ Ks, |y.1 i₀| < R := fun y hy ↦ by
    have hb : |y.1 i₀| ≤ R₀ := by simpa [Real.norm_eq_abs] using hR₀ y hy
    linarith [le_max_left R₀ 0, le_max_right R₀ 0]
  have hR_lt_Spi : R < (S : ℝ) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp
    (by have := Nat.le_ceil (R / Real.pi); dsimp only [S]; push_cast; linarith)
  have hfin : Module.finrank ℝ ((Fin N → ℝ) × (Fin N → ℝ) × ℝ) = 2 * N + 1 := by
    simp only [Module.finrank_prod, Module.finrank_pi, Module.finrank_self, Fintype.card_fin]; omega
  have hk1 : (1 : ℕ∞) ≤ (r + 1 : ℕ∞) := by simp
  let V := fun m : ℤ ↦ shiftNetOmega (2 * ((S * m : ℤ) : ℝ) * Real.pi) '' Vs
  let K := fun m : ℤ ↦ shiftNetOmega (2 * ((S * m : ℤ) : ℝ) * Real.pi) '' Ks
  let hm := fun (m : ℤ) y ε ↦ h (shiftNetOmega (-(2 * ((S * m : ℤ) : ℝ) * Real.pi)) y) ε
  have hgraph_eq : ∀ m : ℤ,
      (fun y ↦ poolNetworkPiGraph k (shiftNetOmega (-(2 * ((S * m : ℤ) : ℝ) * Real.pi)) y)) =
        poolNetworkPiGraph (fun j ↦ k j + 2 * (S * m : ℤ)) := fun m ↦ by
    ext y j; simp only [poolNetworkPiGraph, shiftNetOmega]; push_cast; ring
  have hpers_m : ∀ m : ℤ,
      let km : Fin N → ℤ := fun j ↦ k j + 2 * (S * m : ℤ)
      let Um := shiftNetOmega (2 * ((S * m : ℤ) : ℝ) * Real.pi) '' Us
      IsPersistingSlowManifold (poolNetworkFast I) (poolNetworkSlow I lam eta)
        Set.univ Um (K m) Set.univ (poolNetworkPiGraph km) r (V m) ε₁ C₀ (hm m) := fun m ↦ by
    let c : ℝ := 2 * ((S * m : ℤ) : ℝ) * Real.pi
    have hhm_cd : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
        (fun p : ((Fin N → ℝ) × (Fin N → ℝ) × ℝ) × ℝ ↦ hm m p.1 p.2)
        (V m ×ˢ Metric.ball 0 ε₁) :=
      hh_cd.comp ((((contDiff_shiftNetOmega (-c)).comp contDiff_fst).prodMk
        contDiff_snd).of_le le_top).contDiffOn
        (by rintro ⟨_, ε⟩ ⟨⟨y, hy, rfl⟩, hε⟩
            exact ⟨by simpa [shiftNetOmega, c] using hy, hε⟩)
    refine ⟨(shiftNetOmegaHomeomorph c).isOpenMap _ hVs_open, Set.image_mono hKs_subV,
      Set.image_mono hVs_subU, hε₁_pos, hε₁_subI, hC₀_nn, hhm_cd, ?_, fun _ _ _ _ ↦ trivial, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      rw [← hgraph_eq m]; dsimp only [hm]; rw [shiftNetOmega_neg_cancel]; exact hh_zero y hy
    · rintro _ ⟨y, hy, rfl⟩ ε hε
      have hdiff_h : DifferentiableAt ℝ (fun y' ↦ h y' ε)
          (shiftNetOmega (-c) (shiftNetOmega c y)) := by
        rw [shiftNetOmega_neg_cancel]
        exact ((hh_cd.contDiffAt ((hVs_open.prod Metric.isOpen_ball).mem_nhds ⟨hy, hε⟩)).comp y
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by positivity)
      have hfd_comp : fderiv ℝ (fun y' ↦ hm m y' ε) (shiftNetOmega c y) =
          fderiv ℝ (fun y' ↦ h y' ε) y := by
        have hcomp := (hdiff_h.hasFDerivAt.comp (shiftNetOmega c y)
          (hasFDerivAt_shiftNetOmega (-c) (shiftNetOmega c y))).fderiv
        simpa only [Function.comp_def, shiftNetOmega_neg_cancel,
          ContinuousLinearMap.comp_id] using hcomp
      rw [invarianceResidualPDE_apply, hfd_comp]
      change ε • fderiv ℝ (fun y' ↦ h y' ε) y
          (poolNetworkSlow I lam eta (h (shiftNetOmega (-c) (shiftNetOmega c y)) ε)
            (shiftNetOmega c y) ε) -
        poolNetworkFast I (h (shiftNetOmega (-c) (shiftNetOmega c y)) ε) (shiftNetOmega c y) ε = 0
      rw [shiftNetOmega_neg_cancel, poolNetworkFast_shift, poolNetworkSlow_shift]
      exact hh_pde y hy ε hε
    · rintro _ ⟨y, hy, rfl⟩ ε hε
      rw [← hgraph_eq m]; dsimp only [hm]; rw [shiftNetOmega_neg_cancel]; exact hh_dist y hy ε hε
  have htraj_shift : ∀ (m : ℤ) {ε : ℝ} {x : ℝ → Fin N → ℝ} {y : ℝ → (Fin N → ℝ) × (Fin N → ℝ) × ℝ}
      {T δ : ℝ}, (∀ τ ∈ Set.Icc 0 T, HasDerivAt (fun s ↦ (x s, y s))
        (slowFastRescale (poolNetworkFast I) (poolNetworkSlow I lam eta) ε (x τ, y τ)) τ ∧
        x τ ∈ Set.univ ∧ y τ ∈ V m ∧ ‖x τ - hm m (y τ) ε‖ ≤ δ) →
      ∀ τ ∈ Set.Icc 0 T, HasDerivAt
        (fun s ↦ (x s, shiftNetOmega (-(2 * ((S * m : ℤ) : ℝ) * Real.pi)) (y s)))
        (slowFastRescale (poolNetworkFast I) (poolNetworkSlow I lam eta) ε
          (x τ, shiftNetOmega (-(2 * ((S * m : ℤ) : ℝ) * Real.pi)) (y τ))) τ ∧
        x τ ∈ Set.univ ∧ shiftNetOmega (-(2 * ((S * m : ℤ) : ℝ) * Real.pi)) (y τ) ∈ Vs ∧
        ‖x τ - h (shiftNetOmega (-(2 * ((S * m : ℤ) : ℝ) * Real.pi)) (y τ)) ε‖ ≤ δ :=
    fun m {_ _ _ _ _} hsol s hs ↦ let ⟨hd, _, ⟨y₀, hy₀, hy0_eq⟩, hnorm⟩ := hsol s hs
      ⟨poolNetwork_shift_rescaled_traj (S * m) hd, trivial,
        (hy0_eq ▸ shiftNetOmega_neg_cancel _ y₀) ▸ hy₀, hnorm⟩
  refine ⟨S, ε₁, C₀, C₁, μ, Cattr, δ, V, K, hm, Nat.succ_pos _, hε₁_pos, hC₀_nn, hC₁,
    fun m ↦ ?_, fun m ε hε ↦ ?_, ?_, ?_,
    fun hall m ↦ let ⟨hμ, hCa, hδ, hdec⟩ := hattr hall
      ⟨hμ, hCa, hδ, fun ε hε _ _ _ hsol τ hτ ↦ hdec ε hε (htraj_shift m hsol) τ hτ⟩,
    fun hall m ↦ let ⟨hμ, hCa, hδ, hdec⟩ := hrep hall
      ⟨hμ, hCa, hδ, fun ε hε _ _ _ hsol τ hτ ↦ hdec ε hε (htraj_shift m hsol) τ hτ⟩,
    fun m ↦ poolNetwork_shift_foliations (S * m) hVs_open hh_cd hfol⟩
  · let c : ℝ := 2 * ((S * m : ℤ) : ℝ) * Real.pi
    refine ⟨rfl, (shiftNetOmegaHomeomorph c).isOpenMap _ hVs_open, Set.image_mono hKs_subV,
      Set.image_mono hVs_subU, hKs_comp.image (shiftNetOmegaHomeomorph c).continuous,
      ⟨((shiftNetOmegaHomeomorph c).image Ks).symm⟩, Set.image_nonempty,
      (shiftNetOmegaHomeomorph c).isSimplyConnected_image, ?_, hpers_m m⟩
    rintro _ ⟨y₀, hy₀, rfl⟩
    have hpow : ∀ j : Fin N, (-1 : ℝ) ^ (k j + 2 * (S * m : ℤ)) = (-1 : ℝ) ^ (k j) :=
      fun j ↦ zpow_neg_one_add_two_mul (k j) (S * m)
    simpa [poolNetworkPiResidual_apply, shiftNetOmega, hpow] using hne y₀ (hVs_subU hy₀)
  · let c : ℝ := 2 * ((S * m : ℤ) : ℝ) * Real.pi
    have hVm_open : IsOpen (V m) := (shiftNetOmegaHomeomorph c).isOpenMap _ hVs_open
    have hhm_cd : ContDiffOn ℝ (r + 1 : ℕ∞) (fun y ↦ hm m y ε) (V m) :=
      (hh_cd.comp (((contDiff_shiftNetOmega (-c)).prodMk contDiff_const).of_le le_top).contDiffOn
        (by rintro _ ⟨y, hy, rfl⟩; exact ⟨by simpa [shiftNetOmega, c] using hy, hε⟩)).of_le
        (le_of_eq (by push_cast; rfl))
    have hh0_contK : ContinuousOn (poolNetworkPiGraph fun j ↦ k j + 2 * (S * m : ℤ)) (K m) :=
      hgraph_eq m ▸ hh0_cont.comp (shiftNetOmegaHomeomorph (-c)).continuous.continuousOn
        fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ by simpa [shiftNetOmega, c] using hy
    have hhm_contK := hhm_cd.continuousOn.mono (Set.image_mono hKs_subV)
    obtain ⟨_, _, _, _, _, _, _, _, _, hpde_m, _⟩ := hpers_m m
    exact ⟨by rw [← hfin]; exact (isCkInvariantSubmanifold_slowFastRescale_iff hk1 isOpen_univ
        hVm_open ε hhm_cd (fun _ _ ↦ trivial)).mpr fun y hy ↦ hpde_m y hy ε hε,
      fun hε_ne ↦ by rw [← hfin]; exact (isCkInvariantSubmanifold_slowFastField_iff hk1 isOpen_univ
        hVm_open hε_ne hhm_cd (fun _ _ ↦ trivial)).mpr fun y hy ↦ hpde_m y hy ε hε,
      isCompact_partialGraphSet (hKs_comp.image (shiftNetOmegaHomeomorph c).continuous) hhm_contK,
      ⟨partialGraphHomeomorphBetween hh0_contK hhm_contK⟩,
      by rw [isSimplyConnected_partialGraphSet_iff hhm_contK]
         exact (shiftNetOmegaHomeomorph c).isSimplyConnected_image⟩
  · intro m y hy ε hε i km; rcases hy with ⟨y₀, hy₀, rfl⟩
    have hpow : ∀ j : Fin N, (-1 : ℝ) ^ (km j) = (-1 : ℝ) ^ (k j) :=
      fun j ↦ zpow_neg_one_add_two_mul (k j) (S * m)
    have hres : poolNetworkPiResidual I km y₀.2.1 y₀.2.2 =
        poolNetworkPiResidual I k y₀.2.1 y₀.2.2 := by simp [poolNetworkPiResidual_apply, hpow]
    have hang : (km i : ℝ) * Real.pi -
        (shiftNetOmega (2 * ((S * m : ℤ) : ℝ) * Real.pi) y₀).1 i =
        (k i : ℝ) * Real.pi - y₀.1 i := by simp only [km, shiftNetOmega]; push_cast; ring
    change |hm m (shiftNetOmega (2 * ((S * m : ℤ) : ℝ) * Real.pi) y₀) ε i -
      ((km i : ℝ) * Real.pi - (shiftNetOmega (2 * ((S * m : ℤ) : ℝ) * Real.pi) y₀).1 i) *
      (1 + ε * lam * (-1 : ℝ) ^ (km i) / poolNetworkPiResidual I km y₀.2.1 y₀.2.2)| ≤ C₁ * ε ^ 2
    dsimp only [hm]; rw [shiftNetOmega_neg_cancel, hpow, hres, hang]; exact hsq y₀ hy₀ ε hε i
  · intro ε _ m₁ m₂ hne_m; rw [Set.disjoint_left]
    rintro ⟨ω, y⟩ ⟨⟨y₁, hy₁, hy1_eq⟩, _⟩ ⟨⟨y₂, hy₂, hy2_eq⟩, _⟩
    have h1 := congrFun (congrArg Prod.fst (hy1_eq.trans hy2_eq.symm)) i₀
    simp only [shiftNetOmega] at h1
    have hdiff_eq : (2 : ℝ) * ((S : ℝ) * ((m₁ - m₂ : ℤ) : ℝ)) * Real.pi = y₂.1 i₀ - y₁.1 i₀ := by
      push_cast at h1 ⊢; linarith
    have hS_le : (S : ℝ) ≤ (S : ℝ) * |((m₁ - m₂ : ℤ) : ℝ)| :=
      le_mul_of_one_le_right (Nat.cast_nonneg S)
        (by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne_m))
    have hbound1 : 2 * R < |y₂.1 i₀ - y₁.1 i₀| := by
      rw [← hdiff_eq, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)), abs_of_pos Real.pi_pos]
      nlinarith [hR_lt_Spi, Real.pi_pos, hS_le]
    linarith [abs_sub (y₂.1 i₀) (y₁.1 i₀), hR_lt y₂ hy₂, hR_lt y₁ hy₁]

end HyperbolicPoolManifolds

/-! ### Section 4.3.2: Non-hyperbolic candidate slow manifolds -/

section NonHyperbolicCandidate

/-- Rank-one fast Fréchet derivative on the zero-error locus
$I(\theta) = \sum_{j=1}^N \alpha_j \cos(\Omega_j + \omega_j)$: $\mathrm{d}_\omega f(\omega, y, 0)$
equals $\varphi \otimes v$ with $v_i = \sin(\Omega_i + \omega_i)$ and
$\varphi(w) = -\sum_j \alpha_j \sin(\Omega_j + \omega_j) w_j$. -/
theorem poolNetwork_fderiv_fast_at_errorZero {I : ℝ → ℝ} {N : ℕ}
    {ω Ω α : Fin N → ℝ} {θ : ℝ} (herr : poolNetworkError I ω Ω α θ = 0) :
    let v : Fin N → ℝ := fun i ↦ Real.sin (Ω i + ω i)
    let φ : (Fin N → ℝ) →ₗ[ℝ] ℝ :=
      ∑ j : Fin N, (-(α j * Real.sin (Ω j + ω j))) • LinearMap.proj (R := ℝ) j
    DifferentiableAt ℝ (fun ω' ↦ poolNetworkFast I ω' (Ω, α, θ) 0) ω ∧
      (fderiv ℝ (fun ω' ↦ poolNetworkFast I ω' (Ω, α, θ) 0) ω).toLinearMap =
        φ.smulRight v ∧
      φ v = -(∑ j : Fin N, α j * Real.sin (Ω j + ω j) ^ 2) := by
  intro v φ; have hfd := hasFDerivAt_poolNetworkFast_omega I (Ω, α, θ) ω
  refine ⟨hfd.differentiableAt, ?_, ?_⟩
  · apply LinearMap.ext; intro w; ext i; rw [ContinuousLinearMap.coe_coe, hfd.fderiv]
    simp only [ContinuousLinearMap.pi_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply,
      LinearMap.smulRight_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      Pi.smul_apply, smul_eq_mul, herr, mul_zero, zero_smul, zero_add, v, φ, neg_mul]
    rw [Finset.sum_neg_distrib]; ring
  · simp only [φ, v, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact complexified spectrum on the zero-error candidate manifold for $N \ge 2$ whenever
$v_i = \sin(\Omega_i + \omega_i)$ is nonzero:
$\sigma_{\mathbb{C}}(\mathrm{d}_\omega f) = \{0, -\sum_i \alpha_i \sin^2(\Omega_i + \omega_i)\}$. -/
theorem poolNetwork_errorZero_spectrum {I : ℝ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    {ω Ω α : Fin N → ℝ} {θ : ℝ} (herr : poolNetworkError I ω Ω α θ = 0)
    (hv : (fun i : Fin N ↦ Real.sin (Ω i + ω i)) ≠ 0) (z : ℂ) :
    z ∈ complexifiedSpectrum
        (fderiv ℝ (fun ω' ↦ poolNetworkFast I ω' (Ω, α, θ) 0) ω).toLinearMap ↔
      z = 0 ∨ z = ((-(∑ i : Fin N, α i * Real.sin (Ω i + ω i) ^ 2) : ℝ) : ℂ) := by
  obtain ⟨_, hL, hφv⟩ := poolNetwork_fderiv_fast_at_errorZero herr
  rw [hL, mem_complexifiedSpectrum_smulRight_iff (by simpa [Module.finrank_pi] using hN) _ hv, hφv]

/-- Explicit eigenvector of the fast Jacobian on the zero-error locus:
$v_i = \sin(\Omega_i + \omega_i)$ has eigenvalue $-\sum_i \alpha_i \sin^2(\Omega_i + \omega_i)$,
and whenever $N \ge 1$ and $\sin(\Omega_0 + \omega_0) \ne 0$, $u_i = \sin(\Omega_i + \omega_i) /
\sin(\Omega_0 + \omega_0)$ satisfies $u_0 = 1$ with the same eigenvalue. -/
theorem poolNetwork_errorZero_eigenvector {I : ℝ → ℝ} {N : ℕ}
    {ω Ω α : Fin N → ℝ} {θ : ℝ} (herr : poolNetworkError I ω Ω α θ = 0) :
    let L := (fderiv ℝ (fun ω' ↦ poolNetworkFast I ω' (Ω, α, θ) 0) ω)
    let eig : ℝ := -(∑ i : Fin N, α i * Real.sin (Ω i + ω i) ^ 2)
    let v : Fin N → ℝ := fun i ↦ Real.sin (Ω i + ω i)
    L v = eig • v ∧
      ∀ (hN : 0 < N), Real.sin (Ω ⟨0, hN⟩ + ω ⟨0, hN⟩) ≠ 0 →
        let u : Fin N → ℝ := fun i ↦ Real.sin (Ω i + ω i) / Real.sin (Ω ⟨0, hN⟩ + ω ⟨0, hN⟩)
        u ⟨0, hN⟩ = 1 ∧ L u = eig • u := by
  intro L eig v; obtain ⟨_, hL, hφv⟩ := poolNetwork_fderiv_fast_at_errorZero herr
  have hLv : L v = eig • v := by change L.toLinearMap v = _; rw [hL, LinearMap.smulRight_apply, hφv]
  refine ⟨hLv, fun hN hsin0 ↦ ⟨div_self hsin0, ?_⟩⟩
  rw [show (fun i ↦ Real.sin (Ω i + ω i) / Real.sin (Ω ⟨0, hN⟩ + ω ⟨0, hN⟩)) =
    (Real.sin (Ω ⟨0, hN⟩ + ω ⟨0, hN⟩))⁻¹ • v by ext i; simp [v, div_eq_inv_mul],
    map_smul, hLv, smul_comm]

/-- Failure of fast normal hyperbolicity on the zero-error locus for $N \ge 2$: every point with
$I(\theta) = \sum_j \alpha_j \cos(\Omega_j + \omega_j)$ has $0 \in \sigma_{\mathbb{C}}
(\mathrm{d}_\omega f)$. -/
theorem poolNetwork_errorZero_not_normallyHyperbolic {I : ℝ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    {Uf : Set (Fin N → ℝ)} {Us : Set ((Fin N → ℝ) × (Fin N → ℝ) × ℝ)}
    {h0 : ((Fin N → ℝ) × (Fin N → ℝ) × ℝ) → (Fin N → ℝ)}
    {y₀ : (Fin N → ℝ) × (Fin N → ℝ) × ℝ} (hy₀ : y₀ ∈ Us)
    (herr : poolNetworkError I (h0 y₀) y₀.1 y₀.2.1 y₀.2.2 = 0) :
    (0 : ℂ) ∈ complexifiedSpectrum
        (fderiv ℝ (fun ω' ↦ poolNetworkFast I ω' y₀ 0) (h0 y₀)).toLinearMap ∧
      ¬ IsNormallyHyperbolicFast (poolNetworkFast I) Uf Us h0 := by
  have h0_mem : (0 : ℂ) ∈ complexifiedSpectrum
      (fderiv ℝ (fun ω' ↦ poolNetworkFast I ω' y₀ 0) (h0 y₀)).toLinearMap := by
    by_cases hv : (fun i : Fin N ↦ Real.sin (y₀.1 i + h0 y₀ i)) = 0
    · obtain ⟨_, hL, _⟩ := poolNetwork_fderiv_fast_at_errorZero herr
      rw [show (fderiv ℝ (fun ω' ↦ poolNetworkFast I ω' y₀ 0) (h0 y₀)).toLinearMap = 0 by
        rw [hL, hv]; ext w i; simp]
      exact mem_complexifiedSpectrum_of_smul (v := Pi.basisFun ℝ (Fin N) ⟨0, by omega⟩)
        ((Pi.basisFun ℝ (Fin N)).ne_zero _) (by simp)
    · exact (poolNetwork_errorZero_spectrum hN herr hv 0).mpr (Or.inl rfl)
  exact ⟨h0_mem, fun hnh ↦ (hnh.2 y₀ hy₀).2 0 h0_mem Complex.zero_re⟩

/-- Non-nilpotency of the fast Jacobian on the zero-error locus whenever
$\sum_{i=1}^N \alpha_i \sin^2(\Omega_i + \omega_i) \ne 0$: every power $L^m$ ($m \in \mathbb{N}$)
is nonzero and `¬ IsNilpotent L`. -/
theorem poolNetwork_errorZero_not_nilpotent {I : ℝ → ℝ} {N : ℕ}
    {ω Ω α : Fin N → ℝ} {θ : ℝ} (herr : poolNetworkError I ω Ω α θ = 0)
    (hsum : (∑ i : Fin N, α i * Real.sin (Ω i + ω i) ^ 2) ≠ 0) :
    let L := (fderiv ℝ (fun ω' ↦ poolNetworkFast I ω' (Ω, α, θ) 0) ω).toLinearMap
    (∀ m : ℕ, L ^ m ≠ 0) ∧ ¬ IsNilpotent L := by
  intro L; obtain ⟨_, hL, hφv⟩ := poolNetwork_fderiv_fast_at_errorZero herr
  let v : Fin N → ℝ := fun i ↦ Real.sin (Ω i + ω i)
  let eig : ℝ := -(∑ i : Fin N, α i * Real.sin (Ω i + ω i) ^ 2)
  have hv_ne : v ≠ 0 := fun hv0 ↦ hsum <| Finset.sum_eq_zero fun i _ ↦ by
    have hi : Real.sin (Ω i + ω i) = 0 := congrFun hv0 i; rw [hi]; norm_num
  have hLv : L v = eig • v := by dsimp only [L]; rw [hL, LinearMap.smulRight_apply, hφv]
  have hpow : ∀ m : ℕ, (L ^ m) v = eig ^ m • v := fun m ↦ by
    induction m with | zero => simp | succ m ih =>
      rw [pow_succ']; change L ((L ^ m) v) = _; rw [ih, map_smul, hLv, smul_smul, ← pow_succ]
  have hne : ∀ m : ℕ, L ^ m ≠ 0 := fun m h0 ↦
    smul_ne_zero (pow_ne_zero m (neg_ne_zero.mpr hsum)) hv_ne (by rw [← hpow m, h0]; rfl)
  exact ⟨hne, fun ⟨m, hm⟩ ↦ hne m hm⟩

end NonHyperbolicCandidate

/-! ### Intended-domain $N = 3$ witnesses on the three-frequency cosine signal -/

section IntendedDomainWitnesses

private lemma threeFreq_gt_three {θ : ℝ} (hθ : |θ| < 1 / 1000) :
    3 < (13 / 10 : ℝ) * Real.cos (30 * θ) + Real.cos (30 * Real.sqrt 2 * θ) +
      (14 / 10 : ℝ) * Real.cos (30 * Real.pi / Real.sqrt 2 * θ) := by
  have hcos_bd : ∀ c : ℝ, 0 < c → |Real.cos (c * θ) - 1| ≤ c * |θ| := fun c hc ↦ by
    simpa [Real.cos_zero, abs_mul, abs_of_pos hc] using Real.abs_cos_sub_cos_le (c * θ) 0
  have hc1 := (abs_le.mp (hcos_bd 30 (by norm_num))).1
  have hc2 := (abs_le.mp (hcos_bd (30 * Real.sqrt 2) (by positivity))).1
  have hc3 := (abs_le.mp (hcos_bd (30 * Real.pi / Real.sqrt 2) (by positivity))).1
  have hsqrt_gt1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_lt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hcoeff : 30 * Real.pi / Real.sqrt 2 ≤ 120 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos, Real.pi_lt_four]
  nlinarith [abs_nonneg θ]

/-- Intended-domain $N = 3$ witnesses on
$I(\theta) = 1.3 \cos(30\theta) + \cos(30\sqrt{2}\,\theta) + 1.4 \cos((30\pi/\sqrt{2})\theta)$
($\lambda = 1$, $\eta = 10$): realizes (1) attracting ($k = (0, 0, 0)$), (2) repelling
($k = (1, 1, 1)$), (3) saddle ($k = (0, 1, 0)$) critical manifolds with persisting slow manifold
and local invariant foliations, and (4) a non-hyperbolic, non-nilpotent zero-error candidate
manifold point. -/
theorem poolNetwork_threeOsc_witnesses :
    let I : ℝ → ℝ := fun θ ↦
      (13 / 10 : ℝ) * Real.cos (30 * θ) + Real.cos (30 * Real.sqrt 2 * θ) +
        (14 / 10 : ℝ) * Real.cos (30 * Real.pi / Real.sqrt 2 * θ)
    let U : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ) :=
      Set.univ ×ˢ Metric.ball (0 : Fin 3 → ℝ) (1 / 2) ×ˢ Set.Ioo (-(1 / 1000)) (1 / 1000)
    let K : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ) :=
      Metric.closedBall (0 : Fin 3 → ℝ) 1 ×ˢ Metric.closedBall (0 : Fin 3 → ℝ) (1 / 4) ×ˢ
        Set.Icc (-(1 / 2000)) (1 / 2000)
    IsAttractingSlowFastCritical (poolNetworkFast I) Set.univ U
        (poolNetworkPiGraph (![0, 0, 0] : Fin 3 → ℤ)) ∧
      IsRepellingSlowFastCritical (poolNetworkFast I) Set.univ U
        (poolNetworkPiGraph (![1, 1, 1] : Fin 3 → ℤ)) ∧
      IsSaddleSlowFastCritical (poolNetworkFast I) Set.univ U
        (poolNetworkPiGraph (![0, 1, 0] : Fin 3 → ℤ)) ∧
      (∃ (Vs : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ)) (ε₁ C₀ μ Cattr : ℝ)
        (h : ((Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ) → ℝ → (Fin 3 → ℝ)),
        IsPersistingSlowManifold (poolNetworkFast I) (poolNetworkSlow I 1 10)
          Set.univ U K Set.univ (poolNetworkPiGraph (![0, 1, 0] : Fin 3 → ℤ)) 1 Vs ε₁ C₀ h ∧
        HasLocalInvariantFoliations (poolNetworkFast I) (poolNetworkSlow I 1 10)
          Set.univ Vs K (poolNetworkPiGraph (![0, 1, 0] : Fin 3 → ℤ)) h 1 ε₁ μ Cattr) ∧
      (let ω : Fin 3 → ℝ := fun _ ↦ Real.pi / 3
       let Ω : Fin 3 → ℝ := 0
       let α : Fin 3 → ℝ := ![37 / 10, 37 / 10, 0]
       poolNetworkError I ω Ω α 0 = 0 ∧
       (0 : ℂ) ∈ complexifiedSpectrum
         (fderiv ℝ (fun ω' ↦ poolNetworkFast I ω' (Ω, α, 0) 0) ω).toLinearMap ∧
       ¬ IsNilpotent
         (fderiv ℝ (fun ω' ↦ poolNetworkFast I ω' (Ω, α, 0) 0) ω).toLinearMap) := by
  intro I U K
  have hI_cd : ContDiff ℝ ((1 + 2 : ℕ) : WithTop ℕ∞) I :=
    ((contDiff_const.mul ((Real.contDiff_cos.of_le le_top).comp
      (contDiff_const.mul contDiff_id))).add
      ((Real.contDiff_cos.of_le le_top).comp (contDiff_const.mul contDiff_id))).add
      (contDiff_const.mul ((Real.contDiff_cos.of_le le_top).comp (contDiff_const.mul contDiff_id)))
  have hU_open : IsOpen U := isOpen_univ.prod (Metric.isOpen_ball.prod isOpen_Ioo)
  have hK_comp : IsCompact K :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod isCompact_Icc)
  have hK_sub : K ⊆ U := fun ⟨Ω, α, θ⟩ ⟨_, hα, hθ1, hθ2⟩ ↦ ⟨trivial,
    Metric.closedBall_subset_ball (by norm_num : (1 / 4 : ℝ) < 1 / 2) hα, by linarith, by linarith⟩
  have hres_pos : ∀ (k : Fin 3 → ℤ), ∀ y ∈ U, 0 < poolNetworkPiResidual I k y.2.1 y.2.2 := by
    rintro k ⟨Ω, α, θ⟩ ⟨_, hα, hθ1, hθ2⟩
    have hI3 : 3 < I θ := threeFreq_gt_three (abs_lt.mpr ⟨hθ1, hθ2⟩)
    have hterm : ∀ j : Fin 3, |(-1 : ℝ) ^ (k j) * α j| < 1 / 2 := fun j ↦ by
      have h1 : ‖α‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hα
      rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_le_pi_norm α j) h1
    have hsum_le : |∑ j : Fin 3, (-1 : ℝ) ^ (k j) * α j| < 3 / 2 :=
      (Finset.abs_sum_le_sum_abs _ _).trans_lt
        (by rw [Fin.sum_univ_three]; linarith [hterm 0, hterm 1, hterm 2])
    rw [poolNetworkPiResidual_apply]; linarith [(abs_lt.mp hsum_le).2]
  have hattr := poolNetwork_isAttractingSlowFastCritical hU_open (k := ![0, 0, 0]) fun y hy i ↦ by
    rw [← poolNetworkPiEigval_lt_zero_iff]
    change -((-1 : ℝ) ^ (![0, 0, 0] : Fin 3 → ℤ) i) * poolNetworkPiResidual I _ y.2.1 y.2.2 < 0
    rw [show (![0, 0, 0] : Fin 3 → ℤ) i = 0 by fin_cases i <;> rfl, zpow_zero]
    linarith [hres_pos (![0, 0, 0] : Fin 3 → ℤ) y hy]
  have hrep := poolNetwork_isRepellingSlowFastCritical hU_open (k := ![1, 1, 1]) fun y hy i ↦ by
    rw [← poolNetworkPiEigval_gt_zero_iff]
    change 0 < -((-1 : ℝ) ^ (![1, 1, 1] : Fin 3 → ℤ) i) * poolNetworkPiResidual I _ y.2.1 y.2.2
    rw [show (![1, 1, 1] : Fin 3 → ℤ) i = 1 by fin_cases i <;> rfl, zpow_one]
    linarith [hres_pos (![1, 1, 1] : Fin 3 → ℤ) y hy]
  have hsad := poolNetwork_isSaddleSlowFastCritical hU_open (k := ![0, 1, 0])
    (fun y hy ↦ (hres_pos _ y hy).ne')
    (fun y hy hall ↦ by
      have h1 := hall 1; change -((-1 : ℝ) ^ _) * poolNetworkPiResidual I _ y.2.1 y.2.2 < 0 at h1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, zpow_one, neg_neg, one_mul] at h1
      linarith [hres_pos ![0, 1, 0] y hy])
    (fun y hy hall ↦ by
      have h0 := hall 0; change 0 < -((-1 : ℝ) ^ _) * poolNetworkPiResidual I _ y.2.1 y.2.2 at h0
      simp only [Matrix.cons_val_zero, zpow_zero, neg_mul, one_mul] at h0
      linarith [hres_pos ![0, 1, 0] y hy])
  obtain ⟨Vs, ε₁, C₀, _, μ, Cattr, _, h, hpers, _, _, _, _, _, _, _, _, hfol, _⟩ :=
    poolNetwork_slowManifold_theorem (I := I) (lam := 1) (eta := 10) (k := ![0, 1, 0]) (r := 1)
      hI_cd le_rfl hU_open hK_comp hK_sub fun y hy ↦ (hres_pos _ y hy).ne'
  refine ⟨hattr, hrep, hsad, ⟨Vs, ε₁, C₀, μ, Cattr, h, hpers, hfol⟩, ?_⟩
  let ω : Fin 3 → ℝ := fun _ ↦ Real.pi / 3; let Ω : Fin 3 → ℝ := 0
  let α : Fin 3 → ℝ := ![37 / 10, 37 / 10, 0]
  have herr0 : poolNetworkError I ω Ω α 0 = 0 := by
    rw [poolNetworkError_apply, Fin.sum_univ_three]
    simp [I, ω, Ω, α, Real.cos_pi_div_three]; norm_num
  have hsum_ne : (∑ i : Fin 3, α i * Real.sin (Ω i + ω i) ^ 2) ≠ 0 := by
    rw [Fin.sum_univ_three]; simp [ω, Ω, α, Real.sin_pi_div_three]
  exact ⟨herr0, (poolNetwork_errorZero_not_normallyHyperbolic (N := 3) (by omega)
      (Uf := Set.univ) (Us := Set.univ) (h0 := fun _ ↦ ω) (y₀ := (Ω, α, 0)) trivial herr0).1,
    (poolNetwork_errorZero_not_nilpotent herr0 hsum_ne).2⟩

end IntendedDomainWitnesses

end Papers.arxiv_2108_07423
