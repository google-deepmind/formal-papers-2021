module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ege Coban, Ilmar Gahramanov, Dilara Kosva,
   "Variational symmetries of Lagrangian systems with higher-order derivatives",
   arXiv:2112.13440 (v2), https://arxiv.org/abs/2112.13440, DOI:
   https://doi.org/10.1140/epjp/s13360-023-04241-5. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13440.HighOrder

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Cyclic Coordinates, Ostrogradsky Conjugate Momentum, and Gauge Elimination

Second-order Ostrogradsky conjugate momentum, cyclic coordinates, total time-derivative and
Clairaut mixed-partial lemmas, and gauge elimination by adding a total time derivative.

## Main declarations

* Conjugate momentum & cyclic coordinates: `Papers.arxiv_2112_13440.conjugateMomentum2`,
  `Papers.arxiv_2112_13440.IsCyclicCoord2`,
  `Papers.arxiv_2112_13440.hasDerivAt_conjugateMomentum2`,
  `Papers.arxiv_2112_13440.hasDerivAt_conjugateMomentum2_eq_zero`,
  `Papers.arxiv_2112_13440.conjugateMomentum2_const_of_cyclic`,
  `Papers.arxiv_2112_13440.hasDerivAt_conjugateMomentum2_sub_gauge`,
  `Papers.arxiv_2112_13440.conjugateMomentum2_sub_gauge_const`.
* Total derivatives, Schwarz symmetry & gauge elimination:
  `Papers.arxiv_2112_13440.totalDeriv1`,
  `Papers.arxiv_2112_13440.hasDerivAt_totalDeriv1`,
  `Papers.arxiv_2112_13440.totalDeriv1_eq_deriv`,
  `Papers.arxiv_2112_13440.contDiffAt_totalDeriv1`,
  `Papers.arxiv_2112_13440.jetPartial_totalDeriv1_zero`,
  `Papers.arxiv_2112_13440.jetPartial_totalDeriv1_one`,
  `Papers.arxiv_2112_13440.jetPartial_totalDeriv1_two`,
  `Papers.arxiv_2112_13440.gaugeShiftLagrangian2`,
  `Papers.arxiv_2112_13440.isCyclicCoord2_gaugeShiftLagrangian2`,
  `Papers.arxiv_2112_13440.conjugateMomentum2_gaugeShiftLagrangian2`,
  `Papers.arxiv_2112_13440.eulerLagrange2_gaugeShiftLagrangian2`.
* Jet & partial-derivative API: `Papers.arxiv_2112_13440.jetVec_zero`,
  `Papers.arxiv_2112_13440.jetVec_one`, `Papers.arxiv_2112_13440.jetTrunc_zero`,
  `Papers.arxiv_2112_13440.jetTrunc_one`, `Papers.arxiv_2112_13440.contDiff_jetProj`,
  `Papers.arxiv_2112_13440.contDiff_jetProj_coord`,
  `Papers.arxiv_2112_13440.contDiffAt_jetPartial_along`,
  `Papers.arxiv_2112_13440.contDiffAt_jetTrunc_comp`,
  `Papers.arxiv_2112_13440.jetPartial_comm`,
  `Papers.arxiv_2112_13440.jetPartial_timePartial`,
  `Papers.arxiv_2112_13440.jetTrunc_patchJet_castSucc`,
  `Papers.arxiv_2112_13440.jetTrunc_patchJet_last`,
  `Papers.arxiv_2112_13440.hasDerivAt_jetPartial_patch`.

## Source correspondence

Read against `varsym.tex` (`arXiv:2112.13440v2`,
`varsym.tex:208-258`): eqs. `(215)`, `(237)-(241)`, `(251)-(256)`.

## Formalization Notes

None in Section 3 (line 219 prints `t` for `t'` on the RHS of  and line
245 omits subscript `i` on `\dot{x}` in the last term).
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2112_13440

private lemma cdJet2Comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : WithTop ℕ∞} {G : E → ℝ → F} {J : ℝ → E}
    {t : ℝ} (hG : ContDiffAt ℝ m (Function.uncurry G) (J t, t)) (hJ : ContDiffAt ℝ m J t) :
    ContDiffAt ℝ m (fun s ↦ G (J s) s) t := hG.comp₂ hJ contDiffAt_id

private lemma evJet2Comp {E : Type*} [TopologicalSpace E] {P : E × ℝ → Prop}
    {J : ℝ → E} {t : ℝ} (hJ : ContinuousAt J t) (hP : ∀ᶠ p in 𝓝 (J t, t), P p) :
    ∀ᶠ s in 𝓝 t, P (J s, s) := (hJ.prodMk continuous_id.continuousAt).preimage_mem_nhds hP

/-- Smoothness of projection onto the `k`-th jet slot on `(Fin M → Fin n → ℝ) × ℝ`. -/
theorem contDiff_jetProj (M n : ℕ) (k : Fin M) :
    ContDiff ℝ ⊤ (fun p : (Fin M → Fin n → ℝ) × ℝ ↦ p.1 k) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ Fin n → ℝ) k).comp
    (ContinuousLinearMap.fst ℝ (Fin M → Fin n → ℝ) ℝ)).contDiff

/-- Smoothness of projection onto coordinate `(k, i)` on `(Fin M → Fin n → ℝ) × ℝ`. -/
theorem contDiff_jetProj_coord (M n : ℕ) (k : Fin M) (i : Fin n) :
    ContDiff ℝ ⊤ (fun p : (Fin M → Fin n → ℝ) × ℝ ↦ p.1 k i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).contDiff.comp (contDiff_jetProj M n k)

/-- Smoothness of `s ↦ jetPartial F k i (jetVec N x s) s` when `F` is `C^(m + 1)` and `x` is
`C^(N + m)`. -/
theorem contDiffAt_jetPartial_along {N n m : ℕ} {F : (Fin (N + 1) → Fin n → ℝ) → ℝ → ℝ}
    {x : ℝ → (Fin n → ℝ)} {t : ℝ}
    (hF : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry F) (jetVec N x t, t))
    (hx : ContDiffAt ℝ ((N + m : ℕ) : WithTop ℕ∞) x t) (k : Fin (N + 1)) (i : Fin n) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (fun s ↦ jetPartial F k i (jetVec N x s) s) t :=
  cdJet2Comp (contDiffAt_jetPartial hF k i) (contDiffAt_jetVec hx)

private lemma cdJP1 {M n : ℕ} {F : (Fin M → Fin n → ℝ) → ℝ → ℝ} {J : Fin M → Fin n → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (J, t)) (k : Fin M) (i : Fin n) :
    ContDiffAt ℝ 1 (Function.uncurry (jetPartial F k i)) (J, t) := by
  exact_mod_cast contDiffAt_jetPartial (m := 1) (by exact_mod_cast hF) k i

private lemma cdJP2 {M n : ℕ} {F : (Fin M → Fin n → ℝ) → ℝ → ℝ} {J : Fin M → Fin n → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 3 (Function.uncurry F) (J, t)) (k : Fin M) (i : Fin n) :
    ContDiffAt ℝ 2 (Function.uncurry (jetPartial F k i)) (J, t) := by
  exact_mod_cast contDiffAt_jetPartial (m := 2) (by exact_mod_cast hF) k i

private lemma hdDeriv2 {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
  simpa [iteratedDeriv_succ, iteratedDeriv_one] using
    (differentiableAt_iteratedDeriv_of_contDiffAt (k := 1) (by exact_mod_cast hf)).hasDerivAt

private lemma el2Zero {n : ℕ} {L : (Fin 3 → Fin n → ℝ) → ℝ → ℝ} {I : Set ℝ}
    {x : ℝ → (Fin n → ℝ)} {t : ℝ} (ht : t ∈ I) (hEL : IsEulerLagrange2On L I x) (k : Fin n) :
    ContDiffAt ℝ 4 x t ∧ eulerLagrange2 L x t k = 0 := by
  have h := (isEulerLagrangeOn_iff 2 L I x).mp ((isEulerLagrange2On_iff_high L I x).mp hEL)
  exact ⟨h.1 t ht, by rw [eulerLagrange2_eq_high]; exact h.2 t ht k⟩

/-- Level-0 evaluation of `jetVec`. -/
theorem jetVec_zero {N n : ℕ} (x : ℝ → Fin n → ℝ) (t : ℝ) : jetVec N x t 0 = x t := by
  ext i; simp [jetVec_apply]

/-- Level-1 evaluation of `jetVec`. -/
theorem jetVec_one {N n : ℕ} {x : ℝ → Fin n → ℝ} {t : ℝ} (hx : DifferentiableAt ℝ x t) :
    jetVec (N + 1) x t 1 = deriv x t := by
  ext i; simp [jetVec_apply, (hasDerivAt_pi.1 hx.hasDerivAt i).deriv]

/-- Level-0 evaluation of `jetTrunc 2`. -/
theorem jetTrunc_zero {n : ℕ} (J : Fin 3 → Fin n → ℝ) : jetTrunc 2 J 0 = J 0 :=
  funext fun i ↦ jetTrunc_apply 2 J 0 i

/-- Level-1 evaluation of `jetTrunc 2`. -/
theorem jetTrunc_one {n : ℕ} (J : Fin 3 → Fin n → ℝ) : jetTrunc 2 J 1 = J 1 :=
  funext fun i ↦ jetTrunc_apply 2 J 1 i

/-! ### 1. Ostrogradsky Conjugate Momentum and Cyclic Coordinates -/

section ConjugateMomentum

/-- Ostrogradsky conjugate momentum of coordinate `k` for a second-order Lagrangian `L'`. -/
noncomputable def conjugateMomentum2 {n : ℕ} (L' : (Fin 3 → Fin n → ℝ) → ℝ → ℝ)
    (x' : ℝ → (Fin n → ℝ)) (t' : ℝ) (k : Fin n) : ℝ :=
  jetPartial L' 1 k (jetVec 2 x' t') t' - deriv (fun s ↦ jetPartial L' 2 k (jetVec 2 x' s) s) t'

/-- Definitional unfolding of `conjugateMomentum2`. -/
theorem conjugateMomentum2_def {n : ℕ} (L' : (Fin 3 → Fin n → ℝ) → ℝ → ℝ)
    (x' : ℝ → (Fin n → ℝ)) (t' : ℝ) (k : Fin n) :
    conjugateMomentum2 L' x' t' k = jetPartial L' 1 k (jetVec 2 x' t') t' -
      deriv (fun s ↦ jetPartial L' 2 k (jetVec 2 x' s) s) t' := (rfl)

/-- Coordinate `k` is cyclic (ignorable) for `L'` when `∂L'/∂x_k = 0` everywhere on jet space. -/
def IsCyclicCoord2 {n : ℕ} (L' : (Fin 3 → Fin n → ℝ) → ℝ → ℝ) (k : Fin n) : Prop :=
  ∀ J t', jetPartial L' 0 k J t' = 0

/-- Characterization of `IsCyclicCoord2`. -/
@[simp] theorem isCyclicCoord2_iff {n : ℕ} (L' : (Fin 3 → Fin n → ℝ) → ℝ → ℝ) (k : Fin n) :
    IsCyclicCoord2 L' k ↔ ∀ J t', jetPartial L' 0 k J t' = 0 := Iff.rfl

/-- Time derivative of conjugate momentum along a `C^4` curve `x'` and `C^3` `L'`. -/
theorem hasDerivAt_conjugateMomentum2 {n : ℕ} {L' : (Fin 3 → Fin n → ℝ) → ℝ → ℝ}
    {x' : ℝ → (Fin n → ℝ)} {t' : ℝ}
    (hL' : ContDiffAt ℝ 3 (Function.uncurry L') (jetVec 2 x' t', t'))
    (hx' : ContDiffAt ℝ 4 x' t') (k : Fin n) :
    HasDerivAt (fun s ↦ conjugateMomentum2 L' x' s k)
      (jetPartial L' 0 k (jetVec 2 x' t') t' - eulerLagrange2 L' x' t' k) t' := by
  have h1_cd := contDiffAt_jetPartial_along (N := 2) (m := 1)
    (by exact_mod_cast hL'.of_le (by norm_num)) (by exact_mod_cast hx'.of_le (by norm_num)) 1 k
  have h2_cd := contDiffAt_jetPartial_along (N := 2) (m := 2) (by exact_mod_cast hL')
    (by exact_mod_cast hx') 2 k
  have hd1 := ((by exact_mod_cast h1_cd :
    ContDiffAt ℝ 1 (fun s ↦ jetPartial L' 1 k (jetVec 2 x' s) s) t').differentiableAt
      one_ne_zero).hasDerivAt
  have hd2 := hdDeriv2 (by exact_mod_cast h2_cd)
  rw [show (fun s ↦ conjugateMomentum2 L' x' s k) = fun s ↦ jetPartial L' 1 k (jetVec 2 x' s) s -
    deriv (fun r ↦ jetPartial L' 2 k (jetVec 2 x' r) r) s from
      funext fun s ↦ conjugateMomentum2_def L' x' s k]
  refine (hd1.fun_sub hd2).congr_deriv ?_; rw [eulerLagrange2_def]; ring

/-- Along an Euler–Lagrange trajectory where `∂L'/∂x'_k = 0` at `t'`, `d/dt' p'_k = 0`. -/
theorem hasDerivAt_conjugateMomentum2_eq_zero {n : ℕ} {L' : (Fin 3 → Fin n → ℝ) → ℝ → ℝ}
    {I : Set ℝ} {x' : ℝ → (Fin n → ℝ)} {t' : ℝ} (ht' : t' ∈ I)
    (hEL : IsEulerLagrange2On L' I x')
    (hL' : ContDiffAt ℝ 3 (Function.uncurry L') (jetVec 2 x' t', t'))
    (k : Fin n) (hcyc : jetPartial L' 0 k (jetVec 2 x' t') t' = 0) :
    HasDerivAt (fun s ↦ conjugateMomentum2 L' x' s k) 0 t' := by
  obtain ⟨hx', hel⟩ := el2Zero ht' hEL k
  simpa [hcyc, hel] using hasDerivAt_conjugateMomentum2 hL' hx' k

/-- Conservation of conjugate momentum for a cyclic coordinate on a preconnected open `I`. -/
theorem conjugateMomentum2_const_of_cyclic {n : ℕ} {L' : (Fin 3 → Fin n → ℝ) → ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I) {x' : ℝ → (Fin n → ℝ)}
    (hEL : IsEulerLagrange2On L' I x') (k : Fin n) (hcyc : IsCyclicCoord2 L' k)
    (hL' : ∀ t' ∈ I, ContDiffAt ℝ 3 (Function.uncurry L') (jetVec 2 x' t', t'))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    conjugateMomentum2 L' x' t₁ k = conjugateMomentum2 L' x' t₂ k :=
  let hd t ht := hasDerivAt_conjugateMomentum2_eq_zero ht hEL (hL' t ht) k (hcyc _ t)
  hI.is_const_of_deriv_eq_zero hIc (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv) ht₁ ht₂

/-- Pointwise conservation law when `∂L/∂x_k = dG/dt`: `d/dt (p_k - G) = 0`. -/
theorem hasDerivAt_conjugateMomentum2_sub_gauge {n : ℕ} {L : (Fin 3 → Fin n → ℝ) → ℝ → ℝ}
    {G : (Fin 2 → Fin n → ℝ) → ℝ → ℝ} {I : Set ℝ} {x : ℝ → (Fin n → ℝ)} {t : ℝ}
    (ht : t ∈ I) (hEL : IsEulerLagrange2On L I x)
    (hL : ContDiffAt ℝ 3 (Function.uncurry L) (jetVec 2 x t, t))
    (hG : ContDiffAt ℝ 1 (Function.uncurry G) (jetTrunc 2 (jetVec 2 x t), t)) (k : Fin n)
    (hpar : jetPartial L 0 k (jetVec 2 x t) t =
      deriv (fun s ↦ G (jetTrunc 2 (jetVec 2 x s)) s) t) :
    HasDerivAt (fun s ↦ conjugateMomentum2 L x s k - G (jetTrunc 2 (jetVec 2 x s)) s) 0 t := by
  obtain ⟨hx4, hel⟩ := el2Zero ht hEL k
  have htr : ContDiffAt ℝ 1 (fun s ↦ jetTrunc 2 (jetVec 2 x s)) t := by
    exact_mod_cast contDiffAt_jetTrunc_jetVec (N := 2) (m := 1) (hx4.of_le (by norm_num))
  refine ((hasDerivAt_conjugateMomentum2 hL hx4 k).fun_sub
    ((cdJet2Comp hG htr).differentiableAt one_ne_zero).hasDerivAt).congr_deriv ?_
  rw [hpar, hel]; ring

/-- Interval conservation law for `p_k - G` on a preconnected open `I` when
`∂L/∂x_k = dG/dt`. -/
theorem conjugateMomentum2_sub_gauge_const {n : ℕ} {L : (Fin 3 → Fin n → ℝ) → ℝ → ℝ}
    {G : (Fin 2 → Fin n → ℝ) → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    {x : ℝ → (Fin n → ℝ)} (hEL : IsEulerLagrange2On L I x)
    (hL : ∀ t ∈ I, ContDiffAt ℝ 3 (Function.uncurry L) (jetVec 2 x t, t))
    (hG : ∀ t ∈ I, ContDiffAt ℝ 1 (Function.uncurry G) (jetTrunc 2 (jetVec 2 x t), t))
    (k : Fin n) (hpar : ∀ t ∈ I,
      jetPartial L 0 k (jetVec 2 x t) t = deriv (fun s ↦ G (jetTrunc 2 (jetVec 2 x s)) s) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    conjugateMomentum2 L x t₁ k - G (jetTrunc 2 (jetVec 2 x t₁)) t₁ =
      conjugateMomentum2 L x t₂ k - G (jetTrunc 2 (jetVec 2 x t₂)) t₂ :=
  let hd t ht := hasDerivAt_conjugateMomentum2_sub_gauge ht hEL (hL t ht) (hG t ht) k (hpar t ht)
  hI.is_const_of_deriv_eq_zero hIc (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv) ht₁ ht₂

end ConjugateMomentum


/-! ### 2. Schwarz Symmetry, Total Time Derivative, and Gauge Elimination -/

section GaugeElimination

/-- Total time derivative of `F : (Fin 2 → Fin n → ℝ) → ℝ → ℝ` evaluated on `(J', t')`. -/
noncomputable def totalDeriv1 {n : ℕ} (F : (Fin 2 → Fin n → ℝ) → ℝ → ℝ)
    (J' : Fin 3 → Fin n → ℝ) (t' : ℝ) : ℝ :=
  timePartial F (jetTrunc 2 J') t' +
    ∑ j : Fin n, jetPartial F 0 j (jetTrunc 2 J') t' * J' 1 j +
    ∑ j : Fin n, jetPartial F 1 j (jetTrunc 2 J') t' * J' 2 j

/-- Definitional unfolding of `totalDeriv1`. -/
theorem totalDeriv1_def {n : ℕ} (F : (Fin 2 → Fin n → ℝ) → ℝ → ℝ)
    (J' : Fin 3 → Fin n → ℝ) (t' : ℝ) :
    totalDeriv1 F J' t' = timePartial F (jetTrunc 2 J') t' +
      ∑ j : Fin n, jetPartial F 0 j (jetTrunc 2 J') t' * J' 1 j +
      ∑ j : Fin n, jetPartial F 1 j (jetTrunc 2 J') t' * J' 2 j := (rfl)

/-- Along a `C^3` curve `x'`, `totalDeriv1 F (jetVec 2 x' s) s` is the `s`-derivative of `F`.
-/
theorem hasDerivAt_totalDeriv1 {n : ℕ} {F : (Fin 2 → Fin n → ℝ) → ℝ → ℝ}
    {x' : ℝ → (Fin n → ℝ)} {s : ℝ}
    (hF : ContDiffAt ℝ 1 (Function.uncurry F) (jetTrunc 2 (jetVec 2 x' s), s))
    (hx' : ContDiffAt ℝ 3 x' s) :
    HasDerivAt (fun r ↦ F (jetTrunc 2 (jetVec 2 x' r)) r)
      (totalDeriv1 F (jetVec 2 x' s) s) s := by
  refine (hasDerivAt_jet_comp (hF.differentiableAt one_ne_zero).hasFDerivAt
    (hasDerivAt_jetTrunc_jetVec (N := 2) (by exact_mod_cast hx'))).congr_deriv ?_
  rw [totalDeriv1_def, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.zero_add, Nat.reduceAdd, jetVec_apply]
  rw [show (2 : Fin 3).val = 2 from rfl]; ring

/-- Equality between `totalDeriv1 F (jetVec 2 x' s) s` and `deriv` along `x'`. -/
theorem totalDeriv1_eq_deriv {n : ℕ} {F : (Fin 2 → Fin n → ℝ) → ℝ → ℝ}
    {x' : ℝ → (Fin n → ℝ)} {s : ℝ}
    (hF : ContDiffAt ℝ 1 (Function.uncurry F) (jetTrunc 2 (jetVec 2 x' s), s))
    (hx' : ContDiffAt ℝ 3 x' s) :
    totalDeriv1 F (jetVec 2 x' s) s = deriv (fun r ↦ F (jetTrunc 2 (jetVec 2 x' r)) r) s :=
  (hasDerivAt_totalDeriv1 hF hx').deriv.symm

/-- Composition regularity for `G (jetTrunc 2 p.1) p.2` on `(Fin 3 → Fin n → ℝ) × ℝ`. -/
theorem contDiffAt_jetTrunc_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    {m : WithTop ℕ∞} {G : (Fin 2 → Fin n → ℝ) → ℝ → F} {J' : Fin 3 → Fin n → ℝ} {t' : ℝ}
    (hG : ContDiffAt ℝ m (Function.uncurry G) (jetTrunc 2 J', t')) :
    ContDiffAt ℝ m (fun p : (Fin 3 → Fin n → ℝ) × ℝ ↦ G (jetTrunc 2 p.1) p.2) (J', t') := by
  have hcd : ContDiff ℝ ⊤ (fun p : (Fin 3 → Fin n → ℝ) × ℝ ↦ (jetTrunc 2 p.1, p.2)) := by
    rw [show (fun p : (Fin 3 → Fin n → ℝ) × ℝ ↦ (jetTrunc 2 p.1, p.2)) =
      fun p ↦ (fun k : Fin 2 ↦ p.1 k.castSucc, p.2) from
      funext fun p ↦ Prod.ext (funext fun k ↦ funext fun i ↦ jetTrunc_apply 2 p.1 k i) rfl]
    exact (contDiff_pi.2 fun k : Fin 2 ↦ contDiff_jetProj 3 n k.castSucc).prodMk contDiff_snd
  exact hG.comp (J', t') (hcd.contDiffAt.of_le le_top)

/-- Regularity of `totalDeriv1 F` when `F` is `C^(m + 1)`. -/
theorem contDiffAt_totalDeriv1 {n m : ℕ} {F : (Fin 2 → Fin n → ℝ) → ℝ → ℝ}
    {J' : Fin 3 → Fin n → ℝ} {t' : ℝ}
    (hF : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry F) (jetTrunc 2 J', t')) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (Function.uncurry (totalDeriv1 F)) (J', t') := by
  have hsum : ∀ (k : Fin 2) (l : Fin 3), ContDiffAt ℝ (m : WithTop ℕ∞)
      (fun p : (Fin 3 → Fin n → ℝ) × ℝ ↦
        ∑ j : Fin n, jetPartial F k j (jetTrunc 2 p.1) p.2 * p.1 l j) (J', t') := fun k l ↦
    ContDiffAt.sum fun j _ ↦ (contDiffAt_jetTrunc_comp (contDiffAt_jetPartial hF k j)).mul
      ((contDiff_jetProj_coord 3 n l j).contDiffAt.of_le le_top)
  rw [show Function.uncurry (totalDeriv1 F) = fun p ↦ timePartial F (jetTrunc 2 p.1) p.2 +
      (∑ j : Fin n, jetPartial F 0 j (jetTrunc 2 p.1) p.2 * p.1 1 j) +
      (∑ j : Fin n, jetPartial F 1 j (jetTrunc 2 p.1) p.2 * p.1 2 j) from
    funext fun p ↦ totalDeriv1_def F p.1 p.2]
  exact ((contDiffAt_jetTrunc_comp (contDiffAt_timePartial hF)).add (hsum 0 1)).add (hsum 1 2)

private lemma hasFDerivAt_jetPartial_dir {M n : ℕ} {H : (Fin M → Fin n → ℝ) → ℝ → ℝ}
    {J : Fin M → (Fin n → ℝ)} {t : ℝ} (hH : ContDiffAt ℝ 2 (Function.uncurry H) (J, t)) :
    (∀ k i, HasFDerivAt (fun p ↦ jetPartial H k i p.1 p.2)
      ((fderiv ℝ (fderiv ℝ (Function.uncurry H)) (J, t)).flip (basisJet k i, 0)) (J, t)) ∧
    HasFDerivAt (fun p ↦ timePartial H p.1 p.2)
      ((fderiv ℝ (fderiv ℝ (Function.uncurry H)) (J, t)).flip (0, 1)) (J, t) := by
  have hd_ev : ∀ᶠ p in 𝓝 (J, t), DifferentiableAt ℝ (Function.uncurry H) p :=
    (hH.eventually (by simp)).mono fun p hp ↦ (hp.of_le one_le_two).differentiableAt one_ne_zero
  have hdf := ((hH.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  refine ⟨fun k i ↦ ?_, ?_⟩
  · simpa using (hdf.clm_apply (hasFDerivAt_const (basisJet k i, (0 : ℝ)) (J, t)))
      |>.congr_of_eventuallyEq
        (hd_ev.mono fun _ hp ↦ hasFDerivAt_jetPartial_eq hp.hasFDerivAt k i)
  · simpa using (hdf.clm_apply (hasFDerivAt_const ((0 : Fin M → Fin n → ℝ), (1 : ℝ)) (J, t)))
      |>.congr_of_eventuallyEq (hd_ev.mono fun _ hp ↦ hasFDerivAt_timePartial_eq hp.hasFDerivAt)

/-- Schwarz mixed-partial symmetry for `jetPartial`. -/
theorem jetPartial_comm {M n : ℕ} {H : (Fin M → Fin n → ℝ) → ℝ → ℝ}
    {J : Fin M → (Fin n → ℝ)} {t : ℝ} (hH : ContDiffAt ℝ 2 (Function.uncurry H) (J, t))
    (k₁ k₂ : Fin M) (i₁ i₂ : Fin n) :
    jetPartial (jetPartial H k₁ i₁) k₂ i₂ J t = jetPartial (jetPartial H k₂ i₂) k₁ i₁ J t := by
  have hd := (hasFDerivAt_jetPartial_dir hH).1
  rw [hasFDerivAt_jetPartial_eq (hd k₁ i₁) k₂ i₂, hasFDerivAt_jetPartial_eq (hd k₂ i₂) k₁ i₁]
  simpa using (hH.isSymmSndFDerivAt (by simp)).eq (basisJet k₂ i₂, 0) (basisJet k₁ i₁, 0)

/-- Schwarz mixed-partial symmetry between `jetPartial` and `timePartial`. -/
theorem jetPartial_timePartial {M n : ℕ} {H : (Fin M → Fin n → ℝ) → ℝ → ℝ}
    {J : Fin M → (Fin n → ℝ)} {t : ℝ} (hH : ContDiffAt ℝ 2 (Function.uncurry H) (J, t))
    (k : Fin M) (i : Fin n) :
    jetPartial (timePartial H) k i J t = timePartial (jetPartial H k i) J t := by
  have hd := hasFDerivAt_jetPartial_dir hH
  rw [hasFDerivAt_jetPartial_eq hd.2 k i, hasFDerivAt_timePartial_eq (hd.1 k i)]
  simpa using (hH.isSymmSndFDerivAt (by simp)).eq (basisJet k i, 0) (0, 1)

/-- Truncation `jetTrunc 2` commutes with patching at levels `< 2`. -/
theorem jetTrunc_patchJet_castSucc {n : ℕ} (J' : Fin 3 → Fin n → ℝ) (m : Fin 2) (k : Fin n)
    (v : ℝ) :
    jetTrunc 2 (patchJet J' m.castSucc k v) = patchJet (jetTrunc 2 J') m k v := by
  ext c j; fin_cases m <;> fin_cases c <;> simp [jetTrunc_apply, patchJet_apply]

/-- Truncation `jetTrunc 2` ignores patching at level `2`. -/
theorem jetTrunc_patchJet_last {n : ℕ} (J' : Fin 3 → Fin n → ℝ) (k : Fin n) (v : ℝ) :
    jetTrunc 2 (patchJet J' 2 k v) = jetTrunc 2 J' := by
  ext c j; fin_cases c <;> simp [jetTrunc_apply, patchJet_apply]

/-- Derivative of the patched jet slice `v ↦ H (patchJet J k i v) t` at `J k i`. -/
theorem hasDerivAt_jetPartial_patch {M n : ℕ} {H : (Fin M → Fin n → ℝ) → ℝ → ℝ}
    {J : Fin M → Fin n → ℝ} {t : ℝ} (hH : ContDiffAt ℝ 1 (Function.uncurry H) (J, t))
    (k : Fin M) (i : Fin n) :
    HasDerivAt (fun v ↦ H (patchJet J k i v) t) (jetPartial H k i J t) (J k i) := by
  have hD := (hH.differentiableAt one_ne_zero).hasFDerivAt
  have hD' : HasFDerivAt (Function.uncurry H) (fderiv ℝ (Function.uncurry H) (J, t))
      (patchJet J k i (J k i), t) := by simpa [patchJet_self] using hD
  exact (hD'.comp_hasDerivAt (J k i)
    ((hasDerivAt_patchJet J k i (J k i)).prodMk (hasDerivAt_const _ t))).congr_deriv
    (hasFDerivAt_jetPartial_eq hD k i).symm

private lemma hdPatchEval {M n : ℕ} (J : Fin M → Fin n → ℝ) (k : Fin M) (i : Fin n) (m : Fin M)
    (j : Fin n) :
    HasDerivAt (fun v : ℝ ↦ patchJet J k i v m j) (if m = k ∧ j = i then 1 else 0) (J k i) := by
  rw [show (fun v : ℝ ↦ patchJet J k i v m j) = fun v ↦ if m = k ∧ j = i then v else J m j from
    funext fun v ↦ patchJet_apply J k i v m j]
  split_ifs <;> [exact hasDerivAt_id _; exact hasDerivAt_const _ _]

private lemma hdTotalDeriv1_slice {n : ℕ} {F : (Fin 2 → Fin n → ℝ) → ℝ → ℝ}
    {J' : Fin 3 → Fin n → ℝ} {t' : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (jetTrunc 2 J', t')) (m₀ : Fin 2) (k : Fin n) :
    HasDerivAt (fun v ↦ totalDeriv1 F (patchJet J' m₀.castSucc k v) t')
      (jetPartial (timePartial F) m₀ k (jetTrunc 2 J') t' +
        (∑ j : Fin n, (jetPartial (jetPartial F 0 j) m₀ k (jetTrunc 2 J') t' * J' 1 j +
          jetPartial F 0 j (jetTrunc 2 J') t' *
            (if (1 : Fin 3) = m₀.castSucc ∧ j = k then 1 else 0))) +
        (∑ j : Fin n, (jetPartial (jetPartial F 1 j) m₀ k (jetTrunc 2 J') t' * J' 2 j +
          jetPartial F 1 j (jetTrunc 2 J') t' *
            (if (2 : Fin 3) = m₀.castSucc ∧ j = k then 1 else 0))))
      (J' m₀.castSucc k) := by
  have htr := jetTrunc_patchJet_castSucc J' m₀ k
  have hT_v : HasDerivAt (fun v ↦ timePartial F (jetTrunc 2 (patchJet J' m₀.castSucc k v)) t')
      (jetPartial (timePartial F) m₀ k (jetTrunc 2 J') t') (J' m₀.castSucc k) := by
    simp_rw [htr]; exact (jetTrunc_apply 2 J' m₀ k) ▸ hasDerivAt_jetPartial_patch
      (by exact_mod_cast contDiffAt_timePartial (m := 1) (by exact_mod_cast hF)) m₀ k
  have hsum : ∀ (r : Fin 2) (l : Fin 3), HasDerivAt (fun v ↦ ∑ j : Fin n, jetPartial F r j
        (jetTrunc 2 (patchJet J' m₀.castSucc k v)) t' * patchJet J' m₀.castSucc k v l j)
      (∑ j : Fin n, (jetPartial (jetPartial F r j) m₀ k (jetTrunc 2 J') t' * J' l j +
        jetPartial F r j (jetTrunc 2 J') t' * (if l = m₀.castSucc ∧ j = k then 1 else 0)))
      (J' m₀.castSucc k) := fun r l ↦ HasDerivAt.fun_sum fun j _ ↦ by
    have hj_d : HasDerivAt
        (fun v ↦ jetPartial F r j (jetTrunc 2 (patchJet J' m₀.castSucc k v)) t')
        (jetPartial (jetPartial F r j) m₀ k (jetTrunc 2 J') t') (J' m₀.castSucc k) := by
      simp_rw [htr]
      exact (jetTrunc_apply 2 J' m₀ k) ▸ hasDerivAt_jetPartial_patch (cdJP1 hF r j) m₀ k
    refine (hj_d.fun_mul (hdPatchEval J' m₀.castSucc k l j)).congr_deriv ?_
    by_cases h : l = m₀.castSucc ∧ j = k <;> simp [h, patchJet_apply]
  rw [show (fun v ↦ totalDeriv1 F (patchJet J' m₀.castSucc k v) t') = fun v ↦
      timePartial F (jetTrunc 2 (patchJet J' m₀.castSucc k v)) t' +
        (∑ j, jetPartial F 0 j (jetTrunc 2 (patchJet J' m₀.castSucc k v)) t' *
          patchJet J' m₀.castSucc k v 1 j) +
        (∑ j, jetPartial F 1 j (jetTrunc 2 (patchJet J' m₀.castSucc k v)) t' *
          patchJet J' m₀.castSucc k v 2 j) from
    funext fun v ↦ totalDeriv1_def F (patchJet J' m₀.castSucc k v) t']
  exact (hT_v.fun_add (hsum 0 1)).fun_add (hsum 1 2)

/-- Mixed-partial (Clairaut) lemma for `totalDeriv1` wrt `x'_k`. -/
theorem jetPartial_totalDeriv1_zero {n : ℕ} {F : (Fin 2 → Fin n → ℝ) → ℝ → ℝ}
    {J' : Fin 3 → Fin n → ℝ} {t' : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (jetTrunc 2 J', t')) (k : Fin n) :
    jetPartial (totalDeriv1 F) 0 k J' t' = totalDeriv1 (jetPartial F 0 k) J' t' := by
  have hd := hdTotalDeriv1_slice hF 0 k; simp only [Fin.castSucc_zero] at hd
  rw [jetPartial_def, hd.deriv, totalDeriv1_def, jetPartial_timePartial hF 0 k]
  simp only [Fin.reduceEq, false_and, ↓reduceIte, mul_zero, add_zero]
  simp_rw [fun j ↦ jetPartial_comm hF 0 0 j k, fun j ↦ jetPartial_comm hF 1 0 j k]

/-- Mixed-partial lemma for `totalDeriv1` wrt `v'_k`. -/
theorem jetPartial_totalDeriv1_one {n : ℕ} {F : (Fin 2 → Fin n → ℝ) → ℝ → ℝ}
    {J' : Fin 3 → Fin n → ℝ} {t' : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (jetTrunc 2 J', t')) (k : Fin n) :
    jetPartial (totalDeriv1 F) 1 k J' t' =
      jetPartial F 0 k (jetTrunc 2 J') t' + totalDeriv1 (jetPartial F 1 k) J' t' := by
  have hd := hdTotalDeriv1_slice hF 1 k; simp only [Fin.castSucc_one] at hd
  rw [jetPartial_def, hd.deriv, totalDeriv1_def, jetPartial_timePartial hF 1 k]
  simp only [true_and, Fin.reduceEq, false_and, ↓reduceIte, mul_zero, add_zero,
    Finset.sum_add_distrib]
  simp_rw [fun j ↦ jetPartial_comm hF 0 1 j k, fun j ↦ jetPartial_comm hF 1 1 j k]
  rw [show (∑ j : Fin n, jetPartial F 0 j (jetTrunc 2 J') t' * if j = k then 1 else 0) =
    jetPartial F 0 k (jetTrunc 2 J') t' by simp]; ring

/-- Derivative of `totalDeriv1 F` wrt `a'_k = J' 2 k`: `∂(dF/dt')/∂a'_k = ∂F/∂v'_k`. -/
theorem jetPartial_totalDeriv1_two {n : ℕ} (F : (Fin 2 → Fin n → ℝ) → ℝ → ℝ)
    (J' : Fin 3 → Fin n → ℝ) (t' : ℝ) (k : Fin n) :
    jetPartial (totalDeriv1 F) 2 k J' t' = jetPartial F 1 k (jetTrunc 2 J') t' := by
  let c : ℝ := timePartial F (jetTrunc 2 J') t' +
    ∑ j : Fin n, jetPartial F 0 j (jetTrunc 2 J') t' * J' 1 j
  have hfun : (fun v ↦ totalDeriv1 F (patchJet J' 2 k v) t') = fun v ↦
      c + ∑ j : Fin n, jetPartial F 1 j (jetTrunc 2 J') t' * patchJet J' 2 k v 2 j := by
    funext v; rw [totalDeriv1_def, jetTrunc_patchJet_last]
    congr 1; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp [patchJet_apply]
  have hsum : HasDerivAt (fun v ↦ ∑ j : Fin n,
      jetPartial F 1 j (jetTrunc 2 J') t' * patchJet J' 2 k v 2 j)
      (jetPartial F 1 k (jetTrunc 2 J') t') (J' 2 k) :=
    (HasDerivAt.fun_sum fun j _ ↦ (hdPatchEval J' 2 k 2 j).const_mul _).congr_deriv (by simp)
  rw [jetPartial_def, hfun]; simpa using ((hasDerivAt_const (J' 2 k) c).fun_add hsum).deriv

/-- Gauge-shifted second-order Lagrangian `\tilde{L}' = L' + dF/dt'`. -/
noncomputable def gaugeShiftLagrangian2 {n : ℕ} (L' : (Fin 3 → Fin n → ℝ) → ℝ → ℝ)
    (F : (Fin 2 → Fin n → ℝ) → ℝ → ℝ) (J' : Fin 3 → Fin n → ℝ) (t' : ℝ) : ℝ :=
  L' J' t' + totalDeriv1 F J' t'

/-- Definitional unfolding of `gaugeShiftLagrangian2`. -/
theorem gaugeShiftLagrangian2_def {n : ℕ} (L' : (Fin 3 → Fin n → ℝ) → ℝ → ℝ)
    (F : (Fin 2 → Fin n → ℝ) → ℝ → ℝ) (J' : Fin 3 → Fin n → ℝ) (t' : ℝ) :
    gaugeShiftLagrangian2 L' F J' t' = L' J' t' + totalDeriv1 F J' t' := (rfl)

private lemma jetPartial_gaugeShift_eq {n : ℕ} {L' : (Fin 3 → Fin n → ℝ) → ℝ → ℝ}
    {F : (Fin 2 → Fin n → ℝ) → ℝ → ℝ} {J' : Fin 3 → Fin n → ℝ} {t' : ℝ}
    (hL' : ContDiffAt ℝ 1 (Function.uncurry L') (J', t'))
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (jetTrunc 2 J', t')) (m : Fin 3) (k : Fin n) :
    jetPartial (gaugeShiftLagrangian2 L' F) m k J' t' =
      jetPartial L' m k J' t' + jetPartial (totalDeriv1 F) m k J' t' := by
  rw [show gaugeShiftLagrangian2 L' F = fun K s ↦ L' K s + totalDeriv1 F K s from
    funext fun K ↦ funext fun s ↦ gaugeShiftLagrangian2_def L' F K s, jetPartial_def]
  exact ((hasDerivAt_jetPartial_patch hL' m k).fun_add
    (hasDerivAt_jetPartial_patch (by exact_mod_cast contDiffAt_totalDeriv1 (m := 1) hF)
      m k)).deriv

private lemma jetPartial_gaugeShift_two_ev {n : ℕ} {L' : (Fin 3 → Fin n → ℝ) → ℝ → ℝ}
    {F : (Fin 2 → Fin n → ℝ) → ℝ → ℝ} {x' : ℝ → Fin n → ℝ} {t' : ℝ}
    (hL' : ContDiffAt ℝ 2 (Function.uncurry L') (jetVec 2 x' t', t'))
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (jetTrunc 2 (jetVec 2 x' t'), t'))
    (hx' : ContDiffAt ℝ 3 x' t') (k : Fin n) :
    (fun s ↦ jetPartial (gaugeShiftLagrangian2 L' F) 2 k (jetVec 2 x' s) s) =ᶠ[𝓝 t']
      fun s ↦ jetPartial L' 2 k (jetVec 2 x' s) s +
        jetPartial F 1 k (jetTrunc 2 (jetVec 2 x' s)) s := by
  have hj : ContDiffAt ℝ 1 (jetVec 2 x') t' := by
    exact_mod_cast contDiffAt_jetVec (N := 2) (m := 1) (by exact_mod_cast hx')
  have htr : ContDiffAt ℝ 1 (fun s ↦ jetTrunc 2 (jetVec 2 x' s)) t' := by
    exact_mod_cast contDiffAt_jetTrunc_jetVec (N := 2) (m := 1) (by exact_mod_cast hx')
  filter_upwards [(evJet2Comp hj.continuousAt (hL'.eventually (by simp))).mono
      fun s hs ↦ hs.of_le one_le_two,
    evJet2Comp htr.continuousAt (hF.eventually (by simp))] with s hsL hsF
  rw [jetPartial_gaugeShift_eq hsL hsF 2 k, jetPartial_totalDeriv1_two]

/-- **Gauge elimination theorem**: if `∂L'/∂x'_k = dG'/dt'` and `G' = -∂F/∂x'_k`, then `x'_k` is
cyclic for `\tilde{L}' = L' + dF/dt'`. -/
theorem isCyclicCoord2_gaugeShiftLagrangian2 {n : ℕ}
    {L' : (Fin 3 → Fin n → ℝ) → ℝ → ℝ} {F G' : (Fin 2 → Fin n → ℝ) → ℝ → ℝ} (k : Fin n)
    (hL' : ∀ J' t', ContDiffAt ℝ 1 (Function.uncurry L') (J', t'))
    (hF : ∀ K t', ContDiffAt ℝ 2 (Function.uncurry F) (K, t'))
    (hG' : ∀ K t', G' K t' = -jetPartial F 0 k K t')
    (hpar : ∀ J' t', jetPartial L' 0 k J' t' = totalDeriv1 G' J' t') :
    IsCyclicCoord2 (gaugeShiftLagrangian2 L' F) k := by
  rw [isCyclicCoord2_iff]; intro J' t'
  have hF0 := (cdJP1 (hF (jetTrunc 2 J') t') 0 k).differentiableAt one_ne_zero |>.hasFDerivAt
  have hF0n : HasFDerivAt (Function.uncurry fun K s ↦ -jetPartial F 0 k K s)
      (-fderiv ℝ (Function.uncurry (jetPartial F 0 k)) (jetTrunc 2 J', t')) (jetTrunc 2 J', t') :=
    hF0.fun_neg
  have hneg : totalDeriv1 (fun K s ↦ -jetPartial F 0 k K s) J' t' =
      -totalDeriv1 (jetPartial F 0 k) J' t' := by
    rw [totalDeriv1_def, totalDeriv1_def, hasFDerivAt_timePartial_eq hF0n,
      hasFDerivAt_timePartial_eq hF0]
    simp [hasFDerivAt_jetPartial_eq hF0n, hasFDerivAt_jetPartial_eq hF0]
    ring
  rw [jetPartial_gaugeShift_eq (hL' J' t') (hF (jetTrunc 2 J') t') 0 k, hpar J' t',
    jetPartial_totalDeriv1_zero (hF (jetTrunc 2 J') t') k,
    show G' = fun K s ↦ -jetPartial F 0 k K s from funext fun K ↦ funext fun s ↦ hG' K s, hneg]
  ring

/-- Effect of gauge shifting on the Ostrogradsky conjugate momentum. -/
theorem conjugateMomentum2_gaugeShiftLagrangian2 {n : ℕ}
    {L' : (Fin 3 → Fin n → ℝ) → ℝ → ℝ} {F : (Fin 2 → Fin n → ℝ) → ℝ → ℝ}
    {x' : ℝ → (Fin n → ℝ)} {t' : ℝ}
    (hL' : ContDiffAt ℝ 2 (Function.uncurry L') (jetVec 2 x' t', t'))
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (jetTrunc 2 (jetVec 2 x' t'), t'))
    (hx' : ContDiffAt ℝ 3 x' t') (k : Fin n) :
    conjugateMomentum2 (gaugeShiftLagrangian2 L' F) x' t' k =
      conjugateMomentum2 L' x' t' k + jetPartial F 0 k (jetTrunc 2 (jetVec 2 x' t')) t' := by
  have hx'3 : ContDiffAt ℝ ((2 + 1 : ℕ) : WithTop ℕ∞) x' t' := by exact_mod_cast hx'
  have htr : ContDiffAt ℝ 1 (fun s ↦ jetTrunc 2 (jetVec 2 x' s)) t' := by
    exact_mod_cast contDiffAt_jetTrunc_jetVec (N := 2) (m := 1) hx'3
  have hL2_d := (by exact_mod_cast contDiffAt_jetPartial_along (by exact_mod_cast hL') hx'3 2 k :
    ContDiffAt ℝ 1 (fun s ↦ jetPartial L' 2 k (jetVec 2 x' s) s) t').differentiableAt one_ne_zero
  have hF1_cd := cdJP1 hF 1 k
  have hF1_d := ((cdJet2Comp hF1_cd htr).differentiableAt one_ne_zero).hasDerivAt
  rw [conjugateMomentum2_def, conjugateMomentum2_def,
    jetPartial_gaugeShift_eq (hL'.of_le one_le_two) hF 1 k, jetPartial_totalDeriv1_one hF k,
    (jetPartial_gaugeShift_two_ev hL' hF hx' k).deriv_eq,
    (hL2_d.hasDerivAt.fun_add hF1_d).deriv, totalDeriv1_eq_deriv hF1_cd hx']; ring

/-- Null-Lagrangian invariance of the second-order Euler–Lagrange operator under gauge
shifting. -/
theorem eulerLagrange2_gaugeShiftLagrangian2 {n : ℕ}
    {L' : (Fin 3 → Fin n → ℝ) → ℝ → ℝ} {F : (Fin 2 → Fin n → ℝ) → ℝ → ℝ}
    {x' : ℝ → (Fin n → ℝ)} {t' : ℝ}
    (hL' : ContDiffAt ℝ 3 (Function.uncurry L') (jetVec 2 x' t', t'))
    (hF : ContDiffAt ℝ 3 (Function.uncurry F) (jetTrunc 2 (jetVec 2 x' t'), t'))
    (hx' : ContDiffAt ℝ 4 x' t') (k : Fin n) :
    eulerLagrange2 (gaugeShiftLagrangian2 L' F) x' t' k = eulerLagrange2 L' x' t' k := by
  have hx'4 : ContDiffAt ℝ ((2 + 2 : ℕ) : WithTop ℕ∞) x' t' := by exact_mod_cast hx'
  have hF2 := (hF.of_le (by norm_num) : ContDiffAt ℝ 2 (Function.uncurry F) _)
  have hj2 : ContDiffAt ℝ 2 (jetVec 2 x') t' := by
    exact_mod_cast contDiffAt_jetVec (N := 2) (m := 2) hx'4
  have htr2 : ContDiffAt ℝ 2 (fun s ↦ jetTrunc 2 (jetVec 2 x' s)) t' := by
    exact_mod_cast contDiffAt_jetTrunc_jetVec (N := 2) (m := 2) hx'4
  have hF1_s_cd : ContDiffAt ℝ 2 (fun s ↦ jetPartial F 1 k (jetTrunc 2 (jetVec 2 x' s)) s) t' :=
    cdJet2Comp (cdJP2 hF 1 k) htr2
  have hL2_cd : ContDiffAt ℝ 2 (fun s ↦ jetPartial L' 2 k (jetVec 2 x' s) s) t' := by
    exact_mod_cast contDiffAt_jetPartial_along (by exact_mod_cast hL') hx'4 2 k
  have h1_ev : (fun s ↦ jetPartial (gaugeShiftLagrangian2 L' F) 1 k (jetVec 2 x' s) s) =ᶠ[𝓝 t']
      fun s ↦ jetPartial L' 1 k (jetVec 2 x' s) s +
        (jetPartial F 0 k (jetTrunc 2 (jetVec 2 x' s)) s +
          deriv (fun r ↦ jetPartial F 1 k (jetTrunc 2 (jetVec 2 x' r)) r) s) := by
    filter_upwards [(evJet2Comp hj2.continuousAt (hL'.eventually (by simp))).mono
        fun s hs ↦ (hs.of_le (by norm_num) : ContDiffAt ℝ 1 _ _),
      (evJet2Comp htr2.continuousAt (hF.eventually (by simp))).mono
        fun s hs ↦ (hs.of_le (by norm_num) : ContDiffAt ℝ 2 _ _),
      (hx'.eventually (by simp)).mono fun s hs ↦ (hs.of_le (by norm_num) : ContDiffAt ℝ 3 x' s)]
      with s hsL hsF hsx
    rw [jetPartial_gaugeShift_eq hsL hsF 1 k, jetPartial_totalDeriv1_one hsF k,
      totalDeriv1_eq_deriv (cdJP1 hsF 1 k) hsx]
  have hL1_d :=
    (contDiffAt_jetPartial_along (by exact_mod_cast hL') hx'4 1 k).differentiableAt (by norm_num)
  have hF0_d := ((cdJet2Comp ((cdJP2 hF 0 k).of_le one_le_two) (htr2.of_le one_le_two)
    ).differentiableAt one_ne_zero).hasDerivAt
  have hF1_d2 := hdDeriv2 hF1_s_cd
  have h2_ev := jetPartial_gaugeShift_two_ev (hL'.of_le (by norm_num)) hF2
    (hx'.of_le (by norm_num)) k
  rw [eulerLagrange2_def, eulerLagrange2_def,
    jetPartial_gaugeShift_eq (hL'.of_le (by norm_num)) hF2 0 k,
    jetPartial_totalDeriv1_zero hF2 k,
    totalDeriv1_eq_deriv ((cdJP2 hF 0 k).of_le one_le_two) (hx'.of_le (by norm_num)),
    h1_ev.deriv_eq, (hL1_d.hasDerivAt.fun_add (hF0_d.fun_add hF1_d2)).deriv,
    h2_ev.iteratedDeriv_eq 2, iteratedDeriv_fun_add hL2_cd hF1_s_cd]; ring

end GaugeElimination

end Papers.arxiv_2112_13440
