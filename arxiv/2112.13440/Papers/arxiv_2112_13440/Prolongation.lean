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

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Papers.arxiv_2112_13440.Jets

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Evolutionary Characteristics and Jet Prolongations

Evolutionary characteristics, $k$-th prolongations of 1-parameter point transformations,
first- and second-order prolongation identities, and reparametrized coordinate derivatives
along 1-parameter families `(X s t, T s t)`.

## Main declarations

* Evolutionary characteristic & prolongations: `Papers.arxiv_2112_13440.evoChar`,
  `Papers.arxiv_2112_13440.prolongationHigh`,
  `Papers.arxiv_2112_13440.prolongationHigh_zero`,
  `Papers.arxiv_2112_13440.prolongation1_eq`,
  `Papers.arxiv_2112_13440.prolongation2_eq`.
* Reparametrized jets: `Papers.arxiv_2112_13440.reparamIteratedDeriv`,
  `Papers.arxiv_2112_13440.reparamIteratedDeriv_eq_iteratedDeriv`,
  `Papers.arxiv_2112_13440.reparamIteratedDeriv_at_zero`,
  `Papers.arxiv_2112_13440.hasDerivAt_s_reparamIteratedDeriv`.

## Source correspondence

Read against `varsym.tex` (`arXiv:2112.13440v2`):

* Section 2 (lines 78–102): 1-parameter infinitesimal transformations –
  (lines 80–89) and first and second prolongations (lines 100–101).
* Section 5 (lines 467–470): generalized $N$-th order prolongation terms in
  (line 469).

## Formalization Notes

None in the prolongation formulas of Sections 2 and 5.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2112_13440

/-! ### 1. Evolutionary Characteristic and Prolongations -/

section Prolongation

/-- Evolutionary characteristic `w_i(t) = η_i(x(t), t) - x'_i(t) * ζ(x(t), t)`. -/
noncomputable def evoChar {n : ℕ} (η : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (ζ : (Fin n → ℝ) → ℝ → ℝ) (x : ℝ → (Fin n → ℝ)) (t : ℝ) (i : Fin n) : ℝ :=
  η (x t) t i - deriv (fun s ↦ x s i) t * ζ (x t) t

/-- Definitional unfolding of `evoChar`. -/
theorem evoChar_def {n : ℕ} (η : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (ζ : (Fin n → ℝ) → ℝ → ℝ) (x : ℝ → (Fin n → ℝ)) (t : ℝ) (i : Fin n) :
    evoChar η ζ x t i = η (x t) t i - deriv (fun s ↦ x s i) t * ζ (x t) t := (rfl)

/-- The $k$-th prolongation term `d^k/dt^k (η_i - x'_i ζ) + x_i^{(k+1)} ζ`. -/
noncomputable def prolongationHigh (k : ℕ) {n : ℕ} (η : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (ζ : (Fin n → ℝ) → ℝ → ℝ) (x : ℝ → (Fin n → ℝ)) (t : ℝ) (i : Fin n) : ℝ :=
  iteratedDeriv k (fun s ↦ evoChar η ζ x s i) t +
    iteratedDeriv (k + 1) (fun s ↦ x s i) t * ζ (x t) t

/-- Definitional unfolding of `prolongationHigh`. -/
theorem prolongationHigh_def (k : ℕ) {n : ℕ} (η : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (ζ : (Fin n → ℝ) → ℝ → ℝ) (x : ℝ → (Fin n → ℝ)) (t : ℝ) (i : Fin n) :
    prolongationHigh k η ζ x t i =
      iteratedDeriv k (fun s ↦ evoChar η ζ x s i) t +
        iteratedDeriv (k + 1) (fun s ↦ x s i) t * ζ (x t) t := (rfl)

/-- Zeroth prolongation equals `η_i(x(t), t)`. -/
@[simp]
theorem prolongationHigh_zero {n : ℕ} (η : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (ζ : (Fin n → ℝ) → ℝ → ℝ) (x : ℝ → (Fin n → ℝ)) (t : ℝ) (i : Fin n) :
    prolongationHigh 0 η ζ x t i = η (x t) t i := by
  simp [prolongationHigh_def, evoChar_def]

/-- First prolongation identity: `prolongationHigh 1 = dη_i/dt - x'_i dζ/dt`. -/
theorem prolongation1_eq {n : ℕ} {η : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {ζ : (Fin n → ℝ) → ℝ → ℝ} {x : ℝ → (Fin n → ℝ)} {t : ℝ}
    (hη : ContDiffAt ℝ 1 (Function.uncurry (fun q s ↦ η q s)) (x t, t))
    (hζ : ContDiffAt ℝ 1 (Function.uncurry ζ) (x t, t))
    (hx : ContDiffAt ℝ 2 x t) (i : Fin n) :
    prolongationHigh 1 η ζ x t i =
      deriv (fun s ↦ η (x s) s i) t -
        deriv (fun s ↦ x s i) t * deriv (fun s ↦ ζ (x s) s) t := by
  have hx1 : ContDiffAt ℝ 1 x t := hx.of_le one_le_two
  have hηi : DifferentiableAt ℝ (fun s ↦ η (x s) s i) t := by
    have hcomp : ContDiffAt ℝ 1 (fun s ↦ η (x s) s i) t :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.contDiffAt.comp
        _ (hη.comp₂ hx1 contDiffAt_id))
    exact hcomp.differentiableAt one_ne_zero
  have hζs : DifferentiableAt ℝ (fun s ↦ ζ (x s) s) t :=
    (hζ.comp₂ hx1 contDiffAt_id).differentiableAt one_ne_zero
  have hxi : ContDiffAt ℝ 2 (fun s ↦ x s i) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.contDiffAt.comp t hx
  have hdx : HasDerivAt (deriv (fun s ↦ x s i))
      (iteratedDeriv 2 (fun s ↦ x s i) t) t := by
    have hd := differentiableAt_iteratedDeriv_of_contDiffAt (k := 1) hxi
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hd.hasDerivAt
  have hevo : HasDerivAt (fun s ↦ evoChar η ζ x s i)
      (deriv (fun s ↦ η (x s) s i) t -
        (iteratedDeriv 2 (fun s ↦ x s i) t * ζ (x t) t +
          deriv (fun s ↦ x s i) t * deriv (fun s ↦ ζ (x s) s) t)) t := by
    have hfun : (fun s ↦ evoChar η ζ x s i) =
        fun s ↦ η (x s) s i - deriv (fun r ↦ x r i) s * ζ (x s) s :=
      funext fun s ↦ evoChar_def η ζ x s i
    rw [hfun]
    exact hηi.hasDerivAt.sub (hdx.mul hζs.hasDerivAt)
  rw [prolongationHigh_def, iteratedDeriv_one, hevo.deriv]
  ring

/-- Second prolongation identity:
`prolongationHigh 2 = d²η_i/dt² - 2 x''_i dζ/dt - x'_i d²ζ/dt²`. -/
theorem prolongation2_eq {n : ℕ} {η : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {ζ : (Fin n → ℝ) → ℝ → ℝ} {x : ℝ → (Fin n → ℝ)} {t : ℝ}
    (hη : ContDiffAt ℝ 2 (Function.uncurry (fun q s ↦ η q s)) (x t, t))
    (hζ : ContDiffAt ℝ 2 (Function.uncurry ζ) (x t, t))
    (hx : ContDiffAt ℝ 3 x t) (i : Fin n) :
    prolongationHigh 2 η ζ x t i =
      iteratedDeriv 2 (fun s ↦ η (x s) s i) t -
        2 * iteratedDeriv 2 (fun s ↦ x s i) t * deriv (fun s ↦ ζ (x s) s) t -
        deriv (fun s ↦ x s i) t * iteratedDeriv 2 (fun s ↦ ζ (x s) s) t := by
  have hx2 : ContDiffAt ℝ 2 x t := hx.of_le (by norm_num)
  have hηc : ContDiffAt ℝ 2 (fun s ↦ η (x s) s i) t :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.contDiffAt.comp
      _ (hη.comp₂ hx2 contDiffAt_id))
  have hζc : ContDiffAt ℝ 2 (fun s ↦ ζ (x s) s) t := hζ.comp₂ hx2 contDiffAt_id
  have hxi : ContDiffAt ℝ 3 (fun s ↦ x s i) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.contDiffAt.comp t hx
  have hdx_cd : ContDiffAt ℝ 2 (deriv (fun s ↦ x s i)) t := by
    have h2 : ContDiffAt ℝ 2 (iteratedDeriv 1 (fun s ↦ x s i)) t :=
      contDiffAt_iteratedDeriv_of_add (k := 1) (m := 2) hxi
    simpa [iteratedDeriv_one] using h2
  have hevo_ev : (fun s ↦ evoChar η ζ x s i) =
      fun s ↦ η (x s) s i - deriv (fun r ↦ x r i) s * ζ (x s) s :=
    funext fun s ↦ evoChar_def η ζ x s i
  rw [prolongationHigh_def, hevo_ev]
  have hsub : iteratedDeriv 2 (fun s ↦ η (x s) s i - deriv (fun r ↦ x r i) s * ζ (x s) s) t =
      iteratedDeriv 2 (fun s ↦ η (x s) s i) t -
        iteratedDeriv 2 (fun s ↦ deriv (fun r ↦ x r i) s * ζ (x s) s) t :=
    iteratedDeriv_fun_sub hηc (hdx_cd.mul hζc)
  have hmul : iteratedDeriv 2 (fun s ↦ deriv (fun r ↦ x r i) s * ζ (x s) s) t =
      iteratedDeriv 3 (fun s ↦ x s i) t * ζ (x t) t +
        2 * iteratedDeriv 2 (fun s ↦ x s i) t * deriv (fun s ↦ ζ (x s) s) t +
        deriv (fun s ↦ x s i) t * iteratedDeriv 2 (fun s ↦ ζ (x s) s) t := by
    have hleib := iteratedDeriv_fun_mul (n := 2) hdx_cd hζc
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hleib
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, iteratedDeriv_zero,
      Nat.choose_one_right, Nat.cast_ofNat, Nat.reduceSub, iteratedDeriv_one, Nat.choose_self,
      Nat.sub_self] at hleib
    have h3 : iteratedDeriv 2 (deriv (fun s ↦ x s i)) t =
        iteratedDeriv 3 (fun s ↦ x s i) t :=
      congrFun (iteratedDeriv_succ' (n := 2) (f := fun s ↦ x s i)).symm t
    have h2 : deriv (deriv (fun s ↦ x s i)) t = iteratedDeriv 2 (fun s ↦ x s i) t := by
      simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [hleib, h3, h2]
    ring
  rw [hsub, hmul]
  ring

end Prolongation

/-! ### 2. Reparametrized Jets and Action-Invariance Derivation -/

section ActionInvariance

/-- Recursive chain-rule derivative `d^k x' / dt'^k` for a 1-parameter family of transformed
paths `(s, t) ↦ (X s t, T s t)`. -/
noncomputable def reparamIteratedDeriv :
    ℕ → {n : ℕ} → (ℝ → ℝ → (Fin n → ℝ)) → (ℝ → ℝ → ℝ) → ℝ → ℝ → (Fin n → ℝ)
  | 0, _, X, _, s, t => X s t
  | k + 1, _, X, T, s, t =>
      (deriv (fun u ↦ T s u) t)⁻¹ • deriv (fun u ↦ reparamIteratedDeriv k X T s u) t

/-- Base evaluation of `reparamIteratedDeriv`. -/
@[simp]
theorem reparamIteratedDeriv_zero {n : ℕ} (X : ℝ → ℝ → (Fin n → ℝ)) (T : ℝ → ℝ → ℝ)
    (s t : ℝ) : reparamIteratedDeriv 0 X T s t = X s t := (rfl)

/-- Step evaluation of `reparamIteratedDeriv`. -/
theorem reparamIteratedDeriv_succ (k : ℕ) {n : ℕ} (X : ℝ → ℝ → (Fin n → ℝ)) (T : ℝ → ℝ → ℝ)
    (s t : ℝ) :
    reparamIteratedDeriv (k + 1) X T s t =
      (deriv (fun u ↦ T s u) t)⁻¹ • deriv (fun u ↦ reparamIteratedDeriv k X T s u) t := (rfl)

private lemma reparamIteratedDeriv_eq_iteratedDeriv_aux {n : ℕ} (k : ℕ)
    {X : ℝ → ℝ → (Fin n → ℝ)} {T : ℝ → ℝ → ℝ} {s : ℝ} {x' : ℝ → (Fin n → ℝ)} {t : ℝ}
    (hTd : ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ (fun r ↦ T s r) u)
    (hTne : ∀ᶠ u in 𝓝 t, deriv (fun r ↦ T s r) u ≠ 0)
    (hTcont : ContinuousAt (fun r ↦ T s r) t)
    (hcomp : ∀ᶠ u in 𝓝 t, x' (T s u) = X s u)
    (hx' : ContDiffAt ℝ (k : WithTop ℕ∞) x' (T s t)) :
    ∀ᶠ u in 𝓝 t, reparamIteratedDeriv k X T s u = iteratedDeriv k x' (T s u) := by
  induction k generalizing t with
  | zero =>
    filter_upwards [hcomp] with u hu
    simp [hu]
  | succ k ih =>
    have hx'k : ContDiffAt ℝ (k : WithTop ℕ∞) x' (T s t) :=
      hx'.of_le (by exact_mod_cast Nat.le_succ k)
    have hx'n : ∀ᶠ w in 𝓝 (T s t), ContDiffAt ℝ (k : WithTop ℕ∞) x' w ∧
        DifferentiableAt ℝ (iteratedDeriv k x') w := by
      have hcd : ∀ᶠ w in 𝓝 (T s t), ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) x' w :=
        hx'.eventually (by simp)
      filter_upwards [hcd] with w hw
      exact ⟨hw.of_le (by exact_mod_cast Nat.le_succ k),
        differentiableAt_iteratedDeriv_of_contDiffAt hw⟩
    have ih_ev := ih hTd hTne hTcont hcomp hx'k
    have hnhds : ∀ᶠ u in 𝓝 t,
        (reparamIteratedDeriv k X T s =ᶠ[𝓝 u] fun r ↦ iteratedDeriv k x' (T s r)) ∧
          DifferentiableAt ℝ (fun r ↦ T s r) u ∧ deriv (fun r ↦ T s r) u ≠ 0 ∧
          DifferentiableAt ℝ (iteratedDeriv k x') (T s u) := by
      filter_upwards [ih_ev.eventually_nhds, hTd, hTne,
        hTcont.preimage_mem_nhds hx'n] with u h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4.2⟩
    filter_upwards [hnhds] with u ⟨h1, h2, h3, h4⟩
    rw [reparamIteratedDeriv_succ, h1.deriv_eq]
    have hd : HasDerivAt (fun r ↦ iteratedDeriv k x' (T s r))
        (deriv (fun r ↦ T s r) u • iteratedDeriv (k + 1) x' (T s u)) u := by
      rw [iteratedDeriv_succ]
      exact h4.hasDerivAt.scomp u h2.hasDerivAt
    rw [hd.deriv, smul_smul, inv_mul_cancel₀ h3, one_smul]

/-- For a reparametrized curve `x' (T s u) = X s u` near `t` with `T` smooth and regular at `t`,
`reparamIteratedDeriv k X T s t` equals `iteratedDeriv k x' (T s t)`. -/
theorem reparamIteratedDeriv_eq_iteratedDeriv {n : ℕ} (k : ℕ)
    {X : ℝ → ℝ → (Fin n → ℝ)} {T : ℝ → ℝ → ℝ} {s : ℝ} {x' : ℝ → (Fin n → ℝ)} {t : ℝ}
    (hT : ContDiffAt ℝ 1 (fun r ↦ T s r) t) (hTne : deriv (fun r ↦ T s r) t ≠ 0)
    (hcomp : ∀ᶠ u in 𝓝 t, x' (T s u) = X s u)
    (hx' : ContDiffAt ℝ (k : WithTop ℕ∞) x' (T s t)) :
    reparamIteratedDeriv k X T s t = iteratedDeriv k x' (T s t) := by
  have hTd : ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ (fun r ↦ T s r) u :=
    (hT.eventually (by simp)).mono fun u hu ↦ hu.differentiableAt one_ne_zero
  have hTc : ContinuousAt (deriv (fun r ↦ T s r)) t :=
    (hT.derivWithin (m := 0) le_rfl).continuousAt
  have hTne_ev : ∀ᶠ u in 𝓝 t, deriv (fun r ↦ T s r) u ≠ 0 := hTc.eventually_ne hTne
  exact mem_of_mem_nhds
    (reparamIteratedDeriv_eq_iteratedDeriv_aux k hTd hTne_ev hT.continuousAt hcomp hx')

private lemma contDiffOn_reparamIteratedDeriv {n : ℕ} (k m : ℕ)
    {X : ℝ → ℝ → (Fin n → ℝ)} {T : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hX : ContDiffOn ℝ ((k + m : ℕ) : WithTop ℕ∞) (Function.uncurry X) Ω)
    (hT : ContDiffOn ℝ ((k + m : ℕ) : WithTop ℕ∞) (Function.uncurry T) Ω)
    (hTne : ∀ p ∈ Ω, partialSnd (Function.uncurry T) p ≠ 0) :
    ContDiffOn ℝ (m : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ reparamIteratedDeriv k X T p.1 p.2) Ω := by
  induction k generalizing m with
  | zero =>
    exact (hX.of_le (by exact_mod_cast (by omega : m ≤ 0 + m))).congr fun p _ ↦ rfl
  | succ k ih =>
    have hYk : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞)
        (fun p : ℝ × ℝ ↦ reparamIteratedDeriv k X T p.1 p.2) Ω :=
      ih (m + 1)
        (hX.of_le (by exact_mod_cast (by omega : k + (m + 1) ≤ (k + 1) + m)))
        (hT.of_le (by exact_mod_cast (by omega : k + (m + 1) ≤ (k + 1) + m)))
    have hSdY : ContDiffOn ℝ (m : WithTop ℕ∞)
        (partialSnd (fun p : ℝ × ℝ ↦ reparamIteratedDeriv k X T p.1 p.2)) Ω :=
      hYk.partialSnd hΩ
    have hSdT : ContDiffOn ℝ (m : WithTop ℕ∞) (partialSnd (Function.uncurry T)) Ω :=
      (hT.of_le (by exact_mod_cast (by omega : m + 1 ≤ (k + 1) + m))).partialSnd hΩ
    have hinv : ContDiffOn ℝ (m : WithTop ℕ∞) (fun p ↦ (partialSnd (Function.uncurry T) p)⁻¹) Ω :=
      hSdT.inv hTne
    refine (hinv.smul hSdY).congr fun p _ ↦ ?_
    simp only [reparamIteratedDeriv_succ, partialSnd_def]
    rfl

/-- At `s = 0`, `reparamIteratedDeriv k X T 0 u` agrees with the coordinate derivatives
of `x`. -/
theorem reparamIteratedDeriv_at_zero {n : ℕ} (k : ℕ)
    {X : ℝ → ℝ → (Fin n → ℝ)} {T : ℝ → ℝ → ℝ} {x : ℝ → (Fin n → ℝ)} {t : ℝ}
    (hx : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) x t)
    (hX0 : ∀ᶠ u in 𝓝 t, X 0 u = x u) (hT0 : ∀ᶠ u in 𝓝 t, T 0 u = u) :
    ∀ᶠ u in 𝓝 t, reparamIteratedDeriv k X T 0 u =
      fun i ↦ iteratedDeriv k (fun r ↦ x r i) u := by
  induction k with
  | zero =>
    filter_upwards [hX0] with u hu
    ext i
    simp [hu]
  | succ k ih =>
    have hxk : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) x t :=
      hx.of_le (by exact_mod_cast Nat.le_succ (k + 1))
    have hdT : ∀ᶠ u in 𝓝 t, deriv (fun r ↦ T 0 r) u = 1 := by
      filter_upwards [Filter.Eventually.eventually_nhds hT0] with u hu
      rw [Filter.EventuallyEq.deriv_eq hu, deriv_id'']
    have hxd : ∀ᶠ u in 𝓝 t, ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) x u :=
      (hx.of_le (by exact_mod_cast Nat.le_succ (k + 1))).eventually
        (by norm_cast; exact ENat.natCast_ne_top _)
    filter_upwards [Filter.Eventually.eventually_nhds (ih hxk), hdT, hxd] with u hu hTu hxu
    rw [reparamIteratedDeriv_succ, hTu, inv_one, one_smul, Filter.EventuallyEq.deriv_eq hu]
    have hdiff : DifferentiableAt ℝ (fun r i' ↦ iteratedDeriv k (fun s ↦ x s i') r) u := by
      refine differentiableAt_pi.2 fun i' ↦ ?_
      have hxi : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun s ↦ x s i') u :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i').contDiff.contDiffAt.comp
          u hxu
      exact differentiableAt_iteratedDeriv_of_contDiffAt hxi
    ext i
    rw [← (hasDerivAt_pi.1 hdiff.hasDerivAt i).deriv, iteratedDeriv_succ]

private lemma partialFst_reparamIteratedDeriv_aux {n : ℕ} (k : ℕ)
    {X : ℝ → ℝ → (Fin n → ℝ)} {T : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hX : ContDiffOn ℝ ((k + 2 : ℕ) : WithTop ℕ∞) (Function.uncurry X) Ω)
    (hT : ContDiffOn ℝ ((k + 2 : ℕ) : WithTop ℕ∞) (Function.uncurry T) Ω)
    (hTne : ∀ p ∈ Ω, partialSnd (Function.uncurry T) p ≠ 0)
    {η : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {ζ : (Fin n → ℝ) → ℝ → ℝ}
    {x : ℝ → (Fin n → ℝ)} {t : ℝ} (h0t : (0, t) ∈ Ω)
    (hX0 : ∀ᶠ u in 𝓝 t, X 0 u = x u) (hT0 : ∀ᶠ u in 𝓝 t, T 0 u = u)
    (hdX : ∀ᶠ u in 𝓝 t, partialFst (Function.uncurry X) (0, u) = η (x u) u)
    (hdT : ∀ᶠ u in 𝓝 t, partialFst (Function.uncurry T) (0, u) = ζ (x u) u) :
    ∀ᶠ u in 𝓝 t, ∀ i : Fin n,
      partialFst (fun p : ℝ × ℝ ↦ reparamIteratedDeriv k X T p.1 p.2 i) (0, u) =
        prolongationHigh k η ζ x u i := by
  have hx_cd : ContDiffAt ℝ ((k + 2 : ℕ) : WithTop ℕ∞) x t := by
    have hX_slice : ContDiffAt ℝ ((k + 2 : ℕ) : WithTop ℕ∞) (fun u ↦ X 0 u) t :=
      (hX.contDiffAt (hΩ.mem_nhds h0t)).comp₂ contDiffAt_const contDiffAt_id
    exact hX_slice.congr_of_eventuallyEq (hX0.mono fun _ h ↦ h.symm)
  have hζ_cd : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun u ↦ ζ (x u) u) t := by
    have hFT : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (partialFst (Function.uncurry T)) Ω :=
      (hT.of_le (by exact_mod_cast (by omega : (k + 1) + 1 ≤ k + 2))).partialFst hΩ
    have hFT_slice : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
        (fun u ↦ partialFst (Function.uncurry T) (0, u)) t :=
      (hFT.contDiffAt (hΩ.mem_nhds h0t)).comp₂ contDiffAt_const contDiffAt_id
    exact hFT_slice.congr_of_eventuallyEq (hdT.mono fun _ h ↦ h.symm)
  have hη_cd : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun u ↦ η (x u) u) t := by
    have hFX : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (partialFst (Function.uncurry X)) Ω :=
      (hX.of_le (by exact_mod_cast (by omega : (k + 1) + 1 ≤ k + 2))).partialFst hΩ
    have hFX_slice : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
        (fun u ↦ partialFst (Function.uncurry X) (0, u)) t :=
      (hFX.contDiffAt (hΩ.mem_nhds h0t)).comp₂ contDiffAt_const contDiffAt_id
    exact hFX_slice.congr_of_eventuallyEq (hdX.mono fun _ h ↦ h.symm)
  induction k with
  | zero =>
    have h0mem : ∀ᶠ u in 𝓝 t, (0, u) ∈ Ω :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hΩ.mem_nhds h0t)
    filter_upwards [hdX, h0mem] with u hu huΩ i
    have hdiff : DifferentiableAt ℝ (fun s ↦ X s u) 0 :=
      (hX.of_le (by exact_mod_cast (by omega : 1 ≤ 0 + 2))).differentiableAt_fst hΩ le_rfl huΩ
    rw [prolongationHigh_zero, partialFst_def]
    simp only [reparamIteratedDeriv_zero]
    have hu' := hu
    rw [partialFst_def] at hu'
    rw [(hasDerivAt_pi.1 hdiff.hasDerivAt i).deriv]
    exact congrFun hu' i
  | succ k ih =>
    have hX' : ContDiffOn ℝ ((k + 2 : ℕ) : WithTop ℕ∞) (Function.uncurry X) Ω :=
      hX.of_le (by exact_mod_cast (by omega : k + 2 ≤ k + 1 + 2))
    have hT' : ContDiffOn ℝ ((k + 2 : ℕ) : WithTop ℕ∞) (Function.uncurry T) Ω :=
      hT.of_le (by exact_mod_cast (by omega : k + 2 ≤ k + 1 + 2))
    have hx_cd' : ContDiffAt ℝ ((k + 2 : ℕ) : WithTop ℕ∞) x t :=
      hx_cd.of_le (by exact_mod_cast (by omega : k + 2 ≤ k + 1 + 2))
    have hζ_cd' : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun u ↦ ζ (x u) u) t :=
      hζ_cd.of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 1 + 1))
    have hη_cd' : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun u ↦ η (x u) u) t :=
      hη_cd.of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 1 + 1))
    have ih_ev := ih hX' hT' hx_cd' hζ_cd' hη_cd'
    have hYk_cd : ContDiffOn ℝ 2
        (fun p : ℝ × ℝ ↦ reparamIteratedDeriv k X T p.1 p.2) Ω :=
      contDiffOn_reparamIteratedDeriv k 2 hΩ hX' hT' hTne
    have hT2 : ContDiffOn ℝ 2 (Function.uncurry T) Ω :=
      hT.of_le (by exact_mod_cast (by omega : 2 ≤ k + 1 + 2))
    have h0mem : ∀ᶠ u in 𝓝 t, (0, u) ∈ Ω :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hΩ.mem_nhds h0t)
    have hT0_deriv : ∀ᶠ u in 𝓝 t, partialSnd (Function.uncurry T) (0, u) = 1 := by
      filter_upwards [Filter.Eventually.eventually_nhds hT0] with u hu
      rw [partialSnd_def]
      dsimp only [Function.uncurry]
      rw [Filter.EventuallyEq.deriv_eq hu, deriv_id'']
    have hYk0 := reparamIteratedDeriv_at_zero k
      (hx_cd.of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 1 + 2))) hX0 hT0
    have hcd_all : ∀ᶠ u in 𝓝 t,
        ContDiffAt ℝ ((k + 1 + 2 : ℕ) : WithTop ℕ∞) x u ∧
        ContDiffAt ℝ ((k + 1 + 1 : ℕ) : WithTop ℕ∞) (fun r ↦ ζ (x r) r) u ∧
        ContDiffAt ℝ ((k + 1 + 1 : ℕ) : WithTop ℕ∞) (fun r ↦ η (x r) r) u := by
      filter_upwards [hx_cd.eventually (ENat.natCast_ne_coe_top _),
        hζ_cd.eventually (ENat.natCast_ne_coe_top _),
        hη_cd.eventually (ENat.natCast_ne_coe_top _)]
        with u h1 h2 h3
      exact ⟨h1, h2, h3⟩
    filter_upwards [h0mem, Filter.Eventually.eventually_nhds ih_ev,
      Filter.Eventually.eventually_nhds hdT, hT0_deriv,
      Filter.Eventually.eventually_nhds hYk0, hcd_all] with u huΩ hih hζu hTu hY0 hcd i
    have hYki_cd : ContDiffOn ℝ 2
        (fun p : ℝ × ℝ ↦ reparamIteratedDeriv k X T p.1 p.2 i) Ω :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.comp_contDiffOn
        hYk_cd
    have hSdYki_cd : ContDiffOn ℝ 1
        (partialSnd (fun p : ℝ × ℝ ↦ reparamIteratedDeriv k X T p.1 p.2 i)) Ω :=
      hYki_cd.partialSnd hΩ
    have hSdT_cd : ContDiffOn ℝ 1 (partialSnd (Function.uncurry T)) Ω :=
      hT2.partialSnd hΩ
    have hinv_cd : ContDiffOn ℝ 1 (fun p ↦ (partialSnd (Function.uncurry T) p)⁻¹) Ω :=
      hSdT_cd.inv hTne
    have hEq_on : Set.EqOn
        (fun p : ℝ × ℝ ↦ reparamIteratedDeriv (k + 1) X T p.1 p.2 i)
        (fun p : ℝ × ℝ ↦ (partialSnd (Function.uncurry T) p)⁻¹ *
          partialSnd (fun q : ℝ × ℝ ↦ reparamIteratedDeriv k X T q.1 q.2 i) p) Ω := by
      intro p hp
      dsimp only
      rw [reparamIteratedDeriv_succ, Pi.smul_apply, smul_eq_mul, partialSnd_def, partialSnd_def]
      congr 1
      have hdiff : DifferentiableAt ℝ (fun r ↦ reparamIteratedDeriv k X T p.1 r) p.2 :=
        hYk_cd.differentiableAt_snd hΩ (by norm_num) hp
      exact (hasDerivAt_pi.1 hdiff.hasDerivAt i).deriv.symm
    rw [partialFst_congrOn hΩ huΩ hEq_on]
    rw [partialFst_mul (hinv_cd.differentiableAt_fst hΩ le_rfl huΩ)
      (hSdYki_cd.differentiableAt_fst hΩ le_rfl huΩ)]
    rw [partialFst_inv (hSdT_cd.differentiableAt_fst hΩ le_rfl huΩ) (hTne (0, u) huΩ)]
    rw [hTu, one_pow, div_one, inv_one, one_mul]
    rw [partialFst_partialSnd_eq_partialSnd_partialFst hΩ hT2 huΩ,
      partialFst_partialSnd_eq_partialSnd_partialFst hΩ hYki_cd huΩ]
    have hdT_eq : partialSnd (partialFst (Function.uncurry T)) (0, u) =
        deriv (fun r ↦ ζ (x r) r) u := by
      rw [partialSnd_def]
      exact Filter.EventuallyEq.deriv_eq hζu
    have hdY_eq : partialSnd (fun q : ℝ × ℝ ↦
        reparamIteratedDeriv k X T q.1 q.2 i) (0, u) =
        iteratedDeriv (k + 1) (fun r ↦ x r i) u := by
      rw [partialSnd_def]
      have hfun : (fun r ↦ reparamIteratedDeriv k X T 0 r i) =ᶠ[𝓝 u]
          fun r ↦ iteratedDeriv k (fun s ↦ x s i) r := by
        filter_upwards [hY0] with r hr
        exact congrFun hr i
      rw [hfun.deriv_eq, iteratedDeriv_succ]
    have hSY_eq : partialSnd (partialFst
        (fun q : ℝ × ℝ ↦ reparamIteratedDeriv k X T q.1 q.2 i)) (0, u) =
        deriv (fun r ↦ prolongationHigh k η ζ x r i) u := by
      rw [partialSnd_def]
      have hfun : (fun r ↦ partialFst
          (fun q : ℝ × ℝ ↦ reparamIteratedDeriv k X T q.1 q.2 i) (0, r)) =ᶠ[𝓝 u]
          fun r ↦ prolongationHigh k η ζ x r i := by
        filter_upwards [hih] with r hr
        exact hr i
      exact hfun.deriv_eq
    rw [hdT_eq, hdY_eq, hSY_eq]
    have hxi_cd : ContDiffAt ℝ ((k + 1 + 2 : ℕ) : WithTop ℕ∞) (fun r ↦ x r i) u :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.contDiffAt.comp u
        hcd.1
    have hηi_cd : ContDiffAt ℝ ((k + 1 + 1 : ℕ) : WithTop ℕ∞) (fun r ↦ η (x r) r i) u :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.contDiffAt.comp u
        hcd.2.2
    have hevo_cd : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun r ↦ evoChar η ζ x r i) u := by
      have hdx_cd : ContDiffAt ℝ ((k + 1 + 1 : ℕ) : WithTop ℕ∞) (deriv (fun r ↦ x r i)) u := by
        rw [show k + 1 + 2 = 1 + (k + 1 + 1) by omega] at hxi_cd
        simpa [iteratedDeriv_one] using
          contDiffAt_iteratedDeriv_of_add (k := 1) (m := k + 1 + 1) hxi_cd
      have hfun : (fun r ↦ evoChar η ζ x r i) =
          fun r ↦ η (x r) r i - deriv (fun s ↦ x s i) r * ζ (x r) r :=
        funext fun r ↦ evoChar_def η ζ x r i
      rw [hfun]
      exact (hηi_cd.of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 1 + 1))).sub
        ((hdx_cd.of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 1 + 1))).mul
          (hcd.2.1.of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 1 + 1))))
    have hd_evo : HasDerivAt (iteratedDeriv k (fun r ↦ evoChar η ζ x r i))
        (iteratedDeriv (k + 1) (fun r ↦ evoChar η ζ x r i) u) u := by
      rw [iteratedDeriv_succ]
      exact (differentiableAt_iteratedDeriv_of_contDiffAt hevo_cd).hasDerivAt
    have hd_xk : HasDerivAt (iteratedDeriv (k + 1) (fun r ↦ x r i))
        (iteratedDeriv (k + 2) (fun r ↦ x r i) u) u := by
      nth_rw 2 [iteratedDeriv_succ]
      have h1 : ContDiffAt ℝ ((k + 1 + 1 : ℕ) : WithTop ℕ∞) (fun r ↦ x r i) u :=
        hxi_cd.of_le (by exact_mod_cast (by omega : k + 1 + 1 ≤ k + 1 + 2))
      exact (differentiableAt_iteratedDeriv_of_contDiffAt h1).hasDerivAt
    have hd_ζ : HasDerivAt (fun r ↦ ζ (x r) r) (deriv (fun r ↦ ζ (x r) r) u) u :=
      ((hcd.2.1.of_le (by exact_mod_cast (by omega : 1 ≤ k + 1 + 1))).differentiableAt
        one_ne_zero).hasDerivAt
    have hd_prol : HasDerivAt (fun r ↦ prolongationHigh k η ζ x r i)
        (iteratedDeriv (k + 1) (fun r ↦ evoChar η ζ x r i) u +
          (iteratedDeriv (k + 2) (fun r ↦ x r i) u * ζ (x u) u +
            iteratedDeriv (k + 1) (fun r ↦ x r i) u * deriv (fun r ↦ ζ (x r) r) u)) u := by
      have hfun : (fun r ↦ prolongationHigh k η ζ x r i) =
          fun r ↦ iteratedDeriv k (fun s ↦ evoChar η ζ x s i) r +
            iteratedDeriv (k + 1) (fun s ↦ x s i) r * ζ (x r) r :=
        funext fun r ↦ prolongationHigh_def k η ζ x r i
      rw [hfun]
      exact hd_evo.add (hd_xk.mul hd_ζ)
    rw [hd_prol.deriv, prolongationHigh_def]
    ring

/-- Differentiating the $k$-th reparametrized coordinate derivative `s ↦ d^k x'_i/dt'^k (s, t)`
at `s = 0` yields the $k$-th prolongation `prolongationHigh k η ζ x t i`. -/
theorem hasDerivAt_s_reparamIteratedDeriv {n : ℕ} (k : ℕ)
    {X : ℝ → ℝ → (Fin n → ℝ)} {T : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hX : ContDiffOn ℝ ((k + 2 : ℕ) : WithTop ℕ∞) (Function.uncurry X) Ω)
    (hT : ContDiffOn ℝ ((k + 2 : ℕ) : WithTop ℕ∞) (Function.uncurry T) Ω)
    (hTne : ∀ p ∈ Ω, partialSnd (Function.uncurry T) p ≠ 0)
    {η : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {ζ : (Fin n → ℝ) → ℝ → ℝ}
    {x : ℝ → (Fin n → ℝ)} {t : ℝ} (h0t : (0, t) ∈ Ω)
    (hX0 : ∀ᶠ u in 𝓝 t, X 0 u = x u) (hT0 : ∀ᶠ u in 𝓝 t, T 0 u = u)
    (hdX : ∀ᶠ u in 𝓝 t, partialFst (Function.uncurry X) (0, u) = η (x u) u)
    (hdT : ∀ᶠ u in 𝓝 t, partialFst (Function.uncurry T) (0, u) = ζ (x u) u) (i : Fin n) :
    HasDerivAt (fun s ↦ reparamIteratedDeriv k X T s t i)
      (prolongationHigh k η ζ x t i) 0 := by
  have hY_cd : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ reparamIteratedDeriv k X T p.1 p.2) Ω :=
    contDiffOn_reparamIteratedDeriv k 2 hΩ hX hT hTne
  have hYi_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ reparamIteratedDeriv k X T p.1 p.2 i) Ω :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.comp_contDiffOn
      hY_cd).of_le one_le_two
  have hdiff : DifferentiableAt ℝ (fun s ↦ reparamIteratedDeriv k X T s t i) 0 :=
    hYi_cd.differentiableAt_fst hΩ le_rfl h0t
  have hval := mem_of_mem_nhds
    (partialFst_reparamIteratedDeriv_aux k hΩ hX hT hTne h0t hX0 hT0 hdX hdT) i
  rw [partialFst_def] at hval
  exact hval ▸ hdiff.hasDerivAt

end ActionInvariance

end Papers.arxiv_2112_13440
