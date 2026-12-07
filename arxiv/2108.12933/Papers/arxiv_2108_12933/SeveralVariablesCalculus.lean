module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khodr Shamseddine, "On the analyticity of
   WLUD^\infty functions of one variable and WLUD^\infty functions of several variables in a
   complete non-Archimedean valued field", arXiv:2108.12933 (v2),
   https://arxiv.org/abs/2108.12933. Original paper copyright (c) 2021 Khodr Shamseddine,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2108_12933.SeveralVariablesDefs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Positivity

/-!
# Multivariate Ordered-Field Differential Calculus and WLUD Characterizations

This module proves the core partial, Fréchet, Jacobian, iterated-derivative, and Taylor-polynomial
calculus rules over an ordered field `𝒩` under standard Lean axioms, together with the
coordinatewise and order-one characterizations of multivariate weak local uniform differentiability,
following Sections 2 and 3 of Khodr Shamseddine, *On the analyticity of $\mathrm{WLUD}^\infty$
functions of one variable and $\mathrm{WLUD}^\infty$ functions of several variables in a complete
non-Archimedean valued field*, `arXiv:2108.12933v2`.

## Main declarations

* `Nonarchimedean.HasPartialDerivAt.unique`, `Nonarchimedean.HasPartialDerivAt.add`,
  `Nonarchimedean.HasPartialDerivAt.mul`, `Nonarchimedean.partialDeriv_add`,
  `Nonarchimedean.partialDeriv_mul`, `Nonarchimedean.partialDeriv_sum`: partial derivative rules.
* `Nonarchimedean.HasScalarFrechetDerivAt.unique`, `Nonarchimedean.HasFrechetDerivAt.unique`,
  `Nonarchimedean.hasFrechetDerivAt_iff_forall_coord`, `Nonarchimedean.maxNorm_linearMap_le`,
  `Nonarchimedean.HasFrechetDerivAt.comp`, `Nonarchimedean.jacobianMatrix_comp`,
  `Nonarchimedean.HasFrechetDerivAt.continuousAt`: Fréchet differentiability, operator bounds,
  chain rule, and continuity.
* `Nonarchimedean.IsFrechetDiffAt.joinCoords_truncCoords`,
  `Nonarchimedean.jacobianDet_joinCoords_truncCoords`: block-triangular coordinate-splitting
  Jacobian determinant identity `JG(t) = J̃Φ(t)`.
* `Nonarchimedean.dirIterDeriv_one`, `Nonarchimedean.dirIterDeriv_succ`,
  `Nonarchimedean.HasMvIterDiffOn.add`, `Nonarchimedean.HasMvIterDiffOn.smul`,
  `Nonarchimedean.hasMvIterDiffOn_iterPartialDeriv`: iterated differentiability and directional
  operator recurrences.
* `Nonarchimedean.IsWLUDMvOrderAt.restrict`, `Nonarchimedean.IsWLUDMvOrderAt.congr_of_isOpen`,
  `Nonarchimedean.isWLUDMvAt_iff_isWLUDMapAt_fin_one`,
  `Nonarchimedean.isWLUDMvAt_iff_isWLUDMvOrderAt_one`: WLUD restriction, local congruence, and
  scalar/order-one equivalences.

## Source correspondence

* Section 2, Notation 2 (`JG(t) = J̃Φ(t)`):
  `Nonarchimedean.IsFrechetDiffAt.joinCoords_truncCoords_and_jacobianDet`.
* Section 3, Definitions `` and `` equivalences:
  `Nonarchimedean.isWLUDMvAt_iff_isWLUDMapAt_fin_one`,
  `Nonarchimedean.isWLUDMvAt_iff_isWLUDMvOrderAt_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_12933

namespace Nonarchimedean

section CalcHelpers

private def splitFinEquiv {n m : ℕ} (hmn : m ≤ n) : Fin (n - m) ⊕ Fin m ≃ Fin n where
  toFun
    | Sum.inl i => ⟨i.1, by omega⟩
    | Sum.inr j => ⟨n - m + j.1, by omega⟩
  invFun k :=
    if hk : k.1 < n - m then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨k.1 - (n - m), by omega⟩
  left_inv
    | Sum.inl i => by simp [i.2]
    | Sum.inr j => by
      have hnot : ¬ (n - m + j.1 < n - m) := by omega
      simp [hnot]
  right_inv k := by
    by_cases hk : k.1 < n - m
    · simp [hk]
    · simp only [hk, ↓reduceDIte]
      exact Fin.ext (by dsimp; omega)


variable {𝒩 : Type*} [Field 𝒩]

private lemma update_add_sub_self {n : ℕ} (x₀ : Fin n → 𝒩) (j : Fin n) (t : 𝒩) :
    Function.update x₀ j (x₀ j + t) - x₀ = t • Pi.single j 1 := by
  ext k
  by_cases hkj : k = j
  · subst hkj
    simp [Function.update_self]
  · simp [Function.update_of_ne hkj, Pi.single_eq_of_ne hkj]

private lemma pi_eq_sum_single {n : ℕ} (v : Fin n → 𝒩) :
    v = ∑ j : Fin n, v j • Pi.single j (1 : 𝒩) := by
  ext i
  rw [Finset.sum_apply]
  have hsum : (∑ j : Fin n, (v j • Pi.single j (1 : 𝒩)) i) =
      ∑ j : Fin n, if i = j then v j else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hsum, Finset.sum_ite_eq]
  simp


end CalcHelpers

section DerivativesOrdered

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]

/-- Uniqueness of partial derivatives over an ordered field. -/
theorem HasPartialDerivAt.unique {n : ℕ} {j : Fin n} {f : (Fin n → 𝒩) → 𝒩}
    {d₁ d₂ : 𝒩} {x₀ : Fin n → 𝒩}
    (h₁ : HasPartialDerivAt j f d₁ x₀) (h₂ : HasPartialDerivAt j f d₂ x₀) :
    d₁ = d₂ := by
  by_contra hne
  have hdiff : 0 < |d₁ - d₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hε : 0 < |d₁ - d₂| / 4 := div_pos hdiff (by norm_num)
  rcases h₁ (|d₁ - d₂| / 4) hε with ⟨δ₁, hδ₁, hb₁⟩
  rcases h₂ (|d₁ - d₂| / 4) hε with ⟨δ₂, hδ₂, hb₂⟩
  let t : 𝒩 := min δ₁ δ₂ / 2
  have hmin : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have ht_pos : 0 < t := half_pos hmin
  have ht_lt : |t| < min δ₁ δ₂ := by
    rw [abs_of_pos ht_pos]
    exact half_lt_self hmin
  have h_id : (d₁ - d₂) * t =
      (f (Function.update x₀ j (x₀ j + t)) - f x₀ - d₂ * t) -
        (f (Function.update x₀ j (x₀ j + t)) - f x₀ - d₁ * t) := by ring
  have h_le : |d₁ - d₂| * |t| ≤ (|d₁ - d₂| / 2) * |t| := by
    calc
      |d₁ - d₂| * |t| = |(d₁ - d₂) * t| := (abs_mul _ _).symm
      _ ≤ |f (Function.update x₀ j (x₀ j + t)) - f x₀ - d₂ * t| +
            |f (Function.update x₀ j (x₀ j + t)) - f x₀ - d₁ * t| := by
        rw [h_id]
        exact abs_sub _ _
      _ ≤ |d₁ - d₂| / 4 * |t| + |d₁ - d₂| / 4 * |t| :=
        add_le_add (hb₂ t (ht_lt.trans_le (min_le_right _ _)))
          (hb₁ t (ht_lt.trans_le (min_le_left _ _)))
      _ = (|d₁ - d₂| / 2) * |t| := by ring
  have h_abs_t : 0 < |t| := abs_pos.mpr ht_pos.ne'
  have h_cancel : |d₁ - d₂| ≤ |d₁ - d₂| / 2 := le_of_mul_le_mul_right h_le h_abs_t
  linarith

/-- Evaluation of `partialDeriv` from a `HasPartialDerivAt` witness. -/
theorem HasPartialDerivAt.partialDeriv_eq {n : ℕ} {j : Fin n} {f : (Fin n → 𝒩) → 𝒩}
    {d : 𝒩} {x₀ : Fin n → 𝒩} (h : HasPartialDerivAt j f d x₀) :
    partialDeriv j f x₀ = d :=
  h.isPartialDiffAt.hasPartialDerivAt.unique h

/-- Partial derivative of a constant function is `0`. -/
theorem hasPartialDerivAt_const {n : ℕ} (j : Fin n) (c : 𝒩) (x₀ : Fin n → 𝒩) :
    HasPartialDerivAt j (fun _ ↦ c) 0 x₀ := by
  intro ε hε
  refine ⟨1, zero_lt_one, fun t _ ↦ ?_⟩
  simpa using mul_nonneg hε.le (abs_nonneg t)

/-- Evaluation of `partialDeriv` on a constant function. -/
theorem partialDeriv_const {n : ℕ} (j : Fin n) (c : 𝒩) (x₀ : Fin n → 𝒩) :
    partialDeriv j (fun _ ↦ c) x₀ = 0 :=
  (hasPartialDerivAt_const j c x₀).partialDeriv_eq

/-- Partial derivative of a coordinate projection `x ↦ x i`. -/
theorem hasPartialDerivAt_coord {n : ℕ} (j i : Fin n) (x₀ : Fin n → 𝒩) :
    HasPartialDerivAt j (fun x ↦ x i) (if i = j then 1 else 0) x₀ := by
  intro ε hε
  refine ⟨1, zero_lt_one, fun t _ ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    simpa [Function.update_self] using mul_nonneg hε.le (abs_nonneg t)
  · simpa [Function.update_of_ne hij, hij] using mul_nonneg hε.le (abs_nonneg t)

/-- Formula for `partialDeriv` of a coordinate projection. -/
theorem partialDeriv_coord {n : ℕ} (j i : Fin n) (x₀ : Fin n → 𝒩) :
    partialDeriv j (fun x ↦ x i) x₀ = if i = j then 1 else 0 :=
  (hasPartialDerivAt_coord j i x₀).partialDeriv_eq

/-- Sum rule for `HasPartialDerivAt`. -/
theorem HasPartialDerivAt.add {n : ℕ} {j : Fin n} {f g : (Fin n → 𝒩) → 𝒩}
    {df dg : 𝒩} {x₀ : Fin n → 𝒩}
    (hf : HasPartialDerivAt j f df x₀) (hg : HasPartialDerivAt j g dg x₀) :
    HasPartialDerivAt j (fun x ↦ f x + g x) (df + dg) x₀ := by
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  rcases hf (ε / 2) hε2 with ⟨δ₁, hδ₁, hb₁⟩
  rcases hg (ε / 2) hε2 with ⟨δ₂, hδ₂, hb₂⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht ↦ ?_⟩
  have h_id : (f (Function.update x₀ j (x₀ j + t)) + g (Function.update x₀ j (x₀ j + t))) -
      (f x₀ + g x₀) - (df + dg) * t =
      (f (Function.update x₀ j (x₀ j + t)) - f x₀ - df * t) +
        (g (Function.update x₀ j (x₀ j + t)) - g x₀ - dg * t) := by ring
  rw [h_id]
  calc
    |(f (Function.update x₀ j (x₀ j + t)) - f x₀ - df * t) +
        (g (Function.update x₀ j (x₀ j + t)) - g x₀ - dg * t)|
      ≤ |f (Function.update x₀ j (x₀ j + t)) - f x₀ - df * t| +
          |g (Function.update x₀ j (x₀ j + t)) - g x₀ - dg * t| := abs_add_le _ _
    _ ≤ ε / 2 * |t| + ε / 2 * |t| :=
      add_le_add (hb₁ t (ht.trans_le (min_le_left _ _)))
        (hb₂ t (ht.trans_le (min_le_right _ _)))
    _ = ε * |t| := by ring

/-- Difference rule for `HasPartialDerivAt`. -/
theorem HasPartialDerivAt.sub {n : ℕ} {j : Fin n} {f g : (Fin n → 𝒩) → 𝒩}
    {df dg : 𝒩} {x₀ : Fin n → 𝒩}
    (hf : HasPartialDerivAt j f df x₀) (hg : HasPartialDerivAt j g dg x₀) :
    HasPartialDerivAt j (fun x ↦ f x - g x) (df - dg) x₀ := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar multiple rule for `HasPartialDerivAt`. -/
theorem HasPartialDerivAt.smul {n : ℕ} {j : Fin n} (c : 𝒩) {f : (Fin n → 𝒩) → 𝒩}
    {df : 𝒩} {x₀ : Fin n → 𝒩} (hf : HasPartialDerivAt j f df x₀) :
    HasPartialDerivAt j (fun x ↦ c * f x) (c * df) x₀ := by
  intro ε hε
  have hden : 0 < |c| + 1 := by positivity
  rcases hf (ε / (|c| + 1)) (div_pos hε hden) with ⟨δ, hδ, hb⟩
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have h_id : c * f (Function.update x₀ j (x₀ j + t)) - c * f x₀ - c * df * t =
      c * (f (Function.update x₀ j (x₀ j + t)) - f x₀ - df * t) := by ring
  rw [h_id, abs_mul]
  have hc_le : |c| ≤ |c| + 1 := le_add_of_nonneg_right zero_le_one
  calc
    |c| * |f (Function.update x₀ j (x₀ j + t)) - f x₀ - df * t|
      ≤ (|c| + 1) * (ε / (|c| + 1) * |t|) :=
        mul_le_mul hc_le (hb t ht) (abs_nonneg _) hden.le
    _ = ε * |t| := by field_simp [hden.ne']

/-- Right constant multiplication rule for `HasPartialDerivAt`. -/
theorem HasPartialDerivAt.mul_const {n : ℕ} {j : Fin n} {f : (Fin n → 𝒩) → 𝒩}
    {df : 𝒩} {x₀ : Fin n → 𝒩} (hf : HasPartialDerivAt j f df x₀) (c : 𝒩) :
    HasPartialDerivAt j (fun x ↦ f x * c) (df * c) x₀ := by
  simpa [mul_comm] using hf.smul c

/-- Finite sum rule for `HasPartialDerivAt`. -/
theorem HasPartialDerivAt.sum {n : ℕ} {ι : Type*} {s : Finset ι} {j : Fin n}
    {f : ι → (Fin n → 𝒩) → 𝒩} {df : ι → 𝒩} {x₀ : Fin n → 𝒩}
    (hf : ∀ k ∈ s, HasPartialDerivAt j (f k) (df k) x₀) :
    HasPartialDerivAt j (fun x ↦ ∑ k ∈ s, f k x) (∑ k ∈ s, df k) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasPartialDerivAt_const j 0 x₀
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- Product rule for `HasPartialDerivAt`. -/
theorem HasPartialDerivAt.mul {n : ℕ} {j : Fin n} {f g : (Fin n → 𝒩) → 𝒩}
    {df dg : 𝒩} {x₀ : Fin n → 𝒩}
    (hf : HasPartialDerivAt j f df x₀) (hg : HasPartialDerivAt j g dg x₀) :
    HasPartialDerivAt j (fun x ↦ f x * g x) (df * g x₀ + f x₀ * dg) x₀ := by
  intro ε hε
  have hBg : 0 < |g x₀| + 2 := by positivity
  have hBf : 0 < |f x₀| + 1 := by positivity
  have hBdf : 0 < |df| + 1 := by positivity
  have hDg : 0 < |dg| + 1 := by positivity
  rcases hg 1 zero_lt_one with ⟨δg₀, hδg₀, hbg₀⟩
  rcases hf (ε / (3 * (|g x₀| + 2))) (div_pos hε (by positivity)) with ⟨δ₁, hδ₁, hb₁⟩
  rcases hg (ε / (3 * (|f x₀| + 1))) (div_pos hε (by positivity)) with ⟨δ₂, hδ₂, hb₂⟩
  let η : 𝒩 := min 1 (ε / (3 * (|df| + 1)))
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  let δ₃ : 𝒩 := min δg₀ (η / (|dg| + 1))
  have hδ₃ : 0 < δ₃ := lt_min hδg₀ (div_pos hη hDg)
  refine ⟨min (min δ₁ δ₂) δ₃, lt_min (lt_min hδ₁ hδ₂) hδ₃, fun t ht ↦ ?_⟩
  have ht₁ : |t| < δ₁ := ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ht₂ : |t| < δ₂ := ht.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ht₃ : |t| < δ₃ := ht.trans_le (min_le_right _ _)
  set xt := Function.update x₀ j (x₀ j + t)
  have hg_diff : |g xt - g x₀| ≤ η := by
    have h₁ : |g xt - g x₀ - dg * t| ≤ 1 * |t| :=
      hbg₀ t (ht₃.trans_le (min_le_left _ _))
    have h₂ : |g xt - g x₀| ≤ (|dg| + 1) * |t| := by
      calc
        |g xt - g x₀| = |(g xt - g x₀ - dg * t) + dg * t| := by ring_nf
        _ ≤ |g xt - g x₀ - dg * t| + |dg * t| := abs_add_le _ _
        _ ≤ 1 * |t| + |dg| * |t| := add_le_add h₁ (by rw [abs_mul])
        _ = (|dg| + 1) * |t| := by ring
    have h₃ : (|dg| + 1) * |t| < η := by
      have ht_eta : |t| < η / (|dg| + 1) := ht₃.trans_le (min_le_right _ _)
      calc
        (|dg| + 1) * |t| < (|dg| + 1) * (η / (|dg| + 1)) :=
          mul_lt_mul_of_pos_left ht_eta hDg
        _ = η := mul_div_cancel₀ η hDg.ne'
    exact h₂.trans h₃.le
  have hg_xt : |g xt| ≤ |g x₀| + 2 := by
    have h1 : |g xt| ≤ |g x₀| + |g xt - g x₀| := by
      simpa [add_comm] using abs_add_le (g x₀) (g xt - g x₀)
    have hη1 : η ≤ 1 := min_le_left _ _
    linarith
  have h_id : f xt * g xt - f x₀ * g x₀ - (df * g x₀ + f x₀ * dg) * t =
      (f xt - f x₀ - df * t) * g xt + f x₀ * (g xt - g x₀ - dg * t) +
        df * t * (g xt - g x₀) := by ring
  have h_part1 : |(f xt - f x₀ - df * t) * g xt| ≤ ε / 3 * |t| := by
    rw [abs_mul]
    have h_rhs_nonneg : 0 ≤ ε / (3 * (|g x₀| + 2)) * |t| := by positivity
    calc
      |f xt - f x₀ - df * t| * |g xt|
        ≤ (ε / (3 * (|g x₀| + 2)) * |t|) * (|g x₀| + 2) :=
          mul_le_mul (hb₁ t ht₁) hg_xt (abs_nonneg _) h_rhs_nonneg
      _ = ε / 3 * |t| := by field_simp [hBg.ne']
  have h_part2 : |f x₀ * (g xt - g x₀ - dg * t)| ≤ ε / 3 * |t| := by
    rw [abs_mul]
    have hf_le : |f x₀| ≤ |f x₀| + 1 := le_add_of_nonneg_right zero_le_one
    calc
      |f x₀| * |g xt - g x₀ - dg * t|
        ≤ (|f x₀| + 1) * (ε / (3 * (|f x₀| + 1)) * |t|) :=
          mul_le_mul hf_le (hb₂ t ht₂) (abs_nonneg _) hBf.le
      _ = ε / 3 * |t| := by field_simp [hBf.ne']
  have h_part3 : |df * t * (g xt - g x₀)| ≤ ε / 3 * |t| := by
    rw [abs_mul, abs_mul]
    have hdf_le : |df| ≤ |df| + 1 := le_add_of_nonneg_right zero_le_one
    have hη_le : η ≤ ε / (3 * (|df| + 1)) := min_le_right _ _
    calc
      |df| * |t| * |g xt - g x₀|
        ≤ (|df| + 1) * |t| * (ε / (3 * (|df| + 1))) := by
          refine mul_le_mul ?_ (hg_diff.trans hη_le) (abs_nonneg _) ?_
          · exact mul_le_mul_of_nonneg_right hdf_le (abs_nonneg t)
          · positivity
      _ = ε / 3 * |t| := by field_simp [hBdf.ne']
  rw [h_id]
  calc
    |(f xt - f x₀ - df * t) * g xt + f x₀ * (g xt - g x₀ - dg * t) +
        df * t * (g xt - g x₀)|
      ≤ |(f xt - f x₀ - df * t) * g xt + f x₀ * (g xt - g x₀ - dg * t)| +
          |df * t * (g xt - g x₀)| := abs_add_le _ _
    _ ≤ |(f xt - f x₀ - df * t) * g xt| + |f x₀ * (g xt - g x₀ - dg * t)| +
          |df * t * (g xt - g x₀)| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ ε / 3 * |t| + ε / 3 * |t| + ε / 3 * |t| :=
      add_le_add (add_le_add h_part1 h_part2) h_part3
    _ = ε * |t| := by ring

/-- Sum rule for `IsPartialDiffAt`. -/
theorem IsPartialDiffAt.add {n : ℕ} {j : Fin n} {f g : (Fin n → 𝒩) → 𝒩}
    {x₀ : Fin n → 𝒩} (hf : IsPartialDiffAt j f x₀) (hg : IsPartialDiffAt j g x₀) :
    IsPartialDiffAt j (fun x ↦ f x + g x) x₀ :=
  (hf.hasPartialDerivAt.add hg.hasPartialDerivAt).isPartialDiffAt

/-- Sum rule for `partialDeriv`. -/
theorem partialDeriv_add {n : ℕ} {j : Fin n} {f g : (Fin n → 𝒩) → 𝒩}
    {x₀ : Fin n → 𝒩} (hf : IsPartialDiffAt j f x₀) (hg : IsPartialDiffAt j g x₀) :
    partialDeriv j (fun x ↦ f x + g x) x₀ = partialDeriv j f x₀ + partialDeriv j g x₀ :=
  (hf.hasPartialDerivAt.add hg.hasPartialDerivAt).partialDeriv_eq

/-- Difference rule for `IsPartialDiffAt`. -/
theorem IsPartialDiffAt.sub {n : ℕ} {j : Fin n} {f g : (Fin n → 𝒩) → 𝒩}
    {x₀ : Fin n → 𝒩} (hf : IsPartialDiffAt j f x₀) (hg : IsPartialDiffAt j g x₀) :
    IsPartialDiffAt j (fun x ↦ f x - g x) x₀ :=
  (hf.hasPartialDerivAt.sub hg.hasPartialDerivAt).isPartialDiffAt

/-- Difference rule for `partialDeriv`. -/
theorem partialDeriv_sub {n : ℕ} {j : Fin n} {f g : (Fin n → 𝒩) → 𝒩}
    {x₀ : Fin n → 𝒩} (hf : IsPartialDiffAt j f x₀) (hg : IsPartialDiffAt j g x₀) :
    partialDeriv j (fun x ↦ f x - g x) x₀ = partialDeriv j f x₀ - partialDeriv j g x₀ :=
  (hf.hasPartialDerivAt.sub hg.hasPartialDerivAt).partialDeriv_eq

/-- Scalar multiple rule for `partialDeriv`. -/
theorem partialDeriv_smul {n : ℕ} (j : Fin n) (c : 𝒩) (f : (Fin n → 𝒩) → 𝒩)
    (x₀ : Fin n → 𝒩) :
    partialDeriv j (fun x ↦ c * f x) x₀ = c * partialDeriv j f x₀ := by
  classical
  by_cases hc : c = 0
  · subst hc
    simpa using partialDeriv_const j 0 x₀
  · by_cases hf : IsPartialDiffAt j f x₀
    · exact (hf.hasPartialDerivAt.smul c).partialDeriv_eq
    · have hcf : ¬ IsPartialDiffAt j (fun x ↦ c * f x) x₀ := by
        rintro ⟨d, hd⟩
        apply hf
        refine ⟨c⁻¹ * d, ?_⟩
        simpa [← mul_assoc, inv_mul_cancel₀ hc] using hd.smul c⁻¹
      simp only [partialDeriv_def, hf, hcf, ↓reduceDIte, mul_zero]

/-- Product rule for `partialDeriv`. -/
theorem partialDeriv_mul {n : ℕ} {j : Fin n} {f g : (Fin n → 𝒩) → 𝒩}
    {x₀ : Fin n → 𝒩} (hf : IsPartialDiffAt j f x₀) (hg : IsPartialDiffAt j g x₀) :
    partialDeriv j (fun x ↦ f x * g x) x₀ =
      partialDeriv j f x₀ * g x₀ + f x₀ * partialDeriv j g x₀ :=
  (hf.hasPartialDerivAt.mul hg.hasPartialDerivAt).partialDeriv_eq

/-- Finite sum rule for `partialDeriv`. -/
theorem partialDeriv_sum {n : ℕ} {ι : Type*} {s : Finset ι} {j : Fin n}
    {f : ι → (Fin n → 𝒩) → 𝒩} {x₀ : Fin n → 𝒩}
    (hf : ∀ k ∈ s, IsPartialDiffAt j (f k) x₀) :
    partialDeriv j (fun x ↦ ∑ k ∈ s, f k x) x₀ = ∑ k ∈ s, partialDeriv j (f k) x₀ :=
  (HasPartialDerivAt.sum fun k hk ↦ (hf k hk).hasPartialDerivAt).partialDeriv_eq

/-- A scalar Fréchet derivative induces all first-order partial derivatives. -/
theorem HasScalarFrechetDerivAt.hasPartialDerivAt {n : ℕ} {f : (Fin n → 𝒩) → 𝒩}
    {L : (Fin n → 𝒩) →ₗ[𝒩] 𝒩} {x₀ : Fin n → 𝒩}
    (hf : HasScalarFrechetDerivAt f L x₀) (j : Fin n) :
    HasPartialDerivAt j f (L (Pi.single j 1)) x₀ := by
  intro ε hε
  rcases hf ε hε with ⟨δ, hδ, hb⟩
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hsub : Function.update x₀ j (x₀ j + t) - x₀ = t • Pi.single j 1 :=
    update_add_sub_self x₀ j t
  have hnorm : maxNorm (Function.update x₀ j (x₀ j + t) - x₀) = |t| := by
    rw [hsub, maxNorm_smul, maxNorm_piSingle, abs_one, mul_one]
  have hL : L (Function.update x₀ j (x₀ j + t) - x₀) = L (Pi.single j 1) * t := by
    rw [hsub, map_smul, smul_eq_mul, mul_comm]
  have hb' := hb (Function.update x₀ j (x₀ j + t)) (hnorm.trans_lt ht)
  rwa [hL, hnorm] at hb'

/-- Uniqueness of scalar Fréchet derivatives. -/
theorem HasScalarFrechetDerivAt.unique {n : ℕ} {f : (Fin n → 𝒩) → 𝒩}
    {L₁ L₂ : (Fin n → 𝒩) →ₗ[𝒩] 𝒩} {x₀ : Fin n → 𝒩}
    (h₁ : HasScalarFrechetDerivAt f L₁ x₀) (h₂ : HasScalarFrechetDerivAt f L₂ x₀) :
    L₁ = L₂ := by
  apply LinearMap.ext
  intro v
  conv_lhs => rw [pi_eq_sum_single v, map_sum]
  conv_rhs => rw [pi_eq_sum_single v, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul, (h₁.hasPartialDerivAt j).unique (h₂.hasPartialDerivAt j)]

/-- Evaluation of `scalarFrechetDeriv` from a `HasScalarFrechetDerivAt` witness. -/
theorem HasScalarFrechetDerivAt.scalarFrechetDeriv_eq {n : ℕ} {f : (Fin n → 𝒩) → 𝒩}
    {L : (Fin n → 𝒩) →ₗ[𝒩] 𝒩} {x₀ : Fin n → 𝒩} (h : HasScalarFrechetDerivAt f L x₀) :
    scalarFrechetDeriv f x₀ = L :=
  h.isScalarFrechetDiffAt.hasScalarFrechetDerivAt.unique h

/-- Scalar Fréchet differentiability implies partial differentiability along every coordinate. -/
theorem IsScalarFrechetDiffAt.isPartialDiffAt {n : ℕ} {f : (Fin n → 𝒩) → 𝒩}
    {x₀ : Fin n → 𝒩} (hf : IsScalarFrechetDiffAt f x₀) (j : Fin n) :
    IsPartialDiffAt j f x₀ :=
  (hf.hasScalarFrechetDerivAt.hasPartialDerivAt j).isPartialDiffAt

/-- Evaluation of `scalarFrechetDeriv` as inner product with `gradVec`. -/
theorem IsScalarFrechetDiffAt.apply_eq_sum_gradVec {n : ℕ} {f : (Fin n → 𝒩) → 𝒩}
    {x₀ : Fin n → 𝒩} (hf : IsScalarFrechetDiffAt f x₀) (v : Fin n → 𝒩) :
    scalarFrechetDeriv f x₀ v = ∑ j : Fin n, gradVec f x₀ j * v j := by
  conv_lhs => rw [pi_eq_sum_single v, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, gradVec_apply,
    (hf.hasScalarFrechetDerivAt.hasPartialDerivAt j).partialDeriv_eq, mul_comm]

/-- Coordinatewise characterization of `HasFrechetDerivAt`. -/
theorem hasFrechetDerivAt_iff_forall_coord {n m : ℕ} {g : (Fin n → 𝒩) → (Fin m → 𝒩)}
    {L : (Fin n → 𝒩) →ₗ[𝒩] (Fin m → 𝒩)} {x₀ : Fin n → 𝒩} :
    HasFrechetDerivAt g L x₀ ↔
      ∀ i : Fin m, HasScalarFrechetDerivAt (fun x ↦ g x i) ((LinearMap.proj i).comp L) x₀ := by
  constructor
  · intro hg i ε hε
    rcases hg ε hε with ⟨δ, hδ, hb⟩
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    exact (abs_apply_le_maxNorm (g x - g x₀ - L (x - x₀)) i).trans (hb x hx)
  · intro hc ε hε
    choose δᵢ hδᵢ hbᵢ using fun i ↦ hc i ε hε
    let δ : 𝒩 := (Finset.univ : Finset (Fin m)).fold min 1 δᵢ
    have hδ : 0 < δ := by
      rw [Finset.lt_fold_min]
      exact ⟨zero_lt_one, fun i _ ↦ hδᵢ i⟩
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    rw [maxNorm_le_iff (mul_nonneg hε.le (maxNorm_nonneg (x - x₀)))]
    intro i
    have hle : δ ≤ δᵢ i := by
      rw [Finset.fold_min_le]
      exact Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩
    exact hbᵢ i x (hx.trans_le hle)

/-- A vector Fréchet derivative induces all coordinate partial derivatives. -/
theorem HasFrechetDerivAt.hasPartialDerivAt {n m : ℕ} {g : (Fin n → 𝒩) → (Fin m → 𝒩)}
    {L : (Fin n → 𝒩) →ₗ[𝒩] (Fin m → 𝒩)} {x₀ : Fin n → 𝒩}
    (hg : HasFrechetDerivAt g L x₀) (i : Fin m) (j : Fin n) :
    HasPartialDerivAt j (fun x ↦ g x i) (L (Pi.single j 1) i) x₀ :=
  (hasFrechetDerivAt_iff_forall_coord.mp hg i).hasPartialDerivAt j

/-- Uniqueness of vector-valued Fréchet derivatives. -/
theorem HasFrechetDerivAt.unique {n m : ℕ} {g : (Fin n → 𝒩) → (Fin m → 𝒩)}
    {L₁ L₂ : (Fin n → 𝒩) →ₗ[𝒩] (Fin m → 𝒩)} {x₀ : Fin n → 𝒩}
    (h₁ : HasFrechetDerivAt g L₁ x₀) (h₂ : HasFrechetDerivAt g L₂ x₀) :
    L₁ = L₂ := by
  apply LinearMap.ext
  intro v
  ext i
  have hi := (hasFrechetDerivAt_iff_forall_coord.mp h₁ i).unique
    (hasFrechetDerivAt_iff_forall_coord.mp h₂ i)
  exact LinearMap.congr_fun hi v

/-- Evaluation of `frechetDeriv` from a `HasFrechetDerivAt` witness. -/
theorem HasFrechetDerivAt.frechetDeriv_eq {n m : ℕ} {g : (Fin n → 𝒩) → (Fin m → 𝒩)}
    {L : (Fin n → 𝒩) →ₗ[𝒩] (Fin m → 𝒩)} {x₀ : Fin n → 𝒩} (h : HasFrechetDerivAt g L x₀) :
    frechetDeriv g x₀ = L :=
  h.isFrechetDiffAt.hasFrechetDerivAt.unique h

/-- Coordinatewise characterization of `IsFrechetDiffAt`. -/
theorem isFrechetDiffAt_iff_forall_coord {n m : ℕ} {g : (Fin n → 𝒩) → (Fin m → 𝒩)}
    {x₀ : Fin n → 𝒩} :
    IsFrechetDiffAt g x₀ ↔ ∀ i : Fin m, IsScalarFrechetDiffAt (fun x ↦ g x i) x₀ := by
  constructor
  · rintro ⟨L, hL⟩ i
    exact ⟨(LinearMap.proj i).comp L, hasFrechetDerivAt_iff_forall_coord.mp hL i⟩
  · intro hc
    refine ⟨LinearMap.pi fun i ↦ scalarFrechetDeriv (fun x ↦ g x i) x₀, ?_⟩
    rw [hasFrechetDerivAt_iff_forall_coord]
    intro i
    exact (hc i).hasScalarFrechetDerivAt

/-- Explicit `maxNorm` operator bound for any linear map `(Fin n → 𝒩) →ₗ[𝒩] (Fin m → 𝒩)`. -/
theorem maxNorm_linearMap_le {n m : ℕ} (L : (Fin n → 𝒩) →ₗ[𝒩] (Fin m → 𝒩))
    (v : Fin n → 𝒩) :
    maxNorm (L v) ≤ (∑ i : Fin m, ∑ j : Fin n, |L (Pi.single j 1) i|) * maxNorm v := by
  let M : Matrix (Fin m) (Fin n) 𝒩 := Matrix.of fun i j ↦ L (Pi.single j 1) i
  have hLv : L v = M.mulVec v := by
    ext i
    conv_lhs => rw [pi_eq_sum_single v, map_sum]
    rw [Finset.sum_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl
  rw [hLv]
  exact maxNorm_mulVec_le M v

/-- Chain rule for vector-valued Fréchet derivatives. -/
theorem HasFrechetDerivAt.comp {n m p : ℕ} {f : (Fin n → 𝒩) → (Fin m → 𝒩)}
    {g : (Fin m → 𝒩) → (Fin p → 𝒩)}
    {Lf : (Fin n → 𝒩) →ₗ[𝒩] (Fin m → 𝒩)} {Lg : (Fin m → 𝒩) →ₗ[𝒩] (Fin p → 𝒩)}
    {x₀ : Fin n → 𝒩}
    (hf : HasFrechetDerivAt f Lf x₀) (hg : HasFrechetDerivAt g Lg (f x₀)) :
    HasFrechetDerivAt (g ∘ f) (Lg.comp Lf) x₀ := by
  intro ε hε
  let Cf : 𝒩 := ∑ i : Fin m, ∑ j : Fin n, |Lf (Pi.single j 1) i|
  let Cg : 𝒩 := ∑ k : Fin p, ∑ i : Fin m, |Lg (Pi.single i 1) k|
  have hCf_nonneg : 0 ≤ Cf :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hCg_nonneg : 0 ≤ Cg :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hCf1 : 0 < 1 + Cf := by linarith
  have hCg1 : 0 < 1 + Cg := by linarith
  rcases hf (1 : 𝒩) zero_lt_one with ⟨δ₀, hδ₀, hb₀⟩
  rcases hg (ε / (2 * (1 + Cf))) (div_pos hε (by positivity)) with ⟨δg, hδg, hbg⟩
  rcases hf (ε / (2 * (1 + Cg))) (div_pos hε (by positivity)) with ⟨δf, hδf, hbf⟩
  let δ : 𝒩 := min (min δ₀ (δg / (1 + Cf))) δf
  have hδ : 0 < δ := lt_min (lt_min hδ₀ (div_pos hδg hCf1)) hδf
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have hx₀ : maxNorm (x - x₀) < δ₀ :=
    hx.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hxg : maxNorm (x - x₀) < δg / (1 + Cf) :=
    hx.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hxf : maxNorm (x - x₀) < δf := hx.trans_le (min_le_right _ _)
  have hf_lip : maxNorm (f x - f x₀) ≤ (1 + Cf) * maxNorm (x - x₀) := by
    have hsplit : f x - f x₀ = (f x - f x₀ - Lf (x - x₀)) + Lf (x - x₀) := by abel
    have h1 : maxNorm (f x - f x₀) ≤
        maxNorm (f x - f x₀ - Lf (x - x₀)) + maxNorm (Lf (x - x₀)) := by
      conv_lhs => rw [hsplit]
      exact maxNorm_add_le _ _
    calc
      maxNorm (f x - f x₀) ≤ maxNorm (f x - f x₀ - Lf (x - x₀)) + maxNorm (Lf (x - x₀)) := h1
      _ ≤ 1 * maxNorm (x - x₀) + Cf * maxNorm (x - x₀) :=
        add_le_add (hb₀ x hx₀) (maxNorm_linearMap_le Lf (x - x₀))
      _ = (1 + Cf) * maxNorm (x - x₀) := by ring
  have hfx_lt : maxNorm (f x - f x₀) < δg := by
    calc
      maxNorm (f x - f x₀) ≤ (1 + Cf) * maxNorm (x - x₀) := hf_lip
      _ < (1 + Cf) * (δg / (1 + Cf)) := mul_lt_mul_of_pos_left hxg hCf1
      _ = δg := mul_div_cancel₀ δg hCf1.ne'
  have hdecomp : (g ∘ f) x - (g ∘ f) x₀ - (Lg.comp Lf) (x - x₀) =
      (g (f x) - g (f x₀) - Lg (f x - f x₀)) +
        Lg (f x - f x₀ - Lf (x - x₀)) := by
    simp only [Function.comp_apply, LinearMap.comp_apply, map_sub]
    abel
  have h₁ : maxNorm (g (f x) - g (f x₀) - Lg (f x - f x₀)) ≤ ε / 2 * maxNorm (x - x₀) := by
    calc
      maxNorm (g (f x) - g (f x₀) - Lg (f x - f x₀))
        ≤ ε / (2 * (1 + Cf)) * maxNorm (f x - f x₀) := hbg (f x) hfx_lt
      _ ≤ ε / (2 * (1 + Cf)) * ((1 + Cf) * maxNorm (x - x₀)) :=
        mul_le_mul_of_nonneg_left hf_lip (div_nonneg hε.le (by positivity))
      _ = ε / 2 * maxNorm (x - x₀) := by field_simp [hCf1.ne']
  have h₂ : maxNorm (Lg (f x - f x₀ - Lf (x - x₀))) ≤ ε / 2 * maxNorm (x - x₀) := by
    have hCg_le : Cg ≤ 1 + Cg := le_add_of_nonneg_left zero_le_one
    calc
      maxNorm (Lg (f x - f x₀ - Lf (x - x₀)))
        ≤ Cg * maxNorm (f x - f x₀ - Lf (x - x₀)) :=
          maxNorm_linearMap_le Lg _
      _ ≤ (1 + Cg) * (ε / (2 * (1 + Cg)) * maxNorm (x - x₀)) :=
        mul_le_mul hCg_le (hbf x hxf) (maxNorm_nonneg _) hCg1.le
      _ = ε / 2 * maxNorm (x - x₀) := by field_simp [hCg1.ne']
  rw [hdecomp]
  calc
    maxNorm ((g (f x) - g (f x₀) - Lg (f x - f x₀)) + Lg (f x - f x₀ - Lf (x - x₀)))
      ≤ maxNorm (g (f x) - g (f x₀) - Lg (f x - f x₀)) +
          maxNorm (Lg (f x - f x₀ - Lf (x - x₀))) := maxNorm_add_le _ _
    _ ≤ ε / 2 * maxNorm (x - x₀) + ε / 2 * maxNorm (x - x₀) := add_le_add h₁ h₂
    _ = ε * maxNorm (x - x₀) := by ring

/-- Chain rule for `IsFrechetDiffAt`. -/
theorem IsFrechetDiffAt.comp {n m p : ℕ} {f : (Fin n → 𝒩) → (Fin m → 𝒩)}
    {g : (Fin m → 𝒩) → (Fin p → 𝒩)} {x₀ : Fin n → 𝒩}
    (hf : IsFrechetDiffAt f x₀) (hg : IsFrechetDiffAt g (f x₀)) :
    IsFrechetDiffAt (g ∘ f) x₀ :=
  (hf.hasFrechetDerivAt.comp hg.hasFrechetDerivAt).isFrechetDiffAt

/-- Chain rule formula for `frechetDeriv`. -/
theorem frechetDeriv_comp {n m p : ℕ} {f : (Fin n → 𝒩) → (Fin m → 𝒩)}
    {g : (Fin m → 𝒩) → (Fin p → 𝒩)} {x₀ : Fin n → 𝒩}
    (hf : IsFrechetDiffAt f x₀) (hg : IsFrechetDiffAt g (f x₀)) :
    frechetDeriv (g ∘ f) x₀ = (frechetDeriv g (f x₀)).comp (frechetDeriv f x₀) :=
  (hf.hasFrechetDerivAt.comp hg.hasFrechetDerivAt).frechetDeriv_eq

/-- Action of `frechetDeriv g x₀` equals multiplication by `jacobianMatrix g x₀`. -/
theorem IsFrechetDiffAt.frechetDeriv_apply_eq_mulVec {n m : ℕ}
    {g : (Fin n → 𝒩) → (Fin m → 𝒩)} {x₀ : Fin n → 𝒩}
    (hg : IsFrechetDiffAt g x₀) (v : Fin n → 𝒩) :
    frechetDeriv g x₀ v = (jacobianMatrix g x₀).mulVec v := by
  ext i
  conv_lhs => rw [pi_eq_sum_single v, map_sum]
  rw [Finset.sum_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, jacobianMatrix_apply,
    (hg.hasFrechetDerivAt.hasPartialDerivAt i j).partialDeriv_eq, mul_comm]

/-- Chain rule for Jacobian matrices of Fréchet differentiable maps. -/
theorem jacobianMatrix_comp {n m p : ℕ} {f : (Fin n → 𝒩) → (Fin m → 𝒩)}
    {g : (Fin m → 𝒩) → (Fin p → 𝒩)} {x₀ : Fin n → 𝒩}
    (hf : IsFrechetDiffAt f x₀) (hg : IsFrechetDiffAt g (f x₀)) :
    jacobianMatrix (g ∘ f) x₀ = jacobianMatrix g (f x₀) * jacobianMatrix f x₀ := by
  have hgf : IsFrechetDiffAt (g ∘ f) x₀ := hf.comp hg
  ext k j
  have hcol : ∀ {q : ℕ} (M : Matrix (Fin q) (Fin n) 𝒩) (r : Fin q),
      M.mulVec (Pi.single j 1) r = M r j := by
    intro q M r
    rw [Matrix.mulVec, dotProduct]
    have hsum : (∑ x : Fin n, M r x * (Pi.single j (1 : 𝒩) : Fin n → 𝒩) x) =
        ∑ x : Fin n, if x = j then M r x else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hxj : x = j
      · subst hxj; simp
      · simp [hxj]
    rw [hsum, Finset.sum_ite_eq']
    simp
  have h₁ : frechetDeriv (g ∘ f) x₀ (Pi.single j 1) k = jacobianMatrix (g ∘ f) x₀ k j := by
    rw [hgf.frechetDeriv_apply_eq_mulVec, hcol]
  rw [← h₁, frechetDeriv_comp hf hg, LinearMap.comp_apply,
    hg.frechetDeriv_apply_eq_mulVec, hf.frechetDeriv_apply_eq_mulVec,
    Matrix.mulVec_mulVec, hcol]

omit [IsStrictOrderedRing 𝒩] in
/-- Norm of `joinCoords` is the maximum of the norms of its two components. -/
theorem maxNorm_joinCoords {n m : ℕ} (hmn : m ≤ n) (u : Fin (n - m) → 𝒩) (v : Fin m → 𝒩) :
    maxNorm (joinCoords hmn u v) = max (maxNorm u) (maxNorm v) := by
  apply le_antisymm
  · rw [maxNorm_le_iff (le_max_of_le_left (maxNorm_nonneg u))]
    intro i
    by_cases hi : i.1 < n - m
    · simp only [joinCoords_def, hi, ↓reduceDIte]
      exact (abs_apply_le_maxNorm u ⟨i.1, hi⟩).trans (le_max_left _ _)
    · simp only [joinCoords_def, hi, ↓reduceDIte]
      exact (abs_apply_le_maxNorm v ⟨i.1 - (n - m), by omega⟩).trans (le_max_right _ _)
  · refine max_le ?_ ?_
    · rw [maxNorm_le_iff (maxNorm_nonneg _)]
      intro i
      simpa [joinCoords_def, i.2] using abs_apply_le_maxNorm (joinCoords hmn u v) ⟨i.1, by omega⟩
    · rw [maxNorm_le_iff (maxNorm_nonneg _)]
      intro j
      have hnot : ¬ (n - m + j.1 < n - m) := by omega
      simpa [joinCoords_def, hnot] using
        abs_apply_le_maxNorm (joinCoords hmn u v) ⟨n - m + j.1, by omega⟩

omit [IsStrictOrderedRing 𝒩] in
/-- Norm of `truncCoords` is bounded by `maxNorm`. -/
theorem maxNorm_truncCoords_le {n m : ℕ} (t : Fin n → 𝒩) :
    maxNorm (truncCoords (m := m) t) ≤ maxNorm t := by
  rw [maxNorm_le_iff (maxNorm_nonneg t)]
  intro i
  exact abs_apply_le_maxNorm t ⟨i.1, by omega⟩

omit [IsStrictOrderedRing 𝒩] in
/-- Norm of `tailCoords` is bounded by `maxNorm`. -/
theorem maxNorm_tailCoords_le {n m : ℕ} (hmn : m ≤ n) (t : Fin n → 𝒩) :
    maxNorm (tailCoords hmn t) ≤ maxNorm t := by
  rw [maxNorm_le_iff (maxNorm_nonneg t)]
  intro j
  exact abs_apply_le_maxNorm t ⟨n - m + j.1, by omega⟩

/-- Fréchet differentiability of the auxiliary map `t ↦ (t̂, Φ(t))`. -/
theorem IsFrechetDiffAt.joinCoords_truncCoords {n m : ℕ} (hmn : m ≤ n)
    {Φ : (Fin n → 𝒩) → (Fin m → 𝒩)} {t : Fin n → 𝒩} (hΦ : IsFrechetDiffAt Φ t) :
    IsFrechetDiffAt (fun x ↦ joinCoords hmn (truncCoords (m := m) x) (Φ x)) t := by
  let L : (Fin n → 𝒩) →ₗ[𝒩] (Fin n → 𝒩) :=
    (joinLinearMap hmn).comp ((truncLinearMap n m).prod (frechetDeriv Φ t))
  refine ⟨L, fun ε hε ↦ ?_⟩
  rcases hΦ.hasFrechetDerivAt ε hε with ⟨δ, hδ, hb⟩
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have hdiff : joinCoords hmn (truncCoords (m := m) x) (Φ x) -
      joinCoords hmn (truncCoords (m := m) t) (Φ t) - L (x - t) =
      joinCoords hmn 0 (Φ x - Φ t - frechetDeriv Φ t (x - t)) := by
    ext i
    by_cases hi : i.1 < n - m
    · simp only [Pi.sub_apply, L, LinearMap.comp_apply, LinearMap.prod_apply,
        joinLinearMap_apply, joinCoords_def, hi, ↓reduceDIte,
        truncCoords_apply, Pi.zero_apply]
      change (x ⟨i.1, by omega⟩ - t ⟨i.1, by omega⟩) -
        (x ⟨i.1, by omega⟩ - t ⟨i.1, by omega⟩) = 0
      ring
    · simp only [Pi.sub_apply, L, LinearMap.comp_apply, LinearMap.prod_apply,
        joinLinearMap_apply, joinCoords_def, hi, ↓reduceDIte]
      rfl
  rw [hdiff, maxNorm_joinCoords, maxNorm_zero, max_eq_right (maxNorm_nonneg _)]
  exact hb x hx

/-- Block-triangular determinant identity `JG(t) = J̃Φ(t)` for `G(t) = (t̂, Φ(t))`. -/
theorem jacobianDet_joinCoords_truncCoords {n m : ℕ} (hmn : m ≤ n)
    (Φ : (Fin n → 𝒩) → (Fin m → 𝒩)) (t : Fin n → 𝒩) :
    jacobianDet (fun x ↦ joinCoords hmn (truncCoords (m := m) x) (Φ x)) t =
      tailJacobianDet hmn Φ t := by
  let G : (Fin n → 𝒩) → (Fin n → 𝒩) :=
    fun x ↦ joinCoords hmn (truncCoords (m := m) x) (Φ x)
  let B : Matrix (Fin m) (Fin (n - m)) 𝒩 :=
    Matrix.of fun i j ↦ partialDeriv ⟨j.1, by omega⟩ (fun x ↦ Φ x i) t
  have hblock : Matrix.reindex (splitFinEquiv hmn).symm (splitFinEquiv hmn).symm
      (jacobianMatrix G t) =
      Matrix.fromBlocks (1 : Matrix (Fin (n - m)) (Fin (n - m)) 𝒩) 0
        B (tailJacobianMatrix hmn Φ t) := by
    ext r c
    cases r with
    | inl i =>
      have hGi : (fun x ↦ G x (splitFinEquiv hmn (Sum.inl i))) =
          fun x ↦ x ⟨i.1, by omega⟩ := by
        ext x
        simp [G, splitFinEquiv, joinCoords_def, i.2]
      cases c with
      | inl i' =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          jacobianMatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
        rw [hGi, partialDeriv_coord]
        by_cases hii : i = i'
        · subst hii
          simp [splitFinEquiv]
        · have hne : (⟨i.1, by omega⟩ : Fin n) ≠ splitFinEquiv hmn (Sum.inl i') := by
            intro h
            apply hii
            exact Fin.ext (by simpa [splitFinEquiv] using congr_arg Fin.val h)
          simp [hii, hne]
      | inr j' =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          jacobianMatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        rw [hGi, partialDeriv_coord]
        have hne : (⟨i.1, by omega⟩ : Fin n) ≠ splitFinEquiv hmn (Sum.inr j') := by
          intro h
          have hv := congr_arg Fin.val h
          dsimp [splitFinEquiv] at hv
          omega
        simp [hne]
    | inr i =>
      have hnot : ¬ (n - m + i.1 < n - m) := by omega
      have hGi : (fun x ↦ G x (splitFinEquiv hmn (Sum.inr i))) = fun x ↦ Φ x i := by
        ext x
        simp [G, splitFinEquiv, joinCoords_def, hnot]
      cases c with
      | inl j' =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          jacobianMatrix_apply, Matrix.fromBlocks_apply₂₁]
        rw [hGi]
        rfl
      | inr j' =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          jacobianMatrix_apply, Matrix.fromBlocks_apply₂₂, tailJacobianMatrix_apply]
        rw [hGi]
        rfl
  rw [jacobianDet_def, tailJacobianDet_def,
    ← Matrix.det_reindex_self (splitFinEquiv hmn).symm (jacobianMatrix G t),
    hblock, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

/-- Combined Fréchet differentiability and block-triangular Jacobian determinant identity for
`G(t) = (t̂, Φ(t))`. -/
theorem IsFrechetDiffAt.joinCoords_truncCoords_and_jacobianDet {n m : ℕ} (hmn : m ≤ n)
    {Φ : (Fin n → 𝒩) → (Fin m → 𝒩)} {t : Fin n → 𝒩} (hΦ : IsFrechetDiffAt Φ t) :
    IsFrechetDiffAt (fun x ↦ joinCoords hmn (truncCoords (m := m) x) (Φ x)) t ∧
      jacobianDet (fun x ↦ joinCoords hmn (truncCoords (m := m) x) (Φ x)) t =
        tailJacobianDet hmn Φ t :=
  ⟨hΦ.joinCoords_truncCoords hmn, jacobianDet_joinCoords_truncCoords hmn Φ t⟩

end DerivativesOrdered

section DerivativesTopology

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]
  [TopologicalSpace 𝒩] [OrderTopology 𝒩]

/-- Local congruence of `HasPartialDerivAt` on an open set. -/
theorem HasPartialDerivAt.congr_of_isOpen {n : ℕ} {j : Fin n}
    {f₁ f₂ : (Fin n → 𝒩) → 𝒩} {d : 𝒩} {x₀ : Fin n → 𝒩} {Ω : Set (Fin n → 𝒩)}
    (hf : HasPartialDerivAt j f₁ d x₀) (hΩ : IsOpen Ω) (hx₀ : x₀ ∈ Ω)
    (hfg : ∀ x ∈ Ω, f₁ x = f₂ x) :
    HasPartialDerivAt j f₂ d x₀ := by
  rcases mem_nhds_pi_iff_exists_maxBall.mp (hΩ.mem_nhds hx₀) with ⟨δ₀, hδ₀, hball⟩
  intro ε hε
  rcases hf ε hε with ⟨δ₁, hδ₁, hb₁⟩
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun t ht ↦ ?_⟩
  have hmem : Function.update x₀ j (x₀ j + t) ∈ Ω := by
    apply hball
    rw [mem_maxBall_iff, update_add_sub_self, maxNorm_smul, maxNorm_piSingle, abs_one, mul_one]
    exact ht.trans_le (min_le_left _ _)
  rw [← hfg _ hmem, ← hfg x₀ hx₀]
  exact hb₁ t (ht.trans_le (min_le_right _ _))

/-- Local congruence of `IsPartialDiffAt` on an open set. -/
theorem isPartialDiffAt_congr_of_isOpen {n : ℕ} {j : Fin n}
    {f₁ f₂ : (Fin n → 𝒩) → 𝒩} {x₀ : Fin n → 𝒩} {Ω : Set (Fin n → 𝒩)}
    (hΩ : IsOpen Ω) (hx₀ : x₀ ∈ Ω) (hfg : ∀ x ∈ Ω, f₁ x = f₂ x) :
    IsPartialDiffAt j f₁ x₀ ↔ IsPartialDiffAt j f₂ x₀ :=
  ⟨fun ⟨d, hd⟩ ↦ ⟨d, hd.congr_of_isOpen hΩ hx₀ hfg⟩,
   fun ⟨d, hd⟩ ↦ ⟨d, hd.congr_of_isOpen hΩ hx₀ fun x hx ↦ (hfg x hx).symm⟩⟩

/-- Local congruence of `partialDeriv` on an open set. -/
theorem partialDeriv_congr_of_isOpen {n : ℕ} {j : Fin n}
    {f₁ f₂ : (Fin n → 𝒩) → 𝒩} {x₀ : Fin n → 𝒩} {Ω : Set (Fin n → 𝒩)}
    (hΩ : IsOpen Ω) (hx₀ : x₀ ∈ Ω) (hfg : ∀ x ∈ Ω, f₁ x = f₂ x) :
    partialDeriv j f₁ x₀ = partialDeriv j f₂ x₀ := by
  classical
  by_cases hf₁ : IsPartialDiffAt j f₁ x₀
  · exact ((hf₁.hasPartialDerivAt.congr_of_isOpen hΩ hx₀ hfg).partialDeriv_eq).symm
  · have hf₂ : ¬ IsPartialDiffAt j f₂ x₀ :=
      mt (isPartialDiffAt_congr_of_isOpen hΩ hx₀ hfg).mpr hf₁
    simp only [partialDeriv_def, hf₁, hf₂, ↓reduceDIte]

/-- Local congruence of `HasScalarFrechetDerivAt` on an open set. -/
theorem HasScalarFrechetDerivAt.congr_of_isOpen {n : ℕ}
    {f₁ f₂ : (Fin n → 𝒩) → 𝒩} {L : (Fin n → 𝒩) →ₗ[𝒩] 𝒩}
    {x₀ : Fin n → 𝒩} {Ω : Set (Fin n → 𝒩)}
    (hf : HasScalarFrechetDerivAt f₁ L x₀) (hΩ : IsOpen Ω) (hx₀ : x₀ ∈ Ω)
    (hfg : ∀ x ∈ Ω, f₁ x = f₂ x) :
    HasScalarFrechetDerivAt f₂ L x₀ := by
  rcases mem_nhds_pi_iff_exists_maxBall.mp (hΩ.mem_nhds hx₀) with ⟨δ₀, hδ₀, hball⟩
  intro ε hε
  rcases hf ε hε with ⟨δ₁, hδ₁, hb₁⟩
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun x hx ↦ ?_⟩
  have hxΩ : x ∈ Ω := hball (hx.trans_le (min_le_left _ _))
  rw [← hfg x hxΩ, ← hfg x₀ hx₀]
  exact hb₁ x (hx.trans_le (min_le_right _ _))

/-- Local congruence of `IsScalarFrechetDiffAt` on an open set. -/
theorem isScalarFrechetDiffAt_congr_of_isOpen {n : ℕ}
    {f₁ f₂ : (Fin n → 𝒩) → 𝒩} {x₀ : Fin n → 𝒩} {Ω : Set (Fin n → 𝒩)}
    (hΩ : IsOpen Ω) (hx₀ : x₀ ∈ Ω) (hfg : ∀ x ∈ Ω, f₁ x = f₂ x) :
    IsScalarFrechetDiffAt f₁ x₀ ↔ IsScalarFrechetDiffAt f₂ x₀ :=
  ⟨fun ⟨L, hL⟩ ↦ ⟨L, hL.congr_of_isOpen hΩ hx₀ hfg⟩,
   fun ⟨L, hL⟩ ↦ ⟨L, hL.congr_of_isOpen hΩ hx₀ fun x hx ↦ (hfg x hx).symm⟩⟩

/-- Fréchet differentiability at `x₀` implies continuity at `x₀`. -/
theorem HasFrechetDerivAt.continuousAt {n m : ℕ} {g : (Fin n → 𝒩) → (Fin m → 𝒩)}
    {L : (Fin n → 𝒩) →ₗ[𝒩] (Fin m → 𝒩)} {x₀ : Fin n → 𝒩}
    (hg : HasFrechetDerivAt g L x₀) :
    ContinuousAt g x₀ := by
  rw [ContinuousAt, Filter.tendsto_def]
  intro U hU
  rcases mem_nhds_pi_iff_exists_maxBall.mp hU with ⟨r, hr, hrU⟩
  rcases hg (1 : 𝒩) zero_lt_one with ⟨δ₁, hδ₁, hb₁⟩
  let C : 𝒩 := ∑ i : Fin m, ∑ j : Fin n, |L (Pi.single j 1) i|
  have hC_nonneg : 0 ≤ C :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hC1 : 0 < 1 + C := by linarith
  refine mem_nhds_pi_iff_exists_maxBall.mpr
    ⟨min δ₁ (r / (1 + C)), lt_min hδ₁ (div_pos hr hC1), fun x hx ↦ hrU ?_⟩
  rw [mem_maxBall_iff] at hx ⊢
  have hx₁ : maxNorm (x - x₀) < δ₁ := hx.trans_le (min_le_left _ _)
  have hxr : maxNorm (x - x₀) < r / (1 + C) := hx.trans_le (min_le_right _ _)
  have hsplit : g x - g x₀ = (g x - g x₀ - L (x - x₀)) + L (x - x₀) := by abel
  have h1 : maxNorm (g x - g x₀) ≤
      maxNorm (g x - g x₀ - L (x - x₀)) + maxNorm (L (x - x₀)) := by
    conv_lhs => rw [hsplit]
    exact maxNorm_add_le _ _
  calc
    maxNorm (g x - g x₀) ≤ maxNorm (g x - g x₀ - L (x - x₀)) + maxNorm (L (x - x₀)) := h1
    _ ≤ 1 * maxNorm (x - x₀) + C * maxNorm (x - x₀) :=
      add_le_add (hb₁ x hx₁) (maxNorm_linearMap_le L (x - x₀))
    _ = (1 + C) * maxNorm (x - x₀) := by ring
    _ < (1 + C) * (r / (1 + C)) := mul_lt_mul_of_pos_left hxr hC1
    _ = r := mul_div_cancel₀ r hC1.ne'

/-- `IsFrechetDiffAt` implies continuity at `x₀`. -/
theorem IsFrechetDiffAt.continuousAt {n m : ℕ} {g : (Fin n → 𝒩) → (Fin m → 𝒩)}
    {x₀ : Fin n → 𝒩} (hg : IsFrechetDiffAt g x₀) :
    ContinuousAt g x₀ :=
  hg.hasFrechetDerivAt.continuousAt

/-- Scalar Fréchet differentiability at `x₀` implies continuity at `x₀`. -/
theorem HasScalarFrechetDerivAt.continuousAt {n : ℕ} {f : (Fin n → 𝒩) → 𝒩}
    {L : (Fin n → 𝒩) →ₗ[𝒩] 𝒩} {x₀ : Fin n → 𝒩}
    (hf : HasScalarFrechetDerivAt f L x₀) :
    ContinuousAt f x₀ := by
  have h1 : HasFrechetDerivAt (fun x (_ : Fin 1) ↦ f x)
      (LinearMap.pi fun _ : Fin 1 ↦ L) x₀ := by
    rw [hasFrechetDerivAt_iff_forall_coord]
    intro i
    rw [Fin.eq_zero i]
    exact hf
  exact (continuous_apply (0 : Fin 1)).continuousAt.comp h1.continuousAt

/-- `IsScalarFrechetDiffAt` implies continuity at `x₀`. -/
theorem IsScalarFrechetDiffAt.continuousAt {n : ℕ} {f : (Fin n → 𝒩) → 𝒩}
    {x₀ : Fin n → 𝒩} (hf : IsScalarFrechetDiffAt f x₀) :
    ContinuousAt f x₀ :=
  hf.hasScalarFrechetDerivAt.continuousAt

end DerivativesTopology


section IteratedPartialOrdered

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]

omit [IsStrictOrderedRing 𝒩] in
/-- `dirIterDeriv 1` equals `∑ l, gradVec f ξ l * v l`. -/
theorem dirIterDeriv_one {n : ℕ} (f : (Fin n → 𝒩) → 𝒩) (ξ v : Fin n → 𝒩) :
    dirIterDeriv 1 f ξ v = ∑ l : Fin n, gradVec f ξ l * v l := by
  rw [dirIterDeriv_def]
  let e : (Fin 1 → Fin n) ≃ Fin n :=
    { toFun := fun l ↦ l 0
      invFun := fun i _ ↦ i
      left_inv := fun l ↦ funext fun r ↦ by rw [Fin.eq_zero r]
      right_inv := fun _ ↦ rfl }
  refine Fintype.sum_equiv e _ (fun i ↦ gradVec f ξ i * v i) fun l ↦ ?_
  have hl : (fun r : Fin 0 ↦ l r.succ) = (Fin.elim0 : Fin 0 → Fin n) :=
    Subsingleton.elim _ _
  have h1 : iterPartialDeriv l f ξ = gradVec f ξ (l 0) := by
    rw [iterPartialDeriv_succ, hl, iterPartialDeriv_zero, gradVec_apply]
  have h2 : (∏ m : Fin 1, v (l m)) = v (l 0) := Fin.prod_univ_one _
  rw [h1, h2]
  rfl

/-- `HasMvIterDiffOn` is invariant under local equality on an open set. -/
theorem HasMvIterDiffOn.congr_of_isOpen {n k : ℕ} {f₁ f₂ : (Fin n → 𝒩) → 𝒩}
    {Ω : Set (Fin n → 𝒩)} [TopologicalSpace 𝒩] [OrderTopology 𝒩]
    (hf : HasMvIterDiffOn k f₁ Ω) (hΩ : IsOpen Ω)
    (hfg : ∀ x ∈ Ω, f₁ x = f₂ x) :
    HasMvIterDiffOn k f₂ Ω := by
  induction k generalizing f₁ f₂ with
  | zero => exact trivial
  | succ k ih =>
    rw [hasMvIterDiffOn_succ] at hf ⊢
    refine ⟨fun x hx ↦ (isScalarFrechetDiffAt_congr_of_isOpen hΩ hx hfg).mp (hf.1 x hx),
      fun l ↦ ih (hf.2 l) fun x hx ↦ partialDeriv_congr_of_isOpen hΩ hx hfg⟩

/-- Sum rule for `HasMvIterDiffOn` on an open set. -/
theorem HasMvIterDiffOn.add {n k : ℕ} {f g : (Fin n → 𝒩) → 𝒩}
    {Ω : Set (Fin n → 𝒩)} [TopologicalSpace 𝒩] [OrderTopology 𝒩]
    (hΩ : IsOpen Ω) (hf : HasMvIterDiffOn k f Ω) (hg : HasMvIterDiffOn k g Ω) :
    HasMvIterDiffOn k (fun x ↦ f x + g x) Ω := by
  induction k generalizing f g with
  | zero => exact trivial
  | succ k ih =>
    rw [hasMvIterDiffOn_succ] at hf hg ⊢
    refine ⟨fun x hx ↦ ?_, fun l ↦ ?_⟩
    · rcases hf.1 x hx with ⟨Lf, hLf⟩
      rcases hg.1 x hx with ⟨Lg, hLg⟩
      refine ⟨Lf + Lg, fun ε hε ↦ ?_⟩
      rcases hLf (ε / 2) (half_pos hε) with ⟨δ₁, hδ₁, hb₁⟩
      rcases hLg (ε / 2) (half_pos hε) with ⟨δ₂, hδ₂, hb₂⟩
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy ↦ ?_⟩
      have h_id : f y + g y - (f x + g x) - (Lf + Lg) (y - x) =
          (f y - f x - Lf (y - x)) + (g y - g x - Lg (y - x)) := by
        simp only [LinearMap.add_apply]; ring
      rw [h_id]
      calc
        |(f y - f x - Lf (y - x)) + (g y - g x - Lg (y - x))|
          ≤ |f y - f x - Lf (y - x)| + |g y - g x - Lg (y - x)| := abs_add_le _ _
        _ ≤ ε / 2 * maxNorm (y - x) + ε / 2 * maxNorm (y - x) :=
          add_le_add (hb₁ y (hy.trans_le (min_le_left _ _)))
            (hb₂ y (hy.trans_le (min_le_right _ _)))
        _ = ε * maxNorm (y - x) := by ring
    · have hadd : ∀ x ∈ Ω, partialDeriv l (fun y ↦ f y + g y) x =
          partialDeriv l f x + partialDeriv l g x := fun x hx ↦
        partialDeriv_add ((hf.1 x hx).isPartialDiffAt l) ((hg.1 x hx).isPartialDiffAt l)
      exact (ih (hf.2 l) (hg.2 l)).congr_of_isOpen hΩ fun x hx ↦ (hadd x hx).symm

/-- Scalar multiplication rule for `HasMvIterDiffOn` on an open set. -/
theorem HasMvIterDiffOn.smul {n k : ℕ} (c : 𝒩) {f : (Fin n → 𝒩) → 𝒩}
    {Ω : Set (Fin n → 𝒩)} [TopologicalSpace 𝒩] [OrderTopology 𝒩]
    (hΩ : IsOpen Ω) (hf : HasMvIterDiffOn k f Ω) :
    HasMvIterDiffOn k (fun x ↦ c * f x) Ω := by
  induction k generalizing f with
  | zero => exact trivial
  | succ k ih =>
    rw [hasMvIterDiffOn_succ] at hf ⊢
    refine ⟨fun x hx ↦ ?_, fun l ↦ ?_⟩
    · rcases hf.1 x hx with ⟨Lf, hLf⟩
      refine ⟨c • Lf, fun ε hε ↦ ?_⟩
      have hden : 0 < |c| + 1 := by positivity
      rcases hLf (ε / (|c| + 1)) (div_pos hε hden) with ⟨δ, hδ, hb⟩
      refine ⟨δ, hδ, fun y hy ↦ ?_⟩
      have h_id : c * f y - c * f x - (c • Lf) (y - x) = c * (f y - f x - Lf (y - x)) := by
        simp only [LinearMap.smul_apply, smul_eq_mul]; ring
      rw [h_id, abs_mul]
      calc
        |c| * |f y - f x - Lf (y - x)|
          ≤ (|c| + 1) * (ε / (|c| + 1) * maxNorm (y - x)) :=
            mul_le_mul (le_add_of_nonneg_right zero_le_one) (hb y hy) (abs_nonneg _) hden.le
        _ = ε * maxNorm (y - x) := by field_simp [hden.ne']
    · exact (ih (hf.2 l)).congr_of_isOpen hΩ fun x _ ↦ (partialDeriv_smul l c f x).symm

omit [IsStrictOrderedRing 𝒩] in
/-- `HasMvIterDiffOn` for `iterPartialDeriv` along a multi-index of length `m`. -/
theorem hasMvIterDiffOn_iterPartialDeriv {n k m : ℕ}
    {f : (Fin n → 𝒩) → 𝒩} {Ω : Set (Fin n → 𝒩)}
    (hf : HasMvIterDiffOn (k + m) f Ω) (l : Fin m → Fin n) :
    HasMvIterDiffOn k (iterPartialDeriv l f) Ω := by
  induction m generalizing k with
  | zero =>
    simpa only [Nat.add_zero, iterPartialDeriv_zero] using hf
  | succ m ih =>
    have hf' : HasMvIterDiffOn ((k + 1) + m) f Ω := by
      simpa only [Nat.add_assoc, Nat.add_comm 1 m] using hf
    have h_ind : HasMvIterDiffOn (k + 1)
        (iterPartialDeriv (fun r : Fin m ↦ l r.succ) f) Ω :=
      ih hf' (fun r ↦ l r.succ)
    rw [hasMvIterDiffOn_succ] at h_ind
    simpa only [iterPartialDeriv_succ] using h_ind.2 (l 0)

/-- Every iterated partial derivative of length `j < k` is partially differentiable on `Ω`
under `HasMvIterDiffOn k f Ω`. -/
theorem isPartialDiffAt_iterPartialDeriv {n j k : ℕ} (hjk : j < k)
    {f : (Fin n → 𝒩) → 𝒩} {Ω : Set (Fin n → 𝒩)} (hf : HasMvIterDiffOn k f Ω)
    (l : Fin j → Fin n) (i : Fin n) {x : Fin n → 𝒩} (hx : x ∈ Ω) :
    IsPartialDiffAt i (iterPartialDeriv l f) x := by
  obtain ⟨m, rfl⟩ : ∃ m, k = (m + 1) + j := ⟨k - j - 1, by omega⟩
  have hdiff : HasMvIterDiffOn (m + 1) (iterPartialDeriv l f) Ω :=
    hasMvIterDiffOn_iterPartialDeriv hf l
  rw [hasMvIterDiffOn_succ] at hdiff
  exact (hdiff.1 x hx).isPartialDiffAt i

/-- Congruence of `iterPartialDeriv` on an open set. -/
theorem iterPartialDeriv_congr_of_isOpen {n j : ℕ}
    {f₁ f₂ : (Fin n → 𝒩) → 𝒩} {Ω : Set (Fin n → 𝒩)}
    [TopologicalSpace 𝒩] [OrderTopology 𝒩]
    (hΩ : IsOpen Ω) (hfg : ∀ x ∈ Ω, f₁ x = f₂ x)
    (l : Fin j → Fin n) {x₀ : Fin n → 𝒩} (hx₀ : x₀ ∈ Ω) :
    iterPartialDeriv l f₁ x₀ = iterPartialDeriv l f₂ x₀ := by
  induction j generalizing x₀ with
  | zero => exact hfg x₀ hx₀
  | succ j ih =>
    rw [iterPartialDeriv_succ, iterPartialDeriv_succ]
    exact partialDeriv_congr_of_isOpen hΩ hx₀ fun x hx ↦ ih (fun r ↦ l r.succ) hx

/-- Directional operator recurrence `[(v · ∇)^{j+1}] f(ξ) = ∑ l, v l * ∂_l([(v · ∇)^j] f)(ξ)`. -/
theorem dirIterDeriv_succ {n j : ℕ} {f : (Fin n → 𝒩) → 𝒩} {Ω : Set (Fin n → 𝒩)}
    (hf : HasMvIterDiffOn (j + 1) f Ω) {ξ : Fin n → 𝒩} (hξ : ξ ∈ Ω)
    (v : Fin n → 𝒩) :
    dirIterDeriv (j + 1) f ξ v =
      ∑ l : Fin n, v l * partialDeriv l (fun x ↦ dirIterDeriv j f x v) ξ := by
  classical
  have hstep : ∀ l : Fin n,
      partialDeriv l (fun x ↦ dirIterDeriv j f x v) ξ =
        ∑ s : Fin j → Fin n,
          partialDeriv l (iterPartialDeriv s f) ξ * ∏ m : Fin j, v (s m) := by
    intro l
    have hsum : partialDeriv l (fun x ↦ ∑ s : Fin j → Fin n,
        iterPartialDeriv s f x * ∏ m : Fin j, v (s m)) ξ =
        ∑ s : Fin j → Fin n,
          partialDeriv l (fun x ↦ iterPartialDeriv s f x * ∏ m : Fin j, v (s m)) ξ := by
      refine partialDeriv_sum fun s _ ↦ ?_
      have hs : IsPartialDiffAt l (iterPartialDeriv s f) ξ :=
        isPartialDiffAt_iterPartialDeriv (Nat.lt_succ_self j) hf s l hξ
      exact (hs.hasPartialDerivAt.mul_const (∏ m : Fin j, v (s m))).isPartialDiffAt
    have hfun : (fun x ↦ dirIterDeriv j f x v) =
        fun x ↦ ∑ s : Fin j → Fin n, iterPartialDeriv s f x * ∏ m : Fin j, v (s m) := by
      ext x; exact dirIterDeriv_def j f x v
    rw [hfun, hsum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs : IsPartialDiffAt l (iterPartialDeriv s f) ξ :=
      isPartialDiffAt_iterPartialDeriv (Nat.lt_succ_self j) hf s l hξ
    exact (hs.hasPartialDerivAt.mul_const (∏ m : Fin j, v (s m))).partialDeriv_eq
  simp_rw [hstep, Finset.mul_sum]
  rw [Finset.sum_comm, dirIterDeriv_def]
  let e : (Fin (j + 1) → Fin n) ≃ (Fin j → Fin n) × Fin n :=
    { toFun := fun l ↦ (fun r ↦ l r.succ, l 0)
      invFun := fun p r ↦ Fin.cases p.2 p.1 r
      left_inv := fun l ↦ funext fun r ↦ Fin.cases rfl (fun _ ↦ rfl) r
      right_inv := fun ⟨s, i⟩ ↦ Prod.ext (funext fun r ↦ rfl) rfl }
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _
    (fun p ↦ v p.2 * (partialDeriv p.2 (iterPartialDeriv p.1 f) ξ * ∏ m : Fin j, v (p.1 m)))
    fun l ↦ ?_
  have hprod : (∏ m : Fin (j + 1), v (l m)) = v (l 0) * ∏ m : Fin j, v (l m.succ) :=
    Fin.prod_univ_succ (fun m ↦ v (l m))
  rw [iterPartialDeriv_succ, hprod]
  dsimp only [e, Equiv.coe_fn_mk]
  ring

end IteratedPartialOrdered


section WLUDProps

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]
  [TopologicalSpace 𝒩] [OrderTopology 𝒩]

/-- Restriction of `IsWLUDMvOrderAt` to an open subset containing `x₀`. -/
theorem IsWLUDMvOrderAt.restrict {n k : ℕ} {f : (Fin n → 𝒩) → 𝒩}
    {Ω₁ Ω₂ : Set (Fin n → 𝒩)} {x₀ : Fin n → 𝒩}
    (hf : IsWLUDMvOrderAt k f Ω₂ x₀) (hΩ₁ : IsOpen Ω₁) (hx₀ : x₀ ∈ Ω₁) :
    IsWLUDMvOrderAt k f (Ω₁ ∩ Ω₂) x₀ := by
  rcases hf with ⟨hΩ₂, hx₀₂, U, hU, hxU, hUΩ, hdiff, hb⟩
  refine ⟨hΩ₁.inter hΩ₂, ⟨hx₀, hx₀₂⟩, Ω₁ ∩ U, hΩ₁.inter hU, ⟨hx₀, hxU⟩,
    Set.inter_subset_inter_right Ω₁ hUΩ, hdiff.mono_set Set.inter_subset_right, ?_⟩
  intro ε hε
  rcases mem_nhds_pi_iff_exists_maxBall.mp (hΩ₁.mem_nhds hx₀) with ⟨δ₁, hδ₁, hb₁⟩
  rcases hb ε hε with ⟨δ₂, hδ₂, hb₂, hbound⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy ↦
    ⟨hb₁ (hy.trans_le (min_le_left _ _)), hb₂ (hy.trans_le (min_le_right _ _))⟩, ?_⟩
  intro ξ hξ η hη
  exact hbound ξ (hξ.trans_le (min_le_right _ _)) η (hη.trans_le (min_le_right _ _))

/-- Local congruence of `IsWLUDMvOrderAt` on an open set. -/
theorem IsWLUDMvOrderAt.congr_of_isOpen {n k : ℕ} {f₁ f₂ : (Fin n → 𝒩) → 𝒩}
    {Ω : Set (Fin n → 𝒩)} {x₀ : Fin n → 𝒩}
    (hf : IsWLUDMvOrderAt k f₁ Ω x₀) (hfg : ∀ x ∈ Ω, f₁ x = f₂ x) :
    IsWLUDMvOrderAt k f₂ Ω x₀ := by
  rcases hf with ⟨hΩ, hx₀, U, hU, hxU, hUΩ, hdiff, hb⟩
  have hfgU : ∀ x ∈ U, f₁ x = f₂ x := fun x hx ↦ hfg x (hUΩ hx)
  refine ⟨hΩ, hx₀, U, hU, hxU, hUΩ, hdiff.congr_of_isOpen hU hfgU, fun ε hε ↦ ?_⟩
  rcases hb ε hε with ⟨δ, hδ, hball, hbound⟩
  refine ⟨δ, hδ, hball, fun ξ hξ η hη ↦ ?_⟩
  have hξU : ξ ∈ U := hball hξ
  have hηU : η ∈ U := hball hη
  have h_poly : mvTaylorPoly k f₂ ξ η = mvTaylorPoly k f₁ ξ η := by
    rw [mvTaylorPoly_def, mvTaylorPoly_def, hfgU ξ hξU]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [dirIterDeriv_def, dirIterDeriv_def]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [iterPartialDeriv_congr_of_isOpen hU hfgU l hξU]
  rw [← hfgU η hηU, h_poly]
  exact hbound ξ hξ η hη

omit [OrderTopology 𝒩] in
/-- Equivalence between `IsWLUDMvAt` and `m = 1` of `IsWLUDMapAt`. -/
theorem isWLUDMvAt_iff_isWLUDMapAt_fin_one {n : ℕ} {f : (Fin n → 𝒩) → 𝒩}
    {Ω : Set (Fin n → 𝒩)} {x₀ : Fin n → 𝒩} :
    IsWLUDMvAt f Ω x₀ ↔ IsWLUDMapAt (fun x (_ : Fin 1) ↦ f x) Ω x₀ := by
  constructor
  · rintro ⟨hΩ, hx₀, U, hU, hxU, hUΩ, hdiff, hb⟩
    refine ⟨hΩ, hx₀, U, hU, hxU, hUΩ, ?_, ?_⟩
    · intro x hx
      exact isFrechetDiffAt_iff_forall_coord.mpr fun _ ↦ hdiff x hx
    · intro ε hε
      rcases hb ε hε with ⟨δ, hδ, hball, hbound⟩
      refine ⟨δ, hδ, hball, fun x hx y hy ↦ ?_⟩
      have hxU' : x ∈ U := hball hx
      have hfd : IsFrechetDiffAt (fun z (_ : Fin 1) ↦ f z) x :=
        isFrechetDiffAt_iff_forall_coord.mpr fun _ ↦ hdiff x hxU'
      have hL : (frechetDeriv (fun z (_ : Fin 1) ↦ f z) x (y - x)) 0 =
          ∑ j : Fin n, gradVec f x j * (y j - x j) := by
        rw [hfd.frechetDeriv_apply_eq_mulVec, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [jacobianMatrix_apply, gradVec_apply, Pi.sub_apply]
      have hvec : (fun _ : Fin 1 ↦ f y) - (fun _ : Fin 1 ↦ f x) -
          frechetDeriv (fun z (_ : Fin 1) ↦ f z) x (y - x) =
          fun _ ↦ f y - f x - ∑ j : Fin n, gradVec f x j * (y j - x j) := by
        ext i
        rw [Fin.eq_zero i]
        simp only [Pi.sub_apply, hL]
      rw [hvec, maxNorm_fin_one]
      exact hbound x hx y hy
  · rintro ⟨hΩ, hx₀, U, hU, hxU, hUΩ, hdiff, hb⟩
    refine ⟨hΩ, hx₀, U, hU, hxU, hUΩ, ?_, ?_⟩
    · intro x hx
      exact isFrechetDiffAt_iff_forall_coord.mp (hdiff x hx) 0
    · intro ε hε
      rcases hb ε hε with ⟨δ, hδ, hball, hbound⟩
      refine ⟨δ, hδ, hball, fun x hx y hy ↦ ?_⟩
      have hxU' : x ∈ U := hball hx
      have hfd := hdiff x hxU'
      have hL : (frechetDeriv (fun z (_ : Fin 1) ↦ f z) x (y - x)) 0 =
          ∑ j : Fin n, gradVec f x j * (y j - x j) := by
        rw [hfd.frechetDeriv_apply_eq_mulVec, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [jacobianMatrix_apply, gradVec_apply, Pi.sub_apply]
      have h0 := hbound x hx y hy
      rw [maxNorm_fin_one] at h0
      simp only [Pi.sub_apply] at h0
      rwa [hL] at h0

omit [IsStrictOrderedRing 𝒩] [OrderTopology 𝒩] in
/-- Equivalence between `IsWLUDMvAt` and `k = 1` of `IsWLUDMvOrderAt`. -/
theorem isWLUDMvAt_iff_isWLUDMvOrderAt_one {n : ℕ} {f : (Fin n → 𝒩) → 𝒩}
    {Ω : Set (Fin n → 𝒩)} {x₀ : Fin n → 𝒩} :
    IsWLUDMvAt f Ω x₀ ↔ IsWLUDMvOrderAt 1 f Ω x₀ := by
  have hpoly : ∀ ξ η : Fin n → 𝒩,
      mvTaylorPoly 1 f ξ η = f ξ + ∑ j : Fin n, gradVec f ξ j * (η j - ξ j) := by
    intro ξ η
    rw [mvTaylorPoly_def]
    have hIcc : (Finset.Icc 1 1 : Finset ℕ) = {1} := by decide
    rw [hIcc, Finset.sum_singleton, Nat.factorial_one, Nat.cast_one, div_one, one_mul,
      dirIterDeriv_one]
    simp only [Pi.sub_apply]
  constructor
  · rintro ⟨hΩ, hx₀, U, hU, hxU, hUΩ, hdiff, hb⟩
    refine ⟨hΩ, hx₀, U, hU, hxU, hUΩ, ⟨hdiff, fun _ ↦ trivial⟩, fun ε hε ↦ ?_⟩
    rcases hb ε hε with ⟨δ, hδ, hball, hbound⟩
    refine ⟨δ, hδ, hball, fun ξ hξ η hη ↦ ?_⟩
    rw [hpoly, pow_one, sub_add_eq_sub_sub]
    exact hbound ξ hξ η hη
  · rintro ⟨hΩ, hx₀, U, hU, hxU, hUΩ, hdiff, hb⟩
    rw [hasMvIterDiffOn_succ] at hdiff
    refine ⟨hΩ, hx₀, U, hU, hxU, hUΩ, hdiff.1, fun ε hε ↦ ?_⟩
    rcases hb ε hε with ⟨δ, hδ, hball, hbound⟩
    refine ⟨δ, hδ, hball, fun ξ hξ η hη ↦ ?_⟩
    have h0 := hbound ξ hξ η hη
    rw [hpoly, pow_one, sub_add_eq_sub_sub] at h0
    exact h0

end WLUDProps



end Nonarchimedean

end Papers.arxiv_2108_12933
