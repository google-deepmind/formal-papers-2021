module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel A. Espinosa-García, Amanda
   Montejano, Edgardo Roldán-Pensado, J. David Suárez, "Sidon-Ramsey and $B_{h}$-Ramsey
   numbers", arXiv:2111.08076, https://arxiv.org/abs/2111.08076. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2111_08076.Defs

import PaperLib.Combinatorics.Additive.SidonDiscrepancy.Cilleruelo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Two-Window Variance Bound and Sidon-Ramsey Upper Bound

This module formalizes under standard Lean axioms Cilleruelo's two-window variance bound
$F_2(n) \le n^{1/2} + 0.998 n^{1/4}$ (Equation (1)), the Singer density lower bound for
$F_2(n)$, and the Sidon-Ramsey upper bound
$\mathrm{SR}(k) \le k^2 + 1.996 k^{3/2} + O(k)$ (Theorem 1) in
`namespace Papers.arxiv_2111_08076`.

## Main declarations

* `exists_maxSidonCardIcc_le_sqrt_add_998`: for $n \ge 10^{12}$,
  $F_2(n) \le n^{1 / 2} + 0.998 n^{1 / 4}$.
* `exists_maxSidonCardIcc_le_sqrt_add_998_add_const`: global bound for all $n \in \mathbb{N}$.
* `exists_maxSidonCardIcc_ge_sqrt_sub`: quantitative Singer lower bound for $F_2(n)$.
* `exists_maxSidonCardIcc_ge_one_sub_mul_sqrt`: $(1 - \varepsilon) n^{1 / 2} \le F_2(n)$.
* `sidonRamseyNumber_upper_bound`: $\mathrm{SR}(k) \le k^2 + 1.996 k^{3 / 2} + B k$.

## Source correspondence

In `elbueno3107.tex` (`arXiv:2111.08076v2`):
* Equation (1) (Section 1, lines 74–76): `exists_maxSidonCardIcc_le_sqrt_add_998`,
  `exists_maxSidonCardIcc_le_sqrt_add_998_add_const`, `exists_maxSidonCardIcc_ge_sqrt_sub`,
  `exists_maxSidonCardIcc_ge_one_sub_mul_sqrt`.
* Theorem 1 upper bound (Section 1, lines 93–97; Section 2, lines 154–169):
  `sidonRamseyNumber_upper_bound`.

## Formalization notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2111_08076

section Helpers

private lemma rpow_one_add' {x : ℝ} (hx : 0 < x) (a : ℝ) : x * x ^ a = x ^ (1 + a) := by
  conv_lhs => arg 1; rw [← Real.rpow_one x]
  exact (Real.rpow_add hx 1 a).symm

private lemma rpow_nat_mul_one_div' {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : d ≠ 0) :
    (x ^ d) ^ (1 / (d : ℝ)) = x := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_one_div_cancel hd0, Real.rpow_one]

private lemma pair_weighted_sq_ge {y μ₁ μ₂ lam : ℝ} (hlam : 0 < lam) :
    (lam / (1 + lam)) * (μ₁ - μ₂) ^ 2 ≤ (y - μ₁) ^ 2 + lam * (y - μ₂) ^ 2 := by
  have h1lam : 0 < 1 + lam := by linarith
  have hsq : 0 ≤ ((1 + lam) * y - (μ₁ + lam * μ₂)) ^ 2 := sq_nonneg _
  rw [div_mul_eq_mul_div, div_le_iff₀ h1lam]; linarith

private lemma sum_disjoint_image_pair_le (f : ℤ → ℝ) (hf : ∀ x, 0 ≤ f x)
    {I J : Finset ℤ} {g₁ g₂ : ℤ → ℤ}
    (hg₁_sub : ∀ t ∈ I, g₁ t ∈ J) (hg₂_sub : ∀ t ∈ I, g₂ t ∈ J)
    (hg₁_inj : (I : Set ℤ).InjOn g₁) (hg₂_inj : (I : Set ℤ).InjOn g₂)
    (hdisj : ∀ t₁ ∈ I, ∀ t₂ ∈ I, g₁ t₁ ≠ g₂ t₂) :
    ∑ t ∈ I, f (g₁ t) + ∑ t ∈ I, f (g₂ t) ≤ ∑ x ∈ J, f x := by
  have hdisj_img : Disjoint (I.image g₁) (I.image g₂) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨t₂, ht₂, htx⟩ := Finset.mem_image.mp hx₂
    exact hdisj t₁ ht₁ t₂ ht₂ htx.symm
  have hsub : I.image g₁ ∪ I.image g₂ ⊆ J := Finset.union_subset
    (fun x hx ↦ let ⟨t, ht, htx⟩ := Finset.mem_image.mp hx; htx ▸ hg₁_sub t ht)
    (fun x hx ↦ let ⟨t, ht, htx⟩ := Finset.mem_image.mp hx; htx ▸ hg₂_sub t ht)
  calc
    ∑ t ∈ I, f (g₁ t) + ∑ t ∈ I, f (g₂ t)
        = ∑ x ∈ I.image g₁, f x + ∑ x ∈ I.image g₂, f x := by
          rw [Finset.sum_image hg₁_inj, Finset.sum_image hg₂_inj]
    _ = ∑ x ∈ I.image g₁ ∪ I.image g₂, f x := (Finset.sum_union hdisj_img).symm
    _ ≤ ∑ x ∈ J, f x := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ hf x

private lemma sidonWindowCount_left_eq {N M₁ M₂ : ℕ} {S : Finset ℤ}
    (hSN : S ⊆ Finset.Icc 1 (N : ℤ)) (hM : M₂ ≤ M₁) {t : ℤ}
    (ht : t ∈ Finset.Icc 1 (M₂ : ℤ)) :
    PaperLib.Finset.sidonWindowCount S M₁ (1 - (M₁ : ℤ) + t) =
      PaperLib.Finset.sidonWindowCount S M₂ (1 - (M₂ : ℤ) + t) := by
  rw [PaperLib.Finset.sidonWindowCount_def, PaperLib.Finset.sidonWindowCount_def]
  have ht' := Finset.mem_Icc.mp ht
  have h_eq : ∀ M : ℕ, M₂ ≤ M →
      S ∩ Finset.Icc (1 - (M : ℤ) + t) (1 - (M : ℤ) + t + (M : ℤ) - 1) =
        S ∩ Finset.Icc 1 t := fun M hMM ↦ by
    ext x; simp only [Finset.mem_inter, Finset.mem_Icc]
    refine ⟨fun ⟨hxS, _, hxt⟩ ↦ ⟨hxS, (Finset.mem_Icc.mp (hSN hxS)).1, by omega⟩, ?_⟩
    rintro ⟨hxS, hx1, hxt⟩; exact ⟨hxS, by omega, by omega⟩
  rw [h_eq M₁ hM, h_eq M₂ le_rfl]

private lemma sidonWindowCount_right_eq {N M₁ M₂ : ℕ} {S : Finset ℤ}
    (hSN : S ⊆ Finset.Icc 1 (N : ℤ)) (hM : M₂ ≤ M₁) {t : ℤ}
    (ht : t ∈ Finset.Icc 1 (M₂ : ℤ)) :
    PaperLib.Finset.sidonWindowCount S M₁ ((N : ℤ) + 1 - t) =
      PaperLib.Finset.sidonWindowCount S M₂ ((N : ℤ) + 1 - t) := by
  rw [PaperLib.Finset.sidonWindowCount_def, PaperLib.Finset.sidonWindowCount_def]
  have ht' := Finset.mem_Icc.mp ht
  have h_eq : ∀ M : ℕ, M₂ ≤ M →
      S ∩ Finset.Icc ((N : ℤ) + 1 - t) ((N : ℤ) + 1 - t + (M : ℤ) - 1) =
        S ∩ Finset.Icc ((N : ℤ) + 1 - t) (N : ℤ) := fun M hMM ↦ by
    ext x; simp only [Finset.mem_inter, Finset.mem_Icc]
    refine ⟨fun ⟨hxS, hxl, _⟩ ↦ ⟨hxS, hxl, (Finset.mem_Icc.mp (hSN hxS)).2⟩, ?_⟩
    rintro ⟨hxS, hxl, hxr⟩; exact ⟨hxS, hxl, by omega⟩
  rw [h_eq M₁ hM, h_eq M₂ le_rfl]

private lemma variance_upper_aux {u c m s : ℝ} (hu : 1000 ≤ u)
    (hc1 : 1 / 2 ≤ c) (hc2 : c ≤ 6 / 5)
    (hm_lo : c * u ^ 3 - 1 < m) (hm_hi : m ≤ c * u ^ 3)
    (hs_lo : u ^ 2 + (998 / 1000 : ℝ) * u < s) (hs_hi : s < u ^ 2 + u + 1) :
    m ^ 2 + m * s - m ^ 2 * s ^ 2 / (u ^ 4 + m - 1) ≤
      (c + c ^ 2 * (c - 2 * (998 / 1000 : ℝ))) * u ^ 5 + 6 * u ^ 4 := by
  let γ : ℝ := 998 / 1000
  let D : ℝ := u ^ 4 + m - 1
  have hu0 : 0 ≤ u := by linarith
  have hu2 : 1000 * u ≤ u ^ 2 := by nlinarith
  have hu3 : 1000 * u ^ 2 ≤ u ^ 3 := by nlinarith
  have hu4 : 1000 * u ^ 3 ≤ u ^ 4 := by nlinarith
  have hu6_nn : 0 ≤ u ^ 6 := by positivity
  have hu_6_8 : 1000000 * u ^ 6 ≤ u ^ 8 := by
    have : 1000000 ≤ u ^ 2 := by nlinarith
    nlinarith
  have hm_ge1 : 1 ≤ m := by linarith [show (1 / 2 : ℝ) * 1000 ≤ c * u ^ 3 by nlinarith]
  have hD_ge : u ^ 4 ≤ D := by dsimp [D]; linarith
  have hD_le : D ≤ u ^ 4 + c * u ^ 3 := by dsimp [D]; linarith
  have hD_pos : 0 < D := by nlinarith
  have hms_le : m * s ≤ c * u ^ 5 + (12 / 5 : ℝ) * u ^ 4 := by
    have hs_nn : 0 ≤ s := by linarith [show 0 ≤ u ^ 2 + (998 / 1000 : ℝ) * u by positivity]
    have h1 : m * s ≤ (c * u ^ 3) * (u ^ 2 + u + 1) :=
      mul_le_mul hm_hi hs_hi.le hs_nn (by positivity)
    have h2 : c * u ^ 3 ≤ (6 / 5 : ℝ) * u ^ 3 := mul_le_mul_of_nonneg_right hc2 (by positivity)
    have h3 : c * u ^ 4 ≤ (6 / 5 : ℝ) * u ^ 4 := mul_le_mul_of_nonneg_right hc2 (by positivity)
    linarith [show (c * u ^ 3) * (u ^ 2 + u + 1) = c * u ^ 5 + c * u ^ 4 + c * u ^ 3 by ring]
  have hs_sq_gt : u ^ 4 + 2 * γ * u ^ 3 < s ^ 2 := by
    have h1 := pow_lt_pow_left₀ hs_lo (by positivity : 0 ≤ u ^ 2 + (998 / 1000 : ℝ) * u)
      two_ne_zero
    have h2 : 0 < γ ^ 2 * u ^ 2 := by positivity
    dsimp [γ] at h2 ⊢
    linarith only [h1, h2, show (u ^ 2 + (998 / 1000 : ℝ) * u) ^ 2 =
      u ^ 4 + 2 * (998 / 1000 : ℝ) * u ^ 3 + (998 / 1000 : ℝ) ^ 2 * u ^ 2 by ring]
  have hdiff_lt : u ^ 4 + m - 1 - s ^ 2 < (c - 2 * γ) * u ^ 3 := by
    linarith [show (c - 2 * γ) * u ^ 3 = c * u ^ 3 - 2 * γ * u ^ 3 by ring]
  have hnum_le1 : m ^ 2 * (u ^ 4 + m - 1 - s ^ 2) ≤ m ^ 2 * ((c - 2 * γ) * u ^ 3) :=
    mul_le_mul_of_nonneg_left hdiff_lt.le (sq_nonneg m)
  have hm2_ge : c ^ 2 * u ^ 6 - 2 * c * u ^ 3 ≤ m ^ 2 := by
    have hcm_nn : 0 ≤ c * u ^ 3 - 1 := by linarith
    have h1 : (c * u ^ 3 - 1) ^ 2 ≤ m ^ 2 := by nlinarith
    linarith [show (c * u ^ 3 - 1) ^ 2 = c ^ 2 * u ^ 6 - 2 * c * u ^ 3 + 1 by ring]
  have hcγ_neg : c - 2 * γ ≤ 0 := by dsimp [γ]; linarith
  have hnum_le2 : m ^ 2 * ((c - 2 * γ) * u ^ 3) ≤
      (c ^ 2 * u ^ 6 - 2 * c * u ^ 3) * ((c - 2 * γ) * u ^ 3) :=
    mul_le_mul_of_nonpos_right hm2_ge (mul_nonpos_of_nonpos_of_nonneg hcγ_neg (by positivity))
  have hD_mul_le : c ^ 2 * (c - 2 * γ) * u ^ 5 * (u ^ 4 + c * u ^ 3) ≤
      c ^ 2 * (c - 2 * γ) * u ^ 5 * D :=
    mul_le_mul_of_nonpos_left hD_le
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hcγ_neg)
        (by positivity))
  have h3D : 3 * u ^ 8 ≤ 3 * u ^ 4 * D := by
    linarith [mul_le_mul_of_nonneg_left hD_ge (by positivity : 0 ≤ 3 * u ^ 4),
      show 3 * u ^ 4 * u ^ 4 = 3 * u ^ 8 by ring]
  have hc3_bound : -(26 / 10 : ℝ) ≤ c ^ 3 * (c - 2 * γ) := by
    have hmul : c ^ 3 * (2 * γ - c) ≤ (6 / 5 : ℝ) ^ 3 * (1496 / 1000) :=
      mul_le_mul (by nlinarith) (by dsimp [γ]; linarith) (by dsimp [γ]; linarith) (by positivity)
    linarith [show c ^ 3 * (c - 2 * γ) = -(c ^ 3 * (2 * γ - c)) by ring]
  have h2c_bound : -5 ≤ 2 * c * (c - 2 * γ) := by
    have h2 : 2 * c * (2 * γ - c) ≤ 2 * (6 / 5 : ℝ) * (2 * γ) := by dsimp [γ] at *; nlinarith
    dsimp [γ] at *; linarith
  have hpoly : (c ^ 2 * u ^ 6 - 2 * c * u ^ 3) * ((c - 2 * γ) * u ^ 3) ≤
      (c ^ 2 * (c - 2 * γ) * u ^ 5 + 3 * u ^ 4) * D := by
    have h1 : (c ^ 2 * u ^ 6 - 2 * c * u ^ 3) * ((c - 2 * γ) * u ^ 3) =
        c ^ 2 * (c - 2 * γ) * u ^ 9 - 2 * c * (c - 2 * γ) * u ^ 6 := by ring
    have h2 : c ^ 2 * (c - 2 * γ) * u ^ 5 * (u ^ 4 + c * u ^ 3) =
        c ^ 2 * (c - 2 * γ) * u ^ 9 + c ^ 3 * (c - 2 * γ) * u ^ 8 := by ring
    have hterm8 := mul_le_mul_of_nonneg_right hc3_bound (by positivity : 0 ≤ u ^ 8)
    have hterm6 := mul_le_mul_of_nonneg_right h2c_bound hu6_nn
    have h5u : 5 * u ^ 6 ≤ (4 / 10 : ℝ) * u ^ 8 := by linarith only [hu_6_8, hu6_nn]
    have h_sum := add_le_add hD_mul_le h3D
    rw [← add_mul] at h_sum
    calc
      (c ^ 2 * u ^ 6 - 2 * c * u ^ 3) * ((c - 2 * γ) * u ^ 3)
          = c ^ 2 * (c - 2 * γ) * u ^ 9 - 2 * c * (c - 2 * γ) * u ^ 6 := h1
      _ ≤ c ^ 2 * (c - 2 * γ) * u ^ 9 + 5 * u ^ 6 := by linarith only [hterm6]
      _ ≤ c ^ 2 * (c - 2 * γ) * u ^ 9 + (4 / 10 : ℝ) * u ^ 8 := by linarith only [h5u]
      _ ≤ c ^ 2 * (c - 2 * γ) * u ^ 9 + c ^ 3 * (c - 2 * γ) * u ^ 8 + 3 * u ^ 8 := by
          linarith only [hterm8]
      _ = c ^ 2 * (c - 2 * γ) * u ^ 5 * (u ^ 4 + c * u ^ 3) + 3 * u ^ 8 := by rw [← h2]
      _ ≤ (c ^ 2 * (c - 2 * γ) * u ^ 5 + 3 * u ^ 4) * D := h_sum
  have hfrac : m ^ 2 * (u ^ 4 + m - 1 - s ^ 2) / D ≤
      c ^ 2 * (c - 2 * γ) * u ^ 5 + 3 * u ^ 4 := by
    rw [div_le_iff₀ hD_pos]; exact hnum_le1.trans (hnum_le2.trans hpoly)
  have h_eq : m ^ 2 + m * s - m ^ 2 * s ^ 2 / D = m * s + m ^ 2 * (D - s ^ 2) / D := by
    field_simp [hD_pos.ne']; ring
  rw [show u ^ 4 + m - 1 = D from rfl, h_eq]
  linarith [show 0 ≤ u ^ 4 by positivity]

private lemma mean1_ge {u c₁ m₁ s D₁ : ℝ} (hu : 1000 ≤ u) (hc₁ : c₁ = 6 / 5)
    (hm₁_lo : c₁ * u ^ 3 - 1 < m₁) (hs_lo : u ^ 2 + (998 / 1000 : ℝ) * u < s)
    (hD₁_le : D₁ ≤ u ^ 4 + c₁ * u ^ 3) (hD₁_pos : 0 < D₁) :
    c₁ * u - 2 ≤ m₁ * s / D₁ := by
  subst hc₁
  have hm₁_nn : 0 ≤ (6 / 5 : ℝ) * u ^ 3 - 1 := by nlinarith
  have hs_nn : 0 ≤ u ^ 2 + (998 / 1000 : ℝ) * u := by positivity
  have hcu_nn : 0 ≤ (6 / 5 : ℝ) * u - 2 := by linarith
  rw [le_div_iff₀ hD₁_pos]
  have hrhs := mul_le_mul_of_nonneg_left hD₁_le hcu_nn
  have hlhs := mul_le_mul hm₁_lo.le hs_lo.le hs_nn (by linarith)
  have hmid : ((6 / 5 : ℝ) * u - 2) * (u ^ 4 + (6 / 5 : ℝ) * u ^ 3) ≤
      ((6 / 5 : ℝ) * u ^ 3 - 1) * (u ^ 2 + (998 / 1000 : ℝ) * u) := by
    have h1 : ((6 / 5 : ℝ) * u - 2) * (u ^ 4 + (6 / 5 : ℝ) * u ^ 3) =
        (6 / 5 : ℝ) * u ^ 5 + ((6 / 5 : ℝ) ^ 2 - 2) * u ^ 4 - 2 * (6 / 5 : ℝ) * u ^ 3 := by ring
    have h2 : ((6 / 5 : ℝ) * u ^ 3 - 1) * (u ^ 2 + (998 / 1000 : ℝ) * u) =
        (6 / 5 : ℝ) * u ^ 5 + (6 / 5 : ℝ) * (998 / 1000 : ℝ) * u ^ 4 -
          u ^ 2 - (998 / 1000 : ℝ) * u := by ring
    have hu2 : 1000 * u ≤ u ^ 2 := by nlinarith
    have hu3 : 1000 * u ^ 2 ≤ u ^ 3 := by nlinarith
    have hu4 : 1000 * u ^ 3 ≤ u ^ 4 := by nlinarith
    rw [h1, h2]; linarith
  exact hrhs.trans (hmid.trans hlhs)

private lemma mean2_le {u c₂ m₂ s D₂ : ℝ} (hu : 1000 ≤ u) (hc₂ : c₂ = 1 / 2)
    (hm₂_hi : m₂ ≤ c₂ * u ^ 3) (hs_hi : s < u ^ 2 + u + 1) (hs_nn : 0 ≤ s)
    (hD₂_ge : u ^ 4 + c₂ * u ^ 3 - 2 ≤ D₂) (hD₂_pos : 0 < D₂) :
    m₂ * s / D₂ ≤ c₂ * u + 1 := by
  subst hc₂
  rw [div_le_iff₀ hD₂_pos]
  have hlhs := mul_le_mul hm₂_hi hs_hi.le hs_nn (by positivity)
  have hrhs := mul_le_mul_of_nonneg_left hD₂_ge (by positivity : 0 ≤ (1 / 2 : ℝ) * u + 1)
  have hmid : ((1 / 2 : ℝ) * u ^ 3) * (u ^ 2 + u + 1) ≤
      ((1 / 2 : ℝ) * u + 1) * (u ^ 4 + (1 / 2 : ℝ) * u ^ 3 - 2) := by
    have h1 : ((1 / 2 : ℝ) * u ^ 3) * (u ^ 2 + u + 1) =
        (1 / 2 : ℝ) * u ^ 5 + (1 / 2 : ℝ) * u ^ 4 + (1 / 2 : ℝ) * u ^ 3 := by ring
    have h2 : ((1 / 2 : ℝ) * u + 1) * (u ^ 4 + (1 / 2 : ℝ) * u ^ 3 - 2) =
        (1 / 2 : ℝ) * u ^ 5 + (5 / 4 : ℝ) * u ^ 4 + (1 / 2 : ℝ) * u ^ 3 - u - 2 := by ring
    have hu2 : 1000 * u ≤ u ^ 2 := by nlinarith
    have hu3 : 1000 * u ^ 2 ≤ u ^ 3 := by nlinarith
    have hu4 : 1000 * u ^ 3 ≤ u ^ 4 := by nlinarith
    rw [h1, h2]; linarith
  exact hlhs.trans (hmid.trans hrhs)

private lemma mean_diff_sq_ge {u μ₁ μ₂ : ℝ} (hu : 1000 ≤ u)
    (hμ₁ : (6 / 5 : ℝ) * u - 2 ≤ μ₁) (hμ₂ : μ₂ ≤ (1 / 2 : ℝ) * u + 1) :
    (7 / 10 : ℝ) ^ 2 * u ^ 2 - 5 * u ≤ (μ₁ - μ₂) ^ 2 := by
  have h1 : (7 / 10 : ℝ) * u - 3 ≤ μ₁ - μ₂ := by linarith
  have h0 : 0 ≤ (7 / 10 : ℝ) * u - 3 := by linarith
  have hsq : ((7 / 10 : ℝ) * u - 3) ^ 2 ≤ (μ₁ - μ₂) ^ 2 := by nlinarith
  have h_id : ((7 / 10 : ℝ) * u - 3) ^ 2 = (7 / 10 : ℝ) ^ 2 * u ^ 2 - (42 / 10 : ℝ) * u + 9 := by
    ring
  linarith

private lemma twoWindow_variance_lower {N M₁ M₂ : ℕ} {S : Finset ℤ}
    (hSN : S ⊆ Finset.Icc 1 (N : ℤ)) (hM₂_pos : 1 ≤ M₂) (hM₂_M₁ : M₂ ≤ M₁)
    (h2M₂_N : 2 * M₂ ≤ N) (μ₁ μ₂ lam : ℝ) (hlam : 0 < lam) :
    2 * (M₂ : ℝ) * (lam / (1 + lam)) * (μ₁ - μ₂) ^ 2 ≤
      ∑ x ∈ Finset.Icc (2 - (M₁ : ℤ)) (N : ℤ),
          ((PaperLib.Finset.sidonWindowCount S M₁ x : ℝ) - μ₁) ^ 2 +
        lam * ∑ x ∈ Finset.Icc (2 - (M₂ : ℤ)) (N : ℤ),
          ((PaperLib.Finset.sidonWindowCount S M₂ x : ℝ) - μ₂) ^ 2 := by
  let I : Finset ℤ := Finset.Icc 1 (M₂ : ℤ)
  let J₁ : Finset ℤ := Finset.Icc (2 - (M₁ : ℤ)) (N : ℤ)
  let J₂ : Finset ℤ := Finset.Icc (2 - (M₂ : ℤ)) (N : ℤ)
  let L₁ : ℤ → ℤ := fun t ↦ 1 - (M₁ : ℤ) + t
  let L₂ : ℤ → ℤ := fun t ↦ 1 - (M₂ : ℤ) + t
  let R : ℤ → ℤ := fun t ↦ (N : ℤ) + 1 - t
  have hM₂_M₁_z : (M₂ : ℤ) ≤ (M₁ : ℤ) := by exact_mod_cast hM₂_M₁
  have h2M₂_z : 2 * (M₂ : ℤ) ≤ (N : ℤ) := by exact_mod_cast h2M₂_N
  have hM₂_z : (1 : ℤ) ≤ (M₂ : ℤ) := by exact_mod_cast hM₂_pos
  have hI_card : (#I : ℝ) = (M₂ : ℝ) := by
    have hZ : (#I : ℤ) = (M₂ : ℤ) := by dsimp [I]; rw [Int.card_Icc]; omega
    exact show ((#I : ℕ) : ℝ) = (M₂ : ℝ) by exact_mod_cast hZ
  let f₁ : ℤ → ℝ := fun x ↦ ((PaperLib.Finset.sidonWindowCount S M₁ x : ℝ) - μ₁) ^ 2
  let f₂ : ℤ → ℝ := fun x ↦ ((PaperLib.Finset.sidonWindowCount S M₂ x : ℝ) - μ₂) ^ 2
  have hV₁_lb : ∑ t ∈ I, f₁ (L₁ t) + ∑ t ∈ I, f₁ (R t) ≤ ∑ x ∈ J₁, f₁ x :=
    sum_disjoint_image_pair_le f₁ (fun _ ↦ sq_nonneg _)
      (fun t ht ↦ by
        have := Finset.mem_Icc.mp ht; dsimp [L₁]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun t ht ↦ by
        have := Finset.mem_Icc.mp ht; dsimp [R]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ by dsimp [L₁] at h; omega) (fun _ _ _ _ h ↦ by dsimp [R] at h; omega)
      fun _ ht₁ _ ht₂ ↦ by
        have := Finset.mem_Icc.mp ht₁; have := Finset.mem_Icc.mp ht₂; dsimp [L₁, R]; omega
  have hV₂_lb : ∑ t ∈ I, f₂ (L₂ t) + ∑ t ∈ I, f₂ (R t) ≤ ∑ x ∈ J₂, f₂ x :=
    sum_disjoint_image_pair_le f₂ (fun _ ↦ sq_nonneg _)
      (fun t ht ↦ by
        have := Finset.mem_Icc.mp ht; dsimp [L₂]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun t ht ↦ by
        have := Finset.mem_Icc.mp ht; dsimp [R]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ by dsimp [L₂] at h; omega) (fun _ _ _ _ h ↦ by dsimp [R] at h; omega)
      fun _ ht₁ _ ht₂ ↦ by
        have := Finset.mem_Icc.mp ht₁; have := Finset.mem_Icc.mp ht₂; dsimp [L₂, R]; omega
  have hL_pair : ∑ _t ∈ I, (lam / (1 + lam)) * (μ₁ - μ₂) ^ 2 ≤
      ∑ t ∈ I, f₁ (L₁ t) + lam * ∑ t ∈ I, f₂ (L₂ t) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    dsimp [f₁, f₂]
    rw [sidonWindowCount_left_eq hSN hM₂_M₁ ht]
    exact pair_weighted_sq_ge hlam
  have hR_pair : ∑ _t ∈ I, (lam / (1 + lam)) * (μ₁ - μ₂) ^ 2 ≤
      ∑ t ∈ I, f₁ (R t) + lam * ∑ t ∈ I, f₂ (R t) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    dsimp [f₁, f₂]
    rw [sidonWindowCount_right_eq hSN hM₂_M₁ ht]
    exact pair_weighted_sq_ge hlam
  have hconst : ∑ _t ∈ I, (lam / (1 + lam)) * (μ₁ - μ₂) ^ 2 =
      (M₂ : ℝ) * ((lam / (1 + lam)) * (μ₁ - μ₂) ^ 2) := by
    rw [Finset.sum_const, nsmul_eq_mul, hI_card]
  have h1 : (M₂ : ℝ) * ((lam / (1 + lam)) * (μ₁ - μ₂) ^ 2) +
      (M₂ : ℝ) * ((lam / (1 + lam)) * (μ₁ - μ₂) ^ 2) ≤
      (∑ t ∈ I, f₁ (L₁ t) + ∑ t ∈ I, f₁ (R t)) +
      lam * (∑ t ∈ I, f₂ (L₂ t) + ∑ t ∈ I, f₂ (R t)) := by
    linarith only [hconst, hL_pair, hR_pair]
  have h2 := add_le_add hV₁_lb (mul_le_mul_of_nonneg_left hV₂_lb hlam.le)
  calc
    2 * (M₂ : ℝ) * (lam / (1 + lam)) * (μ₁ - μ₂) ^ 2
        = (M₂ : ℝ) * ((lam / (1 + lam)) * (μ₁ - μ₂) ^ 2) +
            (M₂ : ℝ) * ((lam / (1 + lam)) * (μ₁ - μ₂) ^ 2) := by ring
    _ ≤ ∑ x ∈ J₁, f₁ x + lam * ∑ x ∈ J₂, f₂ x := h1.trans h2

private lemma twoWindow_lhs_num {u m₂ μ₁ μ₂ : ℝ} (hu : 1000 ≤ u)
    (hm₂_lo : (1 / 2 : ℝ) * u ^ 3 - 1 < m₂)
    (hdiff : (7 / 10 : ℝ) ^ 2 * u ^ 2 - 5 * u ≤ (μ₁ - μ₂) ^ 2) :
    (441 / 1900 : ℝ) * u ^ 5 - 3 * u ^ 4 ≤
      2 * m₂ * ((9 / 10 : ℝ) / (1 + (9 / 10 : ℝ))) * (μ₁ - μ₂) ^ 2 := by
  have hquad_nn : 0 ≤ (7 / 10 : ℝ) ^ 2 * u ^ 2 - 5 * u := by nlinarith
  have hm₂_nn : 0 ≤ m₂ := by nlinarith
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hm₂_lo.le
      (by norm_num : (0 : ℝ) ≤ 2 * ((9 / 10 : ℝ) / (1 + (9 / 10 : ℝ)))))
    hdiff hquad_nn (mul_nonneg hm₂_nn (by norm_num))
  have h_eq : 2 * (((1 / 2 : ℝ) * u ^ 3 - 1) * ((9 / 10 : ℝ) / (1 + (9 / 10 : ℝ)))) *
      ((7 / 10 : ℝ) ^ 2 * u ^ 2 - 5 * u) =
      (441 / 1900 : ℝ) * u ^ 5 - (45 / 19 : ℝ) * u ^ 4 -
        (441 / 950 : ℝ) * u ^ 2 + (90 / 19 : ℝ) * u := by ring
  have hu2 : 1000 * u ≤ u ^ 2 := by nlinarith
  have hu3 : 1000 * u ^ 2 ≤ u ^ 3 := by nlinarith
  have hu4 : 1000 * u ^ 3 ≤ u ^ 4 := by nlinarith
  nlinarith [h1, h_eq, show (0 : ℝ) ≤ u by linarith]

private lemma twoWindow_variance_one_ub {N M : ℕ} {S : Finset ℤ}
    (hN1 : 1 ≤ N) (hM1 : 1 ≤ M) (hSN : S ⊆ Finset.Icc 1 (N : ℤ))
    (hS : Set.IsAddSidon (S : Set ℤ)) {u c : ℝ} (hu : 1000 ≤ u) (hNu4 : (N : ℝ) = u ^ 4)
    (hc1 : 1 / 2 ≤ c) (hc2 : c ≤ 6 / 5)
    (hm_lo : c * u ^ 3 - 1 < (M : ℝ)) (hm_hi : (M : ℝ) ≤ c * u ^ 3)
    (hs_lo : u ^ 2 + (998 / 1000 : ℝ) * u < (#S : ℝ)) (hs_hi : (#S : ℝ) < u ^ 2 + u + 1) :
    ∑ x ∈ Finset.Icc (2 - (M : ℤ)) (N : ℤ),
      ((PaperLib.Finset.sidonWindowCount S M x : ℝ) -
        ((M : ℝ) * (#S : ℝ) / ((N : ℝ) + (M : ℝ) - 1))) ^ 2 ≤
      (c + c ^ 2 * (c - 2 * (998 / 1000 : ℝ))) * u ^ 5 + 6 * u ^ 4 := by
  have hvar := PaperLib.Finset.sum_sidonWindowCount_sub_mean_sq_le hN1 hM1 hSN hS
  have hvar' :
      ∑ x ∈ Finset.Icc (2 - (M : ℤ)) (N : ℤ),
        ((PaperLib.Finset.sidonWindowCount S M x : ℝ) -
          ((M : ℝ) * (#S : ℝ) / ((N : ℝ) + (M : ℝ) - 1))) ^ 2 ≤
        (M : ℝ) ^ 2 + (M : ℝ) * (#S : ℝ) -
          (M : ℝ) ^ 2 * (#S : ℝ) ^ 2 / (u ^ 4 + (M : ℝ) - 1) := by
    refine hvar.trans_eq ?_
    rw [hNu4]
  exact hvar'.trans (variance_upper_aux hu hc1 hc2 hm_lo hm_hi hs_lo hs_hi)

private lemma twoWindow_contradiction {N : ℕ} (hN : 10 ^ 12 ≤ N) {S : Finset ℤ}
    (hSN : S ⊆ Finset.Icc 1 (N : ℤ)) (hS : Set.IsAddSidon (S : Set ℤ)) :
    (#S : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) + (998 / 1000 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
  by_contra! hgt
  have hN1 : 1 ≤ N := by omega
  let u : ℝ := (N : ℝ) ^ (1 / 4 : ℝ)
  have hu : 1000 ≤ u := by
    have hpow := Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast hN : (10 ^ 12 : ℝ) ≤ (N : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h1000 : (10 ^ 12 : ℝ) ^ (1 / 4 : ℝ) = 1000 := by
      rw [show (10 ^ 12 : ℝ) = (1000 : ℝ) ^ (4 : ℕ) by norm_num]
      exact rpow_nat_mul_one_div' (by norm_num) (by decide)
    exact h1000 ▸ hpow
  have hN_eq : (N : ℝ) = u ^ 4 := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]; norm_num
  have hN_half : (N : ℝ) ^ (1 / 2 : ℝ) = u ^ 2 := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]; norm_num
  have hs_lo : u ^ 2 + (998 / 1000 : ℝ) * u < (#S : ℝ) := by
    have h : (N : ℝ) ^ (1 / 2 : ℝ) + (998 / 1000 : ℝ) * u < (#S : ℝ) := hgt
    rwa [hN_half] at h
  have hs_hi : (#S : ℝ) < u ^ 2 + u + 1 := by
    have het :=
      PaperLib.Finset.card_lt_rpow_half_add_rpow_quarter_add_one_of_subset_Icc hN1 hSN hS
    change (#S : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) + u + 1 at het; rwa [hN_half] at het
  let M₁ : ℕ := ⌊(6 / 5 : ℝ) * u ^ 3⌋₊
  let M₂ : ℕ := ⌊(1 / 2 : ℝ) * u ^ 3⌋₊
  have hm₁_lo : (6 / 5 : ℝ) * u ^ 3 - 1 < (M₁ : ℝ) := by
    linarith [Nat.lt_floor_add_one ((6 / 5 : ℝ) * u ^ 3)]
  have hm₁_hi : (M₁ : ℝ) ≤ (6 / 5 : ℝ) * u ^ 3 := Nat.floor_le (by positivity)
  have hm₂_lo : (1 / 2 : ℝ) * u ^ 3 - 1 < (M₂ : ℝ) := by
    linarith [Nat.lt_floor_add_one ((1 / 2 : ℝ) * u ^ 3)]
  have hm₂_hi : (M₂ : ℝ) ≤ (1 / 2 : ℝ) * u ^ 3 := Nat.floor_le (by positivity)
  have hu3 : 1000 ^ 3 ≤ u ^ 3 := by nlinarith
  have hM₂_pos : 1 ≤ M₂ := Nat.floor_pos.mpr (by linarith)
  have hM₁_pos : 1 ≤ M₁ := Nat.floor_pos.mpr (by linarith)
  have hM₂_le_M₁ : M₂ ≤ M₁ := Nat.floor_mono (by nlinarith)
  have h2M₂_le_N : 2 * M₂ ≤ N := by
    have hr : ((2 * M₂ : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      have hu4 : u ^ 3 ≤ u ^ 4 := by nlinarith
      linarith [hm₂_hi, hN_eq]
    exact_mod_cast hr
  let D₁ : ℝ := (N : ℝ) + (M₁ : ℝ) - 1
  let D₂ : ℝ := (N : ℝ) + (M₂ : ℝ) - 1
  let μ₁ : ℝ := (M₁ : ℝ) * (#S : ℝ) / D₁
  let μ₂ : ℝ := (M₂ : ℝ) * (#S : ℝ) / D₂
  have hD₁_pos : 0 < D₁ := by dsimp [D₁]; linarith [Nat.one_le_cast (α := ℝ).mpr hM₁_pos]
  have hD₂_pos : 0 < D₂ := by dsimp [D₂]; linarith [Nat.one_le_cast (α := ℝ).mpr hM₂_pos]
  have hμ₁ : (6 / 5 : ℝ) * u - 2 ≤ μ₁ :=
    mean1_ge hu rfl hm₁_lo hs_lo (by dsimp [D₁]; linarith) hD₁_pos
  have hμ₂ : μ₂ ≤ (1 / 2 : ℝ) * u + 1 :=
    mean2_le hu rfl hm₂_hi hs_hi (Nat.cast_nonneg _) (by dsimp [D₂]; linarith) hD₂_pos
  have hLHS_le := twoWindow_variance_lower hSN hM₂_pos hM₂_le_M₁ h2M₂_le_N μ₁ μ₂ (9 / 10)
    (by norm_num)
  have hLHS_num := twoWindow_lhs_num hu hm₂_lo (mean_diff_sq_ge hu hμ₁ hμ₂)
  have hV₁_ub := twoWindow_variance_one_ub hN1 hM₁_pos hSN hS hu hN_eq (by norm_num) (by norm_num)
    hm₁_lo hm₁_hi hs_lo hs_hi
  have hV₂_ub := twoWindow_variance_one_ub hN1 hM₂_pos hSN hS hu hN_eq (by norm_num) (by norm_num)
    hm₂_lo hm₂_hi hs_lo hs_hi
  have hRHS_ub :
      ∑ x ∈ Finset.Icc (2 - (M₁ : ℤ)) (N : ℤ),
          ((PaperLib.Finset.sidonWindowCount S M₁ x : ℝ) - μ₁) ^ 2 +
        (9 / 10 : ℝ) * ∑ x ∈ Finset.Icc (2 - (M₂ : ℤ)) (N : ℤ),
          ((PaperLib.Finset.sidonWindowCount S M₂ x : ℝ) - μ₂) ^ 2 ≤
        (((6 / 5 : ℝ) + (6 / 5 : ℝ) ^ 2 * ((6 / 5 : ℝ) - 2 * (998 / 1000 : ℝ))) +
          (9 / 10 : ℝ) *
            ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ 2 * ((1 / 2 : ℝ) - 2 * (998 / 1000 : ℝ)))) * u ^ 5 +
          12 * u ^ 4 := by
    have h2 := mul_le_mul_of_nonneg_left hV₂_ub (by norm_num : (0 : ℝ) ≤ 9 / 10)
    have hpow4 : (0 : ℝ) ≤ u ^ 4 := by positivity
    dsimp [μ₁, μ₂, D₁, D₂]
    linarith only [hV₁_ub, h2, hpow4]
  have hgap : (1 / 16 : ℝ) ≤
      (441 / 1900 : ℝ) -
        (((6 / 5 : ℝ) + (6 / 5 : ℝ) ^ 2 * ((6 / 5 : ℝ) - 2 * (998 / 1000 : ℝ))) +
          (9 / 10 : ℝ) *
            ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ 2 * ((1 / 2 : ℝ) - 2 * (998 / 1000 : ℝ)))) := by
    norm_num
  have hmul := mul_le_mul_of_nonneg_right hgap (by positivity : 0 ≤ u ^ 5)
  have h_final : (1 / 16 : ℝ) * u ^ 5 ≤ 15 * u ^ 4 := by
    linarith only [hLHS_le, hLHS_num, hRHS_ub, hmul]
  have hu5_gt : 15 * u ^ 4 < (1 / 16 : ℝ) * u ^ 5 := by
    have hu5_eq : u ^ 5 = u ^ 4 * u := by ring
    have hmul2 := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ u ^ 4)
    linarith only [hu5_eq, hmul2, show 0 < u ^ 4 by positivity]
  linarith only [h_final, hu5_gt]

end Helpers

section TwoWindowVariance

/-- Two-window variance upper bound for $F_2(n)$: for all sufficiently large `n`,
`(PaperLib.Int.maxSidonCardIcc n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) + 0.998 * (n : ℝ) ^ (1 / 4 : ℝ)`. -/
theorem exists_maxSidonCardIcc_le_sqrt_add_998 :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (PaperLib.Int.maxSidonCardIcc n : ℝ) ≤
        (n : ℝ) ^ (1 / 2 : ℝ) + (998 / 1000 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
  refine ⟨10 ^ 12, fun n hn ↦ ?_⟩
  obtain ⟨S, hSn, hS, hcard⟩ := PaperLib.Int.exists_isAddSidon_card_eq_maxSidonCardIcc n
  rw [← hcard]; exact twoWindow_contradiction hn hSn hS

/-- Global two-window variance upper bound for $F_2(n)$ with an additive constant `K ≥ 0` valid
for all `n : ℕ`. -/
theorem exists_maxSidonCardIcc_le_sqrt_add_998_add_const :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ,
      (PaperLib.Int.maxSidonCardIcc n : ℝ) ≤
        (n : ℝ) ^ (1 / 2 : ℝ) + (998 / 1000 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) + K := by
  obtain ⟨N₀, hN₀⟩ := exists_maxSidonCardIcc_le_sqrt_add_998
  refine ⟨(N₀ : ℝ), Nat.cast_nonneg N₀, fun n ↦ ?_⟩
  rcases le_or_gt N₀ n with hn | hn
  · linarith [hN₀ n hn, Nat.cast_nonneg (α := ℝ) N₀]
  · have hle : (PaperLib.Int.maxSidonCardIcc n : ℝ) ≤ (N₀ : ℝ) := by
      exact_mod_cast (PaperLib.Int.maxSidonCardIcc_le n).trans hn.le
    linarith [show 0 ≤ (n : ℝ) ^ (1 / 2 : ℝ) + (998 / 1000 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) by
      positivity]

/-- Singer–Heath–Brown lower bound on $F_2(n)$: there exists `C > 0` such that
`(n : ℝ) ^ (1 / 2 : ℝ) - C * (n : ℝ) ^ (1 / 3 : ℝ) ≤ (PaperLib.Int.maxSidonCardIcc n : ℝ)`
for `n ≥ 1`. -/
theorem exists_maxSidonCardIcc_ge_sqrt_sub :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (1 / 2 : ℝ) - C * (n : ℝ) ^ (1 / 3 : ℝ) ≤
        (PaperLib.Int.maxSidonCardIcc n : ℝ) := by
  obtain ⟨C, hC, h⟩ := PaperLib.Int.exists_abs_maxSidonCardIcc_sub_sqrt_le
  exact ⟨C, hC, fun n hn ↦ (h n hn).1⟩

/-- Asymptotic $(1 - \varepsilon) n^{1 / 2} \le F_2(n)$ form of the Singer lower bound. -/
theorem exists_maxSidonCardIcc_ge_one_sub_mul_sqrt :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (1 - ε) * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (PaperLib.Int.maxSidonCardIcc n : ℝ) := by
  intro ε hε
  obtain ⟨C, hC, hsub⟩ := exists_maxSidonCardIcc_ge_sqrt_sub
  let M : ℕ := ⌈(C / ε) ^ 6⌉₊ + 1
  refine ⟨M, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (by omega : 1 ≤ M).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hN_gt : (C / ε) ^ 6 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈(C / ε) ^ 6⌉₊ ≤ n))
  have hsixth : C / ε ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hN_gt (by norm_num : (0 : ℝ) ≤ 1 / 6)
    have h2 := rpow_nat_mul_one_div' (x := C / ε) (by positivity) (d := 6) (by decide)
    norm_num at h2; rwa [h2] at h1
  have hCε : C ≤ ε * (n : ℝ) ^ (1 / 6 : ℝ) := ((div_le_iff₀ hε).mp hsixth).trans_eq (mul_comm _ _)
  have hpow : (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hmul : C * (n : ℝ) ^ (1 / 3 : ℝ) ≤ ε * (n : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      C * (n : ℝ) ^ (1 / 3 : ℝ) ≤ (ε * (n : ℝ) ^ (1 / 6 : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right hCε (by positivity)
      _ = ε * (n : ℝ) ^ (1 / 2 : ℝ) := by rw [mul_assoc, hpow]
  linarith [hsub n hn1]

/-- Sidon-Ramsey upper bound proved under standard Lean axioms:
$\mathrm{SR}(k) \le k^2 + 1.996 \, k^{3 / 2} + B k$ for all $k \ge 1$. -/
theorem sidonRamseyNumber_upper_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, 1 ≤ k →
      (sidonRamseyNumber k : ℝ) ≤
        (k : ℝ) ^ 2 + (1996 / 1000 : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) + B * (k : ℝ) := by
  obtain ⟨K, hK0, hF₂⟩ := exists_maxSidonCardIcc_le_sqrt_add_998_add_const
  let α : ℝ := 998 / 1000
  let α' : ℝ := 499 / 1000
  let C₁ : ℝ := max K 1
  have hC₁_ge1 : 1 ≤ C₁ := le_max_right K 1
  have hC₁_geK : K ≤ C₁ := le_max_left K 1
  have hC₁_pos : 0 < C₁ := by linarith
  let B : ℝ := 2 * C₁ + C₁ ^ 2 + (3 * C₁ + C₁ ^ 2) +
    6 * α' ^ 2 * (1 + C₁) + 4 * α' ^ 3 * (1 + Real.sqrt C₁) + α' ^ 4 + 1
  refine ⟨B, by positivity, fun k hk ↦ ?_⟩
  let n : ℕ := sidonRamseyNumber k - 1
  have hSR_ge3 : 3 ≤ sidonRamseyNumber k := by
    rw [← bhRamseyNumber_two_eq]; exact three_le_bhRamseyNumber (le_refl 2) hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by dsimp [n]; omega : 0 < n)
  let u : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hn_pos _
  have hu_sq : (n : ℝ) ^ (1 / 2 : ℝ) = u ^ 2 := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hu_4 : (n : ℝ) = u ^ 4 := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hpig : (n : ℝ) ≤ (k : ℝ) * (PaperLib.Int.maxSidonCardIcc n : ℝ) := by
    exact_mod_cast pred_sidonRamseyNumber_le_mul_maxSidonCardIcc k
  have hu4_le : u ^ 4 ≤ (k : ℝ) * (u ^ 2 + α * u + K) := by
    have hF := hF₂ n; rw [hu_sq] at hF; rw [← hu_4]
    exact hpig.trans (mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg k))
  have hquad_poly : (u - α') ^ 2 * (u ^ 2 + α * u + K) ≤ u ^ 4 + C₁ * (u ^ 2 + α * u + K) := by
    have h_id : (C₁ * (u ^ 2 + α * u + K) + u ^ 4) - (u - α') ^ 2 * (u ^ 2 + α * u + K) =
        (C₁ - K + 3 * α' ^ 2) * u ^ 2 + (C₁ * α + 2 * α' * K - 2 * α' ^ 3) * u +
          (C₁ - α' ^ 2) * K := by dsimp [α, α']; ring
    have hc1 : 0 ≤ C₁ - K + 3 * α' ^ 2 := by nlinarith
    have hc2 : 0 ≤ C₁ * α + 2 * α' * K - 2 * α' ^ 3 := by dsimp [α, α'] at *; nlinarith
    have hc3 : 0 ≤ (C₁ - α' ^ 2) * K := mul_nonneg (by dsimp [α']; nlinarith) hK0
    linarith [mul_nonneg hc1 (sq_nonneg u), mul_nonneg hc2 hu_pos.le]
  have hu_sub_sq : (u - α') ^ 2 ≤ (k : ℝ) + C₁ :=
    le_of_mul_le_mul_right (by linarith [hquad_poly, hu4_le])
      (by positivity : 0 < u ^ 2 + α * u + K)
  let r : ℝ := Real.sqrt ((k : ℝ) + C₁)
  have hr_sq : r ^ 2 = (k : ℝ) + C₁ := Real.sq_sqrt (by positivity)
  have hu_le_r : u ≤ r + α' := by linarith [Real.le_sqrt_of_sq_le hu_sub_sq]
  have hu4_r : (n : ℝ) ≤ r ^ 4 + 4 * α' * r ^ 3 + 6 * α' ^ 2 * r ^ 2 + 4 * α' ^ 3 * r + α' ^ 4 := by
    have h1 : u ^ 4 ≤ (r + α') ^ 4 := pow_le_pow_left₀ hu_pos.le hu_le_r 4
    linarith [hu_4, show (r + α') ^ 4 =
      r ^ 4 + 4 * α' * r ^ 3 + 6 * α' ^ 2 * r ^ 2 + 4 * α' ^ 3 * r + α' ^ 4 by ring]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hsqrt_k_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hsqrt_k_ge1 : 1 ≤ Real.sqrt (k : ℝ) := Real.one_le_sqrt.mpr hk1
  have hr_ub : r ≤ Real.sqrt (k : ℝ) + C₁ / (2 * Real.sqrt (k : ℝ)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h_id : (Real.sqrt (k : ℝ) + C₁ / (2 * Real.sqrt (k : ℝ))) ^ 2 =
        (k : ℝ) + C₁ + (C₁ / (2 * Real.sqrt (k : ℝ))) ^ 2 := by
      rw [add_sq, Real.sq_sqrt hk_pos.le]; field_simp [hsqrt_k_pos.ne']
    linarith [sq_nonneg (C₁ / (2 * Real.sqrt (k : ℝ)))]
  have hsqrt_k_le_k : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by nlinarith [Real.sq_sqrt hk_pos.le]
  have hinv_sqrt_le_k : 1 / Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
    rw [div_le_iff₀ hsqrt_k_pos]; nlinarith [hsqrt_k_ge1]
  have hk_32 : (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, rpow_one_add' hk_pos]; norm_num
  have hr3_le : r ^ 3 ≤ (k : ℝ) ^ (3 / 2 : ℝ) + ((3 / 2 : ℝ) * C₁ + C₁ ^ 2 / 2) * (k : ℝ) := by
    have hmul : r ^ 3 = ((k : ℝ) + C₁) * r := by rw [← hr_sq]; ring
    have hmul2 := mul_le_mul_of_nonneg_left hr_ub (by positivity : 0 ≤ (k : ℝ) + C₁)
    have hdiv : (k : ℝ) / Real.sqrt (k : ℝ) = Real.sqrt (k : ℝ) := by
      rw [div_eq_iff hsqrt_k_pos.ne', Real.mul_self_sqrt hk_pos.le]
    have h_exp : ((k : ℝ) + C₁) * (Real.sqrt (k : ℝ) + C₁ / (2 * Real.sqrt (k : ℝ))) =
        (k : ℝ) * Real.sqrt (k : ℝ) +
          (3 / 2 : ℝ) * C₁ * Real.sqrt (k : ℝ) + (C₁ ^ 2 / 2) * (1 / Real.sqrt (k : ℝ)) := by
      have hcalc : ((k : ℝ) + C₁) * (Real.sqrt (k : ℝ) + C₁ / (2 * Real.sqrt (k : ℝ))) =
          (k : ℝ) * Real.sqrt (k : ℝ) + (C₁ / 2) * ((k : ℝ) / Real.sqrt (k : ℝ)) +
            C₁ * Real.sqrt (k : ℝ) + (C₁ ^ 2 / 2) * (1 / Real.sqrt (k : ℝ)) := by ring
      rw [hcalc, hdiv]; ring
    have ht1 := mul_le_mul_of_nonneg_left hsqrt_k_le_k (by positivity : 0 ≤ (3 / 2 : ℝ) * C₁)
    have ht2 := mul_le_mul_of_nonneg_left hinv_sqrt_le_k (by positivity : 0 ≤ C₁ ^ 2 / 2)
    linarith [hmul, hmul2, h_exp, hk_32, ht1, ht2]
  have hr4_le : r ^ 4 ≤ (k : ℝ) ^ 2 + (2 * C₁ + C₁ ^ 2) * (k : ℝ) := by
    have h1 : r ^ 4 = ((k : ℝ) + C₁) ^ 2 := by rw [← hr_sq]; ring
    have h2 : C₁ ^ 2 ≤ C₁ ^ 2 * (k : ℝ) := le_mul_of_one_le_right (by positivity) hk1
    linarith [h1, show ((k : ℝ) + C₁) ^ 2 = (k : ℝ) ^ 2 + 2 * C₁ * (k : ℝ) + C₁ ^ 2 by ring]
  have hr2_le : r ^ 2 ≤ (1 + C₁) * (k : ℝ) := by
    linarith [hr_sq, le_mul_of_one_le_right hC₁_pos.le hk1]
  have hr_le : r ≤ (1 + Real.sqrt C₁) * (k : ℝ) := by
    have h1 : r ≤ Real.sqrt (k : ℝ) + Real.sqrt C₁ := by
      rw [Real.sqrt_le_left (by positivity)]
      have hsq : (Real.sqrt (k : ℝ) + Real.sqrt C₁) ^ 2 =
          (k : ℝ) + C₁ + 2 * (Real.sqrt (k : ℝ) * Real.sqrt C₁) := by
        rw [add_sq, Real.sq_sqrt hk_pos.le, Real.sq_sqrt hC₁_pos.le]; ring
      linarith [mul_nonneg (Real.sqrt_nonneg (k : ℝ)) (Real.sqrt_nonneg C₁)]
    linarith [le_mul_of_one_le_right (Real.sqrt_nonneg C₁) hk1]
  have hSR_eq : (sidonRamseyNumber k : ℝ) = (n : ℝ) + 1 := by
    exact_mod_cast (by dsimp [n]; omega : sidonRamseyNumber k = n + 1)
  have h_4α'_r3 : 4 * α' * r ^ 3 ≤
      (1996 / 1000 : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) + (3 * C₁ + C₁ ^ 2) * (k : ℝ) := by
    have h4α' : (1996 / 1000 : ℝ) = 4 * α' := by dsimp [α']; norm_num
    have h2 := mul_le_mul_of_nonneg_left hr3_le (by dsimp [α']; norm_num : (0 : ℝ) ≤ 4 * α')
    have h3 := mul_le_mul_of_nonneg_right (by dsimp [α']; norm_num : 4 * α' ≤ 2)
      (by positivity : 0 ≤ ((3 / 2 : ℝ) * C₁ + C₁ ^ 2 / 2) * (k : ℝ))
    linarith [h4α', show 2 * (((3 / 2 : ℝ) * C₁ + C₁ ^ 2 / 2) * (k : ℝ)) =
      (3 * C₁ + C₁ ^ 2) * (k : ℝ) by ring]
  have h_6α' := mul_le_mul_of_nonneg_left hr2_le (by positivity : 0 ≤ 6 * α' ^ 2)
  rw [← mul_assoc] at h_6α'
  have h_4α'3 := mul_le_mul_of_nonneg_left hr_le (by positivity : 0 ≤ 4 * α' ^ 3)
  rw [← mul_assoc] at h_4α'3
  have h_α'4 : α' ^ 4 ≤ α' ^ 4 * (k : ℝ) := le_mul_of_one_le_right (by positivity) hk1
  have h_sum := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hr4_le h_4α'_r3)
    h_6α') h_4α'3) h_α'4) hk1
  have h_rhs : ((k : ℝ) ^ 2 + (2 * C₁ + C₁ ^ 2) * (k : ℝ)) +
      ((1996 / 1000 : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) + (3 * C₁ + C₁ ^ 2) * (k : ℝ)) +
      6 * α' ^ 2 * (1 + C₁) * (k : ℝ) + 4 * α' ^ 3 * (1 + Real.sqrt C₁) * (k : ℝ) +
      α' ^ 4 * (k : ℝ) + (k : ℝ) =
      (k : ℝ) ^ 2 + (1996 / 1000 : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) + B * (k : ℝ) := by
    dsimp [B]; ring
  rw [h_rhs] at h_sum
  calc
    (sidonRamseyNumber k : ℝ) = (n : ℝ) + 1 := hSR_eq
    _ ≤ (r ^ 4 + 4 * α' * r ^ 3 + 6 * α' ^ 2 * r ^ 2 + 4 * α' ^ 3 * r + α' ^ 4) + 1 :=
        add_le_add_left hu4_r 1
    _ ≤ (k : ℝ) ^ 2 + (1996 / 1000 : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) + B * (k : ℝ) := h_sum

end TwoWindowVariance

end Papers.arxiv_2111_08076
