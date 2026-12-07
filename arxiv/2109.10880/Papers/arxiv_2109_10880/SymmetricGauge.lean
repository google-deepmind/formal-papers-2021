module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, Yimin Wei, "Generalized
   T-product Tensor Bernstein Bounds", arXiv:2109.10880, https://arxiv.org/abs/2109.10880.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Analysis.OperatorIdeal.SchattenHolder
import Mathlib.Analysis.MeanInequalities

/-!
# Symmetric Gauge Hölder Inequality, Strong Log-Majorization, and Convex Transfer

This module develops the symmetric gauge seminorm, strong log-majorization, and convex
majorization-transfer foundations used in `arXiv:2109.10880`:

1. **Symmetric gauge seminorms and Hölder inequality**: seminorm continuity on `Fin r → ℝ`,
   zero-or-strictly-positive dichotomy (`symmetricGauge_eq_zero_or_pos`), Fan dominance on
   unsorted nonnegative tuples (`symmetricGauge_le_of_weaklySubmajorizedBy`), and the two-vector
   and `n`-vector symmetric gauge Hölder inequalities (`symmetricGauge_holder_two`,
   `symmetricGauge_holder_finset`, `symmetricGauge_holder`).
2. **Strong log-majorization (`StrongLogMajorizedBy`)**: multiplicative prefix majorization with
   equal total product (`x ≺_{log} y`), preorder structure, and logarithmic characterization via
   additive majorization (`isLogMajorizedBy_iff_weaklySubmajorizedBy_log`,
   `strongLogMajorizedBy_iff_majorizedBy_log`).
3. **Convex and monotone-convex majorization transfer**: transfer of majorization and weak
   submajorization under convex and nondecreasing convex maps on intervals and `ℝ`
   (`majorizedBy_weaklySubmajorizedBy_comp_convex`,
   `majorizedBy_isWeaklyMajorizedBy_decSort_comp_convex`,
   `weaklySubmajorizedBy_comp_convex_monotone`, `isWeaklyMajorizedBy_comp_convex_monotone`).

## Main declarations

* `Papers.arxiv_2109_10880.symmetricGauge_eq_zero_or_pos`
* `Papers.arxiv_2109_10880.symmetricGauge_le_of_weaklySubmajorizedBy`
* `Papers.arxiv_2109_10880.symmetricGauge_holder_two`
* `Papers.arxiv_2109_10880.symmetricGauge_holder_finset`
* `Papers.arxiv_2109_10880.symmetricGauge_holder`
* `Papers.arxiv_2109_10880.StrongLogMajorizedBy`
* `Papers.arxiv_2109_10880.isLogMajorizedBy_iff_weaklySubmajorizedBy_log`
* `Papers.arxiv_2109_10880.strongLogMajorizedBy_iff_majorizedBy_log`
* `Papers.arxiv_2109_10880.majorizedBy_weaklySubmajorizedBy_comp_convex`
* `Papers.arxiv_2109_10880.weaklySubmajorizedBy_comp_convex_monotone`

## Source correspondence

Read against `TProd_Major_Ind_v3.tex` (`arXiv:2109.10880v2`):

* `\label{lma:Holder inquality for gauge function}`:
  `symmetricGauge_holder_two`, `symmetricGauge_holder_finset`, `symmetricGauge_holder`.
* `\label{sec:Majorization Basis}`:
  `StrongLogMajorizedBy`, `strongLogMajorizedBy_iff`, `strongLogMajorizedBy_iff_majorizedBy_log`.
* `\label{lma:Lemma 1 Gen Log Hiai}`: `majorizedBy_weaklySubmajorizedBy_comp_convex`,
  `majorizedBy_isWeaklyMajorizedBy_decSort_comp_convex`,
  `weaklySubmajorizedBy_comp_convex_monotone`, `isWeaklyMajorizedBy_comp_convex_monotone`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_10880

open Finset Function

/-! ### 1. Symmetric Gauge Seminorms and Gauge Hölder Inequality -/

section SymmetricGauge

private lemma pi_eq_sum_single {r : ℕ} (x : Fin r → ℝ) :
    x = ∑ j : Fin r, x j • Pi.single j (1 : ℝ) := by
  ext k
  classical
  simp [Pi.single_apply]

/-- Coordinatewise `ℓ¹` upper bound `ρ x ≤ ∑ j, |x j| * ρ (Pi.single j 1)` for a seminorm on
`Fin r → ℝ`. -/
theorem seminorm_le_sum_single {r : ℕ} (ρ : Seminorm ℝ (Fin r → ℝ)) (x : Fin r → ℝ) :
    ρ x ≤ ∑ j : Fin r, |x j| * ρ (Pi.single j 1) := by
  conv_lhs => rw [pi_eq_sum_single x]
  refine (map_sum_le_sum ρ univ fun j ↦ x j • Pi.single j (1 : ℝ)).trans (sum_le_sum fun j _ ↦ ?_)
  rw [map_smul_eq_mul ρ, Real.norm_eq_abs]

private lemma seminorm_le_const_mul_norm {r : ℕ} (ρ : Seminorm ℝ (Fin r → ℝ)) (x : Fin r → ℝ) :
    ρ x ≤ (∑ j : Fin r, ρ (Pi.single j 1)) * ‖x‖ := by
  refine (seminorm_le_sum_single ρ x).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun j _ ↦ ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.norm_eq_abs (x j) ▸ norm_le_pi_norm x j)
    (apply_nonneg ρ _)

/-- Every `ℝ`-seminorm on `Fin r → ℝ` is continuous. -/
theorem continuous_seminorm_fin {r : ℕ} (ρ : Seminorm ℝ (Fin r → ℝ)) :
    Continuous (ρ : (Fin r → ℝ) → ℝ) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  set C := ∑ j : Fin r, ρ (Pi.single j 1)
  have hCpos : 0 < C + 1 :=
    add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ ↦ apply_nonneg ρ _) zero_lt_one
  refine ⟨ε / (C + 1), div_pos hε hCpos, fun y hxy ↦ ?_⟩
  have habs_le : |ρ y - ρ x| ≤ ρ (y - x) := by
    refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · have h1 := map_add_le_add ρ (y - x) x
      rw [sub_add_cancel] at h1
      linarith
    · have h1 := map_add_le_add ρ (x - y) y
      rw [sub_add_cancel, ← neg_sub y x, map_neg_eq_map] at h1
      linarith
  have hsub : |ρ y - ρ x| ≤ (C + 1) * dist y x := calc
    |ρ y - ρ x| ≤ ρ (y - x) := habs_le
    _ ≤ C * ‖y - x‖ := seminorm_le_const_mul_norm ρ (y - x)
    _ ≤ (C + 1) * ‖y - x‖ := by nlinarith [norm_nonneg (y - x)]
    _ = (C + 1) * dist y x := by rw [dist_eq_norm]
  rw [Real.dist_eq]
  exact lt_of_le_of_lt hsub ((lt_div_iff₀' hCpos).mp hxy)

private lemma symmetricGauge_single_eq {r : ℕ} {ρ : Seminorm ℝ (Fin r → ℝ)}
    (hρ : ρ.IsSymmetricGauge) (i j : Fin r) :
    ρ (Pi.single i 1) = ρ (Pi.single j 1) := by
  have hperm : (Pi.single i (1 : ℝ) ∘ Equiv.swap i j) = Pi.single j (1 : ℝ) := by
    ext k
    rcases eq_or_ne k j with rfl | hkj
    · simp
    · rcases eq_or_ne k i with rfl | hki
      · simp [hkj, hkj.symm]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]
  rw [← hperm, hρ.map_comp_perm]

/-- A symmetric gauge seminorm on `Fin r → ℝ` is either identically zero or strictly positive on
every nonzero tuple. -/
theorem symmetricGauge_eq_zero_or_pos {r : ℕ} {ρ : Seminorm ℝ (Fin r → ℝ)}
    (hρ : ρ.IsSymmetricGauge) :
    (∀ x : Fin r → ℝ, ρ x = 0) ∨ (∀ x : Fin r → ℝ, x ≠ 0 → 0 < ρ x) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact Or.inl fun x ↦ by rw [Subsingleton.elim x 0, map_zero]
  · set i₀ : Fin r := ⟨0, hr⟩
    rcases (apply_nonneg ρ (Pi.single i₀ 1)).eq_or_lt with hc0 | hcpos
    · refine Or.inl fun x ↦ le_antisymm ?_ (apply_nonneg ρ x)
      refine (seminorm_le_sum_single ρ x).trans ?_
      simp [fun j ↦ symmetricGauge_single_eq hρ j i₀, ← hc0]
    · refine Or.inr fun x hx ↦ ?_
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx
      have hpos : 0 < |x j₀| * ρ (Pi.single j₀ 1) :=
        mul_pos (abs_pos.mpr hj₀) (symmetricGauge_single_eq hρ i₀ j₀ ▸ hcpos)
      have hle : |(|x j₀| • Pi.single j₀ (1 : ℝ))| ≤ |x| := fun k ↦ by
        rcases eq_or_ne k j₀ with rfl | hk
        · simp
        · simp [Pi.single_eq_of_ne hk]
      have hdom := hρ.apply_le_of_abs_le hle
      rw [map_smul_eq_mul ρ, Real.norm_eq_abs, abs_abs] at hdom
      exact hpos.trans_le hdom

/-- **Fan dominance on unsorted nonnegative tuples**: if `0 ≤ x`, `x ≺_w y`, and `ρ` is a
symmetric gauge seminorm, then `ρ x ≤ ρ y`. -/
theorem symmetricGauge_le_of_weaklySubmajorizedBy {r : ℕ} {ρ : Seminorm ℝ (Fin r → ℝ)}
    (hρ : ρ.IsSymmetricGauge) {x y : Fin r → ℝ}
    (hx : 0 ≤ x) (hxy : TauCeti.WeaklySubmajorizedBy x y) :
    ρ x ≤ ρ y := by
  have hx_perm : ρ (TauCeti.decSort x) = ρ x := by
    rw [TauCeti.decSort_eq_comp_sortDesc, hρ.map_comp_perm]
  have hy_perm : ρ (TauCeti.decSort y) = ρ y := by
    rw [TauCeti.decSort_eq_comp_sortDesc, hρ.map_comp_perm]
  have hx_nonneg : 0 ≤ TauCeti.decSort x := fun j ↦ by
    rw [TauCeti.decSort_eq_comp_sortDesc]
    exact hx ((Tuple.sortDesc x) j)
  rw [← hx_perm, ← hy_perm]
  exact hρ.apply_le_of_prefixSum_le (TauCeti.decSort_antitone x) hx_nonneg
    (TauCeti.weaklySubmajorizedBy_def.mp hxy)

private lemma symmetricGauge_holder_finset_pos {ι : Type*} {s : Finset ι} {r : ℕ}
    {ρ : Seminorm ℝ (Fin r → ℝ)} (hρ : ρ.IsSymmetricGauge) {b : ι → Fin r → ℝ}
    (hb : ∀ i ∈ s, ∀ j, 0 ≤ b i j) {α : ι → ℝ} (hα : ∀ i ∈ s, 0 < α i)
    (hsum : ∑ i ∈ s, α i = 1) :
    ρ (fun j : Fin r ↦ ∏ i ∈ s, (b i j) ^ (α i)) ≤ ∏ i ∈ s, (ρ (b i)) ^ (α i) := by
  classical
  have hs_ne : s.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hsum
    exact zero_ne_one hsum
  rcases symmetricGauge_eq_zero_or_pos hρ with hzero | hpos
  · obtain ⟨i₀, hi₀⟩ := hs_ne
    rw [hzero, prod_eq_zero hi₀]
    rw [hzero (b i₀), Real.zero_rpow (hα i₀ hi₀).ne']
  · by_cases hb0 : ∃ i ∈ s, b i = 0
    · rcases hb0 with ⟨i₀, hi₀, hbi₀⟩
      have hprod0 : (fun j : Fin r ↦ ∏ i ∈ s, (b i j) ^ (α i)) = 0 := by
        ext j
        exact prod_eq_zero hi₀ (by simp [hbi₀, Real.zero_rpow (hα i₀ hi₀).ne'])
      rw [hprod0, map_zero]
      exact prod_nonneg fun i _ ↦ Real.rpow_nonneg (apply_nonneg ρ (b i)) (α i)
    · push Not at hb0
      have hρb_pos : ∀ i ∈ s, 0 < ρ (b i) := fun i hi ↦ hpos (b i) (hb0 i hi)
      set P : ℝ := ∏ i ∈ s, (ρ (b i)) ^ (α i)
      have hP_pos : 0 < P :=
        prod_pos fun i hi ↦ Real.rpow_pos_of_pos (hρb_pos i hi) (α i)
      set u : ι → Fin r → ℝ := fun i ↦ (ρ (b i))⁻¹ • b i
      have hu_nonneg : ∀ i ∈ s, ∀ j, 0 ≤ u i j := fun i hi j ↦
        mul_nonneg (inv_nonneg.mpr (hρb_pos i hi).le) (hb i hi j)
      have hρu : ∀ i ∈ s, ρ (u i) = 1 := fun i hi ↦ by
        rw [map_smul_eq_mul ρ, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hρb_pos i hi)),
          inv_mul_cancel₀ (hρb_pos i hi).ne']
      have hpointwise : ∀ j : Fin r,
          P⁻¹ * (∏ i ∈ s, (b i j) ^ (α i)) ≤ (∑ i ∈ s, α i • u i) j := fun j ↦ by
        have hfactor : P⁻¹ * (∏ i ∈ s, (b i j) ^ (α i)) = ∏ i ∈ s, (u i j) ^ (α i) := by
          rw [← prod_inv_distrib, ← prod_mul_distrib]
          refine prod_congr rfl fun i hi ↦ ?_
          dsimp only [u, Pi.smul_apply, smul_eq_mul]
          rw [Real.mul_rpow (inv_nonneg.mpr (hρb_pos i hi).le) (hb i hi j),
            Real.inv_rpow (hρb_pos i hi).le (α i)]
        rw [hfactor]
        simpa [sum_apply] using Real.geom_mean_le_arith_mean_weighted s α (fun i ↦ u i j)
          (fun i hi ↦ (hα i hi).le) hsum (fun i hi ↦ hu_nonneg i hi j)
      have habs : |P⁻¹ • (fun j : Fin r ↦ ∏ i ∈ s, (b i j) ^ (α i))| ≤
          |∑ i ∈ s, α i • u i| := fun j ↦ by
        have h1 : 0 ≤ P⁻¹ * ∏ i ∈ s, (b i j) ^ (α i) :=
          mul_nonneg (inv_nonneg.mpr hP_pos.le)
            (prod_nonneg fun i hi ↦ Real.rpow_nonneg (hb i hi j) (α i))
        have h2 : 0 ≤ (∑ i ∈ s, α i • u i) j := h1.trans (hpointwise j)
        rw [Pi.abs_apply, Pi.abs_apply, Pi.smul_apply, smul_eq_mul, abs_of_nonneg h1,
          abs_of_nonneg h2]
        exact hpointwise j
      have hgauge : P⁻¹ * ρ (fun j : Fin r ↦ ∏ i ∈ s, (b i j) ^ (α i)) ≤ 1 := calc
        P⁻¹ * ρ (fun j : Fin r ↦ ∏ i ∈ s, (b i j) ^ (α i))
            = ρ (P⁻¹ • (fun j : Fin r ↦ ∏ i ∈ s, (b i j) ^ (α i))) := by
              rw [map_smul_eq_mul ρ, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hP_pos)]
        _ ≤ ρ (∑ i ∈ s, α i • u i) := hρ.apply_le_of_abs_le habs
        _ ≤ ∑ i ∈ s, ρ (α i • u i) := map_sum_le_sum ρ s fun i ↦ α i • u i
        _ = ∑ i ∈ s, α i * ρ (u i) := sum_congr rfl fun i hi ↦ by
              rw [map_smul_eq_mul ρ, Real.norm_eq_abs, abs_of_pos (hα i hi)]
        _ = 1 := by
              rw [sum_congr rfl fun i hi ↦ by rw [hρu i hi, mul_one]]
              exact hsum
      exact (inv_mul_le_iff₀ hP_pos).mp hgauge |>.trans_eq (mul_one P)

/-- **Finite-set symmetric gauge Hölder inequality**: for any symmetric gauge seminorm `ρ` on
`Fin r → ℝ`, nonnegative vectors `b i`, and nonnegative weights `α i` summing to `1` over `s`,
the gauge of the coordinatewise weighted geometric mean is at most the weighted geometric mean of
the gauges. -/
theorem symmetricGauge_holder_finset {ι : Type*} {s : Finset ι} {r : ℕ}
    {ρ : Seminorm ℝ (Fin r → ℝ)} (hρ : ρ.IsSymmetricGauge) {b : ι → Fin r → ℝ}
    (hb : ∀ i ∈ s, ∀ j, 0 ≤ b i j) {α : ι → ℝ} (hα : ∀ i ∈ s, 0 ≤ α i)
    (hsum : ∑ i ∈ s, α i = 1) :
    ρ (fun j : Fin r ↦ ∏ i ∈ s, (b i j) ^ (α i)) ≤ ∏ i ∈ s, (ρ (b i)) ^ (α i) := by
  classical
  set t := s.filter fun i ↦ 0 < α i
  have hzero_off : ∀ i ∈ s, i ∉ t → α i = 0 := fun i hi hit ↦ by
    have hnot : ¬ 0 < α i := fun hpos ↦ hit (mem_filter.mpr ⟨hi, hpos⟩)
    linarith [hα i hi]
  have hsum_t : ∑ i ∈ t, α i = 1 := by
    rw [← hsum]
    exact sum_subset (filter_subset _ s) hzero_off
  have hprod_lhs : (fun j : Fin r ↦ ∏ i ∈ s, (b i j) ^ (α i)) =
      fun j : Fin r ↦ ∏ i ∈ t, (b i j) ^ (α i) := by
    ext j
    exact (prod_subset (filter_subset _ s) fun i hi hit ↦ by simp [hzero_off i hi hit]).symm
  have hprod_rhs : (∏ i ∈ s, (ρ (b i)) ^ (α i)) = ∏ i ∈ t, (ρ (b i)) ^ (α i) :=
    (prod_subset (filter_subset _ s) fun i hi hit ↦ by simp [hzero_off i hi hit]).symm
  rw [hprod_lhs, hprod_rhs]
  exact symmetricGauge_holder_finset_pos hρ (fun i hi ↦ hb i (mem_filter.mp hi).1)
    (fun i hi ↦ (mem_filter.mp hi).2) hsum_t

/-- **Two-vector symmetric gauge Hölder inequality**: for nonnegative tuples `b₁, b₂ : Fin r → ℝ`
and nonnegative weights `α₁ + α₂ = 1`, `ρ (b₁ ^ α₁ * b₂ ^ α₂) ≤ ρ b₁ ^ α₁ * ρ b₂ ^ α₂`. -/
theorem symmetricGauge_holder_two {r : ℕ} {ρ : Seminorm ℝ (Fin r → ℝ)}
    (hρ : ρ.IsSymmetricGauge) {b₁ b₂ : Fin r → ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1) :
    ρ (fun j : Fin r ↦ b₁ j ^ α₁ * b₂ j ^ α₂) ≤ ρ b₁ ^ α₁ * ρ b₂ ^ α₂ := by
  have h := symmetricGauge_holder_finset (s := (univ : Finset (Fin 2))) hρ
    (b := ![b₁, b₂]) (α := ![α₁, α₂])
    (fun i _ j ↦ by fin_cases i <;> [exact hb₁ j; exact hb₂ j])
    (fun i _ ↦ by fin_cases i <;> [exact hα₁; exact hα₂])
    (by simpa [Fin.sum_univ_two] using hsum)
  simpa [Fin.prod_univ_two] using h

/-- **Multivariate symmetric gauge Hölder inequality**: for `n` nonnegative vectors
`b i : Fin r → ℝ` and positive weights `α : Fin n → ℝ` summing to `1`,
`ρ (fun j ↦ ∏ i, (b i j) ^ (α i)) ≤ ∏ i, (ρ (b i)) ^ (α i)`. -/
theorem symmetricGauge_holder {n r : ℕ} {ρ : Seminorm ℝ (Fin r → ℝ)}
    (hρ : ρ.IsSymmetricGauge) {b : Fin n → Fin r → ℝ} (hb : ∀ i j, 0 ≤ b i j)
    {α : Fin n → ℝ} (hα : ∀ i, 0 < α i) (hsum : ∑ i : Fin n, α i = 1) :
    ρ (fun j : Fin r ↦ ∏ i : Fin n, (b i j) ^ (α i)) ≤ ∏ i : Fin n, (ρ (b i)) ^ (α i) :=
  symmetricGauge_holder_finset hρ (fun i _ j ↦ hb i j) (fun i _ ↦ (hα i).le) hsum

end SymmetricGauge

/-! ### 2. Strong Log-Majorization Predicate (`StrongLogMajorizedBy`) -/

section StrongLogMajorization

/-- **Strong log-majorization** (`x ≺_{log} y`) on antitone nonnegative real tuples `Fin r → ℝ`:
weak log-majorization (`TauCeti.IsLogMajorizedBy x y`) together with equality of full products
`∏ j, x j = ∏ j, y j`. -/
def StrongLogMajorizedBy {r : ℕ} (x y : Fin r → ℝ) : Prop :=
  TauCeti.IsLogMajorizedBy x y ∧ (∏ j : Fin r, x j) = ∏ j : Fin r, y j

theorem strongLogMajorizedBy_def {r : ℕ} {x y : Fin r → ℝ} :
    StrongLogMajorizedBy x y ↔
      TauCeti.IsLogMajorizedBy x y ∧ (∏ j : Fin r, x j) = ∏ j : Fin r, y j := by
  rw [StrongLogMajorizedBy]

@[simp]
theorem strongLogMajorizedBy_iff {r : ℕ} {x y : Fin r → ℝ} :
    StrongLogMajorizedBy x y ↔
      TauCeti.IsLogMajorizedBy x y ∧ (∏ j : Fin r, x j) = ∏ j : Fin r, y j :=
  strongLogMajorizedBy_def

namespace StrongLogMajorizedBy

variable {r : ℕ} {x y z : Fin r → ℝ}

/-- Weak log-majorization projection from `StrongLogMajorizedBy x y`. -/
theorem isLogMajorizedBy (h : StrongLogMajorizedBy x y) : TauCeti.IsLogMajorizedBy x y := h.1

/-- Equality of full products from `StrongLogMajorizedBy x y`. -/
theorem prod_eq (h : StrongLogMajorizedBy x y) : (∏ j : Fin r, x j) = ∏ j : Fin r, y j := h.2

/-- Left antitonicity from `StrongLogMajorizedBy x y`. -/
theorem antitone_left (h : StrongLogMajorizedBy x y) : Antitone x := h.1.antitone_left

/-- Right antitonicity from `StrongLogMajorizedBy x y`. -/
theorem antitone_right (h : StrongLogMajorizedBy x y) : Antitone y := h.1.antitone_right

/-- Left nonnegativity from `StrongLogMajorizedBy x y`. -/
theorem nonneg_left (h : StrongLogMajorizedBy x y) : 0 ≤ x := h.1.nonneg_left

/-- Right nonnegativity from `StrongLogMajorizedBy x y`. -/
theorem nonneg_right (h : StrongLogMajorizedBy x y) : 0 ≤ y := h.1.nonneg_right

/-- Prefix-product bound at cutoff `k` from `StrongLogMajorizedBy x y`. -/
theorem prod_le (h : StrongLogMajorizedBy x y) (k : ℕ) :
    (∏ j : Fin r with j.val < k, x j) ≤ ∏ j : Fin r with j.val < k, y j :=
  h.1.prod_le k

/-- Reflexivity of `StrongLogMajorizedBy` on antitone nonnegative tuples. -/
theorem refl (hx : Antitone x) (hx0 : 0 ≤ x) : StrongLogMajorizedBy x x :=
  ⟨TauCeti.IsLogMajorizedBy.refl hx hx0, rfl⟩

/-- Transitivity of `StrongLogMajorizedBy`. -/
@[trans]
theorem trans (hxy : StrongLogMajorizedBy x y) (hyz : StrongLogMajorizedBy y z) :
    StrongLogMajorizedBy x z :=
  ⟨hxy.isLogMajorizedBy.trans hyz.isLogMajorizedBy, hxy.prod_eq.trans hyz.prod_eq⟩

end StrongLogMajorizedBy

/-- If `x` is antitone and strictly positive, then `Real.log ∘ x` is antitone. -/
theorem antitone_log_comp_of_pos {r : ℕ} {x : Fin r → ℝ}
    (hx : Antitone x) (hx_pos : ∀ j, 0 < x j) :
    Antitone (Real.log ∘ x) :=
  fun _ _ hij ↦ Real.log_le_log (hx_pos _) (hx hij)

/-- On strictly positive antitone tuples, weak log-majorization is equivalent to additive weak
submajorization of coordinatewise logarithms. -/
theorem isLogMajorizedBy_iff_weaklySubmajorizedBy_log {r : ℕ} {x y : Fin r → ℝ}
    (hx : Antitone x) (hy : Antitone y) (hx_pos : ∀ j, 0 < x j) (hy_pos : ∀ j, 0 < y j) :
    TauCeti.IsLogMajorizedBy x y ↔ TauCeti.WeaklySubmajorizedBy (Real.log ∘ x) (Real.log ∘ y) := by
  rw [TauCeti.isLogMajorizedBy_iff, TauCeti.weaklySubmajorizedBy_def]
  have hx_dec : TauCeti.decSort (Real.log ∘ x) = Real.log ∘ x :=
    TauCeti.decSort_eq_self_of_antitone (antitone_log_comp_of_pos hx hx_pos)
  have hy_dec : TauCeti.decSort (Real.log ∘ y) = Real.log ∘ y :=
    TauCeti.decSort_eq_self_of_antitone (antitone_log_comp_of_pos hy hy_pos)
  rw [hx_dec, hy_dec]
  refine ⟨fun h k ↦ ?_, fun h ↦ ⟨hx, hy, fun j ↦ (hx_pos j).le, fun j ↦ (hy_pos j).le, fun k ↦ ?_⟩⟩
  · rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def, ← Real.exp_le_exp, Real.exp_sum, Real.exp_sum]
    simpa only [comp_apply, Real.exp_log (hx_pos _), Real.exp_log (hy_pos _)] using h.2.2.2.2 k
  · have hk := Real.exp_le_exp.mpr (h k)
    rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def, Real.exp_sum, Real.exp_sum] at hk
    simpa only [comp_apply, Real.exp_log (hx_pos _), Real.exp_log (hy_pos _)] using hk

/-- On strictly positive antitone tuples, strong log-majorization is equivalent to additive
majorization of coordinatewise logarithms. -/
theorem strongLogMajorizedBy_iff_majorizedBy_log {r : ℕ} {x y : Fin r → ℝ}
    (hx : Antitone x) (hy : Antitone y) (hx_pos : ∀ j, 0 < x j) (hy_pos : ∀ j, 0 < y j) :
    StrongLogMajorizedBy x y ↔ TauCeti.MajorizedBy (Real.log ∘ x) (Real.log ∘ y) := by
  rw [strongLogMajorizedBy_iff,
    isLogMajorizedBy_iff_weaklySubmajorizedBy_log hx hy hx_pos hy_pos,
    TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  refine and_congr_right' ?_
  have hexpx : Real.exp (∑ i : Fin r, (Real.log ∘ x) i) = ∏ i : Fin r, x i := by
    rw [Real.exp_sum]
    exact prod_congr rfl fun i _ ↦ Real.exp_log (hx_pos i)
  have hexpy : Real.exp (∑ i : Fin r, (Real.log ∘ y) i) = ∏ i : Fin r, y i := by
    rw [Real.exp_sum]
    exact prod_congr rfl fun i _ ↦ Real.exp_log (hy_pos i)
  rw [← hexpx, ← hexpy, Real.exp_eq_exp]

end StrongLogMajorization

/-! ### 3. Convex and Monotone-Convex Majorization Transfer -/

section ConvexTransfer

/-- **Convex transfer for majorization**: if `x ≺ y` and `f` is convex on a set `s` containing
all coordinates of `y`, then `x` also takes values in `s` and `f ∘ x ≺_w f ∘ y`. -/
theorem majorizedBy_weaklySubmajorizedBy_comp_convex {r : ℕ} {x y : Fin r → ℝ}
    {s : Set ℝ} {f : ℝ → ℝ} (hxy : TauCeti.MajorizedBy x y) (hf : ConvexOn ℝ s f)
    (hy : ∀ j, y j ∈ s) :
    (∀ j, x j ∈ s) ∧ TauCeti.WeaklySubmajorizedBy (f ∘ x) (f ∘ y) :=
  ⟨hxy.mem_of_convex hf.1 hy, hxy.weaklySubmajorizedBy_comp_convexOn hf hy⟩

/-- **Nonnegative convex transfer for majorization on `[0, ∞)`**: if `x ≺ y`, `0 ≤ y`, and
`f : ℝ → ℝ` is convex and nonnegative on `[0, ∞)`, then the decreasing rearrangements satisfy
`TauCeti.IsWeaklyMajorizedBy (TauCeti.decSort (f ∘ x)) (TauCeti.decSort (f ∘ y))`. -/
theorem majorizedBy_isWeaklyMajorizedBy_decSort_comp_convex {r : ℕ} {x y : Fin r → ℝ}
    {f : ℝ → ℝ} (hxy : TauCeti.MajorizedBy x y) (hy : 0 ≤ y)
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf_nonneg : ∀ t, 0 ≤ t → 0 ≤ f t) :
    TauCeti.IsWeaklyMajorizedBy (TauCeti.decSort (f ∘ x)) (TauCeti.decSort (f ∘ y)) := by
  obtain ⟨hx_mem, hsub⟩ := majorizedBy_weaklySubmajorizedBy_comp_convex hxy hf hy
  rw [TauCeti.isWeaklyMajorizedBy_iff_weaklySubmajorizedBy]
  refine ⟨TauCeti.decSort_antitone _, TauCeti.decSort_antitone _, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · rw [TauCeti.decSort_eq_comp_sortDesc]
    exact hf_nonneg _ (hx_mem _)
  · rw [TauCeti.decSort_eq_comp_sortDesc]
    exact hf_nonneg _ (hy _)
  · rw [TauCeti.weaklySubmajorizedBy_def,
      TauCeti.decSort_eq_self_of_antitone (TauCeti.decSort_antitone _),
      TauCeti.decSort_eq_self_of_antitone (TauCeti.decSort_antitone _)]
    exact TauCeti.weaklySubmajorizedBy_def.mp hsub

/-- **Monotone-convex transfer for weak submajorization**: if `x ≺_w y` and `f` is convex and
nondecreasing on a set `s` containing all coordinates of `x` and `y`, then `f ∘ x ≺_w f ∘ y`. -/
theorem weaklySubmajorizedBy_comp_convex_monotone {r : ℕ} {x y : Fin r → ℝ}
    {s : Set ℝ} {f : ℝ → ℝ} (hxy : TauCeti.WeaklySubmajorizedBy x y)
    (hf : ConvexOn ℝ s f) (hmono : MonotoneOn f s) (hx : ∀ j, x j ∈ s) (hy : ∀ j, y j ∈ s) :
    TauCeti.WeaklySubmajorizedBy (f ∘ x) (f ∘ y) :=
  hxy.comp_convexOn_mono hf hmono hx hy

/-- **Monotone-convex transfer for sorted nonnegative weak majorization on `[0, ∞)`**: if
`TauCeti.IsWeaklyMajorizedBy x y` and `f` is convex, nondecreasing, and nonnegative on `[0, ∞)`,
then `TauCeti.IsWeaklyMajorizedBy (f ∘ x) (f ∘ y)`. -/
theorem isWeaklyMajorizedBy_comp_convex_monotone {r : ℕ} {x y : Fin r → ℝ} {f : ℝ → ℝ}
    (hxy : TauCeti.IsWeaklyMajorizedBy x y) (hf : ConvexOn ℝ (Set.Ici 0) f)
    (hmono : MonotoneOn f (Set.Ici 0)) (hf_nonneg : ∀ t, 0 ≤ t → 0 ≤ f t) :
    TauCeti.IsWeaklyMajorizedBy (f ∘ x) (f ∘ y) := by
  rw [TauCeti.isWeaklyMajorizedBy_iff_weaklySubmajorizedBy] at hxy ⊢
  rcases hxy with ⟨hx_anti, hy_anti, hx0, hy0, hsub⟩
  refine ⟨fun i j hij ↦ hmono (hx0 j) (hx0 i) (hx_anti hij),
    fun i j hij ↦ hmono (hy0 j) (hy0 i) (hy_anti hij),
    fun j ↦ hf_nonneg _ (hx0 j), fun j ↦ hf_nonneg _ (hy0 j),
    hsub.comp_convexOn_mono hf hmono hx0 hy0⟩

end ConvexTransfer

end Papers.arxiv_2109_10880
