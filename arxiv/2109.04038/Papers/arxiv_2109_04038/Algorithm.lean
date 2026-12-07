module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carl A. Wesolowski, Jane Alcorn, Geoffrey
   T. Tucker, "A series acceleration algorithm for the gamma-Pareto (type I) convolution and
   related functions of interest for pharmacokinetics", arXiv:2109.04038,
   https://arxiv.org/abs/2109.04038, DOI: https://doi.org/10.1007/s10928-021-09779-4. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.MultivariatePareto
public import Papers.arxiv_2109_04038.LongTime

import Papers.arxiv_2109_04038.ShortTime

/-!
# Series Acceleration Algorithm, Error Bounds, Errata Disproofs, and Pareto II Bridge

Formalization of the Mathematica short-time, long-time, and combined gamma–Pareto type I
convolution (GPC) routines, truncation error bounds, standard-Lean-axioms disproofs of two
Mathematica source-code errata, and the Pareto Type II / Lomax density comparison from Carl A.
Wesolowski, Jane Alcorn, and Geoffrey T. Tucker, *A series acceleration algorithm for the
gamma-Pareto (type I) convolution and related functions of interest for pharmacokinetics*
(`arXiv:2109.04038v2`), proved in Lean with standard Lean axioms.

## Main declarations

* **Part A: Mathematica routines (`gpcshort`, `gpcsetup`, `gpclong`, `gpcslow`, `gpc`)**:
  - `gpcDefaultTol`, `gpcDefaultTol_def`, `gpcDefaultTol_pos`: `10 ^ (-65 : ℤ)` precision target.
  - `gpcShortConscale`, `gpcShortTarget`, `gpcShortStorageBuggy`, `gpcShortStorage`,
    `hasSum_gpcShortStorage`: short-time scale factor, stopping threshold, literal buggy
    `-conscale` storage array, repaired `+conscale` storage array, and exact series sum.
  - `exists_abs_gpcShortTerm_le`, `gpcShortStopIndex`, `abs_gpcShortTerm_stopIndex_le`,
    `abs_gpcShortStorage_stopIndex_le`, `lt_abs_gpcShortTerm_of_lt_stopIndex`: short-time stopping
    index corresponding to the `While[Abs[Sow[...]] > target, k++]` loop.
  - `gpcSlowBuggy`, `gpcSlowRepaired`, `gpcSlowBuggy_eq_neg_gpcSlowRepaired`: literal and repaired
    short-time routines.
  - `gpcLongConscale`, `gpcLongAsymptote`, `gpcLongAsymptote_eq`, `exists_abs_gpcLongTermReg_le`,
    `exists_abs_gpcLongTerm_le`, `gpcLongStopIndexReg`, `gpcLongStopIndex`, `gpcLongAlgReg`,
    `gpcLongAlg`, `gpcLongAlg_eq_gpcLongAlgReg`, `gpcAlgBuggy`, `gpcAlgRepaired`: long-time
    asymptote, stopping indices, regularized and unregularized long-time routines, and combined
    algorithms.
* **Part B: Repaired truncation error bounds**:
  - `abs_gpcSlowRepaired_sub_gammaParetoConv_le`,
    `abs_gpcSlowRepaired_sub_gammaParetoConv_le_tol`: alternating-series truncation error bounds
    for `gpcSlowRepaired`.
  - `abs_gpcLongAlgReg_sub_gammaParetoConv_le`: geometric tail truncation error bound
    `r / (1 - r) * tol` (`r = β / t + b * β`) for `gpcLongAlgReg`.
  - `abs_gpcAlgRepaired_sub_gammaParetoConv_le_max_tol`: global `≤ tol` accuracy guarantee across
    all `t : ℝ`.
* **Part C: Standard-Lean-axioms disproofs of source discrepancies**:
  - `gpcSlowBuggy_lt_zero`, `gpcSlowBuggy_ne_gammaParetoConv`, `gpcAlgBuggy_lt_zero`,
    `gpcAlgBuggy_ne_gammaParetoConv`, `gpcAlgBuggy_dog1_lt_zero`,
    `gpcAlgBuggy_dog1_ne_gammaParetoConv`: disproofs of the literal `-conscale` short-time code.
  - `IsValueArgmax`, `IsAbsArgmax`, `isAbsArgmax_gpcShortStorageBuggy_zero`,
    `not_isValueArgmax_gpcShortStorageBuggy_zero`,
    `not_isValueArgmax_gpcShortStorageBuggy_dog1_zero`, `isAbsArgmax_gpcShortStorage_one`,
    `not_isValueArgmax_gpcShortStorage_one`: disproofs showing `Ordering[storage, -1]` need not
    select the maximum-magnitude index `Ordering[Abs[storage], -1]` even after fixing `-conscale`.
* **Part D: Pareto II / Lomax bridge**:
  - `paretoTypeIIPDFReal_zero_eq_probabilityTheory`, `lomaxPDFReal_eq_probabilityTheory`,
    `lomaxPDFReal_zero_ne_probabilityTheory`: agreement away from `t = 0` and convention mismatch
    at `t = 0`.

## Source correspondence

* `New_GPC_algorithm_accepted_pdflatex.tex` (`arXiv:2109.04038v2`):
  - Appendix Subsection `` (lines 651–705): `gpcDefaultTol`, `gpcShortConscale`,
    `gpcShortTarget`, `gpcShortStorageBuggy`, `gpcShortStorage`, `gpcShortStopIndex`,
    `gpcSlowBuggy`, `gpcSlowRepaired`, `gpcLongConscale`, `gpcLongAsymptote`,
    `gpcLongStopIndexReg`, `gpcLongStopIndex`, `gpcLongAlgReg`, `gpcLongAlg`, `gpcAlgBuggy`,
    `gpcAlgRepaired`.
  - Precision-selection prose (`Ordering[storage, -1][[1]] - 1`, line 495) and Fig. 3a:
    `IsValueArgmax`, `IsAbsArgmax`, `isAbsArgmax_gpcShortStorageBuggy_zero`,
    `not_isValueArgmax_gpcShortStorageBuggy_zero`,
    `not_isValueArgmax_gpcShortStorageBuggy_dog1_zero`, `isAbsArgmax_gpcShortStorage_one`,
    `not_isValueArgmax_gpcShortStorage_one`.
  - Background Eqs. (2)–(4) and Footnote 4: `paretoTypeIIPDFReal_zero_eq_probabilityTheory`,
    `lomaxPDFReal_eq_probabilityTheory`, `lomaxPDFReal_zero_ne_probabilityTheory`.

## Formalization Notes

* **Spurious minus sign `-conscale` in `gpcshort` (``, line 669)**: the printed code
  sets `storage = -conscale * First@Last@Reap@While[...]`, whereas `conscale > 0` already carries
  the positive density prefactor (`Eq. (9)`, `outmax = conscale ...` on line 672, and Fig. 3a).
  Whenever `b * (t - β) ≤ 1` (`β < t < 4 * β`), every finite alternating partial sum of
  `gpcShortStorage` is strictly positive, forcing `gpcSlowBuggy < 0 < gammaParetoConv`
  (`gpcSlowBuggy_lt_zero`, `gpcSlowBuggy_ne_gammaParetoConv`, `gpcAlgBuggy_dog1_lt_zero`).
* **Signed `Ordering[storage, -1]` vs. `Ordering[Abs[storage], -1]` (lines 495, 671)**: the prose
  and `gpcsetup` specify finding the largest-magnitude summand, but `gpcshort` writes
  `Ordering[storage, -1][[1]] - 1`, ranking signed entries. For literal `-conscale`, index `0` is
  uniquely largest in absolute value yet strictly negative (`storage 0 < 0 < storage 1`,
  `not_isValueArgmax_gpcShortStorageBuggy_dog1_zero`); even with `+conscale`, at
  `(a, b, α, β, t) = (1, 2, 1 / 2, 1, 2)` (`β < t < 4 * β`), index `1` is uniquely largest in
  absolute value (`isAbsArgmax_gpcShortStorage_one`) while `storage 1 < 0 < storage 0`
  (`not_isValueArgmax_gpcShortStorage_one`).
* **Unregularized `Hypergeometric1F1[a, a - k, -b t] * Pochhammer[1 - a, k]` in `gpcsetup`
  (lines 683, 685–686)**: agrees with `gpcLongAlgReg` away from `a ∈ ℕ_{≥ 1}`
  (`gpcLongAlg_eq_gpcLongAlgReg`), while `gpcLongAlgReg` avoids all nonpositive integer
  lower-parameter poles.
* **Pareto Type II / Lomax density value at `t = 0`**: `lomaxPDFReal α β 0 = α / β` via
  right-continuous `unitStep 0 = 1`, whereas `ProbabilityTheory.paretoTypeIIPDFReal α β⁻¹ 0 = 0`
  (`lomaxPDFReal_zero_ne_probabilityTheory`), while agreeing for all `t ≠ 0`
  (`lomaxPDFReal_eq_probabilityTheory`).
-/

public section

noncomputable section

open Filter Finset Polynomial Real Set
open scoped Nat Topology

namespace Papers.arxiv_2109_04038

/-! ### Part A: Mathematica Routines (`gpcshort`, `gpcsetup`, `gpclong`, `gpcslow`, `gpc`) -/

/-- Default `10 ^ (-65 : ℤ)` precision tolerance used in the Mathematica GPC routines. -/
def gpcDefaultTol : ℝ :=
  (10 : ℝ) ^ (-65 : ℤ)

/-- Defining formula for `gpcDefaultTol`. -/
theorem gpcDefaultTol_def : gpcDefaultTol = (10 : ℝ) ^ (-65 : ℤ) := by
  rfl

/-- Strict positivity of `gpcDefaultTol`. -/
theorem gpcDefaultTol_pos : 0 < gpcDefaultTol := by
  rw [gpcDefaultTol_def]
  positivity

/-- Short-time constant multiplier `conscale = α * b ^ a * β ^ α / Γ(a) * t ^ (a - α - 1)` from
`gpcshort` (``, line 667). -/
def gpcShortConscale (a b α β t : ℝ) : ℝ :=
  α * b ^ a * β ^ α / Real.Gamma a * t ^ (a - α - 1)

/-- Defining formula for `gpcShortConscale`. -/
theorem gpcShortConscale_def (a b α β t : ℝ) :
    gpcShortConscale a b α β t = α * b ^ a * β ^ α / Real.Gamma a * t ^ (a - α - 1) := by
  rfl

/-- Positivity of `gpcShortConscale` for positive parameters `a, b, α, β, t`. -/
theorem gpcShortConscale_pos {a b α β t : ℝ} (ha : 0 < a) (hb : 0 < b) (hα : 0 < α)
    (hβ : 0 < β) (ht : 0 < t) :
    0 < gpcShortConscale a b α β t := by
  rw [gpcShortConscale_def]
  have hG : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  positivity

/-- Short-time stopping threshold `target = tol / gpcShortConscale a b α β t` (``,
line 668). -/
def gpcShortTarget (tol a b α β t : ℝ) : ℝ :=
  tol / gpcShortConscale a b α β t

/-- Defining formula for `gpcShortTarget`. -/
theorem gpcShortTarget_def (tol a b α β t : ℝ) :
    gpcShortTarget tol a b α β t = tol / gpcShortConscale a b α β t := by
  rfl

/-- Positivity of `gpcShortTarget` when `0 < tol` and all parameters are positive. -/
theorem gpcShortTarget_pos {tol a b α β t : ℝ} (htol : 0 < tol) (ha : 0 < a) (hb : 0 < b)
    (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t) :
    0 < gpcShortTarget tol a b α β t := by
  rw [gpcShortTarget_def]
  exact div_pos htol (gpcShortConscale_pos ha hb hα hβ ht)

/-- Literal `gpcshort` storage term `-gpcShortConscale a b α β t * gpcShortTerm a b α β t n`
matching the spurious minus sign in line 669 (`-conscale`). -/
def gpcShortStorageBuggy (a b α β t : ℝ) (n : ℕ) : ℝ :=
  -gpcShortConscale a b α β t * gpcShortTerm a b α β t n

/-- Defining formula for `gpcShortStorageBuggy`. -/
theorem gpcShortStorageBuggy_def (a b α β t : ℝ) (n : ℕ) :
    gpcShortStorageBuggy a b α β t n =
      -gpcShortConscale a b α β t * gpcShortTerm a b α β t n := by
  rfl

/-- Repaired `gpcshort` storage term `gpcShortConscale a b α β t * gpcShortTerm a b α β t n`
with the positive prefactor `+conscale` matching Eq. (9) and line 672 (`outmax`). -/
def gpcShortStorage (a b α β t : ℝ) (n : ℕ) : ℝ :=
  gpcShortConscale a b α β t * gpcShortTerm a b α β t n

/-- Defining formula for `gpcShortStorage`. -/
theorem gpcShortStorage_def (a b α β t : ℝ) (n : ℕ) :
    gpcShortStorage a b α β t n = gpcShortConscale a b α β t * gpcShortTerm a b α β t n := by
  rfl

/-- Sign-negation relation `gpcShortStorageBuggy = -gpcShortStorage`. -/
theorem gpcShortStorageBuggy_eq_neg (a b α β t : ℝ) (n : ℕ) :
    gpcShortStorageBuggy a b α β t n = -gpcShortStorage a b α β t n := by
  rw [gpcShortStorageBuggy_def, gpcShortStorage_def, neg_mul]

/-- Strict positivity of the `n = 0` repaired short-time storage term for `0 < a, b, α` and
`0 < β < t`. -/
theorem gpcShortStorage_zero_pos {a b α β t : ℝ} (ha : 0 < a) (hb : 0 < b) (hα : 0 < α)
    (hβ : 0 < β) (ht : β < t) :
    0 < gpcShortStorage a b α β t 0 := by
  rw [gpcShortStorage_def]
  exact mul_pos (gpcShortConscale_pos ha hb hα hβ (hβ.trans ht))
    (gpcShortTerm_zero_pos ha b α hβ ht)

/-- Infinite series convergence of the repaired short-time storage terms to `gammaParetoConv`
when `0 < a`, `0 < b`, `0 < α`, and `0 < β < t`. -/
theorem hasSum_gpcShortStorage {a b α β t : ℝ} (ha : 0 < a) (hb : 0 < b) (hα : 0 < α)
    (hβ : 0 < β) (ht : β < t) :
    HasSum (gpcShortStorage a b α β t) (gammaParetoConv a b α β t) := by
  refine (hasSum_gammaParetoConv_shortSeries ha hb hα hβ ht).congr_fun fun n ↦ ?_
  rw [gpcShortStorage_def, gpcShortConscale_def, gpcShortTerm_def]
  ring

/-- Existence of a short-time index `n : ℕ` where `|gpcShortTerm a b α β t n| ≤ target` for every
`target > 0` when `0 < a` and `0 < β < t`. -/
theorem exists_abs_gpcShortTerm_le {a : ℝ} (ha : 0 < a) (b α : ℝ) {β t : ℝ} (hβ : 0 < β)
    (ht : β < t) {target : ℝ} (htarget : 0 < target) :
    ∃ n : ℕ, |gpcShortTerm a b α β t n| ≤ target := by
  have htend : Tendsto (fun n : ℕ ↦ |gpcShortTerm a b α β t n|) atTop (nhds 0) := by
    have h0 := (summable_gpcShortTerm ha b α hβ ht).tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop] at h0
    simpa [Real.norm_eq_abs] using tendsto_zero_iff_norm_tendsto_zero.mp h0
  obtain ⟨N, hN⟩ := (htend.eventually (Iio_mem_nhds htarget)).exists
  exact ⟨N, hN.le⟩

/-- Least stopping index `n : ℕ` at which `|gpcShortTerm a b α β t n| ≤ gpcShortTarget tol ...`
in `gpcshort` when `0 < a, 0 < b, 0 < α, 0 < β < t, 0 < tol`, and `0` otherwise. -/
def gpcShortStopIndex (tol a b α β t : ℝ) : ℕ :=
  @dite ℕ (0 < a ∧ 0 < b ∧ 0 < α ∧ 0 < β ∧ β < t ∧ 0 < tol) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _)
      (exists_abs_gpcShortTerm_le h.1 b α h.2.2.2.1 h.2.2.2.2.1
        (gpcShortTarget_pos h.2.2.2.2.2 h.1 h.2.1 h.2.2.1 h.2.2.2.1
          (h.2.2.2.1.trans h.2.2.2.2.1))))
    (fun _ ↦ 0)

/-- Defining formula for `gpcShortStopIndex`. -/
theorem gpcShortStopIndex_def (tol a b α β t : ℝ) :
    gpcShortStopIndex tol a b α β t =
      @dite ℕ (0 < a ∧ 0 < b ∧ 0 < α ∧ 0 < β ∧ β < t ∧ 0 < tol) (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (Classical.decPred _)
          (exists_abs_gpcShortTerm_le h.1 b α h.2.2.2.1 h.2.2.2.2.1
            (gpcShortTarget_pos h.2.2.2.2.2 h.1 h.2.1 h.2.2.1 h.2.2.2.1
              (h.2.2.2.1.trans h.2.2.2.2.1))))
        (fun _ ↦ 0) := by
  rfl

/-- At `gpcShortStopIndex`, the short-time summand magnitude is at most `gpcShortTarget`. -/
theorem abs_gpcShortTerm_stopIndex_le {tol a b α β t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα : 0 < α) (hβ : 0 < β) (ht : β < t) (htol : 0 < tol) :
    |gpcShortTerm a b α β t (gpcShortStopIndex tol a b α β t)| ≤
      gpcShortTarget tol a b α β t := by
  classical
  have h : 0 < a ∧ 0 < b ∧ 0 < α ∧ 0 < β ∧ β < t ∧ 0 < tol := ⟨ha, hb, hα, hβ, ht, htol⟩
  rw [gpcShortStopIndex_def]
  split_ifs
  exact Nat.find_spec (exists_abs_gpcShortTerm_le h.1 b α h.2.2.2.1 h.2.2.2.2.1
    (gpcShortTarget_pos h.2.2.2.2.2 h.1 h.2.1 h.2.2.1 h.2.2.2.1 (h.2.2.2.1.trans h.2.2.2.2.1)))

/-- At `gpcShortStopIndex`, the repaired short-time storage term has magnitude at most `tol`. -/
theorem abs_gpcShortStorage_stopIndex_le {tol a b α β t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα : 0 < α) (hβ : 0 < β) (ht : β < t) (htol : 0 < tol) :
    |gpcShortStorage a b α β t (gpcShortStopIndex tol a b α β t)| ≤ tol := by
  have hc_pos : 0 < gpcShortConscale a b α β t :=
    gpcShortConscale_pos ha hb hα hβ (hβ.trans ht)
  rw [gpcShortStorage_def, abs_mul, abs_of_pos hc_pos]
  calc
    gpcShortConscale a b α β t * |gpcShortTerm a b α β t (gpcShortStopIndex tol a b α β t)|
      ≤ gpcShortConscale a b α β t * gpcShortTarget tol a b α β t :=
        mul_le_mul_of_nonneg_left
          (abs_gpcShortTerm_stopIndex_le ha hb hα hβ ht htol) hc_pos.le
    _ = tol := by
        rw [gpcShortTarget_def]
        exact mul_div_cancel₀ tol hc_pos.ne'

/-- Strictly before `gpcShortStopIndex`, every short-time summand exceeds `gpcShortTarget` in
magnitude. -/
theorem lt_abs_gpcShortTerm_of_lt_stopIndex {tol a b α β t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα : 0 < α) (hβ : 0 < β) (ht : β < t) (htol : 0 < tol) {n : ℕ}
    (hn : n < gpcShortStopIndex tol a b α β t) :
    gpcShortTarget tol a b α β t < |gpcShortTerm a b α β t n| := by
  classical
  have h : 0 < a ∧ 0 < b ∧ 0 < α ∧ 0 < β ∧ β < t ∧ 0 < tol := ⟨ha, hb, hα, hβ, ht, htol⟩
  rw [gpcShortStopIndex_def] at hn
  split_ifs at hn
  exact lt_of_not_ge (Nat.find_min _ hn)

/-- Literal short-time `gpcslow` routine (``, lines 699–700) using the buggy
`-conscale` storage entries from line 669. -/
def gpcSlowBuggy (tol a b α β t : ℝ) : ℝ :=
  if t ≤ β then 0
  else ∑ n ∈ Finset.range (gpcShortStopIndex tol a b α β t + 1),
    gpcShortStorageBuggy a b α β t n

/-- Defining formula for `gpcSlowBuggy`. -/
theorem gpcSlowBuggy_def (tol a b α β t : ℝ) :
    gpcSlowBuggy tol a b α β t =
      if t ≤ β then 0
      else ∑ n ∈ Finset.range (gpcShortStopIndex tol a b α β t + 1),
        gpcShortStorageBuggy a b α β t n := by
  rfl

/-- `gpcSlowBuggy` vanishes for `t ≤ β`. -/
@[simp, grind =]
theorem gpcSlowBuggy_of_le (tol a b α : ℝ) {β t : ℝ} (ht : t ≤ β) :
    gpcSlowBuggy tol a b α β t = 0 := by
  rw [gpcSlowBuggy_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- Repaired short-time `gpcslow` routine with the corrected `+conscale` storage factor. -/
def gpcSlowRepaired (tol a b α β t : ℝ) : ℝ :=
  if t ≤ β then 0
  else ∑ n ∈ Finset.range (gpcShortStopIndex tol a b α β t + 1), gpcShortStorage a b α β t n

/-- Defining formula for `gpcSlowRepaired`. -/
theorem gpcSlowRepaired_def (tol a b α β t : ℝ) :
    gpcSlowRepaired tol a b α β t =
      if t ≤ β then 0
      else ∑ n ∈ Finset.range (gpcShortStopIndex tol a b α β t + 1),
        gpcShortStorage a b α β t n := by
  rfl

/-- `gpcSlowRepaired` vanishes for `t ≤ β`. -/
@[simp, grind =]
theorem gpcSlowRepaired_of_le (tol a b α : ℝ) {β t : ℝ} (ht : t ≤ β) :
    gpcSlowRepaired tol a b α β t = 0 := by
  rw [gpcSlowRepaired_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- `gpcSlowBuggy` is the exact negation of `gpcSlowRepaired`. -/
theorem gpcSlowBuggy_eq_neg_gpcSlowRepaired (tol a b α β t : ℝ) :
    gpcSlowBuggy tol a b α β t = -gpcSlowRepaired tol a b α β t := by
  rw [gpcSlowBuggy_def, gpcSlowRepaired_def]
  split_ifs
  · ring
  · simp_rw [gpcShortStorageBuggy_eq_neg, Finset.sum_neg_distrib]

/-- Long-time constant multiplier `conscale = b ^ a * t ^ (a - 1) * α / Γ(a)` from `gpcsetup`
(``, line 680). -/
def gpcLongConscale (a b α t : ℝ) : ℝ :=
  b ^ a * t ^ (a - 1) * α / Real.Gamma a

/-- Defining formula for `gpcLongConscale`. -/
theorem gpcLongConscale_def (a b α t : ℝ) :
    gpcLongConscale a b α t = b ^ a * t ^ (a - 1) * α / Real.Gamma a := by
  rfl

/-- Positivity of `gpcLongConscale` for positive parameters `a, b, α, t`. -/
theorem gpcLongConscale_pos {a b α t : ℝ} (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (ht : 0 < t) :
    0 < gpcLongConscale a b α t := by
  rw [gpcLongConscale_def]
  have hG : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  positivity

/-- Mathematica asymptotic expression `asympt[z]` from `gpcsetup` (``, line 688). -/
def gpcLongAsymptote (a b α β z : ℝ) : ℝ :=
  b ^ a * Real.exp (-b * z) * z ^ (a - 1) / Real.Gamma a -
    Real.pi * b ^ a * β ^ α * α * (Real.sin (Real.pi * α))⁻¹ / Real.Gamma (1 + α) *
      z ^ (a - α - 1) * Real.regularizedKummerM a (a - α) (-b * z)

/-- Defining formula for `gpcLongAsymptote`. -/
theorem gpcLongAsymptote_def (a b α β z : ℝ) :
    gpcLongAsymptote a b α β z =
      b ^ a * Real.exp (-b * z) * z ^ (a - 1) / Real.Gamma a -
        Real.pi * b ^ a * β ^ α * α * (Real.sin (Real.pi * α))⁻¹ / Real.Gamma (1 + α) *
          z ^ (a - α - 1) * Real.regularizedKummerM a (a - α) (-b * z) := by
  rfl

/-- Algebraic equivalence of `gpcLongAsymptote` with the asymptotic term of
`gammaParetoConv_eq_longSeries_regularized` whenever `0 < α`. -/
theorem gpcLongAsymptote_eq {a b α β z : ℝ} (hα : 0 < α) :
    gpcLongAsymptote a b α β z =
      b ^ a / Real.Gamma a * Real.exp (-b * z) * z ^ (a - 1) -
        Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
          z ^ (a - α - 1) * Real.regularizedKummerM a (a - α) (-b * z) := by
  have hG : Real.Gamma (1 + α) = α * Real.Gamma α := by
    rw [add_comm 1 α, Real.Gamma_add_one hα.ne']
  rw [gpcLongAsymptote_def, hG]
  have hα_ne : α ≠ 0 := hα.ne'
  field_simp [hα_ne]

/-- Existence of a long-time truncation index `m : ℕ` with
`|gpcLongTermReg a b α β t (m + 1)| ≤ tol` for `0 < a`, `0 ≤ b`, `α ∉ ℕ`, `0 < β ≤ t`, and
`0 < tol`. -/
theorem exists_abs_gpcLongTermReg_le {a b α β t tol : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hα : ∀ m : ℕ, α ≠ m) (hβ : 0 < β) (ht : β ≤ t) (htol : 0 < tol) :
    ∃ m : ℕ, |gpcLongTermReg a b α β t (m + 1)| ≤ tol := by
  have htend : Tendsto (fun m : ℕ ↦ |gpcLongTermReg a b α β t (m + 1)|) atTop (nhds 0) := by
    have h0 := (summable_norm_gpcLongTermReg ha hb hα hβ ht).of_norm.tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop] at h0
    simpa [Real.norm_eq_abs] using tendsto_zero_iff_norm_tendsto_zero.mp h0
  obtain ⟨N, hN⟩ := (htend.eventually (Iio_mem_nhds htol)).exists
  exact ⟨N, hN.le⟩

/-- Existence of a long-time truncation index `m : ℕ` with
`|gpcLongTerm a b α β t (m + 1)| ≤ tol` for `0 < a`, `0 ≤ b`, `α ∉ ℕ`, `0 < β ≤ t`, and
`0 < tol` (trivially satisfied at `m = k₀` when `a = k₀ + 1 ∈ ℕ_{≥ 1}`). -/
theorem exists_abs_gpcLongTerm_le {a b α β t tol : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hα : ∀ m : ℕ, α ≠ m) (hβ : 0 < β) (ht : β ≤ t) (htol : 0 < tol) :
    ∃ m : ℕ, |gpcLongTerm a b α β t (m + 1)| ≤ tol := by
  by_cases ha_int : ∀ m : ℕ, a ≠ (m + 1 : ℝ)
  · obtain ⟨m, hm⟩ := exists_abs_gpcLongTermReg_le ha hb hα hβ ht htol
    refine ⟨m, ?_⟩
    rwa [← gpcLongTermReg_eq_gpcLongTerm ha ha_int]
  · push Not at ha_int
    obtain ⟨k₀, hk₀⟩ := ha_int
    refine ⟨k₀, ?_⟩
    have hpoch : (ascPochhammer ℝ (k₀ + 1)).eval (1 - a) = 0 := by
      rw [ascPochhammer_eval_eq_zero_iff]
      exact ⟨k₀, Nat.lt_succ_self k₀, by linarith⟩
    rw [gpcLongTerm_def, hpoch]
    simpa using htol.le

/-- Equivalence between the literal `gpcsetup` Mathematica term (`-conscale * ...`) and
`gpcLongTerm`. -/
theorem gpcLongTerm_eq_neg_conscale_mul (a b α β t : ℝ) (m : ℕ) :
    gpcLongTerm a b α β t (m + 1) =
      -gpcLongConscale a b α t *
        ((β / t) ^ (m + 1) / ((((m + 1 : ℕ) : ℝ) - α) * ((m + 1)! : ℝ)) *
          Real.kummerM a (a - (m + 1 : ℕ)) (-b * t) *
          (ascPochhammer ℝ (m + 1)).eval (1 - a)) := by
  rw [gpcLongTerm_def, gpcLongConscale_def]
  push_cast
  ring

/-- Equivalence between `|gpcLongTerm ... (m + 1)| ≤ tol` and the Mathematica loop test
`|term| ≤ tol / gpcLongConscale a b α t` when `0 < a`, `0 < b`, `0 < α`, and `0 < t`. -/
theorem abs_gpcLongTerm_le_iff_div_conscale {tol a b α β t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα : 0 < α) (ht : 0 < t) (m : ℕ) :
    |gpcLongTerm a b α β t (m + 1)| ≤ tol ↔
      |(β / t) ^ (m + 1) / ((((m + 1 : ℕ) : ℝ) - α) * ((m + 1)! : ℝ)) *
          Real.kummerM a (a - (m + 1 : ℕ)) (-b * t) *
          (ascPochhammer ℝ (m + 1)).eval (1 - a)| ≤
        tol / gpcLongConscale a b α t := by
  have hc_pos : 0 < gpcLongConscale a b α t := gpcLongConscale_pos ha hb hα ht
  rw [gpcLongTerm_eq_neg_conscale_mul, abs_mul, abs_neg, abs_of_pos hc_pos,
    le_div_iff₀' hc_pos]

/-- Least index `m : ℕ` (`k = m + 1 ≥ 1`) at which `|gpcLongTermReg a b α β t (m + 1)| ≤ tol`
under `0 < a`, `0 ≤ b`, `α ∉ ℕ`, `0 < β ≤ t`, and `0 < tol`; defaults to `0` otherwise. -/
def gpcLongStopIndexReg (tol a b α β t : ℝ) : ℕ :=
  @dite ℕ (0 < a ∧ 0 ≤ b ∧ (∀ m : ℕ, α ≠ m) ∧ 0 < β ∧ β ≤ t ∧ 0 < tol)
    (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _)
      (exists_abs_gpcLongTermReg_le h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2))
    (fun _ ↦ 0)

/-- Defining formula for `gpcLongStopIndexReg`. -/
theorem gpcLongStopIndexReg_def (tol a b α β t : ℝ) :
    gpcLongStopIndexReg tol a b α β t =
      @dite ℕ (0 < a ∧ 0 ≤ b ∧ (∀ m : ℕ, α ≠ m) ∧ 0 < β ∧ β ≤ t ∧ 0 < tol)
        (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (Classical.decPred _)
          (exists_abs_gpcLongTermReg_le h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2))
        (fun _ ↦ 0) := by
  rfl

/-- At `gpcLongStopIndexReg`, the regularized long-time summand magnitude is at most `tol`. -/
theorem abs_gpcLongTermReg_stopIndex_le {tol a b α β t : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hα : ∀ m : ℕ, α ≠ m) (hβ : 0 < β) (ht : β ≤ t) (htol : 0 < tol) :
    |gpcLongTermReg a b α β t (gpcLongStopIndexReg tol a b α β t + 1)| ≤ tol := by
  classical
  have h : 0 < a ∧ 0 ≤ b ∧ (∀ m : ℕ, α ≠ m) ∧ 0 < β ∧ β ≤ t ∧ 0 < tol :=
    ⟨ha, hb, hα, hβ, ht, htol⟩
  rw [gpcLongStopIndexReg_def]
  split_ifs
  exact Nat.find_spec
    (exists_abs_gpcLongTermReg_le h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)

/-- Least index `m : ℕ` (`k = m + 1 ≥ 1`) at which `|gpcLongTerm a b α β t (m + 1)| ≤ tol` under
`0 < a`, `0 ≤ b`, `α ∉ ℕ`, `0 < β ≤ t`, and `0 < tol`; defaults to `0` otherwise. -/
def gpcLongStopIndex (tol a b α β t : ℝ) : ℕ :=
  @dite ℕ (0 < a ∧ 0 ≤ b ∧ (∀ m : ℕ, α ≠ m) ∧ 0 < β ∧ β ≤ t ∧ 0 < tol)
    (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _)
      (exists_abs_gpcLongTerm_le h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2))
    (fun _ ↦ 0)

/-- Defining formula for `gpcLongStopIndex`. -/
theorem gpcLongStopIndex_def (tol a b α β t : ℝ) :
    gpcLongStopIndex tol a b α β t =
      @dite ℕ (0 < a ∧ 0 ≤ b ∧ (∀ m : ℕ, α ≠ m) ∧ 0 < β ∧ β ≤ t ∧ 0 < tol)
        (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (Classical.decPred _)
          (exists_abs_gpcLongTerm_le h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2))
        (fun _ ↦ 0) := by
  rfl

/-- At `gpcLongStopIndex`, the unregularized long-time summand magnitude is at most `tol`. -/
theorem abs_gpcLongTerm_stopIndex_le {tol a b α β t : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hα : ∀ m : ℕ, α ≠ m) (hβ : 0 < β) (ht : β ≤ t) (htol : 0 < tol) :
    |gpcLongTerm a b α β t (gpcLongStopIndex tol a b α β t + 1)| ≤ tol := by
  classical
  have h : 0 < a ∧ 0 ≤ b ∧ (∀ m : ℕ, α ≠ m) ∧ 0 < β ∧ β ≤ t ∧ 0 < tol :=
    ⟨ha, hb, hα, hβ, ht, htol⟩
  rw [gpcLongStopIndex_def]
  split_ifs
  exact Nat.find_spec
    (exists_abs_gpcLongTerm_le h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)

/-- Away from positive integer shape parameters `a ∈ ℕ_{≥ 1}`, `gpcLongStopIndex` equals
`gpcLongStopIndexReg`. -/
theorem gpcLongStopIndex_eq_gpcLongStopIndexReg {a : ℝ} (ha : 0 < a)
    (ha_int : ∀ m : ℕ, a ≠ (m + 1 : ℝ)) (tol b α β t : ℝ) :
    gpcLongStopIndex tol a b α β t = gpcLongStopIndexReg tol a b α β t := by
  classical
  rw [gpcLongStopIndex_def, gpcLongStopIndexReg_def]
  split_ifs with h
  · refine (Nat.find_eq_iff
        (exists_abs_gpcLongTerm_le h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)).mpr
      ⟨?_, fun k hk ↦ ?_⟩
    · rw [← gpcLongTermReg_eq_gpcLongTerm ha ha_int]
      exact Nat.find_spec
        (exists_abs_gpcLongTermReg_le h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)
    · rw [← gpcLongTermReg_eq_gpcLongTerm ha ha_int]
      exact Nat.find_min
        (exists_abs_gpcLongTermReg_le h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2) hk
  · rfl

/-- Regularized long-time `gpclong` evaluation (``, lines 703–704) replacing
`Hypergeometric1F1` with `Real.regularizedKummerM` so all `0 < a` are pole-free. -/
def gpcLongAlgReg (tol a b α β t : ℝ) : ℝ :=
  if t ≤ β then 0
  else gpcLongAsymptote a b α β t +
    ∑ m ∈ Finset.range (gpcLongStopIndexReg tol a b α β t + 1), gpcLongTermReg a b α β t (m + 1)

/-- Defining formula for `gpcLongAlgReg`. -/
theorem gpcLongAlgReg_def (tol a b α β t : ℝ) :
    gpcLongAlgReg tol a b α β t =
      if t ≤ β then 0
      else gpcLongAsymptote a b α β t +
        ∑ m ∈ Finset.range (gpcLongStopIndexReg tol a b α β t + 1),
          gpcLongTermReg a b α β t (m + 1) := by
  rfl

/-- `gpcLongAlgReg` vanishes for `t ≤ β`. -/
@[simp, grind =]
theorem gpcLongAlgReg_of_le (tol a b α : ℝ) {β t : ℝ} (ht : t ≤ β) :
    gpcLongAlgReg tol a b α β t = 0 := by
  rw [gpcLongAlgReg_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- Literal unregularized long-time `gpclong` evaluation (``, lines 682–683, 703–704)
using `gpcLongTerm` (`Real.kummerM`). -/
def gpcLongAlg (tol a b α β t : ℝ) : ℝ :=
  if t ≤ β then 0
  else gpcLongAsymptote a b α β t +
    ∑ m ∈ Finset.range (gpcLongStopIndex tol a b α β t + 1), gpcLongTerm a b α β t (m + 1)

/-- Defining formula for `gpcLongAlg`. -/
theorem gpcLongAlg_def (tol a b α β t : ℝ) :
    gpcLongAlg tol a b α β t =
      if t ≤ β then 0
      else gpcLongAsymptote a b α β t +
        ∑ m ∈ Finset.range (gpcLongStopIndex tol a b α β t + 1),
          gpcLongTerm a b α β t (m + 1) := by
  rfl

/-- `gpcLongAlg` vanishes for `t ≤ β`. -/
@[simp, grind =]
theorem gpcLongAlg_of_le (tol a b α : ℝ) {β t : ℝ} (ht : t ≤ β) :
    gpcLongAlg tol a b α β t = 0 := by
  rw [gpcLongAlg_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- Away from positive integer shape parameters `a ∈ ℕ_{≥ 1}`, `gpcLongAlg` coincides with
`gpcLongAlgReg`. -/
theorem gpcLongAlg_eq_gpcLongAlgReg {a : ℝ} (ha : 0 < a) (ha_int : ∀ m : ℕ, a ≠ (m + 1 : ℝ))
    (tol b α β t : ℝ) :
    gpcLongAlg tol a b α β t = gpcLongAlgReg tol a b α β t := by
  rw [gpcLongAlg_def, gpcLongAlgReg_def]
  split_ifs
  · rfl
  · rw [gpcLongStopIndex_eq_gpcLongStopIndexReg ha ha_int]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    exact (gpcLongTermReg_eq_gpcLongTerm ha ha_int b α β t (m + 1)).symm

/-- Literal combined `gpc` algorithm (``, lines 694–696) using `gpcSlowBuggy` on
`β < t < 4 * β` and `gpcLongAlgReg` on `t ≥ 4 * β`. -/
def gpcAlgBuggy (tol a b α β t : ℝ) : ℝ :=
  if t ≤ β then 0
  else if t < 4 * β then gpcSlowBuggy tol a b α β t
  else gpcLongAlgReg tol a b α β t

/-- Defining formula for `gpcAlgBuggy`. -/
theorem gpcAlgBuggy_def (tol a b α β t : ℝ) :
    gpcAlgBuggy tol a b α β t =
      if t ≤ β then 0
      else if t < 4 * β then gpcSlowBuggy tol a b α β t
      else gpcLongAlgReg tol a b α β t := by
  rfl

/-- `gpcAlgBuggy` vanishes for `t ≤ β`. -/
@[simp, grind =]
theorem gpcAlgBuggy_of_le (tol a b α : ℝ) {β t : ℝ} (ht : t ≤ β) :
    gpcAlgBuggy tol a b α β t = 0 := by
  rw [gpcAlgBuggy_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- Repaired combined `gpc` algorithm using `gpcSlowRepaired` on `β < t < 4 * β` and
`gpcLongAlgReg` on `t ≥ 4 * β`. -/
def gpcAlgRepaired (tol a b α β t : ℝ) : ℝ :=
  if t ≤ β then 0
  else if t < 4 * β then gpcSlowRepaired tol a b α β t
  else gpcLongAlgReg tol a b α β t

/-- Defining formula for `gpcAlgRepaired`. -/
theorem gpcAlgRepaired_def (tol a b α β t : ℝ) :
    gpcAlgRepaired tol a b α β t =
      if t ≤ β then 0
      else if t < 4 * β then gpcSlowRepaired tol a b α β t
      else gpcLongAlgReg tol a b α β t := by
  rfl

/-- `gpcAlgRepaired` vanishes for `t ≤ β`. -/
@[simp, grind =]
theorem gpcAlgRepaired_of_le (tol a b α : ℝ) {β t : ℝ} (ht : t ≤ β) :
    gpcAlgRepaired tol a b α β t = 0 := by
  rw [gpcAlgRepaired_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-! ### Part B: Repaired Truncation Error Bounds -/

/-- Alternating-series truncation error bound for `gpcSlowRepaired`: once
`b * (t - β) ≤ gpcShortStopIndex tol a b α β t + 2`, the approximation error is at most the
magnitude of the first omitted storage term. -/
theorem abs_gpcSlowRepaired_sub_gammaParetoConv_le {tol a b α β t : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (ht : β < t)
    (hstop : b * (t - β) ≤ (gpcShortStopIndex tol a b α β t : ℝ) + 2) :
    |gpcSlowRepaired tol a b α β t - gammaParetoConv a b α β t| ≤
      |gpcShortStorage a b α β t (gpcShortStopIndex tol a b α β t + 1)| := by
  have hnot : ¬ t ≤ β := not_le.mpr ht
  have hc_pos : 0 < gpcShortConscale a b α β t :=
    gpcShortConscale_pos ha hb hα hβ (hβ.trans ht)
  have hsum : gammaParetoConv a b α β t =
      gpcShortConscale a b α β t * ∑' n : ℕ, gpcShortTerm a b α β t n := by
    rw [← (hasSum_gpcShortStorage ha hb hα hβ ht).tsum_eq]
    simp_rw [gpcShortStorage_def]
    exact tsum_mul_left
  have hpart :
      ∑ n ∈ Finset.range (gpcShortStopIndex tol a b α β t + 1), gpcShortStorage a b α β t n =
        gpcShortConscale a b α β t *
          ∑ n ∈ Finset.range (gpcShortStopIndex tol a b α β t + 1), gpcShortTerm a b α β t n := by
    simp_rw [gpcShortStorage_def]
    rw [Finset.mul_sum]
  rw [gpcSlowRepaired_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hpart, hsum, ← mul_sub,
    abs_mul, abs_of_pos hc_pos, abs_sub_comm, gpcShortStorage_def, abs_mul, abs_of_pos hc_pos]
  exact mul_le_mul_of_nonneg_left
    (abs_tsum_sub_sum_gpcShortTerm_le ha hb α hβ ht hstop) hc_pos.le

/-- Tolerance-level truncation error bound for `gpcSlowRepaired`: once
`b * (t - β) ≤ gpcShortStopIndex tol a b α β t + 1`, the approximation error is at most `tol`. -/
theorem abs_gpcSlowRepaired_sub_gammaParetoConv_le_tol {tol a b α β t : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (ht : β < t) (htol : 0 < tol)
    (hstop : b * (t - β) ≤ (gpcShortStopIndex tol a b α β t : ℝ) + 1) :
    |gpcSlowRepaired tol a b α β t - gammaParetoConv a b α β t| ≤ tol := by
  have hstop2 : b * (t - β) ≤ (gpcShortStopIndex tol a b α β t : ℝ) + 2 := by linarith
  have hrem := abs_gpcSlowRepaired_sub_gammaParetoConv_le ha hb hα hβ ht hstop2
  have hc_pos : 0 < gpcShortConscale a b α β t :=
    gpcShortConscale_pos ha hb hα hβ (hβ.trans ht)
  have hdiv := abs_gpcShortTerm_succ_div_lt ha hb α hβ ht (gpcShortStopIndex tol a b α β t)
  have hbound : b * (t - β) / ((gpcShortStopIndex tol a b α β t : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr hstop
  have hterm_lt :
      |gpcShortTerm a b α β t (gpcShortStopIndex tol a b α β t + 1)| <
        |gpcShortTerm a b α β t (gpcShortStopIndex tol a b α β t)| :=
    (div_lt_one (abs_gpcShortTerm_pos ha hb α hβ ht _)).mp (hdiv.trans_le hbound)
  have hstor_le :
      |gpcShortStorage a b α β t (gpcShortStopIndex tol a b α β t + 1)| ≤
        |gpcShortStorage a b α β t (gpcShortStopIndex tol a b α β t)| := by
    rw [gpcShortStorage_def, gpcShortStorage_def, abs_mul, abs_mul, abs_of_pos hc_pos]
    exact mul_le_mul_of_nonneg_left hterm_lt.le hc_pos.le
  exact hrem.trans (hstor_le.trans (abs_gpcShortStorage_stopIndex_le ha hb hα hβ ht htol))

/-- Geometric tail truncation error bound for `gpcLongAlgReg`: under `0 < a ≤ 1`, `0 < b`,
`0 < α` (`α ∉ ℕ`), `0 < β < t`, `0 < tol`, `r := β / t + b * β < 1`, and
`α < gpcLongStopIndexReg tol a b α β t + 1`, the truncation error is at most
`r / (1 - r) * tol`. -/
theorem abs_gpcLongAlgReg_sub_gammaParetoConv_le {tol a b α β t : ℝ} (ha : 0 < a)
    (ha1 : a ≤ 1) (hb : 0 < b) (hα : 0 < α) (hα_int : ∀ m : ℕ, α ≠ m) (hβ : 0 < β)
    (ht : β < t) (htol : 0 < tol) (hr : β / t + b * β < 1)
    (hαK : α < (gpcLongStopIndexReg tol a b α β t : ℝ) + 1) :
    |gpcLongAlgReg tol a b α β t - gammaParetoConv a b α β t| ≤
      (β / t + b * β) / (1 - (β / t + b * β)) * tol := by
  set K : ℕ := gpcLongStopIndexReg tol a b α β t
  set r : ℝ := β / t + b * β
  have hr_pos : 0 < r := add_pos (div_pos hβ (hβ.trans ht)) (mul_pos hb hβ)
  have hnot : ¬ t ≤ β := not_le.mpr ht
  have hlong_eq : gammaParetoConv a b α β t =
      gpcLongAsymptote a b α β t + ∑' k : ℕ, gpcLongTermReg a b α β t (k + 1) := by
    rw [gammaParetoConv_eq_longSeries_regularized ha hb hα hα_int hβ t,
      unitStep_of_nonneg (sub_nonneg.mpr ht.le), one_mul, ← gpcLongAsymptote_eq hα]
    have htsum :
        -1 * (α * b ^ a) * t ^ (a - 1) *
            (∑' k : ℕ, (β / t) ^ (k + 1) * (-1 : ℝ) ^ (k + 1) /
                (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) *
              Real.regularizedKummerM a (a - (k + 1 : ℕ)) (-b * t)) =
          ∑' k : ℕ, gpcLongTermReg a b α β t (k + 1) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      rw [gpcLongTermReg_def]
      ring
    rw [htsum, add_comm]
  have hsumm_norm : Summable fun k : ℕ ↦ ‖gpcLongTermReg a b α β t (k + 1)‖ :=
    summable_norm_gpcLongTermReg ha hb.le hα_int hβ ht.le
  have hsumm : Summable fun k : ℕ ↦ gpcLongTermReg a b α β t (k + 1) := hsumm_norm.of_norm
  have hsplit := eq_sub_of_add_eq' (hsumm.sum_add_tsum_nat_add (K + 1))
  have hdiff : gpcLongAlgReg tol a b α β t - gammaParetoConv a b α β t =
      -∑' m : ℕ, gpcLongTermReg a b α β t (m + (K + 1) + 1) := by
    rw [gpcLongAlgReg_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hlong_eq]
    change (gpcLongAsymptote a b α β t +
        ∑ m ∈ Finset.range (K + 1), gpcLongTermReg a b α β t (m + 1)) -
      (gpcLongAsymptote a b α β t + ∑' k : ℕ, gpcLongTermReg a b α β t (k + 1)) =
      -∑' m : ℕ, gpcLongTermReg a b α β t (m + (K + 1) + 1)
    rw [hsplit]
    ring
  have htail_bound : ∀ m : ℕ,
      |gpcLongTermReg a b α β t (K + 1 + m)| ≤
        r ^ m * |gpcLongTermReg a b α β t (K + 1)| := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hk : 1 ≤ K + 1 + m := by omega
      have hαk : α < ((K + 1 + m : ℕ) : ℝ) := by
        have hle : (K : ℝ) + 1 ≤ ((K + 1 + m : ℕ) : ℝ) := by
          push_cast
          linarith [Nat.cast_nonneg (α := ℝ) m]
        exact hαK.trans_le hle
      have hstep := (abs_gpcLongTermReg_succ_lt_mul ha ha1 hb hα hβ ht hk hαk).le
      calc
        |gpcLongTermReg a b α β t (K + 1 + (m + 1))|
            = |gpcLongTermReg a b α β t ((K + 1 + m) + 1)| := by ring_nf
        _ ≤ r * |gpcLongTermReg a b α β t (K + 1 + m)| := hstep
        _ ≤ r * (r ^ m * |gpcLongTermReg a b α β t (K + 1)|) :=
            mul_le_mul_of_nonneg_left ih hr_pos.le
        _ = r ^ (m + 1) * |gpcLongTermReg a b α β t (K + 1)| := by rw [pow_succ']; ring
  have hnorm_shift : Summable fun m : ℕ ↦ ‖gpcLongTermReg a b α β t (m + (K + 1) + 1)‖ :=
    (summable_nat_add_iff (K + 1)).mpr hsumm_norm
  have hgeom : Summable fun m : ℕ ↦ r ^ (m + 1) * |gpcLongTermReg a b α β t (K + 1)| := by
    have hg := (summable_geometric_of_lt_one hr_pos.le hr).mul_left r
    simpa [pow_succ'] using hg.mul_right |gpcLongTermReg a b α β t (K + 1)|
  have hle_sum :
      |∑' m : ℕ, gpcLongTermReg a b α β t (m + (K + 1) + 1)| ≤
        ∑' m : ℕ, r ^ (m + 1) * |gpcLongTermReg a b α β t (K + 1)| := by
    have h1 := norm_tsum_le_tsum_norm hnorm_shift
    rw [Real.norm_eq_abs] at h1
    refine h1.trans (hnorm_shift.tsum_le_tsum (fun m ↦ ?_) hgeom)
    rw [Real.norm_eq_abs, show m + (K + 1) + 1 = K + 1 + (m + 1) by omega]
    exact htail_bound (m + 1)
  have hgeom_val :
      ∑' m : ℕ, r ^ (m + 1) * |gpcLongTermReg a b α β t (K + 1)| =
        r / (1 - r) * |gpcLongTermReg a b α β t (K + 1)| := by
    simp_rw [pow_succ']
    rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr]
    ring
  have hstop := abs_gpcLongTermReg_stopIndex_le ha hb.le hα_int hβ ht.le htol
  have hr_nn : 0 ≤ r / (1 - r) := div_nonneg hr_pos.le (sub_nonneg.mpr hr.le)
  rw [hdiff, abs_neg]
  exact hle_sum.trans (hgeom_val.symm ▸ mul_le_mul_of_nonneg_left hstop hr_nn)

private lemma ne_natCast_of_Ioo_zero_one {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (m : ℕ) :
    α ≠ m := by
  rcases m with _ | m
  · simpa using hα.ne'
  · have hm : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    linarith

/-- Global `≤ tol` accuracy guarantee for `gpcAlgRepaired` across all `t : ℝ` under `0 < a ≤ 1`,
`0 < b`, `0 < α < 1`, `0 < β`, `0 < tol`, `b * (t - β) ≤ 1` on `(β, 4 * β)`, and
`β / t + b * β ≤ 1 / 2` on `[4 * β, ∞)`. -/
theorem abs_gpcAlgRepaired_sub_gammaParetoConv_le_max_tol {tol a b α β t : ℝ} (ha : 0 < a)
    (ha1 : a ≤ 1) (hb : 0 < b) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (htol : 0 < tol)
    (hshort : β < t → t < 4 * β → b * (t - β) ≤ 1)
    (hlong : 4 * β ≤ t → β / t + b * β ≤ 1 / 2) :
    |gpcAlgRepaired tol a b α β t - gammaParetoConv a b α β t| ≤ tol := by
  by_cases htβ : t ≤ β
  · rw [gpcAlgRepaired_of_le tol a b α htβ, gammaParetoConv_eq_zero_of_le a b α htβ, sub_self,
      abs_zero]
    exact htol.le
  · have ht : β < t := lt_of_not_ge htβ
    rw [gpcAlgRepaired_def, ite_eq_right_iff.mpr fun h ↦ absurd h htβ]
    by_cases hlt4 : t < 4 * β
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt4 h]
      have hstop : b * (t - β) ≤ (gpcShortStopIndex tol a b α β t : ℝ) + 1 := by
        linarith [hshort ht hlt4, Nat.cast_nonneg (α := ℝ) (gpcShortStopIndex tol a b α β t)]
      exact abs_gpcSlowRepaired_sub_gammaParetoConv_le_tol ha hb hα hβ ht htol hstop
    · have hge4 : 4 * β ≤ t := le_of_not_gt hlt4
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt4]
      have hα_int : ∀ m : ℕ, α ≠ m := ne_natCast_of_Ioo_zero_one hα hα1
      have hr_half : β / t + b * β ≤ 1 / 2 := hlong hge4
      have hr_lt : β / t + b * β < 1 := by linarith
      have hαK : α < (gpcLongStopIndexReg tol a b α β t : ℝ) + 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) (gpcLongStopIndexReg tol a b α β t)]
      have hbound :=
        abs_gpcLongAlgReg_sub_gammaParetoConv_le ha ha1 hb hα hα_int hβ ht htol hr_lt hαK
      have hcoef : (β / t + b * β) / (1 - (β / t + b * β)) ≤ 1 :=
        (div_le_one (by linarith)).mpr (by linarith)
      exact hbound.trans (by nlinarith)

/-! ### Part C: Standard-Lean-Axioms Disproofs of Source Code Errata -/

private lemma gpcShortStorage_eq_neg_one_pow_mul_abs {a b α β t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα : 0 < α) (hβ : 0 < β) (ht : β < t) (n : ℕ) :
    gpcShortStorage a b α β t n = (-1 : ℝ) ^ n * |gpcShortStorage a b α β t n| := by
  have ht_pos : 0 < t := hβ.trans ht
  have hz0 : 0 < 1 - β / t := sub_pos.mpr ((div_lt_one ht_pos).mpr ht)
  have hz1 : 1 - β / t < 1 := sub_lt_self 1 (div_pos hβ ht_pos)
  have hib_pos : 0 < Real.meromorphicIncompleteBeta (a + n) (-α) (1 - β / t) :=
    Real.meromorphicIncompleteBeta_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]) (-α) hz0 hz1
  have hc_pos : 0 < gpcShortConscale a b α β t := gpcShortConscale_pos ha hb hα hβ ht_pos
  rw [gpcShortStorage_def, gpcShortTerm_def, show (-b * t : ℝ) = (-1 : ℝ) * (b * t) by ring,
    mul_pow, abs_mul, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (pow_pos (mul_pos hb ht_pos) n), abs_of_pos (by positivity : 0 < (n ! : ℝ)),
    abs_of_pos hib_pos, abs_of_pos hc_pos]
  ring

private lemma abs_gpcShortStorage_succ_lt {a b α β t : ℝ} (ha : 0 < a) (hb : 0 < b) (hα : 0 < α)
    (hβ : 0 < β) (ht : β < t) (hbt : b * (t - β) ≤ 1) (n : ℕ) :
    |gpcShortStorage a b α β t (n + 1)| < |gpcShortStorage a b α β t n| := by
  have hc_pos : 0 < gpcShortConscale a b α β t :=
    gpcShortConscale_pos ha hb hα hβ (hβ.trans ht)
  have hdiv := abs_gpcShortTerm_succ_div_lt ha hb α hβ ht n
  have hle1 : b * (t - β) / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlt := (div_lt_one (abs_gpcShortTerm_pos ha hb α hβ ht n)).mp (hdiv.trans_le hle1)
  rw [gpcShortStorage_def, gpcShortStorage_def, abs_mul, abs_mul, abs_of_pos hc_pos]
  exact mul_lt_mul_of_pos_left hlt hc_pos

private lemma pos_sum_range_of_alt_antitone {f : ℕ → ℝ}
    (hsign : ∀ n : ℕ, f n = (-1 : ℝ) ^ n * |f n|) (h0 : 0 < |f 0|)
    (hdec : ∀ n : ℕ, |f (n + 1)| < |f n|) (K : ℕ) :
    0 < ∑ n ∈ Finset.range (K + 1), f n := by
  have hpair : ∀ m : ℕ,
      (0 < ∑ n ∈ Finset.range (2 * m + 1), f n) ∧
        (0 < ∑ n ∈ Finset.range (2 * m + 2), f n) := by
    intro m
    induction m with
    | zero =>
      have hf0 : f 0 = |f 0| := by simpa using hsign 0
      have hf1 : f 1 = -|f 1| := by simpa using hsign 1
      refine ⟨?_, ?_⟩
      · simp only [Nat.mul_zero, zero_add, Finset.range_one, Finset.sum_singleton]
        linarith [hf0, h0]
      · rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, hf0, hf1]
        linarith [hdec 0]
    | succ m ih =>
      have heven : (-1 : ℝ) ^ (2 * m + 2) = 1 := by
        rw [show 2 * m + 2 = 2 * (m + 1) by ring, pow_mul]
        norm_num
      have hodd : (-1 : ℝ) ^ (2 * m + 3) = -1 := by
        rw [show 2 * m + 3 = (2 * m + 2) + 1 by ring, pow_succ, heven]
        ring
      have hf_even : f (2 * m + 2) = |f (2 * m + 2)| := by
        conv_lhs => rw [hsign (2 * m + 2)]
        rw [heven, one_mul]
      have hf_odd : f (2 * m + 3) = -|f (2 * m + 3)| := by
        conv_lhs => rw [hsign (2 * m + 3)]
        rw [hodd, neg_one_mul]
      have h1 : 0 < ∑ n ∈ Finset.range (2 * (m + 1) + 1), f n := by
        rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by ring, Finset.sum_range_succ, hf_even]
        linarith [ih.2, abs_nonneg (f (2 * m + 2))]
      have h2 : 0 < ∑ n ∈ Finset.range (2 * (m + 1) + 2), f n := by
        rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by ring, Finset.sum_range_succ,
          Finset.sum_range_succ, hf_even, hf_odd]
        linarith [ih.2, hdec (2 * m + 2)]
      exact ⟨h1, h2⟩
  rcases Nat.even_or_odd K with ⟨m, hm⟩ | ⟨m, hm⟩
  · simpa [show K = 2 * m by omega] using (hpair m).1
  · simpa [show K = 2 * m + 1 by omega] using (hpair m).2

/-- Every finite partial sum of the repaired short-time series `gpcShortStorage` is strictly
positive when `0 < a`, `0 < b`, `0 < α`, `0 < β < t`, and `b * (t - β) ≤ 1`. -/
theorem pos_sum_range_gpcShortStorage {a b α β t : ℝ} (ha : 0 < a) (hb : 0 < b) (hα : 0 < α)
    (hβ : 0 < β) (ht : β < t) (hbt : b * (t - β) ≤ 1) (K : ℕ) :
    0 < ∑ n ∈ Finset.range (K + 1), gpcShortStorage a b α β t n := by
  refine pos_sum_range_of_alt_antitone
    (fun n ↦ gpcShortStorage_eq_neg_one_pow_mul_abs ha hb hα hβ ht n)
    ?_ (abs_gpcShortStorage_succ_lt ha hb hα hβ ht hbt) K
  rw [abs_of_pos (gpcShortStorage_zero_pos ha hb hα hβ ht)]
  exact gpcShortStorage_zero_pos ha hb hα hβ ht

/-- Disproof of the literal `-conscale` short-time routine `gpcSlowBuggy`: whenever `0 < a, b, α`,
`0 < β < t`, and `b * (t - β) ≤ 1`, `gpcSlowBuggy tol a b α β t < 0` for every `tol : ℝ`. -/
theorem gpcSlowBuggy_lt_zero (tol : ℝ) {a b α β t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα : 0 < α) (hβ : 0 < β) (ht : β < t) (hbt : b * (t - β) ≤ 1) :
    gpcSlowBuggy tol a b α β t < 0 := by
  rw [gpcSlowBuggy_eq_neg_gpcSlowRepaired, Left.neg_neg_iff, gpcSlowRepaired_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)]
  exact pos_sum_range_gpcShortStorage ha hb hα hβ ht hbt _

/-- Disproof of `gpcSlowBuggy` against `gammaParetoConv`: on `β < t` with `b * (t - β) ≤ 1`,
`gpcSlowBuggy tol a b α β t < 0 < gammaParetoConv a b α β t`. -/
theorem gpcSlowBuggy_ne_gammaParetoConv (tol : ℝ) {a b α β t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα : 0 < α) (hβ : 0 < β) (ht : β < t) (hbt : b * (t - β) ≤ 1) :
    gpcSlowBuggy tol a b α β t ≠ gammaParetoConv a b α β t := by
  have hlt := gpcSlowBuggy_lt_zero tol ha hb hα hβ ht hbt
  have hpos := gammaParetoConv_pos ha hb hα hβ ht
  linarith

/-- Disproof of the literal combined algorithm `gpcAlgBuggy` on `β < t < 4 * β` with
`b * (t - β) ≤ 1`: `gpcAlgBuggy tol a b α β t < 0`. -/
theorem gpcAlgBuggy_lt_zero (tol : ℝ) {a b α β t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα : 0 < α) (hβ : 0 < β) (ht : β < t) (ht4 : t < 4 * β) (hbt : b * (t - β) ≤ 1) :
    gpcAlgBuggy tol a b α β t < 0 := by
  rw [gpcAlgBuggy_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht),
    ite_eq_left_iff.mpr fun h ↦ absurd ht4 h]
  exact gpcSlowBuggy_lt_zero tol ha hb hα hβ ht hbt

/-- Disproof showing `gpcAlgBuggy` fails to equal `gammaParetoConv` on `β < t < 4 * β` whenever
`b * (t - β) ≤ 1`. -/
theorem gpcAlgBuggy_ne_gammaParetoConv (tol : ℝ) {a b α β t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα : 0 < α) (hβ : 0 < β) (ht : β < t) (ht4 : t < 4 * β) (hbt : b * (t - β) ≤ 1) :
    gpcAlgBuggy tol a b α β t ≠ gammaParetoConv a b α β t := by
  have hlt := gpcAlgBuggy_lt_zero tol ha hb hα hβ ht ht4 hbt
  have hpos := gammaParetoConv_pos ha hb hα hβ ht
  linarith

/-- Concrete Dog 1 metformin counterexample showing `gpcAlgBuggy < 0` at `t = 2 * dog1ParetoBeta`
with default `10 ^ (-65 : ℤ)` precision tolerance. -/
theorem gpcAlgBuggy_dog1_lt_zero :
    gpcAlgBuggy gpcDefaultTol dog1ShapeA dog1RateB dog1ParetoAlpha dog1ParetoBeta
        (2 * dog1ParetoBeta) < 0 := by
  have h := dog1_metformin_joint_nonvacuity
  have hbt : dog1RateB * (2 * dog1ParetoBeta - dog1ParetoBeta) ≤ 1 := by
    rw [dog1RateB_def, dog1ParetoBeta_def]
    norm_num
  have ht : dog1ParetoBeta < 2 * dog1ParetoBeta := by linarith [h.2.2.2.2.2.2.2.2.2.1]
  have ht4 : 2 * dog1ParetoBeta < 4 * dog1ParetoBeta := by linarith [h.2.2.2.2.2.2.2.2.2.1]
  exact gpcAlgBuggy_lt_zero gpcDefaultTol h.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.1 ht ht4 hbt

/-- Concrete Dog 1 metformin counterexample showing `gpcAlgBuggy ≠ gammaParetoConv` at
`t = 2 * dog1ParetoBeta`. -/
theorem gpcAlgBuggy_dog1_ne_gammaParetoConv :
    gpcAlgBuggy gpcDefaultTol dog1ShapeA dog1RateB dog1ParetoAlpha dog1ParetoBeta
        (2 * dog1ParetoBeta) ≠
      gammaParetoConv dog1ShapeA dog1RateB dog1ParetoAlpha dog1ParetoBeta
        (2 * dog1ParetoBeta) := by
  have h := dog1_metformin_joint_nonvacuity
  have hbt : dog1RateB * (2 * dog1ParetoBeta - dog1ParetoBeta) ≤ 1 := by
    rw [dog1RateB_def, dog1ParetoBeta_def]
    norm_num
  have ht : dog1ParetoBeta < 2 * dog1ParetoBeta := by linarith [h.2.2.2.2.2.2.2.2.2.1]
  have ht4 : 2 * dog1ParetoBeta < 4 * dog1ParetoBeta := by linarith [h.2.2.2.2.2.2.2.2.2.1]
  exact gpcAlgBuggy_ne_gammaParetoConv gpcDefaultTol h.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.1 ht ht4 hbt

/-- Predicate stating that index `i` maximizes the signed sequence `f` on `{0, ..., N}`,
corresponding to Mathematica `Ordering[storage, -1][[1]] - 1`. -/
def IsValueArgmax (f : ℕ → ℝ) (N i : ℕ) : Prop :=
  i ≤ N ∧ ∀ j ≤ N, f j ≤ f i

/-- Characterization of `IsValueArgmax`. -/
@[simp]
theorem IsValueArgmax_iff (f : ℕ → ℝ) (N i : ℕ) :
    IsValueArgmax f N i ↔ i ≤ N ∧ ∀ j ≤ N, f j ≤ f i := by
  rfl

/-- Predicate stating that index `i` maximizes the absolute value `|f ·|` on `{0, ..., N}`,
corresponding to Mathematica `Ordering[Abs[storage], -1][[1]] - 1`. -/
def IsAbsArgmax (f : ℕ → ℝ) (N i : ℕ) : Prop :=
  i ≤ N ∧ ∀ j ≤ N, |f j| ≤ |f i|

/-- Characterization of `IsAbsArgmax`. -/
@[simp]
theorem IsAbsArgmax_iff (f : ℕ → ℝ) (N i : ℕ) :
    IsAbsArgmax f N i ↔ i ≤ N ∧ ∀ j ≤ N, |f j| ≤ |f i| := by
  rfl

/-- For the literal `-conscale` array `gpcShortStorageBuggy` under `b * (t - β) ≤ 1`, every
positive index `j > 0` has strictly smaller absolute value than index `0`. -/
theorem abs_gpcShortStorageBuggy_lt_zero {a b α β t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα : 0 < α) (hβ : 0 < β) (ht : β < t) (hbt : b * (t - β) ≤ 1) {j : ℕ} (hj : 0 < j) :
    |gpcShortStorageBuggy a b α β t j| < |gpcShortStorageBuggy a b α β t 0| := by
  have hanti : Antitone fun k : ℕ ↦ |gpcShortStorage a b α β t k| :=
    antitone_nat_of_succ_le fun k ↦ (abs_gpcShortStorage_succ_lt ha hb hα hβ ht hbt k).le
  simp_rw [gpcShortStorageBuggy_eq_neg, abs_neg]
  calc
    |gpcShortStorage a b α β t j|
        ≤ |gpcShortStorage a b α β t 1| := hanti hj
    _ < |gpcShortStorage a b α β t 0| := abs_gpcShortStorage_succ_lt ha hb hα hβ ht hbt 0

/-- For the literal `-conscale` array `gpcShortStorageBuggy` under `b * (t - β) ≤ 1`, index `0`
achieves the maximum absolute value on `{0, ..., N}` for every `N : ℕ`. -/
theorem isAbsArgmax_gpcShortStorageBuggy_zero {a b α β t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα : 0 < α) (hβ : 0 < β) (ht : β < t) (hbt : b * (t - β) ≤ 1) (N : ℕ) :
    IsAbsArgmax (gpcShortStorageBuggy a b α β t) N 0 := by
  refine ⟨Nat.zero_le N, fun j _ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact le_rfl
  · exact (abs_gpcShortStorageBuggy_lt_zero ha hb hα hβ ht hbt hj).le

/-- Under `b * (t - β) ≤ 1` and `1 ≤ N`, index `0` is NOT a signed maximum of
`gpcShortStorageBuggy` because `storage 0 < 0 < storage 1`. -/
theorem not_isValueArgmax_gpcShortStorageBuggy_zero {a b α β t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα : 0 < α) (hβ : 0 < β) (ht : β < t) {N : ℕ} (hN : 1 ≤ N) :
    ¬ IsValueArgmax (gpcShortStorageBuggy a b α β t) N 0 := by
  intro ⟨_, hmax⟩
  have h0_neg : gpcShortStorageBuggy a b α β t 0 < 0 := by
    rw [gpcShortStorageBuggy_eq_neg]
    exact neg_lt_zero.mpr (gpcShortStorage_zero_pos ha hb hα hβ ht)
  have h1_pos : 0 < gpcShortStorageBuggy a b α β t 1 := by
    rw [gpcShortStorageBuggy_eq_neg,
      gpcShortStorage_eq_neg_one_pow_mul_abs ha hb hα hβ ht 1]
    simp only [pow_one, neg_one_mul, neg_neg]
    rw [gpcShortStorage_def, abs_mul, abs_of_pos (gpcShortConscale_pos ha hb hα hβ (hβ.trans ht))]
    exact mul_pos (gpcShortConscale_pos ha hb hα hβ (hβ.trans ht))
      (abs_gpcShortTerm_pos ha hb α hβ ht 1)
  have hle := hmax 1 hN
  linarith

/-- Concrete Fig. 3a / Dog 1 counterexample at `t = 4 * dog1ParetoBeta` showing that index `0`
maximizes `Abs[storage]` yet fails `IsValueArgmax` under `Ordering[storage, -1]`. -/
theorem not_isValueArgmax_gpcShortStorageBuggy_dog1_zero {N : ℕ} (hN : 1 ≤ N) :
    ¬ IsValueArgmax
      (gpcShortStorageBuggy dog1ShapeA dog1RateB dog1ParetoAlpha dog1ParetoBeta
        (4 * dog1ParetoBeta)) N 0 := by
  have h := dog1_metformin_joint_nonvacuity
  exact not_isValueArgmax_gpcShortStorageBuggy_zero h.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 hN

private lemma one_half_rpow_neg_half : ((1 : ℝ) / 2) ^ (-1 / 2 : ℝ) = √2 := by
  rw [one_div, Real.inv_rpow zero_le_two, show (-1 / 2 : ℝ) = -(1 / 2) by ring,
    Real.rpow_neg zero_le_two, inv_inv, ← Real.sqrt_eq_rpow]

private lemma meromorphicIncompleteBeta_two_neg_half_half :
    Real.meromorphicIncompleteBeta 2 (-1 / 2) (1 / 2) = 3 * √2 - 4 := by
  have h := Real.meromorphicIncompleteBeta_add_one_left (a := 1) (b := -1 / 2) (z := 1 / 2)
    (fun n ↦ by positivity) (by norm_num) ⟨by norm_num, by norm_num⟩
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.meromorphicIncompleteBeta_one_neg_half_half,
    Real.rpow_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_half_rpow_neg_half] at h
  rw [h]
  ring

private lemma meromorphicIncompleteBeta_three_neg_half_half :
    Real.meromorphicIncompleteBeta 3 (-1 / 2) (1 / 2) = 23 / 6 * √2 - 16 / 3 := by
  have h := Real.meromorphicIncompleteBeta_add_one_left (a := 2) (b := -1 / 2) (z := 1 / 2)
    (fun n ↦ by positivity) (by norm_num) ⟨by norm_num, by norm_num⟩
  rw [show (2 : ℝ) + 1 = 3 by norm_num, meromorphicIncompleteBeta_two_neg_half_half,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_half_rpow_neg_half,
    show ((1 : ℝ) / 2) ^ (2 : ℝ) = 1 / 4 by norm_num] at h
  rw [h]
  ring

private lemma gpcShortTerm_witness_zero :
    gpcShortTerm 1 2 (1 / 2) 1 2 0 = 2 * √2 - 2 := by
  rw [gpcShortTerm_def]
  have h1 : (1 : ℝ) + (0 : ℕ) = 1 := by norm_num
  have h2 : -(1 / 2 : ℝ) = -1 / 2 := by ring
  have h3 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, h2, h3, Real.meromorphicIncompleteBeta_one_neg_half_half]
  norm_num

private lemma gpcShortTerm_witness_one :
    gpcShortTerm 1 2 (1 / 2) 1 2 1 = 16 - 12 * √2 := by
  rw [gpcShortTerm_def]
  have h1 : (1 : ℝ) + (1 : ℕ) = 2 := by norm_num
  have h2 : -(1 / 2 : ℝ) = -1 / 2 := by ring
  have h3 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, h2, h3, meromorphicIncompleteBeta_two_neg_half_half]
  norm_num
  ring

private lemma gpcShortTerm_witness_two :
    gpcShortTerm 1 2 (1 / 2) 1 2 2 = 92 / 3 * √2 - 128 / 3 := by
  rw [gpcShortTerm_def]
  have h1 : (1 : ℝ) + (2 : ℕ) = 3 := by norm_num
  have h2 : -(1 / 2 : ℝ) = -1 / 2 := by ring
  have h3 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, h2, h3, meromorphicIncompleteBeta_three_neg_half_half]
  norm_num
  ring

private lemma abs_gpcShortTerm_witness_zero_lt_one :
    |gpcShortTerm 1 2 (1 / 2) 1 2 0| < |gpcShortTerm 1 2 (1 / 2) 1 2 1| := by
  have hs_nn : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hs2 : (√2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h0_pos : 0 < 2 * √2 - 2 := by nlinarith
  have h1_neg : 16 - 12 * √2 < 0 := by nlinarith
  rw [gpcShortTerm_witness_zero, gpcShortTerm_witness_one, abs_of_pos h0_pos, abs_of_neg h1_neg]
  nlinarith

private lemma abs_gpcShortTerm_witness_two_lt_one :
    |gpcShortTerm 1 2 (1 / 2) 1 2 2| < |gpcShortTerm 1 2 (1 / 2) 1 2 1| := by
  have hs_nn : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hs2 : (√2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h2_pos : 0 < 92 / 3 * √2 - 128 / 3 := by nlinarith
  have h1_neg : 16 - 12 * √2 < 0 := by nlinarith
  rw [gpcShortTerm_witness_two, gpcShortTerm_witness_one, abs_of_pos h2_pos, abs_of_neg h1_neg]
  nlinarith

private lemma abs_gpcShortTerm_witness_le_two {j : ℕ} (hj : 2 ≤ j) :
    |gpcShortTerm 1 2 (1 / 2) 1 2 j| ≤ |gpcShortTerm 1 2 (1 / 2) 1 2 2| := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction m with
  | zero => simp
  | succ m ih =>
    have hdiv := abs_gpcShortTerm_succ_div_lt (a := 1) (b := 2) (by norm_num) (by norm_num)
      (1 / 2) (β := 1) (t := 2) (by norm_num) (by norm_num) (2 + m)
    have hle1 : (2 : ℝ) * (2 - 1) / (((2 + m : ℕ) : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hstep := (div_lt_one (abs_gpcShortTerm_pos (a := 1) (b := 2) (by norm_num) (by norm_num)
      (1 / 2) (β := 1) (t := 2) (by norm_num) (by norm_num) (2 + m))).mp (hdiv.trans_le hle1)
    rw [show 2 + (m + 1) = (2 + m) + 1 by omega]
    exact hstep.le.trans ih

/-- At `(a, b, α, β, t) = (1, 2, 1 / 2, 1, 2)` (`β < t < 4 * β`), every index `j ≠ 1` has
strictly smaller storage magnitude than index `1`. -/
theorem abs_gpcShortStorage_witness_lt_one {j : ℕ} (hj : j ≠ 1) :
    |gpcShortStorage 1 2 (1 / 2) 1 2 j| < |gpcShortStorage 1 2 (1 / 2) 1 2 1| := by
  have hc_pos : 0 < gpcShortConscale 1 2 (1 / 2) 1 2 :=
    gpcShortConscale_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [gpcShortStorage_def, gpcShortStorage_def, abs_mul, abs_mul, abs_of_pos hc_pos]
  refine mul_lt_mul_of_pos_left ?_ hc_pos
  rcases lt_trichotomy j 1 with hj0 | rfl | hj2
  · have hj_eq : j = 0 := by omega
    rw [hj_eq]
    exact abs_gpcShortTerm_witness_zero_lt_one
  · exact absurd rfl hj
  · exact (abs_gpcShortTerm_witness_le_two hj2).trans_lt abs_gpcShortTerm_witness_two_lt_one

/-- Even after fixing `-conscale` to `+conscale`, at `(a, b, α, β, t) = (1, 2, 1 / 2, 1, 2)`
(`β < t < 4 * β`), index `1` achieves the strict maximum absolute value across `{0, ..., N}` for
every `N ≥ 1` (`|storage j| < |storage 1|` for all `j ≠ 1`). -/
theorem isAbsArgmax_gpcShortStorage_one {N : ℕ} (hN : 1 ≤ N) :
    IsAbsArgmax (gpcShortStorage 1 2 (1 / 2) 1 2) N 1 := by
  refine ⟨hN, fun j _ ↦ ?_⟩
  by_cases hj : j = 1
  · rw [hj]
  · exact (abs_gpcShortStorage_witness_lt_one hj).le

/-- Even after fixing `-conscale` to `+conscale`, at `(a, b, α, β, t) = (1, 2, 1 / 2, 1, 2)`
(`β < t < 4 * β`), index `1` fails `IsValueArgmax` for every `N ≥ 1` because
`storage 1 < 0 < storage 0`, refuting `Ordering[storage, -1]` (lines 495, 671). -/
theorem not_isValueArgmax_gpcShortStorage_one {N : ℕ} (hN : 1 ≤ N) :
    ¬ IsValueArgmax (gpcShortStorage 1 2 (1 / 2) 1 2) N 1 := by
  intro ⟨_, hmax⟩
  have hc_pos : 0 < gpcShortConscale 1 2 (1 / 2) 1 2 :=
    gpcShortConscale_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h0_pos : 0 < gpcShortStorage 1 2 (1 / 2) 1 2 0 :=
    gpcShortStorage_zero_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hs_nn : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hs2 : (√2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h1_neg : gpcShortStorage 1 2 (1 / 2) 1 2 1 < 0 := by
    rw [gpcShortStorage_def, gpcShortTerm_witness_one]
    exact mul_neg_of_pos_of_neg hc_pos (by nlinarith)
  have hle := hmax 0 (Nat.le_trans (Nat.zero_le 1) hN)
  linarith

/-! ### Part D: Pareto Type II and Lomax Density Comparison -/

/-- Away from `t = 0`, setting location `μ = 0` in `paretoTypeIIPDFReal α β μ t` matches
`ProbabilityTheory.paretoTypeIIPDFReal α β⁻¹ t`. -/
theorem paretoTypeIIPDFReal_zero_eq_probabilityTheory {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ht : t ≠ 0) :
    paretoTypeIIPDFReal α β 0 t = ProbabilityTheory.paretoTypeIIPDFReal α β⁻¹ t := by
  rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
  · rw [paretoTypeIIPDFReal_def, sub_zero, unitStep_of_neg ht_neg, mul_zero,
      ProbabilityTheory.paretoTypeIIPDFReal_of_nonpos ht_neg.le]
  · rw [paretoTypeIIPDFReal_def, sub_zero, unitStep_of_nonneg ht_pos.le, mul_one,
      ProbabilityTheory.paretoTypeIIPDFReal_of_pos hα (inv_pos.mpr hβ) ht_pos]
    simp only [div_eq_mul_inv, mul_comm t β⁻¹, sub_eq_add_neg, neg_add']

/-- Away from `t = 0`, `lomaxPDFReal α β t` agrees with
`ProbabilityTheory.paretoTypeIIPDFReal α β⁻¹ t`. -/
theorem lomaxPDFReal_eq_probabilityTheory {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : t ≠ 0) :
    lomaxPDFReal α β t = ProbabilityTheory.paretoTypeIIPDFReal α β⁻¹ t := by
  rw [← paretoTypeIIPDFReal_zero]
  exact paretoTypeIIPDFReal_zero_eq_probabilityTheory hα hβ ht

/-- At `t = 0`, `lomaxPDFReal α β 0 = α / β ≠ 0 = ProbabilityTheory.paretoTypeIIPDFReal α β⁻¹ 0`
due to right-continuous `unitStep 0 = 1` versus the strict `0 < t` convention. -/
theorem lomaxPDFReal_zero_ne_probabilityTheory {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    lomaxPDFReal α β 0 ≠ ProbabilityTheory.paretoTypeIIPDFReal α β⁻¹ 0 := by
  rw [lomaxPDFReal_def, zero_div, add_zero, Real.one_rpow, mul_one,
    unitStep_of_nonneg le_rfl, mul_one,
    ProbabilityTheory.paretoTypeIIPDFReal_of_nonpos le_rfl]
  exact (div_pos hα hβ).ne'

end Papers.arxiv_2109_04038

end
