module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Caprio, Andrea Aveni, Sayan
   Mukherjee, "Concerning three classes of non-Diophantine arithmetics", arXiv:2102.04197 (v3),
   https://arxiv.org/abs/2102.04197, DOI: https://doi.org/10.2140/involve.2022.15.763. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2102_04197.Defs

import Mathlib.Algebra.Ring.TransferInstance

/-!
# Non-Diophantine Prearithmetics: Class $\mathbf{B}_M$

Formalization of the third class of non-Diophantine prearithmetics $\{\mathbf{B}_M\}_{M > 0}$
from Caprio, Aveni, and Mukherjee (`Template.tex`), projective with
respect to the extended real Diophantine arithmetic $\overline{\mathbf{R}}$ via the arctangent
generator $f : \overline{\mathbb{R}} \to [0, M]$.

## Main declarations

- `Papers.arxiv_2102_04197.fBM`, `Papers.arxiv_2102_04197.fBMInv`: generator and inverse
  bijection between `EReal` and `Set.Icc (0 : ℝ) M` for `0 < M`, with `_def` and `@[simp, grind =]`
  APIs.
- `Papers.arxiv_2102_04197.orderIsoBM`, `Papers.arxiv_2102_04197.homeomorphBM`: order
  isomorphism and homeomorphism `EReal ≃o Set.Icc (0 : ℝ) M` and `EReal ≃ₜ Set.Icc (0 : ℝ) M`,
  plus `Papers.arxiv_2102_04197.continuous_fBM`, `Papers.arxiv_2102_04197.continuous_fBMInv`,
  and `Papers.arxiv_2102_04197.complete_linear_order_bm`.
- `Papers.arxiv_2102_04197.botBM`, `Papers.arxiv_2102_04197.topBM`,
  `Papers.arxiv_2102_04197.zeroBM`, `Papers.arxiv_2102_04197.oneBM`,
  `Papers.arxiv_2102_04197.bmAdd`, `Papers.arxiv_2102_04197.bmMul`,
  `Papers.arxiv_2102_04197.prearithmeticBM`: carrier operations and concrete prearithmetic on
  `Set.Icc (0 : ℝ) M`, with `Papers.arxiv_2102_04197.isProjective_bm`,
  `Papers.arxiv_2102_04197.bmAddCommMonoid`,
  `Papers.arxiv_2102_04197.bmCommMonoidWithZero`, and
  `Papers.arxiv_2102_04197.bmAdd_le_bmAdd`.
- `Papers.arxiv_2102_04197.not_leftDistrib_bm`,
  `Papers.arxiv_2102_04197.not_exists_semiring_bm`,
  `Papers.arxiv_2102_04197.not_exists_semiring_ereal_extending_real`,
  `Papers.arxiv_2102_04197.not_exists_semiring_bm_extending_real`: formal disproofs of the
  unconditional semiring claim for `EReal` and $\mathbf{B}_M$, paired with restricted
  distributivity theorems `Papers.arxiv_2102_04197.bmMul_bmAdd_of_zeroBM_le` and
  `Papers.arxiv_2102_04197.bmMul_bmAdd_of_zeroBM_le_of_lt_top`.
- `Papers.arxiv_2102_04197.bmAdd_top_bot_ne_top`,
  `Papers.arxiv_2102_04197.bmAdd_top_of_ne_bot`,
  `Papers.arxiv_2102_04197.bmAdd_top_of_pos`, `Papers.arxiv_2102_04197.bmAdd_top_top`,
  `Papers.arxiv_2102_04197.bmIterateAdd`, `Papers.arxiv_2102_04197.bmIterateAdd_top`:
  counterexample and sharp identity for the heap paradox claim on $\mathbf{B}_M$.
- `Papers.arxiv_2102_04197.tendsto_fBM_partialSum_of_tendsto_ereal`,
  `Papers.arxiv_2102_04197.tendsto_fBM_partialSum_of_tendsto`,
  `Papers.arxiv_2102_04197.tendsto_fBM_partialSum_of_tendsto_atTop`,
  `Papers.arxiv_2102_04197.tendsto_fBM_partialSum_of_tendsto_atBot` (and `Finset.Icc 1 k`
  versions), `Papers.arxiv_2102_04197.exists_tendsto_fBM_abs_sum`, and concrete non-vacuity
  witnesses at `M = 2`.

## Source correspondence

`Template.tex`:

- Abstract and Table 1 (ll. 125–127, 172–188, col. 3): summary of $\mathbf{B}_M$ properties.
- Section 4 (``, ll. 672–702): `Papers.arxiv_2102_04197.fBM`,
  `Papers.arxiv_2102_04197.fBMInv`, `Papers.arxiv_2102_04197.bmAdd`,
  `Papers.arxiv_2102_04197.bmMul`, `Papers.arxiv_2102_04197.prearithmeticBM`.
- Section 4 (``, l. 721): `Papers.arxiv_2102_04197.isProjective_bm`,
  `Papers.arxiv_2102_04197.homeomorphBM`,
  `Papers.arxiv_2102_04197.complete_linear_order_bm`.
- Section 4 (``, l. 725): series convergence and heap paradox results.

## Formalization notes

- **Semiring distributivity for $\mathbf{B}_M$ and `EReal` (ll. 126, 170, 181, 673, 721)**: The
  paper states that every $\mathbf{B}_M$ is a complete totally ordered semiring, deduced from
  projectivity with respect to $\overline{\mathbf{R}}$. Because distributivity fails in `EReal`
  across signed and infinite values, it likewise fails in $\mathbf{B}_M$
  (`Papers.arxiv_2102_04197.not_leftDistrib_bm`,
  `Papers.arxiv_2102_04197.not_exists_semiring_bm`), and no `Semiring` structure on `EReal` or
  `Set.Icc (0 : ℝ) M` can satisfy the standard extended-real conditions at `0, 1, -1, ⊤`
  (`Papers.arxiv_2102_04197.not_exists_semiring_ereal_extending_real`,
  `Papers.arxiv_2102_04197.not_exists_semiring_bm_extending_real`). Restricted distributivity
  holds when both addends are at least `zeroBM`, or when the multiplier lies in `[zeroBM, topBM)`
  (`Papers.arxiv_2102_04197.bmMul_bmAdd_of_zeroBM_le`,
  `Papers.arxiv_2102_04197.bmMul_bmAdd_of_zeroBM_le_of_lt_top`).
- **Heap paradox $\forall a \in B_M, M \dotplus a = M$ (l. 725)**: The paper states
  $M \dotplus a = M$ for all $a \in B_M$. At $a = 0$ (`botBM`), `fBMInv 0 = ⊥`, and under
  Mathlib's `EReal` addition convention `⊤ + ⊥ = ⊥`, we have `M ⊞ 0 = 0 ≠ M`
  (`Papers.arxiv_2102_04197.bmAdd_top_bot_ne_top`). The sharp identity holds for all $a \ne 0$
  (`Papers.arxiv_2102_04197.bmAdd_top_of_ne_bot`,
  `Papers.arxiv_2102_04197.bmAdd_top_iff_ne_bot`).
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2102_04197

/-! ### Generator `fBM`, Inverse `fBMInv`, Order Isomorphism, and Homeomorphism -/

/-- For `0 < M` and `r : ℝ`, `M * (Real.arctan r / Real.pi + 1 / 2)` lies in `(0, M)`. -/
theorem fBM_coe_mem_Ioo {M : ℝ} (hM : 0 < M) (r : ℝ) :
    M * (Real.arctan r / Real.pi + 1 / 2) ∈ Set.Ioo 0 M := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : -(Real.pi / 2) < Real.arctan r := Real.neg_pi_div_two_lt_arctan r
  have h2 : Real.arctan r < Real.pi / 2 := Real.arctan_lt_pi_div_two r
  have hdiv1 : -(1 / 2 : ℝ) < Real.arctan r / Real.pi := by
    rw [lt_div_iff₀ hpi]
    linarith
  have hdiv2 : Real.arctan r / Real.pi < (1 / 2 : ℝ) := by
    rw [div_lt_iff₀ hpi]
    linarith
  refine ⟨mul_pos hM (by linarith), ?_⟩
  nlinarith

/-- Generator bijection `f : EReal → Set.Icc (0 : ℝ) M` for `0 < M`, sending `⊥ ↦ 0`, `⊤ ↦ M`,
and `(r : ℝ) ↦ M * (Real.arctan r / Real.pi + 1 / 2)`. -/
@[expose] noncomputable def fBM (M : ℝ) (hM : 0 < M) (x : EReal) : Set.Icc (0 : ℝ) M :=
  EReal.rec
    ⟨0, le_rfl, le_of_lt hM⟩
    (fun r ↦ ⟨M * (Real.arctan r / Real.pi + 1 / 2),
      Set.Ioo_subset_Icc_self (fBM_coe_mem_Ioo hM r)⟩)
    ⟨M, le_of_lt hM, le_rfl⟩
    x

/-- Definitional unfolding of `fBM`. -/
theorem fBM_def (M : ℝ) (hM : 0 < M) (x : EReal) :
    fBM M hM x =
      EReal.rec
        ⟨0, le_rfl, le_of_lt hM⟩
        (fun r ↦ ⟨M * (Real.arctan r / Real.pi + 1 / 2),
          Set.Ioo_subset_Icc_self (fBM_coe_mem_Ioo hM r)⟩)
        ⟨M, le_of_lt hM, le_rfl⟩
        x :=
  rfl

@[simp, grind =] theorem fBM_bot {M : ℝ} {hM : 0 < M} :
    fBM M hM ⊥ = ⟨0, le_rfl, le_of_lt hM⟩ := rfl
@[simp, grind =] theorem fBM_top {M : ℝ} {hM : 0 < M} :
    fBM M hM ⊤ = ⟨M, le_of_lt hM, le_rfl⟩ := rfl

@[simp, grind =]
theorem fBM_coe {M : ℝ} {hM : 0 < M} (r : ℝ) :
    fBM M hM (r : ℝ) = ⟨M * (Real.arctan r / Real.pi + 1 / 2),
      Set.Ioo_subset_Icc_self (fBM_coe_mem_Ioo hM r)⟩ := rfl

@[simp, grind =]
theorem fBM_zero {M : ℝ} {hM : 0 < M} :
    fBM M hM 0 = ⟨M / 2, by linarith, by linarith⟩ := by
  rw [← EReal.coe_zero, fBM_coe]
  ext
  simp only [Real.arctan_zero, zero_div, zero_add]
  ring

@[simp, grind =]
theorem fBM_one {M : ℝ} {hM : 0 < M} :
    fBM M hM 1 = ⟨3 * M / 4, by linarith, by linarith⟩ := by
  rw [← EReal.coe_one, fBM_coe]
  ext
  simp only [Real.arctan_one]
  field_simp [Real.pi_ne_zero]
  ring

/-- Positivity of `fBM M hM (r : ℝ)` for real `r`. -/
theorem fBM_coe_pos {M : ℝ} (hM : 0 < M) (r : ℝ) : 0 < (fBM M hM (r : ℝ) : ℝ) :=
  (fBM_coe_mem_Ioo hM r).1

/-- Strict upper bound `M` on `fBM M hM (r : ℝ)` for real `r`. -/
theorem fBM_coe_lt {M : ℝ} (hM : 0 < M) (r : ℝ) : (fBM M hM (r : ℝ) : ℝ) < M :=
  (fBM_coe_mem_Ioo hM r).2

/-- Inverse projector `f⁻¹ : Set.Icc (0 : ℝ) M → EReal` for `0 < M`, sending `0 ↦ ⊥`, `M ↦ ⊤`,
and interior points `y ∈ (0, M)` to `Real.tan (Real.pi / M * (y - M / 2))`. -/
@[expose] noncomputable def fBMInv (M : ℝ) (hM : 0 < M) (y : Set.Icc (0 : ℝ) M) : EReal := by
  classical
  exact if y = ⟨0, le_rfl, le_of_lt hM⟩ then ⊥
    else if y = ⟨M, le_of_lt hM, le_rfl⟩ then ⊤
    else (Real.tan (Real.pi / M * ((y : ℝ) - M / 2)) : EReal)

/-- Definitional unfolding of `fBMInv`. -/
theorem fBMInv_def (M : ℝ) (hM : 0 < M) (y : Set.Icc (0 : ℝ) M) :
    fBMInv M hM y =
      by classical exact if y = ⟨0, le_rfl, le_of_lt hM⟩ then ⊥
        else if y = ⟨M, le_of_lt hM, le_rfl⟩ then ⊤
        else (Real.tan (Real.pi / M * ((y : ℝ) - M / 2)) : EReal) :=
  rfl

@[simp, grind =]
theorem fBMInv_bot {M : ℝ} {hM : 0 < M} :
    fBMInv M hM ⟨0, le_rfl, le_of_lt hM⟩ = ⊥ := by
  classical
  simp [fBMInv]

@[simp, grind =]
theorem fBMInv_top {M : ℝ} {hM : 0 < M} :
    fBMInv M hM ⟨M, le_of_lt hM, le_rfl⟩ = ⊤ := by
  classical
  have hne : (⟨M, le_of_lt hM, le_rfl⟩ : Set.Icc (0 : ℝ) M) ≠ ⟨0, le_rfl, le_of_lt hM⟩ := by
    intro h
    exact hM.ne' (congrArg Subtype.val h)
  simp [fBMInv, hne]

@[simp, grind =]
theorem fBMInv_of_mem_Ioo {M : ℝ} {hM : 0 < M} {y : Set.Icc (0 : ℝ) M}
    (hy : (y : ℝ) ∈ Set.Ioo 0 M) :
    fBMInv M hM y = (Real.tan (Real.pi / M * ((y : ℝ) - M / 2)) : EReal) := by
  classical
  have h0 : y ≠ ⟨0, le_rfl, le_of_lt hM⟩ := fun h ↦ hy.1.ne' (congrArg Subtype.val h)
  have h1 : y ≠ ⟨M, le_of_lt hM, le_rfl⟩ := fun h ↦ hy.2.ne (congrArg Subtype.val h)
  simp [fBMInv, h0, h1]

/-! ### Distinguished Elements of `B_M` -/

/-- Minimal (bottom) element `0` of `B_M = [0, M]`, corresponding to `⊥ : EReal`. -/
@[expose] noncomputable def botBM (M : ℝ) (hM : 0 < M) : Set.Icc (0 : ℝ) M :=
  ⟨0, le_rfl, le_of_lt hM⟩

/-- Definitional unfolding of `botBM`. -/
theorem botBM_def (M : ℝ) (hM : 0 < M) : botBM M hM = ⟨0, le_rfl, le_of_lt hM⟩ := rfl

/-- Maximal (top) element `M` of `B_M = [0, M]`, corresponding to `⊤ : EReal`. -/
@[expose] noncomputable def topBM (M : ℝ) (hM : 0 < M) : Set.Icc (0 : ℝ) M :=
  ⟨M, le_of_lt hM, le_rfl⟩

/-- Definitional unfolding of `topBM`. -/
theorem topBM_def (M : ℝ) (hM : 0 < M) : topBM M hM = ⟨M, le_of_lt hM, le_rfl⟩ := rfl

/-- Additive identity `fBM M hM 0` in `B_M`, with real value `M / 2`. -/
@[expose] noncomputable def zeroBM (M : ℝ) (hM : 0 < M) : Set.Icc (0 : ℝ) M := fBM M hM 0

/-- Definitional unfolding of `zeroBM`. -/
theorem zeroBM_def (M : ℝ) (hM : 0 < M) : zeroBM M hM = fBM M hM 0 := rfl

/-- Multiplicative identity `fBM M hM 1` in `B_M`, with real value `3 * M / 4`. -/
@[expose] noncomputable def oneBM (M : ℝ) (hM : 0 < M) : Set.Icc (0 : ℝ) M := fBM M hM 1

/-- Definitional unfolding of `oneBM`. -/
theorem oneBM_def (M : ℝ) (hM : 0 < M) : oneBM M hM = fBM M hM 1 := rfl

@[simp, grind =] theorem coe_botBM {M : ℝ} {hM : 0 < M} : (botBM M hM : ℝ) = 0 := rfl
@[simp, grind =] theorem coe_topBM {M : ℝ} {hM : 0 < M} : (topBM M hM : ℝ) = M := rfl

@[simp, grind =]
theorem coe_zeroBM {M : ℝ} {hM : 0 < M} : (zeroBM M hM : ℝ) = M / 2 := by
  rw [zeroBM_def, fBM_zero]

@[simp, grind =]
theorem coe_oneBM {M : ℝ} {hM : 0 < M} : (oneBM M hM : ℝ) = 3 * M / 4 := by
  rw [oneBM_def, fBM_one]

/-- `fBM M hM ⊥` equals `botBM M hM`. -/
theorem fBM_bot_eq_botBM {M : ℝ} {hM : 0 < M} : fBM M hM ⊥ = botBM M hM := rfl
/-- `fBM M hM ⊤` equals `topBM M hM`. -/
theorem fBM_top_eq_topBM {M : ℝ} {hM : 0 < M} : fBM M hM ⊤ = topBM M hM := rfl
/-- `fBM M hM 0` equals `zeroBM M hM`. -/
theorem fBM_zero_eq_zeroBM {M : ℝ} {hM : 0 < M} : fBM M hM 0 = zeroBM M hM := rfl
/-- `fBM M hM 1` equals `oneBM M hM`. -/
theorem fBM_one_eq_oneBM {M : ℝ} {hM : 0 < M} : fBM M hM 1 = oneBM M hM := rfl

@[simp, grind =] theorem fBMInv_botBM {M : ℝ} {hM : 0 < M} :
    fBMInv M hM (botBM M hM) = ⊥ := fBMInv_bot
@[simp, grind =] theorem fBMInv_topBM {M : ℝ} {hM : 0 < M} :
    fBMInv M hM (topBM M hM) = ⊤ := fBMInv_top

/-- `fBMInv M hM` sends `zeroBM M hM` to `0 : EReal`. -/
@[grind =]
theorem fBMInv_zeroBM {M : ℝ} {hM : 0 < M} : fBMInv M hM (zeroBM M hM) = 0 := by
  have hmem : (zeroBM M hM : ℝ) ∈ Set.Ioo 0 M := by
    rw [coe_zeroBM]
    exact ⟨by linarith, by linarith⟩
  rw [fBMInv_of_mem_Ioo hmem, coe_zeroBM]
  simp

@[simp, grind =]
theorem fBMInv_oneBM {M : ℝ} {hM : 0 < M} : fBMInv M hM (oneBM M hM) = 1 := by
  have hmem : (oneBM M hM : ℝ) ∈ Set.Ioo 0 M := by
    rw [coe_oneBM]
    exact ⟨by linarith, by linarith⟩
  rw [fBMInv_of_mem_Ioo hmem, coe_oneBM]
  have harg : Real.pi / M * (3 * M / 4 - M / 2) = Real.pi / 4 := by
    field_simp [hM.ne']
    ring
  rw [harg, Real.tan_pi_div_four, EReal.coe_one]

/-- Left inverse identity `fBMInv M hM (fBM M hM x) = x`. -/
@[simp, grind =]
theorem fBMInv_fBM {M : ℝ} {hM : 0 < M} (x : EReal) :
    fBMInv M hM (fBM M hM x) = x := by
  induction x with
  | bot => simp
  | top => simp
  | coe r =>
    rw [fBMInv_of_mem_Ioo (fBM_coe_mem_Ioo hM r), fBM_coe]
    dsimp only
    have harg : Real.pi / M * (M * (Real.arctan r / Real.pi + 1 / 2) - M / 2) =
        Real.arctan r := by
      field_simp [hM.ne', Real.pi_ne_zero]
      ring
    rw [harg, Real.tan_arctan]

/-- Right inverse identity `fBM M hM (fBMInv M hM y) = y`. -/
@[simp, grind =]
theorem fBM_fBMInv {M : ℝ} {hM : 0 < M} (y : Set.Icc (0 : ℝ) M) :
    fBM M hM (fBMInv M hM y) = y := by
  by_cases hy0 : (y : ℝ) = 0
  · have hy_eq : y = botBM M hM := Subtype.ext hy0
    rw [hy_eq, fBMInv_botBM, fBM_bot, botBM_def]
  · by_cases hyM : (y : ℝ) = M
    · have hy_eq : y = topBM M hM := Subtype.ext hyM
      rw [hy_eq, fBMInv_topBM, fBM_top, topBM_def]
    · have hy_mem : (y : ℝ) ∈ Set.Ioo 0 M :=
        ⟨lt_of_le_of_ne y.2.1 (Ne.symm hy0), lt_of_le_of_ne y.2.2 hyM⟩
      rw [fBMInv_of_mem_Ioo hy_mem, fBM_coe]
      ext
      dsimp only
      have harg_gt : -(Real.pi / 2) < Real.pi / M * ((y : ℝ) - M / 2) := by
        have h1 : -(M / 2) < (y : ℝ) - M / 2 := by linarith [hy_mem.1]
        have hpos : 0 < Real.pi / M := div_pos Real.pi_pos hM
        calc -(Real.pi / 2) = Real.pi / M * (-(M / 2)) := by
              field_simp [hM.ne']
          _ < Real.pi / M * ((y : ℝ) - M / 2) := mul_lt_mul_of_pos_left h1 hpos
      have harg_lt : Real.pi / M * ((y : ℝ) - M / 2) < Real.pi / 2 := by
        have h2 : (y : ℝ) - M / 2 < M / 2 := by linarith [hy_mem.2]
        have hpos : 0 < Real.pi / M := div_pos Real.pi_pos hM
        calc Real.pi / M * ((y : ℝ) - M / 2) < Real.pi / M * (M / 2) :=
              mul_lt_mul_of_pos_left h2 hpos
          _ = Real.pi / 2 := by field_simp [hM.ne']
      rw [Real.arctan_tan harg_gt harg_lt]
      field_simp [hM.ne', Real.pi_ne_zero]
      ring

/-- The generator `fBM M hM` is strictly increasing on `EReal`. -/
theorem strictMono_fBM (M : ℝ) (hM : 0 < M) : StrictMono (fBM M hM) := by
  intro x y hxy
  change (fBM M hM x : ℝ) < (fBM M hM y : ℝ)
  induction x with
  | bot =>
    induction y with
    | bot => exact (lt_irrefl _ hxy).elim
    | coe r => simpa [fBM_bot] using fBM_coe_pos hM r
    | top => simpa using hM
  | coe r =>
    induction y with
    | bot => exact (not_lt_of_gt (EReal.bot_lt_coe r) hxy).elim
    | coe s =>
      have hrs : r < s := EReal.coe_lt_coe_iff.mp hxy
      have hdiv : Real.arctan r / Real.pi < Real.arctan s / Real.pi :=
        div_lt_div_of_pos_right (Real.arctan_strictMono hrs) Real.pi_pos
      simp only [fBM_coe]
      exact mul_lt_mul_of_pos_left (by linarith) hM
    | top => simpa [fBM_top] using fBM_coe_lt hM r
  | top => exact (not_top_lt hxy).elim

/-- Order isomorphism `EReal ≃o Set.Icc (0 : ℝ) M` induced by `fBM` and `fBMInv`. -/
@[expose] noncomputable def orderIsoBM (M : ℝ) (hM : 0 < M) : EReal ≃o Set.Icc (0 : ℝ) M where
  toFun := fBM M hM
  invFun := fBMInv M hM
  left_inv := fBMInv_fBM
  right_inv := fBM_fBMInv
  map_rel_iff' := (strictMono_fBM M hM).le_iff_le

/-- Definitional unfolding of `orderIsoBM`. -/
theorem orderIsoBM_def (M : ℝ) (hM : 0 < M) :
    orderIsoBM M hM =
      ⟨⟨fBM M hM, fBMInv M hM, fBMInv_fBM, fBM_fBMInv⟩, (strictMono_fBM M hM).le_iff_le⟩ :=
  rfl

@[simp, grind =]
theorem orderIsoBM_apply {M : ℝ} {hM : 0 < M} (x : EReal) : orderIsoBM M hM x = fBM M hM x := rfl

@[simp, grind =]
theorem orderIsoBM_symm_apply {M : ℝ} {hM : 0 < M} (y : Set.Icc (0 : ℝ) M) :
    (orderIsoBM M hM).symm y = fBMInv M hM y := rfl

/-- The inverse `fBMInv M hM` is strictly increasing on `Set.Icc (0 : ℝ) M`. -/
theorem strictMono_fBMInv (M : ℝ) (hM : 0 < M) : StrictMono (fBMInv M hM) :=
  (orderIsoBM M hM).symm.strictMono

/-- Homeomorphism `EReal ≃ₜ Set.Icc (0 : ℝ) M` induced by `orderIsoBM`. -/
@[expose] noncomputable def homeomorphBM (M : ℝ) (hM : 0 < M) : EReal ≃ₜ Set.Icc (0 : ℝ) M :=
  (orderIsoBM M hM).toHomeomorph

/-- Definitional unfolding of `homeomorphBM`. -/
theorem homeomorphBM_def (M : ℝ) (hM : 0 < M) :
    homeomorphBM M hM = (orderIsoBM M hM).toHomeomorph := rfl

@[simp, grind =]
theorem homeomorphBM_apply {M : ℝ} {hM : 0 < M} (x : EReal) :
    homeomorphBM M hM x = fBM M hM x := rfl

@[simp, grind =]
theorem homeomorphBM_symm_apply {M : ℝ} {hM : 0 < M} (y : Set.Icc (0 : ℝ) M) :
    (homeomorphBM M hM).symm y = fBMInv M hM y := rfl

/-- Continuity of `fBM M hM : EReal → Set.Icc (0 : ℝ) M`. -/
@[continuity, fun_prop]
theorem continuous_fBM (M : ℝ) (hM : 0 < M) : Continuous (fBM M hM) :=
  (homeomorphBM M hM).continuous

/-- Continuity of `fBMInv M hM : Set.Icc (0 : ℝ) M → EReal`. -/
@[continuity, fun_prop]
theorem continuous_fBMInv (M : ℝ) (hM : 0 < M) : Continuous (fBMInv M hM) :=
  (homeomorphBM M hM).continuous_invFun

/-- `Set.Icc (0 : ℝ) M` carries a `CompleteLinearOrder` compatible with the subtype order and
preserving arbitrary `sSup` and `sInf` along `fBM` / `fBMInv`. -/
theorem complete_linear_order_bm (M : ℝ) (hM : 0 < M) :
    ∃ L : CompleteLinearOrder (Set.Icc (0 : ℝ) M),
      L.toLinearOrder = Subtype.instLinearOrder _ ∧
      (∀ S : Set (Set.Icc (0 : ℝ) M),
        @sSup _ L.toSupSet S = fBM M hM (sSup (fBMInv M hM '' S))) ∧
      (∀ S : Set (Set.Icc (0 : ℝ) M),
        @sInf _ L.toInfSet S = fBM M hM (sInf (fBMInv M hM '' S))) := by
  let L : CompleteLinearOrder (Set.Icc (0 : ℝ) M) := iccCompleteLinearOrder (le_of_lt hM)
  have hL : L.toLinearOrder = Subtype.instLinearOrder _ :=
    iccCompleteLinearOrder_toLinearOrder (le_of_lt hM)
  have hle {x y : Set.Icc (0 : ℝ) M} : @LE.le _ L.toLE x y ↔ x ≤ y := by
    change @LE.le _ L.toLinearOrder.toLE x y ↔ x ≤ y
    rw [hL]
  refine ⟨L, hL, fun S ↦ ?_, fun S ↦ ?_⟩
  · refine @le_antisymm _ L.toPartialOrder _ _
      (@sSup_le _ L.toCompleteSemilatticeSup _ _ fun y hy ↦ ?_) ?_
    · rw [hle, ← fBM_fBMInv y]
      exact (strictMono_fBM M hM).monotone (le_sSup ⟨y, hy, rfl⟩)
    · rw [hle, ← fBM_fBMInv (@sSup _ L.toSupSet S)]
      refine (strictMono_fBM M hM).monotone (sSup_le ?_)
      rintro x ⟨y, hy, rfl⟩
      exact (strictMono_fBMInv M hM).monotone
        (hle.mp (@le_sSup _ L.toCompleteSemilatticeSup _ _ hy))
  · refine @le_antisymm _ L.toPartialOrder _ _ ?_
      (@le_sInf _ L.toCompleteSemilatticeInf _ _ fun y hy ↦ ?_)
    · rw [hle, ← fBM_fBMInv (@sInf _ L.toInfSet S)]
      refine (strictMono_fBM M hM).monotone (le_sInf ?_)
      rintro x ⟨y, hy, rfl⟩
      exact (strictMono_fBMInv M hM).monotone
        (hle.mp (@sInf_le _ L.toCompleteSemilatticeInf _ _ hy))
    · rw [hle, ← fBM_fBMInv y]
      exact (strictMono_fBM M hM).monotone (sInf_le ⟨y, hy, rfl⟩)

/-! ### Concrete Prearithmetic `B_M` and Projectivity -/

/-- Addition `a ⊞ b := f(f⁻¹(a) + f⁻¹(b))` in `B_M`. -/
@[expose] noncomputable def bmAdd (M : ℝ) (hM : 0 < M) (a b : Set.Icc (0 : ℝ) M) :
    Set.Icc (0 : ℝ) M :=
  fBM M hM (fBMInv M hM a + fBMInv M hM b)

/-- Definitional unfolding of `bmAdd`. -/
theorem bmAdd_def (M : ℝ) (hM : 0 < M) :
    bmAdd M hM = fun a b ↦ fBM M hM (fBMInv M hM a + fBMInv M hM b) := rfl

/-- Multiplication `a ⊠ b := f(f⁻¹(a) × f⁻¹(b))` in `B_M`. -/
@[expose] noncomputable def bmMul (M : ℝ) (hM : 0 < M) (a b : Set.Icc (0 : ℝ) M) :
    Set.Icc (0 : ℝ) M :=
  fBM M hM (fBMInv M hM a * fBMInv M hM b)

/-- Definitional unfolding of `bmMul`. -/
theorem bmMul_def (M : ℝ) (hM : 0 < M) :
    bmMul M hM = fun a b ↦ fBM M hM (fBMInv M hM a * fBMInv M hM b) := rfl

@[simp, grind =] theorem fBMInv_bmAdd {M : ℝ} {hM : 0 < M} (a b : Set.Icc (0 : ℝ) M) :
    fBMInv M hM (bmAdd M hM a b) = fBMInv M hM a + fBMInv M hM b := fBMInv_fBM _
@[simp, grind =] theorem fBMInv_bmMul {M : ℝ} {hM : 0 < M} (a b : Set.Icc (0 : ℝ) M) :
    fBMInv M hM (bmMul M hM a b) = fBMInv M hM a * fBMInv M hM b := fBMInv_fBM _

/-- Compatibility of `fBM` with `EReal` addition. -/
theorem fBM_add {M : ℝ} {hM : 0 < M} (x y : EReal) :
    fBM M hM (x + y) = bmAdd M hM (fBM M hM x) (fBM M hM y) := by simp [bmAdd]

/-- Compatibility of `fBM` with `EReal` multiplication. -/
theorem fBM_mul {M : ℝ} {hM : 0 < M} (x y : EReal) :
    fBM M hM (x * y) = bmMul M hM (fBM M hM x) (fBM M hM y) := by simp [bmMul]

/-- The concrete non-Diophantine prearithmetic `B_M = ([0, M], ⊞, ⊠, ≤)` for `0 < M`. -/
@[expose] noncomputable def prearithmeticBM (M : ℝ) (hM : 0 < M) :
    Prearithmetic (Set.Icc (0 : ℝ) M) where
  add := bmAdd M hM
  mul := bmMul M hM
  order := inferInstance

/-- Definitional unfolding of `prearithmeticBM`. -/
theorem prearithmeticBM_def (M : ℝ) (hM : 0 < M) :
    prearithmeticBM M hM = ⟨bmAdd M hM, bmMul M hM, inferInstance⟩ := rfl

@[simp, grind =]
theorem prearithmeticBM_add {M : ℝ} {hM : 0 < M} (a b : Set.Icc (0 : ℝ) M) :
    (prearithmeticBM M hM).add a b = bmAdd M hM a b := rfl

@[simp, grind =]
theorem prearithmeticBM_mul {M : ℝ} {hM : 0 < M} (a b : Set.Icc (0 : ℝ) M) :
    (prearithmeticBM M hM).mul a b = bmMul M hM a b := rfl

@[simp, grind =]
theorem prearithmeticBM_order {M : ℝ} {hM : 0 < M} :
    (prearithmeticBM M hM).order = (inferInstance : PartialOrder (Set.Icc (0 : ℝ) M)) := rfl

/-- `B_M` is projective with respect to `erealPrearithmetic` via `homeomorphBM`. -/
theorem isProjective_bm (M : ℝ) (hM : 0 < M) :
    IsProjective (prearithmeticBM M hM) erealPrearithmetic (homeomorphBM M hM).toEquiv := by
  rw [isProjective_iff]
  intro a b
  simp [bmAdd, bmMul]

/-- Associativity of `bmAdd`. -/
theorem bmAdd_assoc {M : ℝ} {hM : 0 < M} (a b c : Set.Icc (0 : ℝ) M) :
    bmAdd M hM (bmAdd M hM a b) c = bmAdd M hM a (bmAdd M hM b c) := by simp [bmAdd, add_assoc]

/-- Commutativity of `bmAdd`. -/
theorem bmAdd_comm {M : ℝ} {hM : 0 < M} (a b : Set.Icc (0 : ℝ) M) :
    bmAdd M hM a b = bmAdd M hM b a := by simp [bmAdd, add_comm]

@[simp, grind =]
theorem bmAdd_zero {M : ℝ} {hM : 0 < M} (a : Set.Icc (0 : ℝ) M) :
    bmAdd M hM a (zeroBM M hM) = a := by simp [bmAdd, fBMInv_zeroBM]

@[simp, grind =]
theorem zero_bmAdd {M : ℝ} {hM : 0 < M} (a : Set.Icc (0 : ℝ) M) :
    bmAdd M hM (zeroBM M hM) a = a := by simp [bmAdd, fBMInv_zeroBM]

/-- Associativity of `bmMul`. -/
theorem bmMul_assoc {M : ℝ} {hM : 0 < M} (a b c : Set.Icc (0 : ℝ) M) :
    bmMul M hM (bmMul M hM a b) c = bmMul M hM a (bmMul M hM b c) := by simp [bmMul, mul_assoc]

/-- Commutativity of `bmMul`. -/
theorem bmMul_comm {M : ℝ} {hM : 0 < M} (a b : Set.Icc (0 : ℝ) M) :
    bmMul M hM a b = bmMul M hM b a := by simp [bmMul, mul_comm]

@[simp, grind =]
theorem bmMul_one {M : ℝ} {hM : 0 < M} (a : Set.Icc (0 : ℝ) M) :
    bmMul M hM a (oneBM M hM) = a := by simp [bmMul]

@[simp, grind =]
theorem one_bmMul {M : ℝ} {hM : 0 < M} (a : Set.Icc (0 : ℝ) M) :
    bmMul M hM (oneBM M hM) a = a := by simp [bmMul]

@[simp, grind =]
theorem bmMul_zero {M : ℝ} {hM : 0 < M} (a : Set.Icc (0 : ℝ) M) :
    bmMul M hM a (zeroBM M hM) = zeroBM M hM := by
  rw [bmMul, fBMInv_zeroBM, mul_zero, fBM_zero_eq_zeroBM]

@[simp, grind =]
theorem zero_bmMul {M : ℝ} {hM : 0 < M} (a : Set.Icc (0 : ℝ) M) :
    bmMul M hM (zeroBM M hM) a = zeroBM M hM := by
  rw [bmMul, fBMInv_zeroBM, zero_mul, fBM_zero_eq_zeroBM]

/-- Explicit `AddCommMonoid` structure on `B_M` (`Set.Icc (0 : ℝ) M`) with operation `bmAdd` and
neutral element `zeroBM` (not installed as a global instance). -/
@[expose, instance_reducible]
noncomputable def bmAddCommMonoid (M : ℝ) (hM : 0 < M) :
    AddCommMonoid (Set.Icc (0 : ℝ) M) where
  add := bmAdd M hM; add_assoc := bmAdd_assoc; zero := zeroBM M hM; zero_add := zero_bmAdd
  add_zero := bmAdd_zero; nsmul := @nsmulRec _ ⟨zeroBM M hM⟩ ⟨bmAdd M hM⟩
  nsmul_zero _ := rfl; nsmul_succ _ _ := rfl; add_comm := bmAdd_comm

/-- Definitional unfolding of `bmAddCommMonoid`. -/
theorem bmAddCommMonoid_def (M : ℝ) (hM : 0 < M) :
    bmAddCommMonoid M hM =
      { add := bmAdd M hM, add_assoc := bmAdd_assoc, zero := zeroBM M hM,
        zero_add := zero_bmAdd, add_zero := bmAdd_zero,
        nsmul := @nsmulRec _ ⟨zeroBM M hM⟩ ⟨bmAdd M hM⟩,
        nsmul_zero := fun _ ↦ rfl, nsmul_succ := fun _ _ ↦ rfl, add_comm := bmAdd_comm } := rfl

/-- Explicit `CommMonoidWithZero` structure on `B_M` (`Set.Icc (0 : ℝ) M`) with multiplication
`bmMul`, multiplicative identity `oneBM`, and zero `zeroBM` (not installed globally). -/
@[expose, instance_reducible]
noncomputable def bmCommMonoidWithZero (M : ℝ) (hM : 0 < M) :
    CommMonoidWithZero (Set.Icc (0 : ℝ) M) where
  mul := bmMul M hM; mul_assoc := bmMul_assoc; one := oneBM M hM; one_mul := one_bmMul
  mul_one := bmMul_one; zero := zeroBM M hM; zero_mul := zero_bmMul; mul_zero := bmMul_zero
  mul_comm := bmMul_comm

/-- Definitional unfolding of `bmCommMonoidWithZero`. -/
theorem bmCommMonoidWithZero_def (M : ℝ) (hM : 0 < M) :
    bmCommMonoidWithZero M hM =
      { mul := bmMul M hM, mul_assoc := bmMul_assoc, one := oneBM M hM,
        one_mul := one_bmMul, mul_one := bmMul_one, zero := zeroBM M hM,
        zero_mul := zero_bmMul, mul_zero := bmMul_zero, mul_comm := bmMul_comm } := rfl

/-- Order monotonicity of `bmAdd` in both arguments. -/
theorem bmAdd_le_bmAdd {M : ℝ} {hM : 0 < M} {a₁ a₂ b₁ b₂ : Set.Icc (0 : ℝ) M}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : bmAdd M hM a₁ b₁ ≤ bmAdd M hM a₂ b₂ :=
  (orderIsoBM M hM).monotone
    (add_le_add ((strictMono_fBMInv M hM).monotone ha) ((strictMono_fBMInv M hM).monotone hb))

/-! ### Failure of Semiring Distributivity and Restricted Distributivity -/

/-- Left distributivity of `bmMul` over `bmAdd` fails in `B_M` for every `M > 0`, witnessed by
`a = botBM M hM`, `b = oneBM M hM`, and `c = fBM M hM ((-1 : ℝ) : EReal)`. -/
theorem not_leftDistrib_bm {M : ℝ} (hM : 0 < M) :
    ¬ ∀ a b c : Set.Icc (0 : ℝ) M,
      bmMul M hM a (bmAdd M hM b c) = bmAdd M hM (bmMul M hM a b) (bmMul M hM a c) := by
  intro hdist
  have h := hdist (botBM M hM) (oneBM M hM) (fBM M hM ((-1 : ℝ) : EReal))
  have hlhs : bmMul M hM (botBM M hM) (bmAdd M hM (oneBM M hM) (fBM M hM ((-1 : ℝ) : EReal))) =
      zeroBM M hM := by
    simp only [bmMul, bmAdd, fBMInv_botBM, fBMInv_oneBM, fBMInv_fBM]
    have hsum : (1 : EReal) + ((-1 : ℝ) : EReal) = 0 := by
      rw [← EReal.coe_one, ← EReal.coe_add]
      norm_num
    rw [hsum, mul_zero, fBM_zero_eq_zeroBM]
  have hrhs : bmAdd M hM (bmMul M hM (botBM M hM) (oneBM M hM))
      (bmMul M hM (botBM M hM) (fBM M hM ((-1 : ℝ) : EReal))) = botBM M hM := by
    simp only [bmAdd, bmMul, fBMInv_botBM, fBMInv_oneBM, fBMInv_fBM, mul_one]
    rw [EReal.bot_mul_coe_of_neg (by norm_num : (-1 : ℝ) < 0), EReal.bot_add, fBM_bot_eq_botBM]
  rw [hlhs, hrhs] at h
  have hval : (zeroBM M hM : ℝ) = (botBM M hM : ℝ) := congrArg Subtype.val h
  simp only [coe_zeroBM, coe_botBM] at hval
  linarith

/-- No `Semiring` structure on `Set.Icc (0 : ℝ) M` can have addition `bmAdd M hM` and
multiplication `bmMul M hM`. -/
theorem not_exists_semiring_bm {M : ℝ} (hM : 0 < M) :
    ¬ ∃ S : Semiring (Set.Icc (0 : ℝ) M),
      S.add = bmAdd M hM ∧ S.mul = bmMul M hM := by
  rintro ⟨S, hadd, hmul⟩
  refine not_leftDistrib_bm hM fun a b c ↦ ?_
  have h := @Distrib.left_distrib _ S.toDistrib a b c
  change S.mul a (S.add b c) = S.add (S.mul a b) (S.mul a c) at h
  simpa [hadd, hmul] using h

/-- Structural impossibility on `EReal`: no `Semiring EReal` satisfies `S.zero = 0`, `S.one = 1`,
`S.add 1 (-1) = 0`, `S.add ⊤ ⊤ = ⊤`, and `S.mul (-1) ⊤ = ⊥`. -/
theorem not_exists_semiring_ereal_extending_real :
    ¬ ∃ S : Semiring EReal,
      S.zero = 0 ∧
      S.one = 1 ∧
      S.add (1 : ℝ) ((-1 : ℝ) : EReal) = 0 ∧
      S.add ⊤ ⊤ = ⊤ ∧
      S.mul ((-1 : ℝ) : EReal) ⊤ = ⊥ := by
  rintro ⟨S, hz, ho, hinv, htop, hneg⟩
  have h1 : S.add ⊤ ⊥ = 0 := by
    have hmul_one : S.mul (1 : ℝ) ⊤ = ⊤ := by
      have h := @MulOneClass.one_mul _ S.toMulOneClass ⊤
      change S.mul S.one ⊤ = ⊤ at h
      simpa [ho, EReal.coe_one] using h
    have hmul_zero : S.mul 0 ⊤ = 0 := by
      have h := @MulZeroClass.zero_mul _ S.toMulZeroClass ⊤
      change S.mul S.zero ⊤ = S.zero at h
      simpa [hz] using h
    have hr : S.mul (S.add (1 : ℝ) ((-1 : ℝ) : EReal)) ⊤ =
        S.add (S.mul (1 : ℝ) ⊤) (S.mul ((-1 : ℝ) : EReal) ⊤) :=
      @Distrib.right_distrib _ S.toDistrib (1 : ℝ) ((-1 : ℝ) : EReal) ⊤
    rw [hinv, hmul_zero, hmul_one, hneg] at hr
    exact hr.symm
  have h2 : S.add ⊤ 0 = ⊤ := by
    have h := @AddMonoid.add_zero _ S.toAddMonoid ⊤
    change S.add ⊤ S.zero = ⊤ at h
    simpa [hz] using h
  have hassoc : S.add (S.add ⊤ ⊤) ⊥ = S.add ⊤ (S.add ⊤ ⊥) :=
    @AddSemigroup.add_assoc _ S.toAddSemigroup ⊤ ⊤ ⊥
  rw [htop, h1, h2] at hassoc
  exact EReal.zero_ne_top hassoc

/-- Transferred structural impossibility on `B_M`: no `Semiring` on `Set.Icc (0 : ℝ) M` extends
real arithmetic on `{0, 1, -1}` and standard extended-real behavior at `⊤`. -/
theorem not_exists_semiring_bm_extending_real {M : ℝ} (hM : 0 < M) :
    ¬ ∃ S : Semiring (Set.Icc (0 : ℝ) M),
      S.zero = zeroBM M hM ∧
      S.one = oneBM M hM ∧
      S.add (oneBM M hM) (fBM M hM ((-1 : ℝ) : EReal)) = zeroBM M hM ∧
      S.add (topBM M hM) (topBM M hM) = topBM M hM ∧
      S.mul (fBM M hM ((-1 : ℝ) : EReal)) (topBM M hM) = botBM M hM := by
  rintro ⟨S, hz, ho, hinv, htop, hneg⟩
  let _ : Semiring (Set.Icc (0 : ℝ) M) := S
  let e : EReal ≃ Set.Icc (0 : ℝ) M := (orderIsoBM M hM).toEquiv
  let S' : Semiring EReal := e.semiring
  refine not_exists_semiring_ereal_extending_real ⟨S', ?_, ?_, ?_, ?_, ?_⟩
  · change fBMInv M hM S.zero = 0
    simp [hz, fBMInv_zeroBM]
  · change fBMInv M hM S.one = 1
    simp [ho]
  · change fBMInv M hM (S.add (fBM M hM (1 : ℝ)) (fBM M hM ((-1 : ℝ) : EReal))) = 0
    rw [EReal.coe_one, fBM_one_eq_oneBM, hinv, fBMInv_zeroBM]
  · change fBMInv M hM (S.add (fBM M hM ⊤) (fBM M hM ⊤)) = ⊤
    rw [fBM_top_eq_topBM, htop, fBMInv_topBM]
  · change fBMInv M hM (S.mul (fBM M hM ((-1 : ℝ) : EReal)) (fBM M hM ⊤)) = ⊥
    rw [fBM_top_eq_topBM, hneg, fBMInv_botBM]

/-- Repaired left distributivity in `B_M` when both addends satisfy `zeroBM M hM ≤ b` and
`zeroBM M hM ≤ c`. -/
theorem bmMul_bmAdd_of_zeroBM_le {M : ℝ} {hM : 0 < M} {a b c : Set.Icc (0 : ℝ) M}
    (hb : zeroBM M hM ≤ b) (hc : zeroBM M hM ≤ c) :
    bmMul M hM a (bmAdd M hM b c) = bmAdd M hM (bmMul M hM a b) (bmMul M hM a c) := by
  have hb0 : 0 ≤ fBMInv M hM b := by
    simpa [fBMInv_zeroBM] using (strictMono_fBMInv M hM).monotone hb
  have hc0 : 0 ≤ fBMInv M hM c := by
    simpa [fBMInv_zeroBM] using (strictMono_fBMInv M hM).monotone hc
  simp only [bmMul, bmAdd, fBMInv_fBM]
  rw [EReal.left_distrib_of_nonneg hb0 hc0]

/-- Repaired right distributivity in `B_M` when both addends satisfy `zeroBM M hM ≤ a` and
`zeroBM M hM ≤ b`. -/
theorem bmAdd_bmMul_of_zeroBM_le {M : ℝ} {hM : 0 < M} {a b c : Set.Icc (0 : ℝ) M}
    (ha : zeroBM M hM ≤ a) (hb : zeroBM M hM ≤ b) :
    bmMul M hM (bmAdd M hM a b) c = bmAdd M hM (bmMul M hM a c) (bmMul M hM b c) := by
  rw [bmMul_comm, bmMul_bmAdd_of_zeroBM_le ha hb, bmMul_comm c a, bmMul_comm c b]

/-- Repaired left distributivity in `B_M` when the multiplier satisfies `zeroBM M hM ≤ a` and
`a < topBM M hM`. -/
theorem bmMul_bmAdd_of_zeroBM_le_of_lt_top {M : ℝ} {hM : 0 < M} {a b c : Set.Icc (0 : ℝ) M}
    (ha0 : zeroBM M hM ≤ a) (ha_top : a < topBM M hM) :
    bmMul M hM a (bmAdd M hM b c) = bmAdd M hM (bmMul M hM a b) (bmMul M hM a c) := by
  have ha_nonneg : 0 ≤ fBMInv M hM a := by
    simpa [fBMInv_zeroBM] using (strictMono_fBMInv M hM).monotone ha0
  have ha_ne_top : fBMInv M hM a ≠ ⊤ := by
    have hlt : fBMInv M hM a < ⊤ := by
      simpa [fBMInv_topBM] using strictMono_fBMInv M hM ha_top
    exact hlt.ne
  simp only [bmMul, bmAdd, fBMInv_fBM]
  rw [EReal.left_distrib_of_nonneg_of_ne_top ha_nonneg ha_ne_top]

/-- Repaired right distributivity in `B_M` when the multiplier satisfies `zeroBM M hM ≤ c` and
`c < topBM M hM`. -/
theorem bmAdd_bmMul_of_zeroBM_le_of_lt_top {M : ℝ} {hM : 0 < M} {a b c : Set.Icc (0 : ℝ) M}
    (hc0 : zeroBM M hM ≤ c) (hc_top : c < topBM M hM) :
    bmMul M hM (bmAdd M hM a b) c = bmAdd M hM (bmMul M hM a c) (bmMul M hM b c) := by
  rw [bmMul_comm, bmMul_bmAdd_of_zeroBM_le_of_lt_top hc0 hc_top, bmMul_comm c a, bmMul_comm c b]

/-! ### Heap Paradox Counterexample and Sharp Repair -/

@[simp, grind =]
theorem bmAdd_top_bot {M : ℝ} {hM : 0 < M} :
    bmAdd M hM (topBM M hM) (botBM M hM) = botBM M hM := by
  rw [bmAdd, fBMInv_topBM, fBMInv_botBM, EReal.add_bot, fBM_bot_eq_botBM]

/-- Counterexample to the source heap-paradox claim `∀ a ∈ B_M, M ⊞ a = M`: at `a = botBM`,
`M ⊞ 0 = 0 ≠ M`. -/
theorem bmAdd_top_bot_ne_top {M : ℝ} (hM : 0 < M) :
    bmAdd M hM (topBM M hM) (botBM M hM) ≠ topBM M hM := by
  rw [bmAdd_top_bot]
  intro heq
  have hval : (botBM M hM : ℝ) = (topBM M hM : ℝ) := congrArg Subtype.val heq
  simp only [coe_botBM, coe_topBM] at hval
  linarith

/-- Negation of the universal heap-paradox claim `∀ a : Set.Icc (0 : ℝ) M, topBM ⊞ a = topBM`. -/
theorem not_forall_bmAdd_top_eq_top {M : ℝ} (hM : 0 < M) :
    ¬ ∀ a : Set.Icc (0 : ℝ) M, bmAdd M hM (topBM M hM) a = topBM M hM :=
  fun h ↦ bmAdd_top_bot_ne_top hM (h (botBM M hM))

/-- Sharp repaired heap-paradox absorption: `topBM M hM ⊞ a = topBM M hM` holds whenever
`a ≠ botBM M hM`. -/
theorem bmAdd_top_of_ne_bot {M : ℝ} (hM : 0 < M) {a : Set.Icc (0 : ℝ) M}
    (ha : a ≠ botBM M hM) : bmAdd M hM (topBM M hM) a = topBM M hM := by
  have hne : fBMInv M hM a ≠ ⊥ := by
    intro hbot
    apply ha
    calc a = fBM M hM (fBMInv M hM a) := (fBM_fBMInv a).symm
      _ = fBM M hM ⊥ := by rw [hbot]
      _ = botBM M hM := fBM_bot_eq_botBM
  rw [bmAdd, fBMInv_topBM, EReal.top_add_of_ne_bot hne, fBM_top_eq_topBM]

/-- Sharp repaired heap-paradox absorption in terms of `0 < (a : ℝ)`. -/
theorem bmAdd_top_of_pos {M : ℝ} (hM : 0 < M) {a : Set.Icc (0 : ℝ) M}
    (ha : 0 < (a : ℝ)) : bmAdd M hM (topBM M hM) a = topBM M hM :=
  bmAdd_top_of_ne_bot hM fun hbot ↦ by simp [hbot] at ha

/-- Equivalence characterizing when `topBM M hM ⊞ a = topBM M hM`. -/
theorem bmAdd_top_iff_ne_bot {M : ℝ} (hM : 0 < M) {a : Set.Icc (0 : ℝ) M} :
    bmAdd M hM (topBM M hM) a = topBM M hM ↔ a ≠ botBM M hM :=
  ⟨fun h hbot ↦ bmAdd_top_bot_ne_top hM (hbot ▸ h), bmAdd_top_of_ne_bot hM⟩

/-- Idempotence of the maximal element `topBM` under `bmAdd`: `M ⊞ M = M`. -/
@[simp, grind =]
theorem bmAdd_top_top {M : ℝ} {hM : 0 < M} :
    bmAdd M hM (topBM M hM) (topBM M hM) = topBM M hM := bmAdd_top_of_pos hM hM

/-- Iterated `n`-fold `bmAdd`-sum of an element `a : Set.Icc (0 : ℝ) M`. -/
@[expose] noncomputable def bmIterateAdd (M : ℝ) (hM : 0 < M) (a : Set.Icc (0 : ℝ) M) :
    ℕ → Set.Icc (0 : ℝ) M
  | 0 => zeroBM M hM
  | n + 1 => bmAdd M hM (bmIterateAdd M hM a n) a

/-- Definitional unfolding of `bmIterateAdd`. -/
theorem bmIterateAdd_def (M : ℝ) (hM : 0 < M) (a : Set.Icc (0 : ℝ) M) :
    bmIterateAdd M hM a = fun n ↦
      Nat.rec (zeroBM M hM) (fun _ acc ↦ bmAdd M hM acc a) n := by
  funext n; induction n with | zero => rfl | succ n ih => simp [bmIterateAdd, ih]

@[simp, grind =] theorem bmIterateAdd_zero {M : ℝ} {hM : 0 < M} (a : Set.Icc (0 : ℝ) M) :
    bmIterateAdd M hM a 0 = zeroBM M hM := rfl
@[simp, grind =] theorem bmIterateAdd_succ {M : ℝ} {hM : 0 < M} (a : Set.Icc (0 : ℝ) M) (n : ℕ) :
    bmIterateAdd M hM a (n + 1) = bmAdd M hM (bmIterateAdd M hM a n) a := rfl

/-- Single-term iterated sum equals `a`. -/
theorem bmIterateAdd_one {M : ℝ} {hM : 0 < M} (a : Set.Icc (0 : ℝ) M) :
    bmIterateAdd M hM a 1 = a := by simp

/-- Any `n`-fold `bmAdd`-sum of `topBM M hM` with `n ≥ 1` equals `topBM M hM`. -/
theorem bmIterateAdd_top {M : ℝ} (hM : 0 < M) {n : ℕ} (hn : 1 ≤ n) :
    bmIterateAdd M hM (topBM M hM) n = topBM M hM := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with hk0 | hkpos
    · rw [← hk0, bmIterateAdd_one]
    · rw [bmIterateAdd_succ, ih hkpos, bmAdd_top_top]

/-! ### Series Convergence in `B_M` -/

/-- Projection `fBM M hM` intertwines finite real sums with `Finset.sum` under
`bmAddCommMonoid`. -/
theorem fBM_coe_finset_sum {ι : Type*} {M : ℝ} (hM : 0 < M) (s : Finset ι) (a : ι → ℝ) :
    fBM M hM (∑ i ∈ s, a i : ℝ) =
      @Finset.sum ι (Set.Icc (0 : ℝ) M) (bmAddCommMonoid M hM) s
        (fun i ↦ fBM M hM (a i : ℝ)) := by
  classical
  let _ : AddCommMonoid (Set.Icc (0 : ℝ) M) := bmAddCommMonoid M hM
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, EReal.coe_zero, fBM_zero_eq_zeroBM, Finset.sum_empty]
    rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, EReal.coe_add, fBM_add, ih]
    rfl

/-- Convergence of partial sums in `EReal` transfers via `fBM` to convergence in `B_M`. -/
theorem tendsto_fBM_partialSum_of_tendsto_ereal {M : ℝ} (hM : 0 < M)
    {a : ℕ → ℝ} {L : EReal}
    (hL : Tendsto (fun k ↦ ((∑ n ∈ Finset.range k, a n : ℝ) : EReal)) atTop (𝓝 L)) :
    Tendsto (fun k ↦ fBM M hM (∑ n ∈ Finset.range k, a n : ℝ)) atTop (𝓝 (fBM M hM L)) :=
  (continuous_fBM M hM).continuousAt.tendsto.comp hL

/-- Convergence of partial sums to a finite limit `c : ℝ` implies convergence in `B_M` to
`fBM M hM (c : ℝ)`. -/
theorem tendsto_fBM_partialSum_of_tendsto {M : ℝ} (hM : 0 < M)
    {a : ℕ → ℝ} {c : ℝ}
    (hc : Tendsto (fun k ↦ ∑ n ∈ Finset.range k, a n) atTop (𝓝 c)) :
    Tendsto (fun k ↦ fBM M hM (∑ n ∈ Finset.range k, a n : ℝ)) atTop (𝓝 (fBM M hM (c : ℝ))) :=
  tendsto_fBM_partialSum_of_tendsto_ereal hM (EReal.tendsto_coe.mpr hc)

/-- Divergence of partial sums to `+∞` implies convergence in `B_M` to `topBM M hM`. -/
theorem tendsto_fBM_partialSum_of_tendsto_atTop {M : ℝ} (hM : 0 < M)
    {a : ℕ → ℝ}
    (hc : Tendsto (fun k ↦ ∑ n ∈ Finset.range k, a n) atTop atTop) :
    Tendsto (fun k ↦ fBM M hM (∑ n ∈ Finset.range k, a n : ℝ)) atTop (𝓝 (topBM M hM)) := by
  have h := tendsto_fBM_partialSum_of_tendsto_ereal hM (EReal.tendsto_coe_nhds_top_iff.mpr hc)
  rwa [fBM_top_eq_topBM] at h

/-- Divergence of partial sums to `-∞` implies convergence in `B_M` to `botBM M hM`. -/
theorem tendsto_fBM_partialSum_of_tendsto_atBot {M : ℝ} (hM : 0 < M)
    {a : ℕ → ℝ}
    (hc : Tendsto (fun k ↦ ∑ n ∈ Finset.range k, a n) atTop atBot) :
    Tendsto (fun k ↦ fBM M hM (∑ n ∈ Finset.range k, a n : ℝ)) atTop (𝓝 (botBM M hM)) := by
  have h := tendsto_fBM_partialSum_of_tendsto_ereal hM (EReal.tendsto_coe_nhds_bot_iff.mpr hc)
  rwa [fBM_bot_eq_botBM] at h

/-- Convergence of `Finset.Icc 1 k` partial sums in `EReal` transfers via `fBM` to `B_M`. -/
theorem tendsto_fBM_partialSum_Icc_of_tendsto_ereal {M : ℝ} (hM : 0 < M)
    {a : ℕ → ℝ} {L : EReal}
    (hL : Tendsto (fun k ↦ ((∑ n ∈ Finset.Icc 1 k, a n : ℝ) : EReal)) atTop (𝓝 L)) :
    Tendsto (fun k ↦ fBM M hM (∑ n ∈ Finset.Icc 1 k, a n : ℝ)) atTop (𝓝 (fBM M hM L)) :=
  (continuous_fBM M hM).continuousAt.tendsto.comp hL

/-- Convergence of `Finset.Icc 1 k` partial sums to `c : ℝ` implies convergence in `B_M` to
`fBM M hM (c : ℝ)`. -/
theorem tendsto_fBM_partialSum_Icc_of_tendsto {M : ℝ} (hM : 0 < M)
    {a : ℕ → ℝ} {c : ℝ}
    (hc : Tendsto (fun k ↦ ∑ n ∈ Finset.Icc 1 k, a n) atTop (𝓝 c)) :
    Tendsto (fun k ↦ fBM M hM (∑ n ∈ Finset.Icc 1 k, a n : ℝ)) atTop (𝓝 (fBM M hM (c : ℝ))) :=
  tendsto_fBM_partialSum_Icc_of_tendsto_ereal hM (EReal.tendsto_coe.mpr hc)

/-- Divergence of `Finset.Icc 1 k` partial sums to `+∞` implies convergence in `B_M` to
`topBM M hM`. -/
theorem tendsto_fBM_partialSum_Icc_of_tendsto_atTop {M : ℝ} (hM : 0 < M)
    {a : ℕ → ℝ}
    (hc : Tendsto (fun k ↦ ∑ n ∈ Finset.Icc 1 k, a n) atTop atTop) :
    Tendsto (fun k ↦ fBM M hM (∑ n ∈ Finset.Icc 1 k, a n : ℝ)) atTop (𝓝 (topBM M hM)) := by
  have h := tendsto_fBM_partialSum_Icc_of_tendsto_ereal hM (EReal.tendsto_coe_nhds_top_iff.mpr hc)
  rwa [fBM_top_eq_topBM] at h

/-- Divergence of `Finset.Icc 1 k` partial sums to `-∞` implies convergence in `B_M` to
`botBM M hM`. -/
theorem tendsto_fBM_partialSum_Icc_of_tendsto_atBot {M : ℝ} (hM : 0 < M)
    {a : ℕ → ℝ}
    (hc : Tendsto (fun k ↦ ∑ n ∈ Finset.Icc 1 k, a n) atTop atBot) :
    Tendsto (fun k ↦ fBM M hM (∑ n ∈ Finset.Icc 1 k, a n : ℝ)) atTop (𝓝 (botBM M hM)) := by
  have h := tendsto_fBM_partialSum_Icc_of_tendsto_ereal hM (EReal.tendsto_coe_nhds_bot_iff.mpr hc)
  rwa [fBM_bot_eq_botBM] at h

/-- Non-oscillation characterization: the projection of a real series converges in `B_M` if and
only if its partial sums converge in `EReal` (either to a finite real, `+∞`, or `-∞`). -/
theorem exists_tendsto_fBM_partialSum_iff {M : ℝ} (hM : 0 < M) (a : ℕ → ℝ) :
    (∃ l : Set.Icc (0 : ℝ) M,
      Tendsto (fun k ↦ fBM M hM (∑ n ∈ Finset.range k, a n : ℝ)) atTop (𝓝 l)) ↔
      (∃ L : EReal,
        Tendsto (fun k ↦ ((∑ n ∈ Finset.range k, a n : ℝ) : EReal)) atTop (𝓝 L)) := by
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨fBMInv M hM l, ?_⟩
    have h := (continuous_fBMInv M hM).continuousAt.tendsto.comp hl
    simp only [Function.comp_def, fBMInv_fBM] at h
    exact h
  · rintro ⟨L, hL⟩
    exact ⟨fBM M hM L, tendsto_fBM_partialSum_of_tendsto_ereal hM hL⟩

/-- Monotone series of nonnegative terms always converge in `B_M` after projection. -/
theorem exists_tendsto_fBM_nonneg_sum {M : ℝ} (hM : 0 < M) {a : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n) :
    ∃ l : Set.Icc (0 : ℝ) M,
      Tendsto (fun k ↦ fBM M hM (∑ n ∈ Finset.range k, a n : ℝ)) atTop (𝓝 l) := by
  have hmono : Monotone (fun k ↦ ((∑ n ∈ Finset.range k, a n : ℝ) : EReal)) := by
    intro k₁ k₂ hk
    rw [EReal.coe_le_coe_iff]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun i _ _ ↦ ha i
  exact ⟨fBM M hM (⨆ k, ((∑ n ∈ Finset.range k, a n : ℝ) : EReal)),
    tendsto_fBM_partialSum_of_tendsto_ereal hM (tendsto_atTop_iSup hmono)⟩

/-- Absolute convergence in `B_M`: for every sequence `a : ℕ → ℝ`, the projection of the
partial sums of `|a n|` converges in `B_M`. -/
theorem exists_tendsto_fBM_abs_sum {M : ℝ} (hM : 0 < M) (a : ℕ → ℝ) :
    ∃ l : Set.Icc (0 : ℝ) M,
      Tendsto (fun k ↦ fBM M hM (∑ n ∈ Finset.range k, |a n| : ℝ)) atTop (𝓝 l) :=
  exists_tendsto_fBM_nonneg_sum hM fun n ↦ abs_nonneg (a n)

/-- Absolute convergence in `B_M` for `Finset.Icc 1 k` partial sums. -/
theorem exists_tendsto_fBM_abs_sum_Icc {M : ℝ} (hM : 0 < M) (a : ℕ → ℝ) :
    ∃ l : Set.Icc (0 : ℝ) M,
      Tendsto (fun k ↦ fBM M hM (∑ n ∈ Finset.Icc 1 k, |a n| : ℝ)) atTop (𝓝 l) := by
  have hmono : Monotone (fun k ↦ ((∑ n ∈ Finset.Icc 1 k, |a n| : ℝ) : EReal)) := by
    intro k₁ k₂ hk
    rw [EReal.coe_le_coe_iff]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hk)
      fun i _ _ ↦ abs_nonneg (a i)
  exact ⟨fBM M hM (⨆ k, ((∑ n ∈ Finset.Icc 1 k, |a n| : ℝ) : EReal)),
    tendsto_fBM_partialSum_Icc_of_tendsto_ereal hM (tendsto_atTop_iSup hmono)⟩

/-! ### Intended-Domain Non-Vacuity Witnesses (`M = 2`) -/

private lemma sum_neg_one_pow_two_mul (m : ℕ) :
    ∑ n ∈ Finset.range (2 * m), (-1 : ℝ) ^ n = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, pow_add, pow_mul]
    norm_num

/-- Intended-domain oscillating series witness at `M = 2`: the projection of `∑ (-1)^n` fails
to converge in `B_2`. -/
theorem not_exists_tendsto_fBM_alternating :
    ¬ ∃ l : Set.Icc (0 : ℝ) 2,
      Tendsto (fun k ↦ fBM 2 (by norm_num) (∑ n ∈ Finset.range k, (-1 : ℝ) ^ n : ℝ))
        atTop (𝓝 l) := by
  rintro ⟨l, hl⟩
  have heven : Tendsto (fun _ : ℕ ↦ fBM 2 (by norm_num) (0 : ℝ)) atTop (𝓝 l) := by
    have hsub := hl.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩ :
      Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop)
    simp only [Function.comp_def, sum_neg_one_pow_two_mul] at hsub
    exact hsub
  have hodd : Tendsto (fun _ : ℕ ↦ fBM 2 (by norm_num) (1 : ℝ)) atTop (𝓝 l) := by
    have hsub := hl.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩ :
      Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop)
    have hsum_odd : ∀ m : ℕ, ∑ n ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ n = 1 := by
      intro m
      rw [Finset.sum_range_succ, sum_neg_one_pow_two_mul, pow_mul]
      norm_num
    simp only [Function.comp_def, hsum_odd] at hsub
    exact hsub
  have hl0 : l = fBM 2 (by norm_num) (0 : ℝ) :=
    tendsto_nhds_unique heven tendsto_const_nhds
  have hl1 : l = fBM 2 (by norm_num) (1 : ℝ) :=
    tendsto_nhds_unique hodd tendsto_const_nhds
  have heq : (fBM 2 (by norm_num) (0 : ℝ) : ℝ) = (fBM 2 (by norm_num) (1 : ℝ) : ℝ) :=
    congrArg Subtype.val (hl0.symm.trans hl1)
  simp only [EReal.coe_zero, fBM_zero, EReal.coe_one, fBM_one] at heq
  norm_num at heq

/-- Intended-domain positive-divergence witness at `M = 2`: the projection of `∑ 1` converges
to `topBM 2`. -/
theorem tendsto_fBM_ones :
    Tendsto (fun k ↦ fBM 2 (by norm_num) (∑ _ ∈ Finset.range k, (1 : ℝ) : ℝ))
      atTop (𝓝 (topBM 2 (by norm_num))) := by
  refine tendsto_fBM_partialSum_of_tendsto_atTop (by norm_num) ?_
  simpa using tendsto_natCast_atTop_atTop (R := ℝ)

/-- Intended-domain negative-divergence witness at `M = 2`: the projection of `∑ (-1)` converges
to `botBM 2`. -/
theorem tendsto_fBM_neg_ones :
    Tendsto (fun k ↦ fBM 2 (by norm_num) (∑ _ ∈ Finset.range k, (-1 : ℝ) : ℝ))
      atTop (𝓝 (botBM 2 (by norm_num))) := by
  refine tendsto_fBM_partialSum_of_tendsto_atBot (by norm_num) ?_
  have hsum : (fun k : ℕ ↦ ∑ _ ∈ Finset.range k, (-1 : ℝ)) = fun k : ℕ ↦ -(k : ℝ) := by
    ext k
    simp
  rw [hsum]
  exact tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ))

/-- Intended-domain convergent-series witness at `M = 2`: the projection of `∑ (1/2)^n` converges
to `fBM 2 (by norm_num) (2 : ℝ)`. -/
theorem tendsto_fBM_geometric :
    Tendsto (fun k ↦ fBM 2 (by norm_num) (∑ n ∈ Finset.range k, (1 / 2 : ℝ) ^ n : ℝ))
      atTop (𝓝 (fBM 2 (by norm_num) (2 : ℝ))) := by
  refine tendsto_fBM_partialSum_of_tendsto (by norm_num) ?_
  have hsum : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) using 1
    norm_num
  exact hsum.tendsto_sum_nat

/-- Joint non-vacuity witness at `M = 2` exercising `isProjective_bm`, `bmAdd_top_of_pos`,
`bmMul_bmAdd_of_zeroBM_le_of_lt_top`, and `bmIterateAdd_top` on nontrivial elements. -/
theorem bm_witness_two :
    let h2 : (0 : ℝ) < 2 := by norm_num
    IsProjective (prearithmeticBM 2 h2) erealPrearithmetic (homeomorphBM 2 h2).toEquiv ∧
    bmAdd 2 h2 (topBM 2 h2) (oneBM 2 h2) = topBM 2 h2 ∧
    bmMul 2 h2 (oneBM 2 h2) (bmAdd 2 h2 (oneBM 2 h2) (botBM 2 h2)) =
      bmAdd 2 h2 (bmMul 2 h2 (oneBM 2 h2) (oneBM 2 h2)) (bmMul 2 h2 (oneBM 2 h2) (botBM 2 h2)) ∧
    bmIterateAdd 2 h2 (topBM 2 h2) 3 = topBM 2 h2 := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  refine ⟨isProjective_bm 2 h2, bmAdd_top_of_pos h2 (by simp), ?_, bmIterateAdd_top h2 (by omega)⟩
  refine bmMul_bmAdd_of_zeroBM_le_of_lt_top ?_ ?_
  · change (zeroBM 2 h2 : ℝ) ≤ (oneBM 2 h2 : ℝ)
    simp only [coe_zeroBM, coe_oneBM]
    norm_num
  · change (oneBM 2 h2 : ℝ) < (topBM 2 h2 : ℝ)
    simp only [coe_oneBM, coe_topBM]
    norm_num

end Papers.arxiv_2102_04197

end
