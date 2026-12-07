module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahil Gopalkrishna Naik, Edwin Peter Lobo,
   Samrat Sen, Ramkrishna Patra, Mir Alimuddin, Tamal Guha, Some Sankar Bhattacharya, Manik
   Banik, "Composition of multipartite quantum systems: perspective from time-like paradigm",
   arXiv:2107.08675 (v2), https://arxiv.org/abs/2107.08675. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08675.TimelikeScenarios

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Square Bit Model and Bipartite PR / HS Compositions

Supplemental section *Time-like paradigm: two different scenarios* (`Manuscript.tex` lines
637 and 656–680) of Naik *et al.* (`arXiv:2107.08675v2`), formalized under standard Lean axioms:

1. **Single square-bit GPT**: pure states `squareBitPureState`, ray effects `squareBitRayEffect`,
   unit `squareBitUnit`, cone $|x_0| + |x_1| \le x_2$, operational/signaling dimension $2$,
   $\mathcal{I}(\mathrm{SqBit}) = 4$, and separation from a qubit in $\mathcal{P}_D^{[4]}$.
2. **Bipartite PR and HS models**: `sqTensor`, $16$ product states/effects, $8$ PR-box states
   `sqPRBoxState` and $8$ HS ray effects `sqHSRayEffect` (both entangled), operational
   dimension $4$, $\mathcal{I}(\mathrm{PR}) = 24$ ($4 \cdot 4 < 24$, wins $\mathcal{P}_D^{[24]}$),
   and $\mathcal{I}(\mathrm{HS}) = 16$.

## Main declarations

- `squareBitPureState`, `squareBitRayEffect`, `squareBitHalfEffect`, `squareBitUnit`,
  `squareBitTheory`, `mem_squareBitTheory_stateCone_iff`,
  `squareBitTheory_hasOperationalDim_two`, `squareBitTheory_hasSignalingDim_two`,
  `squareBitTheory_hasInformationDim_four`, `squareBitTheory_canWin_four`.
- `sqTensor`, `sqTensor_apply`, `inner_sqTensor`, `sqBipUnit`, `sqProdState`, `sqProdRayEffect`,
  `OddParityIdx`, `sqPRBoxState`, `sqHSRayEffect`, `sq24State`, `sq24RayEffect`.
- `prModelTheory`, `hsModelTheory`, `sqPRBoxState_entangled`, `sqHSRayEffect_entangled`,
  `prModelTheory_hasOperationalDim_four`, `hsModelTheory_hasOperationalDim_four`,
  `prModelTheory_hasInformationDim_24`, `prModelTheory_canWin_24`,
  `prModelTheory_infoDim_supermultiplicative`, `hsModelTheory_hasInformationDim_16`.

## Source correspondence

- `Manuscript.tex` (`arXiv:2107.08675v2`):
  - Single square-bit model and measurement/signaling dimension $2$ (lines 637, 656–670).
  - Bipartite square-bit compositions (PR and HS models), super-multiplicativity
    $\mathcal{I}(\mathrm{PR}) = 24$, and $\mathcal{I}(\mathrm{HS}) = 16$ (lines 666–680).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08675

open Complex Matrix QuantumInformation
open scoped ComplexOrder InnerProductSpace Kronecker

/-! ### 1. Finite polytope helpers and single square-bit model -/

private def conicHullFin {V κ : Type*} [AddCommMonoid V] [Module ℝ V] [Fintype κ] (v : κ → V) :
    ConvexCone ℝ V where
  carrier := {x | ∃ w : κ → ℝ, (∀ k, 0 ≤ w k) ∧ x = ∑ k, w k • v k}
  smul_mem' := fun c hc _ ⟨w, hw, hx⟩ => ⟨fun k => c * w k, fun k => mul_nonneg hc.le (hw k), by
    rw [hx, Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ => (mul_smul c (w k) (v k)).symm⟩
  add_mem' := fun _ ⟨w₁, hw₁, hx₁⟩ _ ⟨w₂, hw₂, hx₂⟩ =>
    ⟨fun k => w₁ k + w₂ k, fun k => add_nonneg (hw₁ k) (hw₂ k), by
      rw [hx₁, hx₂, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => (add_smul (w₁ k) (w₂ k) (v k)).symm⟩
private lemma gen_mem_conicHullFin {V κ : Type*} [AddCommMonoid V] [Module ℝ V] [Fintype κ]
    (v : κ → V) (k : κ) : v k ∈ conicHullFin v := by
  classical
  exact ⟨Pi.single k 1, fun j => by simp only [Pi.single_apply]; split_ifs <;> norm_num,
    by simp [Pi.single_apply]⟩
private def mkFiniteConeSpace {V κ μ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype κ] [Fintype μ] (v : κ → V) (e : μ → V) (u : V)
    (hpair : ∀ k m, 0 ≤ ⟪v k, e m⟫_ℝ) (hu : u ∈ conicHullFin e) : StateEffectSpace V where
  stateCone := conicHullFin v; effectCone := conicHullFin e; unit := u
  pointed_stateCone := ⟨0, fun _ => le_rfl, by simp⟩
  pointed_effectCone := ⟨0, fun _ => le_rfl, by simp⟩
  inner_nonneg := fun _ _ ⟨w₁, hw₁, hx₁⟩ ⟨w₂, hw₂, hy₂⟩ => by
    rw [hy₂, hx₁, sum_inner]; refine Finset.sum_nonneg fun m _ => ?_
    rw [real_inner_smul_left, inner_sum]
    refine mul_nonneg (hw₂ m) (Finset.sum_nonneg fun k _ => ?_)
    rw [real_inner_smul_right, real_inner_comm]; exact mul_nonneg (hw₁ k) (hpair k m)
  unit_mem := hu
private lemma exists_convexCombo_mkFiniteConeSpace {V κ μ : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Fintype κ] [Fintype μ] {v : κ → V} {e : μ → V} {u : V}
    {hpair : ∀ k m, 0 ≤ ⟪v k, e m⟫_ℝ} {hu : u ∈ conicHullFin e} (hv_unit : ∀ k, ⟪u, v k⟫_ℝ = 1)
    {x : V} (hx : (mkFiniteConeSpace v e u hpair hu).IsNormalizedState x) :
    ∃ w : κ → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ x = ∑ k, w k • v k := by
  obtain ⟨⟨w, hw, rfl⟩, hnorm⟩ := (StateEffectSpace.isNormalizedState_iff _ _).mp hx
  refine ⟨w, hw, ?_, rfl⟩; change ⟪u, ∑ k, w k • v k⟫_ℝ = 1 at hnorm
  simpa [inner_sum, real_inner_smul_right, hv_unit] using hnorm
private lemma hasInformationDim_mkFiniteConeSpace {V κ μ : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Fintype κ] [Fintype μ] {v : κ → V} {e : μ → V} {u : V}
    {hpair : ∀ k m, 0 ≤ ⟪v k, e m⟫_ℝ} {hu : u ∈ conicHullFin e} (hv_unit : ∀ k, ⟪u, v k⟫_ℝ = 1)
    (hdist : (mkFiniteConeSpace v e u hpair hu).IsPairwiseDistinguishable v) :
    (mkFiniteConeSpace v e u hpair hu).HasInformationDim (Fintype.card κ) := by
  let S := mkFiniteConeSpace v e u hpair hu
  rw [S.hasInformationDim_iff]
  refine ⟨⟨v ∘ (Fintype.equivFin κ).symm,
    hdist.comp_injective (Fintype.equivFin κ).symm.injective⟩, fun n ω hω => ?_⟩
  simpa using S.card_isPairwiseDistinguishable_le_of_exists_convexCombo
    (fun k => (S.isNormalizedState_iff (v k)).mpr ⟨gen_mem_conicHullFin v k, hv_unit k⟩)
    (fun _ hx => exists_convexCombo_mkFiniteConeSpace hv_unit hx) hω
private lemma card_isDistinguishable_le_mkFiniteConeSpace {V κ μ : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype κ] [Fintype μ]
    {v : κ → V} {e : μ → V} {u : V} {hpair : ∀ k m, 0 ≤ ⟪v k, e m⟫_ℝ} {hu : u ∈ conicHullFin e}
    (hv_unit : ∀ k, ⟪u, v k⟫_ℝ = 1) (he_unit : ∀ m, ⟪u, e m⟫_ℝ = 1) (hu_self : ⟪u, u⟫_ℝ = 1)
    {C : ℕ} (hbound : ∀ k m, ⟪e m, v k⟫_ℝ ≤ C) {n : ℕ} {ω : Fin n → V}
    (hω : (mkFiniteConeSpace v e u hpair hu).IsDistinguishable ω) : n ≤ C := by
  let S := mkFiniteConeSpace v e u hpair hu
  obtain ⟨hnorm, M, hM, hδ⟩ := (S.isDistinguishable_iff ω).mp hω; rw [S.isMeasurement_iff] at hM
  have hle : ∀ i : Fin n, (1 : ℝ) ≤ C * ⟪u, M i⟫_ℝ := fun i => by
    obtain ⟨a, ha0, ha1, hωi⟩ := exists_convexCombo_mkFiniteConeSpace hv_unit (hnorm i)
    obtain ⟨b, hb0, hMi⟩ : ∃ b : μ → ℝ, (∀ m, 0 ≤ b m) ∧ M i = ∑ m, b m • e m :=
      ((S.isEffect_iff (M i)).mp (hM.1 i)).1
    have hbu : ⟪u, M i⟫_ℝ = ∑ m, b m := by simp [hMi, inner_sum, real_inner_smul_right, he_unit]
    calc (1 : ℝ) = ⟪M i, ω i⟫_ℝ := Eq.symm (by simpa using hδ i i)
      _ = ∑ m, b m * ∑ k, a k * ⟪e m, v k⟫_ℝ := by
        rw [hMi, hωi, sum_inner]; refine Finset.sum_congr rfl fun m _ => ?_
        rw [real_inner_smul_left, inner_sum]; simp only [real_inner_smul_right]
      _ ≤ ∑ m, b m * ∑ k, a k * (C : ℝ) := Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hbound k m) (ha0 k)) (hb0 m)
      _ = C * ⟪u, M i⟫_ℝ := by simp only [← Finset.sum_mul, hbu, ha1]; ring
  refine Nat.cast_le.mp (calc (n : ℝ) = ∑ _ : Fin n, (1 : ℝ) := by simp
    _ ≤ ∑ i : Fin n, (C : ℝ) * ⟪u, M i⟫_ℝ := Finset.sum_le_sum fun i _ => hle i
    _ = C := by
      rw [← Finset.mul_sum, ← inner_sum, hM.2, show S.unit = u from rfl, hu_self, mul_one])
private lemma euclid3_inner (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three, mul_comm]

/-- Pure states $\omega_0, \dots, \omega_3$ of the square bit. -/
def squareBitPureState : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![1, 0, 1] | 1 => WithLp.toLp 2 ![0, 1, 1]
  | 2 => WithLp.toLp 2 ![-1, 0, 1] | 3 => WithLp.toLp 2 ![0, -1, 1]

/-- Ray-extremal effects $e_0, \dots, e_3$ of the square bit. -/
def squareBitRayEffect : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![1, 1, 1] | 1 => WithLp.toLp 2 ![-1, 1, 1]
  | 2 => WithLp.toLp 2 ![-1, -1, 1] | 3 => WithLp.toLp 2 ![1, -1, 1]

/-- Normalized extremal effects $\frac{1}{2} e_i$ ($i \in \{0, 1, 2, 3\}$) of the square bit. -/
def squareBitHalfEffect (i : Fin 4) : EuclideanSpace ℝ (Fin 3) :=
  (1 / 2 : ℝ) • squareBitRayEffect i

/-- Order-unit effect $u = (0, 0, 1)^T$ of the square bit model. -/
def squareBitUnit : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]

private lemma inner_squareBitPureState_rayEffect (i j : Fin 4) :
    0 ≤ ⟪squareBitPureState i, squareBitRayEffect j⟫_ℝ := by
  rw [euclid3_inner]
  fin_cases i <;> fin_cases j <;> simp [squareBitPureState, squareBitRayEffect]
private lemma inner_squareBitPureState_rayEffect_le_two (i j : Fin 4) :
    ⟪squareBitPureState i, squareBitRayEffect j⟫_ℝ ≤ 2 := by
  rw [euclid3_inner]
  fin_cases i <;> fin_cases j <;> norm_num [squareBitPureState, squareBitRayEffect]
private lemma squareBitUnit_mem_rayCone : squareBitUnit ∈ conicHullFin squareBitRayEffect := by
  refine ⟨![1 / 2, 0, 1 / 2, 0], fun k => by fin_cases k <;> norm_num, ?_⟩
  ext c; fin_cases c <;> norm_num [squareBitUnit, squareBitRayEffect, Fin.sum_univ_four]

/-- Single square-bit GPT model. -/
def squareBitTheory : StateEffectSpace (EuclideanSpace ℝ (Fin 3)) :=
  mkFiniteConeSpace squareBitPureState squareBitRayEffect squareBitUnit
    inner_squareBitPureState_rayEffect squareBitUnit_mem_rayCone

/-- Inequality characterization of the square-bit state cone: $|x_0| + |x_1| \le x_2$. -/
theorem mem_squareBitTheory_stateCone_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ squareBitTheory.stateCone ↔ |x 0| + |x 1| ≤ x 2 := by
  change (∃ w : Fin 4 → ℝ, (∀ k, 0 ≤ w k) ∧ x = ∑ k, w k • squareBitPureState k) ↔ _
  constructor
  · rintro ⟨w, hw, rfl⟩
    simp only [Fin.sum_univ_four, squareBitPureState, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have habs0 : |w 0 * 1 + w 1 * 0 + w 2 * -1 + w 3 * 0| ≤ w 0 + w 2 :=
      abs_le.mpr ⟨by linarith [hw 0, hw 2], by linarith [hw 0, hw 2]⟩
    have habs1 : |w 0 * 0 + w 1 * 1 + w 2 * 0 + w 3 * -1| ≤ w 1 + w 3 :=
      abs_le.mpr ⟨by linarith [hw 1, hw 3], by linarith [hw 1, hw 3]⟩
    linarith
  · intro hx; let r : ℝ := x 2 - |x 0| - |x 1|
    have hr : 0 ≤ r := by dsimp [r]; linarith
    have hpm (t : ℝ) : max t 0 - max (-t) 0 = t ∧ max t 0 + max (-t) 0 = |t| := by
      rcases le_total 0 t with ht | ht <;> [rw [max_eq_left ht, max_eq_right (by linarith),
        abs_of_nonneg ht]; rw [max_eq_right ht, max_eq_left (by linarith), abs_of_nonpos ht]] <;>
        constructor <;> ring
    refine ⟨![max (x 0) 0 + r / 4, max (x 1) 0 + r / 4, max (-x 0) 0 + r / 4,
      max (-x 1) 0 + r / 4], fun k => by fin_cases k <;> dsimp <;> positivity, ?_⟩
    ext c; fin_cases c <;>
      (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_four,
         squareBitPureState, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
         Matrix.cons_val_one, Matrix.cons_val, r]
       linarith [(hpm (x 0)).1, (hpm (x 1)).1, (hpm (x 0)).2, (hpm (x 1)).2])

private lemma squareBitPureState_unit (i : Fin 4) :
    ⟪squareBitUnit, squareBitPureState i⟫_ℝ = 1 := by
  rw [euclid3_inner]; fin_cases i <;> simp [squareBitUnit, squareBitPureState]
private lemma squareBitRayEffect_unit (j : Fin 4) :
    ⟪squareBitUnit, squareBitRayEffect j⟫_ℝ = 1 := by
  rw [euclid3_inner]; fin_cases j <;> simp [squareBitUnit, squareBitRayEffect]
private lemma squareBitPureState_isNormalizedState (i : Fin 4) :
    squareBitTheory.IsNormalizedState (squareBitPureState i) :=
  (squareBitTheory.isNormalizedState_iff _).mpr
    ⟨gen_mem_conicHullFin squareBitPureState i, squareBitPureState_unit i⟩
private lemma squareBitHalfEffect_isEffect (j : Fin 4) :
    squareBitTheory.IsEffect (squareBitHalfEffect j) := by
  have hmem : ∀ k : Fin 4, squareBitHalfEffect k ∈ squareBitTheory.effectCone := fun k =>
    squareBitTheory.smul_mem_effectCone (by norm_num) (gen_mem_conicHullFin squareBitRayEffect k)
  refine (squareBitTheory.isEffect_iff _).mpr ⟨hmem j, ?_⟩
  exact (show squareBitTheory.unit - squareBitHalfEffect j =
      squareBitHalfEffect (![(2 : Fin 4), 3, 0, 1] j) from by
    ext c; fin_cases j <;> fin_cases c <;> norm_num [squareBitTheory, mkFiniteConeSpace,
      squareBitUnit, squareBitHalfEffect, squareBitRayEffect]) ▸ hmem _
private lemma squareBitPureState_isPairwiseDistinguishable :
    squareBitTheory.IsPairwiseDistinguishable squareBitPureState := by
  rw [squareBitTheory.isPairwiseDistinguishable_iff]
  refine ⟨squareBitPureState_isNormalizedState, fun i j hij => ?_⟩
  let effIdx : Fin 4 → Fin 4 → Fin 4
    | 0, 1 => 3 | 0, _ => 0 | 1, 0 => 1 | 1, _ => 0
    | 2, 3 => 1 | 2, _ => 2 | 3, 2 => 3 | 3, _ => 2
  refine ⟨squareBitHalfEffect (effIdx i j), squareBitHalfEffect_isEffect _, ?_, ?_⟩ <;>
    (rw [euclid3_inner]; fin_cases i <;> fin_cases j <;> try exact absurd rfl hij) <;>
    norm_num [effIdx, squareBitHalfEffect, squareBitRayEffect, squareBitPureState]

/-- The single square-bit model has operational dimension $2$. -/
theorem squareBitTheory_hasOperationalDim_two : squareBitTheory.HasOperationalDim 2 := by
  rw [squareBitTheory.hasOperationalDim_iff]
  refine ⟨⟨fun i : Fin 2 => squareBitPureState (if i = 0 then 0 else 2),
    (squareBitTheory.isDistinguishable_iff _).mpr
      ⟨fun _ => squareBitPureState_isNormalizedState _,
      fun i : Fin 2 => squareBitHalfEffect (if i = 0 then 0 else 2),
      squareBitTheory.isMeasurement_of_mem_effectCone_sum_eq
        (fun _ => ((squareBitTheory.isEffect_iff _).mp (squareBitHalfEffect_isEffect _)).1)
        (by ext c; fin_cases c <;> norm_num [Fin.sum_univ_two, squareBitHalfEffect,
          squareBitRayEffect, squareBitTheory, mkFiniteConeSpace, squareBitUnit]),
      fun i j => by rw [euclid3_inner]; fin_cases i <;> fin_cases j <;>
        norm_num [squareBitHalfEffect, squareBitRayEffect, squareBitPureState]⟩⟩,
    fun _ _ hω => card_isDistinguishable_le_mkFiniteConeSpace squareBitPureState_unit
      squareBitRayEffect_unit (by rw [euclid3_inner]; norm_num [squareBitUnit]) (fun k m => by
        rw [real_inner_comm]; push_cast
        exact inner_squareBitPureState_rayEffect_le_two k m) hω⟩

private lemma mem_classicalBit_raw_of_pair {m n : ℕ} (hn : 0 < n)
    (q : Fin m → ℝ) (hq : ∀ x, q x ∈ Set.Icc (0 : ℝ) 1) (c : ℝ) (hc : 0 ≤ c)
    (a₀ a₁ : Fin n → ℝ) (ha₀ : ∀ b, 0 ≤ a₀ b) (ha₁ : ∀ b, 0 ≤ a₁ b)
    (hs₀ : 2 * ∑ b, a₀ b = c) (hs₁ : 2 * ∑ b, a₁ b = c) :
    ∃ Q ∈ rawPrepareMeasureSet (StateEffectSpace.classicalSimplexStateEffectSpace 2) m n,
      ∀ x b, c * Q x b = 2 * (a₀ b * q x + a₁ b * (1 - q x)) := by
  let S := StateEffectSpace.classicalSimplexStateEffectSpace 2
  let ω₁ : Fin m → EuclideanSpace ℝ (Fin 2) := fun x => WithLp.toLp 2 ![q x, 1 - q x]
  have hω₁ : ∀ x, S.IsNormalizedState (ω₁ x) := fun x => (S.isNormalizedState_iff _).mpr
    ⟨StateEffectSpace.mem_classicalSimplex_stateCone_iff.mpr fun j => by
        fin_cases j <;> [exact (hq x).1; exact sub_nonneg.mpr (hq x).2],
     by rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [S, ω₁, dotProduct, Fin.sum_univ_two, StateEffectSpace.classicalSimplex_unit_apply]⟩
  by_cases hcz : c = 0
  · subst hcz
    have hz (f : Fin n → ℝ) (hf : ∀ b, 0 ≤ f b) (hs : 2 * ∑ b, f b = 0) (b) : f b = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => hf b').mp (by linarith) b (Finset.mem_univ b)
    let e₁ : Fin n → EuclideanSpace ℝ (Fin 2) := fun b => if b = ⟨0, hn⟩ then S.unit else 0
    have he₁ : S.IsMeasurement e₁ := S.isMeasurement_of_mem_effectCone_sum_eq (fun b => by
      dsimp [e₁]; split_ifs
      · exact ((S.isEffect_iff _).mp S.isEffect_unit).1
      · exact ((S.isEffect_iff _).mp S.isEffect_zero).1) (by dsimp [e₁]; simp)
    exact ⟨fun x b => ⟪e₁ b, ω₁ x⟫_ℝ,
      mem_rawPrepareMeasureSet_iff.mpr ⟨ω₁, e₁, hω₁, he₁, fun _ _ => rfl⟩,
      fun x b => by simp [hz a₀ ha₀ hs₀ b, hz a₁ ha₁ hs₁ b]⟩
  · let e₁ : Fin n → EuclideanSpace ℝ (Fin 2) :=
      fun b => WithLp.toLp 2 ![2 * a₀ b / c, 2 * a₁ b / c]
    have hsum_c : ∀ f : Fin n → ℝ, 2 * ∑ b, f b = c → (∑ b, 2 * f b / c) = 1 := fun f hf => by
      rw [← Finset.sum_div, ← Finset.mul_sum, hf, div_self hcz]
    have he₁ : S.IsMeasurement e₁ := S.isMeasurement_of_mem_effectCone_sum_eq
      (fun b => StateEffectSpace.mem_classicalSimplex_effectCone_iff.mpr fun j => by
        fin_cases j <;> exact div_nonneg (mul_nonneg (by norm_num)
          (by first | exact ha₀ b | exact ha₁ b)) hc)
      (by ext j; rw [StateEffectSpace.classicalSimplex_unit_apply, WithLp.ofLp_sum,
            Finset.sum_apply]; fin_cases j <;> [exact hsum_c a₀ hs₀; exact hsum_c a₁ hs₁])
    refine ⟨fun x b => ⟪e₁ b, ω₁ x⟫_ℝ,
      mem_rawPrepareMeasureSet_iff.mpr ⟨ω₁, e₁, hω₁, he₁, fun _ _ => rfl⟩, fun x b => ?_⟩
    dsimp only; rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, e₁, ω₁, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp

/-- The single square-bit model has signaling dimension $\kappa(\mathrm{SqBit}) = 2$. -/
theorem squareBitTheory_hasSignalingDim_two : HasSignalingDim squareBitTheory 2 := by
  rw [hasSignalingDim_iff]
  refine ⟨fun m n => ?_, fun _ hk => operationalDim_le_of_subset_classical
    squareBitTheory_hasOperationalDim_two (hk 2 2)⟩
  rw [prepareMeasureCorrelations_def, classicalChannelCorrelations_def,
    prepareMeasureCorrelations_def]
  refine convexHull_min (fun P hP => ?_) (convex_convexHull _ _)
  rw [mem_rawPrepareMeasureSet_iff] at hP; rcases hP with ⟨ω, e, hω, he, hP⟩
  have hω_coord : ∀ x, |ω x 0| + |ω x 1| ≤ 1 ∧ ω x 2 = 1 := fun x => by
    have hn := (squareBitTheory.isNormalizedState_iff (ω x)).mp (hω x)
    have hu : ω x 2 = 1 := by
      simpa [squareBitTheory, mkFiniteConeSpace, squareBitUnit, euclid3_inner] using hn.2
    exact ⟨hu ▸ (mem_squareBitTheory_stateCone_iff (ω x)).mp hn.1, hu⟩
  have he_iff := (squareBitTheory.isMeasurement_iff e).mp he
  choose α hα0 hαeq using fun b : Fin n =>
    ((squareBitTheory.isEffect_iff (e b)).mp (he_iff.1 b)).1
  let s : Fin 4 → ℝ := fun k => ∑ b : Fin n, α b k
  have hs0 : ∀ k, 0 ≤ s k := fun k => Finset.sum_nonneg fun b _ => hα0 b k
  have hsum_e : ∑ k : Fin 4, s k • squareBitRayEffect k = squareBitUnit := by
    calc ∑ k : Fin 4, s k • squareBitRayEffect k
        = ∑ b : Fin n, ∑ k : Fin 4, α b k • squareBitRayEffect k := by
          simp_rw [s, Finset.sum_smul]; exact Finset.sum_comm
      _ = squareBitUnit := (Finset.sum_congr rfl fun b _ => (hαeq b).symm).trans he_iff.2
  have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hsum_e
  have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hsum_e
  have hc2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hsum_e
  simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, squareBitRayEffect,
    squareBitUnit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc0 hc1 hc2
  have hs02 : s 0 = s 2 := by linarith
  have hs13 : s 1 = s 3 := by linarith
  have hs01 : 2 * s 0 + 2 * s 1 = 1 := by linarith
  have hn : 0 < n := by
    by_contra! hn0; have h0 : n = 0 := by omega
    subst h0; norm_num [s] at hs01
  let c₁ : ℝ := 2 * s 0; let c₂ : ℝ := 2 * s 1
  let q₁ : Fin m → ℝ := fun x => (1 + ω x 0 + ω x 1) / 2
  let q₂ : Fin m → ℝ := fun x => (1 - ω x 0 + ω x 1) / 2
  have hq_Icc : ∀ u v : ℝ, |u| + |v| ≤ 1 → (1 + u + v) / 2 ∈ Set.Icc (0 : ℝ) 1 := fun u v huv =>
    ⟨by linarith [neg_le_abs u, neg_le_abs v], by linarith [le_abs_self u, le_abs_self v]⟩
  obtain ⟨P₁, hP₁_raw, hP₁_eq⟩ := mem_classicalBit_raw_of_pair hn q₁
    (fun x => hq_Icc _ _ (hω_coord x).1) c₁ (mul_nonneg (by norm_num) (hs0 0))
    (fun b => α b 0) (fun b => α b 2) (fun b => hα0 b 0) (fun b => hα0 b 2) rfl
    (by change 2 * s 2 = 2 * s 0; rw [hs02])
  obtain ⟨P₂, hP₂_raw, hP₂_eq⟩ := mem_classicalBit_raw_of_pair hn q₂ (fun x => by
      simpa [q₂, sub_eq_add_neg] using
        hq_Icc (-ω x 0) (ω x 1) (by simpa [abs_neg] using (hω_coord x).1)) c₂
    (mul_nonneg (by norm_num) (hs0 1)) (fun b => α b 1) (fun b => α b 3)
    (fun b => hα0 b 1) (fun b => hα0 b 3) rfl (by change 2 * s 3 = 2 * s 1; rw [hs13])
  have hP_comb : P = c₁ • P₁ + c₂ • P₂ := by
    ext x b; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hP₁_eq x b,
      hP₂_eq x b, hP x b, hαeq b]; rw [euclid3_inner]
    simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      squareBitRayEffect, (hω_coord x).2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, q₁, q₂]; ring
  exact hP_comb ▸ (convex_convexHull ℝ _) (subset_convexHull ℝ _ hP₁_raw)
    (subset_convexHull ℝ _ hP₂_raw) (mul_nonneg (by norm_num) (hs0 0))
    (mul_nonneg (by norm_num) (hs0 1)) hs01

/-- The single square-bit model has information dimension $4$. -/
theorem squareBitTheory_hasInformationDim_four : squareBitTheory.HasInformationDim 4 :=
  hasInformationDim_mkFiniteConeSpace squareBitPureState_unit
    squareBitPureState_isPairwiseDistinguishable

/-- A single square bit wins $\mathcal{P}_D^{[4]}$, whereas a single qubit cannot. -/
theorem squareBitTheory_canWin_four :
    CanWinPairwiseGameN squareBitTheory 4 ∧ ¬ CanWinPairwiseGameN (nQubitQuantumTheory 1) 4 :=
  ⟨(prop1_canWinPairwiseGameN_iff_le_of_hasInformationDim squareBitTheory_hasInformationDim_four
    4).mpr le_rfl, prop2_quantum_cannot_win_gt_two_pow (by norm_num : 2 ^ 1 < 4)⟩

/-! ### 2. Bipartite square-bit tensor product, PR model, and HS model -/

/-- Tensor product $u \otimes v$ on `EuclideanSpace ℝ (Fin 3 × Fin 3)`. -/
def sqTensor (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  WithLp.toLp 2 fun p : Fin 3 × Fin 3 => u p.1 * v p.2

/-- Coordinate evaluation of `sqTensor u v`. -/
@[simp] theorem sqTensor_apply (u v : EuclideanSpace ℝ (Fin 3)) (p : Fin 3 × Fin 3) :
    sqTensor u v p = u p.1 * v p.2 := by rfl

/-- Multiplicativity of the Euclidean inner product on `sqTensor`. -/
theorem inner_sqTensor (u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 3)) :
    ⟪sqTensor u₁ v₁, sqTensor u₂ v₂⟫_ℝ = ⟪u₁, u₂⟫_ℝ * ⟪v₁, v₂⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, sqTensor_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

private lemma inner_sqTensor_sum_fin2 (u v : EuclideanSpace ℝ (Fin 3))
    (g h : Fin 2 → EuclideanSpace ℝ (Fin 3)) (w : Fin 2 → Fin 2 → ℝ) :
    ⟪sqTensor u v, ∑ x : Fin 2, ∑ y : Fin 2, w x y • sqTensor (g x) (h y)⟫_ℝ =
      ∑ x : Fin 2, ∑ y : Fin 2, w x y * (⟪u, g x⟫_ℝ * ⟪v, h y⟫_ℝ) := by
  simp only [inner_sum, real_inner_smul_right, inner_sqTensor]

/-- Bipartite order unit $u \otimes u$ on `EuclideanSpace ℝ (Fin 3 × Fin 3)`. -/
def sqBipUnit : EuclideanSpace ℝ (Fin 3 × Fin 3) := sqTensor squareBitUnit squareBitUnit

/-- The $16$ product states $\Omega_{4i+j} = \omega_i \otimes \omega_j$. -/
def sqProdState (ij : Fin 4 × Fin 4) : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  sqTensor (squareBitPureState ij.1) (squareBitPureState ij.2)

/-- The $16$ product ray effects $E_{4i+j} = e_i \otimes e_j$. -/
def sqProdRayEffect (kl : Fin 4 × Fin 4) : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  sqTensor (squareBitRayEffect kl.1) (squareBitRayEffect kl.2)

/-- Index type of cardinality $8$ for the $8$ odd-parity CHSH sign tables ($\prod s = -1$). -/
abbrev OddParityIdx : Type := Bool × Bool × Bool

private def oddSignBool (p : OddParityIdx) : Fin 2 → Fin 2 → Bool
  | 0, 0 => p.1 | 0, 1 => p.2.1 | 1, 0 => p.2.2 | 1, 1 => !(xor (xor p.1 p.2.1) p.2.2)
private def boolSign (b : Bool) : ℝ := if b then 1 else -1
private def oddSign (p : OddParityIdx) (x y : Fin 2) : ℝ := boolSign (oddSignBool p x y)
private def sqDiagVec : Fin 2 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![1, 1, 0] | 1 => WithLp.toLp 2 ![-1, 1, 0]
private def sqAxisVec : Fin 2 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![1, 0, 0] | 1 => WithLp.toLp 2 ![0, 1, 0]

/-- The $8$ entangled PR-box states $\Omega_{16}, \dots, \Omega_{23}$. -/
def sqPRBoxState (p : OddParityIdx) : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  sqBipUnit + (1 / 4 : ℝ) • ∑ x, ∑ y, oddSign p x y • sqTensor (sqDiagVec x) (sqDiagVec y)

/-- The $8$ entangled HS ray effects $E_{16}, \dots, E_{23}$. -/
def sqHSRayEffect (p : OddParityIdx) : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  sqBipUnit + ∑ x : Fin 2, ∑ y : Fin 2, oddSign p x y • sqTensor (sqAxisVec x) (sqAxisVec y)

/-- Combined family of all $24$ bipartite states ($16$ product plus $8$ PR-box). -/
def sq24State : (Fin 4 × Fin 4) ⊕ OddParityIdx → EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  Sum.elim sqProdState sqPRBoxState

/-- Combined family of all $24$ bipartite ray effects ($16$ product plus $8$ HS). -/
def sq24RayEffect : (Fin 4 × Fin 4) ⊕ OddParityIdx → EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  Sum.elim sqProdRayEffect sqHSRayEffect

private lemma inner_sqDiagVec (x y : Fin 2) :
    ⟪sqDiagVec x, sqDiagVec y⟫_ℝ = if x = y then 2 else 0 := by
  rw [euclid3_inner]; fin_cases x <;> fin_cases y <;> norm_num [sqDiagVec]
private lemma inner_unit_sqDiagVec (x : Fin 2) : ⟪squareBitUnit, sqDiagVec x⟫_ℝ = 0 := by
  rw [euclid3_inner]; fin_cases x <;> norm_num [squareBitUnit, sqDiagVec]
private lemma inner_unit_sqAxisVec (x : Fin 2) : ⟪squareBitUnit, sqAxisVec x⟫_ℝ = 0 := by
  rw [euclid3_inner]; fin_cases x <;> norm_num [squareBitUnit, sqAxisVec]
private lemma inner_sqDiagVec_sqAxisVec (x a : Fin 2) :
    ⟪sqDiagVec x, sqAxisVec a⟫_ℝ = if x = 1 ∧ a = 0 then -1 else 1 := by
  rw [euclid3_inner]; fin_cases x <;> fin_cases a <;> norm_num [sqDiagVec, sqAxisVec]
private lemma inner_squareBitUnit_self : ⟪squareBitUnit, squareBitUnit⟫_ℝ = 1 := by
  rw [euclid3_inner]; norm_num [squareBitUnit]

private def sqIdxSetting : Fin 4 → Fin 2 := ![0, 1, 0, 1]
private def sqIdxSignBool : Fin 4 → Bool := ![true, true, false, false]

private lemma inner_rayEffect_sqDiagVec (k : Fin 4) (x : Fin 2) :
    ⟪squareBitRayEffect k, sqDiagVec x⟫_ℝ =
      if sqIdxSetting k = x then 2 * boolSign (sqIdxSignBool k) else 0 := by
  rw [euclid3_inner]; fin_cases k <;> fin_cases x <;>
    norm_num [squareBitRayEffect, sqDiagVec, sqIdxSetting, sqIdxSignBool, boolSign]
private lemma inner_pureState_sqAxisVec (i : Fin 4) (x : Fin 2) :
    ⟪squareBitPureState i, sqAxisVec x⟫_ℝ =
      if sqIdxSetting i = x then boolSign (sqIdxSignBool i) else 0 := by
  rw [euclid3_inner]; fin_cases i <;> fin_cases x <;>
    norm_num [squareBitPureState, sqAxisVec, sqIdxSetting, sqIdxSignBool, boolSign]
private lemma inner_sqPRBoxState_sqProdRayEffect (p : OddParityIdx) (kl : Fin 4 × Fin 4) :
    ⟪sqPRBoxState p, sqProdRayEffect kl⟫_ℝ = 1 + oddSign p (sqIdxSetting kl.1)
      (sqIdxSetting kl.2) * boolSign (sqIdxSignBool kl.1) * boolSign (sqIdxSignBool kl.2) := by
  rcases kl with ⟨k, l⟩
  rw [real_inner_comm, sqProdRayEffect, sqPRBoxState, inner_add_right, real_inner_smul_right,
    sqBipUnit, inner_sqTensor, real_inner_comm squareBitUnit (squareBitRayEffect k),
    real_inner_comm squareBitUnit (squareBitRayEffect l), squareBitRayEffect_unit,
    squareBitRayEffect_unit, inner_sqTensor_sum_fin2]
  simp only [inner_rayEffect_sqDiagVec, Fin.sum_univ_two]
  fin_cases k <;> fin_cases l <;> norm_num [sqIdxSetting, sqIdxSignBool, boolSign] <;> ring
private lemma inner_sqProdState_sqHSRayEffect (ij : Fin 4 × Fin 4) (p : OddParityIdx) :
    ⟪sqProdState ij, sqHSRayEffect p⟫_ℝ = 1 + oddSign p (sqIdxSetting ij.1)
      (sqIdxSetting ij.2) * boolSign (sqIdxSignBool ij.1) * boolSign (sqIdxSignBool ij.2) := by
  rcases ij with ⟨i, j⟩
  rw [sqProdState, sqHSRayEffect, inner_add_right, sqBipUnit, inner_sqTensor,
    real_inner_comm squareBitUnit (squareBitPureState i),
    real_inner_comm squareBitUnit (squareBitPureState j), squareBitPureState_unit,
    squareBitPureState_unit, inner_sqTensor_sum_fin2]
  simp only [inner_pureState_sqAxisVec, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> norm_num [sqIdxSetting, sqIdxSignBool, boolSign]
private lemma triple_boolSign_bounds (a b c : Bool) :
    0 ≤ 1 + boolSign a * boolSign b * boolSign c ∧
      1 + boolSign a * boolSign b * boolSign c ≤ 2 := by
  cases a <;> cases b <;> cases c <;> norm_num [boolSign]
private lemma odd_triple_le_two (p : OddParityIdx) (i j : Fin 4) :
    1 + oddSign p (sqIdxSetting i) (sqIdxSetting j) *
      boolSign (sqIdxSignBool i) * boolSign (sqIdxSignBool j) ≤ 2 := by
  dsimp only [oddSign]; exact (triple_boolSign_bounds _ _ _).2
private lemma inner_sq24State_sqProdRayEffect_nonneg (s : (Fin 4 × Fin 4) ⊕ OddParityIdx)
    (kl : Fin 4 × Fin 4) : 0 ≤ ⟪sq24State s, sqProdRayEffect kl⟫_ℝ := by
  rcases s with ij | p
  · rw [sq24State, Sum.elim_inl, sqProdState, sqProdRayEffect, inner_sqTensor]
    exact mul_nonneg (inner_squareBitPureState_rayEffect _ _)
      (inner_squareBitPureState_rayEffect _ _)
  · rw [sq24State, Sum.elim_inr, inner_sqPRBoxState_sqProdRayEffect]
    exact (triple_boolSign_bounds _ _ _).1
private lemma inner_sqProdState_sq24RayEffect_nonneg (ij : Fin 4 × Fin 4)
    (r : (Fin 4 × Fin 4) ⊕ OddParityIdx) : 0 ≤ ⟪sqProdState ij, sq24RayEffect r⟫_ℝ := by
  rcases r with kl | p
  · rw [sq24RayEffect, Sum.elim_inl, sqProdState, sqProdRayEffect, inner_sqTensor]
    exact mul_nonneg (inner_squareBitPureState_rayEffect _ _)
      (inner_squareBitPureState_rayEffect _ _)
  · rw [sq24RayEffect, Sum.elim_inr, inner_sqProdState_sqHSRayEffect]
    exact (triple_boolSign_bounds _ _ _).1
private lemma sqTensor_mem_prodRayCone {f g : EuclideanSpace ℝ (Fin 3)}
    (hf : f ∈ conicHullFin squareBitRayEffect) (hg : g ∈ conicHullFin squareBitRayEffect) :
    sqTensor f g ∈ conicHullFin sqProdRayEffect := by
  obtain ⟨w, hw, rfl⟩ := hf; obtain ⟨u, hu, rfl⟩ := hg
  refine ⟨fun kl => w kl.1 * u kl.2, fun kl => mul_nonneg (hw _) (hu _), ?_⟩
  ext p; simp only [sqTensor_apply, Fintype.sum_prod_type, sqProdRayEffect]
  change (∑ i : Fin 4, w i * squareBitRayEffect i p.1) *
      (∑ j : Fin 4, u j * squareBitRayEffect j p.2) =
    ∑ i : Fin 4, ∑ j : Fin 4, (w i * u j) *
      (squareBitRayEffect i p.1 * squareBitRayEffect j p.2)
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
private lemma sqBipUnit_mem_prodRayCone : sqBipUnit ∈ conicHullFin sqProdRayEffect :=
  sqTensor_mem_prodRayCone squareBitUnit_mem_rayCone squareBitUnit_mem_rayCone
private lemma sqBipUnit_mem_sq24RayCone : sqBipUnit ∈ conicHullFin sq24RayEffect := by
  obtain ⟨w, hw, hu⟩ := sqBipUnit_mem_prodRayCone
  refine ⟨Sum.elim w 0, fun r => by rcases r with kl | _ <;> [exact hw kl; exact le_rfl], ?_⟩
  rw [hu, Fintype.sum_sum_type]; simp [sq24RayEffect]

/-- **PR composite model**: all $24$ states and only the $16$ product ray effects. -/
def prModelTheory : StateEffectSpace (EuclideanSpace ℝ (Fin 3 × Fin 3)) :=
  mkFiniteConeSpace sq24State sqProdRayEffect sqBipUnit
    inner_sq24State_sqProdRayEffect_nonneg sqBipUnit_mem_prodRayCone

/-- **HS composite model**: the $16$ product states and all $24$ ray effects. -/
def hsModelTheory : StateEffectSpace (EuclideanSpace ℝ (Fin 3 × Fin 3)) :=
  mkFiniteConeSpace sqProdState sq24RayEffect sqBipUnit
    inner_sqProdState_sq24RayEffect_nonneg sqBipUnit_mem_sq24RayCone

private def entWit : OddParityIdx → OddParityIdx
  | (false, false, false) => (false, true, true) | (false, false, true) => (true, true, false)
  | (false, true, false) => (true, false, true) | (false, true, true) => (true, true, true)
  | (true, false, false) => (false, false, false) | (true, false, true) => (false, true, false)
  | (true, true, false) => (false, false, true) | (true, true, true) => (true, false, false)
private lemma inner_sqPRBoxState_entWit (p : OddParityIdx) :
    ⟪sqPRBoxState p, sqHSRayEffect (entWit p)⟫_ℝ = -1 := by
  rw [sqPRBoxState, sqHSRayEffect, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left]
  have huu : ⟪sqBipUnit, sqBipUnit⟫_ℝ = 1 := by
    rw [sqBipUnit, inner_sqTensor, inner_squareBitUnit_self, mul_one]
  have h0 : ∀ (g : Fin 2 → EuclideanSpace ℝ (Fin 3)) (w : Fin 2 → Fin 2 → ℝ),
      (∀ i, ⟪squareBitUnit, g i⟫_ℝ = 0) →
      ⟪sqBipUnit, ∑ a : Fin 2, ∑ b : Fin 2, w a b • sqTensor (g a) (g b)⟫_ℝ = 0 :=
    fun g w hg => by rw [sqBipUnit, inner_sqTensor_sum_fin2]; simp [hg]
  have hdiag : ⟪∑ x : Fin 2, ∑ y : Fin 2,
      oddSign p x y • sqTensor (sqDiagVec x) (sqDiagVec y), sqBipUnit⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact h0 sqDiagVec _ inner_unit_sqDiagVec
  rw [huu, h0 sqAxisVec _ inner_unit_sqAxisVec, hdiag, mul_zero, add_zero, zero_add]
  simp only [sum_inner, real_inner_smul_left, inner_sqTensor_sum_fin2, inner_sqDiagVec_sqAxisVec]
  rcases p with ⟨b₁, b₂, b₃⟩; cases b₁ <;> cases b₂ <;> cases b₃ <;>
    norm_num [entWit, oddSign, oddSignBool, boolSign, Fin.sum_univ_two]

/-- Every PR-box state `sqPRBoxState p` is normalized in `prModelTheory` yet entangled. -/
theorem sqPRBoxState_entangled (p : OddParityIdx) :
    prModelTheory.IsNormalizedState (sqPRBoxState p) ∧
      sqPRBoxState p ∉ hsModelTheory.stateCone := by
  refine ⟨(prModelTheory.isNormalizedState_iff _).mpr
    ⟨gen_mem_conicHullFin sq24State (Sum.inr p), ?_⟩, fun hmem => ?_⟩
  · change ⟪sqBipUnit, sqPRBoxState p⟫_ℝ = 1
    rw [sqPRBoxState, inner_add_right, real_inner_smul_right, sqBipUnit, inner_sqTensor,
      inner_squareBitUnit_self, inner_sqTensor_sum_fin2]; simp [inner_unit_sqDiagVec]
  · have h0 := hsModelTheory.inner_nonneg hmem
      (gen_mem_conicHullFin sq24RayEffect (Sum.inr (entWit p)))
    rw [sq24RayEffect, Sum.elim_inr, real_inner_comm, inner_sqPRBoxState_entWit] at h0; linarith

/-- Every $\frac{1}{2} E_{16+q}$ is an effect of `hsModelTheory` yet entangled. -/
theorem sqHSRayEffect_entangled (q : OddParityIdx) :
    hsModelTheory.IsEffect ((1 / 2 : ℝ) • sqHSRayEffect q) ∧
      sqHSRayEffect q ∉ prModelTheory.effectCone := by
  refine ⟨(hsModelTheory.isEffect_iff _).mpr ⟨hsModelTheory.smul_mem_effectCone (by norm_num)
    (gen_mem_conicHullFin sq24RayEffect (Sum.inr q)), ?_⟩, fun hmem => ?_⟩
  · let negQ : OddParityIdx := (!q.1, !q.2.1, !q.2.2)
    have hsign : ∀ x y : Fin 2, oddSign negQ x y = -oddSign q x y := fun x y => by
      rcases q with ⟨c₁, c₂, c₃⟩; fin_cases x <;> fin_cases y <;>
        cases c₁ <;> cases c₂ <;> cases c₃ <;> simp [negQ, oddSign, oddSignBool, boolSign]
    exact (show hsModelTheory.unit - (1 / 2 : ℝ) • sqHSRayEffect q =
        (1 / 2 : ℝ) • sqHSRayEffect negQ from by
      change sqBipUnit - (1 / 2 : ℝ) • sqHSRayEffect q = (1 / 2 : ℝ) • sqHSRayEffect negQ
      simp only [sqHSRayEffect, hsign, neg_smul, Finset.sum_neg_distrib]; module) ▸
      hsModelTheory.smul_mem_effectCone (by norm_num)
        (gen_mem_conicHullFin sq24RayEffect (Sum.inr negQ))
  · let p := entWit (entWit (entWit q))
    have hpq : entWit p = q := by
      rcases q with ⟨c₁, c₂, c₃⟩; cases c₁ <;> cases c₂ <;> cases c₃ <;> rfl
    have h0 := prModelTheory.inner_nonneg (gen_mem_conicHullFin sq24State (Sum.inr p)) hmem
    rw [sq24State, Sum.elim_inr, real_inner_comm, ← hpq, inner_sqPRBoxState_entWit] at h0
    linarith

private lemma sq24State_unit (s : (Fin 4 × Fin 4) ⊕ OddParityIdx) :
    ⟪sqBipUnit, sq24State s⟫_ℝ = 1 := by
  rcases s with ⟨i, j⟩ | p
  · simp [sq24State, sqProdState, sqBipUnit, inner_sqTensor, squareBitPureState_unit]
  · exact ((prModelTheory.isNormalizedState_iff _).mp (sqPRBoxState_entangled p).1).2
private lemma sqProdRayEffect_unit (kl : Fin 4 × Fin 4) :
    ⟪sqBipUnit, sqProdRayEffect kl⟫_ℝ = 1 := by
  simp [sqBipUnit, sqProdRayEffect, inner_sqTensor, squareBitRayEffect_unit]
private lemma sq24RayEffect_unit (r : (Fin 4 × Fin 4) ⊕ OddParityIdx) :
    ⟪sqBipUnit, sq24RayEffect r⟫_ℝ = 1 := by
  rcases r with kl | p
  · exact sqProdRayEffect_unit kl
  · rw [sq24RayEffect, Sum.elim_inr, sqHSRayEffect, inner_add_right, sqBipUnit, inner_sqTensor,
      inner_squareBitUnit_self, mul_one, inner_sqTensor_sum_fin2]; simp [inner_unit_sqAxisVec]
private def sqSettingRayIdx : Fin 2 → Bool → Fin 4
  | 0, true => 0 | 0, false => 2 | 1, true => 1 | 1, false => 3
private lemma sqSettingRay_eq (x : Fin 2) (b : Bool) :
    squareBitRayEffect (sqSettingRayIdx x b) = squareBitUnit + boolSign b • sqDiagVec x := by
  ext c; fin_cases x <;> cases b <;> fin_cases c <;>
    simp [sqSettingRayIdx, squareBitRayEffect, squareBitUnit, boolSign, sqDiagVec]
private def sqParityProdEffect (x y : Fin 2) (s : Bool) : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  (1 / 4 : ℝ) • sqProdRayEffect (sqSettingRayIdx x true, sqSettingRayIdx y s) +
    (1 / 4 : ℝ) • sqProdRayEffect (sqSettingRayIdx x false, sqSettingRayIdx y (!s))
private lemma sqParityProdEffect_eq (x y : Fin 2) (s : Bool) :
    sqParityProdEffect x y s =
      (1 / 2 : ℝ) • (sqBipUnit + boolSign s • sqTensor (sqDiagVec x) (sqDiagVec y)) := by
  have hbs : boolSign (!s) = -boolSign s := by cases s <;> simp [boolSign]
  ext p; simp only [sqParityProdEffect, sqProdRayEffect, sqSettingRay_eq, sqBipUnit,
    PiLp.add_apply, PiLp.smul_apply, sqTensor_apply, smul_eq_mul, hbs,
    show boolSign true = 1 from rfl, show boolSign false = -1 from rfl]; ring
private lemma sqParityProdEffect_isEffect (x y : Fin 2) (s : Bool) :
    prModelTheory.IsEffect (sqParityProdEffect x y s) := by
  have hmem : ∀ b : Bool, sqParityProdEffect x y b ∈ prModelTheory.effectCone := fun b =>
    prModelTheory.effectCone.add_mem
      (prModelTheory.smul_mem_effectCone (by norm_num) (gen_mem_conicHullFin sqProdRayEffect _))
      (prModelTheory.smul_mem_effectCone (by norm_num) (gen_mem_conicHullFin sqProdRayEffect _))
  refine (prModelTheory.isEffect_iff _).mpr ⟨hmem s, ?_⟩
  exact (show prModelTheory.unit - sqParityProdEffect x y s = sqParityProdEffect x y (!s) from by
    have hbs : boolSign (!s) = -boolSign s := by cases s <;> simp [boolSign]
    change sqBipUnit - sqParityProdEffect x y s = sqParityProdEffect x y (!s)
    rw [sqParityProdEffect_eq, sqParityProdEffect_eq, hbs, neg_smul]; module) ▸ hmem (!s)
private lemma half_one_add_boolSign_eq (s b : Bool) :
    1 / 2 * (1 + 1 / 4 * (boolSign s * (boolSign b * 4))) = if s = b then 1 else 0 := by
  cases s <;> cases b <;> norm_num [boolSign]
private lemma inner_sqParityProdEffect_prBox (x y : Fin 2) (s : Bool) (p : OddParityIdx) :
    ⟪sqParityProdEffect x y s, sqPRBoxState p⟫_ℝ = if s = oddSignBool p x y then 1 else 0 := by
  have hdx : ⟪sqTensor (sqDiagVec x) (sqDiagVec y), sqBipUnit⟫_ℝ = 0 := by
    rw [real_inner_comm, sqBipUnit, inner_sqTensor, inner_unit_sqDiagVec, zero_mul]
  rw [sqParityProdEffect_eq, sqPRBoxState, real_inner_smul_left, inner_add_left, inner_add_right,
    inner_add_right, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, hdx, sqBipUnit, inner_sqTensor, inner_squareBitUnit_self,
    inner_sqTensor_sum_fin2, inner_sqTensor_sum_fin2]
  simp only [inner_unit_sqDiagVec, inner_sqDiagVec, Fin.sum_univ_two]
  fin_cases x <;> fin_cases y <;> (norm_num [oddSign]; exact half_one_add_boolSign_eq s _)
private def stateDiagBool : Fin 4 → Fin 2 → Bool
  | 0, 0 => true | 0, 1 => false | 1, _ => true | 2, 0 => false | 2, 1 => true | 3, _ => false
private lemma inner_sqDiagVec_pureState (x : Fin 2) (i : Fin 4) :
    ⟪sqDiagVec x, squareBitPureState i⟫_ℝ = boolSign (stateDiagBool i x) := by
  rw [euclid3_inner]; fin_cases x <;> fin_cases i <;>
    norm_num [sqDiagVec, squareBitPureState, stateDiagBool, boolSign]
private lemma inner_sqParityProdEffect_prodState (x y : Fin 2) (s : Bool) (ij : Fin 4 × Fin 4) :
    ⟪sqParityProdEffect x y s, sqProdState ij⟫_ℝ = (1 + boolSign s *
      boolSign (stateDiagBool ij.1 x) * boolSign (stateDiagBool ij.2 y)) / 2 := by
  rw [sqParityProdEffect_eq, sqProdState, real_inner_smul_left, inner_add_left,
    real_inner_smul_left, sqBipUnit, inner_sqTensor, inner_sqTensor, squareBitPureState_unit,
    squareBitPureState_unit, inner_sqDiagVec_pureState, inner_sqDiagVec_pureState]; ring
private lemma sqTensor_isEffect_prModel {f g : EuclideanSpace ℝ (Fin 3)}
    (hf : squareBitTheory.IsEffect f) (hg : squareBitTheory.IsEffect g) :
    prModelTheory.IsEffect (sqTensor f g) := by
  obtain ⟨hf1, hf2⟩ := (squareBitTheory.isEffect_iff f).mp hf
  obtain ⟨hg1, hg2⟩ := (squareBitTheory.isEffect_iff g).mp hg
  refine (prModelTheory.isEffect_iff _).mpr ⟨sqTensor_mem_prodRayCone hf1 hg1, ?_⟩
  exact (show prModelTheory.unit - sqTensor f g = sqTensor (squareBitTheory.unit - f)
      squareBitUnit + sqTensor f (squareBitTheory.unit - g) from by
    ext p; change squareBitUnit p.1 * squareBitUnit p.2 - f p.1 * g p.2 =
      (squareBitUnit p.1 - f p.1) * squareBitUnit p.2 + f p.1 * (squareBitUnit p.2 - g p.2)
    ring) ▸ prModelTheory.effectCone.add_mem
    (sqTensor_mem_prodRayCone hf2 squareBitUnit_mem_rayCone) (sqTensor_mem_prodRayCone hf1 hg2)
private lemma prModel_isEffect_to_hsModel {E : EuclideanSpace ℝ (Fin 3 × Fin 3)}
    (hE : prModelTheory.IsEffect E) : hsModelTheory.IsEffect E := by
  have sub : ∀ {X}, X ∈ prModelTheory.effectCone → X ∈ hsModelTheory.effectCone :=
    fun ⟨w, hw, hx⟩ => ⟨Sum.elim w 0, fun r => by
      rcases r with kl | _ <;> [exact hw kl; exact le_rfl],
      by rw [hx, Fintype.sum_sum_type]; simp [sq24RayEffect]⟩
  obtain ⟨h1, h2⟩ := (prModelTheory.isEffect_iff E).mp hE
  exact (hsModelTheory.isEffect_iff E).mpr ⟨sub h1, sub h2⟩
private lemma exists_setting_bool_mismatch (ij : Fin 4 × Fin 4) (p : OddParityIdx) :
    ∃ x y : Fin 2, !(xor (stateDiagBool ij.1 x) (stateDiagBool ij.2 y)) ≠ oddSignBool p x y := by
  revert ij p; decide
private lemma parity_bool_mismatch_eval {b1 b2 b3 : Bool} (h : !(xor b1 b2) ≠ b3) :
    (1 + boolSign (!b3) * boolSign b1 * boolSign b2) / 2 = 1 ∧
      (1 + boolSign b3 * boolSign b1 * boolSign b2) / 2 = 0 := by
  cases b1 <;> cases b2 <;> cases b3 <;> first | contradiction | norm_num [boolSign]

private lemma sq24State_isPairwiseDistinguishable_prModel :
    prModelTheory.IsPairwiseDistinguishable sq24State := by
  have hsingle := ((squareBitTheory.isPairwiseDistinguishable_iff squareBitPureState).mp
    squareBitPureState_isPairwiseDistinguishable).2
  have hu_eff : squareBitTheory.IsEffect squareBitUnit := squareBitTheory.isEffect_unit
  rw [prModelTheory.isPairwiseDistinguishable_iff]
  refine ⟨fun s => (prModelTheory.isNormalizedState_iff _).mpr
    ⟨gen_mem_conicHullFin sq24State s, sq24State_unit s⟩, fun a b hab => ?_⟩
  rcases a with ⟨i, j⟩ | p <;> rcases b with ⟨i', j'⟩ | q
  · by_cases hi : i ≠ i'
    · obtain ⟨f, hf, hf1, hf0⟩ := hsingle hi
      exact ⟨sqTensor f squareBitUnit, sqTensor_isEffect_prModel hf hu_eff,
        by simp [sq24State, sqProdState, inner_sqTensor, hf1, squareBitPureState_unit],
        by simp [sq24State, sqProdState, inner_sqTensor, hf0]⟩
    · push Not at hi; subst hi
      obtain ⟨f, hf, hf1, hf0⟩ := hsingle (fun h => hab (by subst h; rfl) : j ≠ j')
      exact ⟨sqTensor squareBitUnit f, sqTensor_isEffect_prModel hu_eff hf,
        by simp [sq24State, sqProdState, inner_sqTensor, squareBitPureState_unit, hf1],
        by simp [sq24State, sqProdState, inner_sqTensor, hf0]⟩
  · obtain ⟨x, y, hxy⟩ := exists_setting_bool_mismatch (i, j) q
    exact ⟨sqParityProdEffect x y (!(oddSignBool q x y)), sqParityProdEffect_isEffect x y _,
      by rw [sq24State, Sum.elim_inl, inner_sqParityProdEffect_prodState]
         exact (parity_bool_mismatch_eval hxy).1,
      by rw [sq24State, Sum.elim_inr, inner_sqParityProdEffect_prBox]; cases oddSignBool q x y <;>
           simp⟩
  · obtain ⟨x, y, hxy⟩ := exists_setting_bool_mismatch (i', j') p
    exact ⟨sqParityProdEffect x y (oddSignBool p x y), sqParityProdEffect_isEffect x y _,
      by simp [sq24State, inner_sqParityProdEffect_prBox],
      by rw [sq24State, Sum.elim_inl, inner_sqParityProdEffect_prodState]
         exact (parity_bool_mismatch_eval hxy).2⟩
  · obtain ⟨x, y, hxy⟩ : ∃ x y : Fin 2, oddSignBool p x y ≠ oddSignBool q x y := by
      by_contra! hall; rcases p with ⟨b₁, b₂, b₃⟩; rcases q with ⟨c₁, c₂, c₃⟩
      exact hab (congrArg Sum.inr (Prod.ext (hall 0 0) (Prod.ext (hall 0 1) (hall 1 0))))
    exact ⟨sqParityProdEffect x y (oddSignBool p x y), sqParityProdEffect_isEffect x y _,
      by simp [sq24State, inner_sqParityProdEffect_prBox],
      by simp [sq24State, inner_sqParityProdEffect_prBox, hxy]⟩

private lemma sqProdState_unit (ij : Fin 4 × Fin 4) : ⟪sqBipUnit, sqProdState ij⟫_ℝ = 1 :=
  sq24State_unit (Sum.inl ij)
private lemma inner_sqProdState_sqProdRayEffect_le_four (ij kl : Fin 4 × Fin 4) :
    ⟪sqProdRayEffect kl, sqProdState ij⟫_ℝ ≤ 4 := by
  rw [real_inner_comm, sqProdState, sqProdRayEffect, inner_sqTensor]
  nlinarith [inner_squareBitPureState_rayEffect_le_two ij.1 kl.1,
    inner_squareBitPureState_rayEffect_le_two ij.2 kl.2,
    inner_squareBitPureState_rayEffect ij.1 kl.1, inner_squareBitPureState_rayEffect ij.2 kl.2]
private def prod4Idx : Fin 4 → Fin 4 × Fin 4 := ![(0, 0), (0, 2), (2, 0), (2, 2)]
private def prod4State (m : Fin 4) := sqProdState (prod4Idx m)
private def prod4Eff (m : Fin 4) :=
  sqTensor (squareBitHalfEffect (prod4Idx m).1) (squareBitHalfEffect (prod4Idx m).2)
private lemma prod4_isDistinguishable_pr : prModelTheory.IsDistinguishable prod4State := by
  refine (prModelTheory.isDistinguishable_iff _).mpr ⟨fun m =>
      (prModelTheory.isNormalizedState_iff _).mpr
        ⟨gen_mem_conicHullFin sq24State (Sum.inl _), sq24State_unit (Sum.inl _)⟩,
    prod4Eff, (prModelTheory.isMeasurement_iff _).mpr ⟨fun m => sqTensor_isEffect_prModel
        (squareBitHalfEffect_isEffect _) (squareBitHalfEffect_isEffect _),
      by change (∑ m : Fin 4, prod4Eff m) = sqBipUnit
         ext ⟨c₁, c₂⟩; fin_cases c₁ <;> fin_cases c₂ <;> norm_num [prod4Eff, prod4Idx,
           Fin.sum_univ_four, squareBitHalfEffect, squareBitRayEffect, sqBipUnit, squareBitUnit]⟩,
    fun m₁ m₂ => by
      dsimp only [prod4Eff, prod4State, sqProdState]; rw [inner_sqTensor, euclid3_inner]
      rw [euclid3_inner]; fin_cases m₁ <;> fin_cases m₂ <;>
        norm_num [prod4Idx, squareBitHalfEffect, squareBitRayEffect, squareBitPureState]⟩

/-- Operational (measurement) dimension of the bipartite **PR model** equals $4 = 2 \times 2$. -/
theorem prModelTheory_hasOperationalDim_four : prModelTheory.HasOperationalDim 4 :=
  (prModelTheory.hasOperationalDim_iff _).mpr ⟨⟨prod4State, prod4_isDistinguishable_pr⟩,
    fun _ _ hω => card_isDistinguishable_le_mkFiniteConeSpace sq24State_unit sqProdRayEffect_unit
      (by rw [sqBipUnit, inner_sqTensor, inner_squareBitUnit_self, mul_one]) (fun s kl => by
        push_cast; rcases s with ij | p
        · exact inner_sqProdState_sqProdRayEffect_le_four ij kl
        · rw [sq24State, Sum.elim_inr, real_inner_comm, inner_sqPRBoxState_sqProdRayEffect]
          exact le_trans (odd_triple_le_two p kl.1 kl.2) (by norm_num)) hω⟩

/-- Operational (measurement) dimension of the bipartite **HS model** equals $4 = 2 \times 2$. -/
theorem hsModelTheory_hasOperationalDim_four : hsModelTheory.HasOperationalDim 4 := by
  obtain ⟨_, M, hM, hδ⟩ := (prModelTheory.isDistinguishable_iff _).mp prod4_isDistinguishable_pr
  have hM' := (prModelTheory.isMeasurement_iff _).mp hM
  refine (hsModelTheory.hasOperationalDim_iff _).mpr ⟨⟨prod4State,
    (hsModelTheory.isDistinguishable_iff _).mpr ⟨fun m =>
      (hsModelTheory.isNormalizedState_iff _).mpr
        ⟨gen_mem_conicHullFin sqProdState _, sqProdState_unit _⟩, M,
      (hsModelTheory.isMeasurement_iff _).mpr
        ⟨fun m => prModel_isEffect_to_hsModel (hM'.1 m), hM'.2⟩, hδ⟩⟩,
    fun _ _ hω => card_isDistinguishable_le_mkFiniteConeSpace sqProdState_unit sq24RayEffect_unit
      (by rw [sqBipUnit, inner_sqTensor, inner_squareBitUnit_self, mul_one]) (fun ij r => by
        push_cast; rcases r with kl | p
        · exact inner_sqProdState_sqProdRayEffect_le_four ij kl
        · rw [sq24RayEffect, Sum.elim_inr, real_inner_comm, inner_sqProdState_sqHSRayEffect]
          exact le_trans (odd_triple_le_two p ij.1 ij.2) (by norm_num)) hω⟩

/-- Exact information dimension of the bipartite **PR model**: $\mathcal{I}(\mathrm{PR}) = 24$. -/
theorem prModelTheory_hasInformationDim_24 : prModelTheory.HasInformationDim 24 :=
  (by decide : Fintype.card ((Fin 4 × Fin 4) ⊕ OddParityIdx) = 24) ▸
    hasInformationDim_mkFiniteConeSpace sq24State_unit sq24State_isPairwiseDistinguishable_prModel

/-- The composite **PR model** wins $\mathcal{P}_D^{[24]}$. -/
theorem prModelTheory_canWin_24 : CanWinPairwiseGameN prModelTheory 24 :=
  (prop1_canWinPairwiseGameN_iff_le_of_hasInformationDim prModelTheory_hasInformationDim_24
    24).mpr le_rfl

/-- **Super-multiplicativity of information dimension in PR**:
$\mathcal{I}(\mathrm{SqBit}) \cdot \mathcal{I}(\mathrm{SqBit}) < \mathcal{I}(\mathrm{PR})$. -/
theorem prModelTheory_infoDim_supermultiplicative :
    squareBitTheory.informationDim * squareBitTheory.informationDim <
      prModelTheory.informationDim := by
  rw [squareBitTheory_hasInformationDim_four.informationDim_eq,
    prModelTheory_hasInformationDim_24.informationDim_eq]; norm_num

/-- The composite **HS model** has information dimension $16$. -/
theorem hsModelTheory_hasInformationDim_16 : hsModelTheory.HasInformationDim 16 := by
  refine (by decide : Fintype.card (Fin 4 × Fin 4) = 16) ▸ hasInformationDim_mkFiniteConeSpace
    sqProdState_unit ((hsModelTheory.isPairwiseDistinguishable_iff _).mpr ⟨fun ij =>
      (hsModelTheory.isNormalizedState_iff _).mpr ⟨gen_mem_conicHullFin sqProdState _,
        sqProdState_unit ij⟩, fun ij₁ ij₂ hne => ?_⟩)
  obtain ⟨e, he, he1, he0⟩ := ((prModelTheory.isPairwiseDistinguishable_iff sq24State).mp
    sq24State_isPairwiseDistinguishable_prModel).2 (fun h => hne (Sum.inl.inj h))
  exact ⟨e, prModel_isEffect_to_hsModel he, he1, he0⟩

end Papers.arxiv_2107_08675
