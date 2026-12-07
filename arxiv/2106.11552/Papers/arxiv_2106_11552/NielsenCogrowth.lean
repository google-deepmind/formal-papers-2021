module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Darbinyan, Rostislav Grigorchuk, Asif
   Shaikh, "Finitely generated subgroups of free groups as formal languages and their cogrowth",
   arXiv:2106.11552 (v2), https://arxiv.org/abs/2106.11552, DOI:
   https://doi.org/10.46298/jgcc.2021.13.2.7617. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.Automata.GeneratingSeries
public import PaperLib.GroupTheory.FreeGroup.CentralTree
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.LiminfLimsup
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2106_11552.AutomataEntropy
public import Papers.arxiv_2106_11552.CoreAndStallings
public import Papers.arxiv_2106_11552.NielsenSystems
public import Papers.arxiv_2106_11552.SchreierNielsenTrees

import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Cogrowth Series, Growth Rate, and Nielsen Rationality (§6.0–§6.1)

Formalizes Section 6.0 and Section 6.1 of Darbinyan, Grigorchuk, and Shaikh,
"Finitely generated subgroups of free groups as formal languages and their cogrowth"
(`arXiv:2106.11552v2`):

1. **Cogrowth function, series, growth rate & convergence
   (§6.0, Remark `growth_rate=log_entropy`)**: `cogrowthCount`, `cogrowthSeries`,
   `intCogrowthSeries`, `ratCogrowthSeries`, `growthRate`, comparison with
   `Real.exp (langEntropy (subgroupLanguage H))` for `H ≠ ⊥` (and separately for `H = ⊥`), the
   free-group upper bound `2 * m - 1`, and convergence radius `1 / growthRate H`.
2. **Nielsen basis decomposition & linear system (§6.1, `cor_statement 3.2`)**:
   partition of `subgroupLanguage H` into `{[]}` and `nielsenEndingWords w p`, polynomial linear
   system `nielsenMatrixIntPoly w` / `nielsenMatrixPoly w`, nilpotency of `1 - B(0)` via
   `nielsen_lcp_add_lt`, `det B(0) = 1`, `det B(X) ≠ 0`, Cramer's rule, and `cor_statement_3_2`.
3. **Formalization Note #6**: `erratum_det_B_zero_in_unit_disk` exhibiting `z = 1 / 3` inside
   the open unit disk where `det B(z) = 0` for the standard Nielsen basis of `FreeGroup (Fin 2)`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2106_11552

universe u

open Filter
open scoped Matrix Topology

/-! ### 1. Cogrowth Function, Series, Growth Rate & Convergence Radius (§6.0) -/

section CogrowthBasic

variable {α : Type*}

/-- Number `|H_n|` of elements of `H` of reduced word length `n`. -/
noncomputable def cogrowthCount (H : Subgroup (FreeGroup α)) (n : ℕ) : ℕ :=
  Language.wordCount (subgroupLanguage H) n

/-- Definitional formula for `cogrowthCount`. -/
theorem cogrowthCount_def (H : Subgroup (FreeGroup α)) (n : ℕ) :
    cogrowthCount H n = Language.wordCount (subgroupLanguage H) n := by rfl

/-- Every subgroup has cogrowth count `1` at length `0`. -/
@[simp]
theorem cogrowthCount_zero (H : Subgroup (FreeGroup α)) : cogrowthCount H 0 = 1 := by
  classical
  rw [cogrowthCount_def, Language.wordCount_zero, ite_eq_left_iff]
  exact fun h ↦ absurd (nil_mem_subgroupLanguage H) h

/-- Equivalence between `subgroupLanguage H` at length `n` and elements of `H` of norm `n`. -/
theorem cogrowthCount_eq_natCard_norm [DecidableEq α] (H : Subgroup (FreeGroup α)) (n : ℕ) :
    cogrowthCount H n = Nat.card {g : H // FreeGroup.norm (g : FreeGroup α) = n} := by
  rw [cogrowthCount_def, Language.wordCount_def]
  refine Nat.card_congr
    { toFun := fun ⟨u, hu, hlen⟩ ↦ by
        rw [mem_subgroupLanguage_iff] at hu
        exact ⟨⟨FreeGroup.mk u, hu.2⟩, by
          change (FreeGroup.mk u).toWord.length = n
          rw [FreeGroup.toWord_mk, hu.1.reduce_eq, hlen]⟩
      invFun := fun ⟨⟨g, hg⟩, hnorm⟩ ↦ ⟨g.toWord, mem_subgroupLanguage_iff.mpr
        ⟨FreeGroup.isReduced_toWord, by simpa [FreeGroup.mk_toWord] using hg⟩, hnorm⟩
      left_inv := fun ⟨u, hu, _⟩ ↦ Subtype.ext (by
        rw [mem_subgroupLanguage_iff] at hu; change (FreeGroup.mk u).toWord = u
        rw [FreeGroup.toWord_mk, hu.1.reduce_eq])
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext FreeGroup.mk_toWord) }

/-- The cogrowth generating series `∑ |H_n| X^n ∈ ℕ⟦X⟧`. -/
noncomputable def cogrowthSeries (H : Subgroup (FreeGroup α)) : PowerSeries ℕ :=
  Language.generatingSeries (subgroupLanguage H)

/-- Definitional formula for `cogrowthSeries`. -/
theorem cogrowthSeries_def (H : Subgroup (FreeGroup α)) :
    cogrowthSeries H = Language.generatingSeries (subgroupLanguage H) := by rfl

/-- The `n`-th coefficient of `cogrowthSeries H` is `cogrowthCount H n`. -/
@[simp]
theorem coeff_cogrowthSeries (H : Subgroup (FreeGroup α)) (n : ℕ) :
    PowerSeries.coeff n (cogrowthSeries H) = cogrowthCount H n :=
  Language.coeff_generatingSeries (subgroupLanguage H) n

/-- The integer cogrowth generating series `∑ |H_n| X^n ∈ ℤ⟦X⟧`. -/
noncomputable def intCogrowthSeries (H : Subgroup (FreeGroup α)) : PowerSeries ℤ :=
  Language.intGeneratingSeries (subgroupLanguage H)

/-- Definitional formula for `intCogrowthSeries`. -/
theorem intCogrowthSeries_def (H : Subgroup (FreeGroup α)) :
    intCogrowthSeries H = Language.intGeneratingSeries (subgroupLanguage H) := by rfl

/-- The `n`-th coefficient of `intCogrowthSeries H` is `(cogrowthCount H n : ℤ)`. -/
@[simp]
theorem coeff_intCogrowthSeries (H : Subgroup (FreeGroup α)) (n : ℕ) :
    PowerSeries.coeff n (intCogrowthSeries H) = (cogrowthCount H n : ℤ) :=
  Language.coeff_intGeneratingSeries (subgroupLanguage H) n

/-- Mapping `cogrowthSeries H` along `Nat.castRingHom ℤ` yields `intCogrowthSeries H`. -/
theorem map_natCast_cogrowthSeries (H : Subgroup (FreeGroup α)) :
    PowerSeries.map (Nat.castRingHom ℤ) (cogrowthSeries H) = intCogrowthSeries H :=
  Language.map_natCast_generatingSeries (subgroupLanguage H)

/-- The rational cogrowth generating series `∑ |H_n| X^n ∈ ℚ⟦X⟧`. -/
noncomputable def ratCogrowthSeries (H : Subgroup (FreeGroup α)) : PowerSeries ℚ :=
  PowerSeries.map (Nat.castRingHom ℚ) (cogrowthSeries H)

/-- Definitional formula for `ratCogrowthSeries`. -/
theorem ratCogrowthSeries_def (H : Subgroup (FreeGroup α)) :
    ratCogrowthSeries H = PowerSeries.map (Nat.castRingHom ℚ) (cogrowthSeries H) := by rfl

/-- The `n`-th coefficient of `ratCogrowthSeries H` is `(cogrowthCount H n : ℚ)`. -/
@[simp]
theorem coeff_ratCogrowthSeries (H : Subgroup (FreeGroup α)) (n : ℕ) :
    PowerSeries.coeff n (ratCogrowthSeries H) = (cogrowthCount H n : ℚ) := by
  rw [ratCogrowthSeries_def, PowerSeries.coeff_map, coeff_cogrowthSeries]; rfl

/-- Mapping `intCogrowthSeries H` along `Int.castRingHom ℚ` yields `ratCogrowthSeries H`. -/
theorem map_intCast_intCogrowthSeries (H : Subgroup (FreeGroup α)) :
    PowerSeries.map (Int.castRingHom ℚ) (intCogrowthSeries H) = ratCogrowthSeries H := by
  ext n; simp

/-- Growth rate `α_H = limsup_{n → ∞} |H_n|^{1/n}` (`growth_rate`, Eq. L747). -/
noncomputable def growthRate (H : Subgroup (FreeGroup α)) : ℝ :=
  Filter.limsup (fun n : ℕ ↦ (cogrowthCount H n : ℝ) ^ ((n : ℝ)⁻¹)) Filter.atTop

/-- Definitional formula for `growthRate`. -/
theorem growthRate_def (H : Subgroup (FreeGroup α)) :
    growthRate H =
      Filter.limsup (fun n : ℕ ↦ (cogrowthCount H n : ℝ) ^ ((n : ℝ)⁻¹)) Filter.atTop := by rfl

/-- For the trivial subgroup `⊥`, every positive length has cogrowth count `0`. -/
theorem cogrowthCount_bot_succ (n : ℕ) :
    cogrowthCount (⊥ : Subgroup (FreeGroup α)) (n + 1) = 0 := by
  classical
  rw [cogrowthCount_def, Language.wordCount_def]
  have _ : IsEmpty {w : List (α × Bool) |
      w ∈ subgroupLanguage (⊥ : Subgroup (FreeGroup α)) ∧ w.length = n + 1} :=
    ⟨fun ⟨w, hw, hl⟩ ↦ by
      rw [mem_subgroupLanguage_iff, Subgroup.mem_bot] at hw
      have h1 := FreeGroup.toWord_eq_nil_iff.mpr hw.2
      rw [FreeGroup.toWord_mk, hw.1.reduce_eq] at h1; simp [h1] at hl⟩
  exact Nat.card_of_isEmpty

/-- For the trivial subgroup `⊥`, `growthRate ⊥ = 0`. -/
theorem growthRate_bot : growthRate (⊥ : Subgroup (FreeGroup α)) = 0 := by
  have h : (fun n : ℕ ↦ (cogrowthCount (⊥ : Subgroup (FreeGroup α)) n : ℝ) ^ ((n : ℝ)⁻¹))
      =ᶠ[atTop] fun _ ↦ (0 : ℝ) := Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
    simp only [cogrowthCount_bot_succ, Nat.cast_zero]
    exact Real.zero_rpow (inv_ne_zero (by positivity))⟩
  rw [growthRate_def, Filter.limsup_congr h, Filter.limsup_const]

/-- Because `Real.log 0 = 0`, `langEntropy (subgroupLanguage ⊥) = 0 ≠ log (growthRate ⊥)`. -/
theorem langEntropy_subgroupLanguage_bot :
    langEntropy (subgroupLanguage (⊥ : Subgroup (FreeGroup α))) = 0 := by
  have h : (fun n : ℕ ↦ Real.log (Language.wordCount
      (subgroupLanguage (⊥ : Subgroup (FreeGroup α))) n : ℝ) / (n : ℝ))
      =ᶠ[atTop] fun _ ↦ (0 : ℝ) := Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
    dsimp only; rw [← cogrowthCount_def, cogrowthCount_bot_succ]; simp⟩
  rw [langEntropy_def, Filter.limsup_congr h, Filter.limsup_const]

end CogrowthBasic

section GrowthRateEntropy

private lemma exists_word_ge_of_ne_bot {α : Type*} (H : Subgroup (FreeGroup α)) (hH : H ≠ ⊥) :
    ∀ N : ℕ, ∃ w ∈ subgroupLanguage H, N ≤ w.length := by
  classical
  obtain ⟨g, hgH, hg1⟩ : ∃ g ∈ H, g ≠ 1 := by
    by_contra h; push Not at h; apply hH; ext g
    exact ⟨fun hg ↦ Subgroup.mem_bot.mpr (h g hg), fun hg ↦ (Subgroup.mem_bot.mp hg) ▸ H.one_mem⟩
  set r := FreeGroup.reduceCyclically g.toWord
  set c := FreeGroup.reduceCyclically.conjugator g.toWord
  have hdecomp : c ++ r ++ FreeGroup.invRev c = g.toWord :=
    FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically g.toWord
  have hr_ne : r ≠ [] := by
    intro hr0; rw [hr0, List.append_nil] at hdecomp
    cases hc : c with
    | nil =>
      rw [hc, List.nil_append] at hdecomp
      exact hg1 (FreeGroup.toWord_eq_nil_iff.mp (by
        simpa only [FreeGroup.invRev, List.reverse_nil, List.map_nil] using hdecomp.symm))
    | cons _ _ =>
      have hc_ne : c ≠ [] := by simp [hc]
      set a := c.getLast hc_ne
      have hsplit : c = c.dropLast ++ [a] := (List.dropLast_append_getLast hc_ne).symm
      have hinv : FreeGroup.invRev c = (a.1, !a.2) :: FreeGroup.invRev c.dropLast := by
        (conv_lhs => rw [hsplit]); simp [FreeGroup.invRev]
      have hinf : [a, (a.1, !a.2)] <:+: g.toWord := by
        rw [← hdecomp]; nth_rw 1 [hsplit]; rw [hinv]
        exact ⟨c.dropLast, FreeGroup.invRev c.dropLast, by simp [List.append_assoc]⟩
      have hbad := (FreeGroup.isReduced_toWord (x := g)).infix hinf
      simp [FreeGroup.IsReduced] at hbad
  have hr_len := List.length_pos_of_ne_nil hr_ne
  intro N; let k := N + 1
  have hword_gk : (g ^ k).toWord = c ++ (List.replicate k r).flatten ++ FreeGroup.invRev c := by
    rw [FreeGroup.toWord_pow,
      FreeGroup.reduceCyclically.reduce_flatten_replicate FreeGroup.isReduced_toWord k,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero N)]
  refine ⟨(g ^ k).toWord, mem_subgroupLanguage_iff.mpr
    ⟨FreeGroup.isReduced_toWord, by simpa [FreeGroup.mk_toWord] using H.pow_mem hgH k⟩, ?_⟩
  rw [hword_gk, List.length_append, List.length_append, List.length_flatten,
    List.map_replicate, List.sum_replicate, smul_eq_mul]
  have hmul : k ≤ k * r.length := Nat.le_mul_of_pos_right k hr_len; omega

private lemma cogrowthCount_bdd_top_pow {α : Type*} [Fintype α]
    (H : Subgroup (FreeGroup α)) (n : ℕ) :
    cogrowthCount H n ≤ (max (Fintype.card (α × Bool)) 1) ^ n :=
  (Language.wordCount_le_card_pow (subgroupLanguage H) n).trans
    (Nat.pow_le_pow_left (le_max_left _ _) n)

private lemma rpow_inv_bdd_above {α : Type*} [Finite α] (H : Subgroup (FreeGroup α)) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ (cogrowthCount H n : ℝ) ^ ((n : ℝ)⁻¹)) := by
  have _ := Fintype.ofFinite α; let K : ℝ := (max (Fintype.card (α × Bool)) 1 : ℕ)
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩; simp only [Set.mem_ofPred_eq]
  exact (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by dsimp only [K]; exact_mod_cast cogrowthCount_bdd_top_pow H n)
      (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq
    (Real.pow_rpow_inv_natCast hK_pos.le (by omega))

private lemma log_div_nonneg {α : Type*} (H : Subgroup (FreeGroup α)) (n : ℕ) :
    0 ≤ Real.log (cogrowthCount H n : ℝ) / (n : ℝ) := by
  by_cases hn : n = 0
  · subst hn; simp
  · by_cases hw0 : cogrowthCount H n = 0
    · simp [hw0]
    · exact div_nonneg (Real.log_nonneg (by
        exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hw0))) (Nat.cast_nonneg n)

private lemma log_div_bdd_above {α : Type*} [Finite α] (H : Subgroup (FreeGroup α)) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ Real.log (cogrowthCount H n : ℝ) / (n : ℝ)) := by
  have _ := Fintype.ofFinite α; let K : ℝ := (max (Fintype.card (α × Bool)) 1 : ℕ)
  have hK1 : (1 : ℝ) ≤ K := by dsimp only [K]; exact_mod_cast le_max_right _ 1
  refine ⟨Real.log K, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  simp only [Set.mem_ofPred_eq]; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ hn_pos]
  by_cases hw0 : cogrowthCount H n = 0
  · simp only [hw0, Nat.cast_zero, Real.log_zero]; exact mul_nonneg (Real.log_nonneg hK1) hn_pos.le
  · have hw_pos : (0 : ℝ) < cogrowthCount H n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hw0)
    calc Real.log (cogrowthCount H n : ℝ) ≤ Real.log (K ^ n) :=
          Real.log_le_log hw_pos (by dsimp only [K]; exact_mod_cast cogrowthCount_bdd_top_pow H n)
      _ = Real.log K * n := by rw [Real.log_pow]; ring

/-- Any nontrivial subgroup `H ≠ ⊥` has `1 ≤ growthRate H`. -/
theorem one_le_growthRate_of_ne_bot {α : Type*} [Finite α]
    (H : Subgroup (FreeGroup α)) (hH : H ≠ ⊥) : 1 ≤ growthRate H := by
  have _ := Fintype.ofFinite α; rw [growthRate_def]
  refine Filter.le_limsup_of_frequently_le (Filter.frequently_atTop.mpr fun N ↦ ?_)
    (rpow_inv_bdd_above H)
  obtain ⟨w, hw, hlen⟩ := exists_word_ge_of_ne_bot H hH (max N 1)
  refine ⟨w.length, le_trans (le_max_left _ _) hlen, ?_⟩
  have hw_pos : 1 ≤ cogrowthCount H w.length := by
    rw [cogrowthCount_def, Language.wordCount_def]
    have _ : Finite {u : List (α × Bool) | u ∈ subgroupLanguage H ∧ u.length = w.length} :=
      (Language.finite_words_of_length (subgroupLanguage H) w.length).to_subtype
    exact Nat.card_pos_iff.mpr ⟨⟨w, hw, rfl⟩, inferInstance⟩
  calc (1 : ℝ) = (1 : ℝ) ^ ((w.length : ℝ)⁻¹) := (Real.one_rpow _).symm
    _ ≤ (cogrowthCount H w.length : ℝ) ^ ((w.length : ℝ)⁻¹) :=
      Real.rpow_le_rpow zero_le_one (by exact_mod_cast hw_pos) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- **Remark `growth_rate=log_entropy` (L813)**: for every nontrivial subgroup `H ≠ ⊥` of a
finitely generated free group `FreeGroup α`,
`growthRate H = Real.exp (langEntropy (subgroupLanguage H))`. -/
theorem growthRate_eq_exp_langEntropy {α : Type*} [Finite α]
    (H : Subgroup (FreeGroup α)) (hH : H ≠ ⊥) :
    growthRate H = Real.exp (langEntropy (subgroupLanguage H)) := by
  let a : ℕ → ℝ := fun n ↦ Real.log (cogrowthCount H n : ℝ) / (n : ℝ)
  let b : ℕ → ℝ := fun n ↦ (cogrowthCount H n : ℝ) ^ ((n : ℝ)⁻¹)
  have ha_bdd := log_div_bdd_above H
  have hb_bdd := rpow_inv_bdd_above H
  have hexp_lim : Real.exp (langEntropy (subgroupLanguage H)) =
      Filter.limsup (fun n ↦ Real.exp (a n)) Filter.atTop := by
    rw [langEntropy_def]; exact Real.exp_monotone.map_limsup_of_continuousAt a
      Real.continuous_exp.continuousAt ha_bdd
      (Filter.isCoboundedUnder_le_of_le Filter.atTop (log_div_nonneg H))
  have hexp_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ Real.exp (a n)) := by
    obtain ⟨M, hM⟩ := ha_bdd; refine ⟨Real.exp M, ?_⟩; rw [Filter.eventually_map] at hM ⊢
    filter_upwards [hM] with n hn; exact Real.exp_le_exp.mpr hn
  have hexp_cobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n ↦ Real.exp (a n)) :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop fun n ↦ (Real.exp_pos (a n)).le
  refine le_antisymm ?_ ?_
  · rw [growthRate_def, hexp_lim]
    refine Filter.limsup_le_limsup (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      (Filter.isCoboundedUnder_le_of_le Filter.atTop fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
      hexp_bdd
    by_cases hw0 : cogrowthCount H n = 0
    · simp only [hw0, Nat.cast_zero]
      rw [Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]; exact (Real.exp_pos _).le
    · have hw_pos : (0 : ℝ) < cogrowthCount H n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hw0)
      dsimp only [b, a]; rw [Real.rpow_def_of_pos hw_pos, div_eq_mul_inv]
  · rw [hexp_lim]; refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    have hy1 : (1 : ℝ) ≤ y := (one_le_growthRate_of_ne_bot H hH).trans hy.le
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Filter.eventually_lt_of_limsup_lt (by simpa [growthRate_def] using hy) hb_bdd)
    refine Filter.limsup_le_of_le hexp_cobdd (Filter.eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩)
    by_cases hw0 : cogrowthCount H n = 0
    · simpa [a, hw0] using hy1
    · have hw_pos : (0 : ℝ) < cogrowthCount H n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hw0)
      have hbn : b n = Real.exp (a n) := by
        dsimp only [b, a]; rw [Real.rpow_def_of_pos hw_pos, div_eq_mul_inv]
      rw [← hbn]; exact (hN n (le_trans (le_max_left _ _) hn)).le

end GrowthRateEntropy

section ConvergenceRadius

/-- For `H = ⊤`, `cogrowthCount ⊤ 0 = 1`. -/
theorem cogrowthCount_top_zero {α : Type*} :
    cogrowthCount (⊤ : Subgroup (FreeGroup α)) 0 = 1 := cogrowthCount_zero ⊤

/-- For `H = ⊤` over finite `α`, `cogrowthCount ⊤ (n + 1) = 2 * |α| * (2 * |α| - 1) ^ n`. -/
theorem cogrowthCount_top_succ {α : Type*} [Fintype α] (n : ℕ) :
    cogrowthCount (⊤ : Subgroup (FreeGroup α)) (n + 1) =
      2 * Fintype.card α * (2 * Fintype.card α - 1) ^ n := by
  classical
  rw [cogrowthCount_eq_natCard_norm]
  have heq : Nat.card {g : (⊤ : Subgroup (FreeGroup α)) //
      FreeGroup.norm (g : FreeGroup α) = n + 1} = (FreeGroup.wordSphereFinset α (n + 1)).card := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun ⟨⟨g, _⟩, hg⟩ ↦ ⟨g, (FreeGroup.mem_wordSphereFinset_iff α).mpr hg⟩
        invFun := fun ⟨g, hg⟩ ↦ ⟨⟨g, Subgroup.mem_top g⟩,
          by change g.toWord.length = n + 1; rwa [← FreeGroup.mem_wordSphereFinset_iff]⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [heq, FreeGroup.card_wordSphereFinset_succ]

/-- For every subgroup `H ≤ FreeGroup α`, `cogrowthCount H n ≤ cogrowthCount ⊤ n`. -/
theorem cogrowthCount_le_top {α : Type*} [Finite α] (H : Subgroup (FreeGroup α)) (n : ℕ) :
    cogrowthCount H n ≤ cogrowthCount (⊤ : Subgroup (FreeGroup α)) n := by
  rw [cogrowthCount_def, cogrowthCount_def, Language.wordCount_def, Language.wordCount_def]
  have _ : Finite {w : List (α × Bool) |
      w ∈ subgroupLanguage (⊤ : Subgroup (FreeGroup α)) ∧ w.length = n} :=
    (Language.finite_words_of_length (subgroupLanguage ⊤) n).to_subtype
  exact Nat.card_le_card_of_injective
    (fun x ↦ ⟨x.1, mem_subgroupLanguage_iff.mpr
      ⟨(mem_subgroupLanguage_iff.mp x.2.1).1, Subgroup.mem_top _⟩, x.2.2⟩)
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

private lemma cogrowthCount_le_two_card_mul_pow {α : Type*} [Fintype α]
    (hm : 1 ≤ Fintype.card α) (H : Subgroup (FreeGroup α)) {n : ℕ} (hn : 1 ≤ n) :
    (cogrowthCount H n : ℝ) ≤
      (2 * (Fintype.card α : ℝ)) * (2 * (Fintype.card α : ℝ) - 1) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  have hsub : ((2 * Fintype.card α - 1 : ℕ) : ℝ) = 2 * (Fintype.card α : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hle_r : (cogrowthCount H (k + 1) : ℝ) ≤
      (2 * (Fintype.card α : ℝ)) * (2 * (Fintype.card α : ℝ) - 1) ^ k := by
    have hnat : (cogrowthCount H (k + 1) : ℝ) ≤
        (2 * Fintype.card α * (2 * Fintype.card α - 1) ^ k : ℕ) := by
      exact_mod_cast (cogrowthCount_le_top H (k + 1)).trans_eq (cogrowthCount_top_succ k)
    simpa [hsub] using hnat
  have hq1 : (1 : ℝ) ≤ 2 * (Fintype.card α : ℝ) - 1 := by
    have : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast hm
    linarith
  exact hle_r.trans (mul_le_mul_of_nonneg_left (by
    rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg (by linarith) k) hq1) (by positivity))

/-- Upper bound `growthRate H ≤ 2 * |α| - 1` for every subgroup `H ≤ FreeGroup α` (`|α| ≥ 1`). -/
theorem growthRate_le_two_card_sub_one {α : Type*} [Fintype α]
    (hm : 1 ≤ Fintype.card α) (H : Subgroup (FreeGroup α)) :
    growthRate H ≤ 2 * (Fintype.card α : ℝ) - 1 := by
  let q : ℝ := 2 * (Fintype.card α : ℝ) - 1; let C : ℝ := 2 * (Fintype.card α : ℝ)
  have hm' : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast hm
  have hq_pos : 0 < q := by dsimp only [q]; linarith
  have hC_pos : 0 < C := by dsimp only [C]; linarith
  let g : ℕ → ℝ := fun n ↦ Real.exp (Real.log C / (n : ℝ)) * q
  have hg_tend : Filter.Tendsto g Filter.atTop (nhds q) := by
    have hexp := (Real.continuous_exp.tendsto 0).comp
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Filter.Tendsto (fun n : ℕ ↦ Real.log C / (n : ℝ)) Filter.atTop (nhds 0))
    rw [Real.exp_zero] at hexp; simpa [g] using hexp.mul_const q
  have hle_g : ∀ᶠ n in Filter.atTop, (cogrowthCount H n : ℝ) ^ ((n : ℝ)⁻¹) ≤ g n := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    calc (cogrowthCount H n : ℝ) ^ ((n : ℝ)⁻¹)
        ≤ (C * q ^ n) ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow (Nat.cast_nonneg _)
          (cogrowthCount_le_two_card_mul_pow hm H hn) (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = C ^ ((n : ℝ)⁻¹) * (q ^ n) ^ ((n : ℝ)⁻¹) :=
          Real.mul_rpow hC_pos.le (pow_nonneg hq_pos.le n)
      _ = g n := by
          rw [Real.pow_rpow_inv_natCast hq_pos.le (by omega), Real.rpow_def_of_pos hC_pos,
            ← div_eq_mul_inv]
  rw [growthRate_def]
  exact (Filter.limsup_le_limsup hle_g (Filter.isCoboundedUnder_le_of_le Filter.atTop
    fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) hg_tend.isBoundedUnder_le).trans_eq
    hg_tend.limsup_eq

/-- The cogrowth series converges absolutely on the disk `‖z‖ < (2 * |α| - 1)⁻¹`. -/
theorem summable_cogrowthSeries_of_norm_lt {α : Type*} [Fintype α]
    (hm : 1 ≤ Fintype.card α) (H : Subgroup (FreeGroup α)) {z : ℂ}
    (hz : ‖z‖ < (2 * (Fintype.card α : ℝ) - 1)⁻¹) :
    Summable fun n : ℕ ↦ (cogrowthCount H n : ℂ) * z ^ n := by
  let q : ℝ := 2 * (Fintype.card α : ℝ) - 1
  have hm' : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast hm
  have hq_pos : 0 < q := by dsimp only [q]; linarith
  have hgeom := (summable_geometric_of_lt_one (mul_nonneg hq_pos.le (norm_nonneg z))
    ((mul_lt_mul_of_pos_left hz hq_pos).trans_eq (mul_inv_cancel₀ hq_pos.ne'))).mul_left
    (2 * (Fintype.card α : ℝ))
  refine Summable.of_norm_bounded_eventually_nat hgeom
    (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  rw [norm_mul, Complex.norm_natCast, Complex.norm_pow, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (cogrowthCount_le_two_card_mul_pow hm H hn)
    (pow_nonneg (norm_nonneg z) n)

/-- The cogrowth series converges for `‖z‖ < (growthRate H)⁻¹` when `0 < growthRate H`. -/
theorem summable_cogrowthSeries_of_norm_lt_inv_growthRate {α : Type*} [Finite α]
    (H : Subgroup (FreeGroup α)) (hpos : 0 < growthRate H) {z : ℂ}
    (hz : ‖z‖ < (growthRate H)⁻¹) :
    Summable fun n : ℕ ↦ (cogrowthCount H n : ℂ) * z ^ n := by
  by_cases hz0 : z = 0
  · subst hz0; exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp only [Finset.mem_singleton] at hn; simp [hn]
  · have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hlt_inv : growthRate H < ‖z‖⁻¹ := (lt_inv_comm₀ hzn_pos hpos).mp hz
    let r : ℝ := (growthRate H + ‖z‖⁻¹) / 2
    have hgr_lt_r : growthRate H < r := by dsimp only [r]; linarith
    have hgeom := summable_geometric_of_lt_one
      (mul_nonneg (hpos.trans hgr_lt_r).le (norm_nonneg z))
      ((mul_lt_mul_of_pos_right (by dsimp only [r]; linarith : r < ‖z‖⁻¹) hzn_pos).trans_eq
        (inv_mul_cancel₀ hzn_pos.ne'))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt
      (by simpa [growthRate_def] using hgr_lt_r) (rpow_inv_bdd_above H))
    refine Summable.of_norm_bounded_eventually_nat hgeom
      (Filter.eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩)
    have hpow : (cogrowthCount H n : ℝ) ≤ r ^ n := by
      have hp := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (hN n (le_trans (le_max_left _ _) hn)).le n
      rwa [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by omega)] at hp
    rw [norm_mul, Complex.norm_natCast, Complex.norm_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right hpow (pow_nonneg (norm_nonneg z) n)

/-- The cogrowth series diverges for `(growthRate H)⁻¹ < ‖z‖` when `0 < growthRate H`. -/
theorem not_summable_cogrowthSeries_of_inv_growthRate_lt_norm {α : Type*}
    (H : Subgroup (FreeGroup α)) (hpos : 0 < growthRate H) {z : ℂ}
    (hz : (growthRate H)⁻¹ < ‖z‖) :
    ¬ Summable fun n : ℕ ↦ (cogrowthCount H n : ℂ) * z ^ n := by
  intro hsum; have hzn_pos : 0 < ‖z‖ := (inv_pos.mpr hpos).trans hz
  have hfreq1 := (Filter.frequently_lt_of_lt_limsup
    (Filter.isCoboundedUnder_le_of_le Filter.atTop fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (by simpa [growthRate_def] using (inv_lt_comm₀ hpos hzn_pos).mp hz)).and_eventually
      (Filter.eventually_ge_atTop 1)
  have htend : Filter.Tendsto (fun n : ℕ ↦ ‖(cogrowthCount H n : ℂ) * z ^ n‖)
      Filter.atTop (nhds 0) := by simpa using hsum.tendsto_atTop_zero.norm
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (eventually_lt_nhds zero_lt_one))
  obtain ⟨n, hnN, hgt, hn1⟩ := Filter.frequently_atTop.mp hfreq1 N
  have hpow_lt : (‖z‖⁻¹) ^ n < (cogrowthCount H n : ℝ) := by
    have hp := pow_lt_pow_left₀ hgt (inv_nonneg.mpr hzn_pos.le) (by omega : n ≠ 0)
    rwa [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by omega)] at hp
  have hnorm_gt : 1 < ‖(cogrowthCount H n : ℂ) * z ^ n‖ := by
    rw [norm_mul, Complex.norm_natCast, Complex.norm_pow]
    calc (1 : ℝ) = (‖z‖⁻¹) ^ n * ‖z‖ ^ n := by rw [← mul_pow, inv_mul_cancel₀ hzn_pos.ne', one_pow]
      _ < (cogrowthCount H n : ℝ) * ‖z‖ ^ n := mul_lt_mul_of_pos_right hpow_lt (pow_pos hzn_pos n)
  exact absurd (hN n hnN) (not_lt.mpr hnorm_gt.le)

end ConvergenceRadius

/-! ### 2. Nielsen Ending Words Decomposition (§6.1) -/

section NielsenDecomposition

/-- Words of `subgroupLanguage H` whose unique `S`-reduced factorization in `w` ends with `w_p`. -/
def nielsenEndingWords {α ι : Type*} (w : ι → FreeGroup α) (p : ι × Bool) :
    Language (α × Bool) :=
  { u | FreeGroup.IsReduced u ∧ ∃ L : List (ι × Bool),
    FreeGroup.IsReduced L ∧ L.getLast? = some p ∧
    FreeGroup.mk u = FreeGroup.lift w (FreeGroup.mk L) }

/-- Definitional formula for `nielsenEndingWords`. -/
theorem nielsenEndingWords_def {α ι : Type*} (w : ι → FreeGroup α) (p : ι × Bool) :
    nielsenEndingWords w p = { u | FreeGroup.IsReduced u ∧ ∃ L : List (ι × Bool),
      FreeGroup.IsReduced L ∧ L.getLast? = some p ∧
      FreeGroup.mk u = FreeGroup.lift w (FreeGroup.mk L) } := by rfl

/-- Membership characterization for `nielsenEndingWords`. -/
@[simp]
theorem mem_nielsenEndingWords_iff {α ι : Type*} {w : ι → FreeGroup α} {p : ι × Bool}
    {u : List (α × Bool)} :
    u ∈ nielsenEndingWords w p ↔
      FreeGroup.IsReduced u ∧ ∃ L : List (ι × Bool),
        FreeGroup.IsReduced L ∧ L.getLast? = some p ∧
        FreeGroup.mk u = FreeGroup.lift w (FreeGroup.mk L) := by rfl

/-- Cancellation count `β(w_q, w_p)` between signed Nielsen generators. -/
def nielsenCancel {α ι : Type*} [DecidableEq α] (w : ι → FreeGroup α) (q p : ι × Bool) : ℕ :=
  cancelCount (FreeGroup.signedElem w q) (FreeGroup.signedElem w p)

/-- Definitional formula for `nielsenCancel`. -/
theorem nielsenCancel_def {α ι : Type*} [DecidableEq α] (w : ι → FreeGroup α) (q p : ι × Bool) :
    nielsenCancel w q p = cancelCount (FreeGroup.signedElem w q) (FreeGroup.signedElem w p) := by
  rfl

private lemma lift_mk_eq_prod_signedElem {α ι : Type*} (w : ι → FreeGroup α)
    (L : List (ι × Bool)) :
    FreeGroup.lift w (FreeGroup.mk L) = (L.map (FreeGroup.signedElem w)).prod := by
  rw [FreeGroup.lift_mk]; congr 1
  exact List.map_congr_left fun p _ ↦ by
    rcases p with ⟨i, _ | _⟩ <;> simp [FreeGroup.signedElem_true, FreeGroup.signedElem_false]

private lemma signedElem_mem_symmSet {α ι : Type*} (w : ι → FreeGroup α) (p : ι × Bool) :
    FreeGroup.signedElem w p ∈ symmSet (Set.range w) := by
  rw [mem_symmSet_iff]; rcases p with ⟨i, _ | _⟩ <;> simp

private lemma signedElem_ne_inv_iff {α ι : Type*} (w : ι → FreeGroup α)
    (hw_inj : Function.Injective w) (hw_ninv : ∀ i j, w i ≠ (w j)⁻¹) (q p : ι × Bool) :
    FreeGroup.signedElem w q ≠ (FreeGroup.signedElem w p)⁻¹ ↔ q ≠ (p.1, !p.2) := by
  rw [FreeGroup.signedElem_inv]
  refine ⟨fun h heq ↦ h (congrArg (FreeGroup.signedElem w) heq), fun h heq ↦ h ?_⟩
  rcases q with ⟨i, b₁⟩; rcases p with ⟨j, b₂⟩
  cases b₁ <;> cases b₂ <;> simp only [Bool.not_false, Bool.not_true,
    FreeGroup.signedElem_true, FreeGroup.signedElem_false] at heq
  · exact False.elim (hw_ninv i j (by rw [← heq, inv_inv]))
  · exact Prod.ext (hw_inj (inv_injective heq)) rfl
  · exact Prod.ext (hw_inj heq) rfl
  · exact False.elim (hw_ninv i j heq)

/-- Cancellation `nielsenCancel w q p` is bounded by the right factor norm when `q ≠ p⁻¹`. -/
theorem nielsenCancel_le_right {α ι : Type*} [DecidableEq α] {w : ι → FreeGroup α}
    (hS : IsNielsenSystem (Set.range w)) (hw_inj : Function.Injective w)
    (hw_ninv : ∀ i j, w i ≠ (w j)⁻¹) {q p : ι × Bool} (hqp : q ≠ (p.1, !p.2)) :
    nielsenCancel w q p ≤ FreeGroup.norm (FreeGroup.signedElem w p) := by
  rw [nielsenCancel_def]
  exact cancelCount_le_right_of_le (((hasNielsenProperty₁_iff _).mp
    ((isNielsenSystem_iff _).mp hS).1).2 _ (signedElem_mem_symmSet w q) _
      (signedElem_mem_symmSet w p) ((signedElem_ne_inv_iff w hw_inj hw_ninv q p).mpr hqp)).1

private lemma norm_signedElem_lt_of_cancel_eq {α ι : Type*} [DecidableEq α] {w : ι → FreeGroup α}
    (hS : IsNielsenSystem (Set.range w)) (hw_inj : Function.Injective w)
    (hw_ninv : ∀ i j, w i ≠ (w j)⁻¹) {r q p : ι × Bool}
    (hrq : r ≠ (q.1, !q.2)) (hqp : q ≠ (p.1, !p.2))
    (hq : FreeGroup.norm (FreeGroup.signedElem w q) = nielsenCancel w r q)
    (hp : FreeGroup.norm (FreeGroup.signedElem w p) = nielsenCancel w q p) :
    FreeGroup.norm (FreeGroup.signedElem w p) < FreeGroup.norm (FreeGroup.signedElem w q) := by
  have hlt := nielsen_lcp_add_lt hS (signedElem_mem_symmSet w r)
    (signedElem_mem_symmSet w q) (signedElem_mem_symmSet w p)
    ((signedElem_ne_inv_iff w hw_inj hw_ninv r q).mpr hrq)
    ((signedElem_ne_inv_iff w hw_inj hw_ninv q p).mpr hqp)
  rw [nielsenCancel_def, cancelCount_eq_two_mul_lcp] at hq hp; omega

/-- The empty word never belongs to `nielsenEndingWords w p`. -/
theorem nil_notMem_nielsenEndingWords {α ι : Type*} [DecidableEq α] {w : ι → FreeGroup α}
    (hS : IsNielsenSystem (Set.range w)) (hw_inj : Function.Injective w)
    (hw_ninv : ∀ i j, w i ≠ (w j)⁻¹) (p : ι × Bool) :
    ([] : List (α × Bool)) ∉ nielsenEndingWords w p := by
  rintro ⟨_, L, hL, hlast, hmk⟩
  have hL_ne : L ≠ [] := fun h0 ↦ by simp [h0] at hlast
  have hne1 := (nielsen_prod_suffix_and_cancelCount hS
    (isReducedNielsenList_map_signedElem w Set.mem_range_self hw_inj hw_ninv hL)
    (by simp [hL_ne])).1
  rw [← lift_mk_eq_prod_signedElem, ← hmk] at hne1; exact hne1 FreeGroup.one_eq_mk.symm

/-- For distinct signed indices `p ≠ q`, `nielsenEndingWords w p` and `nielsenEndingWords w q`
are disjoint. -/
theorem disjoint_nielsenEndingWords {α ι : Type*} [DecidableEq α] {w : ι → FreeGroup α}
    (hS : IsNielsenSystem (Set.range w)) (hw_inj : Function.Injective w)
    (hw_ninv : ∀ i j, w i ≠ (w j)⁻¹) {p q : ι × Bool} (hpq : p ≠ q) :
    Disjoint (nielsenEndingWords w p) (nielsenEndingWords w q) := by
  refine disjoint_iff.mpr (le_antisymm (fun u ⟨hu1, hu2⟩ ↦ ?_) bot_le)
  rcases hu1 with ⟨_, L₁, hL₁, hl₁, hmk₁⟩; rcases hu2 with ⟨_, L₂, hL₂, hl₂, hmk₂⟩
  have hL_eq := hL₁.eq_of_mk_eq hL₂
    (injective_lift_of_isNielsenSystem hS w Set.mem_range_self hw_inj hw_ninv
      (hmk₁.symm.trans hmk₂))
  exact absurd (Option.some.inj (hl₁.symm.trans (hL_eq ▸ hl₂))) hpq

/-- Every word in `subgroupLanguage H` is either `[]` or lies in `nielsenEndingWords w p` for some
`p : ι × Bool`. -/
theorem mem_subgroupLanguage_iff_nil_or_exists_nielsenEndingWords {α ι : Type*}
    {H : Subgroup (FreeGroup α)} {w : ι → FreeGroup α}
    (hgen : Subgroup.closure (Set.range w) = H) (u : List (α × Bool)) :
    u ∈ subgroupLanguage H ↔ u = [] ∨ ∃ p : ι × Bool, u ∈ nielsenEndingWords w p := by
  classical
  constructor
  · intro hu; obtain ⟨hu_red, hu_mem⟩ := mem_subgroupLanguage_iff.mp hu
    rw [← hgen, ← FreeGroup.range_lift w] at hu_mem; obtain ⟨x, hx⟩ := hu_mem
    by_cases hx1 : x = 1
    · subst hx1; rw [MonoidHom.map_one] at hx
      exact Or.inl (hu_red.eq_of_mk_eq FreeGroup.IsReduced.nil (hx.symm.trans FreeGroup.one_eq_mk))
    · have hne : x.toWord ≠ [] := by simpa [FreeGroup.toWord_eq_nil_iff] using hx1
      exact Or.inr ⟨x.toWord.getLast hne, hu_red, x.toWord, FreeGroup.isReduced_toWord,
        List.getLast?_eq_some_getLast hne, by rw [FreeGroup.mk_toWord, hx]⟩
  · rintro (rfl | ⟨p, hu_red, L, _, _, hmk⟩)
    · exact nil_mem_subgroupLanguage H
    · refine mem_subgroupLanguage_iff.mpr ⟨hu_red, ?_⟩
      rw [hmk, ← hgen, ← FreeGroup.range_lift w]; exact ⟨FreeGroup.mk L, rfl⟩

private lemma norm_lift_append_singleton {α ι : Type*} [DecidableEq α] {w : ι → FreeGroup α}
    (hS : IsNielsenSystem (Set.range w)) (hw_inj : Function.Injective w)
    (hw_ninv : ∀ i j, w i ≠ (w j)⁻¹) {L : List (ι × Bool)} (hL : FreeGroup.IsReduced L)
    (hne : L ≠ []) {q p : ι × Bool} (hlast : L.getLast? = some q) (hqp : q ≠ (p.1, !p.2)) :
    FreeGroup.norm (FreeGroup.lift w (FreeGroup.mk (L ++ [p]))) =
      FreeGroup.norm (FreeGroup.lift w (FreeGroup.mk L)) +
        (FreeGroup.norm (FreeGroup.signedElem w p) - nielsenCancel w q p) := by
  have hn_red := isReducedNielsenList_map_signedElem w Set.mem_range_self hw_inj hw_ninv hL
  have hmap_ne : L.map (FreeGroup.signedElem w) ≠ [] := by simp [hne]
  have hlast_map : (L.map (FreeGroup.signedElem w)).getLast hmap_ne = FreeGroup.signedElem w q := by
    rw [List.getLast_map, Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hlast)]
  have hstep := ((nielsen_prod_suffix_and_cancelCount hS hn_red hmap_ne).2.2
    (FreeGroup.signedElem w p) (signedElem_mem_symmSet w p)
    (by rw [hlast_map]; exact (signedElem_ne_inv_iff w hw_inj hw_ninv q p).mpr hqp)).2.1
  rw [hlast_map, ← lift_mk_eq_prod_signedElem] at hstep
  have hmul : FreeGroup.lift w (FreeGroup.mk (L ++ [p])) =
      FreeGroup.lift w (FreeGroup.mk L) * FreeGroup.signedElem w p := by
    rw [lift_mk_eq_prod_signedElem, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, ← lift_mk_eq_prod_signedElem]
  rwa [hmul, nielsenCancel_def]

private lemma isReduced_append_singleton_iff {α : Type*} {L : List (α × Bool)} {p : α × Bool} :
    FreeGroup.IsReduced (L ++ [p]) ↔
      FreeGroup.IsReduced L ∧ ∀ q ∈ L.getLast?, q ≠ (p.1, !p.2) := by
  simp only [FreeGroup.IsReduced, List.isChain_append, List.isChain_singleton,
    List.head?_singleton, Option.mem_def, Option.some.injEq, forall_eq']
  refine ⟨fun ⟨hL, _, hjoin⟩ ↦ ⟨hL, fun q hq heq ↦ by
    have h2 := hjoin q hq (by simp [heq]); rw [heq] at h2; cases p.2 <;> simp at h2⟩,
    fun ⟨hL, hjoin⟩ ↦ ⟨hL, trivial, fun q hq _ ↦ by
      have hne := hjoin q hq; rcases q with ⟨i, b₁⟩; rcases p with ⟨j, b₂⟩
      cases b₁ <;> cases b₂ <;> simp_all⟩⟩

private lemma norm_lift_take_lt_of_add_le {α ι : Type*} [DecidableEq α] [Fintype ι]
    {w : ι → FreeGroup α} (hS : IsNielsenSystem (Set.range w)) (hw_inj : Function.Injective w)
    (hw_ninv : ∀ i j, w i ≠ (w j)⁻¹) {L : List (ι × Bool)} (hL : FreeGroup.IsReduced L)
    {k : ℕ} (hk : 1 ≤ k)
    (hkM : k + (Finset.univ.sup (fun p : ι × Bool ↦ FreeGroup.norm (FreeGroup.signedElem w p)) + 2)
      ≤ L.length) :
    FreeGroup.norm (FreeGroup.lift w (FreeGroup.mk (L.take k))) + 1 ≤
      FreeGroup.norm (FreeGroup.lift w (FreeGroup.mk (L.take
        (k + (Finset.univ.sup (fun p : ι × Bool ↦
          FreeGroup.norm (FreeGroup.signedElem w p)) + 2))))) := by
  let wn : (ι × Bool) → ℕ := fun p ↦ FreeGroup.norm (FreeGroup.signedElem w p)
  let nl : ℕ → ℕ := fun m ↦ FreeGroup.norm (FreeGroup.lift w (FreeGroup.mk (L.take m)))
  let M := Finset.univ.sup fun p : ι × Bool ↦ FreeGroup.norm (FreeGroup.signedElem w p)
  have hP_red : ∀ t ≤ M + 2, FreeGroup.IsReduced (L.take (k + t)) := fun t _ ↦
    hL.infix (List.take_prefix (k + t) L).isInfix
  have hP_ne : ∀ t ≤ M + 2, L.take (k + t) ≠ [] := fun t ht ↦
    List.ne_nil_of_length_pos (by rw [List.length_take_of_le (by omega)]; omega)
  have hP_norm : ∀ (t : ℕ) (ht : t < M + 2), ∃ q : ι × Bool,
      (L.take (k + t)).getLast? = some q ∧ q ≠ ((L[k + t]'(by omega)).1, !(L[k + t]'(by omega)).2) ∧
      nl (k + (t + 1)) = nl (k + t) +
        (wn (L[k + t]'(by omega)) - nielsenCancel w q (L[k + t]'(by omega))) := fun t ht ↦ by
    have hstep : L.take (k + (t + 1)) = L.take (k + t) ++ [L[k + t]'(by omega)] := by
      rw [← Nat.add_assoc, List.take_succ_eq_append_getElem (by omega)]
    have hred1 := hP_red (t + 1) ht; rw [hstep, isReduced_append_singleton_iff] at hred1
    have hne := hP_ne t ht.le; set q := (L.take (k + t)).getLast hne
    have hlast : (L.take (k + t)).getLast? = some q := List.getLast?_eq_some_getLast hne
    refine ⟨q, hlast, hred1.2 q hlast, ?_⟩; dsimp only [nl, wn]; rw [hstep]
    exact norm_lift_append_singleton hS hw_inj hw_ninv (hP_red t ht.le) hne hlast (hred1.2 q hlast)
  have hP_mono : ∀ t₁ t₂, t₁ ≤ t₂ → t₂ ≤ M + 2 → nl (k + t₁) ≤ nl (k + t₂) := by
    intro t₁ t₂ h12 ht2; induction h12 with
    | refl => exact le_rfl
    | @step m hm ih =>
      obtain ⟨_, _, _, heq⟩ := hP_norm m (Nat.lt_of_succ_le ht2)
      have ih' := ih (Nat.le_of_succ_le ht2); rw [Nat.succ_eq_add_one, heq]; omega
  by_contra hnot
  have hle_top : nl (k + (M + 2)) ≤ nl k := by dsimp only [nl, M] at *; omega
  have hconst : ∀ t ≤ M + 2, nl (k + t) = nl k := fun t ht ↦ by
    have hm1 := hP_mono 0 t (Nat.zero_le t) ht; have hm2 := hP_mono t (M + 2) ht le_rfl
    rw [Nat.add_zero] at hm1; omega
  have hzero : ∀ (t : ℕ) (ht : t < M + 2), ∃ q : ι × Bool,
      (L.take (k + t)).getLast? = some q ∧ q ≠ ((L[k + t]'(by omega)).1, !(L[k + t]'(by omega)).2) ∧
      wn (L[k + t]'(by omega)) = nielsenCancel w q (L[k + t]'(by omega)) := fun t ht ↦ by
    obtain ⟨q, hlast, hinv, heq⟩ := hP_norm t ht
    have hc1 := hconst t ht.le; have hc2 := hconst (t + 1) ht
    have hle := nielsenCancel_le_right hS hw_inj hw_ninv hinv
    dsimp only [wn] at heq ⊢; exact ⟨q, hlast, hinv, by omega⟩
  have hdrop : ∀ (t : ℕ) (ht : t ≤ M + 1), wn (L[k + t]'(by omega)) + t ≤ M := fun t ↦ by
    induction t with
    | zero => exact fun _ ↦ Finset.le_sup (f := fun p : ι × Bool ↦
        FreeGroup.norm (FreeGroup.signedElem w p)) (Finset.mem_univ (L[k + 0]'(by omega)))
    | succ t ih_t =>
      intro ht; obtain ⟨r, _, hr_ne, hr_eq⟩ := hzero t (by omega)
      obtain ⟨q, hq_last, hq_ne, hq_eq⟩ := hzero (t + 1) (by omega)
      have hq_val : q = L[k + t]'(by omega) := Option.some.inj (hq_last.symm.trans (by
        rw [← Nat.add_assoc, List.take_succ_eq_append_getElem (by omega),
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp))
      rw [hq_val] at hq_ne hq_eq; dsimp only [wn] at hr_eq hq_eq ⊢
      have hlt := norm_signedElem_lt_of_cancel_eq hS hw_inj hw_ninv hr_ne hq_ne hr_eq hq_eq
      have ih_prev := ih_t (by omega); dsimp only [wn] at ih_prev; omega
  have hbot := hdrop (M + 1) le_rfl
  have hpos := symmSet_pos_norm ((isNielsenSystem_iff _).mp hS).1
    (signedElem_mem_symmSet w (L[k + (M + 1)]'(by omega)))
  dsimp only [wn] at hbot; omega

private lemma length_le_mul_norm_lift_of_isReduced {α ι : Type*} [DecidableEq α] [Fintype ι]
    {w : ι → FreeGroup α} (hS : IsNielsenSystem (Set.range w)) (hw_inj : Function.Injective w)
    (hw_ninv : ∀ i j, w i ≠ (w j)⁻¹) :
    let M := Finset.univ.sup fun p : ι × Bool ↦ FreeGroup.norm (FreeGroup.signedElem w p)
    ∀ L : List (ι × Bool), FreeGroup.IsReduced L →
      L.length ≤ (M + 2) * FreeGroup.norm (FreeGroup.lift w (FreeGroup.mk L)) := by
  intro M L hL; induction hlen : L.length using Nat.strongRecOn generalizing L with
  | ind m ih =>
    subst hlen; by_cases hsmall : L.length ≤ M + 2
    · by_cases h0 : L.length = 0
      · simp [h0]
      · have hn_red := isReducedNielsenList_map_signedElem w Set.mem_range_self hw_inj hw_ninv hL
        have hne1 := (nielsen_prod_suffix_and_cancelCount hS hn_red
          (by simp [List.ne_nil_of_length_pos (Nat.pos_of_ne_zero h0)])).1
        rw [← lift_mk_eq_prod_signedElem] at hne1
        have hpos : 1 ≤ FreeGroup.norm (FreeGroup.lift w (FreeGroup.mk L)) := by
          by_contra hlt; exact hne1 (FreeGroup.norm_eq_zero.mp (by omega))
        exact hsmall.trans (Nat.le_mul_of_pos_right _ hpos)
    · set k := L.length - (M + 2)
      have hih := ih k (by omega) (L.take k) (hL.infix (List.take_prefix k L).isInfix)
        (List.length_take_of_le (by omega))
      have hinc := norm_lift_take_lt_of_add_le hS hw_inj hw_ninv hL (by omega : 1 ≤ k) (by omega)
      rw [show k + (M + 2) = L.length by omega, List.take_length] at hinc
      calc L.length = k + (M + 2) := by omega
        _ ≤ (M + 2) * FreeGroup.norm (FreeGroup.lift w (FreeGroup.mk (L.take k))) + (M + 2) :=
            Nat.add_le_add_right hih _
        _ = (M + 2) * (FreeGroup.norm (FreeGroup.lift w (FreeGroup.mk (L.take k))) + 1) := by ring
        _ ≤ (M + 2) * FreeGroup.norm (FreeGroup.lift w (FreeGroup.mk L)) :=
            Nat.mul_le_mul_left _ hinc

private def nielsenReducedLists {α ι : Type*} [DecidableEq α] (w : ι → FreeGroup α)
    (p : ι × Bool) (n : ℕ) : Type _ :=
  {L : List (ι × Bool) // FreeGroup.IsReduced L ∧ L.getLast? = some p ∧
    FreeGroup.norm (FreeGroup.lift w (FreeGroup.mk L)) = n}

private lemma finite_nielsenReducedLists {α ι : Type*} [DecidableEq α] [Finite ι]
    {w : ι → FreeGroup α} (hS : IsNielsenSystem (Set.range w)) (hw_inj : Function.Injective w)
    (hw_ninv : ∀ i j, w i ≠ (w j)⁻¹) (p : ι × Bool) (n : ℕ) :
    Finite (nielsenReducedLists w p n) := by
  classical
  have _ := Fintype.ofFinite ι
  let N := (Finset.univ.sup (fun q : ι × Bool ↦ FreeGroup.norm (FreeGroup.signedElem w q)) + 2) * n
  have hfin_len : {L : List (ι × Bool) | L.length ≤ N}.Finite := by
    rw [show {L : List (ι × Bool) | L.length ≤ N} =
        ⋃ k ∈ Finset.range (N + 1), {L : List (ι × Bool) | L.length = k} by ext L; simp]
    exact (Finset.finite_toSet _).biUnion fun k _ ↦
      (Language.finite_words_of_length (⊤ : Language (ι × Bool)) k).subset fun _ hL ↦ ⟨trivial, hL⟩
  have _ : Finite {L : List (ι × Bool) // L.length ≤ N} := hfin_len.to_subtype
  refine Finite.of_injective (fun L : nielsenReducedLists w p n ↦ (⟨L.1, by
      have hb := length_le_mul_norm_lift_of_isReduced hS hw_inj hw_ninv L.1 L.2.1
      rwa [L.2.2.2] at hb⟩ : {L : List (ι × Bool) // L.length ≤ N}))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

private noncomputable def endingWordsEquivReducedLists {α ι : Type*} [DecidableEq α]
    {w : ι → FreeGroup α} (hS : IsNielsenSystem (Set.range w)) (hw_inj : Function.Injective w)
    (hw_ninv : ∀ i j, w i ≠ (w j)⁻¹) (p : ι × Bool) (n : ℕ) :
    {u : List (α × Bool) // u ∈ nielsenEndingWords w p ∧ u.length = n} ≃
      nielsenReducedLists w p n where
  toFun u :=
    let hex := (mem_nielsenEndingWords_iff.mp u.2.1).2; let hL := Classical.choose_spec hex
    ⟨Classical.choose hex, hL.1, hL.2.1, by
      change (FreeGroup.lift w (FreeGroup.mk (Classical.choose hex))).toWord.length = n
      rw [← hL.2.2, FreeGroup.toWord_mk, (mem_nielsenEndingWords_iff.mp u.2.1).1.reduce_eq, u.2.2]⟩
  invFun L := ⟨(FreeGroup.lift w (FreeGroup.mk L.1)).toWord, mem_nielsenEndingWords_iff.mpr
    ⟨FreeGroup.isReduced_toWord, L.1, L.2.1, L.2.2.1, FreeGroup.mk_toWord⟩, L.2.2.2⟩
  left_inv u := Subtype.ext (by
    have hL := Classical.choose_spec (mem_nielsenEndingWords_iff.mp u.2.1).2
    change (FreeGroup.lift w (FreeGroup.mk (Classical.choose _))).toWord = u.1
    rw [← hL.2.2, FreeGroup.toWord_mk, (mem_nielsenEndingWords_iff.mp u.2.1).1.reduce_eq])
  right_inv L := Subtype.ext (by
    have hex : ∃ L' : List (ι × Bool), FreeGroup.IsReduced L' ∧ L'.getLast? = some p ∧
        FreeGroup.mk (FreeGroup.lift w (FreeGroup.mk L.1)).toWord =
          FreeGroup.lift w (FreeGroup.mk L') := ⟨L.1, L.2.1, L.2.2.1, FreeGroup.mk_toWord⟩
    have hspec := Classical.choose_spec hex
    exact hspec.1.eq_of_mk_eq L.2.1 (injective_lift_of_isNielsenSystem hS w Set.mem_range_self
      hw_inj hw_ninv (hspec.2.2.symm.trans FreeGroup.mk_toWord)))

private lemma finite_nielsenEndingWords_length {α ι : Type*} [DecidableEq α] [Finite ι]
    {w : ι → FreeGroup α} (hS : IsNielsenSystem (Set.range w)) (hw_inj : Function.Injective w)
    (hw_ninv : ∀ i j, w i ≠ (w j)⁻¹) (p : ι × Bool) (n : ℕ) :
    {u : List (α × Bool) | u ∈ nielsenEndingWords w p ∧ u.length = n}.Finite := by
  have _ := finite_nielsenReducedLists hS hw_inj hw_ninv p n
  exact Set.finite_coe_iff.mp
    (Finite.of_equiv _ (endingWordsEquivReducedLists hS hw_inj hw_ninv p n).symm)

/-- Decomposition of the cogrowth generating series over `ℕ⟦X⟧` along the Nielsen basis `w`. -/
theorem cogrowthSeries_eq_one_add_sum_nielsen {α ι : Type*} [DecidableEq α] [Fintype ι]
    {H : Subgroup (FreeGroup α)} {w : ι → FreeGroup α}
    (hS : IsNielsenSystem (Set.range w)) (hw_inj : Function.Injective w)
    (hw_ninv : ∀ i j, w i ≠ (w j)⁻¹) (hgen : Subgroup.closure (Set.range w) = H) :
    cogrowthSeries H =
      1 + ∑ p : ι × Bool, Language.generatingSeries (nielsenEndingWords w p) := by
  classical
  ext n
  rw [coeff_cogrowthSeries, map_add, map_sum]; simp only [Language.coeff_generatingSeries]
  rcases n with _ | n
  · rw [cogrowthCount_zero, PowerSeries.coeff_zero_one, Finset.sum_eq_zero (fun p _ ↦ by
      rw [Language.wordCount_zero, ite_eq_right_iff]
      exact fun h ↦ absurd h (nil_notMem_nielsenEndingWords hS hw_inj hw_ninv p)), add_zero]
  · rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)),
      zero_add, cogrowthCount_def, Language.wordCount_def]
    simp_rw [Language.wordCount_def]
    have _ : ∀ p : ι × Bool,
        Finite {u : List (α × Bool) | u ∈ nielsenEndingWords w p ∧ u.length = n + 1} := fun p ↦
      (finite_nielsenEndingWords_length hS hw_inj hw_ninv p (n + 1)).to_subtype
    let e : {u : List (α × Bool) | u ∈ subgroupLanguage H ∧ u.length = n + 1} ≃
        Σ p : ι × Bool, {u : List (α × Bool) | u ∈ nielsenEndingWords w p ∧ u.length = n + 1} :=
      { toFun := fun ⟨u, hu, hlen⟩ ↦
          let hex := ((mem_subgroupLanguage_iff_nil_or_exists_nielsenEndingWords hgen u).mp
            hu).resolve_left (by rintro rfl; simp at hlen)
          ⟨Classical.choose hex, u, Classical.choose_spec hex, hlen⟩
        invFun := fun ⟨p, u, hu, hlen⟩ ↦
          ⟨u, (mem_subgroupLanguage_iff_nil_or_exists_nielsenEndingWords hgen u).mpr
            (Or.inr ⟨p, hu⟩), hlen⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨p, u, hu, hlen⟩ ↦ by
          have hex := ((mem_subgroupLanguage_iff_nil_or_exists_nielsenEndingWords hgen u).mp
            ((mem_subgroupLanguage_iff_nil_or_exists_nielsenEndingWords hgen u).mpr
              (Or.inr ⟨p, hu⟩))).resolve_left (by rintro rfl; simp at hlen)
          have hp_eq : Classical.choose hex = p := by
            by_contra hne
            exact (disjoint_nielsenEndingWords hS hw_inj hw_ninv hne).notMem_of_mem_left
              (Classical.choose_spec hex) hu
          subst hp_eq; rfl }
    rw [Nat.card_congr e, Nat.card_sigma]

/-- Decomposition of `intCogrowthSeries H` over `ℤ⟦X⟧` along the Nielsen basis `w`. -/
theorem intCogrowthSeries_eq_one_add_sum_nielsen {α ι : Type*} [DecidableEq α] [Fintype ι]
    {H : Subgroup (FreeGroup α)} {w : ι → FreeGroup α}
    (hS : IsNielsenSystem (Set.range w)) (hw_inj : Function.Injective w)
    (hw_ninv : ∀ i j, w i ≠ (w j)⁻¹) (hgen : Subgroup.closure (Set.range w) = H) :
    intCogrowthSeries H =
      1 + ∑ p : ι × Bool, Language.intGeneratingSeries (nielsenEndingWords w p) := by
  simpa [map_natCast_cogrowthSeries, Language.map_natCast_generatingSeries] using
    congrArg (PowerSeries.map (Nat.castRingHom ℤ))
      (cogrowthSeries_eq_one_add_sum_nielsen hS hw_inj hw_ninv hgen)

end NielsenDecomposition

/-! ### 3. The Nielsen Linear System, Nilpotency, Cramer's Rule & Formalization Note #6 (§6.1) -/

section NielsenLinearSystem

/-- The Nielsen transition matrix `B(X)` over `ℤ[X]` (`§6.1`, `§7.2`). -/
noncomputable def nielsenMatrixIntPoly {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (w : ι → FreeGroup α) : Matrix (ι × Bool) (ι × Bool) (Polynomial ℤ) :=
  Matrix.of fun p q ↦ (if p = q then 1 else 0) - if q = (p.1, !p.2) then 0
    else Polynomial.X ^ (FreeGroup.norm (FreeGroup.signedElem w p) - nielsenCancel w q p)

/-- Definitional formula for `nielsenMatrixIntPoly`. -/
theorem nielsenMatrixIntPoly_def {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (w : ι → FreeGroup α) :
    nielsenMatrixIntPoly w = Matrix.of fun p q ↦ (if p = q then 1 else 0) -
      if q = (p.1, !p.2) then 0
      else Polynomial.X ^ (FreeGroup.norm (FreeGroup.signedElem w p) - nielsenCancel w q p) := by
  rfl

/-- Entry formula for `nielsenMatrixIntPoly`. -/
@[simp]
theorem nielsenMatrixIntPoly_apply {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (w : ι → FreeGroup α) (p q : ι × Bool) :
    nielsenMatrixIntPoly w p q = (if p = q then 1 else 0) - if q = (p.1, !p.2) then 0
      else Polynomial.X ^ (FreeGroup.norm (FreeGroup.signedElem w p) - nielsenCancel w q p) := by
  rfl

/-- The Nielsen right-hand side vector `Z(X)` over `ℤ[X]`. -/
noncomputable def nielsenRHSIntPoly {α ι : Type*} [DecidableEq α] (w : ι → FreeGroup α) :
    (ι × Bool) → Polynomial ℤ :=
  fun p ↦ Polynomial.X ^ FreeGroup.norm (FreeGroup.signedElem w p)

/-- Definitional formula for `nielsenRHSIntPoly`. -/
theorem nielsenRHSIntPoly_def {α ι : Type*} [DecidableEq α] (w : ι → FreeGroup α) :
    nielsenRHSIntPoly w = fun p ↦ Polynomial.X ^ FreeGroup.norm (FreeGroup.signedElem w p) := by
  rfl

/-- Entry formula for `nielsenRHSIntPoly`. -/
@[simp]
theorem nielsenRHSIntPoly_apply {α ι : Type*} [DecidableEq α] (w : ι → FreeGroup α)
    (p : ι × Bool) :
    nielsenRHSIntPoly w p = Polynomial.X ^ FreeGroup.norm (FreeGroup.signedElem w p) := by rfl

/-- The Nielsen solution vector `Y(X)` over `ℤ⟦X⟧`. -/
noncomputable def nielsenIntSeriesVec {α ι : Type*} (w : ι → FreeGroup α) :
    (ι × Bool) → PowerSeries ℤ :=
  fun p ↦ Language.intGeneratingSeries (nielsenEndingWords w p)

/-- Definitional formula for `nielsenIntSeriesVec`. -/
theorem nielsenIntSeriesVec_def {α ι : Type*} (w : ι → FreeGroup α) :
    nielsenIntSeriesVec w = fun p ↦ Language.intGeneratingSeries (nielsenEndingWords w p) := by
  rfl

/-- Entry formula for `nielsenIntSeriesVec`. -/
@[simp]
theorem nielsenIntSeriesVec_apply {α ι : Type*} (w : ι → FreeGroup α) (p : ι × Bool) :
    nielsenIntSeriesVec w p = Language.intGeneratingSeries (nielsenEndingWords w p) := by rfl

/-- The Nielsen transition matrix `B(X)` over `ℚ[X]`. -/
noncomputable def nielsenMatrixPoly {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (w : ι → FreeGroup α) : Matrix (ι × Bool) (ι × Bool) (Polynomial ℚ) :=
  (nielsenMatrixIntPoly w).map (Polynomial.mapRingHom (Int.castRingHom ℚ))

/-- Definitional formula for `nielsenMatrixPoly`. -/
theorem nielsenMatrixPoly_def {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (w : ι → FreeGroup α) :
    nielsenMatrixPoly w =
      (nielsenMatrixIntPoly w).map (Polynomial.mapRingHom (Int.castRingHom ℚ)) := by rfl

/-- Entry formula for `nielsenMatrixPoly`. -/
@[simp]
theorem nielsenMatrixPoly_apply {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (w : ι → FreeGroup α) (p q : ι × Bool) :
    nielsenMatrixPoly w p q = (if p = q then 1 else 0) - if q = (p.1, !p.2) then 0
      else Polynomial.X ^ (FreeGroup.norm (FreeGroup.signedElem w p) - nielsenCancel w q p) := by
  rw [nielsenMatrixPoly_def, Matrix.map_apply, nielsenMatrixIntPoly_apply]
  change Polynomial.map (Int.castRingHom ℚ) _ = _
  simp only [Polynomial.map_sub, apply_ite (Polynomial.map (Int.castRingHom ℚ)),
    Polynomial.map_one, Polynomial.map_zero, Polynomial.map_pow, Polynomial.map_X]

/-- The Nielsen right-hand side vector `Z(X)` over `ℚ[X]`. -/
noncomputable def nielsenRHSPoly {α ι : Type*} [DecidableEq α] (w : ι → FreeGroup α) :
    (ι × Bool) → Polynomial ℚ :=
  fun p ↦ (nielsenRHSIntPoly w p).map (Int.castRingHom ℚ)

/-- Definitional formula for `nielsenRHSPoly`. -/
theorem nielsenRHSPoly_def {α ι : Type*} [DecidableEq α] (w : ι → FreeGroup α) :
    nielsenRHSPoly w = fun p ↦ (nielsenRHSIntPoly w p).map (Int.castRingHom ℚ) := by rfl

/-- Entry formula for `nielsenRHSPoly`. -/
@[simp]
theorem nielsenRHSPoly_apply {α ι : Type*} [DecidableEq α] (w : ι → FreeGroup α) (p : ι × Bool) :
    nielsenRHSPoly w p = Polynomial.X ^ FreeGroup.norm (FreeGroup.signedElem w p) := by
  rw [nielsenRHSPoly_def]; simp [nielsenRHSIntPoly_apply]

/-- The Nielsen solution vector `Y(X)` over `ℚ⟦X⟧`. -/
noncomputable def nielsenSeriesVec {α ι : Type*} (w : ι → FreeGroup α) :
    (ι × Bool) → PowerSeries ℚ :=
  fun p ↦ PowerSeries.map (Nat.castRingHom ℚ) (Language.generatingSeries (nielsenEndingWords w p))

/-- Definitional formula for `nielsenSeriesVec`. -/
theorem nielsenSeriesVec_def {α ι : Type*} (w : ι → FreeGroup α) :
    nielsenSeriesVec w = fun p ↦
      PowerSeries.map (Nat.castRingHom ℚ) (Language.generatingSeries (nielsenEndingWords w p)) := by
  rfl

/-- Entry formula for `nielsenSeriesVec`. -/
@[simp]
theorem nielsenSeriesVec_apply {α ι : Type*} (w : ι → FreeGroup α) (p : ι × Bool) :
    nielsenSeriesVec w p =
      PowerSeries.map (Nat.castRingHom ℚ) (Language.generatingSeries (nielsenEndingWords w p)) := by
  rfl

private lemma nielsenSeriesVec_eq_map_int {α ι : Type*} (w : ι → FreeGroup α) (p : ι × Bool) :
    nielsenSeriesVec w p = PowerSeries.map (Int.castRingHom ℚ) (nielsenIntSeriesVec w p) := by
  ext n; simp

private lemma generatingSeries_nielsenEndingWords_eq {α ι : Type*} [DecidableEq α] [Fintype ι]
    [DecidableEq ι] {w : ι → FreeGroup α} (hS : IsNielsenSystem (Set.range w))
    (hw_inj : Function.Injective w) (hw_ninv : ∀ i j, w i ≠ (w j)⁻¹) (p : ι × Bool) :
    Language.generatingSeries (nielsenEndingWords w p) =
      ((Polynomial.X ^ FreeGroup.norm (FreeGroup.signedElem w p) : Polynomial ℕ) : PowerSeries ℕ) +
        ∑ q ∈ Finset.univ.erase (p.1, !p.2),
          ((Polynomial.X ^ (FreeGroup.norm (FreeGroup.signedElem w p) -
            nielsenCancel w q p) : Polynomial ℕ) : PowerSeries ℕ) *
            Language.generatingSeries (nielsenEndingWords w q) := by
  ext n; rw [Language.coeff_generatingSeries, map_add, map_sum, Polynomial.coe_pow,
    Polynomial.coe_X, PowerSeries.coeff_X_pow]
  let d : (ι × Bool) → ℕ := fun q ↦
    FreeGroup.norm (FreeGroup.signedElem w p) - nielsenCancel w q p
  have hsum_eq : ∑ q ∈ Finset.univ.erase (p.1, !p.2), PowerSeries.coeff n
      (((Polynomial.X ^ d q : Polynomial ℕ) : PowerSeries ℕ) *
        Language.generatingSeries (nielsenEndingWords w q)) =
      ∑ q : {q : ι × Bool // q ∈ Finset.univ.erase (p.1, !p.2) ∧ d q ≤ n},
        Nat.card (nielsenReducedLists w q.1 (n - d q.1)) := by
    have hrew : ∀ q : ι × Bool, PowerSeries.coeff n (((Polynomial.X ^ d q : Polynomial ℕ) :
        PowerSeries ℕ) * Language.generatingSeries (nielsenEndingWords w q)) =
        if d q ≤ n then Nat.card (nielsenReducedLists w q (n - d q)) else 0 := fun q ↦ by
      rw [Polynomial.coe_pow, Polynomial.coe_X, PowerSeries.X_pow_mul,
        PowerSeries.coeff_mul_X_pow', Language.coeff_generatingSeries]
      split_ifs with hle
      · rw [Language.wordCount_def]
        exact Nat.card_congr (endingWordsEquivReducedLists hS hw_inj hw_ninv q _)
      · rfl
    simp_rw [hrew, ← Finset.sum_filter]
    exact Finset.sum_subtype ((Finset.univ.erase (p.1, !p.2)).filter fun q ↦ d q ≤ n)
      (fun _ ↦ Finset.mem_filter) _
  rw [hsum_eq, Language.wordCount_def]
  trans Nat.card (nielsenReducedLists w p n)
  · exact Nat.card_congr (endingWordsEquivReducedLists hS hw_inj hw_ninv p n)
  let I := {q : ι × Bool // q ∈ Finset.univ.erase (p.1, !p.2) ∧ d q ≤ n}
  let eStep : nielsenReducedLists w p n ≃
      ({ _u : Unit // n = FreeGroup.norm (FreeGroup.signedElem w p) } ⊕
        Σ q : I, nielsenReducedLists w q.1 (n - d q.1)) :=
    { toFun := fun ⟨L, hL, hlast, hnorm⟩ ↦ by
        have hne : L ≠ [] := fun h0 ↦ by simp [h0] at hlast
        have hdrop_eq : L.dropLast ++ [p] = L :=
          (Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hlast)) ▸
            List.dropLast_append_getLast hne
        by_cases hnil : L.dropLast = []
        · exact Sum.inl ⟨(), by
            rw [← hnorm, show L = [p] by rw [← hdrop_eq, hnil, List.nil_append],
              FreeGroup.lift_mk_singleton_central_tree]⟩
        · have hdrop_red := hL.infix (List.dropLast_prefix L).isInfix
          let q := L.dropLast.getLast hnil
          have hlast_q : L.dropLast.getLast? = some q := List.getLast?_eq_some_getLast hnil
          have hred_app := hL; rw [← hdrop_eq, isReduced_append_singleton_iff] at hred_app
          have hqp := hred_app.2 q hlast_q
          have hnorm_app := norm_lift_append_singleton hS hw_inj hw_ninv hdrop_red hnil hlast_q hqp
          rw [hdrop_eq, hnorm] at hnorm_app
          have hle := nielsenCancel_le_right hS hw_inj hw_ninv hqp
          exact Sum.inr ⟨⟨q, Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ _⟩,
            by dsimp only [d, q] at hnorm_app ⊢; omega⟩,
            L.dropLast, hdrop_red, hlast_q, by dsimp only [d, q] at hnorm_app ⊢; omega⟩
      invFun := fun
        | Sum.inl ⟨(), hn⟩ =>
          ⟨[p], FreeGroup.IsReduced.singleton, by simp,
            by rw [FreeGroup.lift_mk_singleton_central_tree, hn]⟩
        | Sum.inr ⟨⟨q, hq_mem, hd_le⟩, ⟨L', hL', hlast', hnorm'⟩⟩ =>
          have hqp : q ≠ (p.1, !p.2) := (Finset.mem_erase.mp hq_mem).1
          have hne' : L' ≠ [] := fun h0 ↦ by simp [h0] at hlast'
          ⟨L' ++ [p], isReduced_append_singleton_iff.mpr ⟨hL', fun r hr ↦ by
              rw [hlast', Option.mem_def, Option.some.injEq] at hr; exact hr ▸ hqp⟩,
            by simp, by
              rw [norm_lift_append_singleton hS hw_inj hw_ninv hL' hne' hlast' hqp, hnorm']
              dsimp only [d] at hd_le ⊢; omega⟩
      left_inv := fun ⟨L, _, hlast, _⟩ ↦ by
        have hne : L ≠ [] := fun h0 ↦ by simp [h0] at hlast
        have hdrop_eq : L.dropLast ++ [p] = L :=
          (Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hlast)) ▸
            List.dropLast_append_getLast hne
        by_cases hnil : L.dropLast = []
        · simp only [hnil, dite_true]; apply Subtype.ext; change [p] = L
          rw [← hdrop_eq, hnil, List.nil_append]
        · simp only [hnil, dite_false]; exact Subtype.ext hdrop_eq
      right_inv := fun
        | Sum.inl ⟨(), _⟩ => by simp [List.dropLast]
        | Sum.inr ⟨⟨q, _, _⟩, ⟨L', _, hlast', _⟩⟩ => by
          have hne' : L' ≠ [] := fun h0 ↦ by simp [h0] at hlast'
          have hq_eq := Option.some.inj ((List.getLast?_eq_some_getLast hne').symm.trans hlast')
          subst hq_eq; simp only [List.dropLast_concat, hne', dite_false]
          have hmk : ∀ {q₁ q₂ : I} (_ : q₁ = q₂) {x₁ : nielsenReducedLists w q₁.1 (n - d q₁.1)}
              {x₂ : nielsenReducedLists w q₂.1 (n - d q₂.1)}, x₁.1 = x₂.1 →
              (Sum.inr ⟨q₁, x₁⟩ : { _u : Unit // n = FreeGroup.norm (FreeGroup.signedElem w p) } ⊕
                Σ q : I, nielsenReducedLists w q.1 (n - d q.1)) = Sum.inr ⟨q₂, x₂⟩ := by
            rintro q₁ _ rfl ⟨x, _⟩ ⟨_, _⟩ h; subst h; rfl
          exact hmk (Subtype.ext ((by rintro _ rfl _; rfl :
            ∀ M (_ : M = L') (hneM : M ≠ []), M.getLast hneM = L'.getLast hne')
            _ List.dropLast_concat _)) rfl }
  have _ : Finite { _u : Unit // n = FreeGroup.norm (FreeGroup.signedElem w p) } := Subtype.finite
  have _ : ∀ q : I, Finite (nielsenReducedLists w q.1 (n - d q.1)) :=
    fun q ↦ finite_nielsenReducedLists hS hw_inj hw_ninv q.1 _
  rw [Nat.card_congr eStep, Nat.card_sum, Nat.card_sigma]; congr 1
  split_ifs with hn_eq
  · have _ : Unique { _u : Unit // n = FreeGroup.norm (FreeGroup.signedElem w p) } :=
      ⟨⟨⟨(), hn_eq⟩⟩, fun ⟨⟨⟩, _⟩ ↦ rfl⟩
    exact Nat.card_unique
  · have _ : IsEmpty { _u : Unit // n = FreeGroup.norm (FreeGroup.signedElem w p) } :=
      ⟨fun ⟨_, h⟩ ↦ hn_eq h⟩
    exact Nat.card_of_isEmpty

/-- **Nielsen linear system `BY = Z` in `PowerSeries ℤ`**. -/
theorem nielsen_linear_system_intPowerSeries {α ι : Type*} [DecidableEq α] [Fintype ι]
    [DecidableEq ι] {w : ι → FreeGroup α} (hS : IsNielsenSystem (Set.range w))
    (hw_inj : Function.Injective w) (hw_ninv : ∀ i j, w i ≠ (w j)⁻¹) :
    (nielsenMatrixIntPoly w).map Polynomial.coeToPowerSeries.ringHom *ᵥ
        nielsenIntSeriesVec w =
      fun p ↦ (nielsenRHSIntPoly w p : PowerSeries ℤ) := by
  ext p n
  have heq_p : nielsenIntSeriesVec w p = (nielsenRHSIntPoly w p : PowerSeries ℤ) +
      ∑ q ∈ Finset.univ.erase (p.1, !p.2),
        ((Polynomial.X ^ (FreeGroup.norm (FreeGroup.signedElem w p) -
            nielsenCancel w q p) : Polynomial ℤ) : PowerSeries ℤ) *
          nielsenIntSeriesVec w q := by
    have hnat := congrArg (PowerSeries.map (Nat.castRingHom ℤ))
      (generatingSeries_nielsenEndingWords_eq hS hw_inj hw_ninv p)
    simpa [nielsenIntSeriesVec_apply, nielsenRHSIntPoly_apply, Polynomial.coe_pow,
      Polynomial.coe_X, Language.map_natCast_generatingSeries] using hnat
  have hlhs : ((nielsenMatrixIntPoly w).map Polynomial.coeToPowerSeries.ringHom *ᵥ
      nielsenIntSeriesVec w) p =
      nielsenIntSeriesVec w p -
        ∑ q ∈ Finset.univ.erase (p.1, !p.2),
          ((Polynomial.X ^ (FreeGroup.norm (FreeGroup.signedElem w p) -
              nielsenCancel w q p) : Polynomial ℤ) : PowerSeries ℤ) *
            nielsenIntSeriesVec w q := by
    rw [Matrix.mulVec, dotProduct]
    simp only [Matrix.map_apply, nielsenMatrixIntPoly_apply, map_sub,
      apply_ite (Polynomial.coeToPowerSeries.ringHom (R := ℤ)), map_one, map_zero,
      Polynomial.coeToPowerSeries.ringHom_apply, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · simp [ite_mul]
    · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (p.1, !p.2))]
      simp only [ite_true, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun q hq ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hq)]
  rw [hlhs, sub_eq_of_eq_add heq_p]

/-- **Nielsen linear system `BY = Z` in `PowerSeries ℚ`**. -/
theorem nielsen_linear_system_powerSeries {α ι : Type*} [DecidableEq α] [Fintype ι]
    [DecidableEq ι] {w : ι → FreeGroup α} (hS : IsNielsenSystem (Set.range w))
    (hw_inj : Function.Injective w) (hw_ninv : ∀ i j, w i ≠ (w j)⁻¹) :
    (nielsenMatrixPoly w).map Polynomial.coeToPowerSeries.ringHom *ᵥ nielsenSeriesVec w =
      fun p ↦ (nielsenRHSPoly w p : PowerSeries ℚ) := by
  ext p n
  have hp := congrArg (fun f ↦ PowerSeries.map (Int.castRingHom ℚ) (f p))
    (nielsen_linear_system_intPowerSeries hS hw_inj hw_ninv)
  have hlhs : PowerSeries.map (Int.castRingHom ℚ)
      (((nielsenMatrixIntPoly w).map Polynomial.coeToPowerSeries.ringHom *ᵥ
        nielsenIntSeriesVec w) p) =
      ((nielsenMatrixPoly w).map Polynomial.coeToPowerSeries.ringHom *ᵥ
        nielsenSeriesVec w) p := by
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply,
      nielsenMatrixPoly_apply, nielsenMatrixIntPoly_apply, map_sub,
      apply_ite (Polynomial.coeToPowerSeries.ringHom (R := ℤ)),
      apply_ite (Polynomial.coeToPowerSeries.ringHom (R := ℚ)),
      apply_ite (PowerSeries.map (Int.castRingHom ℚ)), map_one, map_zero,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, map_pow, PowerSeries.map_X,
      ← nielsenSeriesVec_eq_map_int]
  have hrhs : PowerSeries.map (Int.castRingHom ℚ) ((nielsenRHSIntPoly w p : PowerSeries ℤ)) =
      (nielsenRHSPoly w p : PowerSeries ℚ) := by simp
  rw [← hlhs, ← hrhs, hp]

/-- Evaluation `B(0)` of the integer Nielsen matrix at `X = 0`. -/
noncomputable def nielsenMatrixIntZero {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (w : ι → FreeGroup α) : Matrix (ι × Bool) (ι × Bool) ℤ :=
  (nielsenMatrixIntPoly w).map (Polynomial.evalRingHom 0)

/-- Definitional formula for `nielsenMatrixIntZero`. -/
theorem nielsenMatrixIntZero_def {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (w : ι → FreeGroup α) :
    nielsenMatrixIntZero w = (nielsenMatrixIntPoly w).map (Polynomial.evalRingHom 0) := by rfl

/-- Entry formula for `nielsenMatrixIntZero`. -/
@[simp]
theorem nielsenMatrixIntZero_apply {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (w : ι → FreeGroup α) (p q : ι × Bool) :
    nielsenMatrixIntZero w p q = (if p = q then 1 else 0) - if q = (p.1, !p.2) then 0
      else if FreeGroup.norm (FreeGroup.signedElem w p) - nielsenCancel w q p = 0
        then 1 else 0 := by
  rw [nielsenMatrixIntZero_def, Matrix.map_apply, nielsenMatrixIntPoly_apply]
  change Polynomial.eval 0 _ = _
  simp only [Polynomial.eval_sub, apply_ite (Polynomial.eval (0 : ℤ)),
    Polynomial.eval_one, Polynomial.eval_zero, Polynomial.eval_pow, Polynomial.eval_X]
  congr 1; split_ifs with h1 h2 <;> [rfl; rw [h2, pow_zero]; rw [zero_pow h2]]

/-- Evaluation `B(0)` of the rational Nielsen matrix at `X = 0`. -/
noncomputable def nielsenMatrixZero {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (w : ι → FreeGroup α) : Matrix (ι × Bool) (ι × Bool) ℚ :=
  (nielsenMatrixPoly w).map (Polynomial.evalRingHom 0)

/-- Definitional formula for `nielsenMatrixZero`. -/
theorem nielsenMatrixZero_def {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (w : ι → FreeGroup α) :
    nielsenMatrixZero w = (nielsenMatrixPoly w).map (Polynomial.evalRingHom 0) := by rfl

/-- Entry formula for `nielsenMatrixZero`. -/
@[simp]
theorem nielsenMatrixZero_apply {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (w : ι → FreeGroup α) (p q : ι × Bool) :
    nielsenMatrixZero w p q = (if p = q then 1 else 0) - if q = (p.1, !p.2) then 0
      else if FreeGroup.norm (FreeGroup.signedElem w p) - nielsenCancel w q p = 0
        then 1 else 0 := by
  rw [nielsenMatrixZero_def, Matrix.map_apply, nielsenMatrixPoly_apply]
  change Polynomial.eval 0 _ = _
  simp only [Polynomial.eval_sub, apply_ite (Polynomial.eval (0 : ℚ)),
    Polynomial.eval_one, Polynomial.eval_zero, Polynomial.eval_pow, Polynomial.eval_X]
  congr 1; split_ifs with h1 h2 <;> [rfl; rw [h2, pow_zero]; rw [zero_pow h2]]

/-- Nilpotency of `1 - B(0)` over `ℤ`, proved via `nielsen_lcp_add_lt`. -/
theorem isNilpotent_one_sub_nielsenMatrixIntZero {α ι : Type*} [DecidableEq α] [Fintype ι]
    [DecidableEq ι] {w : ι → FreeGroup α} (hS : IsNielsenSystem (Set.range w))
    (hw_inj : Function.Injective w) (hw_ninv : ∀ i j, w i ≠ (w j)⁻¹) :
    IsNilpotent (1 - nielsenMatrixIntZero w) := by
  let N : Matrix (ι × Bool) (ι × Bool) ℤ := 1 - nielsenMatrixIntZero w
  let M : ℕ := Finset.univ.sup fun p : ι × Bool ↦ FreeGroup.norm (FreeGroup.signedElem w p)
  have hN_entry : ∀ p q : ι × Bool, N p q ≠ 0 →
      q ≠ (p.1, !p.2) ∧ FreeGroup.norm (FreeGroup.signedElem w p) = nielsenCancel w q p := by
    intro p q hne
    have hval : N p q = if q = (p.1, !p.2) then 0 else
        if FreeGroup.norm (FreeGroup.signedElem w p) - nielsenCancel w q p = 0 then 1 else 0 := by
      dsimp only [N]; rw [Matrix.sub_apply, Matrix.one_apply, nielsenMatrixIntZero_apply]; ring
    rw [hval] at hne
    rcases eq_or_ne q (p.1, !p.2) with h1 | h1
    · simp [h1] at hne
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1] at hne; split_ifs at hne with h2
      · exact ⟨h1, by have := nielsenCancel_le_right hS hw_inj hw_ninv h1; omega⟩
      · exact absurd rfl hne
  have hchain : ∀ (k : ℕ) (p q : ι × Bool), (N ^ (k + 1)) p q ≠ 0 →
      ∃ r : ι × Bool, r ≠ (p.1, !p.2) ∧
        FreeGroup.norm (FreeGroup.signedElem w p) = nielsenCancel w r p ∧
        FreeGroup.norm (FreeGroup.signedElem w p) + k ≤ M := by
    intro k; induction k with
    | zero =>
      intro p q hne; rw [pow_one] at hne; obtain ⟨hqp, heq⟩ := hN_entry p q hne
      exact ⟨q, hqp, heq, Finset.le_sup (f := fun s : ι × Bool ↦
        FreeGroup.norm (FreeGroup.signedElem w s)) (Finset.mem_univ p)⟩
    | succ k ih =>
      intro p q hne; rw [pow_succ', Matrix.mul_apply] at hne
      obtain ⟨s, -, hs_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨hsp, heq_ps⟩ := hN_entry p s (left_ne_zero_of_mul hs_ne)
      obtain ⟨r, hrs, heq_rs, hbound_s⟩ := ih s q (right_ne_zero_of_mul hs_ne)
      have hlt := norm_signedElem_lt_of_cancel_eq hS hw_inj hw_ninv hrs hsp heq_rs heq_ps
      exact ⟨s, hsp, heq_ps, by omega⟩
  refine ⟨M + 1, ?_⟩; ext p q; rw [Matrix.zero_apply]; by_contra hne
  obtain ⟨-, -, -, hbound⟩ := hchain M p q hne
  have hpos := symmSet_pos_norm ((isNielsenSystem_iff _).mp hS).1 (signedElem_mem_symmSet w p)
  exact absurd hbound (by omega)

/-- Nilpotency of `1 - B(0)` over `ℚ`, proved via `nielsen_lcp_add_lt`. -/
theorem isNilpotent_one_sub_nielsenMatrixZero {α ι : Type*} [DecidableEq α] [Fintype ι]
    [DecidableEq ι] {w : ι → FreeGroup α} (hS : IsNielsenSystem (Set.range w))
    (hw_inj : Function.Injective w) (hw_ninv : ∀ i j, w i ≠ (w j)⁻¹) :
    IsNilpotent (1 - nielsenMatrixZero w) := by
  have hmap : 1 - nielsenMatrixZero w = (1 - nielsenMatrixIntZero w).map (Int.castRingHom ℚ) := by
    ext p q; simp [Matrix.sub_apply, Matrix.one_apply]
  rw [hmap]
  exact (isNilpotent_one_sub_nielsenMatrixIntZero hS hw_inj hw_ninv).map
    (RingHom.mapMatrix (Int.castRingHom ℚ))

private lemma det_one_sub_of_isNilpotent {R κ : Type*} [CommRing R] [IsDomain R] [Fintype κ]
    [DecidableEq κ] {N : Matrix κ κ R} (hnil : IsNilpotent N) : (1 - N).det = 1 := by
  obtain ⟨m, hm⟩ := hnil
  let Y : Matrix κ κ (Polynomial R) := (Polynomial.X : Polynomial R) • N.map Polynomial.C
  have hY_pow : ∀ k : ℕ, Y ^ k = (Polynomial.X : Polynomial R) ^ k • (N ^ k).map Polynomial.C :=
    fun k ↦ by induction k with
      | zero => ext i j; simp [Matrix.one_apply]
      | succ k ih =>
        rw [pow_succ', ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ',
          ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
          RingHom.mapMatrix_apply, ← pow_succ']
  have hYm : Y ^ m = 0 := by rw [hY_pow m, hm]; ext i j; simp
  have hgeom : ∀ n, (1 - Y) * ∑ k ∈ Finset.range n, Y ^ k = 1 - Y ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']; abel
  have hunit : IsUnit (1 - Y).det := IsUnit.of_mul_eq_one (∑ k ∈ Finset.range m, Y ^ k).det
    (by rw [← Matrix.det_mul, hgeom m, hYm, sub_zero, Matrix.det_one])
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp hunit
  have hev0 : (Polynomial.evalRingHom (0 : R)) (1 - Y).det = 1 := by
    have h0 : (1 - Y).map (Polynomial.evalRingHom 0) = 1 := by
      ext i j; simp [Y, Matrix.one_apply, apply_ite (Polynomial.eval (0 : R))]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, h0, Matrix.det_one]
  have hr1 : r = 1 := by simpa [hev0] using congrArg (Polynomial.evalRingHom (0 : R)) hr
  have hmap1 : (1 - Y).map (Polynomial.evalRingHom 1) = 1 - N := by
    ext i j; simp [Y, Matrix.one_apply, apply_ite (Polynomial.eval (1 : R))]
  have hres := congrArg (Polynomial.evalRingHom (1 : R))
    (by rw [← hr, hr1, map_one] : (1 - Y).det = 1)
  rwa [RingHom.map_det, RingHom.mapMatrix_apply, hmap1, map_one] at hres

/-- Determinant `det B(0) = 1` over `ℤ`. -/
theorem det_nielsenMatrixIntZero_eq_one {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {w : ι → FreeGroup α} (hS : IsNielsenSystem (Set.range w)) (hw_inj : Function.Injective w)
    (hw_ninv : ∀ i j, w i ≠ (w j)⁻¹) : (nielsenMatrixIntZero w).det = 1 := by
  have h := det_one_sub_of_isNilpotent (isNilpotent_one_sub_nielsenMatrixIntZero hS hw_inj hw_ninv)
  rwa [sub_sub_cancel] at h

/-- Determinant `det B(0) = 1` over `ℚ`. -/
theorem det_nielsenMatrixZero_eq_one {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {w : ι → FreeGroup α} (hS : IsNielsenSystem (Set.range w)) (hw_inj : Function.Injective w)
    (hw_ninv : ∀ i j, w i ≠ (w j)⁻¹) : (nielsenMatrixZero w).det = 1 := by
  have h := det_one_sub_of_isNilpotent (isNilpotent_one_sub_nielsenMatrixZero hS hw_inj hw_ninv)
  rwa [sub_sub_cancel] at h

/-- Constant term `(det B(X)).coeff 0 = 1` in `ℤ[X]`. -/
theorem coeff_zero_det_nielsenMatrixIntPoly {α ι : Type*} [DecidableEq α] [Fintype ι]
    [DecidableEq ι] {w : ι → FreeGroup α} (hS : IsNielsenSystem (Set.range w))
    (hw_inj : Function.Injective w) (hw_ninv : ∀ i j, w i ≠ (w j)⁻¹) :
    (nielsenMatrixIntPoly w).det.coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  change (Polynomial.evalRingHom (0 : ℤ)) (nielsenMatrixIntPoly w).det = 1
  rw [RingHom.map_det, RingHom.mapMatrix_apply, ← nielsenMatrixIntZero_def]
  exact det_nielsenMatrixIntZero_eq_one hS hw_inj hw_ninv

/-- Nonvanishing of `det B(X)` in `ℚ[X]`. -/
theorem det_nielsenMatrixPoly_ne_zero {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {w : ι → FreeGroup α} (hS : IsNielsenSystem (Set.range w)) (hw_inj : Function.Injective w)
    (hw_ninv : ∀ i j, w i ≠ (w j)⁻¹) : (nielsenMatrixPoly w).det ≠ 0 := by
  intro h0
  have hev : (Polynomial.evalRingHom (0 : ℚ)) (nielsenMatrixPoly w).det = 0 := by rw [h0, map_zero]
  rw [RingHom.map_det, RingHom.mapMatrix_apply, ← nielsenMatrixZero_def,
    det_nielsenMatrixZero_eq_one hS hw_inj hw_ninv] at hev
  exact one_ne_zero hev

/-- Cramer's rule identity in `PowerSeries ℤ`. -/
theorem intCogrowthSeries_eq_nielsen_cramer {α ι : Type*} [DecidableEq α] [Fintype ι]
    [DecidableEq ι] {H : Subgroup (FreeGroup α)} {w : ι → FreeGroup α}
    (hS : IsNielsenSystem (Set.range w)) (hw_inj : Function.Injective w)
    (hw_ninv : ∀ i j, w i ≠ (w j)⁻¹) (hgen : Subgroup.closure (Set.range w) = H) :
    ((nielsenMatrixIntPoly w).det : PowerSeries ℤ) * intCogrowthSeries H =
      (((nielsenMatrixIntPoly w).det +
        ∑ p, ((nielsenMatrixIntPoly w).adjugate *ᵥ nielsenRHSIntPoly w) p : Polynomial ℤ) :
          PowerSeries ℤ) := by
  let ι_r : Polynomial ℤ →+* PowerSeries ℤ := Polynomial.coeToPowerSeries.ringHom
  let B := nielsenMatrixIntPoly w; let Z := nielsenRHSIntPoly w; let Y := nielsenIntSeriesVec w
  have hsys := congrArg ((B.map ι_r).adjugate *ᵥ ·)
    (nielsen_linear_system_intPowerSeries hS hw_inj hw_ninv)
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_adjugate] at hsys
  have hcomp : ∀ p : ι × Bool, ι_r B.det * Y p = ι_r ((B.adjugate *ᵥ Z) p) := fun p ↦ by
    have hp := congrFun hsys p; dsimp only [Y, Z, ι_r] at hp ⊢
    simpa only [Matrix.mulVec, dotProduct, map_sum, map_mul, RingHom.mapMatrix_apply,
      Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Polynomial.coeToPowerSeries.ringHom_apply] using hp
  rw [intCogrowthSeries_eq_one_add_sum_nielsen hS hw_inj hw_ninv hgen, mul_add, mul_one,
    Finset.mul_sum]
  change ι_r B.det + ∑ p, ι_r B.det * Y p = ι_r (B.det + ∑ p, (B.adjugate *ᵥ Z) p)
  simp_rw [hcomp, map_add, map_sum]

/-- Cramer's rule identity in `PowerSeries ℚ`. -/
theorem ratCogrowthSeries_eq_nielsen_cramer {α ι : Type*} [DecidableEq α] [Fintype ι]
    [DecidableEq ι] {H : Subgroup (FreeGroup α)} {w : ι → FreeGroup α}
    (hS : IsNielsenSystem (Set.range w)) (hw_inj : Function.Injective w)
    (hw_ninv : ∀ i j, w i ≠ (w j)⁻¹) (hgen : Subgroup.closure (Set.range w) = H) :
    ((nielsenMatrixPoly w).det : PowerSeries ℚ) * ratCogrowthSeries H =
      (((nielsenMatrixPoly w).det +
        ∑ p, ((nielsenMatrixPoly w).adjugate *ᵥ nielsenRHSPoly w) p : Polynomial ℚ) :
          PowerSeries ℚ) := by
  have hint := congrArg (PowerSeries.map (Int.castRingHom ℚ))
    (intCogrowthSeries_eq_nielsen_cramer hS hw_inj hw_ninv hgen)
  let g : Polynomial ℤ →+* Polynomial ℚ := Polynomial.mapRingHom (Int.castRingHom ℚ)
  have hcoe : ∀ P : Polynomial ℤ, PowerSeries.map (Int.castRingHom ℚ) (P : PowerSeries ℤ) =
      (g P : PowerSeries ℚ) := fun P ↦ by ext n; simp [g]
  have hdet : g (nielsenMatrixIntPoly w).det = (nielsenMatrixPoly w).det := by
    rw [nielsenMatrixPoly_def, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have hadj : ∀ p, g (((nielsenMatrixIntPoly w).adjugate *ᵥ nielsenRHSIntPoly w) p) =
      ((nielsenMatrixPoly w).adjugate *ᵥ nielsenRHSPoly w) p := fun p ↦ by
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, nielsenMatrixPoly_def,
      nielsenRHSPoly_def, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]; rfl
  rw [map_mul, hcoe, hcoe, map_intCast_intCogrowthSeries, map_add, map_sum, hdet] at hint
  simpa only [hadj] using hint

/-- Explicit `RatFunc ℚ` matrix-inverse formula and `PowerSeries ℚ` rationality identity. -/
theorem ratFunc_nielsen_cramer {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {H : Subgroup (FreeGroup α)} {w : ι → FreeGroup α} (hS : IsNielsenSystem (Set.range w))
    (hw_inj : Function.Injective w) (hw_ninv : ∀ i j, w i ≠ (w j)⁻¹)
    (hgen : Subgroup.closure (Set.range w) = H) :
    (nielsenMatrixPoly w).det ≠ 0 ∧
      (1 : RatFunc ℚ) + ∑ p,
          (((nielsenMatrixPoly w).map (algebraMap (Polynomial ℚ) (RatFunc ℚ)))⁻¹ *ᵥ
            fun q ↦ algebraMap (Polynomial ℚ) (RatFunc ℚ) (nielsenRHSPoly w q)) p =
        algebraMap (Polynomial ℚ) (RatFunc ℚ)
          ((nielsenMatrixPoly w).det +
            ∑ p, ((nielsenMatrixPoly w).adjugate *ᵥ nielsenRHSPoly w) p) /
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (nielsenMatrixPoly w).det ∧
      ((nielsenMatrixPoly w).det : PowerSeries ℚ) * ratCogrowthSeries H =
        (((nielsenMatrixPoly w).det +
          ∑ p, ((nielsenMatrixPoly w).adjugate *ᵥ nielsenRHSPoly w) p : Polynomial ℚ) :
            PowerSeries ℚ) := by
  have hne0 := det_nielsenMatrixPoly_ne_zero hS hw_inj hw_ninv
  refine ⟨hne0, ?_, ratCogrowthSeries_eq_nielsen_cramer hS hw_inj hw_ninv hgen⟩
  let f : Polynomial ℚ →+* RatFunc ℚ := algebraMap (Polynomial ℚ) (RatFunc ℚ)
  change (1 : RatFunc ℚ) + ∑ p, (((nielsenMatrixPoly w).map f)⁻¹ *ᵥ
      fun q ↦ f (nielsenRHSPoly w q)) p =
    f ((nielsenMatrixPoly w).det +
        ∑ p, ((nielsenMatrixPoly w).adjugate *ᵥ nielsenRHSPoly w) p) /
      f (nielsenMatrixPoly w).det
  have hf_ne0 : f (nielsenMatrixPoly w).det ≠ 0 := fun h ↦
    hne0 (RatFunc.algebraMap_injective ℚ (h.trans (map_zero f).symm))
  have hunit : IsUnit ((nielsenMatrixPoly w).map f).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact Ne.isUnit hf_ne0
  rw [Matrix.nonsing_inv_apply _ hunit, Units.val_inv_eq_inv_val, IsUnit.unit_spec,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_adjugate, Matrix.smul_mulVec]
  simp_rw [Pi.smul_apply, smul_eq_mul]
  have hvec : ∀ p, (f.mapMatrix (nielsenMatrixPoly w).adjugate *ᵥ
      fun q ↦ f (nielsenRHSPoly w q)) p =
      f (((nielsenMatrixPoly w).adjugate *ᵥ nielsenRHSPoly w) p) := fun p ↦ by
    simp only [RingHom.mapMatrix_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      map_sum, map_mul]
  simp_rw [hvec, ← Finset.mul_sum, ← map_sum, ← div_eq_inv_mul, map_add]
  rw [add_div, div_self hf_ne0]

private lemma exists_fg_nielsenBasis {α : Type u} [DecidableEq α]
    (H : Subgroup (FreeGroup α)) (hfg : H.FG) :
    ∃ (ι : Type u) (_ : Fintype ι) (_ : DecidableEq ι) (w : ι → FreeGroup α),
      IsNielsenSystem (Set.range w) ∧ Function.Injective w ∧ (∀ i j, w i ≠ (w j)⁻¹) ∧
      Subgroup.closure (Set.range w) = H := by
  classical
  have _ := subgroupGraph_finite_dart_of_fg hfg
  obtain ⟨T_core, O_core, _, _, _, hO_core, _, _, hS, _, hgen⟩ := exists_nielsenBasis_of_subgroup H
  let ι : Type u := ↥(O_core \ T_core.darts); have _ := Fintype.ofFinite ι
  exact ⟨ι, inferInstance, inferInstance,
    fun e ↦ H.subgroupGraph.treeLoopWord T_core H.subgroupGraph.base e.1, hS,
    treeLoopWord_injective_of_isFolded H.subgroupGraph H.subgroupGraph_isFolded
      T_core H.subgroupGraph.base hO_core,
    treeLoopWord_ne_inv_of_isFolded H.subgroupGraph H.subgroupGraph_isFolded
      T_core H.subgroupGraph.base hO_core, hgen⟩

/-- **Corollary (`cor_statement 3.2`)**: For every finitely generated subgroup `H ≤ FreeGroup α`,
`intCogrowthSeries H` is rational (`(Q : PowerSeries ℤ) * intCogrowthSeries H = (P : PowerSeries ℤ)`
with `Q.coeff 0 = 1`, hence `Q ≠ 0`). -/
theorem cor_statement_3_2 {α : Type*} (H : Subgroup (FreeGroup α)) (hfg : H.FG) :
    ∃ P Q : Polynomial ℤ, Q.coeff 0 = 1 ∧
      (Q : PowerSeries ℤ) * intCogrowthSeries H = (P : PowerSeries ℤ) := by
  classical
  obtain ⟨ι, _, _, w, hS, hw_inj, hw_ninv, hgen⟩ := exists_fg_nielsenBasis H hfg
  exact ⟨(nielsenMatrixIntPoly w).det +
      ∑ p, ((nielsenMatrixIntPoly w).adjugate *ᵥ nielsenRHSIntPoly w) p,
    (nielsenMatrixIntPoly w).det, coeff_zero_det_nielsenMatrixIntPoly hS hw_inj hw_ninv,
    intCogrowthSeries_eq_nielsen_cramer hS hw_inj hw_ninv hgen⟩

/-- Rational-function form of `cor_statement_3_2` exhibiting a finite Nielsen basis `w` for `H`
whose matrix `nielsenMatrixPoly w` solves `ratCogrowthSeries H`. -/
theorem cor_statement_3_2_ratFunc {α : Type u} [DecidableEq α]
    (H : Subgroup (FreeGroup α)) (hfg : H.FG) :
    ∃ (ι : Type u) (_ : Fintype ι) (_ : DecidableEq ι) (w : ι → FreeGroup α),
      IsNielsenSystem (Set.range w) ∧ Function.Injective w ∧ (∀ i j, w i ≠ (w j)⁻¹) ∧
      Subgroup.closure (Set.range w) = H ∧ (nielsenMatrixPoly w).det ≠ 0 ∧
      ((nielsenMatrixPoly w).det : PowerSeries ℚ) * ratCogrowthSeries H =
        (((nielsenMatrixPoly w).det +
          ∑ p, ((nielsenMatrixPoly w).adjugate *ᵥ nielsenRHSPoly w) p : Polynomial ℚ) :
            PowerSeries ℚ) := by
  obtain ⟨ι, _, _, w, hS, hw_inj, hw_ninv, hgen⟩ := exists_fg_nielsenBasis H hfg
  exact ⟨ι, inferInstance, inferInstance, w, hS, hw_inj, hw_ninv, hgen,
    det_nielsenMatrixPoly_ne_zero hS hw_inj hw_ninv,
    ratCogrowthSeries_eq_nielsen_cramer hS hw_inj hw_ninv hgen⟩

/-- **Formalization Note #6** (§6.1, L783): For the standard Nielsen basis `w = FreeGroup.of` of
`F₂`, `det B(z)` has a root `z = 1 / 3` strictly inside the open unit disk `|z| < 1`. -/
theorem erratum_det_B_zero_in_unit_disk :
    let w : Fin 2 → FreeGroup (Fin 2) := FreeGroup.of
    IsNielsenSystem (Set.range w) ∧ |(1 / 3 : ℝ)| < 1 ∧
      ((nielsenMatrixPoly w).map fun f ↦ ((Polynomial.eval (1 / 3 : ℚ) f : ℚ) : ℝ)).det = 0 := by
  let w : Fin 2 → FreeGroup (Fin 2) := FreeGroup.of
  have hrange : Set.range w = {FreeGroup.of (0 : Fin 2), FreeGroup.of 1} := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> [exact Or.inl hi.symm; exact Or.inr hi.symm],
      fun h ↦ by rcases h with rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]⟩
  refine ⟨hrange ▸ erratum_nielsen2_counterexample.1, by norm_num, ?_⟩
  let M : Matrix (Fin 2 × Bool) (Fin 2 × Bool) ℝ :=
    (nielsenMatrixPoly w).map fun f ↦ ((Polynomial.eval (1 / 3 : ℚ) f : ℚ) : ℝ)
  have hcancel0 : ∀ p q : Fin 2 × Bool, q ≠ (p.1, !p.2) → nielsenCancel w q p = 0 := by
    intro p q hqp; rw [nielsenCancel_def, cancelCount_eq_two_mul_lcp, FreeGroup.signedElem_inv]
    have hlt := (FreeGroup.hasCentralTreeProperty_of (α := Fin 2)).two_mul_lcp_lt
      (p := (q.1, !q.2)) (q := p) fun h ↦ hqp (by cases q; cases p; simp_all)
    simp only [FreeGroup.toWord_of, List.length_singleton, min_self] at hlt; dsimp only [w]; omega
  have hM_mulVec : M *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
    ext p; rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hrow : ∀ q : Fin 2 × Bool, M p q * 1 =
        (if p = q then (1 : ℝ) else 0) - if q = (p.1, !p.2) then 0 else (1 / 3 : ℝ) := fun q ↦ by
      dsimp only [M]; rw [mul_one, Matrix.map_apply, nielsenMatrixPoly_apply]
      by_cases hqp : q = (p.1, !p.2)
      · subst hqp; simp only [ite_true, sub_zero]; split_ifs <;> simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hqp), FreeGroup.norm_signedElem,
          FreeGroup.norm_of, hcancel0 p q hqp, Nat.sub_zero, pow_one, Polynomial.eval_sub,
          Polynomial.eval_X, Rat.cast_sub]
        split_ifs <;> norm_num
    simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (p.1, !p.2))]; simp only [ite_true, add_zero]
    rw [Finset.sum_congr rfl fun q hq ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hq),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; norm_num
  exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hM_mulVec (i := (0, true))
    (mem_nonZeroDivisors_iff_ne_zero.mpr one_ne_zero)

end NielsenLinearSystem

end Papers.arxiv_2106_11552
