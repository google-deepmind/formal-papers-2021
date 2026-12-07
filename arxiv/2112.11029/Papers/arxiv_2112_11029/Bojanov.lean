module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bálint Farkas, Béla Nagy, Szilárd Gy.
   Révész, "A homeomorphism theorem for sums of translates", arXiv:2112.11029,
   https://arxiv.org/abs/2112.11029. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11029.BojanovGeneral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Generalized Weighted Bojanov Theorem and Classical Bojanov Theorem

This module formalizes Theorems 10.1 (`thm:bojanov`) and 10.2 (`thm:BojanovGeneral`) from
Section 10 (*Preview of further applications*, `sec:preview`) of Bálint Farkas, Béla Nagy, and
Szilárd Gy. Révész, *A homeomorphism theorem for sums of translates* (`arXiv:2112.11029v3`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Field-function bridge on `[0, 1]`: `isFieldFunction_and_usc_logWeightField`,
  `maxOverInterval_logWeightField_eq`, `continuousOn_maxOverInterval`.
* Theorem 10.2 (`thm:BojanovGeneral`): `bojanov_weighted_supNorm_unit`, `bojanov_weighted_supNorm`,
  `bojanov_weighted_supNorm_unique`, `bojanov_logConcave_equiosc_interlaces`,
  `bojanov_weighted_supNorm_logConcave`.
* Theorem 10.1 (`thm:bojanov`): `monicPowerPoly`, `abs_monicPowerPoly_eq_genPolyProd`,
  `continuous_monicPowerPoly`, `monicPowerPoly_equiosc_alternation`, `bojanov_monomial_supNorm`.

## Source correspondence

* `homeo-arxiv-revision-final.tex`, `sec:preview`
  (`thm:bojanov`, `thm:BojanovGeneral`, `eq:osc`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_11029

open Set Filter Topology

/-! ### Field bridge and continuity of `maxOverInterval` on `[0, 1]` -/

/-- A non-negative upper semicontinuous weight `w` on `[0, 1]` supported on more than `n`
weighted points induces an upper semicontinuous `n`-field function `logWeightField w`. -/
theorem isFieldFunction_and_usc_logWeightField {n : ℕ} {w : ℝ → ℝ}
    (hw_nonneg : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w u)
    (hw_usc : UpperSemicontinuousOn w (Set.Icc 0 1))
    (hw_supp : Set.Infinite {u ∈ Set.Ioo (0 : ℝ) 1 | w u ≠ 0} ∨
      ∃ hfin : {u ∈ Set.Ioo (0 : ℝ) 1 | w u ≠ 0}.Finite,
        (n : ℝ) < (hfin.toFinset.card : ℝ) +
          (if w 0 ≠ 0 then (1 / 2 : ℝ) else 0) + (if w 1 ≠ 0 then (1 / 2 : ℝ) else 0)) :
    IsFieldFunction n (logWeightField w) ∧
      UpperSemicontinuousOn (logWeightField w) (Set.Icc 0 1) := by
  classical
  obtain ⟨u_w, _, _, hw_max⟩ := exists_isMaxOn_supNormOn_of_usc zero_le_one hw_usc
  have hbdd : ∃ M : ℝ, ∀ u ∈ Set.Icc (0 : ℝ) 1, logWeightField w u ≤ (M : EReal) :=
    ⟨Real.log (max (w u_w) 1), fun u hu ↦ by
      rw [logWeightField_apply]; split_ifs with hw0; · exact bot_le
      exact EReal.coe_le_coe_iff.mpr (Real.log_le_log
        (lt_of_le_of_ne (hw_nonneg u hu) (Ne.symm hw0))
        ((le_supNormOn_of_usc hw_usc hu).trans_eq hw_max |>.trans (le_max_left _ _)))⟩
  have hfield : IsFieldFunction n (logWeightField w) := by
    rw [isFieldFunction_iff_weighted]; refine ⟨hbdd, ?_⟩
    have hset : {u ∈ Set.Ioo (0 : ℝ) 1 | logWeightField w u ≠ ⊥} =
        {u ∈ Set.Ioo (0 : ℝ) 1 | w u ≠ 0} := by ext u; simp
    rcases hw_supp with hinf | ⟨hfin, hlt⟩; · exact Or.inl (hset ▸ hinf)
    have hfin' : {u ∈ Set.Ioo (0 : ℝ) 1 | logWeightField w u ≠ ⊥}.Finite := hset ▸ hfin
    refine Or.inr ⟨hfin', ?_⟩
    have hcard : hfin'.toFinset.card = hfin.toFinset.card := congrArg Finset.card (by ext; simp)
    simpa [Set.indicator, hcard] using hlt
  have husc : UpperSemicontinuousOn (logWeightField w) (Set.Icc 0 1) := by
    rw [upperSemicontinuousOn_iff]; intro u hu b hb
    by_cases hb_top : b = ⊤
    · subst hb_top; filter_upwards [self_mem_nhdsWithin] with v _
      rw [logWeightField_apply]; split_ifs <;> simp [EReal.coe_lt_top]
    · set β : ℝ := b.toReal; have hb_nb : b ≠ ⊥ := ne_of_gt (bot_le.trans_lt hb)
      have hβ : (β : EReal) = b := EReal.coe_toReal hb_top hb_nb
      have hwu : w u < Real.exp β := by
        rw [logWeightField_apply] at hb; split_ifs at hb with hw0
        · rw [hw0]; exact Real.exp_pos β
        · rw [← hβ, EReal.coe_lt_coe_iff] at hb
          exact (Real.log_lt_iff_lt_exp (lt_of_le_of_ne (hw_nonneg u hu) (Ne.symm hw0))).mp hb
      filter_upwards [hw_usc u hu (Real.exp β) hwu, self_mem_nhdsWithin] with v hv hv01
      rw [logWeightField_apply]; split_ifs with hv0; · exact bot_lt_iff_ne_bot.mpr hb_nb
      · rw [← hβ, EReal.coe_lt_coe_iff]
        exact (Real.log_lt_iff_lt_exp (lt_of_le_of_ne (hw_nonneg v hv01) (Ne.symm hv0))).mpr hv
  exact ⟨hfield, husc⟩

/-- On `[0, 1]`, `maxOverInterval K_vec (logWeightField w) y` is finite and equals
`Real.log (supNormOn (fun u ↦ w u * genPolyProd ν y u) 0 1)` coerced to `EReal`. -/
theorem maxOverInterval_logWeightField_eq {n : ℕ} {ν : Fin n → ℝ} (hν : ∀ i, 0 < ν i)
    {w : ℝ → ℝ} (hw_nonneg : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w u)
    (hw_usc : UpperSemicontinuousOn w (Set.Icc 0 1))
    (hw_supp : Set.Infinite {u ∈ Set.Ioo (0 : ℝ) 1 | w u ≠ 0} ∨
      ∃ hfin : {u ∈ Set.Ioo (0 : ℝ) 1 | w u ≠ 0}.Finite,
        (n : ℝ) < (hfin.toFinset.card : ℝ) +
          (if w 0 ≠ 0 then (1 / 2 : ℝ) else 0) + (if w 1 ≠ 0 then (1 / 2 : ℝ) else 0))
    {y : Fin n → ℝ} (hy : y ∈ closedSimplex n) :
    let K_vec : Fin n → ℝ → ℝ := fun i s ↦ ν i * Real.log |s|
    maxOverInterval K_vec (logWeightField w) y ≠ ⊥ ∧
      maxOverInterval K_vec (logWeightField w) y ≠ ⊤ ∧
      maxOverInterval K_vec (logWeightField w) y =
        ((Real.log (supNormOn (fun u ↦ w u * genPolyProd ν y u) 0 1) : ℝ) : EReal) ∧
      supNormOn (fun u ↦ w u * genPolyProd ν y u) 0 1 =
        Real.exp (maxOverInterval K_vec (logWeightField w) y).toReal := by
  intro K_vec; set M : ℝ := supNormOn (fun u ↦ w u * genPolyProd ν y u) 0 1
  have hM_pos : 0 < M := supNormOn_mul_genPolyProd_pos hν zero_lt_one hw_nonneg hw_usc hw_supp y
  have husc := upperSemicontinuousOn_mul_nonneg_continuous hw_usc hw_nonneg
    (continuous_genPolyProd hν y) (genPolyProd_nonneg ν y)
  obtain ⟨u₀, hu₀, _, hu₀_eq⟩ := exists_isMaxOn_supNormOn_of_usc zero_le_one husc
  have hmax_eq : maxOverInterval K_vec (logWeightField w) y = ((Real.log M : ℝ) : EReal) := by
    rw [maxOverInterval_apply]; refine le_antisymm (sSup_le ?_) ?_
    · rintro _ ⟨u, hu, rfl⟩; have hs := sumTranslates_logWeightField_eq hν hw_nonneg hy hu
      rcases eq_or_lt_of_le (mul_nonneg (hw_nonneg u hu) (genPolyProd_nonneg ν y u)) with h0 | hp
      · rw [hs.1.mpr h0.symm]; exact bot_le
      · rw [hs.2 hp]; exact EReal.coe_le_coe_iff.mpr
          (Real.log_le_log hp (le_supNormOn_of_usc husc hu))
    · have hsu := (sumTranslates_logWeightField_eq hν hw_nonneg hy hu₀).2 (hu₀_eq ▸ hM_pos)
      rw [← hu₀_eq] at hsu; exact hsu ▸ le_sSup ⟨u₀, hu₀, rfl⟩
  exact ⟨hmax_eq ▸ EReal.coe_ne_bot _, hmax_eq ▸ EReal.coe_ne_top _,
    hmax_eq, by rw [hmax_eq, EReal.toReal_coe, Real.exp_log hM_pos]⟩

/-- Continuity of `y ↦ maxOverInterval K J y` on `closedSimplex n`. -/
theorem continuousOn_maxOverInterval {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J) :
    ContinuousOn (fun y ↦ maxOverInterval K J y) (closedSimplex n) := by
  have hsup : ∀ s : Finset (Fin (n + 1)),
      ContinuousOn (fun y ↦ s.sup (intervalMaxEReal K J y)) (closedSimplex n) :=
    Finset.cons_induction (by simp only [Finset.sup_empty]; exact continuousOn_const)
      fun a s _ ih ↦ by
        simp only [Finset.sup_cons]; exact (continuousOn_intervalMaxEReal hK hJ a).sup ih
  refine (hsup Finset.univ).congr fun y hy ↦ ?_
  rw [maxOverInterval_eq_sup_intervalMaxEReal K J hy]
  exact ((Finset.sup_eq_iSup Finset.univ (intervalMaxEReal K J y)).trans
    (by simp only [Finset.mem_univ, iSup_pos])).symm

/-! ### Theorem 10.2 (`thm:BojanovGeneral`) on `[0, 1]` and `[a, b]` -/

/-- Weighted generalized polynomial minimax and interlacing characterization on `[0, 1]`. -/
theorem bojanov_weighted_supNorm_unit {n : ℕ} (hn : 0 < n) {ν : Fin n → ℝ} (hν : ∀ i, 0 < ν i)
    {w : ℝ → ℝ} (hw_nonneg : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w u)
    (hw_usc : UpperSemicontinuousOn w (Set.Icc 0 1))
    (hw_supp : Set.Infinite {u ∈ Set.Ioo (0 : ℝ) 1 | w u ≠ 0} ∨
      ∃ hfin : {u ∈ Set.Ioo (0 : ℝ) 1 | w u ≠ 0}.Finite,
        (n : ℝ) < (hfin.toFinset.card : ℝ) +
          (if w 0 ≠ 0 then (1 / 2 : ℝ) else 0) + (if w 1 ≠ 0 then (1 / 2 : ℝ) else 0)) :
    ∃ xstar : Fin n → ℝ, xstar ∈ openSimplex n ∧
      (∀ y : Fin n → ℝ, y ∈ closedSimplex n →
        supNormOn (fun u ↦ w u * genPolyProd ν xstar u) 0 1 ≤
          supNormOn (fun u ↦ w u * genPolyProd ν y u) 0 1) ∧
      (∀ y : Fin n → ℝ, y ∈ closedSimplex n → y ≠ xstar →
        supNormOn (fun u ↦ w u * genPolyProd ν xstar u) 0 1 <
          supNormOn (fun u ↦ w u * genPolyProd ν y u) 0 1) ∧
      (∃ t : Fin (n + 1) → ℝ, 0 ≤ t 0 ∧ t (Fin.last n) ≤ 1 ∧ StrictMono t ∧
        (∀ k : Fin n, t k.castSucc < xstar k ∧ xstar k < t k.succ) ∧
        ∀ j : Fin (n + 1), w (t j) * genPolyProd ν xstar (t j) =
          supNormOn (fun u ↦ w u * genPolyProd ν xstar u) 0 1) ∧
      (∀ y : Fin n → ℝ, y ∈ closedSimplex n →
        (∃ t : Fin (n + 1) → ℝ, 0 ≤ t 0 ∧ t (Fin.last n) ≤ 1 ∧ StrictMono t ∧
          (∀ k : Fin n, t k.castSucc < y k ∧ y k < t k.succ) ∧
          ∀ j : Fin (n + 1), w (t j) * genPolyProd ν y (t j) =
            supNormOn (fun u ↦ w u * genPolyProd ν y u) 0 1) → y = xstar) := by
  let K : ℝ → ℝ := fun s ↦ Real.log |s|; let K_vec : Fin n → ℝ → ℝ := fun i s ↦ ν i * K s
  let J : ℝ → EReal := logWeightField w
  obtain ⟨hKs, hKsc, hKm⟩ := isSingular_strictConcave_strictMono_logAbs
  have hKv_sing : ∀ i, IsSingularKernel (K_vec i) :=
    fun i ↦ (isSingular_strictMono_mul_logAbs (hν i)).1
  have hKv_sm : ∀ i, IsStrictMonotoneKernel (K_vec i) :=
    fun i ↦ (isSingular_strictMono_mul_logAbs (hν i)).2
  obtain ⟨hJ, hJ_usc⟩ := isFieldFunction_and_usc_logWeightField hw_nonneg hw_usc hw_supp
  let e := diffFunHomeomorphOfStrictMono hKv_sing hKv_sm hJ
  let xstar : Fin n → ℝ := (e.symm 0).1
  have hxstar_reg : xstar ∈ regularitySet K_vec J := (e.symm 0).2
  have hxstar_os : xstar ∈ openSimplex n := (mem_regularitySet_iff.mp hxstar_reg).1
  have hxstar_cs : xstar ∈ closedSimplex n := openSimplex_subset_closedSimplex n hxstar_os
  have himax_eq : ∀ j : Fin (n + 1),
      intervalMax K_vec J xstar j = intervalMax K_vec J xstar 0 := Fin.induction rfl fun i ih ↦ by
    have h1 := congrFun ((diffFunHomeomorphOfStrictMono_apply hKv_sing hKv_sm hJ
      (e.symm 0)).symm.trans (e.apply_symm_apply 0)) i
    rw [diffFun_apply, Pi.zero_apply] at h1; linarith
  have himax_ereal_eq : ∀ j : Fin (n + 1),
      intervalMaxEReal K_vec J xstar j = maxOverInterval K_vec J xstar := fun j ↦ by
    have hall : ∀ r : Fin (n + 1),
        intervalMaxEReal K_vec J xstar r = (intervalMax K_vec J xstar 0 : EReal) := fun r ↦ by
      rw [← himax_eq r]
      exact (coe_intervalMax ((mem_regularitySet_iff.mp hxstar_reg).2 r)
        (intervalMaxEReal_ne_top (fun i ↦ (hKv_sing i).isKernelFunction) hJ hxstar_cs r)).symm
    rw [maxOverInterval_eq_sup_intervalMaxEReal K_vec J hxstar_cs, hall j]
    simp_rw [hall]; exact ciSup_const.symm
  have hmin_reg : ∀ {y : Fin n → ℝ}, y ∈ regularitySet K_vec J →
      supNormOn (fun u ↦ w u * genPolyProd ν y u) 0 1 ≤
        supNormOn (fun u ↦ w u * genPolyProd ν xstar u) 0 1 → y = xstar := fun {y} hy hle ↦ by
    have hy_cs := openSimplex_subset_closedSimplex n (mem_regularitySet_iff.mp hy).1
    have hy_eq := maxOverInterval_logWeightField_eq hν hw_nonneg hw_usc hw_supp hy_cs
    have hx_eq := maxOverInterval_logWeightField_eq hν hw_nonneg hw_usc hw_supp hxstar_cs
    refine intertwining_theorem hKs hKsc hKm hJ hJ_usc hν hy hxstar_reg fun j ↦ ?_
    have hmy : intervalMaxEReal K_vec J y j ≤ maxOverInterval K_vec J y := by
      rw [maxOverInterval_eq_sup_intervalMaxEReal K_vec J hy_cs]; exact le_ciSup (by simp) j
    have hy_le := EReal.toReal_le_toReal hmy ((mem_regularitySet_iff.mp hy).2 j) hy_eq.2.1
    rw [hy_eq.2.2.1, EReal.toReal_coe] at hy_le
    have hx_he := himax_ereal_eq j
    dsimp only [K_vec, J] at hx_he hy_le ⊢
    rw [intervalMax_apply, intervalMax_apply, hx_he, hx_eq.2.2.1, EReal.toReal_coe]
    linarith [hy_le, Real.log_le_log
      (supNormOn_mul_genPolyProd_pos hν zero_lt_one hw_nonneg hw_usc hw_supp y) hle]
  have hcont : ContinuousOn (fun y ↦ (maxOverInterval K_vec J y).toReal) (closedSimplex n) :=
    EReal.continuousOn_toReal.comp (continuousOn_maxOverInterval hKv_sing hJ) fun y hy ↦ by
      have h := maxOverInterval_logWeightField_eq hν hw_nonneg hw_usc hw_supp hy
      simpa only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        using And.intro h.1 h.2.1
  obtain ⟨x_min, hx_min_cs, hx_min⟩ := (isCompact_closedSimplex n).exists_isMinOn
    ((openSimplex_nonempty n).mono (openSimplex_subset_closedSimplex n)) hcont
  have hx_min_opt : ∀ y ∈ closedSimplex n,
      supNormOn (fun u ↦ w u * genPolyProd ν x_min u) 0 1 ≤
        supNormOn (fun u ↦ w u * genPolyProd ν y u) 0 1 := fun y hy ↦ by
    rw [(maxOverInterval_logWeightField_eq hν hw_nonneg hw_usc hw_supp hx_min_cs).2.2.2,
      (maxOverInterval_logWeightField_eq hν hw_nonneg hw_usc hw_supp hy).2.2.2]
    exact Real.exp_le_exp.mpr (hx_min hy)
  have hxstar_opt : ∀ y ∈ closedSimplex n,
      supNormOn (fun u ↦ w u * genPolyProd ν xstar u) 0 1 ≤
        supNormOn (fun u ↦ w u * genPolyProd ν y u) 0 1 := by
    have hx_min_reg : x_min ∈ regularitySet K_vec J := by_contra fun hnot ↦ by
      obtain ⟨x', hx'_cs, hlt⟩ := exists_smaller_supNormOn_of_notMem_regularitySet hn hν
        hw_nonneg hw_usc hw_supp hx_min_cs hnot
      exact hlt.not_ge (hx_min_opt x' hx'_cs)
    exact (hmin_reg hx_min_reg (hx_min_opt xstar hxstar_cs)) ▸ hx_min_opt
  have hxstar_strict : ∀ y ∈ closedSimplex n, y ≠ xstar →
      supNormOn (fun u ↦ w u * genPolyProd ν xstar u) 0 1 <
        supNormOn (fun u ↦ w u * genPolyProd ν y u) 0 1 := fun y hy_cs hy_ne ↦ by
    by_contra hle; push Not at hle
    refine hy_ne (hmin_reg (by_contra fun hnot ↦ ?_) hle)
    obtain ⟨x', hx'_cs, hlt⟩ := exists_smaller_supNormOn_of_notMem_regularitySet hn hν
      hw_nonneg hw_usc hw_supp hy_cs hnot
    exact (hlt.trans_le hle).not_ge (hxstar_opt x' hx'_cs)
  have heq_osc : ∃ t : Fin (n + 1) → ℝ, 0 ≤ t 0 ∧ t (Fin.last n) ≤ 1 ∧ StrictMono t ∧
      (∀ k : Fin n, t k.castSucc < xstar k ∧ xstar k < t k.succ) ∧
      ∀ j : Fin (n + 1), w (t j) * genPolyProd ν xstar (t j) =
        supNormOn (fun u ↦ w u * genPolyProd ν xstar u) 0 1 := by
    choose t ht using fun j : Fin (n + 1) ↦
      zLimitSet_nonempty hKv_sing hJ hxstar_cs ((mem_regularitySet_iff.mp hxstar_reg).2 j)
    have ht_rel : ∀ j : Fin (n + 1), t j ∈ relIntIcc (nodeInterval xstar j) := fun j ↦ by
      obtain ⟨_, hδ, _, _, _, _, hspec⟩ := zqWindow_spec hKv_sing hJ hxstar_cs
        ((mem_regularitySet_iff.mp hxstar_reg).2 j)
      exact (hspec xstar hxstar_cs (by simp [hδ.le])).1 (zLimitSet_subset_zqWindow _ _ _ _ (ht j))
    have ht_inter : ∀ k : Fin n, t k.castSucc < xstar k ∧ xstar k < t k.succ := fun k ↦ by
      have hk1 := ht_rel k.castSucc; have hk2 := ht_rel k.succ
      rw [relIntIcc_nodeInterval_eq hxstar_os k.castSucc, Set.mem_ofPred_eq] at hk1
      rw [relIntIcc_nodeInterval_eq hxstar_os k.succ, Set.mem_ofPred_eq] at hk2
      have hs1 := extNode_succ_castSucc xstar k
      have hs2 : extNode xstar k.succ.castSucc = xstar k :=
        (congrArg (extNode xstar) (Fin.ext rfl : k.succ.castSucc = k.castSucc.succ)).trans hs1
      exact ⟨hs1 ▸ hk1.2.2 (hs1 ▸ ((mem_openSimplex_iff.mp hxstar_os).1 k).2),
        hs2 ▸ hk2.2.1 (hs2 ▸ ((mem_openSimplex_iff.mp hxstar_os).1 k).1)⟩
    have ht01 : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
      nodeInterval_subset_Icc hxstar_cs j (relIntIcc_subset _ (ht_rel j))
    refine ⟨t, (ht01 0).1, (ht01 (Fin.last n)).2,
      Fin.strictMono_iff_lt_succ.mpr fun k ↦ (ht_inter k).1.trans (ht_inter k).2,
      ht_inter, fun j ↦ ?_⟩
    have hsum := sumTranslates_eq_intervalMaxEReal_of_mem_zLimitSet hKv_sing hJ hJ_usc hxstar_cs
      ((mem_regularitySet_iff.mp hxstar_reg).2 j) (ht j)
    have hM := maxOverInterval_logWeightField_eq hν hw_nonneg hw_usc hw_supp hxstar_cs
    have hMp := supNormOn_mul_genPolyProd_pos hν zero_lt_one hw_nonneg hw_usc hw_supp xstar
    have hvp : 0 < w (t j) * genPolyProd ν xstar (t j) :=
      lt_of_le_of_ne (mul_nonneg (hw_nonneg _ (ht01 j)) (genPolyProd_nonneg ν xstar (t j)))
        fun h0 ↦ EReal.coe_ne_bot _ (by
          have hb := (sumTranslates_logWeightField_eq hν hw_nonneg hxstar_cs (ht01 j)).1.mpr h0.symm
          rwa [hsum, himax_ereal_eq j, hM.2.2.1] at hb)
    rw [(sumTranslates_logWeightField_eq hν hw_nonneg hxstar_cs (ht01 j)).2 hvp,
      himax_ereal_eq j, hM.2.2.1, EReal.coe_eq_coe_iff] at hsum
    exact Real.log_injOn_pos hvp hMp hsum
  have heq_uniq : ∀ y : Fin n → ℝ, y ∈ closedSimplex n →
      (∃ t : Fin (n + 1) → ℝ, 0 ≤ t 0 ∧ t (Fin.last n) ≤ 1 ∧ StrictMono t ∧
        (∀ k : Fin n, t k.castSucc < y k ∧ y k < t k.succ) ∧
        ∀ j : Fin (n + 1), w (t j) * genPolyProd ν y (t j) =
          supNormOn (fun u ↦ w u * genPolyProd ν y u) 0 1) → y = xstar := by
    rintro y hy_cs ⟨t, ht0, htn, ht_sm, ht_inter, heq_t⟩
    have hy_os : y ∈ openSimplex n := mem_openSimplex_iff.mpr
      ⟨fun k ↦ ⟨lt_of_le_of_lt (ht0.trans (ht_sm.monotone (Fin.zero_le _))) (ht_inter k).1,
        (ht_inter k).2.trans_le ((ht_sm.monotone (Fin.le_last _)).trans htn)⟩,
        fun _ _ hk ↦ (ht_inter _).2.trans_le
          ((ht_sm.monotone (Fin.succ_le_castSucc_iff.mpr hk)).trans_lt (ht_inter _).1).le⟩
    have ht_node : ∀ j : Fin (n + 1), t j ∈ nodeInterval y j := fun j ↦ by
      rw [mem_nodeInterval_iff]; constructor
      · induction j using Fin.cases with
        | zero => rw [Fin.castSucc_zero, extNode_zero]; exact ht0
        | succ i => rw [Fin.castSucc_succ, extNode_succ_castSucc]; exact (ht_inter i).2.le
      · induction j using Fin.lastCases with
        | last => rw [Fin.succ_last, extNode_last]; exact htn
        | cast i =>
          rw [Fin.succ_castSucc, show i.succ.castSucc = i.castSucc.succ from Fin.ext rfl,
            extNode_succ_castSucc]
          exact (ht_inter i).1.le
    have hMy := maxOverInterval_logWeightField_eq hν hw_nonneg hw_usc hw_supp hy_cs
    have hMyp := supNormOn_mul_genPolyProd_pos hν zero_lt_one hw_nonneg hw_usc hw_supp y
    have himax_y : ∀ j : Fin (n + 1), intervalMaxEReal K_vec J y j = maxOverInterval K_vec J y :=
      fun j ↦ le_antisymm
        (by rw [maxOverInterval_eq_sup_intervalMaxEReal K_vec J hy_cs]; exact le_ciSup (by simp) j)
        (by
          have hst := (sumTranslates_logWeightField_eq hν hw_nonneg hy_cs
            (nodeInterval_subset_Icc hy_cs j (ht_node j))).2 (heq_t j ▸ hMyp)
          rw [heq_t j, ← hMy.2.2.1] at hst
          rw [intervalMaxEReal_apply, ← hst]; exact le_sSup ⟨t j, ht_node j, rfl⟩)
    have hy_reg : y ∈ regularitySet K_vec J :=
      mem_regularitySet_iff.mpr ⟨hy_os, fun j ↦ himax_y j ▸ hMy.1⟩
    have hdiff_y : e ⟨y, hy_reg⟩ = 0 := by
      ext i; rw [diffFunHomeomorphOfStrictMono_apply, diffFun_apply, Pi.zero_apply,
        intervalMax_apply, himax_y i.succ, intervalMax_apply, himax_y i.castSucc, sub_self]
    exact congrArg Subtype.val
      ((e.symm_apply_apply ⟨y, hy_reg⟩).symm.trans (congrArg e.symm hdiff_y))
  exact ⟨xstar, hxstar_os, hxstar_opt, hxstar_strict, heq_osc, heq_uniq⟩

/-! ### Affine rescaling `[0, 1] ↔ [a, b]` and Theorem 10.2 (`thm:BojanovGeneral`) -/

private lemma genPolyProd_rescale {n : ℕ} (ν : Fin n → ℝ) {a b : ℝ} (hab : a < b)
    (y : Fin n → ℝ) (u : ℝ) :
    genPolyProd ν y (a + (b - a) * u) =
      (b - a) ^ (∑ k : Fin n, ν k) * genPolyProd ν (fun k ↦ (y k - a) / (b - a)) u := by
  have hL : 0 < b - a := sub_pos.mpr hab
  rw [genPolyProd_apply, genPolyProd_apply, Real.rpow_sum_of_pos hL, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hsub : a + (b - a) * u - y k = (b - a) * (u - (y k - a) / (b - a)) := by
    field_simp [hL.ne']; ring
  rw [hsub, abs_mul, abs_of_pos hL, Real.mul_rpow hL.le (abs_nonneg _)]

private lemma supNormOn_rescale {n : ℕ} {ν : Fin n → ℝ} (hν : ∀ i, 0 < ν i) {a b : ℝ}
    (hab : a < b) {w : ℝ → ℝ} (hw_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ w t)
    (hw_usc : UpperSemicontinuousOn w (Set.Icc a b)) (y : Fin n → ℝ) :
    supNormOn (fun t ↦ w t * genPolyProd ν y t) a b = (b - a) ^ (∑ k : Fin n, ν k) *
      supNormOn (fun u ↦ w (a + (b - a) * u) * genPolyProd ν (fun k ↦ (y k - a) / (b - a)) u)
        0 1 := by
  have hL : 0 < b - a := sub_pos.mpr hab
  let C : ℝ := (b - a) ^ (∑ k : Fin n, ν k)
  let φ : ℝ → ℝ := fun u ↦ a + (b - a) * u; let ψ : ℝ → ℝ := fun t ↦ (t - a) / (b - a)
  have hφm : Set.MapsTo φ (Set.Icc 0 1) (Set.Icc a b) :=
    fun u hu ↦ ⟨by nlinarith [hu.1, hL], by nlinarith [hu.2, hL]⟩
  have hψm : Set.MapsTo ψ (Set.Icc a b) (Set.Icc 0 1) :=
    fun t ht ↦ ⟨div_nonneg (sub_nonneg.mpr ht.1) hL.le, (div_le_one hL).mpr (by linarith [ht.2])⟩
  have hw₀_usc : UpperSemicontinuousOn (fun u ↦ w (φ u)) (Set.Icc 0 1) :=
    hw_usc.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn hφm
  have hf_usc := upperSemicontinuousOn_mul_nonneg_continuous hw_usc hw_nonneg
    (continuous_genPolyProd hν y) (genPolyProd_nonneg ν y)
  have hg_usc := upperSemicontinuousOn_mul_nonneg_continuous hw₀_usc
    (fun u hu ↦ hw_nonneg _ (hφm hu)) (continuous_genPolyProd hν (fun k ↦ ψ (y k)))
    (genPolyProd_nonneg ν _)
  obtain ⟨t₀, ht₀, _, hf_eq⟩ := exists_isMaxOn_supNormOn_of_usc hab.le hf_usc
  obtain ⟨u₀, hu₀, _, hg_eq⟩ := exists_isMaxOn_supNormOn_of_usc zero_le_one hg_usc
  have hfg : ∀ u : ℝ, w (φ u) * genPolyProd ν y (φ u) =
      C * (w (φ u) * genPolyProd ν (fun k ↦ ψ (y k)) u) :=
    fun u ↦ by dsimp only [φ, C, ψ]; rw [genPolyProd_rescale ν hab y u]; ring
  have hφψ : ∀ t : ℝ, φ (ψ t) = t := fun t ↦ by dsimp [φ, ψ]; field_simp [hL.ne']; ring
  refine le_antisymm ?_ ?_
  · rw [hf_eq, ← hφψ t₀, hfg]
    exact mul_le_mul_of_nonneg_left (le_supNormOn_of_usc hg_usc (hψm ht₀))
      (Real.rpow_pos_of_pos hL _).le
  · rw [hg_eq, ← hfg]; exact le_supNormOn_of_usc hf_usc (hφm hu₀)

/-- Theorem 10.2 (`thm:BojanovGeneral`): weighted generalized polynomial minimax theorem on
`[a, b]` with `a < b`, `0 < n`, positive exponents `ν : Fin n → ℝ`, and an upper semicontinuous
non-negative weight `w` supported on more than `n` weighted points. -/
theorem bojanov_weighted_supNorm {n : ℕ} (hn : 0 < n) {ν : Fin n → ℝ} (hν : ∀ i, 0 < ν i)
    {a b : ℝ} (hab : a < b) {w : ℝ → ℝ} (hw_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ w t)
    (hw_usc : UpperSemicontinuousOn w (Set.Icc a b))
    (hw_supp : Set.Infinite {t ∈ Set.Ioo a b | w t ≠ 0} ∨
      ∃ hfin : {t ∈ Set.Ioo a b | w t ≠ 0}.Finite,
        (n : ℝ) < (hfin.toFinset.card : ℝ) +
          (if w a ≠ 0 then (1 / 2 : ℝ) else 0) + (if w b ≠ 0 then (1 / 2 : ℝ) else 0)) :
    ∃ xstar : Fin n → ℝ,
      (∀ k, xstar k ∈ Set.Ioo a b) ∧ StrictMono xstar ∧
        (∀ y : Fin n → ℝ, (∀ k, y k ∈ Set.Icc a b) → Monotone y →
          supNormOn (fun t ↦ w t * genPolyProd ν xstar t) a b ≤
            supNormOn (fun t ↦ w t * genPolyProd ν y t) a b) ∧
        (∀ y : Fin n → ℝ, (∀ k, y k ∈ Set.Icc a b) → Monotone y → y ≠ xstar →
          supNormOn (fun t ↦ w t * genPolyProd ν xstar t) a b <
            supNormOn (fun t ↦ w t * genPolyProd ν y t) a b) ∧
        (sInf ((fun y ↦ supNormOn (fun t ↦ w t * genPolyProd ν y t) a b) ''
            {y : Fin n → ℝ | (∀ k, y k ∈ Set.Icc a b) ∧ Monotone y}) =
          supNormOn (fun t ↦ w t * genPolyProd ν xstar t) a b) ∧
        (∃ t : Fin (n + 1) → ℝ, a ≤ t 0 ∧ t (Fin.last n) ≤ b ∧ StrictMono t ∧
          (∀ k : Fin n, t k.castSucc < xstar k ∧ xstar k < t k.succ) ∧
          ∀ j : Fin (n + 1), w (t j) * genPolyProd ν xstar (t j) =
            supNormOn (fun s ↦ w s * genPolyProd ν xstar s) a b) ∧
        (∀ y : Fin n → ℝ, (∀ k, y k ∈ Set.Icc a b) → Monotone y →
          (∃ t : Fin (n + 1) → ℝ, a ≤ t 0 ∧ t (Fin.last n) ≤ b ∧ StrictMono t ∧
            (∀ k : Fin n, t k.castSucc < y k ∧ y k < t k.succ) ∧
            ∀ j : Fin (n + 1), w (t j) * genPolyProd ν y (t j) =
              supNormOn (fun s ↦ w s * genPolyProd ν y s) a b) →
          y = xstar) := by
  have hL : 0 < b - a := sub_pos.mpr hab; let C : ℝ := (b - a) ^ (∑ k : Fin n, ν k)
  have hC_pos : 0 < C := Real.rpow_pos_of_pos hL _
  let φ : ℝ → ℝ := fun u ↦ a + (b - a) * u; let ψ : ℝ → ℝ := fun t ↦ (t - a) / (b - a)
  let w₀ : ℝ → ℝ := fun u ↦ w (φ u)
  have hφm : Set.MapsTo φ (Set.Icc 0 1) (Set.Icc a b) :=
    fun u hu ↦ ⟨by nlinarith [hu.1, hL], by nlinarith [hu.2, hL]⟩
  have hw₀_usc : UpperSemicontinuousOn w₀ (Set.Icc 0 1) :=
    hw_usc.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn hφm
  have hφψ : ∀ t : ℝ, φ (ψ t) = t := fun t ↦ by dsimp [φ, ψ]; field_simp [hL.ne']; ring
  have hψφ : ∀ u : ℝ, ψ (φ u) = u := fun u ↦ by dsimp [φ, ψ]; field_simp [hL.ne']; ring
  have hψ_inj : Function.Injective ψ := fun _ _ h ↦ by have := congrArg φ h; rwa [hφψ, hφψ] at this
  have hψ_img : ψ '' {t ∈ Set.Ioo a b | w t ≠ 0} = {u ∈ Set.Ioo (0 : ℝ) 1 | w₀ u ≠ 0} := by
    ext u; constructor
    · rintro ⟨t, ⟨ht, hwt⟩, rfl⟩; exact ⟨⟨div_pos (sub_pos.mpr ht.1) hL,
        (div_lt_one hL).mpr (by linarith [ht.2])⟩, by change w (φ (ψ t)) ≠ 0; rwa [hφψ]⟩
    · rintro ⟨hu, hwu⟩
      exact ⟨φ u, ⟨⟨by nlinarith [hu.1, hL], by nlinarith [hu.2, hL]⟩, hwu⟩, hψφ u⟩
  have hw₀_supp : Set.Infinite {u ∈ Set.Ioo (0 : ℝ) 1 | w₀ u ≠ 0} ∨
      ∃ hfin : {u ∈ Set.Ioo (0 : ℝ) 1 | w₀ u ≠ 0}.Finite,
        (n : ℝ) < (hfin.toFinset.card : ℝ) +
          (if w₀ 0 ≠ 0 then (1 / 2 : ℝ) else 0) + (if w₀ 1 ≠ 0 then (1 / 2 : ℝ) else 0) := by
    rcases hw_supp with hinf | ⟨hfin, hlt⟩; · exact Or.inl (hψ_img ▸ hinf.image hψ_inj.injOn)
    refine Or.inr ⟨hψ_img ▸ hfin.image ψ, ?_⟩
    have himg : (hψ_img ▸ hfin.image ψ).toFinset = hfin.toFinset.image ψ := by
      ext u; simp only [Set.Finite.mem_toFinset, Finset.mem_image]; rw [← hψ_img]; rfl
    rw [himg, Finset.card_image_of_injective _ hψ_inj,
      show w₀ 0 = w a by simp [w₀, φ], show w₀ 1 = w b by simp [w₀, φ]]; exact hlt
  obtain ⟨ustar, hustar_os, hopt₀, hstrict₀, ⟨s, hs0, hs1, hs_sm, hs_inter, hseq⟩, huniq₀⟩ :=
    bojanov_weighted_supNorm_unit hn hν (fun u hu ↦ hw_nonneg _ (hφm hu)) hw₀_usc hw₀_supp
  let xstar : Fin n → ℝ := fun k ↦ φ (ustar k)
  have hψ_xstar : (fun k ↦ ψ (xstar k)) = ustar := funext fun k ↦ hψφ (ustar k)
  have hψ_mem : ∀ {y : Fin n → ℝ}, ((∀ k, y k ∈ Set.Icc a b) ∧ Monotone y) →
      (fun k ↦ ψ (y k)) ∈ closedSimplex n := fun ⟨hy, hym⟩ ↦ mem_closedSimplex_iff.mpr
    ⟨fun k ↦ ⟨div_nonneg (sub_nonneg.mpr (hy k).1) hL.le,
        (div_le_one hL).mpr (by linarith [(hy k).2])⟩,
      fun _ _ hk ↦ div_le_div_of_nonneg_right (sub_le_sub_right (hym hk) a) hL.le⟩
  have hnorm_eq : ∀ y : Fin n → ℝ, supNormOn (fun t ↦ w t * genPolyProd ν y t) a b =
      C * supNormOn (fun u ↦ w₀ u * genPolyProd ν (fun k ↦ ψ (y k)) u) 0 1 :=
    fun y ↦ supNormOn_rescale hν hab hw_nonneg hw_usc y
  have hxstar_mem : ∀ k, xstar k ∈ Set.Ioo a b := fun k ↦
    ⟨by nlinarith [((mem_openSimplex_iff.mp hustar_os).1 k).1, hL],
      by nlinarith [((mem_openSimplex_iff.mp hustar_os).1 k).2, hL]⟩
  have hxstar_sm : StrictMono xstar := fun k₁ k₂ hk ↦ by
    change a + (b - a) * ustar k₁ < a + (b - a) * ustar k₂
    nlinarith [(mem_openSimplex_iff.mp hustar_os).2 hk, hL]
  have hmin : ∀ y : Fin n → ℝ, (∀ k, y k ∈ Set.Icc a b) → Monotone y →
      supNormOn (fun t ↦ w t * genPolyProd ν xstar t) a b ≤
        supNormOn (fun t ↦ w t * genPolyProd ν y t) a b := fun y hy hym ↦ by
    rw [hnorm_eq xstar, hnorm_eq y, hψ_xstar]
    exact mul_le_mul_of_nonneg_left (hopt₀ _ (hψ_mem ⟨hy, hym⟩)) hC_pos.le
  have hx_dom : (∀ k, xstar k ∈ Set.Icc a b) ∧ Monotone xstar :=
    ⟨fun k ↦ Set.Ioo_subset_Icc_self (hxstar_mem k), hxstar_sm.monotone⟩
  have hsinf : sInf ((fun y ↦ supNormOn (fun t ↦ w t * genPolyProd ν y t) a b) ''
        {y : Fin n → ℝ | (∀ k, y k ∈ Set.Icc a b) ∧ Monotone y}) =
      supNormOn (fun t ↦ w t * genPolyProd ν xstar t) a b :=
    le_antisymm (csInf_le ⟨0, by
        rintro _ ⟨y, _, rfl⟩; dsimp only; rw [supNormOn_apply]
        exact Real.sSup_nonneg fun _ ⟨t, ht, h⟩ ↦ h ▸ mul_nonneg (hw_nonneg t ht)
          (genPolyProd_nonneg ν y t)⟩ ⟨xstar, hx_dom, rfl⟩)
      (le_csInf ⟨_, xstar, hx_dom, rfl⟩ (by
        rintro _ ⟨y, ⟨hy, hym⟩, rfl⟩; exact hmin y hy hym))
  refine ⟨xstar, hxstar_mem, hxstar_sm, hmin, fun y hy hym hne ↦ by
      rw [hnorm_eq xstar, hnorm_eq y, hψ_xstar]
      refine mul_lt_mul_of_pos_left (hstrict₀ _ (hψ_mem ⟨hy, hym⟩) fun heq ↦ hne ?_) hC_pos
      ext k; exact hψ_inj ((congrFun heq k).trans (hψφ (ustar k)).symm), hsinf, ?_, ?_⟩
  · refine ⟨fun j ↦ φ (s j), by dsimp [φ]; nlinarith, by dsimp [φ]; nlinarith,
      fun _ _ hj ↦ by dsimp [φ]; nlinarith [hs_sm hj, hL], fun k ↦ ⟨by dsimp [xstar, φ]; nlinarith
        [(hs_inter k).1, hL], by dsimp [xstar, φ]; nlinarith [(hs_inter k).2, hL]⟩, fun j ↦ ?_⟩
    rw [hnorm_eq xstar, hψ_xstar, ← hseq j, ← mul_left_comm]
    congr 2; dsimp only [C]; rw [genPolyProd_rescale ν hab xstar (s j), hψ_xstar]
  · rintro y hy hym ⟨t, hta, htb, ht_sm, ht_inter, hteq⟩
    let r : Fin (n + 1) → ℝ := fun j ↦ ψ (t j)
    have hu_eq := huniq₀ (fun k ↦ ψ (y k)) (hψ_mem ⟨hy, hym⟩) ⟨r,
      div_nonneg (sub_nonneg.mpr hta) hL.le, (div_le_one hL).mpr (by linarith),
      fun _ _ hj ↦ div_lt_div_of_pos_right (sub_lt_sub_right (ht_sm hj) a) hL,
      fun k ↦ ⟨div_lt_div_of_pos_right (sub_lt_sub_right (ht_inter k).1 a) hL,
        div_lt_div_of_pos_right (sub_lt_sub_right (ht_inter k).2 a) hL⟩, fun j ↦ by
        have h1 : w (φ (r j)) * genPolyProd ν y (φ (r j)) =
            C * (w₀ (r j) * genPolyProd ν (fun k ↦ ψ (y k)) (r j)) := by
          dsimp only [C, w₀]; rw [genPolyProd_rescale ν hab y (r j)]; ring
        have h2 := hteq j; rw [show t j = φ (r j) from (hφψ (t j)).symm, h1, hnorm_eq y] at h2
        exact mul_left_cancel₀ hC_pos.ne' h2⟩
    ext k; exact hψ_inj ((congrFun hu_eq k).trans (hψφ (ustar k)).symm)

/-- Unique existence formulation (`∃!`) for `bojanov_weighted_supNorm`. -/
theorem bojanov_weighted_supNorm_unique {n : ℕ} (hn : 0 < n) {ν : Fin n → ℝ}
    (hν : ∀ i, 0 < ν i) {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ w t)
    (hw_usc : UpperSemicontinuousOn w (Set.Icc a b))
    (hw_supp : Set.Infinite {t ∈ Set.Ioo a b | w t ≠ 0} ∨
      ∃ hfin : {t ∈ Set.Ioo a b | w t ≠ 0}.Finite,
        (n : ℝ) < (hfin.toFinset.card : ℝ) +
          (if w a ≠ 0 then (1 / 2 : ℝ) else 0) + (if w b ≠ 0 then (1 / 2 : ℝ) else 0)) :
    ∃! xstar : Fin n → ℝ, (∀ k, xstar k ∈ Set.Icc a b) ∧ Monotone xstar ∧
      ∀ y : Fin n → ℝ, (∀ k, y k ∈ Set.Icc a b) → Monotone y →
        supNormOn (fun t ↦ w t * genPolyProd ν xstar t) a b ≤
          supNormOn (fun t ↦ w t * genPolyProd ν y t) a b := by
  obtain ⟨xstar, hmem, hsm, hmin, hstrict, _, _, _⟩ :=
    bojanov_weighted_supNorm hn hν hab hw_nonneg hw_usc hw_supp
  refine ⟨xstar, ⟨fun k ↦ Set.Ioo_subset_Icc_self (hmem k), hsm.monotone, hmin⟩, ?_⟩
  rintro y ⟨hy, hym, hymin⟩; by_contra hne
  exact (hymin xstar (fun k ↦ Set.Ioo_subset_Icc_self (hmem k)) hsm.monotone).not_gt
    (hstrict y hy hym hne)

/-! ### Log-concave characterization without interlacing -/

private lemma rpow_half_mul_lt_half_add_rpow {A B ν : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hAB : A ≠ B) (hν : 0 < ν) :
    (A ^ ν) ^ (1 / 2 : ℝ) * (B ^ ν) ^ (1 / 2 : ℝ) < ((A + B) / 2) ^ ν := by
  have hlt1 : (A * B) ^ (1 / 2 : ℝ) < (((A + B) / 2) ^ 2) ^ (1 / 2 : ℝ) :=
    Real.rpow_lt_rpow (mul_pos hA hB).le (by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hAB)])
      (by positivity)
  rw [← Real.rpow_natCast ((A + B) / 2) 2, ← Real.rpow_mul (by linarith),
    show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hlt1
  have hlt2 := Real.rpow_lt_rpow (Real.rpow_nonneg (mul_pos hA hB).le _) hlt1 hν
  rwa [Real.mul_rpow hA.le hB.le, Real.mul_rpow (Real.rpow_nonneg hA.le _)
    (Real.rpow_nonneg hB.le _), ← Real.rpow_mul hA.le, ← Real.rpow_mul hB.le,
    mul_comm (1 / 2 : ℝ) ν, Real.rpow_mul hA.le, Real.rpow_mul hB.le] at hlt2

private lemma strictMono_fin_eq_id {n : ℕ} {φ : Fin n → Fin n} (hφ : StrictMono φ)
    (j : Fin n) : φ j = j := by
  have hno : ∀ S : Finset (Fin n), j ∈ S → ¬ S.image φ ⊆ S.erase j := fun S hj hsub ↦ by
    have := (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hj)
    rw [Finset.card_image_of_injective _ hφ.injective] at this; exact lt_irrefl _ this
  refine le_antisymm (not_lt.mp fun hlt ↦ hno (Finset.univ.filter (j ≤ ·)) (by simp)
    fun _ h ↦ ?_) (not_lt.mp fun hlt ↦ hno (Finset.univ.filter (· ≤ j)) (by simp) fun _ h ↦ ?_)
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    have h' : j < φ i := hlt.trans_le (hφ.monotone (Finset.mem_filter.mp hi).2)
    exact Finset.mem_erase.mpr ⟨h'.ne', Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'.le⟩⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    have h' : φ i < j := (hφ.monotone (Finset.mem_filter.mp hi).2).trans_lt hlt
    exact Finset.mem_erase.mpr ⟨h'.ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'.le⟩⟩

/-- If `w` is log-concave on `[a, b]` and satisfies the support condition, then any `n + 1`
equioscillating points `a ≤ t 0 < ... < t n ≤ b` for `w * genPolyProd ν y` automatically
interlace `y`. -/
theorem bojanov_logConcave_equiosc_interlaces {n : ℕ} (hn : 0 < n) {ν : Fin n → ℝ}
    (hν : ∀ i, 0 < ν i) {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ w t)
    (hw_usc : UpperSemicontinuousOn w (Set.Icc a b))
    (hw_supp : Set.Infinite {t ∈ Set.Ioo a b | w t ≠ 0} ∨
      ∃ hfin : {t ∈ Set.Ioo a b | w t ≠ 0}.Finite,
        (n : ℝ) < (hfin.toFinset.card : ℝ) +
          (if w a ≠ 0 then (1 / 2 : ℝ) else 0) + (if w b ≠ 0 then (1 / 2 : ℝ) else 0))
    (hw_lc : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, ∀ p q : ℝ,
      0 < p → 0 < q → p + q = 1 → w x ^ p * w y ^ q ≤ w (p * x + q * y))
    {y : Fin n → ℝ} (hy_mono : Monotone y) {t : Fin (n + 1) → ℝ} (ht0 : a ≤ t 0)
    (htn : t (Fin.last n) ≤ b) (ht_sm : StrictMono t)
    (heq : ∀ j : Fin (n + 1), w (t j) * genPolyProd ν y (t j) =
      supNormOn (fun s ↦ w s * genPolyProd ν y s) a b) :
    ∀ k : Fin n, t k.castSucc < y k ∧ y k < t k.succ := by
  set M : ℝ := supNormOn (fun s ↦ w s * genPolyProd ν y s) a b
  have hM_pos : 0 < M := supNormOn_mul_genPolyProd_pos hν hab hw_nonneg hw_usc hw_supp y
  have ht_Icc : ∀ j : Fin (n + 1), t j ∈ Set.Icc a b := fun j ↦
    ⟨ht0.trans (ht_sm.monotone (Fin.zero_le j)), (ht_sm.monotone (Fin.le_last j)).trans htn⟩
  have hpos_at : ∀ j : Fin (n + 1), 0 < w (t j) ∧ 0 < genPolyProd ν y (t j) := fun j ↦ by
    have hmul : 0 < w (t j) * genPolyProd ν y (t j) := (heq j).symm ▸ hM_pos
    exact ⟨lt_of_le_of_ne (hw_nonneg _ (ht_Icc j)) (fun h ↦ hmul.ne' (by rw [← h, zero_mul])),
      lt_of_le_of_ne (genPolyProd_nonneg ν y (t j)) (fun h ↦ hmul.ne' (by rw [← h, mul_zero]))⟩
  have hex_root : ∀ j : Fin n, ∃ k : Fin n, y k ∈ Set.Ioo (t j.castSucc) (t j.succ) := by
    intro j; by_contra hno; push Not at hno
    set t₁ : ℝ := t j.castSucc; set t₂ : ℝ := t j.succ
    have ht12 : t₁ < t₂ := ht_sm Fin.castSucc_lt_succ
    set tm : ℝ := (1 / 2 : ℝ) * t₁ + (1 / 2 : ℝ) * t₂
    have htm_Icc : tm ∈ Set.Icc a b := ⟨by dsimp [tm]; linarith [(ht_Icc j.castSucc).1,
      (ht_Icc j.succ).1], by dsimp [tm]; linarith [(ht_Icc j.castSucc).2, (ht_Icc j.succ).2]⟩
    have hne1 : ∀ k : Fin n, t₁ ≠ y k := (genPolyProd_pos_iff hν y t₁).mp (hpos_at j.castSucc).2
    have hne2 : ∀ k : Fin n, t₂ ≠ y k := (genPolyProd_pos_iff hν y t₂).mp (hpos_at j.succ).2
    have hterm_lt : ∀ k : Fin n, (|t₁ - y k| ^ ν k) ^ (1 / 2 : ℝ) *
        (|t₂ - y k| ^ ν k) ^ (1 / 2 : ℝ) < |tm - y k| ^ ν k := fun k ↦ by
      have hmid_ne : |tm - y k| = (|t₁ - y k| + |t₂ - y k|) / 2 ∧ |t₁ - y k| ≠ |t₂ - y k| := by
        rcases lt_or_gt_of_ne (hne1 k).symm with hlt | hgt
        · have hlt2 := hlt.trans ht12
          exact ⟨by rw [abs_of_pos (by dsimp [tm]; linarith), abs_of_pos (by linarith),
            abs_of_pos (by linarith)]; dsimp [tm]; ring,
            by rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith⟩
        · have hgt2 := lt_of_le_of_ne (not_lt.mp fun h ↦ hno k ⟨hgt, h⟩) (hne2 k)
          exact ⟨by rw [abs_of_neg (by dsimp [tm]; linarith), abs_of_neg (by linarith),
            abs_of_neg (by linarith)]; dsimp [tm]; ring,
            by rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith⟩
      rw [hmid_ne.1]; exact rpow_half_mul_lt_half_add_rpow (abs_pos.mpr (sub_ne_zero.mpr (hne1 k)))
        (abs_pos.mpr (sub_ne_zero.mpr (hne2 k))) hmid_ne.2 (hν k)
    have hprod_lt : (genPolyProd ν y t₁) ^ (1 / 2 : ℝ) * (genPolyProd ν y t₂) ^ (1 / 2 : ℝ) <
        genPolyProd ν y tm := by
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      rw [genPolyProd_apply, genPolyProd_apply, genPolyProd_apply,
        ← Real.finsetProd_rpow _ _ (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.finsetProd_rpow _ _ (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        ← Finset.prod_mul_distrib]
      exact Finset.prod_lt_prod_of_nonempty₀ (fun k _ ↦ mul_pos
        (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (hne1 k))) _) _)
        (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (hne2 k))) _) _))
        (fun k _ ↦ hterm_lt k) Finset.univ_nonempty
    have hM_eq_half : M = (w t₁ ^ (1 / 2 : ℝ) * w t₂ ^ (1 / 2 : ℝ)) *
        ((genPolyProd ν y t₁) ^ (1 / 2 : ℝ) * (genPolyProd ν y t₂) ^ (1 / 2 : ℝ)) := by
      calc M = M ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hM_pos]; norm_num
        _ = (w t₁ * genPolyProd ν y t₁) ^ (1 / 2 : ℝ) *
              (w t₂ * genPolyProd ν y t₂) ^ (1 / 2 : ℝ) := by rw [heq j.castSucc, heq j.succ]
        _ = _ := by rw [Real.mul_rpow (hpos_at j.castSucc).1.le (genPolyProd_nonneg ν y t₁),
            Real.mul_rpow (hpos_at j.succ).1.le (genPolyProd_nonneg ν y t₂)]; ring
    have hw_le := hw_lc t₁ (ht_Icc j.castSucc) t₂ (ht_Icc j.succ) (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    have htm_lt : M < w tm * genPolyProd ν y tm := by
      rw [hM_eq_half]
      exact (mul_lt_mul_of_pos_left hprod_lt (mul_pos (Real.rpow_pos_of_pos (hpos_at j.castSucc).1
        _) (Real.rpow_pos_of_pos (hpos_at j.succ).1 _))).trans_le
        (mul_le_mul_of_nonneg_right hw_le (genPolyProd_nonneg ν y tm))
    exact htm_lt.not_ge (le_supNormOn_of_usc (upperSemicontinuousOn_mul_nonneg_continuous hw_usc
      hw_nonneg (continuous_genPolyProd hν y) (genPolyProd_nonneg ν y)) htm_Icc)
  choose φ hφ using hex_root
  have hφ_sm : StrictMono φ := fun j₁ j₂ hj ↦ by
    have hlt := (hφ j₁).2.trans_le
      ((ht_sm.monotone (Fin.succ_le_castSucc_iff.mpr hj)).trans_lt (hφ j₂).1).le
    by_contra hle; exact hlt.not_ge (hy_mono (not_lt.mp hle))
  intro k; simpa [strictMono_fin_eq_id hφ_sm k] using hφ k

/-- Theorem 10.2 (`thm:BojanovGeneral`, log-concave uniqueness without interlacing): if `w` is
log-concave on `[a, b]`, then any `y` in the closed simplex admitting `n + 1` equioscillating
points `a ≤ t 0 < ... < t n ≤ b` is the unique global minimizer `xstar`. -/
theorem bojanov_weighted_supNorm_logConcave {n : ℕ} (hn : 0 < n) {ν : Fin n → ℝ}
    (hν : ∀ i, 0 < ν i) {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ w t)
    (hw_usc : UpperSemicontinuousOn w (Set.Icc a b))
    (hw_supp : Set.Infinite {t ∈ Set.Ioo a b | w t ≠ 0} ∨
      ∃ hfin : {t ∈ Set.Ioo a b | w t ≠ 0}.Finite,
        (n : ℝ) < (hfin.toFinset.card : ℝ) +
          (if w a ≠ 0 then (1 / 2 : ℝ) else 0) + (if w b ≠ 0 then (1 / 2 : ℝ) else 0))
    (hw_lc : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, ∀ p q : ℝ,
      0 < p → 0 < q → p + q = 1 → w x ^ p * w y ^ q ≤ w (p * x + q * y))
    {y : Fin n → ℝ} (hy_mem : ∀ k, y k ∈ Set.Icc a b) (hy_mono : Monotone y)
    (heq : ∃ t : Fin (n + 1) → ℝ, a ≤ t 0 ∧ t (Fin.last n) ≤ b ∧ StrictMono t ∧
      ∀ j : Fin (n + 1), w (t j) * genPolyProd ν y (t j) =
        supNormOn (fun s ↦ w s * genPolyProd ν y s) a b) :
    (∀ k, y k ∈ Set.Ioo a b) ∧ StrictMono y ∧
      (∀ z : Fin n → ℝ, (∀ k, z k ∈ Set.Icc a b) → Monotone z →
        supNormOn (fun s ↦ w s * genPolyProd ν y s) a b ≤
          supNormOn (fun s ↦ w s * genPolyProd ν z s) a b) ∧
      (∀ z : Fin n → ℝ, (∀ k, z k ∈ Set.Icc a b) → Monotone z → z ≠ y →
        supNormOn (fun s ↦ w s * genPolyProd ν y s) a b <
          supNormOn (fun s ↦ w s * genPolyProd ν z s) a b) := by
  obtain ⟨xstar, hmem, hsm, hmin, hstrict, _, _, huniq⟩ :=
    bojanov_weighted_supNorm hn hν hab hw_nonneg hw_usc hw_supp
  obtain ⟨t, ht0, htn, ht_sm, hteq⟩ := heq
  have hy_eq := huniq y hy_mem hy_mono ⟨t, ht0, htn, ht_sm,
    bojanov_logConcave_equiosc_interlaces hn hν hab hw_nonneg hw_usc hw_supp hw_lc
      hy_mono ht0 htn ht_sm hteq, hteq⟩
  subst hy_eq; exact ⟨hmem, hsm, hmin, hstrict⟩

/-! ### Theorem 10.1 (`thm:bojanov`): Classical Bojanov theorem -/

/-- Monic generalized polynomial with integer multiplicities `∏ k : Fin n, (t - y k) ^ ν k`. -/
def monicPowerPoly {n : ℕ} (ν : Fin n → ℕ) (y : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∏ k : Fin n, (t - y k) ^ ν k

/-- Unapplied unfolding equation for `monicPowerPoly`. -/
theorem monicPowerPoly_def {n : ℕ} :
    monicPowerPoly (n := n) = fun ν y t ↦ ∏ k : Fin n, (t - y k) ^ ν k := by rfl

/-- Pointwise unfolding equation for `monicPowerPoly`. -/
@[simp, grind =] theorem monicPowerPoly_apply {n : ℕ} (ν : Fin n → ℕ) (y : Fin n → ℝ)
    (t : ℝ) : monicPowerPoly ν y t = ∏ k : Fin n, (t - y k) ^ ν k := by rfl

/-- The modulus `|monicPowerPoly ν y t|` coincides with `genPolyProd (fun k ↦ (ν k : ℝ)) y t`. -/
theorem abs_monicPowerPoly_eq_genPolyProd {n : ℕ} (ν : Fin n → ℕ) (y : Fin n → ℝ) (t : ℝ) :
    |monicPowerPoly ν y t| = genPolyProd (fun k ↦ (ν k : ℝ)) y t := by
  rw [monicPowerPoly_apply, genPolyProd_apply, Finset.abs_prod]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [abs_pow, Real.rpow_natCast]

/-- Continuity of `t ↦ monicPowerPoly ν y t`. -/
theorem continuous_monicPowerPoly {n : ℕ} (ν : Fin n → ℕ) (y : Fin n → ℝ) :
    Continuous (monicPowerPoly ν y) :=
  continuous_finsetProd Finset.univ fun k _ ↦ (continuous_id.sub continuous_const).pow (ν k)

/-- Sign alternation `P(s_{j+1}) = (-1)^{ν_{j+1}} P(s_j)` when `s` interlaces the roots `y`
and equalizes `|monicPowerPoly ν y|` at `s j.castSucc` and `s j.succ`. -/
theorem monicPowerPoly_equiosc_alternation {n : ℕ} (ν : Fin n → ℕ) {y : Fin n → ℝ}
    {s : Fin (n + 1) → ℝ} (hs : StrictMono s)
    (hinter : ∀ k : Fin n, s k.castSucc < y k ∧ y k < s k.succ)
    (heq : ∀ j : Fin (n + 1), |monicPowerPoly ν y (s j)| =
      |monicPowerPoly ν y (s 0)|) (j : Fin n) :
    monicPowerPoly ν y (s j.succ) = (-1 : ℝ) ^ ν j * monicPowerPoly ν y (s j.castSucc) := by
  have hfactor : ∀ r : Fin (n + 1), monicPowerPoly ν y (s r) =
      (∏ k : Fin n, if s r < y k then (-1 : ℝ) ^ ν k else 1) * |monicPowerPoly ν y (s r)| := by
    intro r; rw [monicPowerPoly_apply, Finset.abs_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_; rw [abs_pow]; split_ifs with hlt
    · rw [abs_of_neg (sub_neg.mpr hlt), ← mul_pow]; congr 1; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hlt)), one_mul]
  have hrest : (∏ k ∈ Finset.univ.erase j, if s j.succ < y k then (-1 : ℝ) ^ ν k else 1) =
      ∏ k ∈ Finset.univ.erase j, if s j.castSucc < y k then (-1 : ℝ) ^ ν k else 1 :=
    Finset.prod_congr rfl fun k hk ↦ by
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk) with hlt | hgt
      · have h1 : ¬ s j.castSucc < y k :=
          not_lt.mpr ((hinter k).2.le.trans (hs.monotone (Fin.succ_le_castSucc_iff.mpr hlt)))
        have h2 : ¬ s j.succ < y k := not_lt.mpr ((hinter k).2.le.trans
          (hs.monotone ((Fin.succ_le_castSucc_iff.mpr hlt).trans (Fin.castSucc_le_succ j))))
        simp only [h1, h2, ↓reduceIte]
      · have h1 : s j.succ < y k :=
          (hs.monotone (Fin.succ_le_castSucc_iff.mpr hgt)).trans_lt (hinter k).1
        simp only [h1, (hs Fin.castSucc_lt_succ).trans h1, ↓reduceIte]
  rw [hfactor j.succ, hfactor j.castSucc, heq j.succ, heq j.castSucc,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hrest,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (hinter j).2.le)),
    ite_eq_left_iff.mpr (fun h ↦ absurd (hinter j).1 h)]
  have hsq : ((-1 : ℝ) ^ ν j) * ((-1 : ℝ) ^ ν j) = 1 := by rw [← mul_pow]; norm_num
  rw [one_mul, mul_assoc ((-1 : ℝ) ^ ν j) _ |monicPowerPoly ν y (s 0)|,
    ← mul_assoc ((-1 : ℝ) ^ ν j), hsq, one_mul]

/-- Theorem 10.1 (`thm:bojanov`, Bojanov): for fixed positive integers `ν : Fin n → ℕ` (`n > 0`)
and `a < b`, there is a unique node vector `xstar` in `[a, b]` minimizing `‖∏ (t - y_k)^ν_k‖`
over `[a, b]`, satisfying `a < xstar 0 < ... < xstar (n-1) < b`, matching the infimum over strict
node vectors, uniquely characterized by `n + 1` equioscillation points `a = s_0 < ... < s_n = b`,
and alternating sign as `P*(s_{j+1}) = (-1)^{ν_{j+1}} P*(s_j)`. -/
theorem bojanov_monomial_supNorm {n : ℕ} (hn : 0 < n) {ν : Fin n → ℕ} (hν : ∀ i, 0 < ν i)
    {a b : ℝ} (hab : a < b) :
    ∃ xstar : Fin n → ℝ,
      (∀ k, xstar k ∈ Set.Ioo a b) ∧ StrictMono xstar ∧
        (∀ y : Fin n → ℝ, (∀ k, y k ∈ Set.Icc a b) → Monotone y →
          supNormOn (fun t ↦ |monicPowerPoly ν xstar t|) a b ≤
            supNormOn (fun t ↦ |monicPowerPoly ν y t|) a b) ∧
        (∀ y : Fin n → ℝ, (∀ k, y k ∈ Set.Icc a b) → Monotone y → y ≠ xstar →
          supNormOn (fun t ↦ |monicPowerPoly ν xstar t|) a b <
            supNormOn (fun t ↦ |monicPowerPoly ν y t|) a b) ∧
        (sInf ((fun y ↦ supNormOn (fun t ↦ |monicPowerPoly ν y t|) a b) ''
            {y : Fin n → ℝ | (∀ k, y k ∈ Set.Icc a b) ∧ StrictMono y}) =
          supNormOn (fun t ↦ |monicPowerPoly ν xstar t|) a b) ∧
        (∃ s : Fin (n + 1) → ℝ, s 0 = a ∧ s (Fin.last n) = b ∧ StrictMono s ∧
          (∀ j : Fin (n + 1), |monicPowerPoly ν xstar (s j)| =
            supNormOn (fun t ↦ |monicPowerPoly ν xstar t|) a b) ∧
          ∀ j : Fin n, monicPowerPoly ν xstar (s j.succ) =
            (-1 : ℝ) ^ ν j * monicPowerPoly ν xstar (s j.castSucc)) ∧
        (∀ y : Fin n → ℝ, (∀ k, y k ∈ Set.Icc a b) → Monotone y →
          (∃ s : Fin (n + 1) → ℝ, s 0 = a ∧ s (Fin.last n) = b ∧ StrictMono s ∧
            ∀ j : Fin (n + 1), |monicPowerPoly ν y (s j)| =
              supNormOn (fun t ↦ |monicPowerPoly ν y t|) a b) →
          y = xstar) := by
  let νr : Fin n → ℝ := fun k ↦ (ν k : ℝ)
  have hνr : ∀ i, 0 < νr i := fun i ↦ Nat.cast_pos.mpr (hν i)
  have hw_supp : Set.Infinite {t ∈ Set.Ioo a b | (1 : ℝ) ≠ 0} := by
    rw [show {t ∈ Set.Ioo a b | (1 : ℝ) ≠ 0} = Set.Ioo a b from by ext; simp]
    exact Set.Ioo_infinite hab
  have hnorm_eq : ∀ y : Fin n → ℝ, supNormOn (fun t ↦ |monicPowerPoly ν y t|) a b =
      supNormOn (fun t ↦ (1 : ℝ) * genPolyProd νr y t) a b :=
    fun y ↦ by congr 1; ext t; rw [abs_monicPowerPoly_eq_genPolyProd, one_mul]
  obtain ⟨xstar, hmem, hsm, hmin, hstrict, _, heq_osc, _⟩ := bojanov_weighted_supNorm hn hνr hab
    (fun _ _ ↦ zero_le_one) continuousOn_const.upperSemicontinuousOn (Or.inl hw_supp)
  have hx_dom : (∀ k, xstar k ∈ Set.Icc a b) ∧ StrictMono xstar :=
    ⟨fun k ↦ Set.Ioo_subset_Icc_self (hmem k), hsm⟩
  have hcont_abs : ContinuousOn (fun t ↦ |monicPowerPoly ν xstar t|) (Set.Icc a b) :=
    (continuous_abs.comp (continuous_monicPowerPoly ν xstar)).continuousOn
  have hsinf' : sInf ((fun y ↦ supNormOn (fun t ↦ |monicPowerPoly ν y t|) a b) ''
        {y : Fin n → ℝ | (∀ k, y k ∈ Set.Icc a b) ∧ StrictMono y}) =
      supNormOn (fun t ↦ |monicPowerPoly ν xstar t|) a b :=
    le_antisymm (csInf_le ⟨0, by
        rintro _ ⟨y, _, rfl⟩; dsimp only; rw [supNormOn_apply]
        exact Real.sSup_nonneg fun _ ⟨t, _, h⟩ ↦ h ▸ abs_nonneg _⟩ ⟨xstar, hx_dom, rfl⟩)
      (le_csInf ⟨_, xstar, hx_dom, rfl⟩ (by
        rintro _ ⟨y, ⟨hy, hysm⟩, rfl⟩; dsimp only; rw [hnorm_eq, hnorm_eq]
        exact hmin y hy hysm.monotone))
  refine ⟨xstar, hmem, hsm,
    fun y hy hym ↦ by rw [hnorm_eq, hnorm_eq]; exact hmin y hy hym,
    fun y hy hym hne ↦ by rw [hnorm_eq, hnorm_eq]; exact hstrict y hy hym hne, hsinf', ?_, ?_⟩
  · obtain ⟨s, hsa, hsb, hs_sm, hs_inter, hs_eq⟩ := heq_osc
    have hs_eq' : ∀ j : Fin (n + 1), |monicPowerPoly ν xstar (s j)| =
        supNormOn (fun t ↦ |monicPowerPoly ν xstar t|) a b := fun j ↦ by
      rw [abs_monicPowerPoly_eq_genPolyProd, hnorm_eq]; simpa [νr] using hs_eq j
    have hlt_abs : ∀ u v : ℝ, (∀ k : Fin n, u ≠ xstar k) →
        (∀ k : Fin n, |u - xstar k| < |v - xstar k|) →
        |monicPowerPoly ν xstar u| < |monicPowerPoly ν xstar v| := fun u v hne hlt ↦ by
      simp only [monicPowerPoly_apply, Finset.abs_prod, abs_pow]
      exact Finset.prod_lt_prod_of_nonempty₀ (fun k _ ↦ pow_pos (abs_pos.mpr
          (sub_ne_zero.mpr (hne k))) _) (fun k _ ↦ pow_lt_pow_left₀ (hlt k)
        (abs_nonneg _) (hν k).ne') ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hs0_eq : s 0 = a := by
      rcases eq_or_lt_of_le hsa with h0 | hlt; · exact h0.symm
      exfalso; have h1 : ∀ k : Fin n, s 0 < xstar k := fun k ↦
        (hs_inter ⟨0, hn⟩).1.trans_le (hsm.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))
      linarith [hs_eq' 0, hlt_abs (s 0) a (fun k ↦ (h1 k).ne) (fun k ↦ by
          rw [abs_of_neg (sub_neg.mpr (h1 k)), abs_of_neg (sub_neg.mpr (hlt.trans (h1 k)))]
          linarith), le_supNormOn_of_usc hcont_abs.upperSemicontinuousOn ⟨le_rfl, hab.le⟩]
    have hsn_eq : s (Fin.last n) = b := by
      rcases eq_or_lt_of_le hsb with hn_eq | hlt; · exact hn_eq
      exfalso; have h1 : ∀ k : Fin n, xstar k < s (Fin.last n) := fun k ↦
        (hsm.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt k.2))).trans_lt
          ((show (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n).succ = Fin.last n from
            Fin.ext (by simp; omega)) ▸ (hs_inter ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩).2)
      linarith [hs_eq' (Fin.last n), hlt_abs (s (Fin.last n)) b (fun k ↦ (h1 k).ne') (fun k ↦ by
          rw [abs_of_pos (sub_pos.mpr (h1 k)), abs_of_pos (sub_pos.mpr ((h1 k).trans hlt))]
          linarith), le_supNormOn_of_usc hcont_abs.upperSemicontinuousOn ⟨hab.le, le_rfl⟩]
    exact ⟨s, hs0_eq, hsn_eq, hs_sm, hs_eq', fun j ↦ monicPowerPoly_equiosc_alternation ν hs_sm
      hs_inter (fun r ↦ by rw [hs_eq' r, hs_eq' 0]) j⟩
  · rintro y hy hym ⟨s, hs0, hsb, hs_sm, hs_eq⟩
    have ⟨_, _, _, hstrict_y⟩ := bojanov_weighted_supNorm_logConcave hn hνr hab
      (fun _ _ ↦ zero_le_one) continuousOn_const.upperSemicontinuousOn (Or.inl hw_supp)
      (fun _ _ _ _ _ _ _ _ _ ↦ by simp) hy hym ⟨s, hs0.ge, hsb.le, hs_sm, fun j ↦ by
        rw [← hnorm_eq, ← hs_eq j, one_mul, abs_monicPowerPoly_eq_genPolyProd]⟩
    by_contra hne; linarith [hstrict_y xstar hx_dom.1 hsm.monotone (Ne.symm hne), hmin y hy hym]

end Papers.arxiv_2112_11029
