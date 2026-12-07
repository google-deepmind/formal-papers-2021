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

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Papers.arxiv_2106_11552.AutomataDefs
public import Papers.arxiv_2106_11552.AutomataEntropy
public import Papers.arxiv_2106_11552.CoreAndStallings
public import Papers.arxiv_2106_11552.CoreAutomata
public import Papers.arxiv_2106_11552.ErgodicAutomata
public import Papers.arxiv_2106_11552.HatDAutomaton
public import Papers.arxiv_2106_11552.NielsenCogrowth
public import Papers.arxiv_2106_11552.TransferMatrix

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Subgroup Language Entropy, Conjugacy Invariance, and Automaton Cogrowth Transfer (§5.5, §6.2)

Formalization of Sections 5.5 and 6.2 of Darbinyan, Grigorchuk, and Shaikh,
*Finitely generated subgroups of free groups as formal languages and their cogrowth*
(`arXiv:2106.11552v2`):

- **Subgroup language entropy & conjugacy invariance (§5.5)**:
  `perronRoot_hatDNFA_isMaxEigenvalue`, `thm_on_computing_entropy`,
  `thm_on_computing_entropy_fg`, `langEntropy_eq_zero_of_isCyclic`,
  `exists_conj_isConjugacyReduced`, `langEntropy_conj`.
- **Sink-free partial DFA transfer formula & automaton cogrowth (§6.2)**:
  `generatingSeries_partialDFA_eq_sum_walkSeries`,
  `generatingSeries_partialDFA_eq_dotProduct_walkMatrix`,
  `prop_cogrow_from_auto`, `prop_cogrow_from_auto_det_mul`, `growthRate_eq_perronRoot`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2106_11552

open Filter TauCeti
open scoped Matrix Pointwise Topology

/-! ### 1. Subgroup Language Entropy and Conjugacy Invariance (§5.5) -/

section SubgroupEntropy

variable {α : Type*}

/-- For a conjugacy-reduced non-cyclic subgroup `H` with finite `CoreDHatState H`,
`(nfaAdjMatrixReal (hatDNFA H)).perronRoot` is a strictly positive real eigenvalue of
`nfaAdjMatrixReal (hatDNFA H)` with a strictly positive eigenvector and dominates every real
eigenvalue in absolute value (§5.5, L665–668). -/
theorem perronRoot_hatDNFA_isMaxEigenvalue [Fintype α]
    {H : Subgroup (FreeGroup α)} [Fintype (CoreDHatState H)]
    (hcr : IsConjugacyReduced H) (hncyc : ¬ IsCyclic H) :
    let A := nfaAdjMatrixReal (hatDNFA H)
    0 < A.perronRoot ∧
      (∃ u : CoreDHatState H → ℝ, (∀ q, 0 < u q) ∧ A *ᵥ u = A.perronRoot • u) ∧
      ∀ (μ : ℝ) (v : CoreDHatState H → ℝ), v ≠ 0 → A *ᵥ v = μ • v → |μ| ≤ A.perronRoot := by
  classical
  intro A
  have _ : Nontrivial (hatDNFA H).start := (isConjugacyReduced_iff_nontrivial_start H).mp hcr
  have _ : Nontrivial (CoreDHatState H) :=
    Function.Injective.nontrivial (f := (Subtype.val : (hatDNFA H).start → CoreDHatState H))
      Subtype.val_injective
  have herg : NFAIsErgodic (hatDNFA H) := (thm_ergodicity H).mpr ⟨hcr, hncyc⟩
  have hirr : A.IsIrreducible := (isErgodic_iff_isIrreducible_adjMatrixReal (hatDNFA H)).mp herg
  obtain ⟨r, hr, u, hu, hAu⟩ := hirr.exists_mulVec_eq_smul
  have hroot : A.perronRoot = r := Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr hr.le hu hAu
  refine ⟨hroot ▸ hr, ⟨u, hu, hroot ▸ hAu⟩, fun μ v hv hAv ↦ ?_⟩
  rw [hroot]
  obtain ⟨q₀, _, hq₀_max⟩ := Finset.exists_max_image Finset.univ
    (fun q : CoreDHatState H ↦ |v q| / u q) ⟨Classical.arbitrary _, Finset.mem_univ _⟩
  have hmax_pos : 0 < |v q₀| / u q₀ := by
    have hex_ne : ∃ q, v q ≠ 0 := Function.ne_iff.mp hv
    obtain ⟨q, hq⟩ := hex_ne
    exact lt_of_lt_of_le (div_pos (abs_pos.mpr hq) (hu q)) (hq₀_max q (Finset.mem_univ q))
  have hvq₀_pos : 0 < |v q₀| := by
    by_contra hle
    have h0 : |v q₀| = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg _)
    rw [h0, zero_div] at hmax_pos
    exact lt_irrefl 0 hmax_pos
  have hbound : |μ| * |v q₀| ≤ r * |v q₀| := by
    have h1 : μ * v q₀ = (A *ᵥ v) q₀ := by
      simpa [Pi.smul_apply, smul_eq_mul] using (congrFun hAv q₀).symm
    have h2 : |μ| * |v q₀| = |(A *ᵥ v) q₀| := by rw [← abs_mul, h1]
    have hu_eq : ∑ q, A q₀ q * u q = r * u q₀ := by
      simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun hAu q₀
    rw [h2, Matrix.mulVec, dotProduct]
    calc |∑ q, A q₀ q * v q|
        ≤ ∑ q, |A q₀ q * v q| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ q, A q₀ q * |v q| := Finset.sum_congr rfl fun q _ ↦ by
          rw [abs_mul, abs_of_nonneg (nfaAdjMatrixReal_nonneg (hatDNFA H) q₀ q)]
      _ ≤ ∑ q, A q₀ q * ((|v q₀| / u q₀) * u q) := Finset.sum_le_sum fun q _ ↦ by
          refine mul_le_mul_of_nonneg_left ?_ (nfaAdjMatrixReal_nonneg (hatDNFA H) q₀ q)
          exact (div_le_iff₀ (hu q)).mp (hq₀_max q (Finset.mem_univ q))
      _ = (|v q₀| / u q₀) * ∑ q, A q₀ q * u q := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ by ring
      _ = (|v q₀| / u q₀) * (r * u q₀) := by rw [hu_eq]
      _ = r * |v q₀| := by
          have hu₀_ne : u q₀ ≠ 0 := (hu q₀).ne'
          field_simp [hu₀_ne]
  exact le_of_mul_le_mul_right hbound hvq₀_pos

/-- **Theorem `thm-on-computing-entropy` (§5.5, L665–668)**: For a conjugacy-reduced non-cyclic
subgroup `H ≤ FreeGroup α` with finite `CoreDHatState H`, the language entropy of
`subgroupLanguage H` equals `Real.log (nfaAdjMatrixReal (hatDNFA H)).perronRoot`. -/
theorem thm_on_computing_entropy [Fintype α]
    {H : Subgroup (FreeGroup α)} [Fintype (CoreDHatState H)]
    (hcr : IsConjugacyReduced H) (hncyc : ¬ IsCyclic H) :
    langEntropy (subgroupLanguage H) =
      Real.log (nfaAdjMatrixReal (hatDNFA H)).perronRoot := by
  classical
  have _ : Nontrivial (hatDNFA H).start := (isConjugacyReduced_iff_nontrivial_start H).mp hcr
  have _ : Nontrivial (CoreDHatState H) :=
    Function.Injective.nontrivial (f := (Subtype.val : (hatDNFA H).start → CoreDHatState H))
      Subtype.val_injective
  have herg : NFAIsErgodic (hatDNFA H) := (thm_ergodicity H).mpr ⟨hcr, hncyc⟩
  obtain ⟨hess, hacc⟩ := lem_essentiality_of_hatD hcr
  have hamb : NFAHasBoundedAmbiguity (hatDNFA H) :=
    hasBoundedAmbiguity_of_hasHomogeneousAmbiguity (prop_hatD_H_equal_H hcr).2
  rw [← hacc, prop_aux (hatDNFA H) hess hamb]
  exact langEntropy_baseAutomaton_eq_log_perronRoot_of_isErgodic (hatDNFA H) herg

/-- `H.FG` wrapper for `thm_on_computing_entropy` (§5.5, L665–668). -/
theorem thm_on_computing_entropy_fg [Fintype α]
    {H : Subgroup (FreeGroup α)} (hfg : H.FG)
    (hcr : IsConjugacyReduced H) (hncyc : ¬ IsCyclic H) :
    let _ : Finite (CoreDHatState H) := coreDHatState_finite_of_fg hfg
    let _ : Fintype (CoreDHatState H) := Fintype.ofFinite (CoreDHatState H)
    langEntropy (subgroupLanguage H) =
      Real.log (nfaAdjMatrixReal (hatDNFA H)).perronRoot := by
  let _ : Finite (CoreDHatState H) := coreDHatState_finite_of_fg hfg
  let _ : Fintype (CoreDHatState H) := Fintype.ofFinite (CoreDHatState H)
  exact thm_on_computing_entropy hcr hncyc

/-- **Remark §5.5 (L670, cyclic case)**: Every cyclic subgroup `H ≤ FreeGroup α` has
`langEntropy (subgroupLanguage H) = 0`. -/
theorem langEntropy_eq_zero_of_isCyclic {H : Subgroup (FreeGroup α)} (hcyc : IsCyclic H) :
    langEntropy (subgroupLanguage H) = 0 := by
  classical
  by_cases hbot : H = ⊥
  · subst hbot; exact langEntropy_subgroupLanguage_bot
  · obtain ⟨g, hg⟩ := hcyc
    have hg1 : (g : FreeGroup α) ≠ 1 := by
      intro h1; apply hbot; ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ (Subgroup.mem_bot.mp hx) ▸ H.one_mem⟩
      obtain ⟨k, hk⟩ := hg ⟨x, hx⟩
      have hx1 : x = (g : FreeGroup α) ^ k := by simpa using congrArg Subtype.val hk.symm
      simp [hx1, h1]
    set r := FreeGroup.reduceCyclically (g : FreeGroup α).toWord
    set c := FreeGroup.reduceCyclically.conjugator (g : FreeGroup α).toWord
    have hdecomp : c ++ r ++ FreeGroup.invRev c = (g : FreeGroup α).toWord :=
      FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically _
    have hr_ne : r ≠ [] := by
      intro hr0; rw [hr0, List.append_nil] at hdecomp
      cases hc : c with
      | nil =>
        have hinv_nil : FreeGroup.invRev ([] : List (α × Bool)) = [] := rfl
        rw [hc, List.nil_append, hinv_nil] at hdecomp
        exact hg1 (FreeGroup.toWord_eq_nil_iff.mp hdecomp.symm)
      | cons _ _ =>
        have hc_ne : c ≠ [] := by simp [hc]
        set a := c.getLast hc_ne
        have hsplit : c = c.dropLast ++ [a] := (List.dropLast_append_getLast hc_ne).symm
        have hinv : FreeGroup.invRev c = (a.1, !a.2) :: FreeGroup.invRev c.dropLast := by
          (conv_lhs => rw [hsplit]); simp [FreeGroup.invRev]
        have hinf : [a, (a.1, !a.2)] <:+: (g : FreeGroup α).toWord := by
          rw [← hdecomp]; nth_rw 1 [hsplit]; rw [hinv]
          exact ⟨c.dropLast, FreeGroup.invRev c.dropLast, by simp [List.append_assoc]⟩
        have hbad := (FreeGroup.isReduced_toWord (x := (g : FreeGroup α))).infix hinf
        simp [FreeGroup.IsReduced] at hbad
    have hr_pos : 0 < r.length := List.length_pos_of_ne_nil hr_ne
    have hpow_len : ∀ m : ℕ, m ≠ 0 →
        ((g : FreeGroup α) ^ m).toWord.length = 2 * c.length + m * r.length := by
      intro m hm
      rw [FreeGroup.toWord_pow,
        FreeGroup.reduceCyclically.reduce_flatten_replicate FreeGroup.isReduced_toWord m,
        ite_eq_right_iff.mpr fun h ↦ absurd h hm, List.length_append, List.length_append,
        List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
      have hinv_len : (FreeGroup.invRev c).length = c.length := by simp [FreeGroup.invRev]
      dsimp only [r, c] at hr_pos hinv_len ⊢
      omega
    have hwc_le : ∀ n ≥ 1, Language.wordCount (subgroupLanguage H) n ≤ 2 := by
      intro n hn
      let S_n := {w : List (α × Bool) | w ∈ subgroupLanguage H ∧ w.length = n}
      let signOf : S_n → Bool := fun ⟨w, _, _⟩ ↦
        decide (∃ m : ℕ, m ≠ 0 ∧ w = ((g : FreeGroup α) ^ m).toWord)
      have hinj : Function.Injective signOf := by
        rintro ⟨w₁, hw₁, hl₁⟩ ⟨w₂, hw₂, hl₂⟩ hsign
        obtain ⟨hr₁, hm₁⟩ := mem_subgroupLanguage_iff.mp hw₁
        obtain ⟨hr₂, hm₂⟩ := mem_subgroupLanguage_iff.mp hw₂
        obtain ⟨k₁, hk₁⟩ := hg ⟨FreeGroup.mk w₁, hm₁⟩
        obtain ⟨k₂, hk₂⟩ := hg ⟨FreeGroup.mk w₂, hm₂⟩
        have hw₁_eq : w₁ = ((g : FreeGroup α) ^ k₁).toWord := by
          have h := congrArg Subtype.val hk₁.symm
          dsimp only at h; rw [Subgroup.coe_zpow] at h
          rw [← h, FreeGroup.toWord_mk, hr₁.reduce_eq]
        have hw₂_eq : w₂ = ((g : FreeGroup α) ^ k₂).toWord := by
          have h := congrArg Subtype.val hk₂.symm
          dsimp only at h; rw [Subgroup.coe_zpow] at h
          rw [← h, FreeGroup.toWord_mk, hr₂.reduce_eq]
        have hk₁_ne : k₁ ≠ 0 := by
          intro h0; subst h0
          rw [hw₁_eq, zpow_zero, FreeGroup.toWord_one, List.length_nil] at hl₁; omega
        have hk₂_ne : k₂ ≠ 0 := by
          intro h0; subst h0
          rw [hw₂_eq, zpow_zero, FreeGroup.toWord_one, List.length_nil] at hl₂; omega
        have hzlen : ∀ k : ℤ, k ≠ 0 →
            ((g : FreeGroup α) ^ k).toWord.length = 2 * c.length + k.natAbs * r.length := by
          intro k hk
          rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
          · have hm : m ≠ 0 := by intro h0; subst h0; exact hk rfl
            simpa using hpow_len m hm
          · have hm : m ≠ 0 := by intro h0; subst h0; exact hk rfl
            rw [zpow_neg, zpow_natCast, FreeGroup.toWord_inv]
            simpa [FreeGroup.invRev] using hpow_len m hm
        have hlen_eq : k₁.natAbs = k₂.natAbs := by
          have h1 := hl₁.symm.trans (congrArg List.length hw₁_eq |>.trans (hzlen k₁ hk₁_ne))
          have h2 := hl₂.symm.trans (congrArg List.length hw₂_eq |>.trans (hzlen k₂ hk₂_ne))
          have hmul : k₁.natAbs * r.length = k₂.natAbs * r.length := by omega
          exact Nat.eq_of_mul_eq_mul_right hr_pos hmul
        by_cases hb : signOf ⟨w₁, hw₁, hl₁⟩ = true
        · have hb₂ : signOf ⟨w₂, hw₂, hl₂⟩ = true := hsign ▸ hb
          obtain ⟨m₁, hm₁_ne, hm₁_eq⟩ := of_decide_eq_true hb
          obtain ⟨m₂, hm₂_ne, hm₂_eq⟩ := of_decide_eq_true hb₂
          have hmlen : m₁ = m₂ := by
            have h1 := hl₁.symm.trans (congrArg List.length hm₁_eq |>.trans (hpow_len m₁ hm₁_ne))
            have h2 := hl₂.symm.trans (congrArg List.length hm₂_eq |>.trans (hpow_len m₂ hm₂_ne))
            exact Nat.eq_of_mul_eq_mul_right hr_pos (by omega)
          subst hmlen
          exact Subtype.ext (hm₁_eq.trans hm₂_eq.symm)
        · have hb' : ¬ signOf ⟨w₂, hw₂, hl₂⟩ = true := hsign ▸ hb
          have hb₁ : ¬ ∃ m : ℕ, m ≠ 0 ∧ w₁ = ((g : FreeGroup α) ^ m).toWord :=
            of_decide_eq_false (Bool.eq_false_iff.mpr hb)
          have hb₂ : ¬ ∃ m : ℕ, m ≠ 0 ∧ w₂ = ((g : FreeGroup α) ^ m).toWord :=
            of_decide_eq_false (Bool.eq_false_iff.mpr hb')
          have hk₁_neg : k₁ = -(k₁.natAbs : ℤ) := by
            rcases Int.natAbs_eq k₁ with hpos | hneg
            · exfalso; apply hb₁
              refine ⟨k₁.natAbs, Int.natAbs_ne_zero.mpr hk₁_ne, ?_⟩
              conv_lhs => rw [hw₁_eq, hpos]
              rw [zpow_natCast]
            · exact hneg
          have hk₂_neg : k₂ = -(k₂.natAbs : ℤ) := by
            rcases Int.natAbs_eq k₂ with hpos | hneg
            · exfalso; apply hb₂
              refine ⟨k₂.natAbs, Int.natAbs_ne_zero.mpr hk₂_ne, ?_⟩
              conv_lhs => rw [hw₂_eq, hpos]
              rw [zpow_natCast]
            · exact hneg
          have hk_eq : k₁ = k₂ := by rw [hk₁_neg, hk₂_neg, hlen_eq]
          exact Subtype.ext (hw₁_eq.trans (hk_eq ▸ hw₂_eq.symm))
      rw [Language.wordCount_def]
      calc Nat.card S_n ≤ Nat.card Bool := Nat.card_le_card_of_injective signOf hinj
        _ = 2 := by simp
    let f (n : ℕ) : ℝ := Real.log (Language.wordCount (subgroupLanguage H) n : ℝ) / (n : ℝ)
    have hf_nn : ∀ n, 0 ≤ f n := fun n ↦ by
      by_cases hn : n = 0
      · subst hn; simp [f]
      · by_cases hw0 : Language.wordCount (subgroupLanguage H) n = 0
        · simp [f, hw0]
        · have h1 : (1 : ℝ) ≤ Language.wordCount (subgroupLanguage H) n := by
            exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hw0)
          exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg n)
    have hf_le : ∀ n ≥ 1, f n ≤ Real.log 2 / (n : ℝ) := fun n hn ↦ by
      by_cases hw0 : Language.wordCount (subgroupLanguage H) n = 0
      · simp only [f, hw0, Nat.cast_zero, Real.log_zero, zero_div]
        exact div_nonneg (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg n)
      · have hw_pos : (0 : ℝ) < Language.wordCount (subgroupLanguage H) n :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero hw0)
        exact div_le_div_of_nonneg_right
          (Real.log_le_log hw_pos (by exact_mod_cast hwc_le n hn)) (Nat.cast_nonneg n)
    have htend : Filter.Tendsto f Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        (Filter.Eventually.of_forall hf_nn)
        (Filter.eventually_atTop.mpr ⟨1, hf_le⟩)
    rw [langEntropy_def]
    exact htend.limsup_eq

/-- **Remark §5.5 (L670–671, conjugacy reduction)**: For every nontrivial subgroup
`H ≠ ⊥` of `FreeGroup α`, there exists `g : FreeGroup α` such that the conjugate subgroup
`MulAut.conj g • H` is conjugacy reduced. -/
theorem exists_conj_isConjugacyReduced {H : Subgroup (FreeGroup α)} (hH : H ≠ ⊥) :
    ∃ g : FreeGroup α, IsConjugacyReduced (MulAut.conj g • H) := by
  classical
  have hmain : ∀ (m : ℕ) (K : Subgroup (FreeGroup α)),
      K ≠ ⊥ → (∃ w ∈ subgroupLanguage K, w ≠ [] ∧ w.length ≤ m) →
      ∃ g : FreeGroup α, IsConjugacyReduced (MulAut.conj g • K) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro K hK ⟨w_wit, hw_wit, hne_wit, hlen_wit⟩
      by_cases hcr : IsConjugacyReduced K
      · exact ⟨1, by simpa using hcr⟩
      · have hex_min : ∃ k, ∃ u ∈ subgroupLanguage K, u ≠ [] ∧ u.length = k :=
          ⟨w_wit.length, w_wit, hw_wit, hne_wit, rfl⟩
        let k₀ := Nat.find hex_min
        obtain ⟨u₀, hu₀L, hu₀_ne, hu₀_len⟩ := Nat.find_spec hex_min
        have hk₀_le_m : k₀ ≤ m := by
          have h1 : k₀ ≤ w_wit.length := Nat.find_min' hex_min ⟨w_wit, hw_wit, hne_wit, rfl⟩
          omega
        rw [isConjugacyReduced_iff_not_exists_conj_letter hK] at hcr
        push Not at hcr
        obtain ⟨a, ha⟩ := hcr
        obtain ⟨hu₀_head, hu₀_last⟩ := ha u₀ hu₀L hu₀_ne
        obtain ⟨hr_u₀, hm_u₀⟩ := mem_subgroupLanguage_iff.mp hu₀L
        cases u₀ with
        | nil => exact absurd rfl hu₀_ne
        | cons d tail =>
          rw [List.head?_cons, Option.some.injEq] at hu₀_head; subst hu₀_head
          have htail_ne : tail ≠ [] := by
            intro h0; subst h0
            simp only [List.getLast?_singleton, Option.some.injEq] at hu₀_last
            rcases a with ⟨_, _ | _⟩ <;> simp at hu₀_last
          have hget : tail.getLast htail_ne = a := by
            have h1 : ((a.1, !a.2) :: tail).getLast? = some (tail.getLast htail_ne) := by
              cases tail with
              | nil => exact absurd rfl htail_ne
              | cons _ _ => rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast htail_ne]
            exact Option.some.inj (h1.symm.trans hu₀_last)
          set mid := tail.dropLast
          have htail_eq : tail = mid ++ [a] := by
            rw [← hget]; exact (List.dropLast_append_getLast htail_ne).symm
          have hu₀_decomp : (a.1, !a.2) :: tail = [(a.1, !a.2)] ++ mid ++ [a] := by
            rw [htail_eq]; simp
          have hmid_red : FreeGroup.IsReduced mid :=
            hr_u₀.infix ⟨[(a.1, !a.2)], [a], hu₀_decomp.symm⟩
          have hmid_ne : mid ≠ [] := by
            intro h0
            have hbad_u : (a.1, !a.2) :: tail = [(a.1, !a.2), a] := by
              rw [htail_eq, h0]; rfl
            rw [hbad_u] at hr_u₀
            rcases a with ⟨_, _ | _⟩ <;> simp [FreeGroup.IsReduced] at hr_u₀
          let x₀ : FreeGroup α := FreeGroup.mk [a]
          let K' : Subgroup (FreeGroup α) := MulAut.conj x₀ • K
          have hK'_ne_bot : K' ≠ ⊥ := by
            intro hbot
            have h1 : K = MulAut.conj x₀⁻¹ • K' := by simp [K', ← mul_smul]
            rw [hbot, Subgroup.smul_bot] at h1
            exact hK h1
          have hmid_mk : FreeGroup.mk mid = x₀ * FreeGroup.mk ((a.1, !a.2) :: tail) * x₀⁻¹ := by
            have hleft : x₀ * FreeGroup.mk [(a.1, !a.2)] = 1 := by
              dsimp only [x₀]; rw [← FreeGroup.inv_mk_singleton, mul_inv_cancel]
            have hright : FreeGroup.mk [a] * x₀⁻¹ = 1 := mul_inv_cancel x₀
            rw [hu₀_decomp, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
            calc FreeGroup.mk mid
                = 1 * FreeGroup.mk mid * 1 := by group
              _ = (x₀ * FreeGroup.mk [(a.1, !a.2)]) * FreeGroup.mk mid *
                    (FreeGroup.mk [a] * x₀⁻¹) := by rw [hleft, hright]
              _ = x₀ * (FreeGroup.mk [(a.1, !a.2)] * FreeGroup.mk mid * FreeGroup.mk [a]) *
                    x₀⁻¹ := by group
          have hmid_mem : FreeGroup.mk mid ∈ K' := by
            rw [hmid_mk]
            exact Subgroup.smul_mem_pointwise_smul _ (MulAut.conj x₀) K hm_u₀
          have hmid_L : mid ∈ subgroupLanguage K' :=
            mem_subgroupLanguage_iff.mpr ⟨hmid_red, hmid_mem⟩
          have hmid_len : mid.length < m := by
            have hlen_decomp : ((a.1, !a.2) :: tail).length = mid.length + 2 := by
              rw [hu₀_decomp]; simp
            omega
          obtain ⟨g', hg'⟩ := ih mid.length hmid_len K' hK'_ne_bot
            ⟨mid, hmid_L, hmid_ne, le_rfl⟩
          exact ⟨g' * x₀, by simpa [K', mul_smul, map_mul] using hg'⟩
  obtain ⟨w₀, hw₀, hne₀⟩ := exists_nonempty_word_of_ne_bot hH
  exact hmain w₀.length H hH ⟨w₀, hw₀, hne₀, le_rfl⟩

private lemma langEntropy_conj_le [Finite α] (H : Subgroup (FreeGroup α)) (g : FreeGroup α) :
    langEntropy (subgroupLanguage (MulAut.conj g • H)) ≤ langEntropy (subgroupLanguage H) := by
  classical
  have _ := Fintype.ofFinite α
  let H' : Subgroup (FreeGroup α) := MulAut.conj g • H
  let C : ℕ := 2 * FreeGroup.norm g
  let f (n : ℕ) : ℝ := Real.log (Language.wordCount (subgroupLanguage H) n : ℝ) / (n : ℝ)
  let f' (n : ℕ) : ℝ := Real.log (Language.wordCount (subgroupLanguage H') n : ℝ) / (n : ℝ)
  have hf_nn : ∀ n, 0 ≤ f n := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; simp [f]
    · by_cases hw0 : Language.wordCount (subgroupLanguage H) n = 0
      · simp [f, hw0]
      · have h1 : (1 : ℝ) ≤ Language.wordCount (subgroupLanguage H) n := by
          exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hw0)
        exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg n)
  have hf'_nn : ∀ n, 0 ≤ f' n := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; simp [f']
    · by_cases hw0 : Language.wordCount (subgroupLanguage H') n = 0
      · simp [f', hw0]
      · have h1 : (1 : ℝ) ≤ Language.wordCount (subgroupLanguage H') n := by
          exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hw0)
        exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg n)
  have hb_all : ∀ L : Language (α × Bool),
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun n : ℕ ↦ Real.log (Language.wordCount L n : ℝ) / (n : ℝ)) := by
    intro L
    let K : ℝ := max (Fintype.card (α × Bool) : ℝ) 1
    refine ⟨Real.log K, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    simp only [Set.mem_ofPred_eq]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [div_le_iff₀ hn_pos]
    by_cases hw0 : Language.wordCount L n = 0
    · simp only [hw0, Nat.cast_zero, Real.log_zero]
      exact mul_nonneg (Real.log_nonneg (le_max_right _ _)) hn_pos.le
    · have hw_pos : (0 : ℝ) < Language.wordCount L n :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hw0)
      have hwc : (Language.wordCount L n : ℝ) ≤ K ^ n := by
        calc (Language.wordCount L n : ℝ)
            ≤ (Fintype.card (α × Bool) : ℝ) ^ n := by
              exact_mod_cast Language.wordCount_le_card_pow L n
          _ ≤ K ^ n := by gcongr; exact le_max_left _ _
      calc Real.log (Language.wordCount L n : ℝ)
          ≤ Real.log (K ^ n) := Real.log_le_log hw_pos hwc
        _ = Real.log K * n := by rw [Real.log_pow]; ring
  have hf_bdd := hb_all (subgroupLanguage H)
  have hf'_cobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop f' :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop hf'_nn
  have hwc_step : ∀ n ≥ C + 1, ∃ k : ℕ, n - C ≤ k ∧ k ≤ n + C ∧
      Language.wordCount (subgroupLanguage H') n ≤
        (2 * C + 1) * Language.wordCount (subgroupLanguage H) k := by
    intro n hn
    let S' := {w : List (α × Bool) | w ∈ subgroupLanguage H' ∧ w.length = n}
    have hfin_S' : S'.Finite := Language.finite_words_of_length (subgroupLanguage H') n
    let F (i : ℕ) : Finset (List (α × Bool)) :=
      (Language.finite_words_of_length (subgroupLanguage H) (n - C + i)).toFinset
    let T : Finset (List (α × Bool)) := (Finset.range (2 * C + 1)).biUnion F
    let φ : List (α × Bool) → List (α × Bool) := fun w ↦ (g⁻¹ * FreeGroup.mk w * g).toWord
    have hφ_mem : ∀ w ∈ hfin_S'.toFinset, φ w ∈ T := by
      intro w hw
      rw [Set.Finite.mem_toFinset] at hw
      obtain ⟨hwL, hwlen⟩ := hw
      obtain ⟨hred, hmem'⟩ := mem_subgroupLanguage_iff.mp hwL
      have hy_mem : g⁻¹ * FreeGroup.mk w * g ∈ H := by
        have hm := (Subgroup.mem_pointwise_smul_iff_inv_smul_mem (a := MulAut.conj g)
          (S := H) (x := FreeGroup.mk w)).mp hmem'
        rwa [← map_inv, MulAut.smul_def, MulAut.conj_apply, inv_inv] at hm
      have hφL : φ w ∈ subgroupLanguage H :=
        mem_subgroupLanguage_iff.mpr
          ⟨FreeGroup.isReduced_toWord, by rw [FreeGroup.mk_toWord]; exact hy_mem⟩
      have hnorm_w : FreeGroup.norm (FreeGroup.mk w) = n := by
        change (FreeGroup.mk w).toWord.length = n
        rw [FreeGroup.toWord_mk, hred.reduce_eq, hwlen]
      have hlen_ub : (φ w).length ≤ n + C := by
        change FreeGroup.norm (g⁻¹ * FreeGroup.mk w * g) ≤ n + C
        have h1 := (FreeGroup.norm_mul_le (g⁻¹ * FreeGroup.mk w) g).trans
          (Nat.add_le_add_right (FreeGroup.norm_mul_le g⁻¹ (FreeGroup.mk w)) _)
        rw [FreeGroup.norm_inv_eq, hnorm_w] at h1
        dsimp only [C]; omega
      have hlen_lb : n - C ≤ (φ w).length := by
        have hmk_eq : FreeGroup.mk w = g * (g⁻¹ * FreeGroup.mk w * g) * g⁻¹ := by group
        have h1 : n ≤ FreeGroup.norm g + (φ w).length + FreeGroup.norm g⁻¹ := by
          rw [← hnorm_w, hmk_eq]
          exact (FreeGroup.norm_mul_le _ g⁻¹).trans
            (Nat.add_le_add_right (FreeGroup.norm_mul_le g _) _)
        rw [FreeGroup.norm_inv_eq] at h1
        dsimp only [C]; omega
      refine Finset.mem_biUnion.mpr ⟨(φ w).length - (n - C), ?_, ?_⟩
      · rw [Finset.mem_range]; omega
      · rw [Set.Finite.mem_toFinset]; exact ⟨hφL, by omega⟩
    have hφ_inj : Set.InjOn φ (hfin_S'.toFinset : Set (List (α × Bool))) := by
      intro w₁ hw₁ w₂ hw₂ heq
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hw₁ hw₂
      have hmk := congrArg FreeGroup.mk heq
      simp only [φ, FreeGroup.mk_toWord] at hmk
      have hmw : FreeGroup.mk w₁ = FreeGroup.mk w₂ := by
        have h1 : FreeGroup.mk w₁ = g * (g⁻¹ * FreeGroup.mk w₁ * g) * g⁻¹ := by group
        have h2 : FreeGroup.mk w₂ = g * (g⁻¹ * FreeGroup.mk w₂ * g) * g⁻¹ := by group
        rw [h1, hmk, ← h2]
      exact (mem_subgroupLanguage_iff.mp hw₁.1).1.eq_of_mk_eq
        (mem_subgroupLanguage_iff.mp hw₂.1).1 hmw
    have hcard_le : hfin_S'.toFinset.card ≤ T.card :=
      Finset.card_le_card_of_injOn φ hφ_mem hφ_inj
    have hT_le : T.card ≤
        ∑ i ∈ Finset.range (2 * C + 1), Language.wordCount (subgroupLanguage H) (n - C + i) := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ ↦ ?_)
      have hfin_i := Language.finite_words_of_length (subgroupLanguage H) (n - C + i)
      have _ := hfin_i.to_subtype
      have _ := Fintype.ofFinite {w | w ∈ subgroupLanguage H ∧ w.length = n - C + i}
      rw [Language.wordCount_def, Nat.card_eq_fintype_card, ← Set.Finite.card_toFinset hfin_i]
    obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := Finset.exists_max_image (Finset.range (2 * C + 1))
      (fun i ↦ Language.wordCount (subgroupLanguage H) (n - C + i))
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    have hi₀_lt := Finset.mem_range.mp hi₀_mem
    refine ⟨n - C + i₀, Nat.le_add_right _ _, by omega, ?_⟩
    have _ := hfin_S'.to_subtype
    have _ := Fintype.ofFinite S'
    rw [Language.wordCount_def, Nat.card_eq_fintype_card, ← Set.Finite.card_toFinset hfin_S']
    calc hfin_S'.toFinset.card
        ≤ ∑ i ∈ Finset.range (2 * C + 1),
            Language.wordCount (subgroupLanguage H) (n - C + i) := hcard_le.trans hT_le
      _ ≤ ∑ _ ∈ Finset.range (2 * C + 1),
            Language.wordCount (subgroupLanguage H) (n - C + i₀) :=
          Finset.sum_le_sum fun i hi ↦ hi₀_max i hi
      _ = (2 * C + 1) * Language.wordCount (subgroupLanguage H) (n - C + i₀) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [langEntropy_def, langEntropy_def]
  refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
  have hf_lim_nn : 0 ≤ Filter.limsup f Filter.atTop :=
    Filter.le_limsup_of_frequently_le (Filter.Frequently.of_forall hf_nn) hf_bdd
  let y' : ℝ := (Filter.limsup f Filter.atTop + y) / 2
  have hy'_lt : y' < y := by dsimp only [y']; linarith
  have hy'_pos : 0 < y' := by dsimp only [y']; linarith
  have hfy' : Filter.limsup f Filter.atTop < y' := by dsimp only [y']; linarith
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hfy' hf_bdd)
  let K_real : ℝ := (2 * C + 1 : ℕ)
  have hK_pos : 0 < K_real := by dsimp only [K_real]; positivity
  have htend_rhs : Filter.Tendsto
      (fun n : ℕ ↦ Real.log K_real / (n : ℝ) + (1 + (C : ℝ) / (n : ℝ)) * y')
      Filter.atTop (nhds y') := by
    have h1 : Filter.Tendsto
        (fun n : ℕ ↦ Real.log K_real / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto
        (fun n : ℕ ↦ 1 + (C : ℝ) / (n : ℝ)) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    simpa using h1.add (h2.mul_const y')
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (htend_rhs.eventually (eventually_lt_nhds hy'_lt))
  refine Filter.limsup_le_of_le hf'_cobdd
    (Filter.eventually_atTop.mpr ⟨max (N₁ + C + 1) N₂, fun n hn ↦ ?_⟩)
  have hn1 : N₁ + C + 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  obtain ⟨k, hk_lb, hk_ub, hwc⟩ := hwc_step n (by omega)
  by_cases hw0 : Language.wordCount (subgroupLanguage H') n = 0
  · rw [hw0, Nat.cast_zero, Real.log_zero, zero_div]
    exact (hy'_pos.trans hy'_lt).le
  · have hw_pos : (0 : ℝ) < Language.wordCount (subgroupLanguage H') n :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hw0)
    have hwk_nat : 0 < Language.wordCount (subgroupLanguage H) k :=
      Nat.pos_of_mul_pos_left (lt_of_lt_of_le (Nat.pos_of_ne_zero hw0) hwc)
    have hwk_pos : (0 : ℝ) < Language.wordCount (subgroupLanguage H) k :=
      Nat.cast_pos.mpr hwk_nat
    have hlog_le : Real.log (Language.wordCount (subgroupLanguage H') n : ℝ) ≤
        Real.log K_real + Real.log (Language.wordCount (subgroupLanguage H) k : ℝ) := by
      calc Real.log (Language.wordCount (subgroupLanguage H') n : ℝ)
          ≤ Real.log (K_real * (Language.wordCount (subgroupLanguage H) k : ℝ)) :=
            Real.log_le_log hw_pos (by dsimp only [K_real]; exact_mod_cast hwc)
        _ = Real.log K_real + Real.log (Language.wordCount (subgroupLanguage H) k : ℝ) :=
            Real.log_mul hK_pos.ne' hwk_pos.ne'
    have hfk : f k < y' := hN₁ k (by omega)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hlog_k : Real.log (Language.wordCount (subgroupLanguage H) k : ℝ) = (k : ℝ) * f k := by
      dsimp only [f]; field_simp [hk_pos.ne']
    have hk_real : (k : ℝ) ≤ (n : ℝ) + (C : ℝ) := by exact_mod_cast hk_ub
    have hprod_le : (k : ℝ) * f k ≤ ((n : ℝ) + (C : ℝ)) * y' :=
      (mul_le_mul_of_nonneg_right hk_real (hf_nn k)).trans
        (mul_le_mul_of_nonneg_left hfk.le (by positivity))
    have hf'_bound : f' n ≤ Real.log K_real / (n : ℝ) + (1 + (C : ℝ) / (n : ℝ)) * y' := by
      calc f' n = Real.log (Language.wordCount (subgroupLanguage H') n : ℝ) / (n : ℝ) := rfl
        _ ≤ (Real.log K_real + Real.log (Language.wordCount (subgroupLanguage H) k : ℝ)) /
              (n : ℝ) := div_le_div_of_nonneg_right hlog_le hn_pos.le
        _ = Real.log K_real / (n : ℝ) + ((k : ℝ) * f k) / (n : ℝ) := by rw [hlog_k, add_div]
        _ ≤ Real.log K_real / (n : ℝ) + (((n : ℝ) + (C : ℝ)) * y') / (n : ℝ) := by gcongr
        _ = Real.log K_real / (n : ℝ) + (1 + (C : ℝ) / (n : ℝ)) * y' := by
            congr 1; field_simp [hn_pos.ne']
    exact (hf'_bound.trans_lt (hN₂ n hn2)).le

/-- **Remark §5.5 (L671, conjugacy invariance of entropy)**: Conjugating a subgroup `H` of a
finitely generated free group `FreeGroup α` by any `g : FreeGroup α` preserves the entropy of
`subgroupLanguage H`. -/
theorem langEntropy_conj [Finite α] (H : Subgroup (FreeGroup α)) (g : FreeGroup α) :
    langEntropy (subgroupLanguage (MulAut.conj g • H)) = langEntropy (subgroupLanguage H) := by
  refine le_antisymm (langEntropy_conj_le H g) ?_
  have hinv := langEntropy_conj_le (MulAut.conj g • H) g⁻¹
  simpa [← mul_smul, ← map_mul] using hinv

end SubgroupEntropy

/-! ### 2. Sink-Free Partial DFA Transfer Formula and Automaton Cogrowth (§6.2) -/

section CogrowthTransfer

private theorem evalFrom_eq_some_of_toNFA_path {α Q : Type*} {M : PartialDFA α Q} :
    ∀ {s q : Q} {w : List α}, M.toNFA.Path s q w → M.evalFrom s w = some q
  | _, _, [], NFA.Path.nil _ => rfl
  | s, q, a :: w, NFA.Path.cons r _ _ _ _ hr p => by
    rw [PartialDFA.mem_toNFA_step] at hr
    rw [PartialDFA.evalFrom_cons, hr, Option.bind_some]
    exact evalFrom_eq_some_of_toNFA_path p

private noncomputable def partialDFAPathOfEvalFrom {α Q : Type*} (M : PartialDFA α Q) :
    ∀ {s q : Q} {w : List α}, M.evalFrom s w = some q → M.toNFA.Path s q w
  | s, q, [], h => by
    rw [PartialDFA.evalFrom_nil, Option.some.injEq] at h; subst h; exact NFA.Path.nil s
  | s, q, a :: w, h => by
    rw [PartialDFA.evalFrom_cons, Option.bind_eq_some_iff] at h
    have hex : ∃ r, M.step s a = some r ∧ M.evalFrom r w = some q := h
    let r := Classical.choose hex
    have hspec := Classical.choose_spec hex
    exact NFA.Path.cons r s q a w ((M.mem_toNFA_step s r a).mpr hspec.1)
      (partialDFAPathOfEvalFrom M hspec.2)

private theorem wordCount_partialDFA_accepts {α Q : Type*}
    [Fintype α] [Fintype Q] [DecidableEq Q] (M : PartialDFA α Q) (n : ℕ) :
    Language.wordCount M.toNFA.accepts n =
      ∑ q : Q,
        (by
          classical
          exact if q ∈ M.accept then ((nfaAdjMatrixNat M.toNFA) ^ n) M.start q else 0) := by
  classical
  let e : {w : List α | w ∈ M.toNFA.accepts ∧ w.length = n} ≃
      Σ q : {q : Q // q ∈ M.accept},
        Σ w : {w : List α // w.length = n}, M.toNFA.Path M.start q.1 w.1 :=
    { toFun := fun ⟨w, hw, hlen⟩ ↦ by
        have hex : ∃ q ∈ M.accept, M.evalFrom M.start w = some q := by
          simpa [NFA.mem_accepts, PartialDFA.toNFA_evalFrom_singleton] using hw
        let q := Classical.choose hex
        have hspec := Classical.choose_spec hex
        exact ⟨⟨q, hspec.1⟩, ⟨w, hlen⟩, partialDFAPathOfEvalFrom M hspec.2⟩
      invFun := fun ⟨⟨q, hq⟩, ⟨w, hlen⟩, p⟩ ↦
        ⟨w, (NFA.accepts_iff_exists_path).mpr
          ⟨M.start, M.toNFA_start.symm ▸ rfl, q, M.toNFA_accept.symm ▸ hq, ⟨p⟩⟩, hlen⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨q, hq⟩, ⟨w, hlen⟩, p⟩ ↦ by
        have hev : M.evalFrom M.start w = some q := evalFrom_eq_some_of_toNFA_path p
        have hex : ∃ q' ∈ M.accept, M.evalFrom M.start w = some q' := ⟨q, hq, hev⟩
        have hq_eq : Classical.choose hex = q :=
          Option.some.inj ((Classical.choose_spec hex).2.symm.trans hev)
        have hdet : ∀ s a, (M.toNFA.step s a).Subsingleton :=
          (nfaIsDeterministic_def M.toNFA).mp M.toNFA_isDeterministic
        have hsub : ∀ (q' : Q) (hq' : q' ∈ M.accept) (heq : q' = q)
            (p' : M.toNFA.Path M.start q' w),
            (⟨⟨q', hq'⟩, ⟨w, hlen⟩, p'⟩ :
              Σ r : {r : Q // r ∈ M.accept},
                Σ u : {u : List α // u.length = n}, M.toNFA.Path M.start r.1 u.1) =
              ⟨⟨q, hq⟩, ⟨w, hlen⟩, p⟩ := by
          intro q' hq' heq p'
          subst heq
          refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl ?_))
          exact (Sigma.mk.inj_iff.mp
            (nfaPath_subsingleton_of_isDeterministic hdet M.start q' q' w p' p)).2
        exact hsub (Classical.choose hex) (Classical.choose_spec hex).1 hq_eq _ }
  have _ : ∀ (q : {q : Q // q ∈ M.accept}) (w : {w : List α // w.length = n}),
      Finite (M.toNFA.Path M.start q.1 w.1) :=
    fun q w ↦ nfaPath_finite M.toNFA w.1 M.start q.1
  have _ : Finite {w : List α // w.length = n} :=
    (Language.finite_words_of_length (⊤ : Language α) n).to_subtype.of_injective
      (fun ⟨w, hw⟩ ↦ ⟨w, trivial, hw⟩) fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl
  rw [Language.wordCount_def, Nat.card_congr e, Nat.card_sigma]
  simp_rw [← nfaAdjMatrixNat_pow_apply M.toNFA n M.start _]
  rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ M.accept)) (fun _ ↦ by simp)]
  simp [Finset.sum_filter]

/-- Generating series of a finite `PartialDFA α Q` coerced to `ℚ⟦X⟧` equals the sum of walk
generating series from `M.start` to each `q ∈ M.accept` (without adding an extra sink state). -/
theorem generatingSeries_partialDFA_eq_sum_walkSeries {α Q : Type*}
    [Fintype α] [Fintype Q] [DecidableEq Q] (M : PartialDFA α Q) :
    PowerSeries.map (Nat.castRingHom ℚ) (Language.generatingSeries M.toNFA.accepts) =
      ∑ q : Q,
        (by
          classical
          exact if q ∈ M.accept then walkSeries (nfaAdjMatrixInt M.toNFA) M.start q else 0) := by
  classical
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map, Language.coeff_generatingSeries, wordCount_partialDFA_accepts M n,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hq : q ∈ M.accept <;> simp [hq, nfaAdjMatrixInt_pow_apply]

/-- Sink-free matrix transfer formula for a finite `PartialDFA α Q`:
`generatingSeries M.toNFA.accepts` over `ℚ⟦X⟧` equals `i ⬝ᵥ (walkMatrix A *ᵥ f)`. -/
theorem generatingSeries_partialDFA_eq_dotProduct_walkMatrix {α Q : Type*}
    [Fintype α] [Fintype Q] [DecidableEq Q] (M : PartialDFA α Q) :
    let initVec : Q → PowerSeries ℚ := Pi.single M.start 1
    let finalVec : Q → PowerSeries ℚ := fun q ↦ by classical exact if q ∈ M.accept then 1 else 0
    PowerSeries.map (Nat.castRingHom ℚ) (Language.generatingSeries M.toNFA.accepts) =
      initVec ⬝ᵥ (walkMatrix (nfaAdjMatrixInt M.toNFA) *ᵥ finalVec) := by
  classical
  intro initVec finalVec
  rw [generatingSeries_partialDFA_eq_sum_walkSeries M, dotProduct]
  simp only [initVec, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.mulVec, dotProduct, walkMatrix_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hq : q ∈ M.accept <;> simp [finalVec, hq]

/-- **Proposition `pro:cogrow_from_auto` (§6.2, Eq. `transfer`, L803–811)**: On the sink-free
state space `CoreDState H` of $\mathcal{D}_H$, the rational cogrowth generating series
`ratCogrowthSeries H` equals `initVec ⬝ᵥ (walkMatrix (nfaAdjMatrixInt (coreDNFA H)) *ᵥ finalVec)`.
-/
theorem prop_cogrow_from_auto {α : Type*} [Fintype α] [DecidableEq α]
    (H : Subgroup (FreeGroup α)) [Fintype (CoreDState H)] [DecidableEq (CoreDState H)] :
    let initVec : CoreDState H → PowerSeries ℚ := Pi.single (CoreDState.mk_start H) 1
    let finalVec : CoreDState H → PowerSeries ℚ := fun q ↦
      by classical exact if q.val.1 = H.subgroupGraph.base then 1 else 0
    ratCogrowthSeries H =
      initVec ⬝ᵥ (walkMatrix (nfaAdjMatrixInt (coreDNFA H)) *ᵥ finalVec) := by
  classical
  have h := generatingSeries_partialDFA_eq_dotProduct_walkMatrix (coreDPartialDFA H)
  have hacc : (coreDPartialDFA H).toNFA.accepts = subgroupLanguage H :=
    (coreDNFA_def H).symm ▸ coreDNFA_accepts_eq H
  rw [ratCogrowthSeries_def, cogrowthSeries_def, ← hacc]
  simpa [coreDNFA_def, coreDPartialDFA_start, mem_coreDPartialDFA_accept_iff] using h

/-- Polynomial determinant/adjugate form of Proposition `pro:cogrow_from_auto` (§6.2) via
Stanley's Theorem 4.7.2 (`stanley_4_7_2`). -/
theorem prop_cogrow_from_auto_det_mul {α : Type*} [Fintype α] [DecidableEq α]
    (H : Subgroup (FreeGroup α)) [Fintype (CoreDState H)] [DecidableEq (CoreDState H)] :
    let MQ : Matrix (CoreDState H) (CoreDState H) ℚ :=
      (nfaAdjMatrixInt (coreDNFA H)).map (algebraMap ℤ ℚ)
    let A : Matrix (CoreDState H) (CoreDState H) (Polynomial ℚ) :=
      1 - (Polynomial.X : Polynomial ℚ) • MQ.map Polynomial.C
    ((A.det : Polynomial ℚ) : PowerSeries ℚ) * ratCogrowthSeries H =
      (((∑ q : CoreDState H,
        by
          classical
          exact if q.val.1 = H.subgroupGraph.base then
            A.adjugate (CoreDState.mk_start H) q else 0) : Polynomial ℚ) : PowerSeries ℚ) := by
  classical
  intro MQ A
  have hsum := generatingSeries_partialDFA_eq_sum_walkSeries (coreDPartialDFA H)
  have hacc : (coreDPartialDFA H).toNFA.accepts = subgroupLanguage H :=
    (coreDNFA_def H).symm ▸ coreDNFA_accepts_eq H
  have hcog : ratCogrowthSeries H = ∑ q : CoreDState H,
      if q.val.1 = H.subgroupGraph.base then
        walkSeries (nfaAdjMatrixInt (coreDNFA H)) (CoreDState.mk_start H) q else 0 := by
    rw [ratCogrowthSeries_def, cogrowthSeries_def, ← hacc]
    simpa [coreDNFA_def, coreDPartialDFA_start, mem_coreDPartialDFA_accept_iff] using hsum
  let ι_ps : Polynomial ℚ →+* PowerSeries ℚ := Polynomial.coeToPowerSeries.ringHom
  change ι_ps A.det * ratCogrowthSeries H =
    ι_ps (∑ q : CoreDState H,
      if q.val.1 = H.subgroupGraph.base then A.adjugate (CoreDState.mk_start H) q else 0)
  rw [hcog, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hq : q.val.1 = H.subgroupGraph.base
  · simp only [hq, ite_true]
    exact stanley_4_7_2 (nfaAdjMatrixInt (coreDNFA H)) (CoreDState.mk_start H) q
  · simp [hq, ι_ps]

/-- Combining Remark `growth_rate=log_entropy` (`growthRate_eq_exp_langEntropy`) with Theorem
`thm-on-computing-entropy` yields `growthRate H = (nfaAdjMatrixReal (hatDNFA H)).perronRoot` for
every conjugacy-reduced non-cyclic subgroup `H ≤ FreeGroup α` with finite `CoreDHatState H`. -/
theorem growthRate_eq_perronRoot {α : Type*} [Fintype α]
    {H : Subgroup (FreeGroup α)} [Fintype (CoreDHatState H)]
    (hcr : IsConjugacyReduced H) (hncyc : ¬ IsCyclic H) :
    growthRate H = (nfaAdjMatrixReal (hatDNFA H)).perronRoot := by
  have hpos := (perronRoot_hatDNFA_isMaxEigenvalue hcr hncyc).1
  rw [growthRate_eq_exp_langEntropy H hcr.ne_bot, thm_on_computing_entropy hcr hncyc,
    Real.exp_log hpos]

end CogrowthTransfer

end Papers.arxiv_2106_11552
