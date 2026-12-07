module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew de Brecht, "Constructing the space
   of valuations of a quasi-Polish space as a space of ideals", arXiv:2106.15780 (v2),
   https://arxiv.org/abs/2106.15780. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_15780.IdealValuation
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Main Homeomorphism, Quasi-Polish Closure, and Errata Witnesses

This module proves that `fV` and `gV` are mutually inverse homeomorphisms between
`ValuationSpace (IdealSpace r)` and `IdealSpace (precV r)` for any countable type `α` and
transitive relation `r : α → α → Prop`, derives the remark cover formula for `gV`, deduces that
the space of valuations on any quasi-Polish space is again quasi-Polish, exhibits non-vacuity
witnesses on `IdealSpace.parityLt`, and gives compiling counterexamples and sharp repairs for two
proof-step discrepancies in `arXiv:2106.15780v2`, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_15780.gV_fV`, `Papers.arxiv_2106_15780.fV_gV`: mutual inverse
  identities for `fV` and `gV`.
- `Papers.arxiv_2106_15780.valuationHomeomorphIdealSpace`,
  `Papers.arxiv_2106_15780.valuationHomeomorphIdealSpace_def`,
  `Papers.arxiv_2106_15780.valuationHomeomorphIdealSpace_apply`,
  `Papers.arxiv_2106_15780.valuationHomeomorphIdealSpace_symm_apply`: canonical homeomorphism
  `ValuationSpace (IdealSpace r) ≃ₜ IdealSpace (precV r)` and its evaluation API.
- `Papers.arxiv_2106_15780.gV_apply_eq_sSup_of_eq_biUnion`: supremum formula for `gV r hr I U`
  relative to any open-cover family `A` with `U = ⋃ a ∈ A, IdealSpace.basicSet r a`.
- `Papers.arxiv_2106_15780.isQuasiPolishSpace_valuationSpace`,
  `Papers.arxiv_2106_15780.instIsQuasiPolishSpaceValuationSpace`: closure of quasi-Polish spaces
  under taking the space of valuations.
- `Papers.arxiv_2106_15780.parityEvenIdeal`,
  `Papers.arxiv_2106_15780.nontrivial_valuationSpace_idealSpace_parityLt`,
  `Papers.arxiv_2106_15780.nontrivial_idealSpace_precV_parityLt`,
  `Papers.arxiv_2106_15780.witness_main_homeomorph_dirac`: non-degenerate witnesses on
  `IdealSpace.parityLt`.
- `Papers.arxiv_2106_15780.erratum_line299_nonmaximal_counterexample`,
  `Papers.arxiv_2106_15780.erratum_line299_repaired_maximal_diff_lt_top`,
  `Papers.arxiv_2106_15780.erratum_line363_inclusion_counterexample`,
  `Papers.arxiv_2106_15780.erratum_line363_repaired`: formal counterexamples and sharp repairs
  for the two proof-step discrepancies in `arXiv:2106.15780v2`.

## Source correspondence

- Source preprint: Matthew de Brecht, "Constructing the space of valuations of a quasi-Polish
  space as a space of ideals", `arXiv:2106.15780v2`.
- `Arxiv_Valuations.tex`, `` (lines 346–373): `gV_fV`, `fV_gV`,
  `valuationHomeomorphIdealSpace`.
- `Arxiv_Valuations.tex`, Remark (lines 375–378): `gV_apply_eq_sSup_of_eq_biUnion`.
- `Arxiv_Valuations.tex`, Section 1 Corollary (line 82): `isQuasiPolishSpace_valuationSpace`,
  `instIsQuasiPolishSpaceValuationSpace`.

## Formalization Notes

- In `Arxiv_Valuations.tex` (`arXiv:2106.15780v2`, line 299), the directedness proof for
  $f_V(\nu)$ handles the case where some $G \in P$ satisfies $\nu(U_G) = \infty$ by applying (5)
  (`\ref{form:sum3}`), which assumes $h(G) \neq \emptyset$. However, line 246 sets
  $h(G) = \emptyset$ whenever $\nu(U_G) = \nu(V_G)$, which occurs if a non-maximal $G \in P$
  satisfies $\nu(V_G) = \infty$ as well (`erratum_line299_nonmaximal_counterexample`). Choosing
  $G_0 \in P$ of maximum cardinality among those $G \in P$ with $\nu(U_G) = \infty$ forces
  $\nu(V_{G_0}) < \infty = \nu(U_{G_0})$, so $h(G_0) \neq \emptyset$ and (5) applies
  (`erratum_line299_repaired_maximal_diff_lt_top`).
- In `Arxiv_Valuations.tex` (`arXiv:2106.15780v2`, line 363), the proof of $I \subseteq f_V(g_V(I))$
  chooses $s \in I$ with $r \prec_V s$ and $\mathrm{dom}(r) \prec_U \mathrm{dom}(s)$ and claims
  for every non-empty $F \subseteq \mathrm{dom}(r)$ that
  $\bigcup_{c \in \mathrm{dom}(s)} [c]_{\prec} \subseteq \bigcup_{b \in F} [b]_{\prec}$. This
  inclusion need not hold when $F \subsetneq \mathrm{dom}(r)$
  (`erratum_line363_inclusion_counterexample`). Restricting $s$ to
  $\{c \mid \exists b \in F,\, b \prec c\}$ yields an element $t_F \in I$ satisfying both the
  required basic-open inclusion and $\sum_{b \in F} r(b) < \sum_{c \in \mathrm{dom}(t_F)} t_F(c)$
  (`erratum_line363_repaired`).
-/

public section

noncomputable section

open Filter Function Set Topology TopologicalSpace
open scoped ENNReal NNRat

namespace Papers.arxiv_2106_15780

/-! ### Casting and order helpers -/

section Helpers

private lemma nnrat_cast_sum_ennreal {ι : Type*} (s : Finset ι) (f : ι → ℚ≥0) :
    (∑ i ∈ s, (f i : ℝ≥0∞)) = ((∑ i ∈ s, f i : ℚ≥0) : ℝ≥0∞) := by
  rw [← ENNReal.coe_nnratCast, NNRat.cast_sum, ENNReal.ofNNReal_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.coe_nnratCast]

private lemma nnrat_cast_lt_ennreal {p q : ℚ≥0} : (p : ℝ≥0∞) < (q : ℝ≥0∞) ↔ p < q := by
  rw [← ENNReal.coe_nnratCast p, ← ENNReal.coe_nnratCast q, ENNReal.coe_lt_coe, NNRat.cast_lt]

private lemma nnrat_cast_le_ennreal {p q : ℚ≥0} : (p : ℝ≥0∞) ≤ (q : ℝ≥0∞) ↔ p ≤ q := by
  rw [← ENNReal.coe_nnratCast p, ← ENNReal.coe_nnratCast q, ENNReal.coe_le_coe, NNRat.cast_le]

private lemma nnrat_cast_eq_ofReal (q : ℚ≥0) :
    (q : ℝ≥0∞) = ENNReal.ofReal (q : ℝ) := by
  rw [← ENNReal.coe_nnratCast, ← ENNReal.ofReal_coe_nnreal]
  rfl

private lemma finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.add_apply, ih]

private lemma ennreal_sum_lt_sum_of_nonempty {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → ℝ≥0∞} (hfg : ∀ i ∈ s, f i < g i) : (∑ i ∈ s, f i) < ∑ i ∈ s, g i := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp [hfg a (Finset.mem_singleton_self a)]
  | @cons a s ha hs ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact ENNReal.add_lt_add (hfg a (Finset.mem_cons_self a s))
      (ih fun i hi ↦ hfg i (Finset.mem_cons_of_mem hi))

private lemma ennreal_le_of_forall_nnrat_lt {x y : ℝ≥0∞}
    (h : ∀ q : ℚ≥0, (q : ℝ≥0∞) < x → (q : ℝ≥0∞) ≤ y) : x ≤ y := by
  by_contra hlt
  rw [not_le] at hlt
  have hy_ne_top : y ≠ ⊤ := hlt.ne_top
  by_cases hx_top : x = ⊤
  · obtain ⟨q, hqy⟩ := exists_rat_gt y.toReal
    have hq_nn : (0 : ℚ) ≤ q := Rat.cast_nonneg.mp (ENNReal.toReal_nonneg.trans hqy.le)
    let q' : ℚ≥0 := ⟨q, hq_nn⟩
    have hq'_lt : (q' : ℝ≥0∞) < x := by
      rw [hx_top, ← ENNReal.coe_nnratCast]
      exact ENNReal.coe_lt_top
    have hle : (q' : ℝ≥0∞) ≤ y := h q' hq'_lt
    have hy_lt : y < (q' : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hy_ne_top, nnrat_cast_eq_ofReal q',
        ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast ENNReal.toReal_nonneg.trans_lt hqy)]
      exact_mod_cast hqy
    exact lt_irrefl y (hy_lt.trans_le hle)
  · have hyx : y.toReal < x.toReal := ENNReal.toReal_strict_mono hx_top hlt
    obtain ⟨q, hqy, hqx⟩ := exists_rat_btwn hyx
    have hq_nn : (0 : ℚ) ≤ q := Rat.cast_nonneg.mp (ENNReal.toReal_nonneg.trans hqy.le)
    let q' : ℚ≥0 := ⟨q, hq_nn⟩
    have hq'_lt : (q' : ℝ≥0∞) < x := by
      rw [← ENNReal.ofReal_toReal hx_top, nnrat_cast_eq_ofReal q',
        ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast ENNReal.toReal_nonneg.trans_lt hyx)]
      exact_mod_cast hqx
    have hle : (q' : ℝ≥0∞) ≤ y := h q' hq'_lt
    have hy_lt : y < (q' : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hy_ne_top, nnrat_cast_eq_ofReal q',
        ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast ENNReal.toReal_nonneg.trans_lt hqy)]
      exact_mod_cast hqy
    exact lt_irrefl y (hy_lt.trans_le hle)

private lemma eq_singleton_of_nonempty_subset_single_support {α : Type*} {a : α} {q : ℚ≥0}
    (hq : q ≠ 0) {F : Finset α} (hF : F.Nonempty) (hFs : F ⊆ (Finsupp.single a q).support) :
    F = {a} := by
  rw [Finsupp.support_single a hq, Finset.subset_singleton_iff] at hFs
  rcases hFs with rfl | hF_eq
  · exact absurd rfl hF.ne_empty
  · exact hF_eq

private lemma mem_finset_sup_opens_iff {X : Type*} [TopologicalSpace X] {ι : Type*}
    {s : Finset ι} {f : ι → Opens X} {x : X} : x ∈ s.sup f ↔ ∃ i ∈ s, x ∈ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.sup_insert, Opens.mem_sup, ih]
    constructor
    · rintro (hx | ⟨i, his, hxi⟩)
      · exact ⟨a, Finset.mem_insert_self a s, hx⟩
      · exact ⟨i, Finset.mem_insert_of_mem his, hxi⟩
    · rintro ⟨i, hi, hxi⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact Or.inl hxi
      · exact Or.inr ⟨i, his, hxi⟩

end Helpers

/-! ### Main homeomorphism theorem -/

section MainTheorem

private lemma exists_finset_lt_val_of_lt_open {α : Type*} {r : α → α → Prop}
    (ν : ValuationSpace (IdealSpace r)) {U : Opens (IdealSpace r)} {q : ℚ≥0}
    (hq : (q : ℝ≥0∞) < ν U) :
    ∃ F : Finset α, (∀ b ∈ F, IdealSpace.basicOpen r b ≤ U) ∧
      (q : ℝ≥0∞) < ν (F.sup (IdealSpace.basicOpen r)) := by
  let S : Set (Finset α) := {F : Finset α | ∀ b ∈ F, IdealSpace.basicOpen r b ≤ U}
  let idx := S
  let f : idx → Opens (IdealSpace r) := fun F ↦ F.1.sup (IdealSpace.basicOpen r)
  have : Nonempty idx := ⟨⟨∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩⟩
  have hf_dir : Directed (· ≤ ·) f := fun F₁ F₂ ↦ by
    classical
    refine ⟨⟨F₁.1 ∪ F₂.1, fun b hb ↦ ?_⟩,
      Finset.sup_mono Finset.subset_union_left, Finset.sup_mono Finset.subset_union_right⟩
    rcases Finset.mem_union.mp hb with hb₁ | hb₂
    · exact F₁.2 b hb₁
    · exact F₂.2 b hb₂
  have hU_eq : U = ⨆ F : idx, f F := by
    refine le_antisymm ?_ (iSup_le fun F ↦ Finset.sup_le F.2)
    intro I hIU
    obtain ⟨b, hbI, hbU⟩ := IdealSpace.mem_nhds_iff_exists_basicSet.mp (U.isOpen.mem_nhds hIU)
    have hb_le : IdealSpace.basicOpen r b ≤ U := fun J hJ ↦
      hbU (IdealSpace.mem_basicSet_iff.mpr (IdealSpace.mem_basicOpen_iff.mp hJ))
    let Fb : idx := ⟨{b}, fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact hb_le⟩
    refine Opens.mem_iSup.mpr ⟨Fb, ?_⟩
    exact mem_finset_sup_basicOpen_iff.mpr ⟨b, Finset.mem_singleton_self b, hbI⟩
  have hν_eq : ν U = ⨆ F : idx, ν (f F) := by
    rw [hU_eq]
    exact ν.map_iSup_eq_iSup hf_dir
  rw [hν_eq] at hq
  obtain ⟨F, hFq⟩ := lt_iSup_iff.mp hq
  exact ⟨F.1, F.2, hFq⟩

private lemma exists_fV_above_of_lt_finset_sup {α : Type*} [Countable α] {r : α → α → Prop}
    (hr : IsTrans α r) (ν : ValuationSpace (IdealSpace r)) {U : Opens (IdealSpace r)}
    {q : ℚ≥0} {F : Finset α} (hFU : ∀ b ∈ F, IdealSpace.basicOpen r b ≤ U)
    (hqF : (q : ℝ≥0∞) < ν (F.sup (IdealSpace.basicOpen r))) :
    ∃ s ∈ fV r hr ν, (∀ c ∈ s.support, IdealSpace.basicOpen r c ≤ U) ∧
      (q : ℝ≥0∞) < ∑ c ∈ s.support, (s c : ℝ≥0∞) := by
  classical
  have hFne : F.Nonempty := by
    by_contra hFe
    rw [Finset.not_nonempty_iff_eq_empty.mp hFe, Finset.sup_empty, ν.map_bot] at hqF
    exact not_lt_zero hqF
  by_cases htop : ∃ b ∈ F, ν (IdealSpace.basicOpen r b) = ⊤
  · obtain ⟨b, hbF, hb_top⟩ := htop
    let s : α →₀ ℚ≥0 := Finsupp.single b (q + 1)
    have hq1_ne : q + 1 ≠ 0 := by positivity
    have hs_supp : s.support = {b} := Finsupp.support_single b hq1_ne
    refine ⟨s, ?_, fun c hc ↦ ?_, ?_⟩
    · rw [mem_fV_iff]
      intro G hG hGs
      have hG_eq : G = {b} := eq_singleton_of_nonempty_subset_single_support hq1_ne hG hGs
      subst hG_eq
      rw [Finset.sum_singleton, Finset.sup_singleton, hb_top]
      simp only [s, Finsupp.single_eq_same, ← ENNReal.coe_nnratCast]
      exact ENNReal.coe_lt_top
    · rw [hs_supp, Finset.mem_singleton] at hc
      exact hc ▸ hFU b hbF
    · rw [hs_supp, Finset.sum_singleton]
      simp only [s, Finsupp.single_eq_same]
      exact nnrat_cast_lt_ennreal.mpr (lt_add_one q)
  · push Not at htop
    have hF_fin : ∀ b ∈ F, ν (IdealSpace.basicOpen r b) < ⊤ :=
      fun b hb ↦ lt_top_iff_ne_top.mpr (htop b hb)
    let n : ℕ := F.card
    let e : Fin n ≃ F := F.equivFin.symm
    obtain ⟨b₀, _⟩ := hFne
    let bSeq : ℕ → α := fun i ↦ if hi : i < n then (e ⟨i, hi⟩).1 else b₀
    let A : ℕ → Opens (IdealSpace r) := fun i ↦ IdealSpace.basicOpen r (bSeq i)
    let T : Finset ℕ := Finset.range n
    have hbSeq_mem : ∀ i ∈ T, bSeq i ∈ F := fun i hi ↦ by
      have hi_lt : i < n := Finset.mem_range.mp hi
      dsimp only [bSeq]
      split_ifs
      exact (e ⟨i, hi_lt⟩).2
    have hbSeq_inj : ∀ i ∈ T, ∀ j ∈ T, bSeq i = bSeq j → i = j := fun i hi j hj hEq ↦ by
      have hi_lt : i < n := Finset.mem_range.mp hi
      have hj_lt : j < n := Finset.mem_range.mp hj
      dsimp only [bSeq] at hEq
      split_ifs at hEq
      have he_eq : e ⟨i, hi_lt⟩ = e ⟨j, hj_lt⟩ := Subtype.ext hEq
      have hfin : (⟨i, hi_lt⟩ : Fin n) = ⟨j, hj_lt⟩ := e.injective he_eq
      exact congrArg Fin.val hfin
    have hT_img : T.image bSeq = F := by
      ext b
      simp only [Finset.mem_image, T, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hbSeq_mem i (Finset.mem_range.mpr hi)
      · intro hbF
        let k := F.equivFin ⟨b, hbF⟩
        refine ⟨k.1, k.2, ?_⟩
        dsimp only [bSeq]
        split_ifs with hk
        · exact congrArg Subtype.val (F.equivFin.symm_apply_apply ⟨b, hbF⟩)
        · exact False.elim (hk k.2)
    have hT_sup : T.sup A = F.sup (IdealSpace.basicOpen r) := by
      rw [← hT_img, Finset.sup_image]
      rfl
    have hA_fin : ∀ i ∈ T, ν (A i) < ⊤ := fun i hi ↦ hF_fin (bSeq i) (hbSeq_mem i hi)
    let m : ℕ → ℝ≥0∞ := fun i ↦ ν (A i) - ν (A i ⊓ ((T.filter (· < i)).sup A ⊔ ⊥))
    have hsum_m : (∑ i ∈ T, m i) = ν (F.sup (IdealSpace.basicOpen r)) := by
      have h := sum_sub_inf_sup_eq_sub ν A ⊥ T (by simp) hA_fin
      simpa [m, hT_sup] using h
    have hm_fin : ∀ i ∈ T, m i < ⊤ := fun i hi ↦ tsub_le_self.trans_lt (hA_fin i hi)
    let G : Finset ℕ := T.filter (fun i ↦ 0 < m i)
    have hsum_G : (∑ i ∈ G, m i) = ∑ i ∈ T, m i := by
      rw [← Finset.sum_filter_add_sum_filter_not T (fun i ↦ 0 < m i)]
      have hzero : (∑ i ∈ T.filter (fun i ↦ ¬ 0 < m i), m i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦
          le_antisymm (le_of_not_gt (Finset.mem_filter.mp hi).2) zero_le
      rw [hzero, add_zero]
    have hqG : (q : ℝ≥0∞) < ∑ i ∈ G, m i := hsum_G ▸ hsum_m ▸ hqF
    have hG_fin : ∀ i ∈ G, m i ≠ ⊤ := fun i hi ↦ (hm_fin i (Finset.mem_filter.mp hi).1).ne
    have hSm_eq : (∑ i ∈ G, m i) = ENNReal.ofReal (∑ i ∈ G, (m i).toReal) := by
      rw [← ENNReal.toReal_sum hG_fin, ENNReal.ofReal_toReal (ENNReal.sum_lt_top.mpr fun i hi ↦
        (hm_fin i (Finset.mem_filter.mp hi).1)).ne]
    let Sm : ℝ := ∑ i ∈ G, (m i).toReal
    have hq_Sm : (q : ℝ) < Sm := by
      have hlt : ENNReal.ofReal (q : ℝ) < ENNReal.ofReal Sm := by
        rw [← nnrat_cast_eq_ofReal, ← hSm_eq]
        exact hqG
      have hSm_pos : 0 < Sm := by
        have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal Sm :=
          (bot_le : (0 : ℝ≥0∞) ≤ (q : ℝ≥0∞)).trans_lt (hSm_eq ▸ hqG)
        exact ENNReal.ofReal_pos.mp hpos
      exact (ENNReal.ofReal_lt_ofReal_iff hSm_pos).mp hlt
    have hSm_pos : 0 < Sm := (Rat.cast_nonneg.mpr q.2).trans_lt hq_Sm
    let t : ℝ := ((q : ℝ) / Sm + 1) / 2
    have hq_div_lt : (q : ℝ) / Sm < 1 := (div_lt_one hSm_pos).mpr hq_Sm
    have ht_pos : 0 < t := by
      have h0 : 0 ≤ (q : ℝ) / Sm := div_nonneg (Rat.cast_nonneg.mpr q.2) hSm_pos.le
      dsimp only [t]; linarith
    have ht_lt : t < 1 := by dsimp only [t]; linarith
    have hq_lt_tSm : (q : ℝ) < t * Sm := by
      have hlt : (q : ℝ) / Sm < t := by dsimp only [t]; linarith
      exact (div_lt_iff₀ hSm_pos).mp hlt
    have hG_ne : G.Nonempty := by
      by_contra hGe
      rw [Finset.not_nonempty_iff_eq_empty.mp hGe, Finset.sum_empty] at hqG
      exact not_lt_zero hqG
    have hr_ex : ∀ i : ℕ, ∃ r' : ℚ≥0, i ∈ G →
        0 < r' ∧ t * (m i).toReal < (r' : ℝ) ∧ (r' : ℝ≥0∞) < m i := by
      intro i
      by_cases hi : i ∈ G
      · have hmi_pos : 0 < m i := (Finset.mem_filter.mp hi).2
        have hmi_real_pos : 0 < (m i).toReal := ENNReal.toReal_pos hmi_pos.ne' (hG_fin i hi)
        have hmul_lt : t * (m i).toReal < (m i).toReal := mul_lt_of_lt_one_left hmi_real_pos ht_lt
        obtain ⟨ri, hri_lo, hri_hi⟩ := exists_rat_btwn hmul_lt
        have hri_pos : 0 < ri := by
          have h0 : 0 < t * (m i).toReal := mul_pos ht_pos hmi_real_pos
          exact_mod_cast h0.trans hri_lo
        let r' : ℚ≥0 := ⟨ri, hri_pos.le⟩
        refine ⟨r', fun _ ↦ ⟨Rat.cast_pos.mp (by exact_mod_cast hri_pos), hri_lo, ?_⟩⟩
        rw [← ENNReal.ofReal_toReal (hG_fin i hi), nnrat_cast_eq_ofReal r',
          ENNReal.ofReal_lt_ofReal_iff hmi_real_pos]
        exact hri_hi
      · exact ⟨0, fun h ↦ False.elim (hi h)⟩
    choose r' hr'_spec using hr_ex
    let s : α →₀ ℚ≥0 := ∑ i ∈ G, Finsupp.single (bSeq i) (r' i)
    have hG_inj : ∀ i ∈ G, ∀ j ∈ G, bSeq i = bSeq j → i = j :=
      fun i hi j hj ↦ hbSeq_inj i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
    have hs_apply : ∀ i ∈ G, s (bSeq i) = r' i := fun i hi ↦ by
      dsimp only [s]
      rw [finsupp_finset_sum_apply, Finset.sum_eq_single_of_mem i hi]
      · exact Finsupp.single_eq_same
      · exact fun j hj hji ↦ Finsupp.single_eq_of_ne fun hEq ↦ hji (hG_inj j hj i hi hEq.symm)
    have hs_supp : s.support = G.image bSeq := by
      ext c
      simp only [Finsupp.mem_support_iff, Finset.mem_image]
      constructor
      · intro hne
        dsimp only [s] at hne
        rw [finsupp_finset_sum_apply] at hne
        obtain ⟨i, hi, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        refine ⟨i, hi, by_contra fun hne' ↦ hi_ne (Finsupp.single_eq_of_ne (Ne.symm hne'))⟩
      · rintro ⟨i, hi, rfl⟩
        rw [hs_apply i hi]
        exact (hr'_spec i hi).1.ne'
    refine ⟨s, ?_, fun c hc ↦ ?_, ?_⟩
    · rw [mem_fV_iff]
      intro F' hF' hF's
      let J : Finset ℕ := G.filter (fun i ↦ bSeq i ∈ F')
      have hJ_ne : J.Nonempty := by
        obtain ⟨c, hcF'⟩ := hF'
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hs_supp ▸ hF's hcF')
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, hcF'⟩⟩
      have hJ_sub : J ⊆ T := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have hJ_bij : J.image bSeq = F' := by
        ext c
        simp only [Finset.mem_image, J, Finset.mem_filter]
        constructor
        · rintro ⟨i, ⟨_, hcF'⟩, rfl⟩; exact hcF'
        · intro hcF'
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hs_supp ▸ hF's hcF')
          exact ⟨i, ⟨hi, hcF'⟩, rfl⟩
      have hJ_sup : J.sup A = F'.sup (IdealSpace.basicOpen r) := by
        rw [← hJ_bij, Finset.sup_image]
        rfl
      have hsum_F' : (∑ c ∈ F', (s c : ℝ≥0∞)) = ∑ i ∈ J, (r' i : ℝ≥0∞) := by
        rw [← hJ_bij, Finset.sum_image fun i hi j hj hEq ↦
          hG_inj i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hEq]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [hs_apply i (Finset.mem_filter.mp hi).1]
      have hlt_m : (∑ i ∈ J, (r' i : ℝ≥0∞)) < ∑ i ∈ J, m i :=
        ennreal_sum_lt_sum_of_nonempty hJ_ne fun i hi ↦
          (hr'_spec i (Finset.mem_filter.mp hi).1).2.2
      have hm_bound : (∑ i ∈ J, m i) ≤ ν (J.sup A) - ν (J.sup A ⊓ ⊥) :=
        sum_sub_inf_sup_le_sub ν A ⊥ hJ_sub (by simp) hA_fin
      rw [hsum_F', ← hJ_sup]
      refine hlt_m.trans_le (hm_bound.trans_eq ?_)
      simp
    · have hcF : c ∈ F := hT_img ▸ (Finset.image_subset_image (Finset.filter_subset _ T))
        (hs_supp ▸ hc)
      exact hFU c hcF
    · have hsum_s : (∑ c ∈ s.support, (s c : ℝ≥0∞)) = ∑ i ∈ G, (r' i : ℝ≥0∞) := by
        rw [hs_supp, Finset.sum_image hG_inj]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [hs_apply i hi]
      rw [hsum_s, nnrat_cast_sum_ennreal, nnrat_cast_lt_ennreal]
      have hsum_real : (q : ℝ) < ∑ i ∈ G, (r' i : ℝ) := by
        calc
          (q : ℝ) < t * Sm := hq_lt_tSm
          _ = ∑ i ∈ G, t * (m i).toReal := by dsimp only [Sm]; rw [Finset.mul_sum]
          _ < ∑ i ∈ G, (r' i : ℝ) :=
            Finset.sum_lt_sum (fun i hi ↦ (hr'_spec i hi).2.1.le)
              (let ⟨i₀, hi₀⟩ := hG_ne; ⟨i₀, hi₀, (hr'_spec i₀ hi₀).2.1⟩)
      exact_mod_cast hsum_real

/-- Left inverse theorem: `gV r hr (fV r hr ν) = ν` for every valuation
`ν : ValuationSpace (IdealSpace r)`. -/
theorem gV_fV {α : Type*} [Countable α] {r : α → α → Prop} (hr : IsTrans α r)
    (ν : ValuationSpace (IdealSpace r)) : gV r hr (fV r hr ν) = ν := by
  ext U
  refine le_antisymm ?_ (ennreal_le_of_forall_nnrat_lt fun q hq ↦ ?_)
  · rw [gV_apply, gVFun_le_iff]
    intro s hs hsU
    rcases eq_or_ne s 0 with rfl | hs_ne
    · simp
    · have hsup : s.support.sup (IdealSpace.basicOpen r) ≤ U := Finset.sup_le hsU
      have hlt : (∑ b ∈ s.support, (s b : ℝ≥0∞)) < ν (s.support.sup (IdealSpace.basicOpen r)) :=
        (mem_fV_iff hr).mp hs s.support (Finsupp.support_nonempty_iff.mpr hs_ne) Finset.Subset.rfl
      exact (hlt.trans_le (ν.mono hsup)).le
  · obtain ⟨F, hFU, hqF⟩ := exists_finset_lt_val_of_lt_open ν hq
    obtain ⟨s, hs, hsU, hqs⟩ := exists_fV_above_of_lt_finset_sup hr ν hFU hqF
    rw [gV_apply]
    exact hqs.le.trans (le_gVFun hs hsU)

private lemma mem_fV_gV_of_mem {α : Type*} [Countable α] {r : α → α → Prop} (hr : IsTrans α r)
    {I : IdealSpace (precV r)} {r₀ : α →₀ ℚ≥0} (hr₀ : r₀ ∈ I) :
    r₀ ∈ fV r hr (gV r hr I) := by
  classical
  rw [mem_fV_iff]
  intro F hF hFr₀
  obtain ⟨t, htI, hr₀t, _⟩ := I.directed hr₀ hr₀
  let A : Set α := {c : α | ∃ b ∈ F, r b c}
  let s : α →₀ ℚ≥0 := restrict t A
  have hsI : s ∈ I := restrict_mem_of_mem htI A
  have hs_le : ∀ c ∈ s.support, IdealSpace.basicOpen r c ≤ F.sup (IdealSpace.basicOpen r) := by
    intro c hc
    obtain ⟨b, hbF, hbc⟩ := (mem_support_restrict.mp hc).2
    exact (IdealSpace.basicOpen_mono hbc).trans (Finset.le_sup hbF)
  have hr₀_lt : (∑ b ∈ F, (r₀ b : ℝ≥0∞)) < ∑ c ∈ s.support, (s c : ℝ≥0∞) := by
    have hlt_q : ∑ b ∈ F, r₀ b < ∑ c ∈ t.support.filter (fun c ↦ ∃ b ∈ F, r b c), t c :=
      (precV_iff.mp hr₀t) F hF hFr₀
    have hsupp : s.support = t.support.filter (fun c ↦ ∃ b ∈ F, r b c) := support_restrict t A
    have hsum_eq : (∑ c ∈ s.support, s c) =
        ∑ c ∈ t.support.filter (fun c ↦ ∃ b ∈ F, r b c), t c := by
      rw [hsupp]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      exact restrict_apply_of_mem t (Finset.mem_filter.mp hc).2
    rw [nnrat_cast_sum_ennreal, nnrat_cast_sum_ennreal, nnrat_cast_lt_ennreal, hsum_eq]
    exact hlt_q
  rw [gV_apply, lt_gVFun_iff]
  exact ⟨s, hsI, hs_le, hr₀_lt⟩

private lemma mem_of_mem_fV_gV {α : Type*} [Countable α] {r : α → α → Prop} (hr : IsTrans α r)
    {I : IdealSpace (precV r)} {r₀ : α →₀ ℚ≥0} (hr₀ : r₀ ∈ fV r hr (gV r hr I)) :
    r₀ ∈ I := by
  classical
  rcases eq_or_ne r₀ 0 with rfl | hr₀_ne
  · exact zero_mem_ideal_precV I
  · let P : Finset (Finset α) := r₀.support.powerset.filter Finset.Nonempty
    have hPne : P.Nonempty := by
      obtain ⟨b, hb⟩ := Finsupp.support_nonempty_iff.mpr hr₀_ne
      exact ⟨{b}, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hb), Finset.singleton_nonempty b⟩⟩
    have hsF_ex : ∀ F : Finset α, ∃ sF : α →₀ ℚ≥0,
        (F ∈ P → sF ∈ I ∧ precU r F sF.support ∧ ∑ b ∈ F, r₀ b < ∑ c ∈ sF.support, sF c) := by
      intro F
      by_cases hFP : F ∈ P
      · have hFP' := Finset.mem_filter.mp hFP
        have hlt : (∑ b ∈ F, (r₀ b : ℝ≥0∞)) <
            gV r hr I (F.sup (IdealSpace.basicOpen r)) :=
          (mem_fV_iff hr).mp hr₀ F hFP'.2 (Finset.mem_powerset.mp hFP'.1)
        rw [gV_apply, lt_gVFun_iff] at hlt
        obtain ⟨uF, huF_I, huF_le, hsum_lt⟩ := hlt
        obtain ⟨K, _, hKuF, hKapprox⟩ := exists_compactSaturated_upperpower hr I huF_I
        have hKF : K ⊆ ⋃ b ∈ F, IdealSpace.basicSet r b := by
          refine hKuF.trans (Set.iUnion₂_subset fun c hc J hJ ↦ ?_)
          have hJ_sup : J ∈ F.sup (IdealSpace.basicOpen r) :=
            (huF_le c hc) (IdealSpace.mem_basicOpen_iff.mpr (IdealSpace.mem_basicSet_iff.mp hJ))
          rw [← coe_finset_sup_basicOpen]
          exact hJ_sup
        obtain ⟨sF, hsF_I, hus, hFsF, _, _⟩ := hKapprox F hKF
        have hsum_q : ∑ b ∈ F, r₀ b < ∑ c ∈ sF.support, sF c := by
          have h1 : ∑ b ∈ F, r₀ b < ∑ c ∈ uF.support, uF c := by
            rw [← nnrat_cast_lt_ennreal, ← nnrat_cast_sum_ennreal, ← nnrat_cast_sum_ennreal]
            exact hsum_lt
          exact h1.trans_le (sum_le_sum_of_precV hus)
        exact ⟨sF, fun _ ↦ ⟨hsF_I, hFsF, hsum_q⟩⟩
      · exact ⟨0, fun h ↦ False.elim (hFP h)⟩
    choose sF hsF_spec using hsF_ex
    let S : Finset (α →₀ ℚ≥0) := P.image sF
    have hSne : S.Nonempty := hPne.image sF
    have hSI : (S : Set (α →₀ ℚ≥0)) ⊆ I := by
      intro t ht
      obtain ⟨F, hFP, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
      exact (hsF_spec F hFP).1
    obtain ⟨s, hsI, hSs⟩ := I.directed_finset (isTrans_precV hr) hSne hSI
    have hr₀s : precV r r₀ s := by
      rw [precV_iff]
      intro F hF hFr₀
      have hFP : F ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hFr₀, hF⟩
      obtain ⟨_, hFsF, hsum_lt⟩ := hsF_spec F hFP
      have hsF_ne : (sF F).support.Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty] at hsum_lt
        exact not_lt_zero hsum_lt
      have hsFs : precV r (sF F) s := hSs (sF F) (Finset.mem_image_of_mem sF hFP)
      have hlt2 := (precV_iff.mp hsFs) (sF F).support hsF_ne Finset.Subset.rfl
      refine (hsum_lt.trans hlt2).trans_le (Finset.sum_le_sum_of_subset fun d hd ↦ ?_)
      obtain ⟨hds, c, hc_sF, hcd⟩ := Finset.mem_filter.mp hd
      obtain ⟨b, hbF, hbc⟩ := (precU_iff.mp hFsF) c hc_sF
      exact Finset.mem_filter.mpr ⟨hds, b, hbF, hr.trans b c d hbc hcd⟩
    exact I.lower hsI hr₀s

/-- Right inverse theorem: `fV r hr (gV r hr I) = I` for every ideal
`I : IdealSpace (precV r)`. -/
theorem fV_gV {α : Type*} [Countable α] {r : α → α → Prop} (hr : IsTrans α r)
    (I : IdealSpace (precV r)) : fV r hr (gV r hr I) = I := by
  ext r₀
  exact ⟨fun h ↦ mem_of_mem_fV_gV hr h, fun h ↦ mem_fV_gV_of_mem hr h⟩

/-- Canonical homeomorphism between the space of valuations `ValuationSpace (IdealSpace r)` and
the ideal space `IdealSpace (precV r)` for any countable type `α` and transitive relation `r`. -/
@[expose] def valuationHomeomorphIdealSpace {α : Type*} [Countable α] (r : α → α → Prop)
    (hr : IsTrans α r) : ValuationSpace (IdealSpace r) ≃ₜ IdealSpace (precV r) where
  toFun := fV r hr
  invFun := gV r hr
  left_inv := gV_fV hr
  right_inv := fV_gV hr
  continuous_toFun := continuous_fV r hr
  continuous_invFun := continuous_gV r hr

/-- Definitional unfolding of `valuationHomeomorphIdealSpace`. -/
theorem valuationHomeomorphIdealSpace_def {α : Type*} [Countable α] (r : α → α → Prop)
    (hr : IsTrans α r) :
    valuationHomeomorphIdealSpace r hr =
      { toFun := fV r hr
        invFun := gV r hr
        left_inv := gV_fV hr
        right_inv := fV_gV hr
        continuous_toFun := continuous_fV r hr
        continuous_invFun := continuous_gV r hr } := by
  rfl

/-- Forward evaluation formula for `valuationHomeomorphIdealSpace`. -/
@[simp, grind =]
theorem valuationHomeomorphIdealSpace_apply {α : Type*} [Countable α] (r : α → α → Prop)
    (hr : IsTrans α r) (ν : ValuationSpace (IdealSpace r)) :
    valuationHomeomorphIdealSpace r hr ν = fV r hr ν :=
  rfl

/-- Inverse evaluation formula for `valuationHomeomorphIdealSpace`. -/
@[simp, grind =]
theorem valuationHomeomorphIdealSpace_symm_apply {α : Type*} [Countable α] (r : α → α → Prop)
    (hr : IsTrans α r) (I : IdealSpace (precV r)) :
    (valuationHomeomorphIdealSpace r hr).symm I = gV r hr I :=
  rfl

end MainTheorem

/-! ### Open-cover supremum formula for `gV` and quasi-Polish closure -/

section RemarkAndCorollary

/-- Supremum characterization of `gV r hr I U` relative to any index subset `A : Set α` such
that `U = ⋃ a ∈ A, IdealSpace.basicSet r a`. -/
theorem gV_apply_eq_sSup_of_eq_biUnion {α : Type*} [Countable α] {r : α → α → Prop}
    (hr : IsTrans α r) (I : IdealSpace (precV r)) (U : Opens (IdealSpace r)) (A : Set α)
    (hU : (U : Set (IdealSpace r)) = ⋃ a ∈ A, IdealSpace.basicSet r a) :
    gV r hr I U =
      sSup ((fun s : α →₀ ℚ≥0 ↦ ∑ c ∈ s.support, (s c : ℝ≥0∞)) ''
        {s ∈ I | ∀ c ∈ s.support, ∃ a ∈ A, r a c}) := by
  refine le_antisymm ?_ ?_
  · rw [gV_apply, gVFun_le_iff]
    intro s hsI hsU
    rcases eq_or_ne s 0 with rfl | _
    · simp
    · obtain ⟨K, hKcs, hKs, hKapprox⟩ := exists_compactSaturated_upperpower hr I hsI
      have hKA : K ⊆ ⋃ a ∈ A, IdealSpace.basicSet r a := by
        refine hKs.trans (hU ▸ Set.iUnion₂_subset fun b hb J hJ ↦ ?_)
        exact (hsU b hb) (IdealSpace.mem_basicOpen_iff.mpr (IdealSpace.mem_basicSet_iff.mp hJ))
      obtain ⟨F, hFA, hKF⟩ := isCompact_subset_biUnion_basicSet_elim hKcs.isCompact hKA
      obtain ⟨t, htI, hst, hFt, _, _⟩ := hKapprox F hKF
      have ht_A : ∀ c ∈ t.support, ∃ a ∈ A, r a c := fun c hc ↦
        let ⟨a, haF, hac⟩ := (precU_iff.mp hFt) c hc
        ⟨a, hFA haF, hac⟩
      have hsum : (∑ b ∈ s.support, (s b : ℝ≥0∞)) ≤ ∑ c ∈ t.support, (t c : ℝ≥0∞) := by
        rw [nnrat_cast_sum_ennreal, nnrat_cast_sum_ennreal]
        exact nnrat_cast_le_ennreal.mpr (sum_le_sum_of_precV hst)
      exact hsum.trans (le_sSup ⟨t, ⟨htI, ht_A⟩, rfl⟩)
  · refine sSup_le ?_
    rintro _ ⟨s, ⟨hsI, hsA⟩, rfl⟩
    rw [gV_apply]
    refine le_gVFun hsI fun c hc ↦ ?_
    obtain ⟨a, haA, hac⟩ := hsA c hc
    have haU : IdealSpace.basicOpen r a ≤ U := fun J hJ ↦ by
      change J ∈ (U : Set (IdealSpace r))
      rw [hU]
      exact Set.mem_iUnion₂.mpr ⟨a, haA, IdealSpace.mem_basicSet_iff.mpr
        (IdealSpace.mem_basicOpen_iff.mp hJ)⟩
    exact (IdealSpace.basicOpen_mono hac).trans haU

/-- The space of valuations `ValuationSpace X` on any quasi-Polish space `X` is quasi-Polish. -/
theorem isQuasiPolishSpace_valuationSpace (X : Type*) [TopologicalSpace X]
    [TopologicalSpace.IsQuasiPolishSpace X] :
    TopologicalSpace.IsQuasiPolishSpace (ValuationSpace X) := by
  obtain ⟨r, hr, ⟨e⟩⟩ := IdealSpace.exists_idealSpace_nat_of_isQuasiPolishSpace (X := X)
  let h : ValuationSpace X ≃ₜ IdealSpace (precV r) :=
    (ValuationSpace.homeomorphCongr e).trans (valuationHomeomorphIdealSpace r hr)
  exact TopologicalSpace.IsQuasiPolishSpace.of_isEmbedding h.isEmbedding
    (by rw [h.surjective.range_eq]; exact isOpen_univ.isPi0Two)

/-- Typeclass instance witnessing that `ValuationSpace X` is quasi-Polish whenever `X` is
quasi-Polish. -/
instance instIsQuasiPolishSpaceValuationSpace (X : Type*) [TopologicalSpace X]
    [TopologicalSpace.IsQuasiPolishSpace X] :
    TopologicalSpace.IsQuasiPolishSpace (ValuationSpace X) :=
  isQuasiPolishSpace_valuationSpace X

end RemarkAndCorollary

/-! ### Intended-domain non-vacuity witnesses and errata -/

section WitnessesAndErrata

private lemma parityLt_two_mul_succ (i : ℕ) :
    IdealSpace.parityLt (2 * i) (2 * (i + 1)) := by
  rw [IdealSpace.parityLt_def]
  exact ⟨by omega, by omega⟩

private lemma parityLt_two_mul_add_one_succ (i : ℕ) :
    IdealSpace.parityLt (2 * i + 1) (2 * (i + 1) + 1) := by
  rw [IdealSpace.parityLt_def]
  exact ⟨by omega, by omega⟩

/-- The ideal of even natural numbers in `IdealSpace IdealSpace.parityLt`. -/
@[expose] def parityEvenIdeal : IdealSpace IdealSpace.parityLt where
  carrier := {n : ℕ | n % 2 = 0}
  isIdeal' := by
    rw [isIdeal_iff]
    refine ⟨⟨0, by decide⟩, fun a b ha hba ↦ ?_, fun a b ha hb ↦ ?_⟩
    · rw [IdealSpace.parityLt_def] at hba
      rw [Set.mem_ofPred_eq] at ha ⊢
      omega
    · refine ⟨2 * (a + b + 1), by rw [Set.mem_ofPred_eq]; omega, ?_, ?_⟩
      · rw [IdealSpace.parityLt_def]
        rw [Set.mem_ofPred_eq] at ha
        exact ⟨by omega, by omega⟩
      · rw [IdealSpace.parityLt_def]
        rw [Set.mem_ofPred_eq] at hb
        exact ⟨by omega, by omega⟩

/-- Definitional unfolding of the carrier of `parityEvenIdeal`. -/
theorem parityEvenIdeal_def :
    (parityEvenIdeal : Set ℕ) = {n : ℕ | n % 2 = 0} :=
  rfl

/-- Membership characterization of `parityEvenIdeal`: `n ∈ parityEvenIdeal ↔ n % 2 = 0`. -/
@[simp, grind =]
theorem mem_parityEvenIdeal_iff {n : ℕ} : n ∈ parityEvenIdeal ↔ n % 2 = 0 :=
  Iff.rfl

private def parityOddIdeal : IdealSpace IdealSpace.parityLt :=
  IdealSpace.chainIdeal IdealSpace.parityLt_isTrans (fun i ↦ 2 * i + 1)
    parityLt_two_mul_add_one_succ

private lemma mem_parityOddIdeal_iff {n : ℕ} : n ∈ parityOddIdeal ↔ n % 2 = 1 := by
  rw [parityOddIdeal, IdealSpace.mem_chainIdeal_iff]
  constructor
  · rintro ⟨i, hi⟩
    rw [IdealSpace.parityLt_def] at hi
    omega
  · intro hn
    refine ⟨n / 2 + 1, ?_⟩
    rw [IdealSpace.parityLt_def]
    exact ⟨by omega, by omega⟩

/-- Intended-domain witness: `ValuationSpace (IdealSpace IdealSpace.parityLt)` is nontrivial. -/
theorem nontrivial_valuationSpace_idealSpace_parityLt :
    Nontrivial (ValuationSpace (IdealSpace IdealSpace.parityLt)) :=
  have : Nonempty (IdealSpace IdealSpace.parityLt) := ⟨parityEvenIdeal⟩
  ValuationSpace.nontrivial_valuationSpace_of_nonempty

/-- Intended-domain witness: `IdealSpace (precV IdealSpace.parityLt)` is nontrivial. -/
theorem nontrivial_idealSpace_precV_parityLt :
    Nontrivial (IdealSpace (precV IdealSpace.parityLt)) := by
  obtain ⟨ν₁, ν₂, hne⟩ := nontrivial_valuationSpace_idealSpace_parityLt
  let e := valuationHomeomorphIdealSpace IdealSpace.parityLt IdealSpace.parityLt_isTrans
  exact ⟨⟨e ν₁, e ν₂, fun h ↦ hne (e.injective h)⟩⟩

/-- Intended-domain witness: `valuationHomeomorphIdealSpace` distinguishes `0` and
`ValuationSpace.dirac parityEvenIdeal`, and `symm` recovers `ValuationSpace.dirac parityEvenIdeal`.
-/
theorem witness_main_homeomorph_dirac :
    valuationHomeomorphIdealSpace IdealSpace.parityLt IdealSpace.parityLt_isTrans 0 ≠
      valuationHomeomorphIdealSpace IdealSpace.parityLt IdealSpace.parityLt_isTrans
        (ValuationSpace.dirac parityEvenIdeal) ∧
    (valuationHomeomorphIdealSpace IdealSpace.parityLt IdealSpace.parityLt_isTrans).symm
      (valuationHomeomorphIdealSpace IdealSpace.parityLt IdealSpace.parityLt_isTrans
        (ValuationSpace.dirac parityEvenIdeal)) =
      ValuationSpace.dirac parityEvenIdeal := by
  let e := valuationHomeomorphIdealSpace IdealSpace.parityLt IdealSpace.parityLt_isTrans
  refine ⟨fun hEq ↦ ?_, e.symm_apply_apply (ValuationSpace.dirac parityEvenIdeal)⟩
  have hval := DFunLike.congr_fun (e.injective hEq) (⊤ : Opens (IdealSpace IdealSpace.parityLt))
  simp at hval

/-- Counterexample showing that an arbitrary subset `G ∈ P` with
`ν (interBasicOpen parityLt G) = ⊤` can also satisfy
`ν (interBasicOpen parityLt G) = ν (diffBasicOpen parityLt D G)`. -/
theorem erratum_line299_nonmaximal_counterexample :
    ∃ (ν : ValuationSpace (IdealSpace IdealSpace.parityLt))
      (r₀ r₁ : ℕ →₀ ℚ≥0) (D F G : Finset ℕ),
      r₀ ∈ fV IdealSpace.parityLt IdealSpace.parityLt_isTrans ν ∧
      r₁ ∈ fV IdealSpace.parityLt IdealSpace.parityLt_isTrans ν ∧
      r₀ ≠ 0 ∧ r₁ ≠ 0 ∧
      D = r₀.support ∪ r₁.support ∧
      F.Nonempty ∧ F ⊆ r₀.support ∧
      G.Nonempty ∧ G ⊆ D ∧ (G ∩ F).Nonempty ∧
      ν (interBasicOpen IdealSpace.parityLt G) = ⊤ ∧
      ν (interBasicOpen IdealSpace.parityLt G) = ν (diffBasicOpen IdealSpace.parityLt D G) := by
  classical
  let ν : ValuationSpace (IdealSpace IdealSpace.parityLt) :=
    (⊤ : ℝ≥0∞) • ValuationSpace.dirac parityEvenIdeal
  let r₀ : ℕ →₀ ℚ≥0 := Finsupp.single 0 (1 / 2)
  let r₁ : ℕ →₀ ℚ≥0 := Finsupp.single 2 (1 / 2)
  let D : Finset ℕ := {0, 2}
  let F : Finset ℕ := {0}
  let G : Finset ℕ := {0}
  have hr₀_ne : r₀ ≠ 0 := by
    intro h
    have h0 := DFunLike.congr_fun h 0
    simp [r₀] at h0
  have hr₁_ne : r₁ ≠ 0 := by
    intro h
    have h2 := DFunLike.congr_fun h 2
    simp [r₁] at h2
  have h0_even : 0 ∈ parityEvenIdeal := mem_parityEvenIdeal_iff.mpr (by decide)
  have h2_even : 2 ∈ parityEvenIdeal := mem_parityEvenIdeal_iff.mpr (by decide)
  have hr₀_supp : r₀.support = {0} := Finsupp.support_single 0 (by norm_num)
  have hr₁_supp : r₁.support = {2} := Finsupp.support_single 2 (by norm_num)
  have hD_eq : D = r₀.support ∪ r₁.support := by
    rw [hr₀_supp, hr₁_supp]
    rfl
  have hr₀_mem : r₀ ∈ fV IdealSpace.parityLt IdealSpace.parityLt_isTrans ν := by
    rw [mem_fV_iff]
    intro F' hF' hF's
    have hF'_eq : F' = {0} := eq_singleton_of_nonempty_subset_single_support (by norm_num) hF' hF's
    subst hF'_eq
    have hmem : parityEvenIdeal ∈ ({0} : Finset ℕ).sup (IdealSpace.basicOpen IdealSpace.parityLt) :=
      mem_finset_sup_basicOpen_iff.mpr ⟨0, Finset.mem_singleton_self 0, h0_even⟩
    rw [Finset.sum_singleton]
    simp only [ν, ValuationSpace.hsmul_apply, ValuationSpace.dirac_apply_of_mem hmem, mul_one,
      r₀, Finsupp.single_eq_same, ← ENNReal.coe_nnratCast]
    exact ENNReal.coe_lt_top
  have hr₁_mem : r₁ ∈ fV IdealSpace.parityLt IdealSpace.parityLt_isTrans ν := by
    rw [mem_fV_iff]
    intro F' hF' hF's
    have hF'_eq : F' = {2} := eq_singleton_of_nonempty_subset_single_support (by norm_num) hF' hF's
    subst hF'_eq
    have hmem : parityEvenIdeal ∈ ({2} : Finset ℕ).sup (IdealSpace.basicOpen IdealSpace.parityLt) :=
      mem_finset_sup_basicOpen_iff.mpr ⟨2, Finset.mem_singleton_self 2, h2_even⟩
    rw [Finset.sum_singleton]
    simp only [ν, ValuationSpace.hsmul_apply, ValuationSpace.dirac_apply_of_mem hmem, mul_one,
      r₁, Finsupp.single_eq_same, ← ENNReal.coe_nnratCast]
    exact ENNReal.coe_lt_top
  have hUG_mem : parityEvenIdeal ∈ interBasicOpen IdealSpace.parityLt G := by
    rw [mem_interBasicOpen_iff]
    intro b hb
    rw [Finset.mem_singleton.mp hb]
    exact h0_even
  have hVG_mem : parityEvenIdeal ∈ diffBasicOpen IdealSpace.parityLt D G := by
    rw [mem_diffBasicOpen_iff]
    refine ⟨fun b hb ↦ ?_, 2, by decide, by decide, h2_even⟩
    rw [Finset.mem_singleton.mp hb]
    exact h0_even
  have hUG_top : ν (interBasicOpen IdealSpace.parityLt G) = ⊤ := by
    simp [ν, ValuationSpace.dirac_apply_of_mem hUG_mem]
  have hVG_top : ν (diffBasicOpen IdealSpace.parityLt D G) = ⊤ := by
    simp [ν, ValuationSpace.dirac_apply_of_mem hVG_mem]
  exact ⟨ν, r₀, r₁, D, F, G, hr₀_mem, hr₁_mem, hr₀_ne, hr₁_ne, hD_eq,
    Finset.singleton_nonempty 0, hr₀_supp ▸ Finset.Subset.rfl, Finset.singleton_nonempty 0,
    by decide, ⟨0, by decide⟩, hUG_top, hUG_top.trans hVG_top.symm⟩

/-- Sharp collar bound: a maximum-cardinality member `G₀ ∈ P` with
`ν (interBasicOpen r G₀) = ⊤` satisfies `ν (diffBasicOpen r D G₀) < ⊤` and
`ν (diffBasicOpen r D G₀) < ν (interBasicOpen r G₀)`. -/
theorem erratum_line299_repaired_maximal_diff_lt_top {α : Type*} {r : α → α → Prop}
    (D : Finset α) (P : Finset (Finset α)) (hP_sub : ∀ G ∈ P, G ⊆ D)
    (hP_up : ∀ ⦃F G : Finset α⦄, F ∈ P → F ⊆ G → G ⊆ D → G ∈ P)
    (ν : ValuationSpace (IdealSpace r)) {G₀ : Finset α} (hG₀P : G₀ ∈ P)
    (hG₀_top : ν (interBasicOpen r G₀) = ⊤)
    (hG₀_max : ∀ G ∈ P, ν (interBasicOpen r G) = ⊤ → G.card ≤ G₀.card) :
    ν (diffBasicOpen r D G₀) < ⊤ ∧ ν (diffBasicOpen r D G₀) < ν (interBasicOpen r G₀) := by
  classical
  have hG₀D : G₀ ⊆ D := hP_sub G₀ hG₀P
  have hins_fin : ∀ b ∈ D \ G₀, ν (interBasicOpen r (insert b G₀)) < ⊤ := by
    intro b hb
    obtain ⟨hbD, hbG₀⟩ := Finset.mem_sdiff.mp hb
    have hins_P : insert b G₀ ∈ P :=
      hP_up hG₀P (Finset.subset_insert b G₀) (Finset.insert_subset_iff.mpr ⟨hbD, hG₀D⟩)
    by_contra hnt
    have hcard_le : (insert b G₀).card ≤ G₀.card :=
      hG₀_max (insert b G₀) hins_P (top_le_iff.mp (le_of_not_gt hnt))
    rw [Finset.card_insert_of_notMem hbG₀] at hcard_le
    omega
  have hV_eq : diffBasicOpen r D G₀ = (D \ G₀).sup (fun b ↦ interBasicOpen r (insert b G₀)) := by
    ext I
    simp only [SetLike.mem_coe, mem_diffBasicOpen_iff]
    constructor
    · rintro ⟨hIG₀, b, hbD, hbG₀, hbI⟩
      refine mem_finset_sup_opens_iff.mpr ⟨b, Finset.mem_sdiff.mpr ⟨hbD, hbG₀⟩, ?_⟩
      rw [mem_interBasicOpen_iff]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxG₀
      · exact hbI
      · exact hIG₀ x hxG₀
    · intro hI
      obtain ⟨b, hb, hIins⟩ := mem_finset_sup_opens_iff.mp hI
      obtain ⟨hbD, hbG₀⟩ := Finset.mem_sdiff.mp hb
      rw [mem_interBasicOpen_iff] at hIins
      exact ⟨fun x hxG₀ ↦ hIins x (Finset.mem_insert_of_mem hxG₀), b, hbD, hbG₀,
        hIins b (Finset.mem_insert_self b G₀)⟩
  have hV_lt : ν (diffBasicOpen r D G₀) < ⊤ := by
    rw [hV_eq]
    exact (ν.map_finset_sup_le (D \ G₀) (fun b ↦ interBasicOpen r (insert b G₀))).trans_lt
      (ENNReal.sum_lt_top.mpr hins_fin)
  exact ⟨hV_lt, hG₀_top ▸ hV_lt⟩

private def erratum363Seq (k : ℕ) : ℕ →₀ ℚ≥0 :=
  Finsupp.single (2 * k) (((k + 1 : ℚ≥0) / 2)) +
    Finsupp.single (2 * k + 1) (((k + 1 : ℚ≥0) / 2))

private lemma erratum363Seq_support (k : ℕ) :
    (erratum363Seq k).support = {2 * k, 2 * k + 1} := by
  classical
  have hne_val : ((k + 1 : ℚ≥0) / 2) ≠ 0 := by positivity
  have hne_idx : 2 * k ≠ 2 * k + 1 := by omega
  ext c
  simp only [erratum363Seq, Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro hc
    by_contra hnot
    push Not at hnot
    rw [Finsupp.single_eq_of_ne hnot.1, Finsupp.single_eq_of_ne hnot.2, add_zero] at hc
    exact hc rfl
  · rintro (rfl | rfl)
    · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne_idx, add_zero]
      exact hne_val
    · rw [Finsupp.single_eq_of_ne hne_idx.symm, Finsupp.single_eq_same, zero_add]
      exact hne_val

private lemma erratum363Seq_apply_even (k : ℕ) :
    erratum363Seq k (2 * k) = ((k + 1 : ℚ≥0) / 2) := by
  simp [erratum363Seq]

private lemma erratum363Seq_apply_odd (k : ℕ) :
    erratum363Seq k (2 * k + 1) = ((k + 1 : ℚ≥0) / 2) := by
  simp [erratum363Seq]

private lemma erratum363Seq_precV (k : ℕ) :
    precV IdealSpace.parityLt (erratum363Seq k) (erratum363Seq (k + 1)) := by
  classical
  rw [precV_iff]
  intro F hF hFs
  have heven : IdealSpace.parityLt (2 * k) (2 * (k + 1)) := parityLt_two_mul_succ k
  have hodd : IdealSpace.parityLt (2 * k + 1) (2 * (k + 1) + 1) :=
    parityLt_two_mul_add_one_succ k
  have hne_idx : 2 * k ≠ 2 * k + 1 := by omega
  have hne_next : 2 * (k + 1) ≠ 2 * (k + 1) + 1 := by omega
  have hv_lt : (((k : ℚ≥0) + 1) / 2) < ((((k + 1 : ℕ) : ℚ≥0) + 1) / 2) := by
    rw [← NNRat.cast_lt (K := ℚ)]
    push_cast
    linarith
  have hsupp_k := erratum363Seq_support k
  have hsupp_next := erratum363Seq_support (k + 1)
  have hF_sub : F ⊆ {2 * k, 2 * k + 1} := hsupp_k ▸ hFs
  by_cases h0 : 2 * k ∈ F <;> by_cases h1 : 2 * k + 1 ∈ F
  · have hFeq : F = {2 * k, 2 * k + 1} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hx ↦ by simpa using hF_sub hx, fun hx ↦ hx.elim (· ▸ h0) (· ▸ h1)⟩
    have hfilt : (erratum363Seq (k + 1)).support.filter
        (fun c ↦ ∃ b ∈ F, IdealSpace.parityLt b c) = {2 * (k + 1), 2 * (k + 1) + 1} := by
      ext c
      simp only [Finset.mem_filter, hsupp_next, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hc, _⟩; exact hc
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, 2 * k, h0, heven⟩
        · exact ⟨Or.inr rfl, 2 * k + 1, h1, hodd⟩
    rw [hfilt, hFeq, Finset.sum_pair hne_idx, Finset.sum_pair hne_next,
      erratum363Seq_apply_even k, erratum363Seq_apply_odd k,
      erratum363Seq_apply_even (k + 1), erratum363Seq_apply_odd (k + 1)]
    exact add_lt_add hv_lt hv_lt
  · have hFeq : F = {2 * k} := by
      ext x
      simp only [Finset.mem_singleton]
      refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ h0⟩
      rcases Finset.mem_insert.mp (hF_sub hx) with rfl | hx1
      · rfl
      · exact False.elim (h1 (Finset.mem_singleton.mp hx1 ▸ hx))
    have hfilt : (erratum363Seq (k + 1)).support.filter
        (fun c ↦ ∃ b ∈ F, IdealSpace.parityLt b c) = {2 * (k + 1)} := by
      ext c
      simp only [Finset.mem_filter, hsupp_next, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, b, hbF, hbc⟩
        · rfl
        · rw [hFeq, Finset.mem_singleton] at hbF
          rw [hbF, IdealSpace.parityLt_def] at hbc
          omega
      · rintro rfl
        exact ⟨Or.inl rfl, 2 * k, h0, heven⟩
    rw [hfilt, hFeq, Finset.sum_singleton, Finset.sum_singleton,
      erratum363Seq_apply_even k, erratum363Seq_apply_even (k + 1)]
    exact hv_lt
  · have hFeq : F = {2 * k + 1} := by
      ext x
      simp only [Finset.mem_singleton]
      refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ h1⟩
      rcases Finset.mem_insert.mp (hF_sub hx) with hx0 | hx1
      · exact False.elim (h0 (hx0 ▸ hx))
      · exact Finset.mem_singleton.mp hx1
    have hfilt : (erratum363Seq (k + 1)).support.filter
        (fun c ↦ ∃ b ∈ F, IdealSpace.parityLt b c) = {2 * (k + 1) + 1} := by
      ext c
      simp only [Finset.mem_filter, hsupp_next, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, b, hbF, hbc⟩
        · rw [hFeq, Finset.mem_singleton] at hbF
          rw [hbF, IdealSpace.parityLt_def] at hbc
          omega
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, 2 * k + 1, h1, hodd⟩
    rw [hfilt, hFeq, Finset.sum_singleton, Finset.sum_singleton,
      erratum363Seq_apply_odd k, erratum363Seq_apply_odd (k + 1)]
    exact hv_lt
  · obtain ⟨b, hb⟩ := hF
    rcases Finset.mem_insert.mp (hF_sub hb) with rfl | hb1
    · exact False.elim (h0 hb)
    · exact False.elim (h1 (Finset.mem_singleton.mp hb1 ▸ hb))

/-- Counterexample showing that `r, s ∈ I` with `precV parityLt r s`,
`precU parityLt r.support s.support`, and nonempty `F ⊆ r.support` need not satisfy
`(⋃ c ∈ s.support, IdealSpace.basicSet parityLt c) ⊆ ⋃ b ∈ F, IdealSpace.basicSet parityLt b`.
-/
theorem erratum_line363_inclusion_counterexample :
    ∃ (I : IdealSpace (precV IdealSpace.parityLt)) (r s : ℕ →₀ ℚ≥0) (F : Finset ℕ),
      r ∈ I ∧ s ∈ I ∧ precV IdealSpace.parityLt r s ∧
      precU IdealSpace.parityLt r.support s.support ∧
      F.Nonempty ∧ F ⊆ r.support ∧
      ¬ ((⋃ c ∈ s.support, IdealSpace.basicSet IdealSpace.parityLt c) ⊆
        ⋃ b ∈ F, IdealSpace.basicSet IdealSpace.parityLt b) := by
  let I : IdealSpace (precV IdealSpace.parityLt) :=
    IdealSpace.chainIdeal (isTrans_precV IdealSpace.parityLt_isTrans) erratum363Seq
      erratum363Seq_precV
  let r : ℕ →₀ ℚ≥0 := erratum363Seq 0
  let s : ℕ →₀ ℚ≥0 := erratum363Seq 1
  let F : Finset ℕ := {0}
  have hr_supp : r.support = {0, 1} := by simpa [r] using erratum363Seq_support 0
  have hs_supp : s.support = {2, 3} := by simpa [s] using erratum363Seq_support 1
  have hrI : r ∈ I := by
    rw [IdealSpace.mem_chainIdeal_iff]
    exact ⟨1, erratum363Seq_precV 0⟩
  have hsI : s ∈ I := by
    rw [IdealSpace.mem_chainIdeal_iff]
    exact ⟨2, erratum363Seq_precV 1⟩
  have hU : precU IdealSpace.parityLt r.support s.support := by
    rw [precU_iff, hr_supp, hs_supp]
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · refine ⟨0, by decide, ?_⟩
      rw [IdealSpace.parityLt_def]
      exact ⟨by decide, by decide⟩
    · refine ⟨1, by decide, ?_⟩
      rw [IdealSpace.parityLt_def]
      exact ⟨by decide, by decide⟩
  have hnot_sub : ¬ ((⋃ c ∈ s.support, IdealSpace.basicSet IdealSpace.parityLt c) ⊆
      ⋃ b ∈ F, IdealSpace.basicSet IdealSpace.parityLt b) := by
    intro hsub
    have h3s : 3 ∈ s.support := by rw [hs_supp]; decide
    have h3_odd : 3 ∈ parityOddIdeal := mem_parityOddIdeal_iff.mpr (by decide)
    have h_in : parityOddIdeal ∈ ⋃ c ∈ s.support, IdealSpace.basicSet IdealSpace.parityLt c :=
      Set.mem_iUnion₂.mpr ⟨3, h3s, IdealSpace.mem_basicSet_iff.mpr h3_odd⟩
    obtain ⟨b, hbF, hb_odd⟩ := Set.mem_iUnion₂.mp (hsub h_in)
    rw [Finset.mem_singleton.mp hbF] at hb_odd
    have h0_mod := mem_parityOddIdeal_iff.mp (IdealSpace.mem_basicSet_iff.mp hb_odd)
    exact absurd h0_mod (by decide)
  exact ⟨I, r, s, F, hrI, hsI, erratum363Seq_precV 0, hU, Finset.singleton_nonempty 0,
    hr_supp ▸ Finset.singleton_subset_iff.mpr (by decide), hnot_sub⟩

/-- Sharp subset-restriction repair: for any `I : IdealSpace (precV r)`, `s ∈ I`, and nonempty
`F ⊆ s.support`, restricting a `precV`-successor of `s` in `I` to `{c | ∃ b ∈ F, r b c}`
produces `tF ∈ I` with `(⋃ c ∈ tF.support, IdealSpace.basicSet r c) ⊆ ⋃ b ∈ F,
IdealSpace.basicSet r b` and `(∑ b ∈ F, s b) < ∑ c ∈ tF.support, tF c`. -/
theorem erratum_line363_repaired {α : Type*} {r : α → α → Prop}
    (I : IdealSpace (precV r)) {s : α →₀ ℚ≥0} (hs : s ∈ I)
    {F : Finset α} (hF : F.Nonempty) (hFs : F ⊆ s.support) :
    ∃ tF ∈ I,
      ((⋃ c ∈ tF.support, IdealSpace.basicSet r c) ⊆ ⋃ b ∈ F, IdealSpace.basicSet r b) ∧
      (∑ b ∈ F, s b) < ∑ c ∈ tF.support, tF c := by
  classical
  obtain ⟨t, htI, hst, _⟩ := I.directed hs hs
  let A : Set α := {c : α | ∃ b ∈ F, r b c}
  let tF : α →₀ ℚ≥0 := restrict t A
  have htFI : tF ∈ I := restrict_mem_of_mem htI A
  have hsub : (⋃ c ∈ tF.support, IdealSpace.basicSet r c) ⊆
      ⋃ b ∈ F, IdealSpace.basicSet r b := by
    refine Set.iUnion₂_subset fun c hc ↦ ?_
    obtain ⟨b, hbF, hbc⟩ := (mem_support_restrict.mp hc).2
    exact Set.subset_iUnion₂_of_subset b hbF (IdealSpace.basicSet_mono hbc)
  have hlt : ∑ b ∈ F, s b < ∑ c ∈ tF.support, tF c := by
    have h1 := (precV_iff.mp hst) F hF hFs
    have hsupp : tF.support = t.support.filter (fun c ↦ ∃ b ∈ F, r b c) := support_restrict t A
    have hsum : ∑ c ∈ tF.support, tF c =
        ∑ c ∈ t.support.filter (fun c ↦ ∃ b ∈ F, r b c), t c := by
      rw [hsupp]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      exact restrict_apply_of_mem t (Finset.mem_filter.mp hc).2
    exact hsum ▸ h1
  exact ⟨tF, htFI, hsub, hlt⟩

end WitnessesAndErrata

end Papers.arxiv_2106_15780
