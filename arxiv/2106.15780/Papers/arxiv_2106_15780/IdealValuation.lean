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

public import Papers.arxiv_2106_15780.UpperPowerspace
public import Papers.arxiv_2106_15780.FormalValuation
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Formal Valuation Ideals and Continuous Correspondence Maps

This module establishes the upper-powerspace approximation lemmas for ideals of `precV r`,
reusable telescoping identities for valuations on `Opens X`, and well-definedness and continuity
of the correspondence maps `fV : ValuationSpace (IdealSpace r) → IdealSpace (precV r)` and
`gV : IdealSpace (precV r) → ValuationSpace (IdealSpace r)`, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_15780.exists_precV_and_precU`: simultaneous `precV` and `precU`
  refinement inside an ideal `I : IdealSpace (precV r)`.
- `Papers.arxiv_2106_15780.exists_compactSaturated_upperpower`: compact saturated
  approximation `K` associated to an element of `I : IdealSpace (precV r)`.
- `Papers.arxiv_2106_15780.valuation_sup_sub_eq_sub_inf`,
  `Papers.arxiv_2106_15780.sum_sub_inf_sup_eq_sub`,
  `Papers.arxiv_2106_15780.sum_sub_inf_sup_le_sub`: reusable valuation telescoping identities
  and bounds over finite families of open sets.
- `Papers.arxiv_2106_15780.isIdeal_fVSet`, `Papers.arxiv_2106_15780.fV`,
  `Papers.arxiv_2106_15780.fV_def`, `Papers.arxiv_2106_15780.coe_fV`,
  `Papers.arxiv_2106_15780.mem_fV_iff`, `Papers.arxiv_2106_15780.continuous_fV`:
  ideal structure of `fVSet r ν` and continuity of `fV`.
- `Papers.arxiv_2106_15780.zero_mem_ideal_precV`, `Papers.arxiv_2106_15780.map_bot_gVFun`,
  `Papers.arxiv_2106_15780.modular_gVFun`, `Papers.arxiv_2106_15780.scottContinuous_gVFun`,
  `Papers.arxiv_2106_15780.gV`, `Papers.arxiv_2106_15780.gV_def`,
  `Papers.arxiv_2106_15780.gV_apply`, `Papers.arxiv_2106_15780.continuous_gV`:
  valuation axioms for `gVFun r I` and continuity of `gV`.

## Source correspondence

- Source preprint: Matthew de Brecht, "Constructing the space of valuations of a quasi-Polish
  space as a space of ideals", `arXiv:2106.15780v2`.
- `Arxiv_Valuations.tex`, `` (lines 175–180):
  `exists_precV_and_precU`.
- `Arxiv_Valuations.tex`, `` (lines 182–193):
  `exists_compactSaturated_upperpower`.
- `Arxiv_Valuations.tex`, unnumbered lemma `$f_V$ is well-defined and continuous`
  (lines 221–306): `valuation_sup_sub_eq_sub_inf`, `sum_sub_inf_sup_eq_sub`,
  `sum_sub_inf_sup_le_sub`, `isIdeal_fVSet`, `fV`, `continuous_fV`.
- `Arxiv_Valuations.tex`, unnumbered lemma `$g_V$ is well-defined and continuous`
  (lines 313–344): `zero_mem_ideal_precV`, `map_bot_gVFun`, `modular_gVFun`,
  `scottContinuous_gVFun`, `gV`, `continuous_gV`.

## Formalization Notes

- In `Arxiv_Valuations.tex` (`arXiv:2106.15780v2`, line 299), the proof of directedness of
  $f_V(\nu)$ takes an arbitrary $G \in P$ with $\nu(U_G) = \infty$ and applies (5)
  (`\ref{form:sum3}`), which assumes $h(G) \neq \emptyset$; however, if $\nu(V_G) = \infty$ as
  well, the construction at line 246 sets $h(G) = \emptyset$. Choosing $G_0 \in P$ of maximum
  cardinality among those $G \in P$ with $\nu(U_G) = \infty$ forces $\nu(U_{G_0 \cup \{b\}}) <
  \infty$ for every $b \in D \setminus G_0$, hence $\nu(V_{G_0}) < \infty = \nu(U_{G_0})$, so
  the construction enters the nonempty branch and yields the lower bound $M$.
-/

public section

noncomputable section

open Filter Function Set Topology TopologicalSpace
open scoped ENNReal NNRat

namespace Papers.arxiv_2106_15780

/-! ### Upper-powerspace approximations in `IdealSpace (precV r)` -/

section UpperPowerApprox

private lemma precV_restrict_of_subset {α : Type*} {r : α → α → Prop} {s u : α →₀ ℚ≥0}
    (hsu : precV r s u) {A : Set α} (hA : ∀ b ∈ s.support, ∀ c, r b c → c ∈ A) :
    precV r s (restrict u A) := by
  classical
  rw [precV_iff] at hsu ⊢
  intro F hF hFs
  have hlt := hsu F hF hFs
  have hfilt : u.support.filter (fun c ↦ ∃ b ∈ F, r b c) =
      (restrict u A).support.filter (fun c ↦ ∃ b ∈ F, r b c) := by
    ext c
    simp only [Finset.mem_filter, mem_support_restrict]
    constructor
    · rintro ⟨hcu, b, hbF, hbc⟩
      exact ⟨⟨hcu, hA b (hFs hbF) c hbc⟩, b, hbF, hbc⟩
    · rintro ⟨⟨hcu, _⟩, hcF⟩
      exact ⟨hcu, hcF⟩
  have hsum : (∑ c ∈ u.support.filter (fun c ↦ ∃ b ∈ F, r b c), u c) =
      ∑ c ∈ (restrict u A).support.filter (fun c ↦ ∃ b ∈ F, r b c), (restrict u A) c := by
    rw [← hfilt]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    obtain ⟨_, b, hbF, hbc⟩ := Finset.mem_filter.mp hc
    exact (restrict_apply_of_mem u (hA b (hFs hbF) c hbc)).symm
  exact hsum ▸ hlt

/-- In any ideal `I : IdealSpace (precV r)`, every `s ∈ I` admits a successor `t ∈ I` with
`precV r s t` and `precU r s.support t.support`. -/
theorem exists_precV_and_precU {α : Type*} {r : α → α → Prop} (I : IdealSpace (precV r))
    {s : α →₀ ℚ≥0} (hs : s ∈ I) :
    ∃ t ∈ I, precV r s t ∧ precU r s.support t.support := by
  classical
  obtain ⟨u, huI, hsu, _⟩ := I.directed hs hs
  let A : Set α := {c : α | ∃ b ∈ s.support, r b c}
  let t : α →₀ ℚ≥0 := restrict u A
  have htI : t ∈ I := restrict_mem_of_mem huI A
  have hst : precV r s t := precV_restrict_of_subset hsu fun b hb c hbc ↦ ⟨b, hb, hbc⟩
  have hU : precU r s.support t.support := by
    rw [precU_iff]
    exact fun c hc ↦ (mem_support_restrict.mp hc).2
  exact ⟨t, htI, hst, hU⟩

private lemma precV_zero_succ_of_chain {α : Type*} {r : α → α → Prop} (hr : IsTrans α r)
    (sSeq : ℕ → α →₀ ℚ≥0) (hstep : ∀ i : ℕ, precV r (sSeq i) (sSeq (i + 1))) :
    ∀ k : ℕ, precV r (sSeq 0) (sSeq (k + 1)) := by
  intro k
  induction k with
  | zero => exact hstep 0
  | succ k ih => exact (isTrans_precV hr).trans _ _ _ ih (hstep (k + 1))

/-- Every element `s ∈ I` of an ideal `I : IdealSpace (precV r)` determines a compact saturated
subset `K` of `IdealSpace r` inside `⋃ b ∈ s.support, IdealSpace.basicSet r b` that can be
interposed by elements `t ∈ I` above `s` inside any finite basic cover of `K`. -/
theorem exists_compactSaturated_upperpower {α : Type*} [Countable α] {r : α → α → Prop}
    (hr : IsTrans α r) (I : IdealSpace (precV r)) {s : α →₀ ℚ≥0} (hs : s ∈ I) :
    ∃ K : Set (IdealSpace r), TopologicalSpace.IsCompactSaturated K ∧
      K ⊆ (⋃ b ∈ s.support, IdealSpace.basicSet r b) ∧
      ∀ F : Finset α, K ⊆ (⋃ b ∈ F, IdealSpace.basicSet r b) →
        ∃ t ∈ I, precV r s t ∧ precU r F t.support ∧
          K ⊆ (⋃ c ∈ t.support, IdealSpace.basicSet r c) ∧
          (⋃ c ∈ t.support, IdealSpace.basicSet r c) ⊆ ⋃ b ∈ F, IdealSpace.basicSet r b := by
  classical
  let step (p : {t : α →₀ ℚ≥0 // t ∈ I}) : {t : α →₀ ℚ≥0 // t ∈ I} :=
    let h := exists_precV_and_precU I p.2
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  let rSeq : ℕ → {t : α →₀ ℚ≥0 // t ∈ I} := fun i ↦ Nat.rec ⟨s, hs⟩ (fun _ p ↦ step p) i
  have hrSeq_V : ∀ i : ℕ, precV r (rSeq i).1 (rSeq (i + 1)).1 := fun i ↦
    (Classical.choose_spec (exists_precV_and_precU I (rSeq i).2)).2.1
  have hrSeq_U : ∀ i : ℕ, precU r (rSeq i).1.support (rSeq (i + 1)).1.support := fun i ↦
    (Classical.choose_spec (exists_precV_and_precU I (rSeq i).2)).2.2
  let J : IdealSpace (precU r) :=
    IdealSpace.chainIdeal (isTrans_precU hr) (fun i ↦ (rSeq i).1.support) hrSeq_U
  let K : Set (IdealSpace r) := gU J
  have hK_cs : TopologicalSpace.IsCompactSaturated K := isCompactSaturated_gU hr J
  have hs_J : s.support ∈ J := by
    rw [IdealSpace.mem_chainIdeal_iff]
    exact ⟨1, hrSeq_U 0⟩
  have hKs : K ⊆ ⋃ b ∈ s.support, IdealSpace.basicSet r b :=
    (gU_subset_biUnion_finset_iff hr J s.support).mpr hs_J
  refine ⟨K, hK_cs, hKs, fun F hKF ↦ ?_⟩
  have hFJ : F ∈ J := (gU_subset_biUnion_finset_iff hr J F).mp hKF
  rw [IdealSpace.mem_chainIdeal_iff] at hFJ
  obtain ⟨i, hi⟩ := hFJ
  let t : α →₀ ℚ≥0 := (rSeq (i + 1)).1
  have htI : t ∈ I := (rSeq (i + 1)).2
  have hst : precV r s t := precV_zero_succ_of_chain hr (fun k ↦ (rSeq k).1) hrSeq_V i
  have hFt : precU r F t.support := (isTrans_precU hr).trans _ _ _ hi (hrSeq_U i)
  have htJ : t.support ∈ J := by
    rw [IdealSpace.mem_chainIdeal_iff]
    exact ⟨i + 2, hrSeq_U (i + 1)⟩
  have hKt : K ⊆ ⋃ c ∈ t.support, IdealSpace.basicSet r c :=
    (gU_subset_biUnion_finset_iff hr J t.support).mpr htJ
  have htF : (⋃ c ∈ t.support, IdealSpace.basicSet r c) ⊆ ⋃ b ∈ F, IdealSpace.basicSet r b :=
    biUnion_basicSet_subset_of_precU hFt
  exact ⟨t, htI, hst, hFt, hKt, htF⟩

end UpperPowerApprox

/-! ### Reusable valuation telescoping lemmas -/

section ValuationTelescoping

/-- Modularity subtraction identity for a valuation on finite-measure open sets:
`ν (U ⊔ V) - ν V = ν U - ν (U ⊓ V)`. -/
theorem valuation_sup_sub_eq_sub_inf {X : Type*} [TopologicalSpace X] (ν : ValuationSpace X)
    (U V : Opens X) (hU : ν U < ⊤) (hV : ν V < ⊤) :
    ν (U ⊔ V) - ν V = ν U - ν (U ⊓ V) := by
  have hUV_inf : ν (U ⊓ V) < ⊤ := (ν.mono inf_le_left).trans_lt hU
  have hc_ne : ν V + ν (U ⊓ V) ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hV.ne, hUV_inf.ne⟩
  rw [← ENNReal.add_left_inj hc_ne]
  calc
    (ν (U ⊔ V) - ν V) + (ν V + ν (U ⊓ V))
        = (ν (U ⊔ V) - ν V + ν V) + ν (U ⊓ V) := by ac_rfl
    _ = ν (U ⊔ V) + ν (U ⊓ V) := by rw [tsub_add_cancel_of_le (ν.mono le_sup_right)]
    _ = ν U + ν V := (ν.modular U V).symm
    _ = (ν U - ν (U ⊓ V) + ν (U ⊓ V)) + ν V := by
          rw [tsub_add_cancel_of_le (ν.mono inf_le_left)]
    _ = (ν U - ν (U ⊓ V)) + (ν V + ν (U ⊓ V)) := by ac_rfl

/-- Telescoping identity over a finite index set `T : Finset ℕ` for a valuation `ν`:
`∑ i ∈ T, (ν (A i) - ν (A i ⊓ ((T.filter (· < i)).sup A ⊔ V₀))) = ν (T.sup A ⊔ V₀) - ν V₀`. -/
theorem sum_sub_inf_sup_eq_sub {X : Type*} [TopologicalSpace X] (ν : ValuationSpace X)
    (A : ℕ → Opens X) (V₀ : Opens X) (T : Finset ℕ) (hV₀ : ν V₀ < ⊤)
    (hA : ∀ i ∈ T, ν (A i) < ⊤) :
    (∑ i ∈ T, (ν (A i) - ν (A i ⊓ ((T.filter (· < i)).sup A ⊔ V₀)))) =
      ν (T.sup A ⊔ V₀) - ν V₀ := by
  classical
  suffices h : ∀ n : ℕ, ∀ T : Finset ℕ, T.card = n → (∀ i ∈ T, ν (A i) < ⊤) →
      (∑ i ∈ T, (ν (A i) - ν (A i ⊓ ((T.filter (· < i)).sup A ⊔ V₀)))) =
        ν (T.sup A ⊔ V₀) - ν V₀ from
    h T.card T rfl hA
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hcard hT
    rcases T.eq_empty_or_nonempty with rfl | hTne
    · simp
    · let m : ℕ := T.max' hTne
      have hmT : m ∈ T := Finset.max'_mem T hTne
      let T' : Finset ℕ := T.erase m
      have hcard' : T'.card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hmT
      have hT' : ∀ i ∈ T', ν (A i) < ⊤ := fun i hi ↦ hT i (Finset.mem_of_mem_erase hi)
      have hIH := ih T'.card hcard' T' rfl hT'
      have hfilt_m : T.filter (· < m) = T' := by
        ext k
        simp only [Finset.mem_filter, T', Finset.mem_erase]
        constructor
        · rintro ⟨hkT, hkm⟩
          exact ⟨ne_of_lt hkm, hkT⟩
        · rintro ⟨hkm, hkT⟩
          exact ⟨hkT, lt_of_le_of_ne (Finset.le_max' T k hkT) hkm⟩
      have hfilt_erase : ∀ i ∈ T', T.filter (· < i) = T'.filter (· < i) := by
        intro i hi
        have him : i < m :=
          lt_of_le_of_ne (Finset.le_max' T i (Finset.mem_of_mem_erase hi))
            (Finset.mem_erase.mp hi).1
        ext k
        simp only [Finset.mem_filter, T', Finset.mem_erase]
        constructor
        · rintro ⟨hkT, hki⟩
          exact ⟨⟨ne_of_lt (hki.trans him), hkT⟩, hki⟩
        · rintro ⟨⟨_, hkT⟩, hki⟩
          exact ⟨hkT, hki⟩
      have hsum_eq : (∑ i ∈ T', (ν (A i) - ν (A i ⊓ ((T.filter (· < i)).sup A ⊔ V₀)))) =
          ∑ i ∈ T', (ν (A i) - ν (A i ⊓ ((T'.filter (· < i)).sup A ⊔ V₀))) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hfilt_erase i hi]
      have hW₁_fin : ν (T'.sup A ⊔ V₀) < ⊤ := by
        have hsup_fin : ν (T'.sup A) < ⊤ := by
          refine (ν.map_finset_sup_le T' A).trans_lt ?_
          exact ENNReal.sum_lt_top.mpr fun i hi ↦ hT' i hi
        exact (ν.map_sup_le (T'.sup A) V₀).trans_lt (ENNReal.add_lt_top.mpr ⟨hsup_fin, hV₀⟩)
      have hsub_m := valuation_sup_sub_eq_sub_inf ν (A m) (T'.sup A ⊔ V₀) (hT m hmT) hW₁_fin
      have hT_sup : A m ⊔ (T'.sup A ⊔ V₀) = T.sup A ⊔ V₀ := by
        rw [← sup_assoc, ← Finset.sup_insert, Finset.insert_erase hmT]
      rw [← Finset.add_sum_erase T _ hmT, hfilt_m, hsum_eq, hIH, ← hsub_m, hT_sup]
      have hle₁ : ν V₀ ≤ ν (T'.sup A ⊔ V₀) := ν.mono le_sup_right
      have hle₂ : ν (T'.sup A ⊔ V₀) ≤ ν (T.sup A ⊔ V₀) := by
        rw [← hT_sup]
        exact ν.mono le_sup_right
      rw [← ENNReal.add_left_inj hV₀.ne]
      calc
        (ν (T.sup A ⊔ V₀) - ν (T'.sup A ⊔ V₀)) + (ν (T'.sup A ⊔ V₀) - ν V₀) + ν V₀
            = (ν (T.sup A ⊔ V₀) - ν (T'.sup A ⊔ V₀)) +
                ((ν (T'.sup A ⊔ V₀) - ν V₀) + ν V₀) := by ac_rfl
        _ = (ν (T.sup A ⊔ V₀) - ν (T'.sup A ⊔ V₀)) + ν (T'.sup A ⊔ V₀) := by
              rw [tsub_add_cancel_of_le hle₁]
        _ = ν (T.sup A ⊔ V₀) := tsub_add_cancel_of_le hle₂
        _ = (ν (T.sup A ⊔ V₀) - ν V₀) + ν V₀ :=
              (tsub_add_cancel_of_le (hle₁.trans hle₂)).symm

/-- Subsum bound associated to `sum_sub_inf_sup_eq_sub`: for `J ⊆ T`, the partial telescoping
sum over `J` (with the larger ambient predecessors from `T`) is at most
`ν (J.sup A) - ν (J.sup A ⊓ V₀)`. -/
theorem sum_sub_inf_sup_le_sub {X : Type*} [TopologicalSpace X] (ν : ValuationSpace X)
    (A : ℕ → Opens X) (V₀ : Opens X) {J T : Finset ℕ} (hJT : J ⊆ T) (hV₀ : ν V₀ < ⊤)
    (hT : ∀ i ∈ T, ν (A i) < ⊤) :
    (∑ i ∈ J, (ν (A i) - ν (A i ⊓ ((T.filter (· < i)).sup A ⊔ V₀)))) ≤
      ν (J.sup A) - ν (J.sup A ⊓ V₀) := by
  have hterm : ∀ i ∈ J,
      ν (A i) - ν (A i ⊓ ((T.filter (· < i)).sup A ⊔ V₀)) ≤
        ν (A i) - ν (A i ⊓ ((J.filter (· < i)).sup A ⊔ V₀)) := by
    intro i _
    refine tsub_le_tsub_left (ν.mono (inf_le_inf_left (A i) ?_)) (ν (A i))
    refine sup_le_sup_right (Finset.sup_mono ?_) V₀
    exact Finset.filter_subset_filter _ hJT
  have hJ_fin : ∀ i ∈ J, ν (A i) < ⊤ := fun i hi ↦ hT i (hJT hi)
  have hJ_sup_fin : ν (J.sup A) < ⊤ :=
    (ν.map_finset_sup_le J A).trans_lt (ENNReal.sum_lt_top.mpr fun i hi ↦ hJ_fin i hi)
  calc
    (∑ i ∈ J, (ν (A i) - ν (A i ⊓ ((T.filter (· < i)).sup A ⊔ V₀))))
        ≤ ∑ i ∈ J, (ν (A i) - ν (A i ⊓ ((J.filter (· < i)).sup A ⊔ V₀))) :=
          Finset.sum_le_sum hterm
    _ = ν (J.sup A ⊔ V₀) - ν V₀ := sum_sub_inf_sup_eq_sub ν A V₀ J hV₀ hJ_fin
    _ = ν (J.sup A) - ν (J.sup A ⊓ V₀) :=
          valuation_sup_sub_eq_sub_inf ν (J.sup A) V₀ hJ_sup_fin hV₀

end ValuationTelescoping

/-! ### Well-definedness and continuity of `fV` -/

section FV

private lemma nnrat_cast_sum_ennreal {ι : Type*} (s : Finset ι) (f : ι → ℚ≥0) :
    (∑ i ∈ s, (f i : ℝ≥0∞)) = ((∑ i ∈ s, f i : ℚ≥0) : ℝ≥0∞) := by
  rw [← ENNReal.coe_nnratCast, NNRat.cast_sum, ENNReal.ofNNReal_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.coe_nnratCast]

private lemma nnrat_cast_lt_ennreal {p q : ℚ≥0} : (p : ℝ≥0∞) < (q : ℝ≥0∞) ↔ p < q := by
  rw [← ENNReal.coe_nnratCast p, ← ENNReal.coe_nnratCast q, ENNReal.coe_lt_coe, NNRat.cast_lt]

private lemma nnrat_cast_le_ennreal {p q : ℚ≥0} : (p : ℝ≥0∞) ≤ (q : ℝ≥0∞) ↔ p ≤ q := by
  rw [← ENNReal.coe_nnratCast p, ← ENNReal.coe_nnratCast q, ENNReal.coe_le_coe, NNRat.cast_le]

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

private lemma nnrat_cast_mul_ennreal (a b : ℚ≥0) :
    ((a * b : ℚ≥0) : ℝ≥0∞) = (a : ℝ≥0∞) * (b : ℝ≥0∞) := by
  rw [← ENNReal.coe_nnratCast, NNRat.cast_mul, ENNReal.coe_mul, ENNReal.coe_nnratCast,
    ENNReal.coe_nnratCast]

private lemma nnrat_cast_eq_ofReal (q : ℚ≥0) :
    (q : ℝ≥0∞) = ENNReal.ofReal (q : ℝ) := by
  rw [← ENNReal.coe_nnratCast, ← ENNReal.ofReal_coe_nnreal]
  rfl

private lemma exists_nnrat_btwn_ennreal {q : ℚ≥0} {y : ℝ≥0∞} (hy : (q : ℝ≥0∞) < y) :
    ∃ β : ℚ≥0, q < β ∧ (β : ℝ≥0∞) ≤ y := by
  by_cases hyTop : y = ⊤
  · subst hyTop
    exact ⟨q + 1, lt_add_one q, le_top⟩
  · have hq_toReal : (q : ℝ≥0∞).toReal = (q : ℝ) := by
      rw [nnrat_cast_eq_ofReal q, ENNReal.toReal_ofReal (NNRat.cast_nonneg q)]
    have hlt_real : (q : ℝ) < y.toReal := by
      rw [← hq_toReal]
      exact ENNReal.toReal_strict_mono hyTop hy
    obtain ⟨β, hqβ, hβy⟩ := exists_rat_btwn hlt_real
    have hβ_nn : (0 : ℚ) ≤ β := Rat.cast_nonneg.mp ((Rat.cast_nonneg.mpr q.2).trans hqβ.le)
    let β' : ℚ≥0 := ⟨β, hβ_nn⟩
    refine ⟨β', ?_, ?_⟩
    · exact NNRat.cast_lt.mp (Rat.cast_lt.mp hqβ)
    · rw [nnrat_cast_eq_ofReal β', ← ENNReal.ofReal_toReal hyTop]
      exact ENNReal.ofReal_le_ofReal hβy.le

private lemma exists_nnrat_shrink_of_mem_fVSet {α : Type*} {r : α → α → Prop}
    {ν : ValuationSpace (IdealSpace r)} {s : α →₀ ℚ≥0} (hs : s ∈ fVSet r ν) :
    ∃ α₀ : ℚ≥0, α₀ < 1 ∧
      ∀ F : Finset α, F.Nonempty → F ⊆ s.support →
        (∑ b ∈ F, (s b : ℝ≥0∞)) < (α₀ : ℝ≥0∞) * ν (F.sup (IdealSpace.basicOpen r)) := by
  classical
  let P : Finset (Finset α) := s.support.powerset.filter Finset.Nonempty
  have hratio : ∀ F : Finset α, ∃ a : ℚ≥0, a < 1 ∧
      (F.Nonempty → F ⊆ s.support →
        (∑ b ∈ F, (s b : ℝ≥0∞)) < (a : ℝ≥0∞) * ν (F.sup (IdealSpace.basicOpen r))) := by
    intro F
    by_cases hF : F.Nonempty ∧ F ⊆ s.support
    · have hq_pos : 0 < ∑ b ∈ F, s b := by
        obtain ⟨b₀, hb₀⟩ := hF.1
        have hb₀_pos : 0 < s b₀ := (Finsupp.mem_support_iff.mp (hF.2 hb₀)).bot_lt
        exact Finset.sum_pos' (fun _ _ ↦ zero_le) ⟨b₀, hb₀, hb₀_pos⟩
      have hsF : ((∑ b ∈ F, s b : ℚ≥0) : ℝ≥0∞) < ν (F.sup (IdealSpace.basicOpen r)) := by
        rw [← nnrat_cast_sum_ennreal]
        exact (mem_fVSet_iff.mp hs) F hF.1 hF.2
      obtain ⟨β, hqβ, hβν⟩ := exists_nnrat_btwn_ennreal hsF
      have hβ_pos : 0 < β := hq_pos.trans hqβ
      let q : ℚ≥0 := ∑ b ∈ F, s b
      let a : ℚ≥0 := (1 + q / β) / 2
      have hdiv_lt : (q : ℚ) / (β : ℚ) < 1 := by
        have h1 : q / β < 1 := (div_lt_one hβ_pos).mpr hqβ
        exact_mod_cast h1
      have ha_lt : a < 1 := by
        rw [← NNRat.cast_lt (K := ℚ)]
        dsimp only [a]; push_cast; linarith
      refine ⟨a, ha_lt, fun _ _ ↦ ?_⟩
      have hq_lt_aβ : q < a * β := by
        have h1 : q / β < a := by
          rw [← NNRat.cast_lt (K := ℚ)]
          dsimp only [a]; push_cast; linarith
        exact (div_lt_iff₀ hβ_pos).mp h1
      calc
        (∑ b ∈ F, (s b : ℝ≥0∞)) = (q : ℝ≥0∞) := nnrat_cast_sum_ennreal F s
        _ < ((a * β : ℚ≥0) : ℝ≥0∞) := nnrat_cast_lt_ennreal.mpr hq_lt_aβ
        _ = (a : ℝ≥0∞) * (β : ℝ≥0∞) := nnrat_cast_mul_ennreal a β
        _ ≤ (a : ℝ≥0∞) * ν (F.sup (IdealSpace.basicOpen r)) := by gcongr
    · exact ⟨0, zero_lt_one, fun h1 h2 ↦ False.elim (hF ⟨h1, h2⟩)⟩
  choose a ha_lt ha_spec using hratio
  let α₀ : ℚ≥0 := P.sup a
  refine ⟨α₀, ?_, fun F hF hFs ↦ ?_⟩
  · dsimp only [α₀]
    rw [Finset.sup_lt_iff (zero_lt_one : (0 : ℚ≥0) < 1)]
    intro F _
    exact ha_lt F
  · have hFP : F ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hFs, hF⟩
    have hle : (a F : ℝ≥0∞) ≤ (α₀ : ℝ≥0∞) := by
      rw [← ENNReal.coe_nnratCast, ← ENNReal.coe_nnratCast, ENNReal.coe_le_coe, NNRat.cast_le]
      exact Finset.le_sup hFP
    exact (ha_spec F hF hFs).trans_le (by gcongr)

private def cSet {α : Type*} (r : α → α → Prop) (D G : Finset α) : Set α :=
  {c : α | ∀ b ∈ D, r b c ↔ b ∈ G}

private lemma cSet_disjoint {α : Type*} {r : α → α → Prop} {D G₁ G₂ : Finset α}
    (hG₁ : G₁ ⊆ D) (hG₂ : G₂ ⊆ D) (hne : G₁ ≠ G₂) :
    Disjoint (cSet r D G₁) (cSet r D G₂) := by
  rw [Set.disjoint_left]
  intro c hc₁ hc₂
  apply hne
  ext b
  constructor
  · intro hb
    exact (hc₂ b (hG₁ hb)).mp ((hc₁ b (hG₁ hb)).mpr hb)
  · intro hb
    exact (hc₁ b (hG₂ hb)).mp ((hc₂ b (hG₂ hb)).mpr hb)

private lemma basicOpen_le_interBasicOpen_of_mem_cSet {α : Type*} {r : α → α → Prop}
    {D G : Finset α} (hGD : G ⊆ D) {c : α} (hc : c ∈ cSet r D G) :
    IdealSpace.basicOpen r c ≤ interBasicOpen r G := by
  intro I hcI
  rw [mem_interBasicOpen_iff]
  intro b hbG
  exact I.lower (IdealSpace.mem_basicOpen_iff.mp hcI) ((hc b (hGD hbG)).mpr hbG)

private lemma interBasicOpen_eq_iSup_cSet_sup_diffBasicOpen {α : Type*} {r : α → α → Prop}
    (hr : IsTrans α r) {D G : Finset α} (hGne : G.Nonempty) (hGD : G ⊆ D) :
    interBasicOpen r G =
      (⨆ c : {c : α // c ∈ cSet r D G}, IdealSpace.basicOpen r c.1) ⊔ diffBasicOpen r D G := by
  refine le_antisymm ?_ (sup_le (iSup_le fun c ↦ basicOpen_le_interBasicOpen_of_mem_cSet hGD c.2)
    (diffBasicOpen_le_interBasicOpen r D G))
  intro I hIU
  by_cases hIV : I ∈ diffBasicOpen r D G
  · exact Opens.mem_sup.mpr (Or.inr hIV)
  · rw [mem_interBasicOpen_iff] at hIU
    rw [mem_diffBasicOpen_iff] at hIV
    push Not at hIV
    have hnot : ∀ b ∈ D, b ∈ I → b ∈ G := by
      intro b hbD hbI
      by_contra hbG
      exact hIV hIU b hbD hbG hbI
    obtain ⟨c, hcI, hGc⟩ := I.directed_finset hr hGne fun b hbG ↦ hIU b hbG
    have hcC : c ∈ cSet r D G := fun b hbD ↦
      ⟨fun hbc ↦ hnot b hbD (I.lower hcI hbc), fun hbG ↦ hGc b hbG⟩
    refine Opens.mem_sup.mpr (Or.inl (Opens.mem_iSup.mpr ⟨⟨c, hcC⟩, ?_⟩))
    exact IdealSpace.mem_basicOpen_iff.mpr hcI

private lemma nonempty_cSet_of_diff_lt_inter {α : Type*} {r : α → α → Prop}
    (hr : IsTrans α r) {D G : Finset α} (hGne : G.Nonempty) (hGD : G ⊆ D)
    {ν : ValuationSpace (IdealSpace r)}
    (hlt : ν (diffBasicOpen r D G) < ν (interBasicOpen r G)) :
    (cSet r D G).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have heq : interBasicOpen r G = diffBasicOpen r D G := by
    rw [interBasicOpen_eq_iSup_cSet_sup_diffBasicOpen hr hGne hGD]
    have hbot : (⨆ c : {c : α // c ∈ cSet r D G}, IdealSpace.basicOpen r c.1) = ⊥ := by
      refine iSup_eq_bot.mpr fun c ↦ False.elim ?_
      have hc : c.1 ∈ (∅ : Set α) := hne ▸ c.2
      exact Set.notMem_empty c.1 hc
    rw [hbot, bot_sup_eq]
  rw [heq] at hlt
  exact lt_irrefl _ hlt

private lemma cSet_iSup_eq_of_surjective {α : Type*} {r : α → α → Prop}
    {D G : Finset α} (e : ℕ → {c : α // c ∈ cSet r D G}) (he : Function.Surjective e) :
    (⨆ i : ℕ, IdealSpace.basicOpen r (e i).1) =
      ⨆ c : {c : α // c ∈ cSet r D G}, IdealSpace.basicOpen r c.1 := by
  refine le_antisymm (iSup_le fun i ↦ le_iSup (fun c : {c : α // c ∈ cSet r D G} ↦
    IdealSpace.basicOpen r c.1) (e i)) (iSup_le fun c ↦ ?_)
  obtain ⟨i, rfl⟩ := he c
  exact le_iSup (fun k : ℕ ↦ IdealSpace.basicOpen r (e k).1) i

private lemma exists_local_approx {α : Type*} [Countable α] {r : α → α → Prop}
    (hr : IsTrans α r) (ν : ValuationSpace (IdealSpace r)) (D : Finset α)
    {α₀ M : ℚ≥0} (hα_pos : 0 < α₀) (hα_lt : α₀ < 1) (hM_pos : 0 < M)
    {G : Finset α} (hGne : G.Nonempty) (hGD : G ⊆ D) :
    ∃ sG : α →₀ ℚ≥0, (sG.support : Set α) ⊆ cSet r D G ∧
      (∀ F : Finset α, F.Nonempty → F ⊆ sG.support →
        (∀ c ∈ F, ν (IdealSpace.basicOpen r c) < ⊤) →
        (∑ c ∈ F, (sG c : ℝ≥0∞)) <
          ν (F.sup (IdealSpace.basicOpen r)) -
            ν (F.sup (IdealSpace.basicOpen r) ⊓ diffBasicOpen r D G)) ∧
      (ν (interBasicOpen r G) < ⊤ →
        (α₀ : ℝ≥0∞) * (ν (interBasicOpen r G) - ν (diffBasicOpen r D G)) ≤
          ∑ c ∈ sG.support, (sG c : ℝ≥0∞)) ∧
      (ν (diffBasicOpen r D G) < ⊤ → ν (interBasicOpen r G) = ⊤ →
        (M : ℝ≥0∞) ≤ ∑ c ∈ sG.support, (sG c : ℝ≥0∞)) := by
  classical
  let U_G := interBasicOpen r G
  let V_G := diffBasicOpen r D G
  have hVU : V_G ≤ U_G := diffBasicOpen_le_interBasicOpen r D G
  by_cases heq : ν V_G = ν U_G
  · refine ⟨0, by simp, fun F hF hFs _ ↦ ?_, fun _ ↦ ?_, fun hVfin hUTop ↦ ?_⟩
    · simp only [Finsupp.support_zero, Finset.subset_empty] at hFs
      exact False.elim (Finset.Nonempty.ne_empty hF hFs)
    · simp [U_G, V_G, heq]
    · rw [heq, hUTop] at hVfin
      exact False.elim (lt_irrefl ⊤ hVfin)
  · have hlt : ν V_G < ν U_G := lt_of_le_of_ne (ν.mono hVU) heq
    have hV_fin : ν V_G < ⊤ := hlt.trans_le le_top
    have hCne : (cSet r D G).Nonempty := nonempty_cSet_of_diff_lt_inter hr hGne hGD hlt
    by_cases htop : ∃ c ∈ cSet r D G, ν (IdealSpace.basicOpen r c) = ⊤
    · obtain ⟨c, hcC, hcTop⟩ := htop
      refine ⟨Finsupp.single c M, ?_, fun F hF hFs hFfin ↦ ?_, fun hUfin ↦ ?_, fun _ _ ↦ ?_⟩
      · intro x hx
        rw [Finset.mem_coe, Finsupp.support_single c hM_pos.ne',
          Finset.mem_singleton] at hx
        exact hx ▸ hcC
      · rw [Finsupp.support_single c hM_pos.ne', Finset.subset_singleton_iff] at hFs
        rcases hFs with rfl | rfl
        · exact False.elim (Finset.Nonempty.ne_empty hF rfl)
        · exact False.elim ((hFfin c (Finset.mem_singleton_self c)).ne hcTop)
      · have hle : IdealSpace.basicOpen r c ≤ U_G :=
          basicOpen_le_interBasicOpen_of_mem_cSet hGD hcC
        have hUTop : ν U_G = ⊤ := top_unique (hcTop ▸ ν.mono hle)
        exact False.elim (hUfin.ne hUTop)
      · rw [Finsupp.support_single c hM_pos.ne', Finset.sum_singleton,
          Finsupp.single_eq_same]
    · push Not at htop
      have hc_fin : ∀ c ∈ cSet r D G, ν (IdealSpace.basicOpen r c) < ⊤ :=
        fun c hc ↦ lt_top_iff_ne_top.mpr (htop c hc)
      have : Nonempty {c : α // c ∈ cSet r D G} := hCne.to_subtype
      obtain ⟨e, he⟩ := exists_surjective_nat {c : α // c ∈ cSet r D G}
      let cSeq : ℕ → α := fun i ↦ (e i).1
      let A : ℕ → Opens (IdealSpace r) := fun i ↦ IdealSpace.basicOpen r (cSeq i)
      let W : ℕ → Opens (IdealSpace r) := fun n ↦ (Finset.range (n + 1)).sup A ⊔ V_G
      have hW_mono : Monotone W := fun m n hmn ↦
        sup_le_sup_right (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hmn))) V_G
      have hW_sup : (⨆ n : ℕ, W n) = U_G := by
        dsimp only [U_G]
        rw [interBasicOpen_eq_iSup_cSet_sup_diffBasicOpen hr hGne hGD,
          ← cSet_iSup_eq_of_surjective e he]
        refine le_antisymm (iSup_le fun n ↦ sup_le_sup_right (Finset.sup_le fun i _ ↦
          le_iSup A i) V_G) (sup_le (iSup_le fun i ↦ ?_) ?_)
        · exact (le_sup_left.trans'
            (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self i)))).trans (le_iSup W i)
        · exact le_sup_right.trans (le_iSup W 0)
      have hν_sup : ν U_G = ⨆ n : ℕ, ν (W n) := by
        rw [← hW_sup]
        exact ν.map_iSup_eq_iSup hW_mono.directed_le
      let mid : ℚ≥0 := (1 + α₀) / 2
      have hα_lt_q : (α₀ : ℚ) < 1 := by exact_mod_cast hα_lt
      have hα_mid : α₀ < mid := by
        rw [← NNRat.cast_lt (K := ℚ)]
        dsimp only [mid]; push_cast; linarith
      have hmid_lt : mid < 1 := by
        rw [← NNRat.cast_lt (K := ℚ)]
        dsimp only [mid]; push_cast; linarith
      have hmid_pos : 0 < mid := hα_pos.trans hα_mid
      have hmid_e_pos : (0 : ℝ≥0∞) < (mid : ℝ≥0∞) := by
        rw [← ENNReal.coe_zero, ← ENNReal.coe_nnratCast, ENNReal.coe_lt_coe, NNRat.cast_pos]
        exact hmid_pos
      have hmid_e_ne_top : (mid : ℝ≥0∞) ≠ ⊤ := by
        rw [← ENNReal.coe_nnratCast]; exact ENNReal.coe_ne_top
      let target : ℝ≥0∞ := if ν U_G < ⊤ then (α₀ : ℝ≥0∞) * (ν U_G - ν V_G) else (M : ℝ≥0∞)
      have htarget_lt : target < (mid : ℝ≥0∞) * (ν U_G - ν V_G) := by
        dsimp only [target]
        split_ifs with hUfin
        · have hsub_pos : 0 < ν U_G - ν V_G := tsub_pos_of_lt hlt
          have hsub_ne_top : ν U_G - ν V_G ≠ ⊤ := (tsub_le_self.trans_lt hUfin).ne
          rw [mul_comm (α₀ : ℝ≥0∞), mul_comm (mid : ℝ≥0∞)]
          exact ENNReal.mul_lt_mul_right hsub_pos.ne' hsub_ne_top (nnrat_cast_lt_ennreal.mpr hα_mid)
        · have hUTop : ν U_G = ⊤ := top_le_iff.mp (le_of_not_gt hUfin)
          have hsubTop : ν U_G - ν V_G = ⊤ := by
            rw [hUTop]; exact ENNReal.top_sub hV_fin.ne
          rw [hsubTop, ENNReal.mul_top hmid_e_pos.ne', ← ENNReal.coe_nnratCast]
          exact ENNReal.coe_lt_top
      have hdiv_lt : target / (mid : ℝ≥0∞) + ν V_G < ν U_G := by
        have h1 : target / (mid : ℝ≥0∞) < ν U_G - ν V_G := by
          refine (ENNReal.div_lt_iff (Or.inl hmid_e_pos.ne') (Or.inl hmid_e_ne_top)).mpr ?_
          simpa [mul_comm] using htarget_lt
        have h2 : target / (mid : ℝ≥0∞) + ν V_G < (ν U_G - ν V_G) + ν V_G :=
          ENNReal.add_lt_add_right hV_fin.ne h1
        rwa [tsub_add_cancel_of_le (ν.mono hVU)] at h2
      rw [hν_sup] at hdiv_lt
      obtain ⟨n₀, hn₀⟩ := lt_iSup_iff.mp hdiv_lt
      have hW_n₀ : target ≤ (mid : ℝ≥0∞) * (ν (W n₀) - ν V_G) := by
        have hsub : target / (mid : ℝ≥0∞) < ν (W n₀) - ν V_G := by
          by_contra! hle
          have h2 := add_le_add_left hle (ν V_G)
          rw [tsub_add_cancel_of_le (le_add_self.trans hn₀.le)] at h2
          exact hn₀.not_ge h2
        have hmul : target / (mid : ℝ≥0∞) * (mid : ℝ≥0∞) ≤ (ν (W n₀) - ν V_G) * (mid : ℝ≥0∞) := by
          gcongr
        rw [ENNReal.div_mul_cancel hmid_e_pos.ne' hmid_e_ne_top] at hmul
        simpa [mul_comm] using hmul
      let T : Finset ℕ := Finset.range (n₀ + 1)
      let p : ℕ → ℝ≥0∞ := fun i ↦ ν (A i) - ν (A i ⊓ ((Finset.range i).sup A ⊔ V_G))
      have hp_fin : ∀ i : ℕ, p i < ⊤ := fun i ↦ tsub_le_self.trans_lt (hc_fin (cSeq i) (e i).2)
      have hfilt_range : ∀ i ∈ T, T.filter (· < i) = Finset.range i := by
        intro i hi
        have hi_lt : i < n₀ + 1 := Finset.mem_range.mp hi
        ext k
        simp only [Finset.mem_filter, T, Finset.mem_range]
        exact ⟨fun ⟨_, hki⟩ ↦ hki, fun hki ↦ ⟨hki.trans hi_lt, hki⟩⟩
      have hsum_p : (∑ i ∈ T, p i) = ν (W n₀) - ν V_G := by
        have hcongr : (∑ i ∈ T, p i) =
            ∑ i ∈ T, (ν (A i) - ν (A i ⊓ ((T.filter (· < i)).sup A ⊔ V_G))) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [hfilt_range i hi]
        rw [hcongr]
        exact sum_sub_inf_sup_eq_sub ν A V_G T hV_fin fun i _ ↦ hc_fin (cSeq i) (e i).2
      have hp_inj : ∀ i : ℕ, 0 < p i → ∀ k < i, cSeq k ≠ cSeq i := by
        intro i hpi k hki hEq
        have hle : A i ≤ (Finset.range i).sup A ⊔ V_G := by
          have hAk : A i = A k := by simp only [A, hEq]
          exact hAk ▸ (Finset.le_sup (f := A) (Finset.mem_range.mpr hki)).trans le_sup_left
        have h0 : p i = 0 := by simp only [p, inf_of_le_left hle, tsub_self]
        exact hpi.ne' h0
      have hq_ex : ∀ i : ℕ, ∃ q : ℚ≥0, (0 < p i → 0 < q ∧
          (mid : ℝ≥0∞) * p i ≤ (q : ℝ≥0∞) ∧ (q : ℝ≥0∞) < p i) := by
        intro i
        by_cases hpi : 0 < p i
        · have hp_ne_top : p i ≠ ⊤ := (hp_fin i).ne
          have hp_real_pos : 0 < (p i).toReal := ENNReal.toReal_pos hpi.ne' hp_ne_top
          have hmul_lt : (mid : ℝ) * (p i).toReal < (p i).toReal :=
            mul_lt_of_lt_one_left hp_real_pos (by exact_mod_cast hmid_lt)
          obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hmul_lt
          have hq_pos : 0 < q := by
            have h0 : (0 : ℝ) < (mid : ℝ) * (p i).toReal :=
              mul_pos (by exact_mod_cast hmid_pos) hp_real_pos
            exact_mod_cast h0.trans hq_lo
          let q' : ℚ≥0 := ⟨q, hq_pos.le⟩
          refine ⟨q', fun _ ↦ ⟨Rat.cast_pos.mp (by exact_mod_cast hq_pos), ?_, ?_⟩⟩
          · rw [← ENNReal.ofReal_toReal hp_ne_top, nnrat_cast_eq_ofReal mid,
              ← ENNReal.ofReal_mul (NNRat.cast_nonneg mid), nnrat_cast_eq_ofReal q']
            exact ENNReal.ofReal_le_ofReal hq_lo.le
          · rw [← ENNReal.ofReal_toReal hp_ne_top, nnrat_cast_eq_ofReal q',
              ENNReal.ofReal_lt_ofReal_iff hp_real_pos]
            exact hq_hi
        · exact ⟨0, fun h ↦ False.elim (hpi h)⟩
      choose q hq_spec using hq_ex
      let I₀ : Finset ℕ := T.filter (fun i ↦ 0 < p i)
      let sG : α →₀ ℚ≥0 := ∑ i ∈ I₀, Finsupp.single (cSeq i) (q i)
      have hc_injOn : ∀ i ∈ I₀, ∀ j ∈ I₀, cSeq i = cSeq j → i = j := by
        intro i hi j hj hEq
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact False.elim (hp_inj j (Finset.mem_filter.mp hj).2 i hij hEq)
        · rfl
        · exact False.elim (hp_inj i (Finset.mem_filter.mp hi).2 j hji hEq.symm)
      have hsG_apply : ∀ i ∈ I₀, sG (cSeq i) = q i := fun i hi ↦ by
        dsimp only [sG]
        rw [finsupp_finset_sum_apply, Finset.sum_eq_single_of_mem i hi]
        · exact Finsupp.single_eq_same
        · exact fun j hj hji ↦ Finsupp.single_eq_of_ne fun hEq ↦ hji (hc_injOn j hj i hi hEq.symm)
      have hsG_supp : sG.support = I₀.image cSeq := by
        ext c
        simp only [Finsupp.mem_support_iff, Finset.mem_image]
        constructor
        · intro hne
          dsimp only [sG] at hne
          rw [finsupp_finset_sum_apply] at hne
          obtain ⟨i, hi, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          refine ⟨i, hi, by_contra fun hne' ↦ hi_ne (Finsupp.single_eq_of_ne (Ne.symm hne'))⟩
        · rintro ⟨i, hi, rfl⟩
          rw [hsG_apply i hi]
          exact (hq_spec i (Finset.mem_filter.mp hi).2).1.ne'
      have htarget_le_sum : target ≤ ∑ c ∈ sG.support, (sG c : ℝ≥0∞) := by
        refine hW_n₀.trans ?_
        rw [← hsum_p]
        have hsum_I₀ : (∑ i ∈ T, p i) = ∑ i ∈ I₀, p i := by
          rw [← Finset.sum_filter_add_sum_filter_not T (fun i ↦ 0 < p i)]
          have hzero : (∑ i ∈ T.filter (fun i ↦ ¬ 0 < p i), p i) = 0 :=
            Finset.sum_eq_zero fun i hi ↦
              le_antisymm (le_of_not_gt (Finset.mem_filter.mp hi).2) zero_le
          rw [hzero, add_zero]
        rw [hsum_I₀, Finset.mul_sum, hsG_supp, Finset.sum_image hc_injOn]
        exact Finset.sum_le_sum fun i hi ↦ by
          rw [hsG_apply i hi]; exact (hq_spec i (Finset.mem_filter.mp hi).2).2.1
      refine ⟨sG, ?_, fun F hF hFs _ ↦ ?_, fun hUfin ↦ ?_, fun _ hUTop ↦ ?_⟩
      · intro c hc
        rw [Finset.mem_coe, hsG_supp, Finset.mem_image] at hc
        obtain ⟨i, _, rfl⟩ := hc
        exact (e i).2
      · let J : Finset ℕ := I₀.filter (fun i ↦ cSeq i ∈ F)
        have hJ_ne : J.Nonempty := by
          obtain ⟨c, hcF⟩ := hF
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hsG_supp ▸ hFs hcF)
          exact ⟨i, Finset.mem_filter.mpr ⟨hi, hcF⟩⟩
        have hJ_sub : J ⊆ T := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
        have hJ_bij : Finset.image cSeq J = F := by
          ext c
          simp only [Finset.mem_image, J, Finset.mem_filter]
          constructor
          · rintro ⟨i, ⟨_, hcF⟩, rfl⟩; exact hcF
          · intro hcF
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hsG_supp ▸ hFs hcF)
            exact ⟨i, ⟨hi, hcF⟩, rfl⟩
        have hJ_sup : J.sup A = F.sup (IdealSpace.basicOpen r) := by
          rw [← hJ_bij, Finset.sup_image]; rfl
        have hsum_F : (∑ c ∈ F, (sG c : ℝ≥0∞)) = ∑ i ∈ J, (q i : ℝ≥0∞) := by
          rw [← hJ_bij, Finset.sum_image fun i hi j hj hEq ↦
            hc_injOn i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hEq]
          exact Finset.sum_congr rfl fun i hi ↦ by rw [hsG_apply i (Finset.mem_filter.mp hi).1]
        have hlt_p : (∑ i ∈ J, (q i : ℝ≥0∞)) < ∑ i ∈ J, p i :=
          ennreal_sum_lt_sum_of_nonempty hJ_ne fun i hi ↦
            (hq_spec i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2).2.2
        have hp_bound : (∑ i ∈ J, p i) ≤ ν (J.sup A) - ν (J.sup A ⊓ V_G) := by
          have hcongr : (∑ i ∈ J, p i) =
              ∑ i ∈ J, (ν (A i) - ν (A i ⊓ ((T.filter (· < i)).sup A ⊔ V_G))) :=
            Finset.sum_congr rfl fun i hi ↦ by rw [hfilt_range i (hJ_sub hi)]
          rw [hcongr]
          exact sum_sub_inf_sup_le_sub ν A V_G hJ_sub hV_fin fun i _ ↦ hc_fin (cSeq i) (e i).2
        rw [hsum_F, ← hJ_sup]
        exact hlt_p.trans_le hp_bound
      · have htarget_eq : target = (α₀ : ℝ≥0∞) * (ν U_G - ν V_G) := by
          dsimp only [target]
          split_ifs with h
          · rfl
          · exact False.elim (h hUfin)
        exact htarget_eq ▸ htarget_le_sum
      · have hnot : ¬ ν U_G < ⊤ := by dsimp only [U_G]; rw [hUTop]; exact lt_irrefl ⊤
        have htarget_eq : target = (M : ℝ≥0∞) := by
          dsimp only [target]; split_ifs; rfl
        exact htarget_eq ▸ htarget_le_sum

private lemma finsupp_sum_disjoint_support {α : Type*} [DecidableEq α] {r : α → α → Prop}
    (D : Finset α) (sG : Finset α → α →₀ ℚ≥0)
    (hsG_supp : ∀ G ∈ D.powerset.filter Finset.Nonempty, ((sG G).support : Set α) ⊆ cSet r D G) :
    let P₀ := D.powerset.filter Finset.Nonempty
    (∀ G₁ ∈ P₀, ∀ G₂ ∈ P₀, G₁ ≠ G₂ → Disjoint (sG G₁).support (sG G₂).support) ∧
    (∀ G ∈ P₀, ∀ c ∈ (sG G).support, (∑ G' ∈ P₀, sG G') c = sG G c) ∧
    (∑ G ∈ P₀, sG G).support = P₀.biUnion (fun G ↦ (sG G).support) := by
  intro P₀
  have hdisj : ∀ G₁ ∈ P₀, ∀ G₂ ∈ P₀, G₁ ≠ G₂ → Disjoint (sG G₁).support (sG G₂).support := by
    intro G₁ hG₁ G₂ hG₂ hne
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    have hG₁D : G₁ ⊆ D := Finset.mem_powerset.mp (Finset.mem_filter.mp hG₁).1
    have hG₂D : G₂ ⊆ D := Finset.mem_powerset.mp (Finset.mem_filter.mp hG₂).1
    exact Set.disjoint_left.mp (cSet_disjoint hG₁D hG₂D hne) (hsG_supp G₁ hG₁ hc₁)
      (hsG_supp G₂ hG₂ hc₂)
  have hs_apply : ∀ G ∈ P₀, ∀ c ∈ (sG G).support, (∑ G' ∈ P₀, sG G') c = sG G c := by
    intro G hG c hc
    rw [finsupp_finset_sum_apply, Finset.sum_eq_single_of_mem G hG]
    intro G' hG' hne
    by_contra hc'
    exact Finset.disjoint_left.mp (hdisj G hG G' hG' hne.symm) hc (Finsupp.mem_support_iff.mpr hc')
  have hs_supp : (∑ G ∈ P₀, sG G).support = P₀.biUnion (fun G ↦ (sG G).support) := by
    ext c
    simp only [Finsupp.mem_support_iff, Finset.mem_biUnion]
    constructor
    · intro hne
      rw [finsupp_finset_sum_apply] at hne
      obtain ⟨G, hG, hGc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      exact ⟨G, hG, hGc⟩
    · rintro ⟨G, hG, hcG⟩
      rw [hs_apply G hG c (Finsupp.mem_support_iff.mpr hcG)]
      exact hcG
  exact ⟨hdisj, hs_apply, hs_supp⟩

private lemma mem_fVSet_of_sum_approx {α : Type*} {r : α → α → Prop}
    (ν : ValuationSpace (IdealSpace r)) (D : Finset α)
    (sG : Finset α → α →₀ ℚ≥0)
    (hsG_supp : ∀ G ∈ D.powerset.filter Finset.Nonempty, ((sG G).support : Set α) ⊆ cSet r D G)
    (hsG_sub : ∀ G ∈ D.powerset.filter Finset.Nonempty, ∀ F : Finset α, F.Nonempty →
      F ⊆ (sG G).support → (∀ c ∈ F, ν (IdealSpace.basicOpen r c) < ⊤) →
      (∑ c ∈ F, ((sG G) c : ℝ≥0∞)) <
        ν (F.sup (IdealSpace.basicOpen r)) -
          ν (F.sup (IdealSpace.basicOpen r) ⊓ diffBasicOpen r D G)) :
    (∑ G ∈ D.powerset.filter Finset.Nonempty, sG G) ∈ fVSet r ν := by
  classical
  let P₀ : Finset (Finset α) := D.powerset.filter Finset.Nonempty
  let s : α →₀ ℚ≥0 := ∑ G ∈ P₀, sG G
  obtain ⟨_, hs_apply, hs_supp⟩ := finsupp_sum_disjoint_support D sG hsG_supp
  rw [mem_fVSet_iff]
  intro F hF hFs
  suffices h : ∀ n : ℕ, ∀ F : Finset α, F.card = n → F.Nonempty → F ⊆ s.support →
      (∑ c ∈ F, (s c : ℝ≥0∞)) < ν (F.sup (IdealSpace.basicOpen r)) from
    h F.card F rfl hF hFs
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F hcard hF hFs
    by_cases hFtop : ν (F.sup (IdealSpace.basicOpen r)) = ⊤
    · rw [hFtop, nnrat_cast_sum_ennreal, ← ENNReal.coe_nnratCast]
      exact ENNReal.coe_lt_top
    · have hFfin : ∀ c ∈ F, ν (IdealSpace.basicOpen r c) < ⊤ := fun c hc ↦
        (ν.mono (Finset.le_sup hc)).trans_lt (lt_top_iff_ne_top.mpr hFtop)
      let Q : Finset (Finset α) := P₀.filter (fun G ↦ (F ∩ (sG G).support).Nonempty)
      have hQne : Q.Nonempty := by
        obtain ⟨c, hcF⟩ := hF
        obtain ⟨G, hGP₀, hcG⟩ := Finset.mem_biUnion.mp (hs_supp ▸ hFs hcF)
        exact ⟨G, Finset.mem_filter.mpr ⟨hGP₀, c, Finset.mem_inter.mpr ⟨hcF, hcG⟩⟩⟩
      obtain ⟨G, hGQ, hGmin⟩ := Q.exists_min_image Finset.card hQne
      have hGP₀ : G ∈ P₀ := (Finset.mem_filter.mp hGQ).1
      have hGD : G ⊆ D := Finset.mem_powerset.mp (Finset.mem_filter.mp hGP₀).1
      let F₁ : Finset α := F ∩ (sG G).support
      let F₂ : Finset α := F \ (sG G).support
      have hF₁ne : F₁.Nonempty := (Finset.mem_filter.mp hGQ).2
      have hF₁_sub : F₁ ⊆ (sG G).support := Finset.inter_subset_right
      have hF₁_fin : ∀ c ∈ F₁, ν (IdealSpace.basicOpen r c) < ⊤ :=
        fun c hc ↦ hFfin c (Finset.mem_inter.mp hc).1
      have hsum₁ : (∑ c ∈ F₁, (s c : ℝ≥0∞)) <
          ν (F₁.sup (IdealSpace.basicOpen r)) -
            ν (F₁.sup (IdealSpace.basicOpen r) ⊓ diffBasicOpen r D G) := by
        have hcongr : (∑ c ∈ F₁, (s c : ℝ≥0∞)) = ∑ c ∈ F₁, ((sG G) c : ℝ≥0∞) :=
          Finset.sum_congr rfl fun c hc ↦ by rw [hs_apply G hGP₀ c (hF₁_sub hc)]
        rw [hcongr]
        exact hsG_sub G hGP₀ F₁ hF₁ne hF₁_sub hF₁_fin
      rcases F₂.eq_empty_or_nonempty with hF₂empty | hF₂ne
      · have hFeq : F = F₁ := by
          ext c
          constructor
          · intro hc
            by_contra hc1
            have hc2 : c ∈ F₂ := Finset.mem_sdiff.mpr ⟨hc, fun hcG ↦
              hc1 (Finset.mem_inter.mpr ⟨hc, hcG⟩)⟩
            rw [hF₂empty] at hc2
            exact Finset.notMem_empty c hc2
          · exact fun hc ↦ (Finset.mem_inter.mp hc).1
        rw [hFeq]
        exact hsum₁.trans_le tsub_le_self
      · have hF₂_sub : F₂ ⊆ s.support := (Finset.sdiff_subset).trans hFs
        have hF₂_card : F₂.card < n := by
          rw [← hcard]
          obtain ⟨c, hc1⟩ := hF₁ne
          have hss : F₂ ⊂ F := by
            rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
            exact ⟨c, (Finset.mem_inter.mp hc1).1, fun hc2 ↦
              (Finset.mem_sdiff.mp hc2).2 (Finset.mem_inter.mp hc1).2⟩
          exact Finset.card_lt_card hss
        have hsum₂ : (∑ c ∈ F₂, (s c : ℝ≥0∞)) < ν (F₂.sup (IdealSpace.basicOpen r)) :=
          ih F₂.card hF₂_card F₂ rfl hF₂ne hF₂_sub
        have hF₁_le_U : F₁.sup (IdealSpace.basicOpen r) ≤ interBasicOpen r G :=
          Finset.sup_le fun c hc ↦
            basicOpen_le_interBasicOpen_of_mem_cSet hGD (hsG_supp G hGP₀ (hF₁_sub hc))
        have hF₂_le_collar : F₂.sup (IdealSpace.basicOpen r) ≤
            (D \ G).sup (IdealSpace.basicOpen r) := by
          refine Finset.sup_le fun c hc ↦ ?_
          obtain ⟨hcF, hcnG⟩ := Finset.mem_sdiff.mp hc
          obtain ⟨G', hG'P₀, hcG'⟩ := Finset.mem_biUnion.mp (hs_supp ▸ hFs hcF)
          have hG'Q : G' ∈ Q := Finset.mem_filter.mpr
            ⟨hG'P₀, c, Finset.mem_inter.mpr ⟨hcF, hcG'⟩⟩
          have hG'ne : G' ≠ G := fun h ↦ hcnG (h ▸ hcG')
          have hnot_sub : ¬ G' ⊆ G := fun hsub ↦
            hG'ne (Finset.eq_of_subset_of_card_le hsub (hGmin G' hG'Q))
          obtain ⟨b, hbG', hbG⟩ := Finset.not_subset.mp hnot_sub
          have hG'D : G' ⊆ D := Finset.mem_powerset.mp (Finset.mem_filter.mp hG'P₀).1
          have hbDG : b ∈ D \ G := Finset.mem_sdiff.mpr ⟨hG'D hbG', hbG⟩
          have hbc : r b c := ((hsG_supp G' hG'P₀ hcG') b (hG'D hbG')).mpr hbG'
          exact (IdealSpace.basicOpen_mono hbc).trans (Finset.le_sup hbDG)
        have hinf_le : F₁.sup (IdealSpace.basicOpen r) ⊓ F₂.sup (IdealSpace.basicOpen r) ≤
            F₁.sup (IdealSpace.basicOpen r) ⊓ diffBasicOpen r D G := by
          refine le_inf inf_le_left ?_
          rw [diffBasicOpen_def]
          exact le_inf (inf_le_left.trans hF₁_le_U) (inf_le_right.trans hF₂_le_collar)
        have hW₁_fin : ν (F₁.sup (IdealSpace.basicOpen r)) < ⊤ :=
          (ν.mono (Finset.sup_mono Finset.inter_subset_left)).trans_lt (lt_top_iff_ne_top.mpr hFtop)
        have hW₂_fin : ν (F₂.sup (IdealSpace.basicOpen r)) < ⊤ :=
          (ν.mono (Finset.sup_mono Finset.sdiff_subset)).trans_lt (lt_top_iff_ne_top.mpr hFtop)
        have hF_union : F₁ ∪ F₂ = F := by
          ext c
          simp only [F₁, F₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          tauto
        have hF_disj : Disjoint F₁ F₂ := Finset.disjoint_left.mpr fun c h1 h2 ↦
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        have hF_split : (∑ c ∈ F, (s c : ℝ≥0∞)) =
            (∑ c ∈ F₁, (s c : ℝ≥0∞)) + ∑ c ∈ F₂, (s c : ℝ≥0∞) := by
          rw [← hF_union, Finset.sum_union hF_disj]
        have hsup_eq : F₁.sup (IdealSpace.basicOpen r) ⊔ F₂.sup (IdealSpace.basicOpen r) =
            F.sup (IdealSpace.basicOpen r) := by
          rw [← Finset.sup_union, hF_union]
        have hmod : (ν (F₁.sup (IdealSpace.basicOpen r)) -
              ν (F₁.sup (IdealSpace.basicOpen r) ⊓ F₂.sup (IdealSpace.basicOpen r))) +
              ν (F₂.sup (IdealSpace.basicOpen r)) =
            ν (F.sup (IdealSpace.basicOpen r)) := by
          rw [← valuation_sup_sub_eq_sub_inf ν _ _ hW₁_fin hW₂_fin, hsup_eq]
          exact tsub_add_cancel_of_le (ν.mono (Finset.sup_mono Finset.sdiff_subset))
        have hsub_le : ν (F₁.sup (IdealSpace.basicOpen r)) -
              ν (F₁.sup (IdealSpace.basicOpen r) ⊓ diffBasicOpen r D G) ≤
            ν (F₁.sup (IdealSpace.basicOpen r)) -
              ν (F₁.sup (IdealSpace.basicOpen r) ⊓ F₂.sup (IdealSpace.basicOpen r)) :=
          tsub_le_tsub_left (ν.mono hinf_le) _
        calc
          (∑ c ∈ F, (s c : ℝ≥0∞))
              = (∑ c ∈ F₁, (s c : ℝ≥0∞)) + ∑ c ∈ F₂, (s c : ℝ≥0∞) := hF_split
          _ < (ν (F₁.sup (IdealSpace.basicOpen r)) -
                ν (F₁.sup (IdealSpace.basicOpen r) ⊓ diffBasicOpen r D G)) +
                ν (F₂.sup (IdealSpace.basicOpen r)) := ENNReal.add_lt_add hsum₁ hsum₂
          _ ≤ (ν (F₁.sup (IdealSpace.basicOpen r)) -
                ν (F₁.sup (IdealSpace.basicOpen r) ⊓ F₂.sup (IdealSpace.basicOpen r))) +
                ν (F₂.sup (IdealSpace.basicOpen r)) := by gcongr
          _ = ν (F.sup (IdealSpace.basicOpen r)) := hmod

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

private lemma precV_of_sum_approx {α : Type*} {r : α → α → Prop}
    (ν : ValuationSpace (IdealSpace r)) (D : Finset α)
    (sG : Finset α → α →₀ ℚ≥0)
    (hsG_supp : ∀ G ∈ D.powerset.filter Finset.Nonempty, ((sG G).support : Set α) ⊆ cSet r D G)
    {α₀ M : ℚ≥0}
    (hsG_fin : ∀ G ∈ D.powerset.filter Finset.Nonempty, ν (interBasicOpen r G) < ⊤ →
      (α₀ : ℝ≥0∞) * (ν (interBasicOpen r G) - ν (diffBasicOpen r D G)) ≤
        ∑ c ∈ (sG G).support, ((sG G) c : ℝ≥0∞))
    (hsG_top : ∀ G ∈ D.powerset.filter Finset.Nonempty,
      ν (diffBasicOpen r D G) < ⊤ → ν (interBasicOpen r G) = ⊤ →
      (M : ℝ≥0∞) ≤ ∑ c ∈ (sG G).support, ((sG G) c : ℝ≥0∞))
    (ri : α →₀ ℚ≥0) (hri_D : ri.support ⊆ D)
    (hri_M : ∑ b ∈ ri.support, ri b < M)
    (hri_α : ∀ F : Finset α, F.Nonempty → F ⊆ ri.support →
      (∑ b ∈ F, (ri b : ℝ≥0∞)) < (α₀ : ℝ≥0∞) * ν (F.sup (IdealSpace.basicOpen r))) :
    precV r ri (∑ G ∈ D.powerset.filter Finset.Nonempty, sG G) := by
  classical
  let P₀ : Finset (Finset α) := D.powerset.filter Finset.Nonempty
  let s : α →₀ ℚ≥0 := ∑ G ∈ P₀, sG G
  obtain ⟨hdisj, hs_apply, hs_supp⟩ := finsupp_sum_disjoint_support D sG hsG_supp
  rw [precV_iff]
  intro F hF hFs
  let P : Finset (Finset α) := P₀.filter (fun G ↦ (G ∩ F).Nonempty)
  have hP_sub_P₀ : P ⊆ P₀ := Finset.filter_subset _ _
  have hP_sub : ∀ G ∈ P, G.Nonempty ∧ G ⊆ D := fun G hG ↦ by
    have hG₀ := Finset.mem_filter.mp (hP_sub_P₀ hG)
    exact ⟨hG₀.2, Finset.mem_powerset.mp hG₀.1⟩
  have hP_up : ∀ ⦃G₁ G₂ : Finset α⦄, G₁ ∈ P → G₁ ⊆ G₂ → G₂ ⊆ D → G₂ ∈ P := by
    intro G₁ G₂ hG₁ h₁₂ h₂D
    obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hG₁).2
    have hb₁ := Finset.mem_inter.mp hb
    have hG₂ne : G₂.Nonempty := ⟨b, h₁₂ hb₁.1⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h₂D, hG₂ne⟩,
      b, Finset.mem_inter.mpr ⟨h₁₂ hb₁.1, hb₁.2⟩⟩
  have hP_sup : P.sup (interBasicOpen r) = F.sup (IdealSpace.basicOpen r) := by
    refine le_antisymm (Finset.sup_le fun G hG ↦ ?_) (Finset.sup_le fun b hbF ↦ ?_)
    · obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hG).2
      have hb' := Finset.mem_inter.mp hb
      exact (interBasicOpen_antitone (Finset.singleton_subset_iff.mpr hb'.1)).trans
        (by
          have hsing : interBasicOpen r {b} = IdealSpace.basicOpen r b := by
            rw [interBasicOpen_def, Finset.inf_singleton]
          rw [hsing]
          exact Finset.le_sup hb'.2)
    · have hbP : ({b} : Finset α) ∈ P := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
          Finset.singleton_nonempty b⟩, b, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self b, hbF⟩⟩
        exact Finset.singleton_subset_iff.mpr (hri_D (hFs hbF))
      have hsing : interBasicOpen r {b} = IdealSpace.basicOpen r b := by
        rw [interBasicOpen_def, Finset.inf_singleton]
      exact hsing ▸ Finset.le_sup hbP
  let targetFin := s.support.filter (fun c ↦ ∃ b ∈ F, r b c)
  have hbiU_sub : P.biUnion (fun G ↦ (sG G).support) ⊆ targetFin := by
    intro c hc
    obtain ⟨G, hGP, hcG⟩ := Finset.mem_biUnion.mp hc
    have hGP₀ : G ∈ P₀ := hP_sub_P₀ hGP
    have hGD : G ⊆ D := (hP_sub G hGP).2
    obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hGP).2
    have hb' := Finset.mem_inter.mp hb
    have hbc : r b c := ((hsG_supp G hGP₀ hcG) b (hGD hb'.1)).mpr hb'.1
    refine Finset.mem_filter.mpr ⟨hs_supp ▸ Finset.mem_biUnion.mpr ⟨G, hGP₀, hcG⟩, b, hb'.2, hbc⟩
  have hsum_biU : (∑ G ∈ P, ∑ c ∈ (sG G).support, (sG G c : ℝ≥0∞)) ≤
      ∑ c ∈ targetFin, (s c : ℝ≥0∞) := by
    have hcongr : (∑ G ∈ P, ∑ c ∈ (sG G).support, (sG G c : ℝ≥0∞)) =
        ∑ G ∈ P, ∑ c ∈ (sG G).support, (s c : ℝ≥0∞) := by
      refine Finset.sum_congr rfl fun G hG ↦ Finset.sum_congr rfl fun c hc ↦ ?_
      rw [hs_apply G (hP_sub_P₀ hG) c hc]
    rw [hcongr, ← Finset.sum_biUnion fun G₁ hG₁ G₂ hG₂ hne ↦
      hdisj G₁ (hP_sub_P₀ hG₁) G₂ (hP_sub_P₀ hG₂) hne]
    exact Finset.sum_le_sum_of_subset hbiU_sub
  rw [← nnrat_cast_lt_ennreal, ← nnrat_cast_sum_ennreal, ← nnrat_cast_sum_ennreal]
  by_cases hPfin : ∀ G ∈ P, ν (interBasicOpen r G) < ⊤
  · have hbound : (α₀ : ℝ≥0∞) * ν (F.sup (IdealSpace.basicOpen r)) ≤
        ∑ G ∈ P, ∑ c ∈ (sG G).support, (sG G c : ℝ≥0∞) := by
      rw [← hP_sup, ← sum_sub_eq_sup D P hP_sub hP_up ν hPfin, Finset.mul_sum]
      exact Finset.sum_le_sum fun G hG ↦ hsG_fin G (hP_sub_P₀ hG) (hPfin G hG)
    exact (hri_α F hF hFs).trans_le (hbound.trans hsum_biU)
  · push Not at hPfin
    let P_top : Finset (Finset α) := P.filter (fun G ↦ ν (interBasicOpen r G) = ⊤)
    have hPtop_ne : P_top.Nonempty := by
      obtain ⟨G, hGP, hGnt⟩ := hPfin
      exact ⟨G, Finset.mem_filter.mpr ⟨hGP, top_le_iff.mp hGnt⟩⟩
    obtain ⟨G₀, hG₀top, hG₀max⟩ := P_top.exists_max_image Finset.card hPtop_ne
    have hG₀P : G₀ ∈ P := (Finset.mem_filter.mp hG₀top).1
    have hG₀_eq_top : ν (interBasicOpen r G₀) = ⊤ := (Finset.mem_filter.mp hG₀top).2
    have hG₀D : G₀ ⊆ D := (hP_sub G₀ hG₀P).2
    have hins_fin : ∀ b ∈ D \ G₀, ν (interBasicOpen r (insert b G₀)) < ⊤ := by
      intro b hb
      have hb' := Finset.mem_sdiff.mp hb
      have hsub_ins : G₀ ⊆ insert b G₀ := Finset.subset_insert b G₀
      have hins_D : insert b G₀ ⊆ D := Finset.insert_subset_iff.mpr ⟨hb'.1, hG₀D⟩
      have hins_P : insert b G₀ ∈ P := hP_up hG₀P hsub_ins hins_D
      by_contra hnt
      have hins_top : insert b G₀ ∈ P_top :=
        Finset.mem_filter.mpr ⟨hins_P, top_le_iff.mp (le_of_not_gt hnt)⟩
      have hcard_le : (insert b G₀).card ≤ G₀.card := hG₀max (insert b G₀) hins_top
      rw [Finset.card_insert_of_notMem hb'.2] at hcard_le
      omega
    have hV_eq : diffBasicOpen r D G₀ = (D \ G₀).sup (fun b ↦ interBasicOpen r (insert b G₀)) := by
      ext I
      simp only [SetLike.mem_coe, mem_diffBasicOpen_iff, mem_finset_sup_opens_iff,
        mem_interBasicOpen_iff, Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨hIG₀, b, hbD, hbG₀, hbI⟩
        refine ⟨b, ⟨hbD, hbG₀⟩, fun x hx ↦ ?_⟩
        rcases hx with rfl | hxG₀
        · exact hbI
        · exact hIG₀ x hxG₀
      · rintro ⟨b, ⟨hbD, hbG₀⟩, hIins⟩
        exact ⟨fun x hxG₀ ↦ hIins x (Or.inr hxG₀), b, hbD, hbG₀, hIins b (Or.inl rfl)⟩
    have hV₀_fin : ν (diffBasicOpen r D G₀) < ⊤ := by
      rw [hV_eq]
      exact (ν.map_finset_sup_le (D \ G₀) (fun b ↦ interBasicOpen r (insert b G₀))).trans_lt
        (ENNReal.sum_lt_top.mpr hins_fin)
    have hM_le : (M : ℝ≥0∞) ≤ ∑ c ∈ (sG G₀).support, ((sG G₀) c : ℝ≥0∞) :=
      hsG_top G₀ (hP_sub_P₀ hG₀P) hV₀_fin hG₀_eq_top
    have hG₀_le : (∑ c ∈ (sG G₀).support, ((sG G₀) c : ℝ≥0∞)) ≤
        ∑ G ∈ P, ∑ c ∈ (sG G).support, ((sG G) c : ℝ≥0∞) :=
      Finset.single_le_sum
        (f := fun G ↦ ∑ c ∈ (sG G).support, ((sG G) c : ℝ≥0∞))
        (fun _ _ ↦ zero_le) hG₀P
    have hri_lt_M : (∑ b ∈ F, (ri b : ℝ≥0∞)) < (M : ℝ≥0∞) := by
      rw [nnrat_cast_sum_ennreal, nnrat_cast_lt_ennreal]
      exact (Finset.sum_le_sum_of_subset hFs).trans_lt hri_M
    exact hri_lt_M.trans_le (hM_le.trans (hG₀_le.trans hsum_biU))

/-- For any countable `α`, transitive `r : α → α → Prop`, and valuation
`ν : ValuationSpace (IdealSpace r)`, `fVSet r ν` is an ideal with respect to `precV r`. -/
theorem isIdeal_fVSet {α : Type*} [Countable α] {r : α → α → Prop} (hr : IsTrans α r)
    (ν : ValuationSpace (IdealSpace r)) : IsIdeal (precV r) (fVSet r ν) := by
  classical
  rw [isIdeal_iff]
  refine ⟨⟨0, zero_mem_fVSet r ν⟩, fun _ _ ht hst ↦ fVSet_lower hst ht, fun r₀ r₁ hr₀ hr₁ ↦ ?_⟩
  by_cases hzero : r₀ = 0 ∧ r₁ = 0
  · exact ⟨0, zero_mem_fVSet r ν, hzero.1 ▸ zero_precV r 0, hzero.2 ▸ zero_precV r 0⟩
  · obtain ⟨α₀, hα₀_lt, hα₀⟩ := exists_nnrat_shrink_of_mem_fVSet hr₀
    obtain ⟨α₁, hα₁_lt, hα₁⟩ := exists_nnrat_shrink_of_mem_fVSet hr₁
    let α_max : ℚ≥0 := max (max α₀ α₁) (1 / 2)
    have hα_pos : 0 < α_max := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hα_lt : α_max < 1 := max_lt (max_lt hα₀_lt hα₁_lt) (by norm_num)
    let M : ℚ≥0 := 1 + ∑ b ∈ r₀.support, r₀ b + ∑ b ∈ r₁.support, r₁ b
    have hM_pos : 0 < M := by dsimp only [M]; positivity
    let D : Finset α := r₀.support ∪ r₁.support
    have hsG_ex : ∀ G : Finset α, ∃ sG : α →₀ ℚ≥0,
        (G ∈ D.powerset.filter Finset.Nonempty →
          (sG.support : Set α) ⊆ cSet r D G ∧
          (∀ F : Finset α, F.Nonempty → F ⊆ sG.support →
            (∀ c ∈ F, ν (IdealSpace.basicOpen r c) < ⊤) →
            (∑ c ∈ F, (sG c : ℝ≥0∞)) <
              ν (F.sup (IdealSpace.basicOpen r)) -
                ν (F.sup (IdealSpace.basicOpen r) ⊓ diffBasicOpen r D G)) ∧
          (ν (interBasicOpen r G) < ⊤ →
            (α_max : ℝ≥0∞) * (ν (interBasicOpen r G) - ν (diffBasicOpen r D G)) ≤
              ∑ c ∈ sG.support, (sG c : ℝ≥0∞)) ∧
          (ν (diffBasicOpen r D G) < ⊤ → ν (interBasicOpen r G) = ⊤ →
            (M : ℝ≥0∞) ≤ ∑ c ∈ sG.support, (sG c : ℝ≥0∞))) := by
      intro G
      by_cases hG : G ∈ D.powerset.filter Finset.Nonempty
      · have hG' := Finset.mem_filter.mp hG
        obtain ⟨sG, h1, h2, h3, h4⟩ :=
          exists_local_approx hr ν D hα_pos hα_lt hM_pos hG'.2 (Finset.mem_powerset.mp hG'.1)
        exact ⟨sG, fun _ ↦ ⟨h1, h2, h3, h4⟩⟩
      · exact ⟨0, fun h ↦ False.elim (hG h)⟩
    choose sG hsG_spec using hsG_ex
    let s : α →₀ ℚ≥0 := ∑ G ∈ D.powerset.filter Finset.Nonempty, sG G
    have hs_mem : s ∈ fVSet r ν :=
      mem_fVSet_of_sum_approx ν D sG (fun G hG ↦ (hsG_spec G hG).1)
        (fun G hG ↦ (hsG_spec G hG).2.1)
    have hr₀_M : ∑ b ∈ r₀.support, r₀ b < M :=
      (lt_one_add _).trans_le (le_self_add : 1 + ∑ b ∈ r₀.support, r₀ b ≤ M)
    have hr₁_M : ∑ b ∈ r₁.support, r₁ b < M := by
      dsimp only [M]
      rw [add_assoc, add_comm (∑ b ∈ r₀.support, r₀ b), ← add_assoc]
      exact (lt_one_add _).trans_le le_self_add
    have hα_le₀ : (α₀ : ℝ≥0∞) ≤ (α_max : ℝ≥0∞) :=
      nnrat_cast_le_ennreal.mpr ((le_max_left α₀ α₁).trans (le_max_left _ _))
    have hα_le₁ : (α₁ : ℝ≥0∞) ≤ (α_max : ℝ≥0∞) :=
      nnrat_cast_le_ennreal.mpr ((le_max_right α₀ α₁).trans (le_max_left _ _))
    exact ⟨s, hs_mem,
      precV_of_sum_approx ν D sG (fun G hG ↦ (hsG_spec G hG).1)
        (fun G hG ↦ (hsG_spec G hG).2.2.1) (fun G hG ↦ (hsG_spec G hG).2.2.2)
        r₀ Finset.subset_union_left hr₀_M
        fun F hF hFs ↦ (hα₀ F hF hFs).trans_le (by gcongr),
      precV_of_sum_approx ν D sG (fun G hG ↦ (hsG_spec G hG).1)
        (fun G hG ↦ (hsG_spec G hG).2.2.1) (fun G hG ↦ (hsG_spec G hG).2.2.2)
        r₁ Finset.subset_union_right hr₁_M
        fun F hF hFs ↦ (hα₁ F hF hFs).trans_le (by gcongr)⟩

/-- The canonical map `fV : ValuationSpace (IdealSpace r) → IdealSpace (precV r)` sending a
valuation to its ideal of strictly under-approximating finite nonnegative rational functions. -/
def fV {α : Type*} [Countable α] (r : α → α → Prop) (hr : IsTrans α r)
    (ν : ValuationSpace (IdealSpace r)) : IdealSpace (precV r) where
  carrier := fVSet r ν
  isIdeal' := isIdeal_fVSet hr ν

/-- Definitional unfolding of `fV`. -/
theorem fV_def {α : Type*} [Countable α] (r : α → α → Prop) (hr : IsTrans α r)
    (ν : ValuationSpace (IdealSpace r)) :
    fV r hr ν = ⟨fVSet r ν, isIdeal_fVSet hr ν⟩ := by
  rfl

/-- Coercing `fV r hr ν` to `Set (α →₀ ℚ≥0)` returns `fVSet r ν`. -/
@[simp, grind =]
theorem coe_fV {α : Type*} [Countable α] (r : α → α → Prop) (hr : IsTrans α r)
    (ν : ValuationSpace (IdealSpace r)) :
    ((fV r hr ν : IdealSpace (precV r)) : Set (α →₀ ℚ≥0)) = fVSet r ν := by
  rw [fV_def, IdealSpace.coe_mk]

/-- Membership characterization for `fV r hr ν`. -/
@[simp, grind =]
theorem mem_fV_iff {α : Type*} [Countable α] {r : α → α → Prop} (hr : IsTrans α r)
    {ν : ValuationSpace (IdealSpace r)} {s : α →₀ ℚ≥0} :
    s ∈ fV r hr ν ↔ ∀ F : Finset α, F.Nonempty → F ⊆ s.support →
      (∑ b ∈ F, (s b : ℝ≥0∞)) < ν (F.sup (IdealSpace.basicOpen r)) := by
  rw [← SetLike.mem_coe, coe_fV, mem_fVSet_iff]

/-- The map `fV r hr : ValuationSpace (IdealSpace r) → IdealSpace (precV r)` is continuous. -/
theorem continuous_fV {α : Type*} [Countable α] (r : α → α → Prop) (hr : IsTrans α r) :
    Continuous (fV r hr) := by
  classical
  rw [(IdealSpace.isTopologicalBasis_basicSet (precV r)).eq_generateFrom]
  rw [continuous_generateFrom_iff]
  rintro _ ⟨s, rfl⟩
  let P : Finset (Finset α) := s.support.powerset.filter Finset.Nonempty
  have hpre : fV r hr ⁻¹' IdealSpace.basicSet (precV r) s =
      ⋂ F ∈ P, ValuationSpace.subbasicOpen (F.sup (IdealSpace.basicOpen r))
        (∑ b ∈ F, (s b : ℝ≥0∞)) := by
    ext ν
    simp only [Set.mem_preimage, IdealSpace.mem_basicSet_iff, mem_fV_iff, Set.mem_iInter,
      ValuationSpace.mem_subbasicOpen_iff, P, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h F ⟨hFs, hF⟩ ↦ h F hF hFs, fun h F hF hFs ↦ h F ⟨hFs, hF⟩⟩
  rw [hpre]
  exact isOpen_biInter_finset fun F _ ↦ ValuationSpace.isOpen_subbasicOpen _ _

end FV

/-! ### Well-definedness and continuity of `gV` -/

section GV

/-- Every ideal `I : IdealSpace (precV r)` contains the zero finitely supported function `0`. -/
theorem zero_mem_ideal_precV {α : Type*} {r : α → α → Prop} (I : IdealSpace (precV r)) :
    (0 : α →₀ ℚ≥0) ∈ I := by
  obtain ⟨s, hs⟩ := I.nonempty
  exact I.lower hs (zero_precV r s)

/-- Strictness of `gVFun r I`: `gVFun r I ⊥ = 0`. -/
theorem map_bot_gVFun {α : Type*} {r : α → α → Prop} (hr : IsTrans α r)
    (I : IdealSpace (precV r)) : gVFun r I ⊥ = 0 := by
  classical
  by_contra hne
  have hpos : 0 < gVFun r I ⊥ := bot_lt_iff_ne_bot.mpr hne
  obtain ⟨s₀, hs₀I, hs₀bot, hsum_pos⟩ := lt_gVFun_iff.mp hpos
  have hs₀_ne : s₀.support.Nonempty := by
    by_contra hsemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hsemp, Finset.sum_empty] at hsum_pos
    exact lt_irrefl 0 hsum_pos
  obtain ⟨b₀, hb₀⟩ := hs₀_ne
  let stepS (p : {s : α →₀ ℚ≥0 // s ∈ I}) : {s : α →₀ ℚ≥0 // s ∈ I} :=
    let h := I.directed p.2 p.2
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  let sSeq : ℕ → {s : α →₀ ℚ≥0 // s ∈ I} := fun i ↦ Nat.rec ⟨s₀, hs₀I⟩ (fun _ p ↦ stepS p) i
  have hsSeq_V : ∀ i : ℕ, precV r (sSeq i).1 (sSeq (i + 1)).1 := fun i ↦
    (Classical.choose_spec (I.directed (sSeq i).2 (sSeq i).2)).2.1
  let stepB (i : ℕ) (p : {b : α // b ∈ (sSeq i).1.support}) :
      {b : α // b ∈ (sSeq (i + 1)).1.support} :=
    let h := exists_rel_of_precV (hsSeq_V i) p.2
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  let bSeq : ∀ i : ℕ, {b : α // b ∈ (sSeq i).1.support} :=
    fun i ↦ Nat.rec ⟨b₀, hb₀⟩ stepB i
  have hbSeq_r : ∀ i : ℕ, r (bSeq i).1 (bSeq (i + 1)).1 := fun i ↦
    (Classical.choose_spec (exists_rel_of_precV (hsSeq_V i) (bSeq i).2)).2
  let J : IdealSpace r := IdealSpace.chainIdeal hr (fun i ↦ (bSeq i).1) hbSeq_r
  have hb₀J : b₀ ∈ J := by
    rw [IdealSpace.mem_chainIdeal_iff]
    exact ⟨1, hbSeq_r 0⟩
  exact Set.notMem_empty J ((hs₀bot b₀ hb₀) (IdealSpace.mem_basicOpen_iff.mpr hb₀J))

private lemma gVFun_add_le_of_forall {α : Type*} {r : α → α → Prop} (I : IdealSpace (precV r))
    (U V : Opens (IdealSpace r)) (q : ℝ≥0∞)
    (h : ∀ s₁ ∈ I, (∀ b ∈ s₁.support, IdealSpace.basicOpen r b ≤ U) →
      ∀ s₂ ∈ I, (∀ b ∈ s₂.support, IdealSpace.basicOpen r b ≤ V) →
        (∑ b ∈ s₁.support, (s₁ b : ℝ≥0∞)) + (∑ b ∈ s₂.support, (s₂ b : ℝ≥0∞)) ≤ q) :
    gVFun r I U + gVFun r I V ≤ q := by
  by_cases hqTop : q = ⊤
  · rw [hqTop]; exact le_top
  have h0I : (0 : α →₀ ℚ≥0) ∈ I := zero_mem_ideal_precV I
  have h0_supp : ∀ (W : Opens (IdealSpace r)),
      ∀ b ∈ (0 : α →₀ ℚ≥0).support, IdealSpace.basicOpen r b ≤ W := fun _ _ hb ↦ by simp at hb
  have hV_le : gVFun r I V ≤ q :=
    gVFun_le_iff.mpr fun s₂ hs₂I hs₂V ↦ by simpa using h 0 h0I (h0_supp U) s₂ hs₂I hs₂V
  have hV_ne_top : gVFun r I V ≠ ⊤ := (hV_le.trans_lt (lt_top_iff_ne_top.mpr hqTop)).ne
  have hU_le : gVFun r I U ≤ q - gVFun r I V := by
    rw [gVFun_le_iff]
    intro s₁ hs₁I hs₁U
    have hs₁_ne_top : (∑ b ∈ s₁.support, (s₁ b : ℝ≥0∞)) ≠ ⊤ := by
      rw [nnrat_cast_sum_ennreal, ← ENNReal.coe_nnratCast]; exact ENNReal.coe_ne_top
    have hs₁_le_q : (∑ b ∈ s₁.support, (s₁ b : ℝ≥0∞)) ≤ q := by
      simpa using h s₁ hs₁I hs₁U 0 h0I (h0_supp V)
    have hV_le_sub : gVFun r I V ≤ q - ∑ b ∈ s₁.support, (s₁ b : ℝ≥0∞) :=
      gVFun_le_iff.mpr fun s₂ hs₂I hs₂V ↦
        ENNReal.le_sub_of_add_le_left hs₁_ne_top (h s₁ hs₁I hs₁U s₂ hs₂I hs₂V)
    have hadd : (∑ b ∈ s₁.support, (s₁ b : ℝ≥0∞)) + gVFun r I V ≤ q :=
      (add_le_add_right hV_le_sub _).trans_eq (add_tsub_cancel_of_le hs₁_le_q)
    exact ENNReal.le_sub_of_add_le_right hV_ne_top hadd
  exact (add_le_add_left hU_le _).trans_eq (tsub_add_cancel_of_le hV_le)

private lemma precV_sum_filter_le {α : Type*} {r : α → α → Prop} {s t : α →₀ ℚ≥0}
    (hst : precV r s t) (D : Finset α)
    (hD : ∀ c ∈ t.support, (∃ b ∈ s.support, r b c) → c ∈ D) :
    (∑ b ∈ s.support, (s b : ℝ≥0∞)) ≤ ∑ c ∈ D, (t c : ℝ≥0∞) := by
  classical
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · rw [precV_iff] at hst
    have hlt := hst s.support (Finsupp.support_nonempty_iff.mpr hs) Finset.Subset.rfl
    have hle : ∑ b ∈ s.support, s b ≤ ∑ c ∈ D, t c :=
      hlt.le.trans (Finset.sum_le_sum_of_subset fun c hc ↦
        hD c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2)
    rw [nnrat_cast_sum_ennreal, nnrat_cast_sum_ennreal]
    exact nnrat_cast_le_ennreal.mpr hle

private lemma restrict_sum_ennreal {α : Type*} (u : α →₀ ℚ≥0) {D : Finset α}
    (hD : D ⊆ u.support) :
    (∑ c ∈ D, (u c : ℝ≥0∞)) =
      ∑ c ∈ (restrict u (D : Set α)).support, ((restrict u (D : Set α)) c : ℝ≥0∞) := by
  classical
  rw [nnrat_cast_sum_ennreal, nnrat_cast_sum_ennreal, sum_restrict_finset_of_subset hD]

private lemma modular_gVFun_le {α : Type*} {r : α → α → Prop}
    (I : IdealSpace (precV r)) (U V : Opens (IdealSpace r)) :
    gVFun r I U + gVFun r I V ≤ gVFun r I (U ⊔ V) + gVFun r I (U ⊓ V) := by
  classical
  refine gVFun_add_le_of_forall I U V _ fun s₁ hs₁I hs₁U s₂ hs₂I hs₂V ↦ ?_
  obtain ⟨t, htI, hst₁, hst₂⟩ := I.directed hs₁I hs₂I
  let D₁ : Finset α := t.support.filter (fun c ↦ ∃ b ∈ s₁.support, r b c)
  let D₂ : Finset α := t.support.filter (fun c ↦ ∃ b ∈ s₂.support, r b c)
  have hD₁U : ∀ c ∈ D₁, IdealSpace.basicOpen r c ≤ U := fun c hc ↦
    let ⟨_, b, hb, hbc⟩ := Finset.mem_filter.mp hc
    (IdealSpace.basicOpen_mono hbc).trans (hs₁U b hb)
  have hD₂V : ∀ c ∈ D₂, IdealSpace.basicOpen r c ≤ V := fun c hc ↦
    let ⟨_, b, hb, hbc⟩ := Finset.mem_filter.mp hc
    (IdealSpace.basicOpen_mono hbc).trans (hs₂V b hb)
  have hDu_sub : D₁ ∪ D₂ ⊆ t.support :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hDi_sub : D₁ ∩ D₂ ⊆ t.support := Finset.inter_subset_left.trans (Finset.filter_subset _ _)
  have htu_UV : ∀ c ∈ (restrict t ((D₁ ∪ D₂ : Finset α) : Set α)).support,
      IdealSpace.basicOpen r c ≤ U ⊔ V := fun c hc ↦ by
    rw [support_restrict_finset_of_subset hDu_sub] at hc
    rcases Finset.mem_union.mp hc with h1 | h2
    · exact (hD₁U c h1).trans le_sup_left
    · exact (hD₂V c h2).trans le_sup_right
  have hti_UV : ∀ c ∈ (restrict t ((D₁ ∩ D₂ : Finset α) : Set α)).support,
      IdealSpace.basicOpen r c ≤ U ⊓ V := fun c hc ↦ by
    rw [support_restrict_finset_of_subset hDi_sub] at hc
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hc
    exact le_inf (hD₁U c h1) (hD₂V c h2)
  have hs₁_le := precV_sum_filter_le hst₁ D₁ fun c hc h ↦ Finset.mem_filter.mpr ⟨hc, h⟩
  have hs₂_le := precV_sum_filter_le hst₂ D₂ fun c hc h ↦ Finset.mem_filter.mpr ⟨hc, h⟩
  calc
    (∑ b ∈ s₁.support, (s₁ b : ℝ≥0∞)) + (∑ b ∈ s₂.support, (s₂ b : ℝ≥0∞))
        ≤ (∑ c ∈ D₁, (t c : ℝ≥0∞)) + (∑ c ∈ D₂, (t c : ℝ≥0∞)) := add_le_add hs₁_le hs₂_le
    _ = (∑ c ∈ D₁ ∪ D₂, (t c : ℝ≥0∞)) + (∑ c ∈ D₁ ∩ D₂, (t c : ℝ≥0∞)) :=
          (Finset.sum_union_inter (f := fun c ↦ (t c : ℝ≥0∞))).symm
    _ = (∑ c ∈ (restrict t ((D₁ ∪ D₂ : Finset α) : Set α)).support,
            ((restrict t ((D₁ ∪ D₂ : Finset α) : Set α)) c : ℝ≥0∞)) +
          ∑ c ∈ (restrict t ((D₁ ∩ D₂ : Finset α) : Set α)).support,
            ((restrict t ((D₁ ∩ D₂ : Finset α) : Set α)) c : ℝ≥0∞) := by
          rw [restrict_sum_ennreal t hDu_sub, restrict_sum_ennreal t hDi_sub]
    _ ≤ gVFun r I (U ⊔ V) + gVFun r I (U ⊓ V) := add_le_add
          (le_gVFun (restrict_mem_of_mem htI _) htu_UV)
          (le_gVFun (restrict_mem_of_mem htI _) hti_UV)

private lemma le_modular_gVFun {α : Type*} [Countable α] {r : α → α → Prop} (hr : IsTrans α r)
    (I : IdealSpace (precV r)) (U V : Opens (IdealSpace r)) :
    gVFun r I (U ⊔ V) + gVFun r I (U ⊓ V) ≤ gVFun r I U + gVFun r I V := by
  classical
  refine gVFun_add_le_of_forall I (U ⊔ V) (U ⊓ V) _ fun s₁ hs₁I hs₁UV s₂ hs₂I hs₂UV ↦ ?_
  obtain ⟨K, hKcs, hKs₁, hKapprox⟩ := exists_compactSaturated_upperpower hr I hs₁I
  have hK_cov : K ⊆ ⋃ b ∈ {b : α | IdealSpace.basicOpen r b ≤ U ∨
      IdealSpace.basicOpen r b ≤ V}, IdealSpace.basicSet r b := by
    intro J hJK
    obtain ⟨b, hb, hbJ⟩ := Set.mem_iUnion₂.mp (hKs₁ hJK)
    have hJ_UV : J ∈ (U ⊔ V : Opens (IdealSpace r)) :=
      (hs₁UV b hb) (IdealSpace.mem_basicOpen_iff.mpr (IdealSpace.mem_basicSet_iff.mp hbJ))
    rcases Opens.mem_sup.mp hJ_UV with hJU | hJV
    · obtain ⟨a, haJ, haU⟩ :=
        IdealSpace.mem_nhds_iff_exists_basicSet.mp (U.isOpen.mem_nhds hJU)
      exact Set.mem_iUnion₂.mpr ⟨a, Or.inl fun J' hJ' ↦
        haU (IdealSpace.mem_basicSet_iff.mpr (IdealSpace.mem_basicOpen_iff.mp hJ')),
        IdealSpace.mem_basicSet_iff.mpr haJ⟩
    · obtain ⟨a, haJ, haV⟩ :=
        IdealSpace.mem_nhds_iff_exists_basicSet.mp (V.isOpen.mem_nhds hJV)
      exact Set.mem_iUnion₂.mpr ⟨a, Or.inr fun J' hJ' ↦
        haV (IdealSpace.mem_basicSet_iff.mpr (IdealSpace.mem_basicOpen_iff.mp hJ')),
        IdealSpace.mem_basicSet_iff.mpr haJ⟩
  obtain ⟨F, hF_UV, hKF⟩ := isCompact_subset_biUnion_basicSet_elim hKcs.isCompact hK_cov
  obtain ⟨t, htI, hs₁t, hFt, _, _⟩ := hKapprox F hKF
  obtain ⟨u₀, hu₀I, htu₀, hs₂u₀⟩ := I.directed htI hs₂I
  let u : α →₀ ℚ≥0 := restrict u₀ {c : α | ∃ b ∈ t.support ∪ s₂.support, r b c}
  have huI : u ∈ I := restrict_mem_of_mem hu₀I _
  have htu : precV r t u :=
    precV_restrict_of_subset htu₀ fun b hb c hbc ↦ ⟨b, Finset.mem_union_left _ hb, hbc⟩
  have hs₂u : precV r s₂ u :=
    precV_restrict_of_subset hs₂u₀ fun b hb c hbc ↦ ⟨b, Finset.mem_union_right _ hb, hbc⟩
  have hs₁u : precV r s₁ u := (isTrans_precV hr).trans _ _ _ hs₁t htu
  have hu_UV : ∀ c ∈ u.support,
      IdealSpace.basicOpen r c ≤ U ∨ IdealSpace.basicOpen r c ≤ V := by
    intro c hc
    obtain ⟨b, hb, hbc⟩ := (mem_support_restrict.mp hc).2
    rcases Finset.mem_union.mp hb with hbt | hbs₂
    · obtain ⟨a, haF, hab⟩ := (precU_iff.mp hFt) b hbt
      have hac : r a c := hr.trans a b c hab hbc
      rcases hF_UV haF with haU | haV
      · exact Or.inl ((IdealSpace.basicOpen_mono hac).trans haU)
      · exact Or.inr ((IdealSpace.basicOpen_mono hac).trans haV)
    · exact Or.inl ((IdealSpace.basicOpen_mono hbc).trans ((hs₂UV b hbs₂).trans inf_le_left))
  let D_U : Finset α := u.support.filter (fun c ↦ IdealSpace.basicOpen r c ≤ U)
  let D_V : Finset α := u.support.filter (fun c ↦ IdealSpace.basicOpen r c ≤ V)
  have hU_sub : D_U ⊆ u.support := Finset.filter_subset _ _
  have hV_sub : D_V ⊆ u.support := Finset.filter_subset _ _
  have hUV_eq : D_U ∪ D_V = u.support := by
    ext c
    simp only [Finset.mem_union, D_U, D_V, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hc ↦
      (hu_UV c hc).elim (fun hU ↦ Or.inl ⟨hc, hU⟩) (fun hV ↦ Or.inr ⟨hc, hV⟩)⟩
  have hu₀'_U : ∀ c ∈ (restrict u (D_U : Set α)).support, IdealSpace.basicOpen r c ≤ U :=
    fun c hc ↦ by
      rw [support_restrict_finset_of_subset hU_sub] at hc; exact (Finset.mem_filter.mp hc).2
  have hu₁'_V : ∀ c ∈ (restrict u (D_V : Set α)).support, IdealSpace.basicOpen r c ≤ V :=
    fun c hc ↦ by
      rw [support_restrict_finset_of_subset hV_sub] at hc; exact (Finset.mem_filter.mp hc).2
  have hs₁_le : (∑ b ∈ s₁.support, (s₁ b : ℝ≥0∞)) ≤ ∑ c ∈ u.support, (u c : ℝ≥0∞) := by
    rw [nnrat_cast_sum_ennreal, nnrat_cast_sum_ennreal]
    exact nnrat_cast_le_ennreal.mpr (sum_le_sum_of_precV hs₁u)
  have hs₂_le : (∑ b ∈ s₂.support, (s₂ b : ℝ≥0∞)) ≤ ∑ c ∈ D_U ∩ D_V, (u c : ℝ≥0∞) := by
    refine precV_sum_filter_le hs₂u (D_U ∩ D_V) fun c hcu ⟨b, hbs₂, hbc⟩ ↦ ?_
    have hUVc : IdealSpace.basicOpen r c ≤ U ⊓ V :=
      (IdealSpace.basicOpen_mono hbc).trans (hs₂UV b hbs₂)
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hcu, hUVc.trans inf_le_left⟩,
      Finset.mem_filter.mpr ⟨hcu, hUVc.trans inf_le_right⟩⟩
  calc
    (∑ b ∈ s₁.support, (s₁ b : ℝ≥0∞)) + (∑ b ∈ s₂.support, (s₂ b : ℝ≥0∞))
        ≤ (∑ c ∈ u.support, (u c : ℝ≥0∞)) + (∑ c ∈ D_U ∩ D_V, (u c : ℝ≥0∞)) :=
          add_le_add hs₁_le hs₂_le
    _ = (∑ c ∈ D_U, (u c : ℝ≥0∞)) + (∑ c ∈ D_V, (u c : ℝ≥0∞)) := by
          rw [← hUV_eq]; exact Finset.sum_union_inter (f := fun c ↦ (u c : ℝ≥0∞))
    _ = (∑ c ∈ (restrict u (D_U : Set α)).support, ((restrict u (D_U : Set α)) c : ℝ≥0∞)) +
          ∑ c ∈ (restrict u (D_V : Set α)).support, ((restrict u (D_V : Set α)) c : ℝ≥0∞) := by
          rw [restrict_sum_ennreal u hU_sub, restrict_sum_ennreal u hV_sub]
    _ ≤ gVFun r I U + gVFun r I V := add_le_add
          (le_gVFun (restrict_mem_of_mem huI _) hu₀'_U)
          (le_gVFun (restrict_mem_of_mem huI _) hu₁'_V)

/-- Modularity of `gVFun r I`:
`gVFun r I U + gVFun r I V = gVFun r I (U ⊔ V) + gVFun r I (U ⊓ V)`. -/
theorem modular_gVFun {α : Type*} [Countable α] {r : α → α → Prop} (hr : IsTrans α r)
    (I : IdealSpace (precV r)) (U V : Opens (IdealSpace r)) :
    gVFun r I U + gVFun r I V = gVFun r I (U ⊔ V) + gVFun r I (U ⊓ V) :=
  le_antisymm (modular_gVFun_le I U V) (le_modular_gVFun hr I U V)

private lemma directedOn_finset_ub {α : Type*} [Preorder α] {d : Set α}
    (hne : d.Nonempty) (hdir : DirectedOn (· ≤ ·) d) (t : Finset α)
    (ht : (t : Set α) ⊆ d) : ∃ V ∈ d, ∀ W ∈ t, W ≤ V := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨V₀, hV₀⟩ := hne
    exact ⟨V₀, hV₀, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | @insert W t hW ih =>
    obtain ⟨V₁, hV₁d, hV₁⟩ := ih fun x hx ↦ ht (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))
    have hWd : W ∈ d := ht (Finset.mem_coe.mpr (Finset.mem_insert_self W t))
    obtain ⟨V₂, hV₂d, hWV₂, hV₁V₂⟩ := hdir W hWd V₁ hV₁d
    refine ⟨V₂, hV₂d, fun X hX ↦ ?_⟩
    rcases Finset.mem_insert.mp hX with rfl | hXt
    · exact hWV₂
    · exact (hV₁ X hXt).trans hV₁V₂

/-- Scott continuity of `gVFun r I : Opens (IdealSpace r) → ℝ≥0∞`. -/
theorem scottContinuous_gVFun {α : Type*} [Countable α] {r : α → α → Prop} (hr : IsTrans α r)
    (I : IdealSpace (precV r)) : ScottContinuous (gVFun r I) := by
  classical
  intro d hne hdir U hU
  have hUsup : U = sSup d := hU.sSup_eq.symm
  refine ⟨fun x hx ↦ ?_, fun q hq ↦ ?_⟩
  · obtain ⟨V, hVd, rfl⟩ := hx
    exact gVFun_mono (hU.1 hVd)
  · rw [gVFun_le_iff]
    intro s hsI hsU
    rcases eq_or_ne s 0 with rfl | _
    · simp
    · obtain ⟨K, hKcs, hKs, hKapprox⟩ := exists_compactSaturated_upperpower hr I hsI
      have hKU : K ⊆ (U : Set (IdealSpace r)) := by
        intro J hJK
        obtain ⟨b, hbs, hbJ⟩ := Set.mem_iUnion₂.mp (hKs hJK)
        exact (hsU b hbs) (IdealSpace.mem_basicOpen_iff.mpr (IdealSpace.mem_basicSet_iff.mp hbJ))
      have hKcov : K ⊆ ⋃ V : d, (V.1 : Set (IdealSpace r)) := by
        intro J hJK
        have hJ_sup : J ∈ (sSup d : Opens (IdealSpace r)) := hUsup ▸ hKU hJK
        obtain ⟨V, hVd, hJV⟩ := Opens.mem_sSup.mp hJ_sup
        exact Set.mem_iUnion.mpr ⟨⟨V, hVd⟩, hJV⟩
      obtain ⟨t, ht⟩ := hKcs.isCompact.elim_finite_subcover (fun V : d ↦ (V.1 : Set (IdealSpace r)))
        (fun V ↦ V.1.isOpen) hKcov
      let td : Finset (Opens (IdealSpace r)) := t.image Subtype.val
      have htd : (td : Set (Opens (IdealSpace r))) ⊆ d := by
        intro V hV
        obtain ⟨⟨_, hWd⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hV)
        exact hWd
      obtain ⟨V, hVd, hV_ub⟩ := directedOn_finset_ub hne hdir td htd
      have hKV : K ⊆ (V : Set (IdealSpace r)) := by
        intro J hJK
        obtain ⟨⟨W, hWd⟩, hWt, hJW⟩ := Set.mem_iUnion₂.mp (ht hJK)
        exact (hV_ub W (Finset.mem_image_of_mem Subtype.val hWt)) hJW
      obtain ⟨F, hFV, hKF⟩ := isCompact_subset_opens_elim hKcs.isCompact hKV
      obtain ⟨t', ht'I, hst', hFt', _, _⟩ := hKapprox F hKF
      have ht'_V : ∀ c ∈ t'.support, IdealSpace.basicOpen r c ≤ V := fun c hc ↦ by
        obtain ⟨b, hbF, hbc⟩ := (precU_iff.mp hFt') c hc
        exact (IdealSpace.basicOpen_mono hbc).trans (hFV b hbF)
      have hs_le_t' : (∑ b ∈ s.support, (s b : ℝ≥0∞)) ≤ ∑ c ∈ t'.support, (t' c : ℝ≥0∞) := by
        rw [nnrat_cast_sum_ennreal, nnrat_cast_sum_ennreal]
        exact nnrat_cast_le_ennreal.mpr (sum_le_sum_of_precV hst')
      exact hs_le_t'.trans ((le_gVFun ht'I ht'_V).trans (hq ⟨V, hVd, rfl⟩))

/-- The canonical map `gV : IdealSpace (precV r) → ValuationSpace (IdealSpace r)` sending an
ideal of formal approximations to a valuation on `IdealSpace r`. -/
def gV {α : Type*} [Countable α] (r : α → α → Prop) (hr : IsTrans α r)
    (I : IdealSpace (precV r)) : ValuationSpace (IdealSpace r) :=
  ValuationSpace.mkOfScottContinuous (gVFun r I) (scottContinuous_gVFun hr I)
    (map_bot_gVFun hr I) (modular_gVFun hr I)

/-- Definitional unfolding of `gV`. -/
theorem gV_def {α : Type*} [Countable α] (r : α → α → Prop) (hr : IsTrans α r)
    (I : IdealSpace (precV r)) :
    gV r hr I = ValuationSpace.mkOfScottContinuous (gVFun r I) (scottContinuous_gVFun hr I)
      (map_bot_gVFun hr I) (modular_gVFun hr I) := by
  rfl

/-- Evaluation formula for `gV r hr I` on an open set `U`. -/
@[simp, grind =]
theorem gV_apply {α : Type*} [Countable α] (r : α → α → Prop) (hr : IsTrans α r)
    (I : IdealSpace (precV r)) (U : Opens (IdealSpace r)) :
    gV r hr I U = gVFun r I U := by
  rw [gV_def, ValuationSpace.coe_mkOfScottContinuous]

/-- The map `gV r hr : IdealSpace (precV r) → ValuationSpace (IdealSpace r)` is continuous. -/
theorem continuous_gV {α : Type*} [Countable α] (r : α → α → Prop) (hr : IsTrans α r) :
    Continuous (gV r hr) := by
  rw [ValuationSpace.continuous_iff_subbasicOpen]
  intro U q _
  have hpre : gV r hr ⁻¹' ValuationSpace.subbasicOpen U q =
      ⋃ s ∈ {s : α →₀ ℚ≥0 |
        (∀ b ∈ s.support, IdealSpace.basicOpen r b ≤ U) ∧
          q < ∑ b ∈ s.support, (s b : ℝ≥0∞)},
        IdealSpace.basicSet (precV r) s := by
    ext I
    simp only [Set.mem_preimage, ValuationSpace.mem_subbasicOpen_iff, gV_apply, lt_gVFun_iff,
      Set.mem_iUnion, Set.mem_ofPred_eq, IdealSpace.mem_basicSet_iff]
    exact ⟨fun ⟨s, hsI, hsU, hq⟩ ↦ ⟨s, ⟨hsU, hq⟩, hsI⟩,
      fun ⟨s, ⟨hsU, hq⟩, hsI⟩ ↦ ⟨s, hsI, hsU, hq⟩⟩
  rw [hpre]
  exact isOpen_biUnion fun s _ ↦ IdealSpace.isOpen_basicSet (precV r) s

end GV

end Papers.arxiv_2106_15780
