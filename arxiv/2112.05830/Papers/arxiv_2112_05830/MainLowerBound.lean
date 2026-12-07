module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Alistarh, Peter Davies, "Collecting
   Coupons is Faster with Friends", arXiv:2112.05830 (v1), https://arxiv.org/abs/2112.05830.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_05830.MainLowerBoundLogN

/-!
# Exchange-Phase `Ω(m log m)` and Combined `Ω(m log(mn))` Lower Bounds

This file formalizes the remaining results of Section 4 of Dan Alistarh and Peter Davies,
*"Collecting Coupons is Faster with Friends"* (`arXiv:2112.05830v1`, `PopCoupon.tex`, lines
265–305):

- `main_lower_bound_log_m` (`lem:mainlb2`, lines 265–287): when `r_c = n ln n - ω(n)`, any protocol
  succeeding with positive constant probability `ε > 0` requires `r_e = Ω(m log m)` exchanging
  rounds.
- `main_lower_bound` (`thm:mainlb`, lines 291–297): combining `main_lower_bound_log_n`
  (`lem:mainlb1`) and `main_lower_bound_log_m` (`lem:mainlb2`), when `r_c ≤ (1 / 4) n ln n`,
  succeeding with probability at least `1 - 1 / n` requires `r_e = Ω(m log(mn))` exchanging
  rounds.
- `OptimalCollectionExchangeLowerBoundConjecture` (Conjecture, lines 301–303): the authors' open
  conjecture that `r_e = Ω(m log(mn))` remains necessary even when `r_c = O(n + (n ln n) / m)` and
  only positive constant success probability is required.
-/

public section

open MeasureTheory ProbabilityTheory Finset

namespace Papers.arxiv_2112_05830

/-- Predicate asserting that every collector in `A` is involved in at least one round of `seq`. -/
private def hitsAll {m r_e : ℕ} (A : Finset (Fin m))
    (seq : Fin r_e → DistinctCollectorPair m) : Prop :=
  ∀ v ∈ A, ∃ i : Fin r_e, v = (seq i).1.1 ∨ v = (seq i).1.2

private instance instDecidableHitsAll {m r_e : ℕ} (A : Finset (Fin m))
    (seq : Fin r_e → DistinctCollectorPair m) : Decidable (hitsAll A seq) :=
  inferInstanceAs (Decidable (∀ v ∈ A, ∃ i : Fin r_e, v = (seq i).1.1 ∨ v = (seq i).1.2))

/-- Projection of a distinct collector pair onto its coordinates belonging to `B`. -/
private def projSubset {m : ℕ} (B : Finset (Fin m)) (q : DistinctCollectorPair m) :
    Option (Fin m) × Option (Fin m) :=
  (if q.1.1 ∈ B then some q.1.1 else none, if q.1.2 ∈ B then some q.1.2 else none)

/-- **Conditional single-round hitting bound (`lem:mainlb2`, line 273)**: conditioned on the
projection `projSubset B q = π` onto a subset `B` of size `< m / 2` (`m ≥ 8`), the probability
that a uniform distinct pair hits `v ∉ B` is at most `4 / m`. -/
private lemma card_fiber_hit_le {m : ℕ} (hm8 : 8 ≤ m) (B : Finset (Fin m)) (v : Fin m)
    (hvB : v ∉ B) (hB_lt : B.card < m / 2) (π : Option (Fin m) × Option (Fin m)) :
    let F := Finset.univ.filter fun q : DistinctCollectorPair m ↦ projSubset B q = π
    let F_hit := F.filter fun q ↦ q.1.1 = v ∨ q.1.2 = v
    (F_hit.card : ℝ) ≤ (4 / (m : ℝ)) * (F.card : ℝ) := by
  classical
  intro F F_hit
  have hm_pos : (0 : ℝ) < m := by
    have : (8 : ℝ) ≤ m := by exact_mod_cast hm8
    linarith
  rcases π with ⟨o₁, o₂⟩
  cases o₁ with
  | some a =>
    cases o₂ with
    | some b =>
      have hemp : F_hit = ∅ := by
        ext q
        simp only [F_hit, F, projSubset, Finset.mem_filter, Finset.mem_univ, true_and,
          Prod.mk.injEq, Finset.notMem_empty, iff_false, not_and]
        intro ⟨h1, h2⟩ hor
        have hq1 : q.1.1 ∈ B := by
          by_cases hmem : q.1.1 ∈ B
          · exact hmem
          · simp [hmem] at h1
        have hq2 : q.1.2 ∈ B := by
          by_cases hmem : q.1.2 ∈ B
          · exact hmem
          · simp [hmem] at h2
        rcases hor with rfl | rfl
        · exact hvB hq1
        · exact hvB hq2
      rw [hemp]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    | none =>
      by_cases haB : a ∈ B
      · have hsub_hit : F_hit ⊆ {⟨(a, v), fun h : a = v ↦ hvB (h ▸ haB)⟩} := by
          intro q hq
          simp only [F_hit, F, projSubset, Finset.mem_filter, Finset.mem_univ, true_and,
            Prod.mk.injEq, Finset.mem_singleton] at hq ⊢
          rcases hq with ⟨⟨h1, _⟩, hor⟩
          have hq1 : q.1.1 = a := by
            by_cases hmem : q.1.1 ∈ B
            · simp only [hmem, ↓reduceIte, Option.some.injEq] at h1; exact h1
            · simp only [hmem, ↓reduceIte, reduceCtorEq] at h1
          have hq2 : q.1.2 = v := by
            rcases hor with hq1v | hq2v
            · exact absurd (hq1v ▸ hq1 ▸ haB) hvB
            · exact hq2v
          exact Subtype.ext (Prod.ext hq1 hq2)
        have hhit_le : F_hit.card ≤ 1 :=
          (Finset.card_le_card hsub_hit).trans (by simp)
        let U := (Finset.univ : Finset (Fin m)) \ B
        have hU_card : U.card = m - B.card := by
          simp [U, Finset.card_sdiff, Finset.card_univ, Fintype.card_fin]
        let emb : U → DistinctCollectorPair m := fun y ↦
          ⟨(a, y.1), fun h : a = y.1 ↦ (Finset.mem_sdiff.mp y.2).2 (h ▸ haB)⟩
        have hinj_emb : Function.Injective emb := fun y₁ y₂ h ↦
          Subtype.ext (congrArg (fun z : DistinctCollectorPair m ↦ z.1.2) h)
        have hinj : U.attach.image emb ⊆ F := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨y, _, rfl⟩
          have hyB : y.1 ∉ B := (Finset.mem_sdiff.mp y.2).2
          simp [F, projSubset, emb, haB, hyB]
        have hU_le_F : m - B.card ≤ F.card := by
          rw [← hU_card, ← Finset.card_attach (s := U), ← Finset.card_image_of_injective _ hinj_emb]
          exact Finset.card_le_card hinj
        have hhalf : (m : ℝ) ≤ 2 * ((m : ℝ) - (B.card : ℝ)) := by
          have h0 : (m : ℝ) ≤ 2 * ((m - B.card : ℕ) : ℝ) := by
            have : m ≤ 2 * (m - B.card) := by omega
            exact_mod_cast this
          rwa [Nat.cast_sub (by omega)] at h0
        have hF_ge : (m - B.card : ℝ) ≤ (F.card : ℝ) := by
          have : ((m - B.card : ℕ) : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hU_le_F
          rwa [Nat.cast_sub (by omega)] at this
        have hhit_r : (F_hit.card : ℝ) ≤ 1 := by exact_mod_cast hhit_le
        calc
          (F_hit.card : ℝ) ≤ 1 := hhit_r
          _ ≤ (4 / (m : ℝ)) * (m - B.card : ℝ) := by
            rw [div_mul_eq_mul_div, le_div_iff₀' hm_pos]
            nlinarith
          _ ≤ (4 / (m : ℝ)) * (F.card : ℝ) :=
            mul_le_mul_of_nonneg_left hF_ge (by positivity)
      · have hemp : F = ∅ := by
          ext q
          simp only [F, projSubset, Finset.mem_filter, Finset.mem_univ, true_and,
            Prod.mk.injEq, Finset.notMem_empty, iff_false]
          rintro ⟨h1, _⟩
          by_cases hmem : q.1.1 ∈ B
          · simp only [hmem, ↓reduceIte, Option.some.injEq] at h1; exact haB (h1 ▸ hmem)
          · simp only [hmem, ↓reduceIte, reduceCtorEq] at h1
        have hemp_hit : F_hit = ∅ := by
          simp [F_hit, hemp]
        rw [hemp, hemp_hit]
        simp
  | none =>
    cases o₂ with
    | some b =>
      by_cases hbB : b ∈ B
      · have hsub_hit : F_hit ⊆ {⟨(v, b), fun h : v = b ↦ hvB (h.symm ▸ hbB)⟩} := by
          intro q hq
          simp only [F_hit, F, projSubset, Finset.mem_filter, Finset.mem_univ, true_and,
            Prod.mk.injEq, Finset.mem_singleton] at hq ⊢
          rcases hq with ⟨⟨_, h2⟩, hor⟩
          have hq2 : q.1.2 = b := by
            by_cases hmem : q.1.2 ∈ B
            · simp only [hmem, ↓reduceIte, Option.some.injEq] at h2; exact h2
            · simp only [hmem, ↓reduceIte, reduceCtorEq] at h2
          have hq1 : q.1.1 = v := by
            rcases hor with hq1v | hq2v
            · exact hq1v
            · exact absurd (hq2v ▸ hq2 ▸ hbB) hvB
          exact Subtype.ext (Prod.ext hq1 hq2)
        have hhit_le : F_hit.card ≤ 1 :=
          (Finset.card_le_card hsub_hit).trans (by simp)
        let U := (Finset.univ : Finset (Fin m)) \ B
        have hU_card : U.card = m - B.card := by
          simp [U, Finset.card_sdiff, Finset.card_univ, Fintype.card_fin]
        let emb : U → DistinctCollectorPair m := fun x ↦
          ⟨(x.1, b), fun h : x.1 = b ↦ (Finset.mem_sdiff.mp x.2).2 (h.symm ▸ hbB)⟩
        have hinj_emb : Function.Injective emb := fun x₁ x₂ h ↦
          Subtype.ext (congrArg (fun z : DistinctCollectorPair m ↦ z.1.1) h)
        have hinj : U.attach.image emb ⊆ F := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨x, _, rfl⟩
          have hxB : x.1 ∉ B := (Finset.mem_sdiff.mp x.2).2
          simp [F, projSubset, emb, hxB, hbB]
        have hU_le_F : m - B.card ≤ F.card := by
          rw [← hU_card, ← Finset.card_attach (s := U), ← Finset.card_image_of_injective _ hinj_emb]
          exact Finset.card_le_card hinj
        have hhalf : (m : ℝ) ≤ 2 * ((m : ℝ) - (B.card : ℝ)) := by
          have h0 : (m : ℝ) ≤ 2 * ((m - B.card : ℕ) : ℝ) := by
            have : m ≤ 2 * (m - B.card) := by omega
            exact_mod_cast this
          rwa [Nat.cast_sub (by omega)] at h0
        have hF_ge : (m - B.card : ℝ) ≤ (F.card : ℝ) := by
          have : ((m - B.card : ℕ) : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hU_le_F
          rwa [Nat.cast_sub (by omega)] at this
        have hhit_r : (F_hit.card : ℝ) ≤ 1 := by exact_mod_cast hhit_le
        calc
          (F_hit.card : ℝ) ≤ 1 := hhit_r
          _ ≤ (4 / (m : ℝ)) * (m - B.card : ℝ) := by
            rw [div_mul_eq_mul_div, le_div_iff₀' hm_pos]
            nlinarith
          _ ≤ (4 / (m : ℝ)) * (F.card : ℝ) :=
            mul_le_mul_of_nonneg_left hF_ge (by positivity)
      · have hemp : F = ∅ := by
          ext q
          simp only [F, projSubset, Finset.mem_filter, Finset.mem_univ, true_and,
            Prod.mk.injEq, Finset.notMem_empty, iff_false]
          rintro ⟨_, h2⟩
          by_cases hmem : q.1.2 ∈ B
          · simp only [hmem, ↓reduceIte, Option.some.injEq] at h2; exact hbB (h2 ▸ hmem)
          · simp only [hmem, ↓reduceIte, reduceCtorEq] at h2
        have hemp_hit : F_hit = ∅ := by
          simp [F_hit, hemp]
        rw [hemp, hemp_hit]
        simp
    | none =>
      let U := (Finset.univ : Finset (Fin m)) \ B
      have hU_card : U.card = m - B.card := by
        simp [U, Finset.card_sdiff, Finset.card_univ, Fintype.card_fin]
      have hvU : v ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvB⟩
      have hF_mem : ∀ q : DistinctCollectorPair m, q ∈ F ↔ q.1.1 ∈ U ∧ q.1.2 ∈ U := by
        intro q
        simp only [F, U, projSubset, Finset.mem_filter, Finset.mem_univ, true_and,
          Prod.mk.injEq, Finset.mem_sdiff]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨?_, ?_⟩
          · by_contra hmem; simp [hmem] at h1
          · by_contra hmem; simp [hmem] at h2
        · rintro ⟨h1, h2⟩
          simp [h1, h2]
      have hF_card : F.card = U.card * (U.card - 1) := by
        let e : {q : DistinctCollectorPair m // q ∈ F} ≃
            {p : U × U // p.1 ≠ p.2} :=
          { toFun := fun q ↦
              ⟨(⟨q.1.1.1, ((hF_mem q.1).mp q.2).1⟩, ⟨q.1.1.2, ((hF_mem q.1).mp q.2).2⟩),
               fun h ↦ q.1.2 (congrArg Subtype.val h)⟩
            invFun := fun p ↦
              ⟨⟨(p.1.1.1, p.1.2.1), fun h ↦ p.2 (Subtype.ext h)⟩,
               (hF_mem _).mpr ⟨p.1.1.2, p.1.2.2⟩⟩
            left_inv := fun q ↦ Subtype.ext (Subtype.ext rfl)
            right_inv := fun p ↦ Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)) }
        let eqU : U ≃ Fin U.card := Fintype.equivFinOfCardEq (Fintype.card_coe U)
        let e_u : {p : U × U // p.1 ≠ p.2} ≃ DistinctCollectorPair U.card :=
          Equiv.subtypeEquiv (Equiv.prodCongr eqU eqU)
            fun _ ↦ not_congr eqU.injective.eq_iff.symm
        have hcongr := Fintype.card_congr (e.trans e_u)
        simpa [Fintype.card_coe, card_distinctCollectorPair U.card] using hcongr
      let emb₁ : (U.erase v) → DistinctCollectorPair m := fun y ↦
        ⟨(v, y.1), fun h : v = y.1 ↦ (Finset.ne_of_mem_erase y.2).symm h⟩
      let emb₂ : (U.erase v) → DistinctCollectorPair m := fun x ↦
        ⟨(x.1, v), fun h : x.1 = v ↦ Finset.ne_of_mem_erase x.2 h⟩
      have hhit_sub : F_hit ⊆ (U.erase v).attach.image emb₁ ∪ (U.erase v).attach.image emb₂ := by
        intro q hq
        simp only [F_hit, Finset.mem_filter, Finset.mem_union, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists] at hq ⊢
        rcases hq with ⟨hqF, hq1 | hq2⟩
        · left
          refine ⟨q.1.2, Finset.mem_erase.mpr ⟨fun h ↦ q.2 (hq1.trans h.symm),
            ((hF_mem q).mp hqF).2⟩, Subtype.ext (Prod.ext hq1.symm rfl)⟩
        · right
          refine ⟨q.1.1, Finset.mem_erase.mpr ⟨fun h ↦ q.2 (h.trans hq2.symm),
            ((hF_mem q).mp hqF).1⟩, Subtype.ext (Prod.ext rfl hq2.symm)⟩
      have hhit_le : F_hit.card ≤ 2 * (U.card - 1) := by
        calc
          F_hit.card ≤ ((U.erase v).attach.image emb₁ ∪ (U.erase v).attach.image emb₂).card :=
            Finset.card_le_card hhit_sub
          _ ≤ ((U.erase v).attach.image emb₁).card + ((U.erase v).attach.image emb₂).card :=
            Finset.card_union_le _ _
          _ ≤ (U.erase v).attach.card + (U.erase v).attach.card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ = 2 * (U.card - 1) := by
            rw [Finset.card_attach, Finset.card_erase_of_mem hvU]; omega
      have hU_ge1 : 1 ≤ U.card := Finset.one_le_card.mpr ⟨v, hvU⟩
      have hhalf : (m : ℝ) ≤ 2 * (U.card : ℝ) := by
        have : m ≤ 2 * U.card := by omega
        exact_mod_cast this
      have hU1_nonneg : (0 : ℝ) ≤ (U.card : ℝ) - 1 := by
        have : (1 : ℝ) ≤ U.card := by exact_mod_cast hU_ge1
        linarith
      calc
        (F_hit.card : ℝ) ≤ (2 * (U.card - 1) : ℕ) := by exact_mod_cast hhit_le
        _ = 2 * ((U.card : ℝ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_sub hU_ge1]; push_cast; ring
        _ ≤ (4 / (m : ℝ)) * ((U.card : ℝ) * ((U.card : ℝ) - 1)) := by
          rw [div_mul_eq_mul_div, le_div_iff₀' hm_pos]
          nlinarith
        _ = (4 / (m : ℝ)) * (F.card : ℝ) := by
          rw [hF_card, Nat.cast_mul, Nat.cast_sub hU_ge1]
          push_cast
          ring

/-- **Subset hitting probability bound (`lem:mainlb2`, lines 278–280)**: by induction on
`A : Finset (Fin m)` of cardinality `≤ m / 2` (`m ≥ 8`), the fraction of `r_e`-round exchange
sequences hitting every collector in `A` is at most `(1 - (1 - 4 / m)^r_e)^(|A|)`. -/
private lemma card_hitsAll_le {m : ℕ} (hm8 : 8 ≤ m) (r_e : ℕ) (A : Finset (Fin m))
    (hA : A.card ≤ m / 2) :
    ((Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦ hitsAll A seq).card : ℝ) ≤
      (1 - (1 - 4 / (m : ℝ)) ^ r_e) ^ A.card *
        (Fintype.card (DistinctCollectorPair m) : ℝ) ^ r_e := by
  classical
  have hm_pos : (0 : ℝ) < m := by
    have : (8 : ℝ) ≤ m := by exact_mod_cast hm8
    linarith
  have h4m_nonneg : 0 ≤ 1 - 4 / (m : ℝ) := by
    have : (8 : ℝ) ≤ m := by exact_mod_cast hm8
    rw [sub_nonneg, div_le_one hm_pos]
    linarith
  induction A using Finset.induction_on with
  | empty =>
    have huniv :
        (Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦ hitsAll ∅ seq) =
          Finset.univ := by
      ext seq
      simp [hitsAll]
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Finset.card_empty, pow_zero,
      one_mul, Nat.cast_pow]
  | @insert v B hvB ih =>
    rw [Finset.card_insert_of_notMem hvB] at hA ⊢
    have hB_lt : B.card < m / 2 := by omega
    let E_B := Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦ hitsAll B seq
    let E_ins := Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
      hitsAll (insert v B) seq
    let Φ (seq : Fin r_e → DistinctCollectorPair m) :
        Fin r_e → Option (Fin m) × Option (Fin m) :=
      fun i ↦ projSubset B (seq i)
    let GoodProj (πs : Fin r_e → Option (Fin m) × Option (Fin m)) : Prop :=
      ∀ u ∈ B, ∃ i : Fin r_e, (πs i).1 = some u ∨ (πs i).2 = some u
    have hhitsB_iff :
        ∀ seq : Fin r_e → DistinctCollectorPair m, hitsAll B seq ↔ GoodProj (Φ seq) := by
      intro seq
      constructor
      · intro h u hu
        rcases h u hu with ⟨i, hiu | hiu⟩
        · have hmem : (seq i).1.1 ∈ B := hiu ▸ hu
          exact ⟨i, Or.inl (by simp [Φ, projSubset, hmem, hiu])⟩
        · have hmem : (seq i).1.2 ∈ B := hiu ▸ hu
          exact ⟨i, Or.inr (by simp [Φ, projSubset, hmem, hiu])⟩
      · intro h u hu
        rcases h u hu with ⟨i, hiu | hiu⟩
        · have heq : (seq i).1.1 = u := by
            by_cases hmem : (seq i).1.1 ∈ B
            · simp only [Φ, projSubset, hmem, ↓reduceIte, Option.some.injEq] at hiu; exact hiu
            · simp only [Φ, projSubset, hmem, ↓reduceIte, reduceCtorEq] at hiu
          exact ⟨i, Or.inl heq.symm⟩
        · have heq : (seq i).1.2 = u := by
            by_cases hmem : (seq i).1.2 ∈ B
            · simp only [Φ, projSubset, hmem, ↓reduceIte, Option.some.injEq] at hiu; exact hiu
            · simp only [Φ, projSubset, hmem, ↓reduceIte, reduceCtorEq] at hiu
          exact ⟨i, Or.inr heq.symm⟩
    let P_good := Finset.univ.filter GoodProj
    have hE_B_part : E_B.card = ∑ πs ∈ P_good,
        (Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦ Φ seq = πs).card := by
      have hmaps : ∀ seq ∈ E_B, Φ seq ∈ P_good := by
        intro seq hseq
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hhitsB_iff seq).mp (Finset.mem_filter.mp hseq).2⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun πs hπs ↦ congrArg Finset.card ?_
      ext seq
      simp only [E_B, P_good, Finset.mem_filter, Finset.mem_univ, true_and] at hπs ⊢
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(hhitsB_iff seq).mpr (h ▸ hπs), h⟩⟩
    have hE_ins_part : E_ins.card = ∑ πs ∈ P_good,
        (Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
          Φ seq = πs ∧ ∃ i : Fin r_e, v = (seq i).1.1 ∨ v = (seq i).1.2).card := by
      have hmaps : ∀ seq ∈ E_ins, Φ seq ∈ P_good := by
        intro seq hseq
        have h1 := (Finset.mem_filter.mp hseq).2
        have hB : hitsAll B seq := fun u hu ↦ h1 u (Finset.mem_insert_of_mem hu)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hhitsB_iff seq).mp hB⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun πs hπs ↦ congrArg Finset.card ?_
      ext seq
      simp only [E_ins, P_good, hitsAll, Finset.mem_insert, forall_eq_or_imp,
        Finset.mem_filter, Finset.mem_univ, true_and] at hπs ⊢
      constructor
      · rintro ⟨⟨hv, _⟩, hΦ⟩
        exact ⟨hΦ, hv⟩
      · rintro ⟨hΦ, hv⟩
        exact ⟨⟨hv, (hhitsB_iff seq).mpr (hΦ ▸ hπs)⟩, hΦ⟩
    have hfiber_bound : ∀ πs ∈ P_good,
        ((Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
            Φ seq = πs ∧ ∃ i : Fin r_e, v = (seq i).1.1 ∨ v = (seq i).1.2).card : ℝ) ≤
          (1 - (1 - 4 / (m : ℝ)) ^ r_e) *
            ((Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
              Φ seq = πs).card : ℝ) := by
      intro πs _
      let Fib := Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦ Φ seq = πs
      let Fib_hit := Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
        Φ seq = πs ∧ ∃ i : Fin r_e, v = (seq i).1.1 ∨ v = (seq i).1.2
      let Fib_avoid := Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
        Φ seq = πs ∧ ∀ i : Fin r_e, v ≠ (seq i).1.1 ∧ v ≠ (seq i).1.2
      have hfib_split : Fib_hit.card + Fib_avoid.card = Fib.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext seq
          simp only [Fib_hit, Fib_avoid, Fib, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and]
          by_cases hex : ∃ i : Fin r_e, v = (seq i).1.1 ∨ v = (seq i).1.2
          · simp_all
          · have hall : ∀ i : Fin r_e, v ≠ (seq i).1.1 ∧ v ≠ (seq i).1.2 := fun i ↦
              ⟨fun h ↦ hex ⟨i, Or.inl h⟩, fun h ↦ hex ⟨i, Or.inr h⟩⟩
            simp [hall]
        · rw [Finset.disjoint_left]
          intro seq h1 h2
          simp only [Fib_hit, Fib_avoid, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          rcases h1.2 with ⟨i, hi⟩
          have ha := h2.2 i
          tauto
      have hFib_card : Fib.card = ∏ i : Fin r_e,
          (Finset.univ.filter fun q : DistinctCollectorPair m ↦ projSubset B q = πs i).card := by
        let e : {seq : Fin r_e → DistinctCollectorPair m // seq ∈ Fib} ≃
            ∀ i : Fin r_e, {q : DistinctCollectorPair m // projSubset B q = πs i} :=
          { toFun := fun seq i ↦
              ⟨seq.1 i, congrFun (Finset.mem_filter.mp seq.2).2 i⟩
            invFun := fun f ↦
              ⟨fun i ↦ (f i).1, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, funext fun i ↦ (f i).2⟩⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ rfl }
        have hcongr := Fintype.card_congr e
        rw [Fintype.card_coe, Fintype.card_pi] at hcongr
        rw [hcongr]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Fintype.card_subtype]
      have hAvoid_card : Fib_avoid.card = ∏ i : Fin r_e,
          (Finset.univ.filter fun q : DistinctCollectorPair m ↦
            projSubset B q = πs i ∧ v ≠ q.1.1 ∧ v ≠ q.1.2).card := by
        let e : {seq : Fin r_e → DistinctCollectorPair m // seq ∈ Fib_avoid} ≃
            ∀ i : Fin r_e, {q : DistinctCollectorPair m //
              projSubset B q = πs i ∧ v ≠ q.1.1 ∧ v ≠ q.1.2} :=
          { toFun := fun seq i ↦
              ⟨seq.1 i,
               ⟨congrFun (Finset.mem_filter.mp seq.2).2.1 i,
                (Finset.mem_filter.mp seq.2).2.2 i⟩⟩
            invFun := fun f ↦
              ⟨fun i ↦ (f i).1, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, ⟨funext fun i ↦ (f i).2.1, fun i ↦ (f i).2.2⟩⟩⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ rfl }
        have hcongr := Fintype.card_congr e
        rw [Fintype.card_coe, Fintype.card_pi] at hcongr
        rw [hcongr]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Fintype.card_subtype]
      have hcoord_avoid : ∀ i : Fin r_e,
          (1 - 4 / (m : ℝ)) *
              ((Finset.univ.filter fun q : DistinctCollectorPair m ↦
                projSubset B q = πs i).card : ℝ) ≤
            ((Finset.univ.filter fun q : DistinctCollectorPair m ↦
              projSubset B q = πs i ∧ v ≠ q.1.1 ∧ v ≠ q.1.2).card : ℝ) := by
        intro i
        let F_i := Finset.univ.filter fun q : DistinctCollectorPair m ↦ projSubset B q = πs i
        let F_hit_i := F_i.filter fun q ↦ q.1.1 = v ∨ q.1.2 = v
        let F_av_i := Finset.univ.filter fun q : DistinctCollectorPair m ↦
          projSubset B q = πs i ∧ v ≠ q.1.1 ∧ v ≠ q.1.2
        have hsplit_i : F_hit_i.card + F_av_i.card = F_i.card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1
            ext q
            simp only [F_hit_i, F_av_i, F_i, Finset.mem_union, Finset.mem_filter,
              Finset.mem_univ, true_and]
            tauto
          · rw [Finset.disjoint_left]
            intro q h1 h2
            simp only [F_hit_i, F_av_i, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            tauto
        have hhit_i := card_fiber_hit_le hm8 B v hvB hB_lt (πs i)
        have hsplit_ir : (F_hit_i.card : ℝ) + (F_av_i.card : ℝ) = (F_i.card : ℝ) := by
          exact_mod_cast hsplit_i
        dsimp only [F_i, F_hit_i, F_av_i] at hhit_i hsplit_ir
        linarith
      have hAvoid_ge :
          (1 - 4 / (m : ℝ)) ^ r_e * (Fib.card : ℝ) ≤ (Fib_avoid.card : ℝ) := by
        rw [hFib_card, hAvoid_card, Nat.cast_prod, Nat.cast_prod]
        have hprod :
            ∏ i : Fin r_e, (1 - 4 / (m : ℝ)) *
                ((Finset.univ.filter fun q : DistinctCollectorPair m ↦
                  projSubset B q = πs i).card : ℝ) ≤
              ∏ i : Fin r_e,
                ((Finset.univ.filter fun q : DistinctCollectorPair m ↦
                  projSubset B q = πs i ∧ v ≠ q.1.1 ∧ v ≠ q.1.2).card : ℝ) := by
          induction (Finset.univ : Finset (Fin r_e)) using Finset.induction_on with
          | empty => simp
          | @insert i s hi ih =>
            rw [Finset.prod_insert hi, Finset.prod_insert hi]
            exact mul_le_mul (hcoord_avoid i) ih
              (Finset.prod_nonneg fun _ _ ↦ mul_nonneg h4m_nonneg (Nat.cast_nonneg _))
              (Nat.cast_nonneg _)
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
        exact hprod
      have hfib_split_r : (Fib_hit.card : ℝ) + (Fib_avoid.card : ℝ) = (Fib.card : ℝ) := by
        exact_mod_cast hfib_split
      dsimp only [Fib_hit, Fib_avoid, Fib] at hAvoid_ge hfib_split_r
      linarith
    have hE_ins_le :
        (E_ins.card : ℝ) ≤ (1 - (1 - 4 / (m : ℝ)) ^ r_e) * (E_B.card : ℝ) := by
      rw [hE_ins_part, hE_B_part, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_le_sum hfiber_bound
    have h1sub_nonneg : 0 ≤ 1 - (1 - 4 / (m : ℝ)) ^ r_e := by
      have h4m_le1 : 1 - 4 / (m : ℝ) ≤ 1 := by
        have : 0 ≤ 4 / (m : ℝ) := by positivity
        linarith
      have : (1 - 4 / (m : ℝ)) ^ r_e ≤ 1 := pow_le_one₀ h4m_nonneg h4m_le1
      linarith
    calc
      (E_ins.card : ℝ) ≤ (1 - (1 - 4 / (m : ℝ)) ^ r_e) * (E_B.card : ℝ) := hE_ins_le
      _ ≤ (1 - (1 - 4 / (m : ℝ)) ^ r_e) *
            ((1 - (1 - 4 / (m : ℝ)) ^ r_e) ^ B.card *
              (Fintype.card (DistinctCollectorPair m) : ℝ) ^ r_e) :=
            mul_le_mul_of_nonneg_left (ih hB_lt.le) h1sub_nonneg
      _ = (1 - (1 - 4 / (m : ℝ)) ^ r_e) ^ (B.card + 1) *
            (Fintype.card (DistinctCollectorPair m) : ℝ) ^ r_e := by
            rw [pow_succ']
            ring

/-- **Exchanging-phase subset-hitting failure bound (`lem:mainlb2`, lines 275–281)**: for
`m ≥ max 8 (⌈(4 ln(2/ε))²⌉ + 2)`, any subset `S` of `m / 2` collectors has probability `< ε / 2`
of every collector in `S` being involved in at least one interaction within `r_e ≤ (1/16) m ln m`
rounds. -/
private lemma exchangeMeasure_real_hitsAll_lt {ε : ℝ} (hε : 0 < ε) {m r_e : ℕ} (hm8 : 8 ≤ m)
    (hm_large : (4 * Real.log (2 / ε)) ^ 2 + 2 ≤ (m : ℝ)) (S : Finset (Fin m))
    (hS : S.card = m / 2) (hre : (r_e : ℝ) ≤ (1 / 16) * (m : ℝ) * Real.log m) :
    (exchangeMeasure m r_e).real
      {seq : Fin r_e → DistinctCollectorPair m | hitsAll S seq} < ε / 2 := by
  classical
  have hm_pos : (0 : ℝ) < m := by
    have : (8 : ℝ) ≤ m := by exact_mod_cast hm8
    linarith
  have hm8r : (8 : ℝ) ≤ m := by exact_mod_cast hm8
  have hlogm0 : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  have hpair_pos : 0 < Fintype.card (DistinctCollectorPair m) := by
    rw [card_distinctCollectorPair m]
    exact Nat.mul_pos (by omega) (by omega)
  have hset :
      {seq : Fin r_e → DistinctCollectorPair m | hitsAll S seq} =
        ((Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦ hitsAll S seq :
          Finset _) : Set _) := by
    ext seq; simp
  rw [hset, exchangeMeasure_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Finset.coe_univ, Finset.uniformOn_univ_real_finset, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow]
  have hden_pos : (0 : ℝ) < (Fintype.card (DistinctCollectorPair m) : ℝ) ^ r_e := by positivity
  have hcard_le := card_hitsAll_le hm8 r_e S (by omega)
  rw [hS] at hcard_le
  have hdiv_le :
      ((Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦ hitsAll S seq).card : ℝ) /
          (Fintype.card (DistinctCollectorPair m) : ℝ) ^ r_e ≤
        (1 - (1 - 4 / (m : ℝ)) ^ r_e) ^ (m / 2) := by
    rw [div_le_iff₀ hden_pos]
    exact hcard_le
  -- Lower bound `(1 - 4 / m)^r_e ≥ (Real.sqrt m)⁻¹`
  have h4m_nonneg : 0 ≤ 4 / (m : ℝ) := by positivity
  have h4m_half : 4 / (m : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hm_pos two_pos]
    linarith
  have hbase := four_rpow_neg_le_one_sub h4m_nonneg h4m_half
  have hpow : ((4 : ℝ) ^ (-(4 / (m : ℝ)))) ^ r_e ≤ (1 - 4 / (m : ℝ)) ^ r_e :=
    pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hbase r_e
  rw [← Real.rpow_natCast ((4 : ℝ) ^ (-(4 / (m : ℝ)))) r_e,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)] at hpow
  have hexp_ge : -Real.log m / (2 * Real.log 4) ≤ -(4 / (m : ℝ)) * (r_e : ℝ) := by
    have hdiv : 4 * (r_e : ℝ) / (m : ℝ) ≤ Real.log m / (2 * Real.log 4) := by
      have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
      rw [div_le_iff₀ hm_pos]
      calc
        4 * (r_e : ℝ) ≤ 4 * ((1 / 16) * (m : ℝ) * Real.log m) := by linarith
        _ = (1 / 4) * Real.log m * (m : ℝ) := by ring
        _ ≤ (Real.log m / (2 * Real.log 4)) * (m : ℝ) := by
          have hcoef : (1 / 4) * Real.log m ≤ Real.log m / (2 * Real.log 4) := by
            rw [le_div_iff₀ (by positivity)]
            have hlog4_le2 : Real.log 4 ≤ 2 := by
              rw [Real.log_le_iff_le_exp (by norm_num)]
              have h1 := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
              have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
                rw [← Real.exp_add]; norm_num
              nlinarith [Real.exp_pos 1]
            nlinarith
          exact mul_le_mul_of_nonneg_right hcoef hm_pos.le
    have heq1 : -(4 / (m : ℝ)) * (r_e : ℝ) = -(4 * (r_e : ℝ) / (m : ℝ)) := by ring
    have heq2 : -Real.log m / (2 * Real.log 4) = -(Real.log m / (2 * Real.log 4)) := by ring
    rw [heq1, heq2]
    exact neg_le_neg hdiv
  have hrpow_mono :
      (4 : ℝ) ^ (-Real.log m / (2 * Real.log 4)) ≤ (4 : ℝ) ^ (-(4 / (m : ℝ)) * (r_e : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge
  have h4_eq : (4 : ℝ) ^ (-Real.log m / (2 * Real.log 4)) = (Real.sqrt m)⁻¹ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hlog4_ne : Real.log 4 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have harg : Real.log 4 * (-Real.log m / (2 * Real.log 4)) = Real.log m * -(1 / 2 : ℝ) := by
      field_simp
    rw [harg, ← Real.rpow_def_of_pos hm_pos, Real.rpow_neg hm_pos.le, Real.sqrt_eq_rpow]
  have hsurv : (Real.sqrt m)⁻¹ ≤ (1 - 4 / (m : ℝ)) ^ r_e := (h4_eq ▸ hrpow_mono).trans hpow
  have hhit_le : 1 - (1 - 4 / (m : ℝ)) ^ r_e ≤ 1 - (Real.sqrt m)⁻¹ := by linarith
  have hhit_nonneg : 0 ≤ 1 - (1 - 4 / (m : ℝ)) ^ r_e := by
    have h4m_le1 : 1 - 4 / (m : ℝ) ≤ 1 := by linarith
    have : (1 - 4 / (m : ℝ)) ^ r_e ≤ 1 := pow_le_one₀ (by linarith) h4m_le1
    linarith
  have hpow2 :
      (1 - (1 - 4 / (m : ℝ)) ^ r_e) ^ (m / 2) ≤ (1 - (Real.sqrt m)⁻¹) ^ (m / 2) :=
    pow_le_pow_left₀ hhit_nonneg hhit_le (m / 2)
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hinv_pos : 0 < (Real.sqrt m)⁻¹ := inv_pos.mpr hsqrt_pos
  have hbase_nonneg : 0 ≤ 1 - (Real.sqrt m)⁻¹ := by
    have : 1 ≤ Real.sqrt m := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    have : (Real.sqrt m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
    linarith
  have hexp_bound :
      (1 - (Real.sqrt m)⁻¹) ^ (m / 2) ≤ Real.exp (-(Real.sqrt m)⁻¹ * ((m / 2 : ℕ) : ℝ)) := by
    calc
      (1 - (Real.sqrt m)⁻¹) ^ (m / 2) ≤ (Real.exp (-(Real.sqrt m)⁻¹)) ^ (m / 2) :=
        pow_le_pow_left₀ hbase_nonneg (one_sub_le_exp_neg (Real.sqrt m)⁻¹) (m / 2)
      _ = Real.exp (-(Real.sqrt m)⁻¹ * ((m / 2 : ℕ) : ℝ)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
  have hm_div2_ge : (m : ℝ) / 4 ≤ ((m / 2 : ℕ) : ℝ) := by
    have : m ≤ 4 * (m / 2) := by omega
    have : (m : ℝ) ≤ 4 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hsqrt_mul : (Real.sqrt m)⁻¹ * ((m : ℝ) / 4) = Real.sqrt m / 4 := by
    have hsq : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    calc
      (Real.sqrt m)⁻¹ * ((m : ℝ) / 4) =
          ((Real.sqrt m)⁻¹ * Real.sqrt m) * Real.sqrt m / 4 := by
        rw [mul_assoc, hsq]; ring
      _ = Real.sqrt m / 4 := by
        rw [inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
  have hsqrt_gt : 4 * Real.log (2 / ε) < Real.sqrt m := by
    by_cases hlog_nonpos : Real.log (2 / ε) ≤ 0
    · linarith
    · push Not at hlog_nonpos
      have hsq_lt : (4 * Real.log (2 / ε)) ^ 2 < (Real.sqrt m) ^ 2 := by
        rw [Real.sq_sqrt hm_pos.le]
        linarith
      nlinarith
  have hexp_lt : Real.exp (-(Real.sqrt m)⁻¹ * ((m / 2 : ℕ) : ℝ)) < ε / 2 := by
    have harg_lt : -(Real.sqrt m)⁻¹ * ((m / 2 : ℕ) : ℝ) < Real.log (ε / 2) := by
      have hlog_inv : Real.log (ε / 2) = -Real.log (2 / ε) := by
        have hinv : ε / 2 = (2 / ε)⁻¹ := by field_simp
        rw [hinv, Real.log_inv]
      have h1 : (Real.sqrt m)⁻¹ * ((m : ℝ) / 4) ≤ (Real.sqrt m)⁻¹ * ((m / 2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hm_div2_ge hinv_pos.le
      linarith
    calc
      Real.exp (-(Real.sqrt m)⁻¹ * ((m / 2 : ℕ) : ℝ)) < Real.exp (Real.log (ε / 2)) :=
        Real.exp_lt_exp.mpr harg_lt
      _ = ε / 2 := Real.exp_log (by positivity)
  linarith

/-- **Collection-phase Markov bound (`lem:mainlb2`, lines 269–271)**: if a single collector
completes its collection in `r_c` rounds with probability `< q`, then the probability that strictly
more than `m / 2` collectors complete their collections in the collection phase is `< 2 * q`. -/
private lemma collectionMeasure_real_many_full_lt {q : ℝ} (hq_pos : 0 < q) (m n r_c : ℕ)
    [NeZero m] [NeZero n]
    (hq :
      (couponSampleMeasure (Fin n) r_c).real {σ : Fin r_c → Fin n | Function.Surjective σ} < q) :
    (collectionMeasure m n r_c).real
        {ω₁ : CollectionOutcome m n r_c |
          m / 2 < #(Finset.univ.filter fun v : Fin m ↦ HasFullCollection (initialCount ω₁) v)} <
      2 * q := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let G_col : Finset (CollectionOutcome m n r_c) :=
    Finset.univ.filter fun ω₁ : CollectionOutcome m n r_c ↦
      m / 2 < #(Finset.univ.filter fun v : Fin m ↦ HasFullCollection (initialCount ω₁) v)
  let E_v (v : Fin m) : Finset (CollectionOutcome m n r_c) :=
    Finset.univ.filter fun ω₁ : CollectionOutcome m n r_c ↦ HasFullCollection (initialCount ω₁) v
  have hEv_prob : ∀ v : Fin m,
      ((E_v v).card : ℝ) / ((n : ℝ) ^ r_c) ^ m =
        (couponSampleMeasure (Fin n) r_c).real {σ : Fin r_c → Fin n | Function.Surjective σ} := by
    intro v
    have hset_v :
        {ω₁ : CollectionOutcome m n r_c | Function.Surjective (ω₁ v)} =
          ((E_v v : Finset _) : Set _) := by
      ext ω₁
      simp only [E_v, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        hasFullCollection_iff, Set.mem_ofPred_eq, Function.Surjective,
        initialCount_def, Finset.one_le_card, Finset.Nonempty]
    have hmeas := congrArg (fun μ : Measure (Fin r_c → Fin n) ↦
      μ.real {σ : Fin r_c → Fin n | Function.Surjective σ}) (collectionMeasure_map_eval m n r_c v)
    rw [Measure.real_def,
      Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,
      ← Measure.real_def] at hmeas
    have hpre :
        (fun ω₁ : CollectionOutcome m n r_c ↦ ω₁ v) ⁻¹'
            {σ : Fin r_c → Fin n | Function.Surjective σ} =
          {ω₁ : CollectionOutcome m n r_c | Function.Surjective (ω₁ v)} := rfl
    rw [hpre, hset_v, collectionMeasure_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
      Finset.coe_univ, Finset.uniformOn_univ_real_finset, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow] at hmeas
    exact hmeas
  have hdouble :
      ∑ ω₁ : CollectionOutcome m n r_c,
          #(Finset.univ.filter fun v : Fin m ↦ HasFullCollection (initialCount ω₁) v) =
        ∑ v : Fin m, (E_v v).card := by
    simp only [E_v, Finset.card_filter]
    rw [Finset.sum_comm]
  have hmarkov_nat : m * G_col.card ≤ 2 * ∑ v : Fin m, (E_v v).card := by
    rw [← hdouble]
    calc
      m * G_col.card = ∑ _ω₁ ∈ G_col, m := by simp [mul_comm]
      _ ≤ ∑ ω₁ ∈ G_col,
            2 * #(Finset.univ.filter fun v : Fin m ↦ HasFullCollection (initialCount ω₁) v) := by
          refine Finset.sum_le_sum fun ω₁ hω₁ ↦ ?_
          have hgt := (Finset.mem_filter.mp hω₁).2
          omega
      _ = 2 * ∑ ω₁ ∈ G_col,
            #(Finset.univ.filter fun v : Fin m ↦ HasFullCollection (initialCount ω₁) v) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * ∑ ω₁ : CollectionOutcome m n r_c,
            #(Finset.univ.filter fun v : Fin m ↦ HasFullCollection (initialCount ω₁) v) :=
          Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  have hset_G :
      {ω₁ : CollectionOutcome m n r_c |
        m / 2 < #(Finset.univ.filter fun v : Fin m ↦ HasFullCollection (initialCount ω₁) v)} =
        (G_col : Set _) := by
    ext ω₁; simp [G_col]
  rw [hset_G, collectionMeasure_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Finset.coe_univ, Finset.uniformOn_univ_real_finset, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow]
  have hden_pos : (0 : ℝ) < ((n : ℝ) ^ r_c) ^ m := by positivity
  have hmarkov_r :
      (m : ℝ) * (G_col.card : ℝ) ≤ 2 * ∑ v : Fin m, ((E_v v).card : ℝ) := by
    have h : ((m * G_col.card : ℕ) : ℝ) ≤ ((2 * ∑ v : Fin m, (E_v v).card : ℕ) : ℝ) := by
      exact_mod_cast hmarkov_nat
    simpa [Nat.cast_mul, Nat.cast_sum] using h
  have hsum_lt :
      ∑ v : Fin m, (((E_v v).card : ℝ) / ((n : ℝ) ^ r_c) ^ m) < (m : ℝ) * q := by
    calc
      ∑ v : Fin m, (((E_v v).card : ℝ) / ((n : ℝ) ^ r_c) ^ m)
          = ∑ _v : Fin m, (couponSampleMeasure (Fin n) r_c).real
              {σ : Fin r_c → Fin n | Function.Surjective σ} := by
            refine Finset.sum_congr rfl fun v _ ↦ hEv_prob v
      _ = (m : ℝ) * (couponSampleMeasure (Fin n) r_c).real
              {σ : Fin r_c → Fin n | Function.Surjective σ} := by
            simp [Finset.card_univ, Fintype.card_fin]
      _ < (m : ℝ) * q := mul_lt_mul_of_pos_left hq hm_pos
  have hdiv_sum :
      (G_col.card : ℝ) / ((n : ℝ) ^ r_c) ^ m ≤
        (2 / (m : ℝ)) * ∑ v : Fin m, (((E_v v).card : ℝ) / ((n : ℝ) ^ r_c) ^ m) := by
    rw [div_le_iff₀ hden_pos]
    calc
      (G_col.card : ℝ) = (1 / (m : ℝ)) * ((m : ℝ) * (G_col.card : ℝ)) := by field_simp
      _ ≤ (1 / (m : ℝ)) * (2 * ∑ v : Fin m, ((E_v v).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hmarkov_r (by positivity)
      _ = ((2 / (m : ℝ)) * ∑ v : Fin m, (((E_v v).card : ℝ) / ((n : ℝ) ^ r_c) ^ m)) *
            ((n : ℝ) ^ r_c) ^ m := by
          rw [← Finset.sum_div, mul_assoc (2 / (m : ℝ)), div_mul_cancel₀ _ hden_pos.ne']
          ring
  calc
    (G_col.card : ℝ) / ((n : ℝ) ^ r_c) ^ m ≤
        (2 / (m : ℝ)) * ∑ v : Fin m, (((E_v v).card : ℝ) / ((n : ℝ) ^ r_c) ^ m) := hdiv_sum
    _ < (2 / (m : ℝ)) * ((m : ℝ) * q) :=
        mul_lt_mul_of_pos_left hsum_lt (by positivity)
    _ = 2 * q := by field_simp

/-- **Lemma `lem:mainlb2` (lines 265–287)**: if the collection phase takes
`r_c = n ln n - ω(n)` rounds (quantified as `r_c ≤ n ln n - d n` for sufficiently large `d > 0`),
then for every target constant success probability `ε > 0`, `r_e = Ω(m log m)` exchanging rounds
are necessary to complete all `m` collections with probability at least `ε`. -/
theorem main_lower_bound_log_m (ε : ℝ) (hε : 0 < ε) :
    ∃ (c d : ℝ) (N₀ : ℕ), 0 < c ∧ 0 < d ∧ 2 ≤ N₀ ∧
      ∀ (m n r_c r_e : ℕ) [NeZero m] [NeZero n],
        N₀ ≤ n → (r_c : ℝ) ≤ (n : ℝ) * Real.log n - d * (n : ℝ) →
        (r_e : ℝ) ≤ c * (m : ℝ) * Real.log m →
        ∀ P : ExchangeProtocol m n r_e,
          (protocolMeasure m n r_c r_e).real
            {ω : ProtocolOutcome m n r_c r_e | AllFullCollections (runProtocol P ω)} < ε := by
  classical
  let δ : ℝ := min (ε / 4) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨c₁, N₁, hc₁, _, hGumbel⟩ := exists_couponSampleMeasure_real_surjective_lt hδ_pos
  let B_m : ℕ := max 8 (Nat.ceil ((4 * Real.log (2 / ε)) ^ 2) + 4)
  have hBm8 : 8 ≤ B_m := le_max_left _ _
  have hBm_pos : (0 : ℝ) < B_m := by
    have : (8 : ℝ) ≤ B_m := by exact_mod_cast hBm8
    linarith
  have hlogBm_pos : 0 < Real.log B_m := Real.log_pos (by
    have : (8 : ℝ) ≤ B_m := by exact_mod_cast hBm8
    linarith)
  let c : ℝ := min (1 / 16) (1 / (2 * (B_m : ℝ) * Real.log B_m))
  have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
  let N₀ : ℕ := max N₁ 2
  refine ⟨c, c₁, N₀, hc_pos, hc₁, le_max_right _ _,
    fun m n r_c r_e _ _ hn hrc hre P ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hrc_gumbel : (r_c : ℝ) ≤ (n : ℝ) * (Real.log n - c₁) := by
    calc
      (r_c : ℝ) ≤ (n : ℝ) * Real.log n - c₁ * (n : ℝ) := hrc
      _ = (n : ℝ) * (Real.log n - c₁) := by ring
  have hq_lt_δ :
      (couponSampleMeasure (Fin n) r_c).real {σ : Fin r_c → Fin n | Function.Surjective σ} < δ :=
    hGumbel n r_c (le_trans (le_max_left _ _) hn) hrc_gumbel
  have hq_lt :
      (couponSampleMeasure (Fin n) r_c).real {σ : Fin r_c → Fin n | Function.Surjective σ} <
        ε / 4 :=
    lt_of_lt_of_le hq_lt_δ (min_le_left _ _)
  by_cases hm_small : m < B_m
  · -- Bounded-`m` regime (`m < B_m`): `c * m * ln m < 1` forces `r_e = 0`
    have hre_zero : r_e = 0 := by
      by_cases hm1 : m = 1
      · subst hm1
        simp only [Nat.cast_one, Real.log_one, mul_zero] at hre
        by_contra hne
        have : (1 : ℝ) ≤ r_e := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
        linarith
      · have hm2 : 2 ≤ m := by
          have := NeZero.pos m
          omega
        have hlogm_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm2)
        have hm_lt_r : (m : ℝ) < (B_m : ℝ) := by exact_mod_cast hm_small
        have hlogm_lt : Real.log m < Real.log B_m := Real.log_lt_log hm_pos hm_lt_r
        have hprod_lt : c * (m : ℝ) * Real.log m < 1 := by
          calc
            c * (m : ℝ) * Real.log m ≤
                (1 / (2 * (B_m : ℝ) * Real.log B_m)) * (m : ℝ) * Real.log m := by
              gcongr
              exact min_le_right _ _
            _ < (1 / (2 * (B_m : ℝ) * Real.log B_m)) * (B_m : ℝ) * Real.log B_m := by
              have h1 : (m : ℝ) * Real.log m < (B_m : ℝ) * Real.log B_m :=
                mul_lt_mul'' hm_lt_r hlogm_lt hm_pos.le hlogm_pos.le
              have hcoef_pos : 0 < 1 / (2 * (B_m : ℝ) * Real.log B_m) := by positivity
              nlinarith
            _ = 1 / 2 := by field_simp
            _ < 1 := by norm_num
        by_contra hne
        have : (1 : ℝ) ≤ r_e := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
        linarith
    subst hre_zero
    let v₀ : Fin m := ⟨0, NeZero.pos m⟩
    have hsub :
        {ω : ProtocolOutcome m n r_c 0 | AllFullCollections (runProtocol P ω)} ⊆
          {ω : ProtocolOutcome m n r_c 0 | Function.Surjective (ω.1 v₀)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, allFullCollections_iff, hasFullCollection_iff,
        runProtocol_def, execPrefix_zero, initialCount_def, Function.Surjective,
        Finset.one_le_card, Finset.Nonempty, Finset.mem_filter, Finset.mem_univ,
        true_and] at hω ⊢
      exact fun α ↦ hω v₀ α
    have hset_prot :
        {ω : ProtocolOutcome m n r_c 0 | Function.Surjective (ω.1 v₀)} =
          ((Finset.univ.filter fun ω : ProtocolOutcome m n r_c 0 ↦
            Function.Surjective (ω.1 v₀) : Finset _) : Set _) := by
      ext ω; simp
    have hset_col :
        {ω₁ : CollectionOutcome m n r_c | Function.Surjective (ω₁ v₀)} =
          ((Finset.univ.filter fun ω₁ : CollectionOutcome m n r_c ↦
            Function.Surjective (ω₁ v₀) : Finset _) : Set _) := by
      ext ω₁; simp
    have hcard_eq :
        (Finset.univ.filter fun ω : ProtocolOutcome m n r_c 0 ↦
            Function.Surjective (ω.1 v₀)).card =
          (Finset.univ.filter fun ω₁ : CollectionOutcome m n r_c ↦
            Function.Surjective (ω₁ v₀)).card := by
      let e : {ω : ProtocolOutcome m n r_c 0 // Function.Surjective (ω.1 v₀)} ≃
          {ω₁ : CollectionOutcome m n r_c // Function.Surjective (ω₁ v₀)} :=
        { toFun := fun ω ↦ ⟨ω.1.1, ω.2⟩
          invFun := fun ω₁ ↦ ⟨(ω₁.1, fun i ↦ Fin.elim0 i), ω₁.2⟩
          left_inv := fun ω ↦ Subtype.ext (Prod.ext rfl (funext fun i ↦ Fin.elim0 i))
          right_inv := fun _ ↦ Subtype.ext rfl }
      have hcongr := Fintype.card_congr e
      rw [← Fintype.card_subtype, hcongr, Fintype.card_subtype]
    have hmeas_v₀ := congrArg (fun μ : Measure (Fin r_c → Fin n) ↦
      μ.real {σ : Fin r_c → Fin n | Function.Surjective σ}) (collectionMeasure_map_eval m n r_c v₀)
    rw [Measure.real_def,
      Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,
      ← Measure.real_def] at hmeas_v₀
    have hpre :
        (fun ω₁ : CollectionOutcome m n r_c ↦ ω₁ v₀) ⁻¹'
            {σ : Fin r_c → Fin n | Function.Surjective σ} =
          {ω₁ : CollectionOutcome m n r_c | Function.Surjective (ω₁ v₀)} := rfl
    rw [hpre] at hmeas_v₀
    have hprot_eq :
        (protocolMeasure m n r_c 0).real
            {ω : ProtocolOutcome m n r_c 0 | Function.Surjective (ω.1 v₀)} =
          (collectionMeasure m n r_c).real
            {ω₁ : CollectionOutcome m n r_c | Function.Surjective (ω₁ v₀)} := by
      rw [hset_prot, hset_col, protocolMeasure_def, collectionMeasure_def,
        ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
        ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
        Finset.coe_univ, Finset.coe_univ, Finset.uniformOn_univ_real_finset,
        Finset.uniformOn_univ_real_finset, hcard_eq, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, pow_zero, mul_one]
    calc
      (protocolMeasure m n r_c 0).real
          {ω : ProtocolOutcome m n r_c 0 | AllFullCollections (runProtocol P ω)}
          ≤ (protocolMeasure m n r_c 0).real
              {ω : ProtocolOutcome m n r_c 0 | Function.Surjective (ω.1 v₀)} :=
            measureReal_mono (h₂ := MeasureTheory.measure_ne_top _ _) hsub
      _ = (couponSampleMeasure (Fin n) r_c).real
            {σ : Fin r_c → Fin n | Function.Surjective σ} := hprot_eq.trans hmeas_v₀
      _ < ε / 4 := hq_lt
      _ < ε := by linarith
  · -- Large-`m` regime (`B_m ≤ m`): Markov on collection phase + subset hitting bound
    push Not at hm_small
    have hm8 : 8 ≤ m := le_trans hBm8 hm_small
    have hm_large : (4 * Real.log (2 / ε)) ^ 2 + 2 ≤ (m : ℝ) := by
      have hceil : Nat.ceil ((4 * Real.log (2 / ε)) ^ 2) + 4 ≤ m :=
        le_trans (le_max_right _ _) hm_small
      have hceil_r : (Nat.ceil ((4 * Real.log (2 / ε)) ^ 2) : ℝ) + 4 ≤ m := by exact_mod_cast hceil
      linarith [Nat.le_ceil ((4 * Real.log (2 / ε)) ^ 2)]
    have hre16 : (r_e : ℝ) ≤ (1 / 16) * (m : ℝ) * Real.log m := by
      have hlogm0 : 0 ≤ Real.log m := Real.log_nonneg (by
        have : (8 : ℝ) ≤ m := by exact_mod_cast hm8
        linarith)
      have hc16 : c ≤ 1 / 16 := min_le_left _ _
      nlinarith
    have hpair_pos : 0 < Fintype.card (DistinctCollectorPair m) := by
      rw [card_distinctCollectorPair m]
      exact Nat.mul_pos (by omega) (by omega)
    let C := Fintype.card (DistinctCollectorPair m)
    let G_col : Finset (CollectionOutcome m n r_c) :=
      Finset.univ.filter fun ω₁ : CollectionOutcome m n r_c ↦
        m / 2 < #(Finset.univ.filter fun v : Fin m ↦ HasFullCollection (initialCount ω₁) v)
    let B_col : Finset (CollectionOutcome m n r_c) :=
      Finset.univ.filter fun ω₁ : CollectionOutcome m n r_c ↦
        #(Finset.univ.filter fun v : Fin m ↦ HasFullCollection (initialCount ω₁) v) ≤ m / 2
    let E_win : Finset (ProtocolOutcome m n r_c r_e) :=
      Finset.univ.filter fun ω : ProtocolOutcome m n r_c r_e ↦
        AllFullCollections (runProtocol P ω)
    have hG_prob :
        (G_col.card : ℝ) / ((n : ℝ) ^ r_c) ^ m < ε / 2 := by
      have hmark := collectionMeasure_real_many_full_lt
        (by positivity : 0 < ε / 4) m n r_c hq_lt
      have hset_G :
          {ω₁ : CollectionOutcome m n r_c |
            m / 2 < #(Finset.univ.filter fun v : Fin m ↦ HasFullCollection (initialCount ω₁) v)} =
            (G_col : Set _) := by
        ext ω₁; simp [G_col]
      rw [hset_G, collectionMeasure_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
        Finset.coe_univ, Finset.uniformOn_univ_real_finset, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow] at hmark
      linarith
    have hB_fiber : ∀ ω₁ ∈ B_col,
        ((Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
          AllFullCollections (runProtocol P (ω₁, seq))).card : ℝ) ≤
          (ε / 2) * (C : ℝ) ^ r_e := by
      intro ω₁ hω₁
      have hfull_le :
          #(Finset.univ.filter fun v : Fin m ↦ HasFullCollection (initialCount ω₁) v) ≤ m / 2 :=
        (Finset.mem_filter.mp hω₁).2
      let I := Finset.univ.filter fun v : Fin m ↦ ¬ HasFullCollection (initialCount ω₁) v
      have hI_card : m / 2 ≤ I.card := by
        have hpart :
            #(Finset.univ.filter fun v : Fin m ↦ HasFullCollection (initialCount ω₁) v) +
              I.card = m := by
          rw [← Finset.card_union_of_disjoint]
          · have huniv :
                (Finset.univ.filter fun v : Fin m ↦ HasFullCollection (initialCount ω₁) v) ∪ I =
                  Finset.univ := by
              ext v
              simp only [I, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]
              exact iff_true_intro (em _)
            rw [huniv, Finset.card_univ, Fintype.card_fin]
          · rw [Finset.disjoint_left]
            intro v h1 h2
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            exact h2 h1
        omega
      obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hI_card
      have hsub_hit :
          (Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
            AllFullCollections (runProtocol P (ω₁, seq))) ⊆
            (Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦ hitsAll S seq) := by
        intro seq hseq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, allFullCollections_iff] at hseq ⊢
        intro v hvS
        have hv_not_full : ¬ HasFullCollection (initialCount ω₁) v :=
          (Finset.mem_filter.mp (hS_sub hvS)).2
        by_contra! hnot_inv
        have hinv : ∀ i : Fin r_e, v ≠ (seq i).1.1 ∧ v ≠ (seq i).1.2 := fun i ↦
          ⟨fun h ↦ (hnot_inv i).1 h, fun h ↦ (hnot_inv i).2 h⟩
        have heq := runProtocol_eq_initial_of_not_involved P (ω₁, seq) v hinv
        have hv_full : HasFullCollection (runProtocol P (ω₁, seq)) v := hseq v
        rw [hasFullCollection_iff, heq, ← hasFullCollection_iff] at hv_full
        exact hv_not_full hv_full
      have hex_lt := exchangeMeasure_real_hitsAll_lt hε hm8 hm_large S hS_card hre16
      have hset_hit :
          {seq : Fin r_e → DistinctCollectorPair m | hitsAll S seq} =
            ((Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
              hitsAll S seq : Finset _) : Set _) := by
        ext seq; simp
      rw [hset_hit, exchangeMeasure_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
        Finset.coe_univ, Finset.uniformOn_univ_real_finset, Fintype.card_fun, Fintype.card_fin,
        Nat.cast_pow] at hex_lt
      have hden_C : (0 : ℝ) < (C : ℝ) ^ r_e := by
        dsimp only [C]; positivity
      have hcard_le_hit :
          ((Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
              AllFullCollections (runProtocol P (ω₁, seq))).card : ℝ) ≤
            ((Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
              hitsAll S seq).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_hit
      have hmul_lt :
          ((Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
              hitsAll S seq).card : ℝ) ≤ (ε / 2) * (C : ℝ) ^ r_e := by
        dsimp only [C] at hex_lt ⊢
        rw [div_lt_iff₀ hden_C] at hex_lt
        exact hex_lt.le
      exact hcard_le_hit.trans hmul_lt
    have hE_win_part :
        E_win.card = ∑ ω₁ : CollectionOutcome m n r_c,
          (Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
            AllFullCollections (runProtocol P (ω₁, seq))).card := by
      have hmaps : ∀ ω ∈ E_win, ω.1 ∈ (Finset.univ : Finset (CollectionOutcome m n r_c)) :=
        fun _ _ ↦ Finset.mem_univ _
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun ω₁ _ ↦ ?_
      let e : {ω : ProtocolOutcome m n r_c r_e // ω ∈ E_win ∧ ω.1 = ω₁} ≃
          {seq : Fin r_e → DistinctCollectorPair m //
            AllFullCollections (runProtocol P (ω₁, seq))} :=
        { toFun := fun ω ↦
            ⟨ω.1.2, by
              have h1 := (Finset.mem_filter.mp ω.2.1).2
              rcases ω with ⟨⟨a, b⟩, _, rfl⟩
              exact h1⟩
          invFun := fun seq ↦
            ⟨(ω₁, seq.1), ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, seq.2⟩, rfl⟩⟩
          left_inv := fun ω ↦ by
            rcases ω with ⟨⟨a, b⟩, _, rfl⟩
            rfl
          right_inv := fun _ ↦ Subtype.ext rfl }
      have hcongr := Fintype.card_congr e
      have hlhs :
          (E_win.filter fun a ↦ a.1 = ω₁).card =
            (Finset.univ.filter fun a : ProtocolOutcome m n r_c r_e ↦
              a ∈ E_win ∧ a.1 = ω₁).card := by
        congr 1; ext a; simp [and_comm]
      rw [hlhs, ← Fintype.card_subtype, hcongr, Fintype.card_subtype]
    have hGB_union : (Finset.univ : Finset (CollectionOutcome m n r_c)) = G_col ∪ B_col := by
      ext ω₁
      simp only [G_col, B_col, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
        true_iff]
      omega
    have hGB_disj : Disjoint G_col B_col := by
      rw [Finset.disjoint_left]
      intro ω₁ h1 h2
      simp only [G_col, B_col, Finset.mem_filter] at h1 h2
      omega
    have hB_le_univ : (B_col.card : ℝ) ≤ ((n : ℝ) ^ r_c) ^ m := by
      have h1 : B_col.card ≤ (Finset.univ : Finset (CollectionOutcome m n r_c)).card :=
        Finset.card_le_univ _
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin] at h1
      have h2 : ((B_col.card : ℕ) : ℝ) ≤ (((n ^ r_c) ^ m : ℕ) : ℝ) := by exact_mod_cast h1
      simpa [Nat.cast_pow] using h2
    have hE_win_le :
        (E_win.card : ℝ) ≤
          (G_col.card : ℝ) * (C : ℝ) ^ r_e + (B_col.card : ℝ) * ((ε / 2) * (C : ℝ) ^ r_e) := by
      rw [hE_win_part, hGB_union, Finset.sum_union hGB_disj, Nat.cast_add]
      have hG_sum :
          ((∑ ω₁ ∈ G_col, (Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
              AllFullCollections (runProtocol P (ω₁, seq))).card : ℕ) : ℝ) ≤
            (G_col.card : ℝ) * (C : ℝ) ^ r_e := by
        rw [Nat.cast_sum]
        calc
          ∑ ω₁ ∈ G_col,
              ((Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
                AllFullCollections (runProtocol P (ω₁, seq))).card : ℝ)
              ≤ ∑ _ω₁ ∈ G_col, (C : ℝ) ^ r_e := by
                refine Finset.sum_le_sum fun ω₁ _ ↦ ?_
                have hle : (Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
                    AllFullCollections (runProtocol P (ω₁, seq))).card ≤ C ^ r_e := by
                  calc
                    _ ≤ (Finset.univ : Finset (Fin r_e → DistinctCollectorPair m)).card :=
                      Finset.card_le_univ _
                    _ = C ^ r_e := by simp [C, Fintype.card_fin]
                have hler : ((Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
                    AllFullCollections (runProtocol P (ω₁, seq))).card : ℝ) ≤
                    ((C ^ r_e : ℕ) : ℝ) := by exact_mod_cast hle
                simpa [Nat.cast_pow] using hler
          _ = (G_col.card : ℝ) * (C : ℝ) ^ r_e := by simp
      have hB_sum :
          ((∑ ω₁ ∈ B_col, (Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
              AllFullCollections (runProtocol P (ω₁, seq))).card : ℕ) : ℝ) ≤
            (B_col.card : ℝ) * ((ε / 2) * (C : ℝ) ^ r_e) := by
        rw [Nat.cast_sum]
        calc
          ∑ ω₁ ∈ B_col,
              ((Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
                AllFullCollections (runProtocol P (ω₁, seq))).card : ℝ)
              ≤ ∑ _ω₁ ∈ B_col, (ε / 2) * (C : ℝ) ^ r_e := Finset.sum_le_sum hB_fiber
          _ = (B_col.card : ℝ) * ((ε / 2) * (C : ℝ) ^ r_e) := by simp
      linarith
    have hset_win :
        {ω : ProtocolOutcome m n r_c r_e | AllFullCollections (runProtocol P ω)} =
          (E_win : Set _) := by
      ext ω; simp [E_win]
    rw [hset_win, protocolMeasure_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
      Finset.coe_univ, Finset.uniformOn_univ_real_finset, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_fin]
    push_cast
    have hden_all : (0 : ℝ) < ((n : ℝ) ^ r_c) ^ m * (C : ℝ) ^ r_e := by
      dsimp only [C]; positivity
    have hden_C : (0 : ℝ) < (C : ℝ) ^ r_e := by
      dsimp only [C]; positivity
    have hden_n : (0 : ℝ) < ((n : ℝ) ^ r_c) ^ m := by positivity
    have hB_div : (B_col.card : ℝ) / ((n : ℝ) ^ r_c) ^ m ≤ 1 := by
      rw [div_le_one hden_n]
      exact hB_le_univ
    have hprod_le : ((B_col.card : ℝ) / ((n : ℝ) ^ r_c) ^ m) * (ε / 2) ≤ 1 * (ε / 2) :=
      mul_le_mul_of_nonneg_right hB_div (by positivity)
    calc
      (E_win.card : ℝ) / (((n : ℝ) ^ r_c) ^ m * (C : ℝ) ^ r_e)
          ≤ ((G_col.card : ℝ) * (C : ℝ) ^ r_e +
              (B_col.card : ℝ) * ((ε / 2) * (C : ℝ) ^ r_e)) /
              (((n : ℝ) ^ r_c) ^ m * (C : ℝ) ^ r_e) :=
            div_le_div_of_nonneg_right hE_win_le hden_all.le
      _ = ((G_col.card : ℝ) / ((n : ℝ) ^ r_c) ^ m) +
            ((B_col.card : ℝ) / ((n : ℝ) ^ r_c) ^ m) * (ε / 2) := by
            dsimp only [C] at hden_C ⊢
            rw [add_div, mul_div_mul_right _ _ hden_C.ne',
              ← mul_assoc (B_col.card : ℝ), mul_div_mul_right _ _ hden_C.ne',
              div_mul_eq_mul_div, mul_div_assoc]
      _ < ε / 2 + 1 * (ε / 2) := by linarith
      _ = ε := by ring

/-- **Theorem `thm:mainlb` (lines 291–297)**: combining `main_lower_bound_log_n` (`lem:mainlb1`)
and `main_lower_bound_log_m` (`lem:mainlb2`), if `r_c ≤ (1 / 4) n ln n`, then
`r_e = Ω(m log(mn))` exchanging rounds are necessary to succeed with probability at least
`1 - 1 / n`. -/
theorem main_lower_bound :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ 2 ≤ N₀ ∧ ∀ (m n r_c r_e : ℕ) [NeZero m] [NeZero n],
      N₀ ≤ n → (r_c : ℝ) ≤ (1 / 4) * (n : ℝ) * Real.log n →
      (r_e : ℝ) ≤ c * (m : ℝ) * Real.log ((m : ℝ) * (n : ℝ)) →
      ∀ P : ExchangeProtocol m n r_e,
        (protocolMeasure m n r_c r_e).real
          {ω : ProtocolOutcome m n r_c r_e | AllFullCollections (runProtocol P ω)} <
          1 - 1 / (n : ℝ) := by
  obtain ⟨c₁, N₁, hc₁, hN₁, hlb1⟩ := main_lower_bound_log_n
  obtain ⟨c₂, d₂, N₂, hc₂, hd₂, hN₂, hlb2⟩ := main_lower_bound_log_m (1 / 2) (by norm_num)
  let c : ℝ := min c₁ c₂ / 2
  let N₀ : ℕ := max N₁ (max N₂ (max (Nat.ceil (Real.exp ((4 / 3) * d₂)) + 2) 3))
  refine ⟨c, N₀, by positivity, by omega, fun m n r_c r_e _ _ hn hrc hre P ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_of_lt (NeZero.pos m)
  have hn_exp : Nat.ceil (Real.exp ((4 / 3) * d₂)) + 2 ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hn3 : 3 ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hlogm0 : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hlog_mn : Real.log ((m : ℝ) * (n : ℝ)) = Real.log m + Real.log n :=
    Real.log_mul hm_pos.ne' hn_pos.ne'
  rw [hlog_mn] at hre
  by_cases hmn : Real.log m ≤ Real.log n
  · have hc_le : c ≤ c₁ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hre₁ : (r_e : ℝ) ≤ c₁ * (m : ℝ) * Real.log n := by
      calc
        (r_e : ℝ) ≤ c * (m : ℝ) * (Real.log m + Real.log n) := hre
        _ ≤ (c₁ / 2) * (m : ℝ) * (Real.log n + Real.log n) := by
          have h1 : c * (m : ℝ) ≤ (c₁ / 2) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right hc_le hm_pos.le
          have h2 : Real.log m + Real.log n ≤ Real.log n + Real.log n := by linarith
          exact mul_le_mul h1 h2 (by linarith) (by positivity)
        _ = c₁ * (m : ℝ) * Real.log n := by ring
    exact hlb1 m n r_c r_e (le_trans (le_max_left _ _) hn) hrc hre₁ P
  · push Not at hmn
    have hc_le : c ≤ c₂ / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    have hre₂ : (r_e : ℝ) ≤ c₂ * (m : ℝ) * Real.log m := by
      calc
        (r_e : ℝ) ≤ c * (m : ℝ) * (Real.log m + Real.log n) := hre
        _ ≤ (c₂ / 2) * (m : ℝ) * (Real.log m + Real.log m) := by
          have h1 : c * (m : ℝ) ≤ (c₂ / 2) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right hc_le hm_pos.le
          have h2 : Real.log m + Real.log n ≤ Real.log m + Real.log m := by linarith
          exact mul_le_mul h1 h2 (by linarith) (by positivity)
        _ = c₂ * (m : ℝ) * Real.log m := by ring
    have hlogn_d₂ : d₂ ≤ (3 / 4) * Real.log n := by
      have hn_gt : Real.exp ((4 / 3) * d₂) < n := by
        have : (Nat.ceil (Real.exp ((4 / 3) * d₂)) : ℝ) + 2 ≤ n := by exact_mod_cast hn_exp
        linarith [Nat.le_ceil (Real.exp ((4 / 3) * d₂))]
      have hle := (Real.le_log_iff_exp_le hn_pos).mpr hn_gt.le
      linarith
    have hrc₂ : (r_c : ℝ) ≤ (n : ℝ) * Real.log n - d₂ * (n : ℝ) := by
      have hmul : d₂ * (n : ℝ) ≤ ((3 / 4) * Real.log n) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hlogn_d₂ hn_pos.le
      linarith
    have hlt_half := hlb2 m n r_c r_e
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)) hrc₂ hre₂ P
    have hhalf_lt : (1 / 2 : ℝ) < 1 - 1 / (n : ℝ) := by
      have : 1 / (n : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hn3r
      linarith
    exact lt_trans hlt_half hhalf_lt

/-- **Conjecture (Section 4, lines 301–303)**: if the collection phase uses
`r_c = O(n + (n ln n) / m)` rounds, then `r_e = Ω(m log(mn))` exchanging rounds are necessary
to complete all `m` collections with any positive constant probability `ε > 0` (for sufficiently
large `m` and `n` in the `m ≥ ln n` regime where `r_c = O(n)` and collectors miss `Θ(n)` coupons
after collection, with `m ≥ M₀ ≥ 2` ensuring `protocolMeasure` is non-degenerate). -/
@[expose] def OptimalCollectionExchangeLowerBoundConjecture : Prop :=
  ∀ (C_c ε : ℝ), 0 < C_c → 0 < ε →
    ∃ (c : ℝ) (M₀ N₀ : ℕ), 0 < c ∧ 2 ≤ M₀ ∧ 2 ≤ N₀ ∧
      ∀ (m n r_c r_e : ℕ) [NeZero m] [NeZero n],
        M₀ ≤ m → N₀ ≤ n → Real.log n ≤ (m : ℝ) →
        (r_c : ℝ) ≤ C_c * ((n : ℝ) + (n : ℝ) * Real.log n / m) →
        (r_e : ℝ) ≤ c * (m : ℝ) * Real.log ((m : ℝ) * (n : ℝ)) →
        ∀ P : ExchangeProtocol m n r_e,
          (protocolMeasure m n r_c r_e).real
            {ω : ProtocolOutcome m n r_c r_e | AllFullCollections (runProtocol P ω)} < ε

end Papers.arxiv_2112_05830
