module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svenja Huntemann, Lexi A. Nash, "The
   Polynomial Profile of Distance Games on Paths and Cycles", arXiv:2111.09349,
   https://arxiv.org/abs/2111.09349. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09349.GraphDist

/-!
# Section 2 Examples and Distance Games on Bipartite Graphs

Formalization of the Section 2 illustrative examples (`Cis` on $P_4$, auxiliary boards and
polynomial profiles for `Col` and `Snort` on $C_4$) and Section 4.3 results (`Col`, `Snort`, and
`Cis` on stars $K_{1,n}$ and complete bipartite graphs $K_{m,n}$, equality of `Col` and `Snort`
univariate profiles on bipartite graphs, and the unconditional proof of the complete bipartite
recurrence) from *The Polynomial Profile of Distance Games on Paths and Cycles* (Svenja Huntemann
and Lexi A. Nash, `arXiv:2111.09349v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2111_09349

/-! ### 1. Auxiliary Board Characterizations and Complete Bipartite Profiles -/

section BipartiteProfiles

/-- General adjacency characterization for the auxiliary board of `Col`. -/
theorem auxiliaryBoard_col_adj_iff {V : Type*} (B : SimpleGraph V) (x y : V × Player) :
    (auxiliaryBoard colGame B).Adj x y ↔
      (B.Adj x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ x.2 ≠ y.2) := by
  rw [auxiliaryBoard_adj]
  simp only [colGame_sameDist, colGame_oppDist, Set.mem_singleton_iff, Set.mem_empty_iff_false,
    false_and, exists_false, and_false, or_false, exists_eq_left, Nat.cast_one,
    SimpleGraph.edist_eq_one_iff_adj]
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨_, h, hadj⟩)
    · exact Or.inr h
    · exact Or.inl ⟨hadj, h⟩
  · rintro (⟨hadj, h⟩ | h)
    · exact Or.inr ⟨hadj.ne, h, hadj⟩
    · exact Or.inl h

/-- General adjacency characterization for the auxiliary board of `Snort`. -/
theorem auxiliaryBoard_snort_adj_iff {V : Type*} (B : SimpleGraph V) (x y : V × Player) :
    (auxiliaryBoard snortGame B).Adj x y ↔
      (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (B.Adj x.1 y.1 ∧ x.2 ≠ y.2) := by
  rw [auxiliaryBoard_adj]
  simp only [snortGame_sameDist, snortGame_oppDist, Set.mem_empty_iff_false, false_and,
    exists_false, and_false, false_or, Set.mem_singleton_iff, exists_eq_left, Nat.cast_one,
    SimpleGraph.edist_eq_one_iff_adj]
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨_, h, hadj⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hadj, h⟩
  · rintro (h | ⟨hadj, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hadj.ne, h, hadj⟩

private lemma coloringWeight_sum_elim {V W : Type*} [Fintype V] [Fintype W]
    (fL : V → Option Player) (fR : W → Option Player) :
    coloringWeight (Sum.elim fL fR) = coloringWeight fL * coloringWeight fR := by
  simp only [coloringWeight_def, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]

private lemma sum_coloringWeight_pi {V : Type*} [Fintype V] [DecidableEq V]
    (P : Option Player → Prop) [DecidablePred P] :
    ∑ f ∈ Finset.univ.filter (fun f : V → Option Player ↦ ∀ v : V, P (f v)),
        coloringWeight f =
      (∑ o ∈ Finset.univ.filter P, colorWeight o) ^ Fintype.card V := by
  have hpi :
      Finset.univ.filter (fun f : V → Option Player ↦ ∀ v : V, P (f v)) =
        Fintype.piFinset (fun _ : V ↦ Finset.univ.filter P) := by
    ext f
    simp [Fintype.mem_piFinset]
  rw [hpi]
  simp_rw [coloringWeight_def]
  symm
  calc
    (∑ o ∈ Finset.univ.filter P, colorWeight o) ^ Fintype.card V
        = ∏ _v : V, ∑ o ∈ Finset.univ.filter P, colorWeight o := (Finset.prod_const _).symm
    _ = ∑ f ∈ Fintype.piFinset (fun _ : V ↦ Finset.univ.filter P),
          ∏ v : V, colorWeight (f v) :=
        Finset.prod_univ_sum (fun _ : V ↦ Finset.univ.filter P) (fun _ o ↦ colorWeight o)

private lemma sum_coloringWeight_univ (V : Type*) [Fintype V] [DecidableEq V] :
    ∑ f : V → Option Player, coloringWeight f = (1 + varX + varY) ^ Fintype.card V := by
  have h := sum_coloringWeight_pi (V := V) (fun _ ↦ True)
  simp only [implies_true, Finset.filter_true] at h
  simp only [Option.sum_player, colorWeight_none, colorWeight_left, colorWeight_right] at h
  exact h

private lemma sum_coloringWeight_noRight (V : Type*) [Fintype V] [DecidableEq V] :
    ∑ f ∈ Finset.univ.filter (fun f : V → Option Player ↦ ∀ v : V, f v ≠ some .right),
        coloringWeight f =
      (1 + varX) ^ Fintype.card V := by
  have h := sum_coloringWeight_pi (V := V) (· ≠ some .right)
  have hf : Finset.univ.filter (fun o : Option Player ↦ o ≠ some .right) = {none, some .left} := by
    decide
  rw [hf, Finset.sum_pair (by decide), colorWeight_none, colorWeight_left] at h
  exact h

private lemma sum_coloringWeight_noLeft (V : Type*) [Fintype V] [DecidableEq V] :
    ∑ f ∈ Finset.univ.filter (fun f : V → Option Player ↦ ∀ v : V, f v ≠ some .left),
        coloringWeight f =
      (1 + varY) ^ Fintype.card V := by
  have h := sum_coloringWeight_pi (V := V) (· ≠ some .left)
  have hf : Finset.univ.filter (fun o : Option Player ↦ o ≠ some .left) = {none, some .right} := by
    decide
  rw [hf, Finset.sum_pair (by decide), colorWeight_none, colorWeight_right] at h
  exact h

private lemma sum_coloringWeight_allNone (V : Type*) [Fintype V] [DecidableEq V] :
    ∑ f ∈ Finset.univ.filter (fun f : V → Option Player ↦ ∀ v : V, f v = none),
        coloringWeight f = 1 := by
  have h := sum_coloringWeight_pi (V := V) (· = none)
  have hf : Finset.univ.filter (fun o : Option Player ↦ o = none) = {none} := by decide
  rw [hf, Finset.sum_singleton, colorWeight_none, one_pow] at h
  exact h

private lemma sum_ite_eq_sum_univ {α R : Type*} [Fintype α] [AddCommMonoid R]
    (p : α → Prop) [DecidablePred p] (hp : ∀ a, p a) (w : α → R) :
    (∑ a : α, if p a then w a else 0) = ∑ a : α, w a :=
  Finset.sum_congr rfl fun a _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hp a) h

private lemma sum_ite_eq_sum_filter {α R : Type*} [Fintype α] [AddCommMonoid R]
    (p q : α → Prop) [DecidablePred p] [DecidablePred q] (hpq : ∀ a, p a ↔ q a) (w : α → R) :
    (∑ a : α, if p a then w a else 0) = ∑ a ∈ Finset.univ.filter q, w a := by
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun a _ ↦ if_congr (hpq a) rfl rfl

private lemma polynomialProfile_completeBipartite_split {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] (G : DistanceGame)
    [∀ fL fR, Decidable (IsLegalColoring G (completeBipartiteGraph V W) (Sum.elim fL fR))] :
    polynomialProfile G (completeBipartiteGraph V W) =
      ∑ fL : V → Option Player, coloringWeight fL *
        ∑ fR : W → Option Player,
          if IsLegalColoring G (completeBipartiteGraph V W) (Sum.elim fL fR)
          then coloringWeight fR else 0 := by
  classical
  have hfilt :
      legalColorings G (completeBipartiteGraph V W) =
        Finset.univ.filter (fun f : V ⊕ W → Option Player ↦
          IsLegalColoring G (completeBipartiteGraph V W) f) := by
    ext f; simp
  rw [polynomialProfile_eq_sum_coloringWeight, hfilt, Finset.sum_filter]
  have hsum :
      (∑ f : V ⊕ W → Option Player,
          if IsLegalColoring G (completeBipartiteGraph V W) f then coloringWeight f else 0) =
        ∑ p : (V → Option Player) × (W → Option Player),
          if IsLegalColoring G (completeBipartiteGraph V W) (Sum.elim p.1 p.2)
          then coloringWeight (Sum.elim p.1 p.2) else 0 :=
    Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow V W (Option Player)) _ _ fun f ↦ by
      simp [Equiv.sumArrowEquivProdArrow]
  rw [hsum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun fL _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun fR _ ↦ ?_
  split_ifs with h
  · rw [coloringWeight_sum_elim]
  · simp

private lemma sum_outer_bipartite_template {V : Type*} [Fintype V] [DecidableEq V]
    (wA wL wR : MvPolynomial Player ℤ) (g : (V → Option Player) → MvPolynomial Player ℤ)
    (hg : ∀ fL : V → Option Player,
      g fL =
        1 + (if ∀ v : V, fL v ≠ some .right then wL - 1 else 0) +
          (if ∀ v : V, fL v ≠ some .left then wR - 1 else 0) +
          (if ∀ v : V, fL v = none then wA - wL - wR + 1 else 0)) :
    (∑ fL : V → Option Player, coloringWeight fL * g fL) =
      wA + ((1 + varX) ^ Fintype.card V - 1) * wL +
        ((1 + varY) ^ Fintype.card V - 1) * wR +
        ((1 + varX + varY) ^ Fintype.card V - (1 + varX) ^ Fintype.card V -
          (1 + varY) ^ Fintype.card V + 1) := by
  classical
  simp_rw [hg, mul_add, Finset.sum_add_distrib]
  have h1 : (∑ fL : V → Option Player, coloringWeight fL * 1) =
      (1 + varX + varY) ^ Fintype.card V := by
    simp only [mul_one, sum_coloringWeight_univ]
  have h2 :
      (∑ fL : V → Option Player,
          coloringWeight fL * (if ∀ v : V, fL v ≠ some .right then wL - 1 else 0)) =
        (1 + varX) ^ Fintype.card V * (wL - 1) := by
    have hsplit : ∀ fL : V → Option Player,
        coloringWeight fL * (if ∀ v : V, fL v ≠ some .right then wL - 1 else 0) =
          if ∀ v : V, fL v ≠ some .right then coloringWeight fL * (wL - 1) else 0 := fun fL ↦ by
      split_ifs <;> simp
    simp_rw [hsplit, ← Finset.sum_filter, ← Finset.sum_mul, sum_coloringWeight_noRight]
  have h3 :
      (∑ fL : V → Option Player,
          coloringWeight fL * (if ∀ v : V, fL v ≠ some .left then wR - 1 else 0)) =
        (1 + varY) ^ Fintype.card V * (wR - 1) := by
    have hsplit : ∀ fL : V → Option Player,
        coloringWeight fL * (if ∀ v : V, fL v ≠ some .left then wR - 1 else 0) =
          if ∀ v : V, fL v ≠ some .left then coloringWeight fL * (wR - 1) else 0 := fun fL ↦ by
      split_ifs <;> simp
    simp_rw [hsplit, ← Finset.sum_filter, ← Finset.sum_mul, sum_coloringWeight_noLeft]
  have h4 :
      (∑ fL : V → Option Player,
          coloringWeight fL * (if ∀ v : V, fL v = none then wA - wL - wR + 1 else 0)) =
        wA - wL - wR + 1 := by
    have hsplit : ∀ fL : V → Option Player,
        coloringWeight fL * (if ∀ v : V, fL v = none then wA - wL - wR + 1 else 0) =
          if ∀ v : V, fL v = none then coloringWeight fL * (wA - wL - wR + 1) else 0 := fun fL ↦ by
      split_ifs <;> simp
    simp_rw [hsplit, ← Finset.sum_filter, ← Finset.sum_mul, sum_coloringWeight_allNone, one_mul]
  rw [h1, h2, h3, h4]
  ring

private lemma option_player_cases_forall {V : Type*} (fL : V → Option Player) :
    (∀ v : V, fL v = none) ∨
      ((∃ v : V, fL v = some .left) ∧ ∀ v : V, fL v ≠ some .right) ∨
      ((∃ v : V, fL v = some .right) ∧ ∀ v : V, fL v ≠ some .left) ∨
      ((∃ v : V, fL v = some .left) ∧ (∃ v : V, fL v = some .right)) := by
  by_cases hL : ∃ v : V, fL v = some .left <;> by_cases hR : ∃ v : V, fL v = some .right
  · exact Or.inr (Or.inr (Or.inr ⟨hL, hR⟩))
  · push Not at hR
    exact Or.inr (Or.inl ⟨hL, hR⟩)
  · push Not at hL
    exact Or.inr (Or.inr (Or.inl ⟨hR, hL⟩))
  · push Not at hL hR
    refine Or.inl fun v ↦ ?_
    cases hv : fL v with
    | none => rfl
    | some p => cases p <;> [exact absurd hv (hL v); exact absurd hv (hR v)]

/-- Bivariate polynomial profile of `Snort` on the complete bipartite graph $K_{|V|, |W|}$. -/
theorem snort_completeBipartite_profile (V W : Type*) [Fintype V] [Fintype W] :
    polynomialProfile snortGame (completeBipartiteGraph V W) =
      (1 + varX + varY) ^ Fintype.card W +
        ((1 + varX) ^ Fintype.card V - 1) * (1 + varX) ^ Fintype.card W +
        ((1 + varY) ^ Fintype.card V - 1) * (1 + varY) ^ Fintype.card W +
        ((1 + varX + varY) ^ Fintype.card V - (1 + varX) ^ Fintype.card V -
          (1 + varY) ^ Fintype.card V + 1) := by
  classical
  rw [polynomialProfile_completeBipartite_split]
  refine sum_outer_bipartite_template ((1 + varX + varY) ^ Fintype.card W)
    ((1 + varX) ^ Fintype.card W) ((1 + varY) ^ Fintype.card W) _ fun fL ↦ ?_
  have hiff (fR : W → Option Player) :
      IsLegalColoring snortGame (completeBipartiteGraph V W) (Sum.elim fL fR) ↔
        ∀ (v : V) (w : W) (p q : Player), fL v = some p → fR w = some q → p = q := by
    simpa [Sum.elim_inl, Sum.elim_inr] using
      isLegalColoring_snort_completeBipartite_iff V W (Sum.elim fL fR)
  rcases option_player_cases_forall fL with hall | ⟨⟨vL, hvL⟩, hnoR⟩ | ⟨⟨vR, hvR⟩, hnoL⟩ |
      ⟨⟨vL, hvL⟩, ⟨vR, hvR⟩⟩
  · have h1 : ∀ fR : W → Option Player,
        IsLegalColoring snortGame (completeBipartiteGraph V W) (Sum.elim fL fR) := fun fR ↦
      (hiff fR).mpr fun v _ _ _ hp _ ↦ by rw [hall v] at hp; simp at hp
    have hnoR' : ∀ v : V, fL v ≠ some .right := fun v h ↦ by rw [hall v] at h; simp at h
    have hnoL' : ∀ v : V, fL v ≠ some .left := fun v h ↦ by rw [hall v] at h; simp at h
    have hsum :
        (∑ fR : W → Option Player,
            if IsLegalColoring snortGame (completeBipartiteGraph V W) (Sum.elim fL fR)
            then coloringWeight fR else 0) = (1 + varX + varY) ^ Fintype.card W := by
      rw [sum_ite_eq_sum_univ _ h1, sum_coloringWeight_univ]
    rw [hsum, ite_eq_left_iff.mpr (absurd hnoR'), ite_eq_left_iff.mpr (absurd hnoL'),
      ite_eq_left_iff.mpr (absurd hall)]
    ring
  · have heq : ∀ fR : W → Option Player,
        IsLegalColoring snortGame (completeBipartiteGraph V W) (Sum.elim fL fR) ↔
          ∀ w : W, fR w ≠ some .right := fun fR ↦ by
      rw [hiff]
      refine ⟨fun h w hw ↦ absurd (h vL w .left .right hvL hw) (by decide),
        fun h v w p q hp hq ↦ ?_⟩
      have hp' : p = .left := by cases p <;> simp_all [hnoR v]
      have hq' : q = .left := by cases q <;> simp_all [h w]
      rw [hp', hq']
    have hnall : ¬ ∀ v : V, fL v = none := fun h ↦ by rw [h vL] at hvL; simp at hvL
    have hnnoL : ¬ ∀ v : V, fL v ≠ some .left := fun h ↦ h vL hvL
    have hsum :
        (∑ fR : W → Option Player,
            if IsLegalColoring snortGame (completeBipartiteGraph V W) (Sum.elim fL fR)
            then coloringWeight fR else 0) = (1 + varX) ^ Fintype.card W := by
      rw [sum_ite_eq_sum_filter _ _ heq, sum_coloringWeight_noRight]
    rw [hsum, ite_eq_left_iff.mpr (absurd hnoR), ite_eq_right_iff.mpr fun h ↦ absurd h hnnoL,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnall]
    ring
  · have heq : ∀ fR : W → Option Player,
        IsLegalColoring snortGame (completeBipartiteGraph V W) (Sum.elim fL fR) ↔
          ∀ w : W, fR w ≠ some .left := fun fR ↦ by
      rw [hiff]
      refine ⟨fun h w hw ↦ absurd (h vR w .right .left hvR hw) (by decide),
        fun h v w p q hp hq ↦ ?_⟩
      have hp' : p = .right := by cases p <;> simp_all [hnoL v]
      have hq' : q = .right := by cases q <;> simp_all [h w]
      rw [hp', hq']
    have hnall : ¬ ∀ v : V, fL v = none := fun h ↦ by rw [h vR] at hvR; simp at hvR
    have hnnoR : ¬ ∀ v : V, fL v ≠ some .right := fun h ↦ h vR hvR
    have hsum :
        (∑ fR : W → Option Player,
            if IsLegalColoring snortGame (completeBipartiteGraph V W) (Sum.elim fL fR)
            then coloringWeight fR else 0) = (1 + varY) ^ Fintype.card W := by
      rw [sum_ite_eq_sum_filter _ _ heq, sum_coloringWeight_noLeft]
    rw [hsum, ite_eq_right_iff.mpr fun h ↦ absurd h hnnoR, ite_eq_left_iff.mpr (absurd hnoL),
      ite_eq_right_iff.mpr fun h ↦ absurd h hnall]
    ring
  · have heq : ∀ fR : W → Option Player,
        IsLegalColoring snortGame (completeBipartiteGraph V W) (Sum.elim fL fR) ↔
          ∀ w : W, fR w = none := fun fR ↦ by
      rw [hiff]
      refine ⟨fun h w ↦ ?_, fun h v w p q _ hq ↦ by rw [h w] at hq; simp at hq⟩
      cases hw : fR w with
      | none => rfl
      | some q =>
        cases q
        · exact absurd (h vR w .right .left hvR hw) (by decide)
        · exact absurd (h vL w .left .right hvL hw) (by decide)
    have hnall : ¬ ∀ v : V, fL v = none := fun h ↦ by rw [h vL] at hvL; simp at hvL
    have hnnoR : ¬ ∀ v : V, fL v ≠ some .right := fun h ↦ h vR hvR
    have hnnoL : ¬ ∀ v : V, fL v ≠ some .left := fun h ↦ h vL hvL
    have hsum :
        (∑ fR : W → Option Player,
            if IsLegalColoring snortGame (completeBipartiteGraph V W) (Sum.elim fL fR)
            then coloringWeight fR else 0) = 1 := by
      rw [sum_ite_eq_sum_filter _ _ heq, sum_coloringWeight_allNone]
    rw [hsum, ite_eq_right_iff.mpr fun h ↦ absurd h hnnoR,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnnoL, ite_eq_right_iff.mpr fun h ↦ absurd h hnall]
    ring

/-- Bivariate polynomial profile of `Col` on the complete bipartite graph $K_{|V|, |W|}$. -/
theorem col_completeBipartite_profile (V W : Type*) [Fintype V] [Fintype W] :
    polynomialProfile colGame (completeBipartiteGraph V W) =
      (1 + varX + varY) ^ Fintype.card W +
        ((1 + varX) ^ Fintype.card V - 1) * (1 + varY) ^ Fintype.card W +
        ((1 + varY) ^ Fintype.card V - 1) * (1 + varX) ^ Fintype.card W +
        ((1 + varX + varY) ^ Fintype.card V - (1 + varX) ^ Fintype.card V -
          (1 + varY) ^ Fintype.card V + 1) := by
  classical
  rw [polynomialProfile_completeBipartite_split]
  refine sum_outer_bipartite_template ((1 + varX + varY) ^ Fintype.card W)
    ((1 + varY) ^ Fintype.card W) ((1 + varX) ^ Fintype.card W) _ fun fL ↦ ?_
  have hiff (fR : W → Option Player) :
      IsLegalColoring colGame (completeBipartiteGraph V W) (Sum.elim fL fR) ↔
        ∀ (v : V) (w : W) (p q : Player), fL v = some p → fR w = some q → p ≠ q := by
    simpa [Sum.elim_inl, Sum.elim_inr] using
      isLegalColoring_col_completeBipartite_iff V W (Sum.elim fL fR)
  rcases option_player_cases_forall fL with hall | ⟨⟨vL, hvL⟩, hnoR⟩ | ⟨⟨vR, hvR⟩, hnoL⟩ |
      ⟨⟨vL, hvL⟩, ⟨vR, hvR⟩⟩
  · have h1 : ∀ fR : W → Option Player,
        IsLegalColoring colGame (completeBipartiteGraph V W) (Sum.elim fL fR) := fun fR ↦
      (hiff fR).mpr fun v _ _ _ hp _ ↦ by rw [hall v] at hp; simp at hp
    have hnoR' : ∀ v : V, fL v ≠ some .right := fun v h ↦ by rw [hall v] at h; simp at h
    have hnoL' : ∀ v : V, fL v ≠ some .left := fun v h ↦ by rw [hall v] at h; simp at h
    have hsum :
        (∑ fR : W → Option Player,
            if IsLegalColoring colGame (completeBipartiteGraph V W) (Sum.elim fL fR)
            then coloringWeight fR else 0) = (1 + varX + varY) ^ Fintype.card W := by
      rw [sum_ite_eq_sum_univ _ h1, sum_coloringWeight_univ]
    rw [hsum, ite_eq_left_iff.mpr (absurd hnoR'), ite_eq_left_iff.mpr (absurd hnoL'),
      ite_eq_left_iff.mpr (absurd hall)]
    ring
  · have heq : ∀ fR : W → Option Player,
        IsLegalColoring colGame (completeBipartiteGraph V W) (Sum.elim fL fR) ↔
          ∀ w : W, fR w ≠ some .left := fun fR ↦ by
      rw [hiff]
      refine ⟨fun h w hw ↦ absurd rfl (h vL w .left .left hvL hw),
        fun h v w p q hp hq ↦ ?_⟩
      have hp' : p = .left := by cases p <;> simp_all [hnoR v]
      have hq' : q = .right := by cases q <;> simp_all [h w]
      rw [hp', hq']; decide
    have hnall : ¬ ∀ v : V, fL v = none := fun h ↦ by rw [h vL] at hvL; simp at hvL
    have hnnoL : ¬ ∀ v : V, fL v ≠ some .left := fun h ↦ h vL hvL
    have hsum :
        (∑ fR : W → Option Player,
            if IsLegalColoring colGame (completeBipartiteGraph V W) (Sum.elim fL fR)
            then coloringWeight fR else 0) = (1 + varY) ^ Fintype.card W := by
      rw [sum_ite_eq_sum_filter _ _ heq, sum_coloringWeight_noLeft]
    rw [hsum, ite_eq_left_iff.mpr (absurd hnoR), ite_eq_right_iff.mpr fun h ↦ absurd h hnnoL,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnall]
    ring
  · have heq : ∀ fR : W → Option Player,
        IsLegalColoring colGame (completeBipartiteGraph V W) (Sum.elim fL fR) ↔
          ∀ w : W, fR w ≠ some .right := fun fR ↦ by
      rw [hiff]
      refine ⟨fun h w hw ↦ absurd rfl (h vR w .right .right hvR hw),
        fun h v w p q hp hq ↦ ?_⟩
      have hp' : p = .right := by cases p <;> simp_all [hnoL v]
      have hq' : q = .left := by cases q <;> simp_all [h w]
      rw [hp', hq']; decide
    have hnall : ¬ ∀ v : V, fL v = none := fun h ↦ by rw [h vR] at hvR; simp at hvR
    have hnnoR : ¬ ∀ v : V, fL v ≠ some .right := fun h ↦ h vR hvR
    have hsum :
        (∑ fR : W → Option Player,
            if IsLegalColoring colGame (completeBipartiteGraph V W) (Sum.elim fL fR)
            then coloringWeight fR else 0) = (1 + varX) ^ Fintype.card W := by
      rw [sum_ite_eq_sum_filter _ _ heq, sum_coloringWeight_noRight]
    rw [hsum, ite_eq_right_iff.mpr fun h ↦ absurd h hnnoR, ite_eq_left_iff.mpr (absurd hnoL),
      ite_eq_right_iff.mpr fun h ↦ absurd h hnall]
    ring
  · have heq : ∀ fR : W → Option Player,
        IsLegalColoring colGame (completeBipartiteGraph V W) (Sum.elim fL fR) ↔
          ∀ w : W, fR w = none := fun fR ↦ by
      rw [hiff]
      refine ⟨fun h w ↦ ?_, fun h v w p q _ hq ↦ by rw [h w] at hq; simp at hq⟩
      cases hw : fR w with
      | none => rfl
      | some q =>
        cases q
        · exact absurd rfl (h vL w .left .left hvL hw)
        · exact absurd rfl (h vR w .right .right hvR hw)
    have hnall : ¬ ∀ v : V, fL v = none := fun h ↦ by rw [h vL] at hvL; simp at hvL
    have hnnoR : ¬ ∀ v : V, fL v ≠ some .right := fun h ↦ h vR hvR
    have hnnoL : ¬ ∀ v : V, fL v ≠ some .left := fun h ↦ h vL hvL
    have hsum :
        (∑ fR : W → Option Player,
            if IsLegalColoring colGame (completeBipartiteGraph V W) (Sum.elim fL fR)
            then coloringWeight fR else 0) = 1 := by
      rw [sum_ite_eq_sum_filter _ _ heq, sum_coloringWeight_allNone]
    rw [hsum, ite_eq_right_iff.mpr fun h ↦ absurd h hnnoR,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnnoL, ite_eq_right_iff.mpr fun h ↦ absurd h hnall]
    ring

/-- Bivariate polynomial profile of `Cis` on the complete bipartite graph $K_{|V|, |W|}$. -/
theorem cis_completeBipartite_profile (V W : Type*) [Fintype V] [Fintype W] :
    polynomialProfile cisGame (completeBipartiteGraph V W) =
      (1 + varX + varY) ^ Fintype.card V + (1 + varX + varY) ^ Fintype.card W - 1 := by
  classical
  rw [polynomialProfile_completeBipartite_split]
  have hinner : ∀ fL : V → Option Player,
      (∑ fR : W → Option Player,
          if IsLegalColoring cisGame (completeBipartiteGraph V W) (Sum.elim fL fR)
          then coloringWeight fR else 0) =
        1 + if ∀ v : V, fL v = none then (1 + varX + varY) ^ Fintype.card W - 1 else 0 := by
    intro fL
    have hiff (fR : W → Option Player) :
        IsLegalColoring cisGame (completeBipartiteGraph V W) (Sum.elim fL fR) ↔
          ∀ (v : V) (w : W), fL v = none ∨ fR w = none := by
      simpa [Sum.elim_inl, Sum.elim_inr] using
        isLegalColoring_cis_completeBipartite_iff V W (Sum.elim fL fR)
    by_cases hall : ∀ v : V, fL v = none
    · have h1 : ∀ fR : W → Option Player,
          IsLegalColoring cisGame (completeBipartiteGraph V W) (Sum.elim fL fR) := fun fR ↦
        (hiff fR).mpr fun v _ ↦ Or.inl (hall v)
      have hsum :
          (∑ fR : W → Option Player,
              if IsLegalColoring cisGame (completeBipartiteGraph V W) (Sum.elim fL fR)
              then coloringWeight fR else 0) = (1 + varX + varY) ^ Fintype.card W := by
        rw [sum_ite_eq_sum_univ _ h1, sum_coloringWeight_univ]
      rw [hsum, ite_eq_left_iff.mpr (absurd hall)]
      ring
    · obtain ⟨v₀, hv₀⟩ : ∃ v : V, fL v ≠ none := by push Not at hall; exact hall
      have heq : ∀ fR : W → Option Player,
          IsLegalColoring cisGame (completeBipartiteGraph V W) (Sum.elim fL fR) ↔
            ∀ w : W, fR w = none := fun fR ↦ by
        rw [hiff]
        exact ⟨fun h w ↦ (h v₀ w).resolve_left hv₀, fun h _ w ↦ Or.inr (h w)⟩
      have hsum :
          (∑ fR : W → Option Player,
              if IsLegalColoring cisGame (completeBipartiteGraph V W) (Sum.elim fL fR)
              then coloringWeight fR else 0) = 1 := by
        rw [sum_ite_eq_sum_filter _ _ heq, sum_coloringWeight_allNone]
      rw [hsum, ite_eq_right_iff.mpr fun h ↦ absurd h hall, add_zero]
  simp_rw [hinner, mul_add, Finset.sum_add_distrib, mul_one, sum_coloringWeight_univ]
  have hsplit : ∀ fL : V → Option Player,
      coloringWeight fL *
          (if ∀ v : V, fL v = none then (1 + varX + varY) ^ Fintype.card W - 1 else 0) =
        if ∀ v : V, fL v = none
        then coloringWeight fL * ((1 + varX + varY) ^ Fintype.card W - 1) else 0 := fun fL ↦ by
    split_ifs <;> simp
  simp_rw [hsplit, ← Finset.sum_filter, ← Finset.sum_mul, sum_coloringWeight_allNone, one_mul]
  ring

end BipartiteProfiles

/-! ### 2. Illustrative Examples and Auxiliary Boards (`P_4` and `C_4`) -/

section Examples

private lemma isLegalPosition_cis_path_iff (n : ℕ) (L R : Finset (Fin n)) :
    IsLegalPosition cisGame (SimpleGraph.pathGraph n) L R ↔
      Disjoint L R ∧
        ∀ i j : Fin n, (i : ℕ) + 1 = (j : ℕ) →
          (i ∉ L ∧ i ∉ R) ∨ (j ∉ L ∧ j ∉ R) := by
  rw [isLegalPosition_iff]
  simp only [cisGame_sameDist, cisGame_oppDist, Set.mem_singleton_iff, forall_eq, Nat.cast_one]
  refine ⟨fun ⟨hd, hL, hR, hO⟩ ↦ ⟨hd, fun i j hij ↦ ?_⟩, fun ⟨hd, h⟩ ↦ ⟨hd, ?_, ?_, ?_⟩⟩
  · have hadj : (SimpleGraph.pathGraph n).edist i j = 1 :=
      SimpleGraph.edist_eq_one_iff_adj.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl hij))
    by_cases hiL : i ∈ L
    · by_cases hjL : j ∈ L
      · exact absurd hadj (hL i hiL j hjL (by omega))
      · by_cases hjR : j ∈ R
        · exact absurd hadj (hO i hiL j hjR)
        · exact Or.inr ⟨hjL, hjR⟩
    · by_cases hiR : i ∈ R
      · by_cases hjL : j ∈ L
        · exact absurd (SimpleGraph.edist_comm.trans hadj) (hO j hjL i hiR)
        · by_cases hjR : j ∈ R
          · exact absurd hadj (hR i hiR j hjR (by omega))
          · exact Or.inr ⟨hjL, hjR⟩
      · exact Or.inl ⟨hiL, hiR⟩
  · intro u hu v hv _ hed
    rcases SimpleGraph.pathGraph_adj.mp (SimpleGraph.edist_eq_one_iff_adj.mp hed) with h1 | h2
    · rcases h u v h1 with ⟨h', _⟩ | ⟨h', _⟩ <;> contradiction
    · rcases h v u h2 with ⟨h', _⟩ | ⟨h', _⟩ <;> contradiction
  · intro u hu v hv _ hed
    rcases SimpleGraph.pathGraph_adj.mp (SimpleGraph.edist_eq_one_iff_adj.mp hed) with h1 | h2
    · rcases h u v h1 with ⟨_, h'⟩ | ⟨_, h'⟩ <;> contradiction
    · rcases h v u h2 with ⟨_, h'⟩ | ⟨_, h'⟩ <;> contradiction
  · intro u hu v hv hed
    rcases SimpleGraph.pathGraph_adj.mp (SimpleGraph.edist_eq_one_iff_adj.mp hed) with h1 | h2
    · rcases h u v h1 with ⟨h', _⟩ | ⟨_, h'⟩ <;> contradiction
    · rcases h v u h2 with ⟨_, h'⟩ | ⟨h', _⟩ <;> contradiction

/-- Explicit characterization of the six legal `Cis` positions on $P_4$ with one Left piece and
one Right piece. -/
theorem cis_path4_one_one_positions (L R : Finset (Fin 4)) :
    (IsLegalPosition cisGame (SimpleGraph.pathGraph 4) L R ∧ L.card = 1 ∧ R.card = 1) ↔
      (L = {0} ∧ R = {2}) ∨ (L = {0} ∧ R = {3}) ∨ (L = {1} ∧ R = {3}) ∨
      (L = {2} ∧ R = {0}) ∨ (L = {3} ∧ R = {0}) ∨ (L = {3} ∧ R = {1}) := by
  refine ⟨fun ⟨hpos, hL, hR⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases Finset.card_eq_one.mp hL with ⟨a, rfl⟩
    rcases Finset.card_eq_one.mp hR with ⟨b, rfl⟩
    rcases (isLegalPosition_cis_path_iff 4 {a} {b}).mp hpos with ⟨hd, hadj⟩
    have hne : a ≠ b := Finset.disjoint_singleton.mp hd
    have h01 := hadj 0 1 rfl
    have h12 := hadj 1 2 rfl
    have h23 := hadj 2 3 rfl
    fin_cases a <;> fin_cases b <;> simp_all
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨(isLegalPosition_cis_path_iff 4 _ _).mpr (by decide), by decide, by decide⟩

/-- The count of legal `Cis` positions on $P_4$ with one Left piece and one Right piece is `6`. -/
theorem cis_path4_one_one_count :
    countPositions cisGame (SimpleGraph.pathGraph 4) 1 1 = 6 := by
  rw [countPositions_def]
  have hfilt :
      ((legalPositions cisGame (SimpleGraph.pathGraph 4)).filter
          fun p ↦ p.1.card = 1 ∧ p.2.card = 1) =
        {({0}, {2}), ({0}, {3}), ({1}, {3}), ({2}, {0}), ({3}, {0}), ({3}, {1})} := by
    ext ⟨L, R⟩
    simp only [Finset.mem_filter, mem_legalPositions, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    exact cis_path4_one_one_positions L R
  rw [hfilt]
  decide

private noncomputable def fin4OptionEquiv :
    (Fin 4 → Option Player) ≃ Option Player × Option Player × Option Player × Option Player where
  toFun f := (f 0, f 1, f 2, f 3)
  invFun x i := match i with | 0 => x.1 | 1 => x.2.1 | 2 => x.2.2.1 | 3 => x.2.2.2
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨a, b, c, d⟩; rfl

private lemma coloringWeight_fin4 (a b c d : Option Player) :
    coloringWeight (fin4OptionEquiv.symm (a, b, c, d)) =
      colorWeight a * colorWeight b * colorWeight c * colorWeight d := by
  dsimp [fin4OptionEquiv]
  simp only [coloringWeight_def, Fin.prod_univ_four]

/-- The bivariate polynomial profile of `Cis` on $P_4$. -/
theorem cis_path4_profile :
    polynomialProfile cisGame (SimpleGraph.pathGraph 4) =
      1 + 4 * varX + 4 * varY + 3 * varX ^ 2 + 6 * varX * varY + 3 * varY ^ 2 := by
  classical
  have hfilt :
      legalColorings cisGame (SimpleGraph.pathGraph 4) =
        Finset.univ.filter (fun f ↦ IsLegalColoring cisGame (SimpleGraph.pathGraph 4) f) := by
    ext; simp
  rw [polynomialProfile_eq_sum_coloringWeight, hfilt, Finset.sum_filter]
  have hsum :
      (∑ f : Fin 4 → Option Player,
          if IsLegalColoring cisGame (SimpleGraph.pathGraph 4) f then coloringWeight f else 0) =
        ∑ x : Option Player × Option Player × Option Player × Option Player,
          if IsLegalColoring cisGame (SimpleGraph.pathGraph 4) (fin4OptionEquiv.symm x)
          then colorWeight x.1 * colorWeight x.2.1 * colorWeight x.2.2.1 * colorWeight x.2.2.2
          else 0 :=
    Fintype.sum_equiv fin4OptionEquiv _ _ fun f ↦ by
      have heq : fin4OptionEquiv.symm (fin4OptionEquiv f) = f := fin4OptionEquiv.left_inv f
      have hcw := coloringWeight_fin4 (f 0) (f 1) (f 2) (f 3)
      change _ =
        if IsLegalColoring cisGame (SimpleGraph.pathGraph 4)
            (fin4OptionEquiv.symm (fin4OptionEquiv f))
        then colorWeight (f 0) * colorWeight (f 1) * colorWeight (f 2) * colorWeight (f 3)
        else 0
      rw [show fin4OptionEquiv.symm (f 0, f 1, f 2, f 3) = f from heq] at hcw
      rw [heq, hcw]
  have hleg (a b c d : Option Player) :
      IsLegalColoring cisGame (SimpleGraph.pathGraph 4) (fin4OptionEquiv.symm (a, b, c, d)) ↔
        (a = none ∨ b = none) ∧ (b = none ∨ c = none) ∧ (c = none ∨ d = none) := by
    rw [isLegalColoring_cis_path_iff]
    refine ⟨fun h ↦ ⟨h 0 1 rfl, h 1 2 rfl, h 2 3 rfl⟩, fun ⟨h01, h12, h23⟩ i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact h01
    · exact h12
    · exact h23
  rw [hsum]
  simp_rw [Fintype.sum_prod_type]
  have hsplit :
      ∀ (g : Option Player → MvPolynomial Player ℤ),
        (∑ a : Option Player, g a) = g none + g (some .left) + g (some .right) :=
    Option.sum_player
  simp_rw [hleg, hsplit, colorWeight_none, colorWeight_left, colorWeight_right]
  simp only [true_or, or_true, true_and, and_true, ↓reduceIte]
  simp only [reduceCtorEq, or_self, and_false, ↓reduceIte]
  ring

/-- The univariate polynomial profile of `Cis` on $P_4$. -/
theorem cis_path4_univariate :
    univariateProfile cisGame (SimpleGraph.pathGraph 4) =
      1 + 8 * Polynomial.X + 12 * Polynomial.X ^ 2 := by
  rw [univariateProfile_eq_map, cis_path4_profile]
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat, bivariateToUnivariate_varX,
    bivariateToUnivariate_varY]
  ring

/-- The total number of legal positions of `Cis` on $P_4$ is `21`. -/
theorem cis_path4_total :
    totalPositions cisGame (SimpleGraph.pathGraph 4) = 21 := by
  have h : (totalPositions cisGame (SimpleGraph.pathGraph 4) : ℤ) = 21 := by
    rw [totalPositions_eq_eval_one, cis_path4_univariate]
    norm_num
  exact Int.ofNat.inj h

private lemma card_inter_pair_le_one {α : Type*} [DecidableEq α] (U : Finset α) {a b : α}
    (h : ¬ (a ∈ U ∧ b ∈ U)) : (U ∩ {a, b}).card ≤ 1 := by
  by_cases ha : a ∈ U
  · have hb : b ∉ U := fun hb ↦ h ⟨ha, hb⟩
    have hsub : U ∩ {a, b} ⊆ {a} := by
      intro x hx
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx.2 with rfl | rfl <;> [rfl; exact absurd hx.1 hb]
    exact (Finset.card_le_card hsub).trans (by simp)
  · have hsub : U ∩ {a, b} ⊆ {b} := by
      intro x hx
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx.2 with rfl | rfl <;> [exact absurd hx.1 ha; rfl]
    exact (Finset.card_le_card hsub).trans (by simp)

private lemma cis_path4_card_le_two {L R : Finset (Fin 4)}
    (h : IsLegalPosition cisGame (SimpleGraph.pathGraph 4) L R) :
    L.card + R.card ≤ 2 := by
  have h' := (isLegalPosition_cis_path_iff 4 L R).mp h
  have hc1 : ((L ∪ R) ∩ {0, 1}).card ≤ 1 := card_inter_pair_le_one (L ∪ R) fun ⟨h0, h1⟩ ↦ by
    rcases h'.2 0 1 rfl with ⟨hL, hR⟩ | ⟨hL, hR⟩ <;> simp_all
  have hc2 : ((L ∪ R) ∩ {2, 3}).card ≤ 1 := card_inter_pair_le_one (L ∪ R) fun ⟨h2, h3⟩ ↦ by
    rcases h'.2 2 3 rfl with ⟨hL, hR⟩ | ⟨hL, hR⟩ <;> simp_all
  have huniv : L ∪ R ⊆ ((L ∪ R) ∩ {0, 1}) ∪ ((L ∪ R) ∩ {2, 3}) := by
    intro x hx; fin_cases x <;> simp_all
  calc
    L.card + R.card = (L ∪ R).card := (Finset.card_union_of_disjoint h'.1).symm
    _ ≤ (((L ∪ R) ∩ {0, 1}) ∪ ((L ∪ R) ∩ {2, 3})).card := Finset.card_le_card huniv
    _ ≤ ((L ∪ R) ∩ {0, 1}).card + ((L ∪ R) ∩ {2, 3}).card := Finset.card_union_le _ _
    _ ≤ 1 + 1 := add_le_add hc1 hc2

private lemma finset_fin4_indep_card_two {S : Finset (Fin 4)} (hc : S.card = 2)
    (h01 : ¬ (0 ∈ S ∧ 1 ∈ S)) (h12 : ¬ (1 ∈ S ∧ 2 ∈ S)) (h23 : ¬ (2 ∈ S ∧ 3 ∈ S)) :
    S = {0, 2} ∨ S = {0, 3} ∨ S = {1, 3} := by
  rcases Finset.card_eq_two.mp hc with ⟨a, b, hab, rfl⟩
  revert a b hab h01 h12 h23
  decide

private lemma alternatingLegalPositions_eq_filter {V : Type*} [Fintype V]
    (G : DistanceGame) (B : SimpleGraph V) :
    alternatingLegalPositions G B =
      (legalPositions G B).filter fun p ↦ Int.natAbs ((p.1.card : ℤ) - p.2.card) ≤ 1 := by
  ext p
  simp

/-- The alternating-play polynomial profile of `Cis` on $P_4$. -/
theorem cis_path4_alternating :
    alternatingProfile cisGame (SimpleGraph.pathGraph 4) =
      1 + 4 * varX + 4 * varY + 6 * varX * varY := by
  classical
  have hsplit :=
    Finset.sum_filter_add_sum_filter_not (legalPositions cisGame (SimpleGraph.pathGraph 4))
      (fun p : Finset (Fin 4) × Finset (Fin 4) ↦ Int.natAbs ((p.1.card : ℤ) - p.2.card) ≤ 1)
      (fun p ↦ varX ^ p.1.card * varY ^ p.2.card)
  rw [← alternatingLegalPositions_eq_filter, ← alternatingProfile_def,
    ← polynomialProfile_def] at hsplit
  have hnonAlt :
      (legalPositions cisGame (SimpleGraph.pathGraph 4)).filter
          (fun p ↦ ¬ Int.natAbs ((p.1.card : ℤ) - p.2.card) ≤ 1) =
        {({0, 2}, ∅), ({0, 3}, ∅), ({1, 3}, ∅), (∅, {0, 2}), (∅, {0, 3}), (∅, {1, 3})} := by
    ext ⟨L, R⟩
    simp only [Finset.mem_filter, mem_legalPositions, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    refine ⟨fun ⟨hpos, hdiff⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hle := cis_path4_card_le_two hpos
      have hpos' := (isLegalPosition_cis_path_iff 4 L R).mp hpos
      have hcases : (L.card = 2 ∧ R.card = 0) ∨ (L.card = 0 ∧ R.card = 2) := by omega
      rcases hcases with ⟨hL, hR⟩ | ⟨hL, hR⟩
      · rw [Finset.card_eq_zero] at hR; subst hR
        have hS := finset_fin4_indep_card_two hL
          (fun ⟨h0, h1⟩ ↦ by rcases hpos'.2 0 1 rfl with ⟨h, _⟩ | ⟨h, _⟩ <;> contradiction)
          (fun ⟨h1, h2⟩ ↦ by rcases hpos'.2 1 2 rfl with ⟨h, _⟩ | ⟨h, _⟩ <;> contradiction)
          (fun ⟨h2, h3⟩ ↦ by rcases hpos'.2 2 3 rfl with ⟨h, _⟩ | ⟨h, _⟩ <;> contradiction)
        rcases hS with rfl | rfl | rfl <;> simp
      · rw [Finset.card_eq_zero] at hL; subst hL
        have hS := finset_fin4_indep_card_two hR
          (fun ⟨h0, h1⟩ ↦ by rcases hpos'.2 0 1 rfl with ⟨_, h⟩ | ⟨_, h⟩ <;> contradiction)
          (fun ⟨h1, h2⟩ ↦ by rcases hpos'.2 1 2 rfl with ⟨_, h⟩ | ⟨_, h⟩ <;> contradiction)
          (fun ⟨h2, h3⟩ ↦ by rcases hpos'.2 2 3 rfl with ⟨_, h⟩ | ⟨_, h⟩ <;> contradiction)
        rcases hS with rfl | rfl | rfl <;> simp
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact ⟨(isLegalPosition_cis_path_iff 4 _ _).mpr (by decide), by decide⟩
  rw [hnonAlt] at hsplit
  have hsumNonAlt :
      ∑ p ∈ ({({0, 2}, (∅ : Finset (Fin 4))), ({0, 3}, ∅), ({1, 3}, ∅),
          (∅, {0, 2}), (∅, {0, 3}), (∅, {1, 3})} :
            Finset (Finset (Fin 4) × Finset (Fin 4))),
          varX ^ p.1.card * varY ^ p.2.card =
        3 * varX ^ 2 + 3 * varY ^ 2 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Finset.card_empty, pow_zero, mul_one, one_mul]
    rw [Finset.card_pair (by decide), Finset.card_pair (by decide),
      Finset.card_pair (by decide)]
    ring
  rw [hsumNonAlt, cis_path4_profile] at hsplit
  calc
    alternatingProfile cisGame (SimpleGraph.pathGraph 4)
        = (1 + 4 * varX + 4 * varY + 3 * varX ^ 2 + 6 * varX * varY + 3 * varY ^ 2) -
            (3 * varX ^ 2 + 3 * varY ^ 2) := eq_sub_of_add_eq hsplit
    _ = 1 + 4 * varX + 4 * varY + 6 * varX * varY := by ring

/-- Adjacency characterization of the auxiliary board $\Gamma_{\mathrm{Col}, C_4}$. -/
theorem auxiliaryBoard_col_cycle4_adj_iff (x y : Fin 4 × Player) :
    (auxiliaryBoard colGame (SimpleGraph.cycleGraph 4)).Adj x y ↔
      ((SimpleGraph.cycleGraph 4).Adj x.1 y.1 ∧ x.2 = y.2) ∨
        (x.1 = y.1 ∧ x.2 ≠ y.2) :=
  auxiliaryBoard_col_adj_iff (SimpleGraph.cycleGraph 4) x y

/-- Adjacency characterization of the auxiliary board $\Gamma_{\mathrm{Snort}, C_4}$. -/
theorem auxiliaryBoard_snort_cycle4_adj_iff (x y : Fin 4 × Player) :
    (auxiliaryBoard snortGame (SimpleGraph.cycleGraph 4)).Adj x y ↔
      (x.1 = y.1 ∧ x.2 ≠ y.2) ∨
        ((SimpleGraph.cycleGraph 4).Adj x.1 y.1 ∧ x.2 ≠ y.2) :=
  auxiliaryBoard_snort_adj_iff (SimpleGraph.cycleGraph 4) x y

private def cycleGraph4Fun : Fin 4 → Fin 2 ⊕ Fin 2
  | 0 => .inl 0
  | 1 => .inr 0
  | 2 => .inl 1
  | 3 => .inr 1

private def cycleGraph4Inv : Fin 2 ⊕ Fin 2 → Fin 4
  | .inl 0 => 0
  | .inr 0 => 1
  | .inl 1 => 2
  | .inr 1 => 3

private def cycleGraph4IsoCompleteBipartite22 :
    SimpleGraph.cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2) where
  toFun := cycleGraph4Fun
  invFun := cycleGraph4Inv
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := fun {a b} ↦ by
    fin_cases a <;> fin_cases b <;>
      simp only [Equiv.coe_fn_mk, completeBipartiteGraph_adj, SimpleGraph.cycleGraph_adj,
        cycleGraph4Fun] <;>
      decide

/-- The bivariate polynomial profile of `Col` on $C_4$. -/
theorem col_cycle4_profile :
    polynomialProfile colGame (SimpleGraph.cycleGraph 4) =
      1 + 4 * varX + 4 * varY + 2 * varX ^ 2 + 12 * varX * varY + 2 * varY ^ 2 +
        4 * varX ^ 2 * varY + 4 * varX * varY ^ 2 + 2 * varX ^ 2 * varY ^ 2 := by
  rw [Iso.polynomialProfile_eq cycleGraph4IsoCompleteBipartite22 colGame,
    col_completeBipartite_profile, Fintype.card_fin]
  ring

/-- The bivariate polynomial profile of `Snort` on $C_4$. -/
theorem snort_cycle4_profile :
    polynomialProfile snortGame (SimpleGraph.cycleGraph 4) =
      1 + 4 * varX + 4 * varY + 6 * varX ^ 2 + 4 * varX * varY + 6 * varY ^ 2 +
        4 * varX ^ 3 + 4 * varY ^ 3 + varX ^ 4 + varY ^ 4 := by
  rw [Iso.polynomialProfile_eq cycleGraph4IsoCompleteBipartite22 snortGame,
    snort_completeBipartite_profile, Fintype.card_fin]
  ring

end Examples

/-! ### 3. Stars, Bipartite `Col`/`Snort` Equality, and Complete Bipartite Graphs -/

section BipartiteSection

private def Player.opp : Player → Player
  | .left => .right
  | .right => .left

private lemma Player.opp_opp (p : Player) : p.opp.opp = p := by
  cases p <;> rfl

private lemma Player.opp_eq_iff_ne (p q : Player) : p.opp = q ↔ p ≠ q := by
  cases p <;> cases q <;> decide

private noncomputable def swapOn {V : Type*} (s : Set V) (f : V → Option Player) (v : V) :
    Option Player := by
  classical exact if v ∈ s then (f v).map Player.opp else f v

private lemma swapOn_swapOn {V : Type*} (s : Set V) (f : V → Option Player) :
    swapOn s (swapOn s f) = f := by
  classical
  funext v
  by_cases hv : v ∈ s
  · simp only [swapOn, hv, ↓reduceIte]
    cases f v with
    | none => rfl
    | some p => simp [Player.opp_opp]
  · simp [swapOn, hv]

private lemma swapOn_eq_none_iff {V : Type*} (s : Set V) (f : V → Option Player) (v : V) :
    swapOn s f v = none ↔ f v = none := by
  classical
  by_cases hv : v ∈ s
  · simp only [swapOn, hv, ↓reduceIte]; cases f v <;> simp
  · simp [swapOn, hv]

private lemma isLegalColoring_snort_swapOn_iff {V : Type*} {B : SimpleGraph V} {s t : Set V}
    (h : B.IsBipartiteWith s t) (f : V → Option Player) :
    IsLegalColoring snortGame B (swapOn s f) ↔ IsLegalColoring colGame B f := by
  classical
  rw [isLegalColoring_snort_iff, isLegalColoring_col_iff]
  refine ⟨fun hs u v hadj p q hu hv ↦ ?_, fun hc u v hadj p q hu hv ↦ ?_⟩
  · rcases h.mem_of_adj hadj with ⟨hus, hvt⟩ | ⟨hut, hvs⟩
    · have hvn : v ∉ s := Set.disjoint_right.mp h.disjoint hvt
      have hsu : swapOn s f u = some p.opp := by simp [swapOn, hus, hu]
      have hsv : swapOn s f v = some q := by simp [swapOn, hvn, hv]
      exact (Player.opp_eq_iff_ne p q).mp (hs u v hadj p.opp q hsu hsv)
    · have hun : u ∉ s := Set.disjoint_right.mp h.disjoint hut
      have hsu : swapOn s f u = some p := by simp [swapOn, hun, hu]
      have hsv : swapOn s f v = some q.opp := by simp [swapOn, hvs, hv]
      have hpeq := hs u v hadj p q.opp hsu hsv
      rw [hpeq]
      cases q <;> decide
  · rcases h.mem_of_adj hadj with ⟨hus, hvt⟩ | ⟨hut, hvs⟩
    · have hvn : v ∉ s := Set.disjoint_right.mp h.disjoint hvt
      simp only [swapOn, hus, hvn, ↓reduceIte] at hu hv
      cases hfu : f u with
      | none => simp [hfu] at hu
      | some pu =>
        rw [hfu] at hu
        simp only [Option.map_some, Option.some.injEq] at hu
        rw [← hu, Player.opp_eq_iff_ne]
        exact hc u v hadj pu q hfu hv
    · have hun : u ∉ s := Set.disjoint_right.mp h.disjoint hut
      simp only [swapOn, hun, hvs, ↓reduceIte] at hu hv
      cases hfv : f v with
      | none => simp [hfv] at hv
      | some qv =>
        rw [hfv] at hv
        simp only [Option.map_some, Option.some.injEq] at hv
        rw [← hv]
        exact ((Player.opp_eq_iff_ne qv p).mpr (hc u v hadj p qv hu hfv).symm).symm

/-- On any finite bipartite graph, `Col` and `Snort` have the same univariate polynomial
profile. -/
theorem col_eq_snort_univariate_of_isBipartite {V : Type*} [Fintype V] {B : SimpleGraph V}
    (hB : B.IsBipartite) :
    univariateProfile colGame B = univariateProfile snortGame B := by
  obtain ⟨s, t, hst⟩ := SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mp hB
  let e : {f // f ∈ legalColorings colGame B} ≃ {f // f ∈ legalColorings snortGame B} :=
    { toFun := fun f ↦ ⟨swapOn s f.1, by
        rw [mem_legalColorings, isLegalColoring_snort_swapOn_iff hst]
        exact (mem_legalColorings colGame B f.1).mp f.2⟩
      invFun := fun g ↦ ⟨swapOn s g.1, by
        rw [mem_legalColorings, ← isLegalColoring_snort_swapOn_iff hst, swapOn_swapOn]
        exact (mem_legalColorings snortGame B g.1).mp g.2⟩
      left_inv := fun f ↦ Subtype.ext (swapOn_swapOn s f.1)
      right_inv := fun g ↦ Subtype.ext (swapOn_swapOn s g.1) }
  rw [univariateProfile_eq_sum_colorings, univariateProfile_eq_sum_colorings,
    ← Finset.sum_coe_sort (legalColorings colGame B),
    ← Finset.sum_coe_sort (legalColorings snortGame B)]
  refine Fintype.sum_equiv e _ _ fun f ↦ Finset.prod_congr rfl fun v _ ↦ ?_
  cases hfv : f.1 v with
  | none =>
    have hsw : swapOn s f.1 v = none := (swapOn_eq_none_iff s f.1 v).mpr hfv
    simp [e, hsw]
  | some p =>
    have hsw : swapOn s f.1 v ≠ none := by
      rw [ne_eq, swapOn_eq_none_iff, hfv]; simp
    cases h : (e f).1 v with
    | none => exact absurd h hsw
    | some _ => simp

/-- On any finite bipartite graph, `Col` and `Snort` have the same total number of legal
positions. -/
theorem col_eq_snort_total_of_isBipartite {V : Type*} [Fintype V] {B : SimpleGraph V}
    (hB : B.IsBipartite) :
    totalPositions colGame B = totalPositions snortGame B := by
  have h : (totalPositions colGame B : ℤ) = (totalPositions snortGame B : ℤ) := by
    rw [totalPositions_eq_eval_one, totalPositions_eq_eval_one,
      col_eq_snort_univariate_of_isBipartite hB]
  exact Int.ofNat.inj h

/-- Closed-form total number of legal positions of `Snort` on $K_{m,n}$. -/
theorem snort_completeBipartite_total (m n : ℕ) :
    (totalPositions snortGame (completeBipartiteGraph (Fin m) (Fin n)) : ℤ) =
      3 ^ n + (2 ^ (m + 1) - 2) * 2 ^ n + 3 ^ m - 2 ^ (m + 1) + 1 := by
  rw [totalPositions_eq_bivariateToTotal, snort_completeBipartite_profile]
  simp only [Fintype.card_fin, map_add, map_sub, map_mul, map_pow, map_one,
    bivariateToTotal_varX, bivariateToTotal_varY]
  ring

/-- Closed-form total number of legal positions of `Col` on $K_{m,n}$. -/
theorem col_completeBipartite_total (m n : ℕ) :
    (totalPositions colGame (completeBipartiteGraph (Fin m) (Fin n)) : ℤ) =
      3 ^ n + (2 ^ (m + 1) - 2) * 2 ^ n + 3 ^ m - 2 ^ (m + 1) + 1 := by
  rw [col_eq_snort_total_of_isBipartite (SimpleGraph.IsBipartite.completeBipartiteGraph _ _)]
  exact snort_completeBipartite_total m n

/-- Closed-form total number of legal positions of `Cis` on $K_{m,n}$. -/
theorem cis_completeBipartite_total (m n : ℕ) :
    totalPositions cisGame (completeBipartiteGraph (Fin m) (Fin n)) = 3 ^ m + 3 ^ n - 1 := by
  have hz : (totalPositions cisGame (completeBipartiteGraph (Fin m) (Fin n)) : ℤ) =
      (3 : ℤ) ^ m + (3 : ℤ) ^ n - 1 := by
    rw [totalPositions_eq_bivariateToTotal, cis_completeBipartite_profile]
    simp only [Fintype.card_fin, map_add, map_sub, map_pow, map_one,
      bivariateToTotal_varX, bivariateToTotal_varY]
    norm_num
  have h1 : 1 ≤ 3 ^ m + 3 ^ n := Nat.le_add_right_of_le (Nat.one_le_pow m 3 (by decide))
  have hz' : (totalPositions cisGame (completeBipartiteGraph (Fin m) (Fin n)) : ℤ) =
      ((3 ^ m + 3 ^ n - 1 : ℕ) : ℤ) := by
    rw [hz, Int.natCast_sub h1]
    push_cast
    rfl
  exact Int.ofNat.inj hz'

/-- Total number of legal positions of `Snort` on the star graph $K_{1,n}$. -/
theorem snort_star_total (n : ℕ) :
    totalPositions snortGame (completeBipartiteGraph (Fin 1) (Fin n)) = 2 ^ (n + 1) + 3 ^ n := by
  have hz : (totalPositions snortGame (completeBipartiteGraph (Fin 1) (Fin n)) : ℤ) =
      ((2 ^ (n + 1) + 3 ^ n : ℕ) : ℤ) := by
    rw [snort_completeBipartite_total 1 n]
    push_cast
    ring
  exact Int.ofNat.inj hz

/-- Total number of legal positions of `Col` on the star graph $K_{1,n}$. -/
theorem col_star_total (n : ℕ) :
    totalPositions colGame (completeBipartiteGraph (Fin 1) (Fin n)) = 2 ^ (n + 1) + 3 ^ n := by
  rw [col_eq_snort_total_of_isBipartite (SimpleGraph.IsBipartite.completeBipartiteGraph _ _)]
  exact snort_star_total n

/-- Total number of legal positions of `Cis` on the star graph $K_{1,n}$. -/
theorem cis_star_total (n : ℕ) :
    totalPositions cisGame (completeBipartiteGraph (Fin 1) (Fin n)) = 2 + 3 ^ n := by
  rw [cis_completeBipartite_total 1 n, pow_one]
  have h : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
  omega

/-- Constant term $c_m = 2(3^m - 2^{m+1} + 1)$ in the complete bipartite recurrence for `Col`
and `Snort`. -/
def bipartiteRecConst (m : ℕ) : ℤ := 2 * (3 ^ m - 2 ^ (m + 1) + 1)

theorem bipartiteRecConst_def (m : ℕ) :
    bipartiteRecConst m = 2 * (3 ^ m - 2 ^ (m + 1) + 1) := by rfl

/-- Exact initial values of `bipartiteRecConst` for $m = 2, 3, 4, 5, 6$. -/
theorem bipartiteRecConst_vals :
    bipartiteRecConst 2 = 4 ∧ bipartiteRecConst 3 = 24 ∧ bipartiteRecConst 4 = 100 ∧
      bipartiteRecConst 5 = 360 ∧ bipartiteRecConst 6 = 1204 := by
  simp only [bipartiteRecConst_def]
  norm_num

/-- Unconditional recurrence for the total number of legal positions of `Col` on $K_{m,n}$ for all
$m \ge 0$ and $n \ge 2$. -/
theorem col_completeBipartite_rec (m n : ℕ) (hn : 2 ≤ n) :
    (totalPositions colGame (completeBipartiteGraph (Fin m) (Fin n)) : ℤ) =
      5 * (totalPositions colGame (completeBipartiteGraph (Fin m) (Fin (n - 1))) : ℤ) -
        6 * (totalPositions colGame (completeBipartiteGraph (Fin m) (Fin (n - 2))) : ℤ) +
        bipartiteRecConst m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : k + 2 - 1 = k + 1 := by omega
  have h2 : k + 2 - 2 = k := by omega
  rw [h1, h2, col_completeBipartite_total, col_completeBipartite_total,
    col_completeBipartite_total, bipartiteRecConst_def]
  ring

/-- Unconditional recurrence for the total number of legal positions of `Snort` on $K_{m,n}$ for
all $m \ge 0$ and $n \ge 2$. -/
theorem snort_completeBipartite_rec (m n : ℕ) (hn : 2 ≤ n) :
    (totalPositions snortGame (completeBipartiteGraph (Fin m) (Fin n)) : ℤ) =
      5 * (totalPositions snortGame (completeBipartiteGraph (Fin m) (Fin (n - 1))) : ℤ) -
        6 * (totalPositions snortGame (completeBipartiteGraph (Fin m) (Fin (n - 2))) : ℤ) +
        bipartiteRecConst m := by
  rw [← col_eq_snort_total_of_isBipartite (SimpleGraph.IsBipartite.completeBipartiteGraph _ _),
    ← col_eq_snort_total_of_isBipartite (SimpleGraph.IsBipartite.completeBipartiteGraph _ _),
    ← col_eq_snort_total_of_isBipartite (SimpleGraph.IsBipartite.completeBipartiteGraph _ _)]
  exact col_completeBipartite_rec m n hn

/-- Representative entries from the `Col`/`Snort` table on $K_{m,n}$. -/
theorem tab_kmnSnortCol_samples :
    totalPositions colGame (completeBipartiteGraph (Fin 0) (Fin 13)) = 1594323 ∧
      totalPositions colGame (completeBipartiteGraph (Fin 2) (Fin 5)) = 437 ∧
      totalPositions colGame (completeBipartiteGraph (Fin 4) (Fin 8)) = 14291 ∧
      totalPositions colGame (completeBipartiteGraph (Fin 6) (Fin 6)) = 9395 ∧
      totalPositions snortGame (completeBipartiteGraph (Fin 0) (Fin 13)) = 1594323 ∧
      totalPositions snortGame (completeBipartiteGraph (Fin 2) (Fin 5)) = 437 ∧
      totalPositions snortGame (completeBipartiteGraph (Fin 4) (Fin 8)) = 14291 ∧
      totalPositions snortGame (completeBipartiteGraph (Fin 6) (Fin 6)) = 9395 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · zify
    first
    | (rw [col_completeBipartite_total]; norm_num)
    | (rw [snort_completeBipartite_total]; norm_num)

end BipartiteSection

end Papers.arxiv_2111_09349
