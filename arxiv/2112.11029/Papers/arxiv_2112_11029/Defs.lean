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

public import Papers.arxiv_2112_11029.Kernel

/-!
# Setting, Simplices, Sums of Translates, Regularity Set, and Difference Function

This module formalizes the external `n`-field functions, open and closed node simplices, extended
nodes and node intervals, relative interiors in `[0, 1]`, pure and weighted sums of translates,
singularity sets, interval maxima, regularity set, and interval maxima difference function for
Bálint Farkas, Béla Nagy, and Szilárd Gy. Révész, *A homeomorphism theorem for sums of
translates* (`arXiv:2112.11029v3`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_11029.IsFieldFunction`,
  `Papers.arxiv_2112_11029.isFieldFunction_iff_weighted`:
  external `n`-field functions `J : ℝ → EReal` bounded above on `[0, 1]` and finite on more than
  `n` points with endpoint weights `1/2`.
* `Papers.arxiv_2112_11029.openSimplex`, `Papers.arxiv_2112_11029.closedSimplex`,
  `Papers.arxiv_2112_11029.extNode`, `Papers.arxiv_2112_11029.nodeInterval`,
  `Papers.arxiv_2112_11029.relIntIcc`: open and closed node simplices `S` and `S̄`, extended
  nodes `y_0 = 0, y_1, ..., y_n, y_{n+1} = 1`, subintervals `I_j(y)`, and relative interior in
  `[0, 1]`.
* `Papers.arxiv_2112_11029.pureSumTranslates`, `Papers.arxiv_2112_11029.sumTranslates`,
  `Papers.arxiv_2112_11029.singularitySet`, `Papers.arxiv_2112_11029.totalSingularitySet`:
  pure and weighted sums of translates `f(y, t)` and `F(y, t)` with extended continuity, local
  concavity, and singularity set descriptions.
* `Papers.arxiv_2112_11029.intervalMaxEReal`, `Papers.arxiv_2112_11029.intervalMax`,
  `Papers.arxiv_2112_11029.maxOverInterval`, `Papers.arxiv_2112_11029.regularitySet`,
  `Papers.arxiv_2112_11029.regularitySetOfSet`, `Papers.arxiv_2112_11029.diffDomain`,
  `Papers.arxiv_2112_11029.diffFunEReal`, `Papers.arxiv_2112_11029.diffFun`: interval maxima
  `m_j(y)`, overall maximum `m̄(y)` finiteness, regularity set `Y` characterization and
  nonemptiness, and difference map `Φ`.

## Source correspondence

* `homeo-arxiv-revision-final.tex`, `sec:Preliminaries`
  (`eq:puresum`, `eq:Fsum`, `eq:Xdef`, `eq:Ydef`, `eq:Ydef-sing`, `eq:diffdefi`, `eq:diffdef`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_11029

open Set Filter Topology

private lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  induction s using Finset.cons_induction <;> simp [*]

private lemma ereal_sum_eq_bot_iff {ι : Type*} (s : Finset ι) (f : ι → EReal) :
    (∑ i ∈ s, f i) = ⊥ ↔ ∃ i ∈ s, f i = ⊥ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, EReal.add_eq_bot_iff, ih]
    simp

private lemma ereal_sum_ne_top {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊤) : (∑ i ∈ s, f i) ≠ ⊤ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact EReal.add_ne_top (hf a (Finset.mem_cons_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-! ### External `n`-field functions -/

/-- An external `n`-field function `J : ℝ → EReal` is bounded above on `[0, 1]` and assumes values
different from `⊥` (`-∞`) on more than `n` points of `[0, 1]` when `0` and `1` have weight `1/2`
and points in `(0, 1)` have weight `1`. -/
def IsFieldFunction (n : ℕ) (J : ℝ → EReal) : Prop :=
  (∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, J t ≤ (M : EReal)) ∧
    ((∃ S : Finset ℝ, (∀ t ∈ S, t ∈ Set.Ioo (0 : ℝ) 1 ∧ J t ≠ ⊥) ∧ S.card = n + 1) ∨
      ((∃ S : Finset ℝ, (∀ t ∈ S, t ∈ Set.Ioo (0 : ℝ) 1 ∧ J t ≠ ⊥) ∧ S.card = n) ∧
        (J 0 ≠ ⊥ ∨ J 1 ≠ ⊥)))

/-- Unapplied unfolding equation for `IsFieldFunction`. -/
theorem isFieldFunction_def :
    IsFieldFunction = fun n (J : ℝ → EReal) ↦
      (∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, J t ≤ (M : EReal)) ∧
        ((∃ S : Finset ℝ, (∀ t ∈ S, t ∈ Set.Ioo (0 : ℝ) 1 ∧ J t ≠ ⊥) ∧ S.card = n + 1) ∨
          ((∃ S : Finset ℝ, (∀ t ∈ S, t ∈ Set.Ioo (0 : ℝ) 1 ∧ J t ≠ ⊥) ∧ S.card = n) ∧
            (J 0 ≠ ⊥ ∨ J 1 ≠ ⊥))) := by rfl

@[simp, grind =]
theorem isFieldFunction_iff (n : ℕ) (J : ℝ → EReal) :
    IsFieldFunction n J ↔
      (∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, J t ≤ (M : EReal)) ∧
        ((∃ S : Finset ℝ, (∀ t ∈ S, t ∈ Set.Ioo (0 : ℝ) 1 ∧ J t ≠ ⊥) ∧ S.card = n + 1) ∨
          ((∃ S : Finset ℝ, (∀ t ∈ S, t ∈ Set.Ioo (0 : ℝ) 1 ∧ J t ≠ ⊥) ∧ S.card = n) ∧
            (J 0 ≠ ⊥ ∨ J 1 ≠ ⊥))) := by rfl

/-- Upper boundedness of an external `n`-field function `J` on `[0, 1]`. -/
theorem IsFieldFunction.exists_upperBound {n : ℕ} {J : ℝ → EReal} (hJ : IsFieldFunction n J) :
    ∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, J t ≤ (M : EReal) :=
  hJ.1

/-- An external `n`-field function `J` never takes the value `⊤` on `[0, 1]`. -/
theorem IsFieldFunction.ne_top_of_mem_Icc {n : ℕ} {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : J t ≠ ⊤ := by
  obtain ⟨M, hM⟩ := hJ.1
  exact ne_top_of_le_ne_top (EReal.coe_ne_top M) (hM t ht)

/-- Equivalence of `IsFieldFunction n J` with the weighted cardinality condition assigning weight
`1` to interior points in `(0, 1)` and weight `1/2` to the endpoints `0` and `1`. -/
theorem isFieldFunction_iff_weighted {n : ℕ} {J : ℝ → EReal} :
    IsFieldFunction n J ↔
      (∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, J t ≤ (M : EReal)) ∧
        (Set.Infinite {t ∈ Set.Ioo (0 : ℝ) 1 | J t ≠ ⊥} ∨
          ∃ hfin : Set.Finite {t ∈ Set.Ioo (0 : ℝ) 1 | J t ≠ ⊥},
            (n : ℝ) < (hfin.toFinset.card : ℝ) +
              Set.indicator {t : ℝ | J t ≠ ⊥} (fun _ ↦ (1 / 2 : ℝ)) 0 +
              Set.indicator {t : ℝ | J t ≠ ⊥} (fun _ ↦ (1 / 2 : ℝ)) 1) := by
  classical
  set A : Set ℝ := {t ∈ Set.Ioo (0 : ℝ) 1 | J t ≠ ⊥}
  set S₀ : Set ℝ := {t : ℝ | J t ≠ ⊥}
  have hw0_nonneg : 0 ≤ Set.indicator S₀ (fun _ ↦ (1 / 2 : ℝ)) 0 :=
    Set.indicator_nonneg (fun _ _ ↦ by norm_num) 0
  have hw1_nonneg : 0 ≤ Set.indicator S₀ (fun _ ↦ (1 / 2 : ℝ)) 1 :=
    Set.indicator_nonneg (fun _ _ ↦ by norm_num) 1
  constructor
  · rintro ⟨hbdd, hpts⟩
    refine ⟨hbdd, ?_⟩
    by_cases hinf : A.Infinite
    · exact Or.inl hinf
    · have hfin : A.Finite := Set.not_infinite.mp hinf
      refine Or.inr ⟨hfin, ?_⟩
      rcases hpts with ⟨S, hS, hcard⟩ | ⟨⟨S, hS, hcard⟩, hend⟩
      · have hsub : S ⊆ hfin.toFinset := fun t ht ↦ hfin.mem_toFinset.mpr (hS t ht)
        have hle : (n : ℝ) + 1 ≤ (hfin.toFinset.card : ℝ) := by
          exact_mod_cast hcard ▸ Finset.card_le_card hsub
        linarith
      · have hsub : S ⊆ hfin.toFinset := fun t ht ↦ hfin.mem_toFinset.mpr (hS t ht)
        have hle : (n : ℝ) ≤ (hfin.toFinset.card : ℝ) := by
          exact_mod_cast hcard ▸ Finset.card_le_card hsub
        rcases hend with h0 | h1
        · have hi0 : Set.indicator S₀ (fun _ ↦ (1 / 2 : ℝ)) 0 = 1 / 2 :=
            Set.indicator_of_mem h0 _
          linarith
        · have hi1 : Set.indicator S₀ (fun _ ↦ (1 / 2 : ℝ)) 1 = 1 / 2 :=
            Set.indicator_of_mem h1 _
          linarith
  · rintro ⟨hbdd, hinf | ⟨hfin, hlt⟩⟩
    · obtain ⟨S, hS, hcard⟩ := hinf.exists_subset_card_eq (n + 1)
      exact ⟨hbdd, Or.inl ⟨S, fun t ht ↦ hS ht, hcard⟩⟩
    · refine ⟨hbdd, ?_⟩
      by_cases hk : n + 1 ≤ hfin.toFinset.card
      · obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hk
        exact Or.inl ⟨S, fun t ht ↦ hfin.mem_toFinset.mp (hS ht), hcard⟩
      · have hw0 : Set.indicator S₀ (fun _ ↦ (1 / 2 : ℝ)) 0 ≤ 1 / 2 := by
          by_cases h0 : (0 : ℝ) ∈ S₀
          · rw [Set.indicator_of_mem h0]
          · rw [Set.indicator_of_notMem h0]; norm_num
        have hw1 : Set.indicator S₀ (fun _ ↦ (1 / 2 : ℝ)) 1 ≤ 1 / 2 := by
          by_cases h1 : (1 : ℝ) ∈ S₀
          · rw [Set.indicator_of_mem h1]
          · rw [Set.indicator_of_notMem h1]; norm_num
        have hlt_n1 : (n : ℝ) < (hfin.toFinset.card : ℝ) + 1 := by linarith
        have hge_n : n ≤ hfin.toFinset.card := by
          by_contra hc
          have hle : (hfin.toFinset.card : ℝ) + 1 ≤ (n : ℝ) := by
            exact_mod_cast Nat.lt_of_not_ge hc
          linarith
        have heq_n : hfin.toFinset.card = n := by omega
        have hend : J 0 ≠ ⊥ ∨ J 1 ≠ ⊥ := by
          by_contra hc; push Not at hc
          have hi0 : Set.indicator S₀ (fun _ ↦ (1 / 2 : ℝ)) 0 = 0 :=
            Set.indicator_of_notMem (by simp [S₀, hc.1]) _
          have hi1 : Set.indicator S₀ (fun _ ↦ (1 / 2 : ℝ)) 1 = 0 :=
            Set.indicator_of_notMem (by simp [S₀, hc.2]) _
          rw [hi0, hi1, heq_n] at hlt
          linarith
        exact Or.inr ⟨⟨hfin.toFinset, fun t ht ↦ hfin.mem_toFinset.mp ht, heq_n⟩, hend⟩

/-! ### Simplices, extended nodes, node intervals, and relative interior -/

/-- The open node simplex `S_n = {y ∈ (0, 1)^n | y_1 < ... < y_n}`. -/
def openSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {y | (∀ i, y i ∈ Set.Ioo (0 : ℝ) 1) ∧ StrictMono y}

/-- Unapplied unfolding equation for `openSimplex`. -/
theorem openSimplex_def :
    openSimplex = fun n ↦ {y : Fin n → ℝ | (∀ i, y i ∈ Set.Ioo (0 : ℝ) 1) ∧ StrictMono y} := by rfl

@[simp, grind =]
theorem mem_openSimplex_iff {n : ℕ} {y : Fin n → ℝ} :
    y ∈ openSimplex n ↔ (∀ i, y i ∈ Set.Ioo (0 : ℝ) 1) ∧ StrictMono y := by rfl

/-- The closed node simplex `S̄_n = {y ∈ [0, 1]^n | y_1 ≤ ... ≤ y_n}`. -/
def closedSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {y | (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧ Monotone y}

/-- Unapplied unfolding equation for `closedSimplex`. -/
theorem closedSimplex_def :
    closedSimplex = fun n ↦ {y : Fin n → ℝ | (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧ Monotone y} := by rfl

@[simp, grind =]
theorem mem_closedSimplex_iff {n : ℕ} {y : Fin n → ℝ} :
    y ∈ closedSimplex n ↔ (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧ Monotone y := by rfl

/-- The open node simplex is contained in the closed node simplex. -/
theorem openSimplex_subset_closedSimplex (n : ℕ) : openSimplex n ⊆ closedSimplex n :=
  fun _ ⟨hy, hmono⟩ ↦ ⟨fun i ↦ Set.Ioo_subset_Icc_self (hy i), hmono.monotone⟩

/-- The open node simplex `openSimplex n` is open in `Fin n → ℝ`. -/
theorem isOpen_openSimplex (n : ℕ) : IsOpen (openSimplex n) := by
  have heq : openSimplex n =
      (⋂ i : Fin n, (fun y : Fin n → ℝ ↦ y i) ⁻¹' Set.Ioo 0 1) ∩
        ⋂ (i : Fin n) (j : Fin n) (_ : i < j), {y : Fin n → ℝ | y i < y j} := by
    ext y; simp [openSimplex_def, StrictMono]
  rw [heq]
  refine (isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (continuous_apply i)).inter ?_
  refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_
  exact isOpen_iInter_of_finite fun _ ↦ isOpen_lt (continuous_apply i) (continuous_apply j)

/-- The closed node simplex `closedSimplex n` is closed in `Fin n → ℝ`. -/
theorem isClosed_closedSimplex (n : ℕ) : IsClosed (closedSimplex n) := by
  have heq : closedSimplex n =
      (⋂ i : Fin n, (fun y : Fin n → ℝ ↦ y i) ⁻¹' Set.Icc 0 1) ∩
        ⋂ (i : Fin n) (j : Fin n) (_ : i ≤ j), {y : Fin n → ℝ | y i ≤ y j} := by
    ext y; simp [closedSimplex_def, Monotone]
  rw [heq]
  refine (isClosed_iInter fun i ↦ isClosed_Icc.preimage (continuous_apply i)).inter ?_
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_iInter fun _ ↦ isClosed_le (continuous_apply i) (continuous_apply j)

/-- The closed node simplex `closedSimplex n` is compact in `Fin n → ℝ`. -/
theorem isCompact_closedSimplex (n : ℕ) : IsCompact (closedSimplex n) := by
  have hcpt : IsCompact (Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact hcpt.of_isClosed_subset (isClosed_closedSimplex n) fun y hy i _ ↦ hy.1 i

/-- The open node simplex `openSimplex n` is convex. -/
theorem convex_openSimplex (n : ℕ) : Convex ℝ (openSimplex n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ convex_Ioo 0 1 (hx.1 i) (hy.1 i) ha hb hab, fun i j hij ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hxi := hx.2 hij
  have hyi := hy.2 hij
  rcases eq_or_lt_of_le ha with rfl | hapos
  · have hb1 : b = 1 := by linarith
    subst hb1; linarith
  · have h1 : a * x i < a * x j := mul_lt_mul_of_pos_left hxi hapos
    have h2 : b * y i ≤ b * y j := mul_le_mul_of_nonneg_left hyi.le hb
    linarith

/-- The closed node simplex `closedSimplex n` is convex. -/
theorem convex_closedSimplex (n : ℕ) : Convex ℝ (closedSimplex n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ convex_Icc 0 1 (hx.1 i) (hy.1 i) ha hb hab, fun i j hij ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx.2 hij) ha)
    (mul_le_mul_of_nonneg_left (hy.2 hij) hb)

/-- The open node simplex `openSimplex n` is nonempty for every `n : ℕ`. -/
theorem openSimplex_nonempty (n : ℕ) : (openSimplex n).Nonempty := by
  refine ⟨fun i : Fin n ↦ ((i : ℝ) + 1) / ((n : ℝ) + 1), fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
  · positivity
  · rw [div_lt_one (by positivity)]
    have hlt : (i : ℝ) < (n : ℝ) := Nat.cast_lt.mpr i.2
    linarith
  · refine div_lt_div_of_pos_right ?_ (by positivity)
    have hlt : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    linarith

/-- The topological closure of `openSimplex n` equals `closedSimplex n`. -/
theorem closure_openSimplex_eq_closedSimplex (n : ℕ) :
    closure (openSimplex n) = closedSimplex n := by
  refine Set.Subset.antisymm
    (closure_minimal (openSimplex_subset_closedSimplex n) (isClosed_closedSimplex n)) ?_
  intro y hy
  obtain ⟨x₀, hx₀⟩ := openSimplex_nonempty n
  let z : ℕ → Fin n → ℝ := fun k i ↦
    (1 - 1 / ((k : ℝ) + 2)) * y i + (1 / ((k : ℝ) + 2)) * x₀ i
  have hz_mem : ∀ k, z k ∈ openSimplex n := by
    intro k
    set θ : ℝ := 1 / ((k : ℝ) + 2) with hθ_def
    have hθ0 : 0 < θ := by positivity
    have hθ1 : θ < 1 := by
      rw [hθ_def, div_lt_one (by positivity)]
      linarith
    refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
    · have h1 : 0 ≤ (1 - θ) * y i := mul_nonneg (by linarith) (hy.1 i).1
      have h2 : 0 < θ * x₀ i := mul_pos hθ0 (hx₀.1 i).1
      exact add_pos_of_nonneg_of_pos h1 h2
    · have h1 : (1 - θ) * y i ≤ 1 - θ := mul_le_of_le_one_right (by linarith) (hy.1 i).2
      have h2 : θ * x₀ i < θ := mul_lt_of_lt_one_right hθ0 (hx₀.1 i).2
      linarith
    · have h1 : (1 - θ) * y i ≤ (1 - θ) * y j :=
        mul_le_mul_of_nonneg_left (hy.2 hij.le) (by linarith)
      have h2 : θ * x₀ i < θ * x₀ j := mul_lt_mul_of_pos_left (hx₀.2 hij) hθ0
      linarith
  have hz_tendsto : Filter.Tendsto z Filter.atTop (𝓝 y) := by
    rw [tendsto_pi_nhds]
    intro i
    have hθ : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) Filter.atTop (𝓝 0) := by
      have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (Filter.tendsto_add_atTop_nat 1)
      refine hcomp.congr fun k ↦ ?_
      simp
      ring
    have h1 : Filter.Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) * y i)
        Filter.atTop (𝓝 ((1 - 0) * y i)) :=
      (tendsto_const_nhds.sub hθ).mul tendsto_const_nhds
    have h2 : Filter.Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 2)) * x₀ i)
        Filter.atTop (𝓝 (0 * x₀ i)) :=
      hθ.mul tendsto_const_nhds
    simpa [z] using h1.add h2
  exact mem_closure_of_tendsto hz_tendsto (Filter.Eventually.of_forall hz_mem)

/-- Extended node sequence `y_0 = 0, y_1, ..., y_n, y_{n+1} = 1` indexed by `Fin (n + 2)`. -/
def extNode {n : ℕ} (y : Fin n → ℝ) (j : Fin (n + 2)) : ℝ :=
  if h0 : j.1 = 0 then 0
  else if h1 : j.1 = n + 1 then 1
  else y ⟨j.1 - 1, by omega⟩

/-- Unapplied unfolding equation for `extNode`. -/
theorem extNode_def {n : ℕ} :
    extNode (n := n) = fun y j ↦
      if h0 : j.1 = 0 then 0
      else if h1 : j.1 = n + 1 then 1
      else y ⟨j.1 - 1, by omega⟩ := by rfl

@[simp, grind =]
theorem extNode_zero {n : ℕ} (y : Fin n → ℝ) : extNode y 0 = 0 := by
  rw [extNode_def]; simp

@[simp, grind =]
theorem extNode_last {n : ℕ} (y : Fin n → ℝ) : extNode y (Fin.last (n + 1)) = 1 := by
  rw [extNode_def]; simp

@[simp, grind =]
theorem extNode_succ_castSucc {n : ℕ} (y : Fin n → ℝ) (i : Fin n) :
    extNode y i.castSucc.succ = y i := by
  rw [extNode_def]
  dsimp only
  split_ifs with h0 h1
  · simp at h0
  · simp at h1; omega
  · congr 1

/-- For `y ∈ closedSimplex n`, the extended node sequence `extNode y` is monotone. -/
theorem monotone_extNode {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ closedSimplex n) :
    Monotone (extNode y) := by
  intro i j hij
  rw [extNode_def]
  dsimp only
  split_ifs with hi0 hi1 hj0 hj1 hj0' hj1' hj1''
  · exact le_rfl
  · exact zero_le_one
  · exact (hy.1 _).1
  · omega
  · exact le_rfl
  · omega
  · omega
  · exact (hy.1 _).2
  · exact hy.2 (Fin.mk_le_mk.mpr (by omega))

/-- For `y ∈ openSimplex n`, the extended node sequence `extNode y` is strictly monotone. -/
theorem strictMono_extNode {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ openSimplex n) :
    StrictMono (extNode y) := by
  intro i j hij
  rw [extNode_def]
  dsimp only
  split_ifs with hi0 hi1 hj0 hj1 hj0' hj1' hj1''
  · omega
  · exact zero_lt_one
  · exact (hy.1 _).1
  · omega
  · omega
  · omega
  · omega
  · exact (hy.1 _).2
  · exact hy.2 (Fin.mk_lt_mk.mpr (by omega))

/-- For `y ∈ closedSimplex n`, every extended node lies in `[0, 1]`. -/
theorem extNode_mem_Icc {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ closedSimplex n)
    (j : Fin (n + 2)) : extNode y j ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · simpa using monotone_extNode hy (Fin.zero_le j)
  · simpa using monotone_extNode hy (Fin.le_last j)

/-- The `j`-th closed node subinterval `I_j(y) = [y_j, y_{j+1}]` for `j : Fin (n + 1)`. -/
def nodeInterval {n : ℕ} (y : Fin n → ℝ) (j : Fin (n + 1)) : Set ℝ :=
  Set.Icc (extNode y j.castSucc) (extNode y j.succ)

/-- Unapplied unfolding equation for `nodeInterval`. -/
theorem nodeInterval_def {n : ℕ} :
    nodeInterval (n := n) = fun y j ↦ Set.Icc (extNode y j.castSucc) (extNode y j.succ) := by rfl

@[simp, grind =]
theorem mem_nodeInterval_iff {n : ℕ} {y : Fin n → ℝ} {j : Fin (n + 1)} {t : ℝ} :
    t ∈ nodeInterval y j ↔ extNode y j.castSucc ≤ t ∧ t ≤ extNode y j.succ := by
  rw [nodeInterval_def]; rfl

/-- For `y ∈ closedSimplex n`, every node subinterval `nodeInterval y j` is nonempty. -/
theorem nodeInterval_nonempty {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ closedSimplex n)
    (j : Fin (n + 1)) : (nodeInterval y j).Nonempty :=
  ⟨extNode y j.castSucc, mem_nodeInterval_iff.mpr
    ⟨le_rfl, monotone_extNode hy (Fin.castSucc_le_succ j)⟩⟩

/-- Every node subinterval `nodeInterval y j` is compact. -/
theorem isCompact_nodeInterval {n : ℕ} (y : Fin n → ℝ) (j : Fin (n + 1)) :
    IsCompact (nodeInterval y j) := by
  rw [nodeInterval_def]; exact isCompact_Icc

/-- For `y ∈ closedSimplex n`, every node subinterval `nodeInterval y j` lies in `[0, 1]`. -/
theorem nodeInterval_subset_Icc {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ closedSimplex n)
    (j : Fin (n + 1)) : nodeInterval y j ⊆ Set.Icc (0 : ℝ) 1 := by
  intro t ht
  rw [mem_nodeInterval_iff] at ht
  exact ⟨(extNode_mem_Icc hy j.castSucc).1.trans ht.1,
    ht.2.trans (extNode_mem_Icc hy j.succ).2⟩

/-- For `y ∈ closedSimplex n`, the union of `nodeInterval y j` over `j` equals `[0, 1]`. -/
theorem iUnion_nodeInterval_eq_Icc {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ closedSimplex n) :
    (⋃ j : Fin (n + 1), nodeInterval y j) = Set.Icc (0 : ℝ) 1 := by
  refine Set.Subset.antisymm (Set.iUnion_subset (nodeInterval_subset_Icc hy)) ?_
  intro t ht
  rcases eq_or_lt_of_le ht.2 with rfl | hlt1
  · refine Set.mem_iUnion.mpr ⟨Fin.last n, mem_nodeInterval_iff.mpr ⟨?_, ?_⟩⟩
    · exact (extNode_mem_Icc hy (Fin.last n).castSucc).2
    · simp
  · let S : Finset (Fin (n + 2)) := Finset.univ.filter fun k ↦ extNode y k ≤ t
    have h0S : (0 : Fin (n + 2)) ∈ S := by simp [S, ht.1]
    let k₀ : Fin (n + 2) := S.max' ⟨0, h0S⟩
    have hk₀_le : extNode y k₀ ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)).2
    have hk₀_ne : k₀ ≠ Fin.last (n + 1) := by
      intro heq
      rw [heq, extNode_last] at hk₀_le
      linarith
    have hk₀_lt : k₀.1 < n + 1 := Nat.lt_of_le_of_ne (Fin.is_le k₀) (Fin.val_ne_of_ne hk₀_ne)
    let j : Fin (n + 1) := ⟨k₀.1, hk₀_lt⟩
    have hj_cs : j.castSucc = k₀ := Fin.ext rfl
    have hj_succ_not : j.succ ∉ S := by
      intro hmem
      have hle := Finset.le_max' S j.succ hmem
      change j.succ.1 ≤ k₀.1 at hle
      simp [j] at hle
    have ht_lt : t < extNode y j.succ := by
      simpa [S] using hj_succ_not
    exact Set.mem_iUnion.mpr ⟨j, mem_nodeInterval_iff.mpr ⟨hj_cs ▸ hk₀_le, ht_lt.le⟩⟩

/-- Relative interior of a set `A ⊆ ℝ` with respect to `[0, 1]`. -/
def relIntIcc (A : Set ℝ) : Set ℝ :=
  {t ∈ Set.Icc (0 : ℝ) 1 | ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ U ∩ Set.Icc 0 1 ⊆ A}

/-- Unapplied unfolding equation for `relIntIcc`. -/
theorem relIntIcc_def :
    relIntIcc = fun A ↦
      {t ∈ Set.Icc (0 : ℝ) 1 | ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ U ∩ Set.Icc 0 1 ⊆ A} := by rfl

@[simp, grind =]
theorem mem_relIntIcc_iff {A : Set ℝ} {t : ℝ} :
    t ∈ relIntIcc A ↔
      t ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ U ∩ Set.Icc 0 1 ⊆ A := by rfl

/-- The relative interior `relIntIcc A` is contained in `A` (and in `[0, 1]`). -/
theorem relIntIcc_subset (A : Set ℝ) : relIntIcc A ⊆ A :=
  fun _ ⟨ht01, _, _, htU, hsub⟩ ↦ hsub ⟨htU, ht01⟩

private lemma relIntIcc_Icc_of_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    relIntIcc (Set.Icc a b) = {t ∈ Set.Icc a b | (0 < a → a < t) ∧ (b < 1 → t < b)} := by
  ext t
  constructor
  · intro ht
    have htab : t ∈ Set.Icc a b := relIntIcc_subset _ ht
    obtain ⟨_, U, hU, htU, hsub⟩ := mem_relIntIcc_iff.mp ht
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU t htU
    refine ⟨htab, fun ha_pos ↦ ?_, fun hb_lt ↦ ?_⟩
    · rcases eq_or_lt_of_le htab.1 with heq | hlt
      · let s : ℝ := max 0 (t - δ / 2)
        have hs01 : s ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_max_left _ _, max_le zero_le_one (by linarith [htab.2])⟩
        have hst : s < t := max_lt (heq ▸ ha_pos) (by linarith)
        have hsU : s ∈ U := hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hst)]
          linarith [le_max_right 0 (t - δ / 2)])
        have hsa : a ≤ s := (hsub ⟨hsU, hs01⟩).1
        linarith
      · exact hlt
    · rcases eq_or_lt_of_le htab.2 with heq | hlt
      · let s : ℝ := min 1 (t + δ / 2)
        have hs01 : s ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_min zero_le_one (by linarith [htab.1]), min_le_left _ _⟩
        have hts : t < s := lt_min (heq.symm ▸ hb_lt) (by linarith)
        have hsU : s ∈ U := hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hts)]
          linarith [min_le_right 1 (t + δ / 2)])
        have hsb : s ≤ b := (hsub ⟨hsU, hs01⟩).2
        linarith
      · exact hlt
  · rintro ⟨htab, hleft, hright⟩
    rw [mem_relIntIcc_iff]
    refine ⟨⟨ha.trans htab.1, htab.2.trans hb⟩, ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rcases eq_or_lt_of_le hb with rfl | hb_lt
      · exact ⟨Set.univ, isOpen_univ, trivial, fun s hs ↦ hs.2⟩
      · exact ⟨Set.Iio b, isOpen_Iio, hright hb_lt, fun s hs ↦ ⟨hs.2.1, hs.1.le⟩⟩
    · rcases eq_or_lt_of_le hb with rfl | hb_lt
      · exact ⟨Set.Ioi a, isOpen_Ioi, hleft ha_pos, fun s hs ↦ ⟨hs.1.le, hs.2.2⟩⟩
      · exact ⟨Set.Ioo a b, isOpen_Ioo, ⟨hleft ha_pos, hright hb_lt⟩,
          fun s hs ↦ Set.Ioo_subset_Icc_self hs.1⟩

/-- Unified formula for `relIntIcc (nodeInterval y j)` for `y ∈ openSimplex n`. -/
theorem relIntIcc_nodeInterval_eq {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ openSimplex n)
    (j : Fin (n + 1)) :
    relIntIcc (nodeInterval y j) =
      {t ∈ nodeInterval y j |
        (0 < extNode y j.castSucc → extNode y j.castSucc < t) ∧
          (extNode y j.succ < 1 → t < extNode y j.succ)} := by
  have hyc := openSimplex_subset_closedSimplex n hy
  rw [nodeInterval_def]
  exact relIntIcc_Icc_of_lt (extNode_mem_Icc hyc j.castSucc).1
    (strictMono_extNode hy Fin.castSucc_lt_succ) (extNode_mem_Icc hyc j.succ).2

/-- For `n = 0`, the unique node subinterval has relative interior `[0, 1]`. -/
theorem relIntIcc_nodeInterval_zero (y : Fin 0 → ℝ) (j : Fin 1) :
    relIntIcc (nodeInterval y j) = Set.Icc (0 : ℝ) 1 := by
  have hy : y ∈ openSimplex 0 := ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  have hj : j = 0 := Fin.ext (by omega)
  subst hj
  rw [relIntIcc_nodeInterval_eq hy 0]
  have ha : extNode y (0 : Fin 1).castSucc = 0 := extNode_zero y
  have hb : extNode y (0 : Fin 1).succ = 1 := extNode_last y
  ext t
  simp only [Set.mem_ofPred_eq, mem_nodeInterval_iff, Set.mem_Icc, ha, hb]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun h0 ↦ absurd h0 (lt_irrefl 0),
    fun h1 ↦ absurd h1 (lt_irrefl 1)⟩⟩

/-- For `y ∈ openSimplex n` with `n ≥ 1` and `j.1 = 0`, `relIntIcc (nodeInterval y j)` is
`[0, y_1)`. -/
theorem relIntIcc_nodeInterval_of_val_eq_zero {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ openSimplex n)
    (hn : 0 < n) {j : Fin (n + 1)} (hj : j.1 = 0) :
    relIntIcc (nodeInterval y j) = Set.Ico 0 (y ⟨0, hn⟩) := by
  rw [relIntIcc_nodeInterval_eq hy j]
  have ha : extNode y j.castSucc = 0 := by
    rw [show j.castSucc = 0 from Fin.ext hj, extNode_zero]
  have hb : extNode y j.succ = y ⟨0, hn⟩ := by
    rw [show j.succ = (⟨0, hn⟩ : Fin n).castSucc.succ from Fin.ext (by simp [hj]),
      extNode_succ_castSucc]
  have hy0 : y ⟨0, hn⟩ < 1 := (hy.1 ⟨0, hn⟩).2
  ext t
  simp only [Set.mem_ofPred_eq, mem_nodeInterval_iff, Set.mem_Ico, ha, hb]
  exact ⟨fun ⟨⟨h0, _⟩, _, hlt⟩ ↦ ⟨h0, hlt hy0⟩,
    fun ⟨h0, hlt⟩ ↦ ⟨⟨h0, hlt.le⟩, fun h ↦ absurd h (lt_irrefl 0), fun _ ↦ hlt⟩⟩

/-- For `y ∈ openSimplex n` and `0 < j.1 < n`, `relIntIcc (nodeInterval y j)` equals
`(y_j, y_{j+1})`. -/
theorem relIntIcc_nodeInterval_of_pos_of_lt {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ openSimplex n)
    {j : Fin (n + 1)} (hj0 : 0 < j.1) (hjn : j.1 < n) :
    relIntIcc (nodeInterval y j) = Set.Ioo (y ⟨j.1 - 1, by omega⟩) (y ⟨j.1, hjn⟩) := by
  rw [relIntIcc_nodeInterval_eq hy j]
  have ha : extNode y j.castSucc = y ⟨j.1 - 1, by omega⟩ := by
    rw [show j.castSucc = (⟨j.1 - 1, by omega⟩ : Fin n).castSucc.succ from Fin.ext (by simp; omega),
      extNode_succ_castSucc]
  have hb : extNode y j.succ = y ⟨j.1, hjn⟩ := by
    rw [show j.succ = (⟨j.1, hjn⟩ : Fin n).castSucc.succ from Fin.ext (by simp),
      extNode_succ_castSucc]
  have hpos : 0 < y ⟨j.1 - 1, by omega⟩ := (hy.1 _).1
  have hlt1 : y ⟨j.1, hjn⟩ < 1 := (hy.1 _).2
  ext t
  simp only [Set.mem_ofPred_eq, mem_nodeInterval_iff, Set.mem_Ioo, ha, hb]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1 hpos, h2 hlt1⟩,
    fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2.le⟩, fun _ ↦ h1, fun _ ↦ h2⟩⟩

/-- For `y ∈ openSimplex n` with `n ≥ 1` and `j.1 = n`, `relIntIcc (nodeInterval y j)` is
`(y_n, 1]`. -/
theorem relIntIcc_nodeInterval_of_val_eq_n {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ openSimplex n)
    (hn : 0 < n) {j : Fin (n + 1)} (hj : j.1 = n) :
    relIntIcc (nodeInterval y j) = Set.Ioc (y ⟨n - 1, by omega⟩) 1 := by
  rw [relIntIcc_nodeInterval_eq hy j]
  have ha : extNode y j.castSucc = y ⟨n - 1, by omega⟩ := by
    rw [show j.castSucc = (⟨n - 1, by omega⟩ : Fin n).castSucc.succ from
      Fin.ext (by simp [hj]; omega), extNode_succ_castSucc]
  have hb : extNode y j.succ = 1 := by
    rw [show j.succ = Fin.last (n + 1) from Fin.ext (by simp [hj]), extNode_last]
  have hpos : 0 < y ⟨n - 1, by omega⟩ := (hy.1 _).1
  ext t
  simp only [Set.mem_ofPred_eq, mem_nodeInterval_iff, Set.mem_Ioc, ha, hb]
  exact ⟨fun ⟨⟨_, h1⟩, hlt, _⟩ ↦ ⟨hlt hpos, h1⟩,
    fun ⟨hlt, h1⟩ ↦ ⟨⟨hlt.le, h1⟩, fun _ ↦ hlt, fun h ↦ absurd h (lt_irrefl 1)⟩⟩

/-- For `y ∈ openSimplex n`, every `relIntIcc (nodeInterval y j)` is nonempty. -/
theorem relIntIcc_nodeInterval_nonempty {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ openSimplex n)
    (j : Fin (n + 1)) : (relIntIcc (nodeInterval y j)).Nonempty := by
  have hab := strictMono_extNode hy (Fin.castSucc_lt_succ (i := j))
  refine ⟨(extNode y j.castSucc + extNode y j.succ) / 2, ?_⟩
  rw [relIntIcc_nodeInterval_eq hy j, Set.mem_ofPred_eq, mem_nodeInterval_iff]
  exact ⟨⟨by linarith, by linarith⟩, fun _ ↦ by linarith, fun _ ↦ by linarith⟩

/-- For `y ∈ openSimplex n`, distinct node subintervals have disjoint relative interiors. -/
theorem disjoint_relIntIcc_nodeInterval {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ openSimplex n)
    {i j : Fin (n + 1)} (hij : i ≠ j) :
    Disjoint (relIntIcc (nodeInterval y i)) (relIntIcc (nodeInterval y j)) := by
  have aux : ∀ p q : Fin (n + 1), p < q →
      Disjoint (relIntIcc (nodeInterval y p)) (relIntIcc (nodeInterval y q)) := by
    intro p q hpq
    rw [Set.disjoint_left]
    intro t htp htq
    rw [relIntIcc_nodeInterval_eq hy p] at htp
    rw [relIntIcc_nodeInterval_eq hy q] at htq
    have hpqc : p.succ ≤ q.castSucc := Fin.succ_le_castSucc_iff.mpr hpq
    have hle : extNode y p.succ ≤ extNode y q.castSucc :=
      (strictMono_extNode hy).monotone hpqc
    have hyc := openSimplex_subset_closedSimplex n hy
    have hp_lt1 : extNode y p.succ < 1 :=
      hle.trans_lt ((strictMono_extNode hy Fin.castSucc_lt_succ).trans_le
        (extNode_mem_Icc hyc q.succ).2)
    have hq_pos : 0 < extNode y q.castSucc :=
      ((extNode_mem_Icc hyc p.castSucc).1.trans_lt
        (strictMono_extNode hy Fin.castSucc_lt_succ)).trans_le hle
    linarith [htp.2.2 hp_lt1, htq.2.1 hq_pos]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact aux i j hlt
  · exact (aux j i hgt).symm

/-- For `y ∈ openSimplex n`, no node `y i` belongs to any `relIntIcc (nodeInterval y j)`. -/
theorem not_mem_relIntIcc_nodeInterval_node {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ openSimplex n)
    (j : Fin (n + 1)) (i : Fin n) : y i ∉ relIntIcc (nodeInterval y j) := by
  intro hmem
  rw [relIntIcc_nodeInterval_eq hy j, Set.mem_ofPred_eq, mem_nodeInterval_iff] at hmem
  obtain ⟨⟨hge, hle⟩, hleft, hright⟩ := hmem
  have hsm := strictMono_extNode hy
  rw [← extNode_succ_castSucc y i] at hge hle
  have h1 : j.castSucc ≤ i.castSucc.succ := hsm.le_iff_le.mp hge
  have h2 : i.castSucc.succ ≤ j.succ := hsm.le_iff_le.mp hle
  have heq : i.castSucc.succ = j.castSucc ∨ i.castSucc.succ = j.succ := by
    rcases eq_or_lt_of_le h1 with h | hlt
    · exact Or.inl h.symm
    · right; apply Fin.ext; change i.1 + 1 = j.1 + 1; change j.1 < i.1 + 1 at hlt
      change i.1 + 1 ≤ j.1 + 1 at h2; omega
  rcases heq with hcs | hsc
  · have ha : extNode y j.castSucc = y i := by rw [← hcs, extNode_succ_castSucc]
    exact (hleft (ha.symm ▸ (hy.1 i).1)).ne ha
  · have hb : extNode y j.succ = y i := by rw [← hsc, extNode_succ_castSucc]
    exact (hright (hb.symm ▸ (hy.1 i).2)).ne' hb

/-! ### Sums of translates, singularity sets, interval maxima, and regularity set -/

/-- Pure sum of translates `f(y, t) = ∑_{i=1}^n K_i(t - y_i)` valued in `EReal`. -/
noncomputable def pureSumTranslates {n : ℕ} (K : Fin n → ℝ → ℝ) (y : Fin n → ℝ) (t : ℝ) :
    EReal :=
  ∑ i : Fin n, kernelExt (K i) (t - y i)

/-- Unapplied unfolding equation for `pureSumTranslates`. -/
theorem pureSumTranslates_def {n : ℕ} :
    pureSumTranslates (n := n) = fun K y t ↦ ∑ i : Fin n, kernelExt (K i) (t - y i) := by rfl

@[simp, grind =]
theorem pureSumTranslates_apply {n : ℕ} (K : Fin n → ℝ → ℝ) (y : Fin n → ℝ) (t : ℝ) :
    pureSumTranslates K y t = ∑ i : Fin n, kernelExt (K i) (t - y i) := by rfl

/-- Weighted sum of translates `F(y, t) = J(t) + ∑_{i=1}^n K_i(t - y_i)` valued in `EReal`. -/
noncomputable def sumTranslates {n : ℕ} (K : Fin n → ℝ → ℝ) (J : ℝ → EReal) (y : Fin n → ℝ)
    (t : ℝ) : EReal :=
  J t + pureSumTranslates K y t

/-- Unapplied unfolding equation for `sumTranslates`. -/
theorem sumTranslates_def {n : ℕ} :
    sumTranslates (n := n) = fun K J y t ↦ J t + pureSumTranslates K y t := by rfl

@[simp, grind =]
theorem sumTranslates_apply {n : ℕ} (K : Fin n → ℝ → ℝ) (J : ℝ → EReal) (y : Fin n → ℝ)
    (t : ℝ) : sumTranslates K J y t = J t + pureSumTranslates K y t := by rfl

/-- For kernel functions `K_i`, `pureSumTranslates K y t` never takes the value `⊤`. -/
theorem pureSumTranslates_ne_top {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsKernelFunction (K i)) (y : Fin n → ℝ) (t : ℝ) :
    pureSumTranslates K y t ≠ ⊤ :=
  ereal_sum_ne_top Finset.univ fun i _ ↦ (hK i).kernelExt_ne_top (t - y i)

/-- Extended continuity of the pure sum of translates `(y, t) ↦ f(y, t)` on `S̄_n × [0, 1]`. -/
theorem continuousOn_pureSumTranslates {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsKernelFunction (K i)) :
    ContinuousOn (fun p : (Fin n → ℝ) × ℝ ↦ pureSumTranslates K p.1 p.2)
      (closedSimplex n ×ˢ Set.Icc 0 1) := by
  suffices ∀ s : Finset (Fin n),
      ContinuousOn (fun p : (Fin n → ℝ) × ℝ ↦ ∑ i ∈ s, kernelExt (K i) (p.2 - p.1 i))
        (closedSimplex n ×ˢ Set.Icc 0 1) by
    simpa [pureSumTranslates_apply] using this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simpa using continuousOn_const
  | cons i s hi ih =>
    simp only [Finset.sum_cons]
    have hsub_cont : Continuous fun p : (Fin n → ℝ) × ℝ ↦ p.2 - p.1 i :=
      continuous_snd.sub ((continuous_apply i).comp continuous_fst)
    have hmaps : Set.MapsTo (fun p : (Fin n → ℝ) × ℝ ↦ p.2 - p.1 i)
        (closedSimplex n ×ˢ Set.Icc 0 1) (Set.Icc (-1) 1) :=
      fun p ⟨hp1, hp2⟩ ↦ ⟨by linarith [(hp1.1 i).2, hp2.1], by linarith [(hp1.1 i).1, hp2.2]⟩
    have hterm : ContinuousOn (fun p : (Fin n → ℝ) × ℝ ↦ kernelExt (K i) (p.2 - p.1 i))
        (closedSimplex n ×ˢ Set.Icc 0 1) :=
      (hK i).continuousOn_kernelExt.comp hsub_cont.continuousOn hmaps
    intro p hp
    have h1_top : kernelExt (K i) (p.2 - p.1 i) ≠ ⊤ := (hK i).kernelExt_ne_top _
    have h2_top : (∑ j ∈ s, kernelExt (K j) (p.2 - p.1 j)) ≠ ⊤ :=
      ereal_sum_ne_top s fun j _ ↦ (hK j).kernelExt_ne_top _
    have hadd := EReal.continuousAt_add (p := (kernelExt (K i) (p.2 - p.1 i),
      ∑ j ∈ s, kernelExt (K j) (p.2 - p.1 j))) (Or.inl h1_top) (Or.inr h2_top)
    exact hadd.tendsto.comp ((hterm p hp).prodMk_nhds (ih p hp))

/-- Whenever `t - y i ∈ (-1, 1)` and `t ≠ y i` for all `i`, `pureSumTranslates K y t` equals the
real sum `∑ i, K i (t - y i)` coerced to `EReal`. -/
theorem pureSumTranslates_eq_coe_of_sub_mem_Ioo {n : ℕ} {K : Fin n → ℝ → ℝ} {y : Fin n → ℝ}
    {t : ℝ} (hmem : ∀ i, t - y i ∈ Set.Ioo (-1 : ℝ) 1) (hne : ∀ i, t ≠ y i) :
    pureSumTranslates K y t = ((∑ i : Fin n, K i (t - y i) : ℝ) : EReal) := by
  rw [pureSumTranslates_apply, ereal_coe_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact kernelExt_of_mem_Ioo_of_ne_zero (hmem i) (sub_ne_zero.mpr (hne i))

/-- For `y ∈ closedSimplex n` and `t ∈ (0, 1) \ {y_1, ..., y_n}`, `pureSumTranslates K y t`
evaluates to the finite real sum `∑ i, K i (t - y i)`. -/
theorem pureSumTranslates_eq_coe_of_ne_nodes {n : ℕ} {K : Fin n → ℝ → ℝ} {y : Fin n → ℝ}
    {t : ℝ} (hy : y ∈ closedSimplex n) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hne : ∀ i, t ≠ y i) :
    pureSumTranslates K y t = ((∑ i : Fin n, K i (t - y i) : ℝ) : EReal) :=
  pureSumTranslates_eq_coe_of_sub_mem_Ioo
    (fun i ↦ ⟨by linarith [(hy.1 i).2, ht.1], by linarith [(hy.1 i).1, ht.2]⟩) hne

/-- For `y ∈ closedSimplex n` and `t ∈ (0, 1) \ {y_1, ..., y_n}`, `pureSumTranslates K y t ≠ ⊥`. -/
theorem pureSumTranslates_ne_bot_of_ne_nodes {n : ℕ} {K : Fin n → ℝ → ℝ} {y : Fin n → ℝ}
    {t : ℝ} (hy : y ∈ closedSimplex n) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hne : ∀ i, t ≠ y i) :
    pureSumTranslates K y t ≠ ⊥ := by
  rw [pureSumTranslates_eq_coe_of_ne_nodes hy ht hne]
  exact EReal.coe_ne_bot _

/-- Local concavity and continuity of `x ↦ ∑ i, K i (t - x i)` on the relative neighborhood
`{x ∈ closedSimplex n | ∀ i, |x i - y i| < |t - y i|}` when `t ∈ (0, 1) \ {y_1, ..., y_n}`. -/
theorem concaveOn_pureSumTranslates_nhds {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsKernelFunction (K i)) {y : Fin n → ℝ} (hy : y ∈ closedSimplex n)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hne : ∀ i, t ≠ y i) :
    let U : Set (Fin n → ℝ) := {x ∈ closedSimplex n | ∀ i, |x i - y i| < |t - y i|}
    y ∈ U ∧ ConcaveOn ℝ U (fun x ↦ ∑ i : Fin n, K i (t - x i)) ∧
      ContinuousOn (fun x ↦ ∑ i : Fin n, K i (t - x i)) U := by
  intro U
  have hyU : y ∈ U := ⟨hy, fun i ↦ by simp [sub_ne_zero.mpr (hne i)]⟩
  have hconv_U : Convex ℝ U := by
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    refine ⟨convex_closedSimplex n hx₁.1 hx₂.1 ha hb hab, fun i ↦ ?_⟩
    calc |(a • x₁ + b • x₂) i - y i|
        = |a * (x₁ i - y i) + b * (x₂ i - y i)| :=
          congrArg abs (by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            linear_combination y i * hab)
      _ ≤ a * |x₁ i - y i| + b * |x₂ i - y i| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      _ < a * |t - y i| + b * |t - y i| := by
          rcases eq_or_lt_of_le ha with rfl | hapos
          · have hb1 : b = 1 := by linarith
            subst hb1; simpa using hx₂.2 i
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx₁.2 i) hapos)
              (mul_le_mul_of_nonneg_left (hx₂.2 i).le hb)
      _ = |t - y i| := by linear_combination hab * |t - y i|
  have hterm : ∀ i : Fin n, ConcaveOn ℝ U (fun x ↦ K i (t - x i)) ∧
      ContinuousOn (fun x ↦ K i (t - x i)) U := by
    intro i
    let aff : (Fin n → ℝ) →ᵃ[ℝ] ℝ :=
      AffineMap.const ℝ (Fin n → ℝ) t - (LinearMap.proj i).toAffineMap
    have haff_apply : ∀ x : Fin n → ℝ, aff x = t - x i := fun _ ↦ rfl
    have haff_cont : Continuous aff := continuous_const.sub (continuous_apply i)
    rcases lt_or_gt_of_ne (hne i) with hlt | hgt
    · have hmaps : Set.MapsTo aff U (Set.Ioo (-1 : ℝ) 0) := by
        intro x hx
        have habs := abs_lt.mp (hx.2 i)
        rw [abs_of_neg (sub_neg.mpr hlt)] at habs
        rw [Set.mem_Ioo, haff_apply]
        exact ⟨by linarith [(hx.1.1 i).2, ht.1], by linarith [habs.1]⟩
      have hconc_aff : ConcaveOn ℝ (aff ⁻¹' Set.Ioo (-1) 0) (K i ∘ aff) :=
        (hK i).concaveOn_Ioo_neg.comp_affineMap aff
      exact ⟨hconc_aff.subset hmaps.subset_preimage hconv_U,
        (ConcaveOn.continuousOn_Ioo (hK i).concaveOn_Ioo_neg).comp haff_cont.continuousOn hmaps⟩
    · have hmaps : Set.MapsTo aff U (Set.Ioo (0 : ℝ) 1) := by
        intro x hx
        have habs := abs_lt.mp (hx.2 i)
        rw [abs_of_pos (sub_pos.mpr hgt)] at habs
        rw [Set.mem_Ioo, haff_apply]
        exact ⟨by linarith [habs.2], by linarith [(hx.1.1 i).1, ht.2]⟩
      have hconc_aff : ConcaveOn ℝ (aff ⁻¹' Set.Ioo 0 1) (K i ∘ aff) :=
        (hK i).concaveOn_Ioo_pos.comp_affineMap aff
      exact ⟨hconc_aff.subset hmaps.subset_preimage hconv_U,
        (ConcaveOn.continuousOn_Ioo (hK i).concaveOn_Ioo_pos).comp haff_cont.continuousOn hmaps⟩
  have hsum : ∀ s : Finset (Fin n), ConcaveOn ℝ U (fun x ↦ ∑ i ∈ s, K i (t - x i)) ∧
      ContinuousOn (fun x ↦ ∑ i ∈ s, K i (t - x i)) U := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      exact ⟨by simpa using concaveOn_const (0 : ℝ) hconv_U, by simpa using continuousOn_const⟩
    | cons i s hi ih =>
      have hconc : ConcaveOn ℝ U (fun x ↦ K i (t - x i) + ∑ j ∈ s, K j (t - x j)) :=
        (hterm i).1.add ih.1
      have hcont : ContinuousOn (fun x ↦ K i (t - x i) + ∑ j ∈ s, K j (t - x j)) U :=
        (hterm i).2.add ih.2
      simpa only [Finset.sum_cons] using And.intro hconc hcont
  exact ⟨hyU, (hsum Finset.univ).1, (hsum Finset.univ).2⟩

/-- Singularity set `X_J = {t ∈ [0, 1] | J(t) = -∞}` of an external field `J`. -/
def singularitySet (J : ℝ → EReal) : Set ℝ :=
  {t ∈ Set.Icc (0 : ℝ) 1 | J t = ⊥}

/-- Unapplied unfolding equation for `singularitySet`. -/
theorem singularitySet_def :
    singularitySet = fun J ↦ {t ∈ Set.Icc (0 : ℝ) 1 | J t = ⊥} := by rfl

@[simp, grind =]
theorem mem_singularitySet_iff {J : ℝ → EReal} {t : ℝ} :
    t ∈ singularitySet J ↔ t ∈ Set.Icc (0 : ℝ) 1 ∧ J t = ⊥ := by rfl

/-- Total singularity set `X̂(y) = {t ∈ [0, 1] | F(y, t) = -∞}` of `sumTranslates K J y`. -/
def totalSingularitySet {n : ℕ} (K : Fin n → ℝ → ℝ) (J : ℝ → EReal) (y : Fin n → ℝ) : Set ℝ :=
  {t ∈ Set.Icc (0 : ℝ) 1 | sumTranslates K J y t = ⊥}

/-- Unapplied unfolding equation for `totalSingularitySet`. -/
theorem totalSingularitySet_def {n : ℕ} :
    totalSingularitySet (n := n) =
      fun K J y ↦ {t ∈ Set.Icc (0 : ℝ) 1 | sumTranslates K J y t = ⊥} := by rfl

@[simp, grind =]
theorem mem_totalSingularitySet_iff {n : ℕ} {K : Fin n → ℝ → ℝ} {J : ℝ → EReal}
    {y : Fin n → ℝ} {t : ℝ} :
    t ∈ totalSingularitySet K J y ↔ t ∈ Set.Icc (0 : ℝ) 1 ∧ sumTranslates K J y t = ⊥ := by rfl

/-- The field singularity set `X_J` is always contained in `X̂(y)`. -/
theorem singularitySet_subset_totalSingularitySet {n : ℕ} (K : Fin n → ℝ → ℝ) (J : ℝ → EReal)
    (y : Fin n → ℝ) : singularitySet J ⊆ totalSingularitySet K J y :=
  fun _ ⟨ht, hbot⟩ ↦ ⟨ht, by simp [sumTranslates_apply, hbot]⟩

/-- For singular kernels `K_i` and `y ∈ closedSimplex n`, on `(0, 1)` the total singularity set
`X̂(y)` equals `(X_J ∪ {y_1, ..., y_n}) ∩ (0, 1)`. -/
theorem totalSingularitySet_inter_Ioo {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (J : ℝ → EReal) {y : Fin n → ℝ}
    (hy : y ∈ closedSimplex n) :
    totalSingularitySet K J y ∩ Set.Ioo 0 1 =
      (singularitySet J ∪ Set.range y) ∩ Set.Ioo 0 1 := by
  ext t
  simp only [Set.mem_inter_iff, mem_totalSingularitySet_iff, Set.mem_union,
    mem_singularitySet_iff, Set.mem_range, sumTranslates_apply, EReal.add_eq_bot_iff]
  constructor
  · rintro ⟨⟨ht01, hJbot | hpure⟩, htIoo⟩
    · exact ⟨Or.inl ⟨ht01, hJbot⟩, htIoo⟩
    · refine ⟨Or.inr ?_, htIoo⟩
      by_contra hne; push Not at hne
      exact pureSumTranslates_ne_bot_of_ne_nodes hy htIoo (fun i h ↦ hne i h.symm) hpure
  · rintro ⟨⟨ht01, hJbot⟩ | ⟨i, rfl⟩, htIoo⟩
    · exact ⟨⟨ht01, Or.inl hJbot⟩, htIoo⟩
    · refine ⟨⟨Set.Ioo_subset_Icc_self htIoo, Or.inr ?_⟩, htIoo⟩
      rw [pureSumTranslates_apply, ereal_sum_eq_bot_iff]
      exact ⟨i, Finset.mem_univ i, by simpa using (hK i).kernelExt_zero⟩

/-- If all `K_i` are singular and finite at `-1` and `1`, then `X̂(y) = X_J ∪ {y_1, ..., y_n}` on
the entire interval `[0, 1]` for `y ∈ closedSimplex n`. -/
theorem totalSingularitySet_eq {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i))
    (hfin : ∀ i, kernelExt (K i) (-1) ≠ ⊥ ∧ kernelExt (K i) 1 ≠ ⊥)
    (J : ℝ → EReal) {y : Fin n → ℝ} (hy : y ∈ closedSimplex n) :
    totalSingularitySet K J y = singularitySet J ∪ Set.range y := by
  have term_eq_bot : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin n,
      kernelExt (K i) (t - y i) = ⊥ ↔ y i = t := by
    intro t ht i
    constructor
    · intro hbot
      by_contra hne
      have hsub0 : t - y i ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have hsub_mem : t - y i ∈ Set.Icc (-1 : ℝ) 1 :=
        ⟨by linarith [(hy.1 i).2, ht.1], by linarith [(hy.1 i).1, ht.2]⟩
      rcases eq_or_lt_of_le hsub_mem.1 with heq_m1 | hgt_m1
      · exact (hfin i).1 (heq_m1 ▸ hbot)
      · rcases eq_or_lt_of_le hsub_mem.2 with heq_p1 | hlt_p1
        · exact (hfin i).2 (heq_p1 ▸ hbot)
        · rw [kernelExt_of_mem_Ioo_of_ne_zero ⟨hgt_m1, hlt_p1⟩ hsub0] at hbot
          exact EReal.coe_ne_bot _ hbot
    · rintro rfl; simpa using (hK i).kernelExt_zero
  ext t
  simp only [mem_totalSingularitySet_iff, Set.mem_union, mem_singularitySet_iff, Set.mem_range,
    sumTranslates_apply, EReal.add_eq_bot_iff, pureSumTranslates_apply, ereal_sum_eq_bot_iff,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨ht01, hJbot | ⟨i, hibot⟩⟩
    · exact Or.inl ⟨ht01, hJbot⟩
    · exact Or.inr ⟨i, (term_eq_bot t ht01 i).mp hibot⟩
  · rintro (⟨ht01, hJbot⟩ | ⟨i, rfl⟩)
    · exact ⟨ht01, Or.inl hJbot⟩
    · exact ⟨hy.1 i, Or.inr ⟨i, (term_eq_bot (y i) (hy.1 i) i).mpr rfl⟩⟩

/-- Extended-real interval maximum `m_j(y) = sup_{t ∈ I_j(y)} F(y, t)` in `EReal`. -/
noncomputable def intervalMaxEReal {n : ℕ} (K : Fin n → ℝ → ℝ) (J : ℝ → EReal) (y : Fin n → ℝ)
    (j : Fin (n + 1)) : EReal :=
  sSup (sumTranslates K J y '' nodeInterval y j)

/-- Unapplied unfolding equation for `intervalMaxEReal`. -/
theorem intervalMaxEReal_def {n : ℕ} :
    intervalMaxEReal (n := n) =
      fun K J y j ↦ sSup (sumTranslates K J y '' nodeInterval y j) := by rfl

@[simp, grind =]
theorem intervalMaxEReal_apply {n : ℕ} (K : Fin n → ℝ → ℝ) (J : ℝ → EReal) (y : Fin n → ℝ)
    (j : Fin (n + 1)) :
    intervalMaxEReal K J y j = sSup (sumTranslates K J y '' nodeInterval y j) := by rfl

/-- Real-valued interval maximum `(intervalMaxEReal K J y j).toReal`. -/
noncomputable def intervalMax {n : ℕ} (K : Fin n → ℝ → ℝ) (J : ℝ → EReal) (y : Fin n → ℝ)
    (j : Fin (n + 1)) : ℝ :=
  (intervalMaxEReal K J y j).toReal

/-- Unapplied unfolding equation for `intervalMax`. -/
theorem intervalMax_def {n : ℕ} :
    intervalMax (n := n) = fun K J y j ↦ (intervalMaxEReal K J y j).toReal := by rfl

@[simp, grind =]
theorem intervalMax_apply {n : ℕ} (K : Fin n → ℝ → ℝ) (J : ℝ → EReal) (y : Fin n → ℝ)
    (j : Fin (n + 1)) : intervalMax K J y j = (intervalMaxEReal K J y j).toReal := by rfl

/-- Overall supremum `m̄(y) = sup_{t ∈ [0, 1]} F(y, t)` in `EReal`. -/
noncomputable def maxOverInterval {n : ℕ} (K : Fin n → ℝ → ℝ) (J : ℝ → EReal) (y : Fin n → ℝ) :
    EReal :=
  sSup (sumTranslates K J y '' Set.Icc (0 : ℝ) 1)

/-- Unapplied unfolding equation for `maxOverInterval`. -/
theorem maxOverInterval_def {n : ℕ} :
    maxOverInterval (n := n) = fun K J y ↦ sSup (sumTranslates K J y '' Set.Icc (0 : ℝ) 1) := by rfl

@[simp, grind =]
theorem maxOverInterval_apply {n : ℕ} (K : Fin n → ℝ → ℝ) (J : ℝ → EReal) (y : Fin n → ℝ) :
    maxOverInterval K J y = sSup (sumTranslates K J y '' Set.Icc (0 : ℝ) 1) := by rfl

/-- For `y ∈ closedSimplex n`, `maxOverInterval K J y` is the supremum of `intervalMaxEReal K J y j`
over `j : Fin (n + 1)`. -/
theorem maxOverInterval_eq_sup_intervalMaxEReal {n : ℕ} (K : Fin n → ℝ → ℝ) (J : ℝ → EReal)
    {y : Fin n → ℝ} (hy : y ∈ closedSimplex n) :
    maxOverInterval K J y = ⨆ j : Fin (n + 1), intervalMaxEReal K J y j := by
  rw [maxOverInterval_apply, ← iUnion_nodeInterval_eq_Icc hy, Set.image_iUnion, sSup_iUnion]
  rfl

/-- For `y ∈ closedSimplex n`, kernel functions `K_i`, and an `n`-field function `J`,
`maxOverInterval K J y ≠ ⊤`. -/
theorem maxOverInterval_ne_top {n : ℕ} {K : Fin n → ℝ → ℝ} (hK : ∀ i, IsKernelFunction (K i))
    {J : ℝ → EReal} (hJ : IsFieldFunction n J) {y : Fin n → ℝ} (hy : y ∈ closedSimplex n) :
    maxOverInterval K J y ≠ ⊤ := by
  obtain ⟨MJ, hMJ⟩ := hJ.exists_upperBound
  choose MK hMK using fun i ↦ (hK i).exists_upperBound_kernelExt
  let M : ℝ := MJ + ∑ i : Fin n, MK i
  have hle : maxOverInterval K J y ≤ (M : EReal) := by
    rw [maxOverInterval_apply]
    refine sSup_le ?_
    rintro _ ⟨t, ht, rfl⟩
    have hsum_le : pureSumTranslates K y t ≤ ((∑ i : Fin n, MK i : ℝ) : EReal) := by
      rw [pureSumTranslates_apply, ereal_coe_sum]
      exact Finset.sum_le_sum fun i _ ↦ hMK i (t - y i)
        ⟨by linarith [(hy.1 i).2, ht.1], by linarith [(hy.1 i).1, ht.2]⟩
    calc J t + pureSumTranslates K y t
        ≤ (MJ : EReal) + ((∑ i : Fin n, MK i : ℝ) : EReal) := add_le_add (hMJ t ht) hsum_le
      _ = (M : EReal) := by rw [← EReal.coe_add]
  exact ne_top_of_le_ne_top (EReal.coe_ne_top M) hle

/-- For `y ∈ closedSimplex n`, kernel functions `K_i`, and an `n`-field function `J`,
each `intervalMaxEReal K J y j` is distinct from `⊤`. -/
theorem intervalMaxEReal_ne_top {n : ℕ} {K : Fin n → ℝ → ℝ} (hK : ∀ i, IsKernelFunction (K i))
    {J : ℝ → EReal} (hJ : IsFieldFunction n J) {y : Fin n → ℝ} (hy : y ∈ closedSimplex n)
    (j : Fin (n + 1)) : intervalMaxEReal K J y j ≠ ⊤ := by
  refine ne_top_of_le_ne_top (maxOverInterval_ne_top hK hJ hy) ?_
  rw [intervalMaxEReal_apply, maxOverInterval_apply]
  exact sSup_le_sSup (Set.image_mono (nodeInterval_subset_Icc hy j))

/-- Coercion of `intervalMax K J y j` back to `EReal` when `intervalMaxEReal K J y j` is finite. -/
theorem coe_intervalMax {n : ℕ} {K : Fin n → ℝ → ℝ} {J : ℝ → EReal} {y : Fin n → ℝ}
    {j : Fin (n + 1)} (hbot : intervalMaxEReal K J y j ≠ ⊥)
    (htop : intervalMaxEReal K J y j ≠ ⊤) :
    (intervalMax K J y j : EReal) = intervalMaxEReal K J y j :=
  EReal.coe_toReal htop hbot

/-- For every `y ∈ closedSimplex n` and every `n`-field function `J`, `sumTranslates K J y` is not
identically `⊥` on `[0, 1]`, so at least one subinterval maximum `intervalMaxEReal K J y j` is
different from `⊥`. -/
theorem exists_intervalMaxEReal_ne_bot {n : ℕ} (K : Fin n → ℝ → ℝ) {J : ℝ → EReal}
    (hJ : IsFieldFunction n J) {y : Fin n → ℝ} (hy : y ∈ closedSimplex n) :
    ∃ j : Fin (n + 1), intervalMaxEReal K J y j ≠ ⊥ := by
  classical
  suffices ∃ t ∈ Set.Icc (0 : ℝ) 1, sumTranslates K J y t ≠ ⊥ by
    obtain ⟨t, ht, hne⟩ := this
    rw [← iUnion_nodeInterval_eq_Icc hy, Set.mem_iUnion] at ht
    obtain ⟨j, hj⟩ := ht
    refine ⟨j, fun hbot ↦ hne ?_⟩
    rw [intervalMaxEReal_apply, sSup_eq_bot] at hbot
    exact hbot _ ⟨t, hj, rfl⟩
  let Y : Finset ℝ := Finset.univ.image y
  have hY_card : Y.card ≤ n := by
    simpa [Y] using (Finset.card_image_le (f := y) (s := Finset.univ))
  rcases hJ.2 with ⟨S, hS, hScard⟩ | ⟨⟨S, hS, hScard⟩, hend⟩
  · have hnot : ¬ S ⊆ Y := fun hsub ↦ by
      have := Finset.card_le_card hsub; omega
    obtain ⟨t, htS, htY⟩ := Finset.not_subset.mp hnot
    have ht := hS t htS
    refine ⟨t, Set.Ioo_subset_Icc_self ht.1, ?_⟩
    rw [sumTranslates_apply, ne_eq, EReal.add_eq_bot_iff, not_or]
    refine ⟨ht.2, pureSumTranslates_ne_bot_of_ne_nodes hy ht.1 fun i heq ↦ htY ?_⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.symm⟩
  · by_cases hsub : S ⊆ Y
    · have hYS : Y = S := (Finset.eq_of_subset_of_card_le hsub (hScard ▸ hY_card)).symm
      have hy_Ioo : ∀ i : Fin n, y i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦ by
        have hmem : y i ∈ S := hYS ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
        exact (hS (y i) hmem).1
      rcases hend with h0 | h1
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        rw [sumTranslates_apply, ne_eq, EReal.add_eq_bot_iff, not_or]
        refine ⟨h0, ?_⟩
        rw [pureSumTranslates_eq_coe_of_sub_mem_Ioo
          (fun i ↦ ⟨by linarith [(hy_Ioo i).2], by linarith [(hy_Ioo i).1]⟩)
          (fun i ↦ (hy_Ioo i).1.ne)]
        exact EReal.coe_ne_bot _
      · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        rw [sumTranslates_apply, ne_eq, EReal.add_eq_bot_iff, not_or]
        refine ⟨h1, ?_⟩
        rw [pureSumTranslates_eq_coe_of_sub_mem_Ioo
          (fun i ↦ ⟨by linarith [(hy_Ioo i).2], by linarith [(hy_Ioo i).1]⟩)
          (fun i ↦ (hy_Ioo i).2.ne')]
        exact EReal.coe_ne_bot _
    · obtain ⟨t, htS, htY⟩ := Finset.not_subset.mp hsub
      have ht := hS t htS
      refine ⟨t, Set.Ioo_subset_Icc_self ht.1, ?_⟩
      rw [sumTranslates_apply, ne_eq, EReal.add_eq_bot_iff, not_or]
      refine ⟨ht.2, pureSumTranslates_ne_bot_of_ne_nodes hy ht.1 fun i heq ↦ htY ?_⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.symm⟩

/-- For every `y ∈ closedSimplex n` and every `n`-field function `J`,
`maxOverInterval K J y ≠ ⊥`. -/
theorem maxOverInterval_ne_bot {n : ℕ} (K : Fin n → ℝ → ℝ) {J : ℝ → EReal}
    (hJ : IsFieldFunction n J) {y : Fin n → ℝ} (hy : y ∈ closedSimplex n) :
    maxOverInterval K J y ≠ ⊥ := by
  obtain ⟨j, hj⟩ := exists_intervalMaxEReal_ne_bot K hJ hy
  intro hbot
  rw [maxOverInterval_eq_sup_intervalMaxEReal K J hy, iSup_eq_bot] at hbot
  exact hj (hbot j)

/-- The regularity set `Y = {y ∈ S_n | ∀ j, m_j(y) ≠ -∞}` of non-singular interior node systems. -/
def regularitySet {n : ℕ} (K : Fin n → ℝ → ℝ) (J : ℝ → EReal) : Set (Fin n → ℝ) :=
  {y ∈ openSimplex n | ∀ j : Fin (n + 1), intervalMaxEReal K J y j ≠ ⊥}

/-- Unapplied unfolding equation for `regularitySet`. -/
theorem regularitySet_def {n : ℕ} :
    regularitySet (n := n) =
      fun K J ↦ {y ∈ openSimplex n | ∀ j : Fin (n + 1), intervalMaxEReal K J y j ≠ ⊥} := by rfl

@[simp, grind =]
theorem mem_regularitySet_iff {n : ℕ} {K : Fin n → ℝ → ℝ} {J : ℝ → EReal} {y : Fin n → ℝ} :
    y ∈ regularitySet K J ↔
      y ∈ openSimplex n ∧ ∀ j : Fin (n + 1), intervalMaxEReal K J y j ≠ ⊥ := by rfl

/-- Kernel-independent set-theoretic regularity set
`Y_n(X) = {y ∈ S_n | ∀ j, ¬ (relIntIcc (I_j(y)) ⊆ X)}`. -/
def regularitySetOfSet (n : ℕ) (X : Set ℝ) : Set (Fin n → ℝ) :=
  {y ∈ openSimplex n | ∀ j : Fin (n + 1), ¬ (relIntIcc (nodeInterval y j) ⊆ X)}

/-- Unapplied unfolding equation for `regularitySetOfSet`. -/
theorem regularitySetOfSet_def :
    regularitySetOfSet = fun n X ↦
      {y ∈ openSimplex n | ∀ j : Fin (n + 1), ¬ (relIntIcc (nodeInterval y j) ⊆ X)} := by rfl

@[simp, grind =]
theorem mem_regularitySetOfSet_iff {n : ℕ} {X : Set ℝ} {y : Fin n → ℝ} :
    y ∈ regularitySetOfSet n X ↔
      y ∈ openSimplex n ∧ ∀ j : Fin (n + 1), ¬ (relIntIcc (nodeInterval y j) ⊆ X) := by rfl

/-- For `y ∈ openSimplex n` and singular kernels `K_i`, `m_j(y) = -∞` holds if and only if
`relIntIcc (I_j(y)) ⊆ singularitySet J`. -/
theorem intervalMaxEReal_eq_bot_iff_relIntIcc_subset {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (J : ℝ → EReal) {y : Fin n → ℝ}
    (hy : y ∈ openSimplex n) (j : Fin (n + 1)) :
    intervalMaxEReal K J y j = ⊥ ↔ relIntIcc (nodeInterval y j) ⊆ singularitySet J := by
  have hyc := openSimplex_subset_closedSimplex n hy
  rw [intervalMaxEReal_apply, sSup_eq_bot]
  constructor
  · intro hbot t ht
    have htI : t ∈ nodeInterval y j := relIntIcc_subset _ ht
    have hsum : sumTranslates K J y t = ⊥ := hbot _ ⟨t, htI, rfl⟩
    rw [sumTranslates_apply, EReal.add_eq_bot_iff] at hsum
    refine ⟨nodeInterval_subset_Icc hyc j htI, hsum.resolve_right ?_⟩
    rw [pureSumTranslates_eq_coe_of_sub_mem_Ioo]
    · exact EReal.coe_ne_bot _
    · intro i
      have ht01 := nodeInterval_subset_Icc hyc j htI
      exact ⟨by linarith [(hy.1 i).2, ht01.1], by linarith [(hy.1 i).1, ht01.2]⟩
    · exact fun i heq ↦ not_mem_relIntIcc_nodeInterval_node hy j i (heq ▸ ht)
  · rintro hsub _ ⟨t, htI, rfl⟩
    by_cases ht_rel : t ∈ relIntIcc (nodeInterval y j)
    · rw [sumTranslates_apply, (hsub ht_rel).2, EReal.bot_add]
    · have hex_node : ∃ i : Fin n, y i = t := by
        rw [relIntIcc_nodeInterval_eq hy j, Set.mem_ofPred_eq, not_and] at ht_rel
        have hnot := ht_rel htI
        rw [not_and_or, Classical.not_imp, Classical.not_imp] at hnot
        rw [mem_nodeInterval_iff] at htI
        rcases hnot with ⟨ha_pos, hle_a⟩ | ⟨hb_lt1, hge_b⟩
        · have heq_a : t = extNode y j.castSucc := le_antisymm (not_lt.mp hle_a) htI.1
          have hj0 : j.1 ≠ 0 := fun h ↦ by
            have hcs : j.castSucc = 0 := Fin.ext h
            rw [hcs, extNode_zero] at ha_pos; exact lt_irrefl 0 ha_pos
          let i : Fin n := ⟨j.1 - 1, by omega⟩
          have hcs : j.castSucc = i.castSucc.succ := Fin.ext (by simp [i]; omega)
          exact ⟨i, by rw [heq_a, hcs, extNode_succ_castSucc]⟩
        · have heq_b : t = extNode y j.succ := le_antisymm htI.2 (not_lt.mp hge_b)
          have hj_lt : j.1 < n := by
            by_contra hc
            have hjn : j.1 = n := by omega
            have hsc : j.succ = Fin.last (n + 1) := Fin.ext (by simp [hjn])
            rw [hsc, extNode_last] at hb_lt1; exact lt_irrefl 1 hb_lt1
          refine ⟨⟨j.1, hj_lt⟩, ?_⟩
          have hsc : j.succ = (⟨j.1, hj_lt⟩ : Fin n).castSucc.succ := Fin.ext (by simp)
          rw [heq_b, hsc, extNode_succ_castSucc]
      obtain ⟨i, rfl⟩ := hex_node
      rw [sumTranslates_apply, EReal.add_eq_bot_iff]
      right
      rw [pureSumTranslates_apply, ereal_sum_eq_bot_iff]
      exact ⟨i, Finset.mem_univ i, by simpa using (hK i).kernelExt_zero⟩

/-- When all kernels `K_i` are singular, `regularitySet K J` coincides with
`regularitySetOfSet n (singularitySet J)` and depends only on `singularitySet J`. -/
theorem regularitySet_eq_regularitySetOfSet {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (J : ℝ → EReal) :
    regularitySet K J = regularitySetOfSet n (singularitySet J) := by
  ext y
  simp only [mem_regularitySet_iff, mem_regularitySetOfSet_iff]
  refine and_congr_right fun hy ↦ forall_congr' fun j ↦ ?_
  rw [ne_eq, intervalMaxEReal_eq_bot_iff_relIntIcc_subset hK J hy j]

/-- For every external `n`-field function `J`, `regularitySetOfSet n (singularitySet J)` is
nonempty. -/
theorem regularitySetOfSet_nonempty {n : ℕ} {J : ℝ → EReal} (hJ : IsFieldFunction n J) :
    (regularitySetOfSet n (singularitySet J)).Nonempty := by
  classical
  have hex_finset : ∃ T : Finset ℝ,
      (∀ t ∈ T, t ∈ Set.Icc (0 : ℝ) 1 ∧ J t ≠ ⊥) ∧ T.card = n + 1 := by
    rcases hJ.2 with ⟨S, hS, hcard⟩ | ⟨⟨S, hS, hcard⟩, h0 | h1⟩
    · exact ⟨S, fun t ht ↦ ⟨Set.Ioo_subset_Icc_self (hS t ht).1, (hS t ht).2⟩, hcard⟩
    · have h0S : (0 : ℝ) ∉ S := fun hm ↦ (hS 0 hm).1.1.ne rfl
      refine ⟨insert 0 S, fun t ht ↦ ?_, by rw [Finset.card_insert_of_notMem h0S, hcard]⟩
      rcases Finset.mem_insert.mp ht with rfl | htS
      · exact ⟨⟨le_rfl, zero_le_one⟩, h0⟩
      · exact ⟨Set.Ioo_subset_Icc_self (hS t htS).1, (hS t htS).2⟩
    · have h1S : (1 : ℝ) ∉ S := fun hm ↦ (hS 1 hm).1.2.ne rfl
      refine ⟨insert 1 S, fun t ht ↦ ?_, by rw [Finset.card_insert_of_notMem h1S, hcard]⟩
      rcases Finset.mem_insert.mp ht with rfl | htS
      · exact ⟨⟨zero_le_one, le_rfl⟩, h1⟩
      · exact ⟨Set.Ioo_subset_Icc_self (hS t htS).1, (hS t htS).2⟩
  obtain ⟨T, hT, hTcard⟩ := hex_finset
  let τ : Fin (n + 1) ↪o ℝ := T.orderEmbOfFin hTcard
  have hτ_mem : ∀ j : Fin (n + 1), τ j ∈ Set.Icc (0 : ℝ) 1 ∧ J (τ j) ≠ ⊥ :=
    fun j ↦ hT (τ j) (Finset.orderEmbOfFin_mem T hTcard j)
  let y : Fin n → ℝ := fun i ↦ (τ i.castSucc + τ i.succ) / 2
  have hy : y ∈ openSimplex n := by
    refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i k hik ↦ ?_⟩
    · have hlt := τ.strictMono (Fin.castSucc_lt_succ (i := i))
      have h0 := (hτ_mem i.castSucc).1.1
      dsimp only [y]; linarith
    · have hlt := τ.strictMono (Fin.castSucc_lt_succ (i := i))
      have h1 := (hτ_mem i.succ).1.2
      dsimp only [y]; linarith
    · have h1 := τ.strictMono (Fin.castSucc_lt_succ (i := i))
      have h2 := τ.strictMono (Fin.castSucc_lt_succ (i := k))
      have hmid : τ i.succ ≤ τ k.castSucc := τ.monotone (Fin.succ_le_castSucc_iff.mpr hik)
      dsimp only [y]; linarith
  refine ⟨y, hy, fun j hsub ↦ (hτ_mem j).2 ?_⟩
  suffices τ j ∈ relIntIcc (nodeInterval y j) from (hsub this).2
  rw [relIntIcc_nodeInterval_eq hy j, Set.mem_ofPred_eq, mem_nodeInterval_iff]
  have hleft : (extNode y j.castSucc = 0 ∧ 0 ≤ τ j) ∨ extNode y j.castSucc < τ j := by
    by_cases hj0 : j.1 = 0
    · have hcs : j.castSucc = 0 := Fin.ext hj0
      exact Or.inl ⟨by simp [hcs], (hτ_mem j).1.1⟩
    · right
      let i : Fin n := ⟨j.1 - 1, by omega⟩
      have hcs : j.castSucc = i.castSucc.succ := Fin.ext (by simp [i]; omega)
      have hisucc : i.succ = j := Fin.ext (by simp [i]; omega)
      rw [hcs, extNode_succ_castSucc]
      have hlt : τ i.castSucc < τ i.succ := τ.strictMono (Fin.castSucc_lt_succ (i := i))
      have heq_τ : τ i.succ = τ j := congrArg τ hisucc
      dsimp only [y]; linarith
  have hright : (extNode y j.succ = 1 ∧ τ j ≤ 1) ∨ τ j < extNode y j.succ := by
    by_cases hjn : j.1 = n
    · have hsc : j.succ = Fin.last (n + 1) := Fin.ext (by simp [hjn])
      exact Or.inl ⟨by simp [hsc], (hτ_mem j).1.2⟩
    · right
      let i : Fin n := ⟨j.1, by omega⟩
      have hsc : j.succ = i.castSucc.succ := Fin.ext (by simp [i])
      have hics : i.castSucc = j := Fin.ext rfl
      rw [hsc, extNode_succ_castSucc]
      have hlt : τ i.castSucc < τ i.succ := τ.strictMono (Fin.castSucc_lt_succ (i := i))
      have heq_τ : τ i.castSucc = τ j := congrArg τ hics
      dsimp only [y]; linarith
  refine ⟨⟨?_, ?_⟩, fun ha ↦ ?_, fun hb ↦ ?_⟩
  · rcases hleft with ⟨h0, hge⟩ | hlt <;> linarith
  · rcases hright with ⟨h1, hle⟩ | hlt <;> linarith
  · rcases hleft with ⟨h0, _⟩ | hlt
    · linarith
    · exact hlt
  · rcases hright with ⟨h1, _⟩ | hlt
    · linarith
    · exact hlt

/-- For every external `n`-field function `J` and any tuple of functions `K : Fin n → ℝ → ℝ`,
the regularity set `regularitySet K J` is nonempty. -/
theorem regularitySet_nonempty {n : ℕ} {K : Fin n → ℝ → ℝ} {J : ℝ → EReal}
    (hJ : IsFieldFunction n J) : (regularitySet K J).Nonempty := by
  obtain ⟨y, hy, hns⟩ := regularitySetOfSet_nonempty hJ
  have hyc := openSimplex_subset_closedSimplex n hy
  refine ⟨y, hy, fun j hbot ↦ hns j fun t ht ↦ ?_⟩
  have htI : t ∈ nodeInterval y j := relIntIcc_subset _ ht
  have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := nodeInterval_subset_Icc hyc j htI
  rw [intervalMaxEReal_apply, sSup_eq_bot] at hbot
  have hsum : sumTranslates K J y t = ⊥ := hbot _ ⟨t, htI, rfl⟩
  rw [sumTranslates_apply, EReal.add_eq_bot_iff] at hsum
  refine ⟨ht01, hsum.resolve_right ?_⟩
  have hmem : ∀ i, t - y i ∈ Set.Ioo (-1 : ℝ) 1 :=
    fun i ↦ ⟨by linarith [(hy.1 i).2, ht01.1], by linarith [(hy.1 i).1, ht01.2]⟩
  have hne : ∀ i, t ≠ y i := fun i heq ↦
    not_mem_relIntIcc_nodeInterval_node hy j i (heq ▸ ht)
  rw [pureSumTranslates_eq_coe_of_sub_mem_Ioo hmem hne]
  exact EReal.coe_ne_bot _

/-! ### Difference domain and difference function -/

/-- Maximal domain `𝒟_Φ` on `closedSimplex n` where no two adjacent interval maxima are
simultaneously `-∞`. -/
def diffDomain {n : ℕ} (K : Fin n → ℝ → ℝ) (J : ℝ → EReal) : Set (Fin n → ℝ) :=
  {w ∈ closedSimplex n |
    ∀ i : Fin n, intervalMaxEReal K J w i.succ ≠ ⊥ ∨ intervalMaxEReal K J w i.castSucc ≠ ⊥}

/-- Unapplied unfolding equation for `diffDomain`. -/
theorem diffDomain_def {n : ℕ} :
    diffDomain (n := n) = fun K J ↦
      {w ∈ closedSimplex n |
        ∀ i : Fin n,
          intervalMaxEReal K J w i.succ ≠ ⊥ ∨ intervalMaxEReal K J w i.castSucc ≠ ⊥} := by rfl

@[simp, grind =]
theorem mem_diffDomain_iff {n : ℕ} {K : Fin n → ℝ → ℝ} {J : ℝ → EReal} {w : Fin n → ℝ} :
    w ∈ diffDomain K J ↔ w ∈ closedSimplex n ∧
      ∀ i : Fin n, intervalMaxEReal K J w i.succ ≠ ⊥ ∨ intervalMaxEReal K J w i.castSucc ≠ ⊥ := by
  rfl

/-- Every point of `regularitySet K J` belongs to `diffDomain K J`. -/
theorem regularitySet_subset_diffDomain {n : ℕ} (K : Fin n → ℝ → ℝ) (J : ℝ → EReal) :
    regularitySet K J ⊆ diffDomain K J :=
  fun _ ⟨hy, hj⟩ ↦ ⟨openSimplex_subset_closedSimplex n hy, fun i ↦ Or.inl (hj i.succ)⟩

/-- Extended-real interval maxima difference function
`Φ(w)_i = m_{i+1}(w) - m_i(w) ∈ [-∞, +∞]`. -/
noncomputable def diffFunEReal {n : ℕ} (K : Fin n → ℝ → ℝ) (J : ℝ → EReal) (w : Fin n → ℝ)
    (i : Fin n) : EReal :=
  intervalMaxEReal K J w i.succ - intervalMaxEReal K J w i.castSucc

/-- Unapplied unfolding equation for `diffFunEReal`. -/
theorem diffFunEReal_def {n : ℕ} :
    diffFunEReal (n := n) = fun K J w i ↦
      intervalMaxEReal K J w i.succ - intervalMaxEReal K J w i.castSucc := by rfl

@[simp, grind =]
theorem diffFunEReal_apply {n : ℕ} (K : Fin n → ℝ → ℝ) (J : ℝ → EReal) (w : Fin n → ℝ)
    (i : Fin n) :
    diffFunEReal K J w i = intervalMaxEReal K J w i.succ - intervalMaxEReal K J w i.castSucc := by
  rfl

/-- Real-valued interval maxima difference function `Φ(x) : Fin n → ℝ` on `regularitySet K J`. -/
noncomputable def diffFun {n : ℕ} (K : Fin n → ℝ → ℝ) (J : ℝ → EReal) (x : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  intervalMax K J x i.succ - intervalMax K J x i.castSucc

/-- Unapplied unfolding equation for `diffFun`. -/
theorem diffFun_def {n : ℕ} :
    diffFun (n := n) = fun K J x i ↦
      intervalMax K J x i.succ - intervalMax K J x i.castSucc := by rfl

@[simp, grind =]
theorem diffFun_apply {n : ℕ} (K : Fin n → ℝ → ℝ) (J : ℝ → EReal) (x : Fin n → ℝ)
    (i : Fin n) :
    diffFun K J x i = intervalMax K J x i.succ - intervalMax K J x i.castSucc := by rfl

/-- On `regularitySet K J`, the real difference function `diffFun K J x` agrees after coercion
with `diffFunEReal K J x`. -/
theorem coe_diffFun_of_mem_regularitySet {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ k, IsKernelFunction (K k)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    {x : Fin n → ℝ} (hx : x ∈ regularitySet K J) (i : Fin n) :
    (diffFun K J x i : EReal) = diffFunEReal K J x i := by
  have hxc := openSimplex_subset_closedSimplex n hx.1
  rw [diffFun_apply, EReal.coe_sub, diffFunEReal_apply,
    coe_intervalMax (hx.2 i.succ) (intervalMaxEReal_ne_top hK hJ hxc i.succ),
    coe_intervalMax (hx.2 i.castSucc) (intervalMaxEReal_ne_top hK hJ hxc i.castSucc)]

end Papers.arxiv_2112_11029
