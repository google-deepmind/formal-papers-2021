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
# `Cis_2` on Paths

Refined, bivariate, and univariate polynomial profiles, total position counts, formal disproof of
the `n = 2` univariate table typo, recurrences for `n ≥ 4`, and generating functions for `Cis_2`
played on path graphs `P_n`, following Section 3.3 of *The Polynomial Profile of Distance Games on
Paths and Cycles* (Svenja Huntemann and Lexi A. Nash, `arXiv:2111.09349v1`), under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2111_09349

/-! ### 1. Power-Series and Filter-Casting Helpers -/

section Helpers

private lemma sum_filter_zero_cast {a b : ℕ} [NeZero a] [NeZero b] (h : a = b)
    (G : DistanceGame) (c : Option Player) :
    (∑ f ∈ (legalColorings G (SimpleGraph.pathGraph a)).filter (fun f ↦ f 0 = c),
      refinedColoringWeight f) =
      ∑ f ∈ (legalColorings G (SimpleGraph.pathGraph b)).filter (fun f ↦ f 0 = c),
        refinedColoringWeight f := by
  subst h; rfl

private lemma sum_filter_zero_one_cast {a b : ℕ} [NeZero a] [NeZero b] (h : a = b)
    (G : DistanceGame) (c₀ c₁ : Option Player) :
    (∑ f ∈ (legalColorings G (SimpleGraph.pathGraph a)).filter
        (fun f ↦ f 0 = c₀ ∧ f 1 = c₁),
      refinedColoringWeight f) =
      ∑ f ∈ (legalColorings G (SimpleGraph.pathGraph b)).filter
        (fun f ↦ f 0 = c₀ ∧ f 1 = c₁),
        refinedColoringWeight f := by
  subst h; rfl

private lemma coeff_X_pow_mul_eq {R : Type*} [Semiring R] (d n : ℕ) (p : PowerSeries R) :
    PowerSeries.coeff n (PowerSeries.X ^ d * p) =
      if d ≤ n then PowerSeries.coeff (n - d) p else 0 := by
  split_ifs with h
  · nth_rw 1 [← Nat.sub_add_cancel h]
    rw [PowerSeries.coeff_X_pow_mul]
  · rw [PowerSeries.coeff_mul, Finset.sum_eq_zero]
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_antidiagonal] at hab
    rw [PowerSeries.coeff_X_pow]
    split_ifs with ha
    · omega
    · simp

private lemma coeff_C_mul_X_pow_mul {R : Type*} [CommRing R] (a : R) (d n : ℕ)
    (p : PowerSeries R) :
    PowerSeries.coeff n (PowerSeries.C a * PowerSeries.X ^ d * p) =
      if d ≤ n then a * PowerSeries.coeff (n - d) p else 0 := by
  rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_eq]
  split_ifs <;> simp

private lemma coeff_C_mul_X_mul {R : Type*} [CommRing R] (a : R) (n : ℕ) (p : PowerSeries R) :
    PowerSeries.coeff n (PowerSeries.C a * PowerSeries.X * p) =
      if 1 ≤ n then a * PowerSeries.coeff (n - 1) p else 0 := by
  simpa only [pow_one] using coeff_C_mul_X_pow_mul a 1 n p

end Helpers

/-! ### 2. `Cis_2` on Paths: Refined and `Tab:initialCis2` Initial Cases (`n = 0, 1, 2, 3`) -/

section InitialCases

private lemma fin_cons_none_mem_cis2_iff {m : ℕ} (g : Fin m → Option Player) :
    Fin.cons none g ∈ legalColorings cis2Game (SimpleGraph.pathGraph (m + 1)) ↔
      g ∈ legalColorings cis2Game (SimpleGraph.pathGraph m) := by
  simp only [mem_legalColorings, isLegalColoring_cis2_path_iff]
  refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ ?_⟩
  · simpa using h i.succ j.succ (by simp [Fin.val_succ, hij])
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · exact Or.inl rfl
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · simp only [Fin.val_succ, Fin.val_zero] at hij; omega
      · exact h i' j' (by simp only [Fin.val_succ] at hij; omega)

private lemma cis2_path_filter_head_none (m : ℕ) :
    (∑ f ∈ (legalColorings cis2Game (SimpleGraph.pathGraph (m + 1))).filter
        (fun f ↦ f 0 = none), refinedColoringWeight f) =
      varE * refinedProfile cis2Game (SimpleGraph.pathGraph m) := by
  rw [sum_filter_finCons_refinedColoringWeight _ _ _ fin_cons_none_mem_cis2_iff,
    ← refinedProfile_eq_sum_refinedColoringWeight, varE_def]

private lemma legalColorings_cis2_path_two :
    legalColorings cis2Game (SimpleGraph.pathGraph 2) = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  intro f
  rw [mem_legalColorings, isLegalColoring_cis2_path_iff]
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  omega

private lemma cis2_path_three_filter_head_some (p : Player) :
    (∑ f ∈ (legalColorings cis2Game (SimpleGraph.pathGraph 3)).filter
        (fun f ↦ f 0 = some p), refinedColoringWeight f) =
      MvPolynomial.X (some p) * varE * (varE + rVarX + rVarY) := by
  have hbij :
      (∑ f ∈ (legalColorings cis2Game (SimpleGraph.pathGraph 3)).filter
          (fun f ↦ f 0 = some p), refinedColoringWeight f) =
        ∑ c ∈ (Finset.univ : Finset (Option Player)),
          MvPolynomial.X (some p) * varE * MvPolynomial.X c := by
    refine Finset.sum_bij (fun f _ ↦ f 1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro f₁ hf₁ f₂ hf₂ h1
      simp only [Finset.mem_filter, mem_legalColorings,
        isLegalColoring_cis2_path_iff] at hf₁ hf₂
      have h2₁ : f₁ 2 = none := by
        rcases hf₁.1 0 2 (by decide) with h | h
        · simp [hf₁.2] at h
        · exact h
      have h2₂ : f₂ 2 = none := by
        rcases hf₂.1 0 2 (by decide) with h | h
        · simp [hf₂.2] at h
        · exact h
      funext i
      fin_cases i
      · exact hf₁.2.trans hf₂.2.symm
      · exact h1
      · exact h2₁.trans h2₂.symm
    · intro c _
      refine ⟨Fin.cons (some p) (Fin.cons c (Fin.cons none Fin.elim0)), ?_, rfl⟩
      simp only [Finset.mem_filter, mem_legalColorings, isLegalColoring_cis2_path_iff]
      refine ⟨fun i j hij ↦ ?_, rfl⟩
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      rfl
    · intro f hf
      simp only [Finset.mem_filter, mem_legalColorings, isLegalColoring_cis2_path_iff] at hf
      have h2 : f 2 = none := by
        rcases hf.1 0 2 (by decide) with h | h
        · simp [hf.2] at h
        · exact h
      rw [refinedColoringWeight_def, Fin.prod_univ_three, hf.2, h2, ← varE_def]
      ring
  rw [hbij, ← Finset.mul_sum, Option.sum_player, ← varE_def, ← rVarX_def, ← rVarY_def]

/-- Refined polynomial profile for `Cis_2` on `P_0`. -/
theorem cis2_path_0_refined :
    refinedProfile cis2Game (SimpleGraph.pathGraph 0) = 1 := by
  simp

/-- Table `Tab:initialCis2`, row `n = 0`: bivariate profile. -/
theorem cis2_path_0_profile :
    polynomialProfile cis2Game (SimpleGraph.pathGraph 0) = 1 := by
  simp

/-- Table `Tab:initialCis2`, row `n = 0`: univariate profile. -/
theorem cis2_path_0_univariate :
    univariateProfile cis2Game (SimpleGraph.pathGraph 0) = 1 := by
  rw [univariateProfile_eq_map, cis2_path_0_profile, map_one]

/-- Table `Tab:initialCis2`, row `n = 0`: total positions. -/
theorem cis2_path_0_total :
    totalPositions cis2Game (SimpleGraph.pathGraph 0) = 1 := by
  simp

/-- Refined polynomial profile for `Cis_2` on `P_1`. -/
theorem cis2_path_1_refined :
    refinedProfile cis2Game (SimpleGraph.pathGraph 1) = varE + rVarX + rVarY := by
  simp

/-- Table `Tab:initialCis2`, row `n = 1`: bivariate profile. -/
theorem cis2_path_1_profile :
    polynomialProfile cis2Game (SimpleGraph.pathGraph 1) = 1 + varX + varY := by
  simp

/-- Table `Tab:initialCis2`, row `n = 1`: univariate profile. -/
theorem cis2_path_1_univariate :
    univariateProfile cis2Game (SimpleGraph.pathGraph 1) = 1 + 2 * Polynomial.X := by
  rw [univariateProfile_eq_map, cis2_path_1_profile]
  simp only [map_add, map_one, bivariateToUnivariate_varX, bivariateToUnivariate_varY]
  ring

/-- Table `Tab:initialCis2`, row `n = 1`: total positions. -/
theorem cis2_path_1_total :
    totalPositions cis2Game (SimpleGraph.pathGraph 1) = 3 := by
  simp

/-- Refined polynomial profile for `Cis_2` on `P_2`: every coloring on `P_2` is legal for
`Cis_2`, giving `(e + x + y)^2`. -/
theorem cis2_path_2_refined :
    refinedProfile cis2Game (SimpleGraph.pathGraph 2) = (varE + rVarX + rVarY) ^ 2 := by
  rw [refinedProfile_eq_sum_refinedColoringWeight, legalColorings_cis2_path_two]
  have heq : (∑ f : Fin 2 → Option Player, refinedColoringWeight f) =
      ∑ p : Option Player × (Fin 1 → Option Player),
        refinedColoringWeight (Fin.cons p.1 p.2) :=
    (Fintype.sum_equiv (finConsEquiv 1) (fun p ↦ refinedColoringWeight (Fin.cons p.1 p.2))
      refinedColoringWeight fun _ ↦ by simp [finConsEquiv_apply]).symm
  rw [heq, Fintype.sum_prod_type]
  simp only [refinedColoringWeight_cons, ← Finset.mul_sum, ← Finset.sum_mul]
  have h1 : (∑ g : Fin 1 → Option Player, refinedColoringWeight g) = varE + rVarX + rVarY := by
    have heq1 : (∑ g : Fin 1 → Option Player, refinedColoringWeight g) =
        refinedProfile cis2Game (SimpleGraph.pathGraph 1) := by
      rw [refinedProfile_eq_sum_refinedColoringWeight]
      congr 1
      exact (Finset.eq_univ_iff_forall.mpr fun _ ↦ by simp).symm
    rw [heq1, refinedProfile_fin_one]
  have h0 : (∑ a : Option Player, MvPolynomial.X a : MvPolynomial (Option Player) ℤ) =
      varE + rVarX + rVarY := by
    rw [Option.sum_player, ← varE_def, ← rVarX_def, ← rVarY_def]
  rw [h1, h0, sq]

/-- Table `Tab:initialCis2`, row `n = 2`: bivariate profile. -/
theorem cis2_path_2_profile :
    polynomialProfile cis2Game (SimpleGraph.pathGraph 2) =
      1 + 2 * varX + 2 * varY + varX ^ 2 + varY ^ 2 + 2 * varX * varY := by
  rw [← dropEmpty_refinedProfile, cis2_path_2_refined]
  simp only [map_pow, map_add, dropEmpty_varE, dropEmpty_rVarX, dropEmpty_rVarY]
  ring

/-- Table `Tab:initialCis2`, row `n = 2`: univariate profile. -/
theorem cis2_path_2_univariate :
    univariateProfile cis2Game (SimpleGraph.pathGraph 2) =
      1 + 4 * Polynomial.X + 4 * Polynomial.X ^ 2 := by
  rw [univariateProfile_eq_map, cis2_path_2_profile]
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat, bivariateToUnivariate_varX,
    bivariateToUnivariate_varY]
  ring

/-- Table `Tab:initialCis2`, row `n = 2`: total positions. -/
theorem cis2_path_2_total :
    totalPositions cis2Game (SimpleGraph.pathGraph 2) = 9 := by
  have hz : (totalPositions cis2Game (SimpleGraph.pathGraph 2) : ℤ) = (9 : ℕ) := by
    rw [totalPositions_eq_eval_one, cis2_path_2_univariate]
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_pow]
    norm_num
  exact Int.ofNat.inj hz

/-- Disproof of the literal `n = 2` univariate entry `1 + 4x + 3x^2` in `Tab:initialCis2`
(`Paperv2.tex:486`), whose correct value is `1 + 4x + 4x^2`. -/
theorem cis2_path_2_univariate_literal_false :
    univariateProfile cis2Game (SimpleGraph.pathGraph 2) ≠
      1 + 4 * Polynomial.X + 3 * Polynomial.X ^ 2 := by
  intro h
  have he := congrArg (Polynomial.eval 1) h
  rw [cis2_path_2_univariate] at he
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_pow] at he
  norm_num at he

/-- Refined polynomial profile for `Cis_2` on `P_3`. -/
theorem cis2_path_3_refined :
    refinedProfile cis2Game (SimpleGraph.pathGraph 3) =
      varE * (varE + rVarX + rVarY) ^ 2 + (rVarX + rVarY) * varE * (varE + rVarX + rVarY) := by
  rw [refinedProfile_eq_sum_refinedColoringWeight, sum_colorings_split_vertex _ (0 : Fin 3),
    cis2_path_filter_head_none 2, cis2_path_2_refined,
    cis2_path_three_filter_head_some .left, cis2_path_three_filter_head_some .right,
    ← rVarX_def, ← rVarY_def]
  ring

/-- Table `Tab:initialCis2`, row `n = 3`: bivariate profile. -/
theorem cis2_path_3_profile :
    polynomialProfile cis2Game (SimpleGraph.pathGraph 3) =
      1 + 3 * varX + 3 * varY + 2 * varX ^ 2 + 2 * varY ^ 2 + 4 * varX * varY := by
  rw [← dropEmpty_refinedProfile, cis2_path_3_refined]
  simp only [map_add, map_mul, map_pow, dropEmpty_varE, dropEmpty_rVarX, dropEmpty_rVarY]
  ring

/-- Table `Tab:initialCis2`, row `n = 3`: univariate profile. -/
theorem cis2_path_3_univariate :
    univariateProfile cis2Game (SimpleGraph.pathGraph 3) =
      1 + 6 * Polynomial.X + 8 * Polynomial.X ^ 2 := by
  rw [univariateProfile_eq_map, cis2_path_3_profile]
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat, bivariateToUnivariate_varX,
    bivariateToUnivariate_varY]
  ring

/-- Table `Tab:initialCis2`, row `n = 3`: total positions. -/
theorem cis2_path_3_total :
    totalPositions cis2Game (SimpleGraph.pathGraph 3) = 15 := by
  have hz : (totalPositions cis2Game (SimpleGraph.pathGraph 3) : ℤ) = (15 : ℕ) := by
    rw [totalPositions_eq_eval_one, cis2_path_3_univariate]
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_pow]
    norm_num
  exact Int.ofNat.inj hz

end InitialCases

/-! ### 3. Recurrences for `n ≥ 4` -/

section Recurrence

private def cis2Prefix3 (p : Player) : Fin 3 → Option Player :=
  Fin.cons (some p) (Fin.cons none (Fin.cons none Fin.elim0))

private lemma refinedColoringWeight_cis2Prefix3 (p : Player) :
    refinedColoringWeight (cis2Prefix3 p) = MvPolynomial.X (some p) * varE ^ 2 := by
  rw [cis2Prefix3, refinedColoringWeight_cons, refinedColoringWeight_cons,
    refinedColoringWeight_cons, refinedColoringWeight_def, Fin.prod_univ_zero, varE_def]
  ring

private lemma fin_append_cis2Prefix3_mem_iff (m : ℕ) (p : Player) (g : Fin m → Option Player) :
    Fin.append (cis2Prefix3 p) g ∈
        legalColorings cis2Game (SimpleGraph.pathGraph (3 + m)) ↔
      g ∈ legalColorings cis2Game (SimpleGraph.pathGraph m) := by
  simp only [mem_legalColorings, isLegalColoring_cis2_path_iff]
  refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ ?_⟩
  · have h' := h (Fin.natAdd 3 i) (Fin.natAdd 3 j) (by simp [Fin.val_natAdd]; omega)
    simpa [Fin.append_right] using h'
  · revert hij
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
      refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · intro hij
      fin_cases i₁ <;> fin_cases j₁ <;> simp [Fin.append_left, cis2Prefix3] at hij ⊢
      rfl
    · intro hij
      fin_cases i₁
      · simp [Fin.val_castAdd, Fin.val_natAdd] at hij; omega
      · exact Or.inl (by simp [Fin.append_left]; rfl)
      · exact Or.inl (by simp [Fin.append_left]; rfl)
    · intro hij
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hij
      have hj := j₁.isLt
      omega
    · intro hij
      simp only [Fin.append_right]
      exact h i₂ j₂ (by simp only [Fin.val_natAdd] at hij; omega)

private lemma cis2_path_filter_head_some_none (m : ℕ) (p : Player) :
    (∑ f ∈ (legalColorings cis2Game (SimpleGraph.pathGraph (3 + m))).filter
        (fun f ↦ f 0 = some p ∧ f 1 = none), refinedColoringWeight f) =
      MvPolynomial.X (some p) * varE ^ 2 *
        refinedProfile cis2Game (SimpleGraph.pathGraph m) := by
  have h0cast : Fin.castAdd m (0 : Fin 3) = (0 : Fin (3 + m)) := Fin.ext (by simp)
  have h1cast : Fin.castAdd m (1 : Fin 3) = (1 : Fin (3 + m)) :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < 3 + m)])
  have h2cast : Fin.castAdd m (2 : Fin 3) = (2 : Fin (3 + m)) :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 2 < 3 + m)])
  have h02 : ((0 : Fin (3 + m)) : ℕ) + 2 = ((2 : Fin (3 + m)) : ℕ) := by
    rw [← h0cast, ← h2cast]; simp
  have hfilt :
      (legalColorings cis2Game (SimpleGraph.pathGraph (3 + m))).filter
          (fun f ↦ f 0 = some p ∧ f 1 = none) =
        (legalColorings cis2Game (SimpleGraph.pathGraph (3 + m))).filter
          (fun f ↦ (fun i : Fin 3 ↦ f (Fin.castAdd m i)) = cis2Prefix3 p) := by
    ext f
    simp only [Finset.mem_filter, mem_legalColorings, isLegalColoring_cis2_path_iff]
    refine ⟨fun ⟨hf, hf0, hf1⟩ ↦ ⟨hf, funext fun i ↦ ?_⟩, fun ⟨hf, hfu⟩ ↦ ⟨hf, ?_, ?_⟩⟩
    · have hf2 : f 2 = none := by
        rcases hf 0 2 h02 with h | h
        · simp [hf0] at h
        · exact h
      rcases i with ⟨_ | _ | _ | k, hi⟩
      · change f (Fin.castAdd m 0) = cis2Prefix3 p 0; rw [h0cast, hf0]; rfl
      · change f (Fin.castAdd m 1) = cis2Prefix3 p 1; rw [h1cast, hf1]; rfl
      · change f (Fin.castAdd m 2) = cis2Prefix3 p 2; rw [h2cast, hf2]; rfl
      · omega
    · rw [← h0cast]; exact (congrFun hfu 0).trans rfl
    · rw [← h1cast]; exact (congrFun hfu 1).trans rfl
  rw [hfilt, sum_filter_finAppend_left_refinedColoringWeight _ _ (cis2Prefix3 p)
      (fin_append_cis2Prefix3_mem_iff m p),
    ← refinedProfile_eq_sum_refinedColoringWeight, refinedColoringWeight_cis2Prefix3]

private def cis2Prefix4 (p q : Player) : Fin 4 → Option Player :=
  Fin.cons (some p) (Fin.cons (some q) (Fin.cons none (Fin.cons none Fin.elim0)))

private lemma refinedColoringWeight_cis2Prefix4 (p q : Player) :
    refinedColoringWeight (cis2Prefix4 p q) =
      MvPolynomial.X (some p) * MvPolynomial.X (some q) * varE ^ 2 := by
  rw [cis2Prefix4, refinedColoringWeight_cons, refinedColoringWeight_cons,
    refinedColoringWeight_cons, refinedColoringWeight_cons, refinedColoringWeight_def,
    Fin.prod_univ_zero, varE_def]
  ring

private lemma fin_append_cis2Prefix4_mem_iff (m : ℕ) (p q : Player)
    (g : Fin m → Option Player) :
    Fin.append (cis2Prefix4 p q) g ∈
        legalColorings cis2Game (SimpleGraph.pathGraph (4 + m)) ↔
      g ∈ legalColorings cis2Game (SimpleGraph.pathGraph m) := by
  simp only [mem_legalColorings, isLegalColoring_cis2_path_iff]
  refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ ?_⟩
  · have h' := h (Fin.natAdd 4 i) (Fin.natAdd 4 j) (by simp [Fin.val_natAdd]; omega)
    simpa [Fin.append_right] using h'
  · revert hij
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
      refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · intro hij
      fin_cases i₁ <;> fin_cases j₁ <;> simp [Fin.append_left, cis2Prefix4] at hij ⊢ <;> rfl
    · intro hij
      fin_cases i₁
      · simp [Fin.val_castAdd, Fin.val_natAdd] at hij; omega
      · simp [Fin.val_castAdd, Fin.val_natAdd] at hij; omega
      · exact Or.inl (by simp [Fin.append_left]; rfl)
      · exact Or.inl (by simp [Fin.append_left]; rfl)
    · intro hij
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hij
      have hj := j₁.isLt
      omega
    · intro hij
      simp only [Fin.append_right]
      exact h i₂ j₂ (by simp only [Fin.val_natAdd] at hij; omega)

private lemma cis2_path_filter_head_some_some (m : ℕ) (p q : Player) :
    (∑ f ∈ (legalColorings cis2Game (SimpleGraph.pathGraph (4 + m))).filter
        (fun f ↦ f 0 = some p ∧ f 1 = some q), refinedColoringWeight f) =
      MvPolynomial.X (some p) * MvPolynomial.X (some q) * varE ^ 2 *
        refinedProfile cis2Game (SimpleGraph.pathGraph m) := by
  have h0cast : Fin.castAdd m (0 : Fin 4) = (0 : Fin (4 + m)) := Fin.ext (by simp)
  have h1cast : Fin.castAdd m (1 : Fin 4) = (1 : Fin (4 + m)) :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < 4 + m)])
  have h2cast : Fin.castAdd m (2 : Fin 4) = (2 : Fin (4 + m)) :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 2 < 4 + m)])
  have h3cast : Fin.castAdd m (3 : Fin 4) = (3 : Fin (4 + m)) :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 3 < 4 + m)])
  have h02 : ((0 : Fin (4 + m)) : ℕ) + 2 = ((2 : Fin (4 + m)) : ℕ) := by
    rw [← h0cast, ← h2cast]; simp
  have h13 : ((1 : Fin (4 + m)) : ℕ) + 2 = ((3 : Fin (4 + m)) : ℕ) := by
    rw [← h1cast, ← h3cast]; simp
  have hfilt :
      (legalColorings cis2Game (SimpleGraph.pathGraph (4 + m))).filter
          (fun f ↦ f 0 = some p ∧ f 1 = some q) =
        (legalColorings cis2Game (SimpleGraph.pathGraph (4 + m))).filter
          (fun f ↦ (fun i : Fin 4 ↦ f (Fin.castAdd m i)) = cis2Prefix4 p q) := by
    ext f
    simp only [Finset.mem_filter, mem_legalColorings, isLegalColoring_cis2_path_iff]
    refine ⟨fun ⟨hf, hf0, hf1⟩ ↦ ⟨hf, funext fun i ↦ ?_⟩, fun ⟨hf, hfu⟩ ↦ ⟨hf, ?_, ?_⟩⟩
    · have hf2 : f 2 = none := by
        rcases hf 0 2 h02 with h | h
        · simp [hf0] at h
        · exact h
      have hf3 : f 3 = none := by
        rcases hf 1 3 h13 with h | h
        · simp [hf1] at h
        · exact h
      rcases i with ⟨_ | _ | _ | _ | k, hi⟩
      · change f (Fin.castAdd m 0) = cis2Prefix4 p q 0; rw [h0cast, hf0]; rfl
      · change f (Fin.castAdd m 1) = cis2Prefix4 p q 1; rw [h1cast, hf1]; rfl
      · change f (Fin.castAdd m 2) = cis2Prefix4 p q 2; rw [h2cast, hf2]; rfl
      · change f (Fin.castAdd m 3) = cis2Prefix4 p q 3; rw [h3cast, hf3]; rfl
      · omega
    · rw [← h0cast]; exact (congrFun hfu 0).trans rfl
    · rw [← h1cast]; exact (congrFun hfu 1).trans rfl
  rw [hfilt, sum_filter_finAppend_left_refinedColoringWeight _ _ (cis2Prefix4 p q)
      (fin_append_cis2Prefix4_mem_iff m p q),
    ← refinedProfile_eq_sum_refinedColoringWeight, refinedColoringWeight_cis2Prefix4]

private lemma cis2_path_filter_head_some {n : ℕ} [NeZero n] (hn : 4 ≤ n) (p : Player) :
    (∑ f ∈ (legalColorings cis2Game (SimpleGraph.pathGraph n)).filter
        (fun f ↦ f 0 = some p), refinedColoringWeight f) =
      MvPolynomial.X (some p) * varE ^ 2 *
          refinedProfile cis2Game (SimpleGraph.pathGraph (n - 3)) +
        MvPolynomial.X (some p) * (rVarX + rVarY) * varE ^ 2 *
          refinedProfile cis2Game (SimpleGraph.pathGraph (n - 4)) := by
  have : NeZero (3 + (n - 3)) := ⟨by omega⟩
  have : NeZero (4 + (n - 4)) := ⟨by omega⟩
  rw [sum_colorings_split_vertex _ (1 : Fin n)]
  simp only [Finset.filter_filter]
  rw [sum_filter_zero_one_cast (show n = 3 + (n - 3) by omega) cis2Game (some p) none,
    sum_filter_zero_one_cast (show n = 4 + (n - 4) by omega) cis2Game (some p) (some .left),
    sum_filter_zero_one_cast (show n = 4 + (n - 4) by omega) cis2Game (some p) (some .right),
    cis2_path_filter_head_some_none (n - 3) p,
    cis2_path_filter_head_some_some (n - 4) p .left,
    cis2_path_filter_head_some_some (n - 4) p .right,
    ← rVarX_def, ← rVarY_def]
  ring

/-- For `n ≥ 4`, the refined polynomial profile of `Cis_2` on `P_n` satisfies
`R_n = e * R_{n-1} + (x + y) * e^2 * R_{n-3} + (x^2 + y^2 + 2xy) * e^2 * R_{n-4}`. -/
theorem cis2_path_refinedProfile_rec {n : ℕ} (hn : 4 ≤ n) :
    refinedProfile cis2Game (SimpleGraph.pathGraph n) =
      varE * refinedProfile cis2Game (SimpleGraph.pathGraph (n - 1)) +
        (rVarX + rVarY) * varE ^ 2 *
          refinedProfile cis2Game (SimpleGraph.pathGraph (n - 3)) +
        (rVarX ^ 2 + rVarY ^ 2 + 2 * rVarX * rVarY) * varE ^ 2 *
          refinedProfile cis2Game (SimpleGraph.pathGraph (n - 4)) := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero ((n - 1) + 1) := ⟨by omega⟩
  rw [refinedProfile_eq_sum_refinedColoringWeight, sum_colorings_split_vertex _ (0 : Fin n),
    sum_filter_zero_cast (show n = (n - 1) + 1 by omega) cis2Game none,
    cis2_path_filter_head_none (n - 1),
    cis2_path_filter_head_some hn .left, cis2_path_filter_head_some hn .right,
    ← rVarX_def, ← rVarY_def]
  ring

/-- For `n ≥ 4`, the bivariate polynomial profile of `Cis_2` on `P_n` satisfies
`P_n = P_{n-1} + (x + y) * P_{n-3} + (x^2 + y^2 + 2xy) * P_{n-4}`. -/
theorem cis2_path_profile_rec {n : ℕ} (hn : 4 ≤ n) :
    polynomialProfile cis2Game (SimpleGraph.pathGraph n) =
      polynomialProfile cis2Game (SimpleGraph.pathGraph (n - 1)) +
        (varX + varY) * polynomialProfile cis2Game (SimpleGraph.pathGraph (n - 3)) +
        (varX ^ 2 + varY ^ 2 + 2 * varX * varY) *
          polynomialProfile cis2Game (SimpleGraph.pathGraph (n - 4)) := by
  rw [← dropEmpty_refinedProfile, cis2_path_refinedProfile_rec hn]
  simp only [map_add, map_mul, map_pow, map_ofNat, dropEmpty_varE, dropEmpty_rVarX,
    dropEmpty_rVarY, dropEmpty_refinedProfile]
  ring

/-- For `n ≥ 4`, the total number of legal positions of `Cis_2` on `P_n` satisfies
`T_n = T_{n-1} + 2 * T_{n-3} + 4 * T_{n-4}`. -/
theorem cis2_path_total_rec {n : ℕ} (hn : 4 ≤ n) :
    totalPositions cis2Game (SimpleGraph.pathGraph n) =
      totalPositions cis2Game (SimpleGraph.pathGraph (n - 1)) +
        2 * totalPositions cis2Game (SimpleGraph.pathGraph (n - 3)) +
        4 * totalPositions cis2Game (SimpleGraph.pathGraph (n - 4)) := by
  have hz : (totalPositions cis2Game (SimpleGraph.pathGraph n) : ℤ) =
      ((totalPositions cis2Game (SimpleGraph.pathGraph (n - 1)) +
        2 * totalPositions cis2Game (SimpleGraph.pathGraph (n - 3)) +
        4 * totalPositions cis2Game (SimpleGraph.pathGraph (n - 4)) : ℕ) : ℤ) := by
    rw [totalPositions_eq_bivariateToTotal, cis2_path_profile_rec hn]
    simp only [map_add, map_mul, map_pow, map_ofNat, bivariateToTotal_varX,
      bivariateToTotal_varY]
    rw [← totalPositions_eq_bivariateToTotal, ← totalPositions_eq_bivariateToTotal,
      ← totalPositions_eq_bivariateToTotal]
    push_cast
    ring
  exact Int.ofNat.inj hz

end Recurrence

/-! ### 4. Generating Functions for `Cis_2` on Paths -/

section GeneratingFunctions

private lemma cis2_path_refinedGF_mul :
    refinedProfileGF cis2Game SimpleGraph.pathGraph *
        (1 - PowerSeries.C varE * PowerSeries.X -
          PowerSeries.C varE ^ 2 * PowerSeries.X ^ 2 *
            ((PowerSeries.C rVarX + PowerSeries.C rVarY) * PowerSeries.X +
              (PowerSeries.C rVarX * PowerSeries.X +
                PowerSeries.C rVarY * PowerSeries.X) ^ 2)) =
      1 + (PowerSeries.C rVarX + PowerSeries.C rVarY) * PowerSeries.X +
        (PowerSeries.C rVarX * PowerSeries.X + PowerSeries.C rVarY * PowerSeries.X) ^ 2 +
        PowerSeries.C varE * PowerSeries.X *
          ((PowerSeries.C rVarX + PowerSeries.C rVarY) * PowerSeries.X +
            (PowerSeries.C rVarX * PowerSeries.X + PowerSeries.C rVarY * PowerSeries.X) ^ 2) := by
  refine PowerSeries.ext fun n ↦ ?_
  let R := refinedProfileGF cis2Game SimpleGraph.pathGraph
  have hlhs : R *
        (1 - PowerSeries.C varE * PowerSeries.X -
          PowerSeries.C varE ^ 2 * PowerSeries.X ^ 2 *
            ((PowerSeries.C rVarX + PowerSeries.C rVarY) * PowerSeries.X +
              (PowerSeries.C rVarX * PowerSeries.X +
                PowerSeries.C rVarY * PowerSeries.X) ^ 2)) =
      R - PowerSeries.C varE * PowerSeries.X * R -
        PowerSeries.C (varE ^ 2 * (rVarX + rVarY)) * PowerSeries.X ^ 3 * R -
        PowerSeries.C (varE ^ 2 * (rVarX ^ 2 + rVarY ^ 2 + 2 * rVarX * rVarY)) *
          PowerSeries.X ^ 4 * R := by
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  have hrhs : (1 : PowerSeries (MvPolynomial (Option Player) ℤ)) +
        (PowerSeries.C rVarX + PowerSeries.C rVarY) * PowerSeries.X +
        (PowerSeries.C rVarX * PowerSeries.X + PowerSeries.C rVarY * PowerSeries.X) ^ 2 +
        PowerSeries.C varE * PowerSeries.X *
          ((PowerSeries.C rVarX + PowerSeries.C rVarY) * PowerSeries.X +
            (PowerSeries.C rVarX * PowerSeries.X + PowerSeries.C rVarY * PowerSeries.X) ^ 2) =
      1 + PowerSeries.C (rVarX + rVarY) * PowerSeries.X ^ 1 +
        PowerSeries.C ((rVarX + rVarY) ^ 2 + varE * (rVarX + rVarY)) * PowerSeries.X ^ 2 +
        PowerSeries.C (varE * (rVarX + rVarY) ^ 2) * PowerSeries.X ^ 3 := by
    simp only [map_add, map_mul, map_pow]
    ring
  change PowerSeries.coeff n (R * _) = PowerSeries.coeff n _
  rw [hlhs, hrhs, map_sub, map_sub, map_sub, map_add, map_add, map_add,
    coeff_C_mul_X_mul, coeff_C_mul_X_pow_mul, coeff_C_mul_X_pow_mul,
    PowerSeries.coeff_one, PowerSeries.coeff_C_mul_X_pow,
    PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_C_mul_X_pow]
  simp only [R, coeff_refinedProfileGF]
  rcases n with _ | _ | _ | _ | m
  · simp
  · rw [cis2_path_0_refined, cis2_path_1_refined]; simp; ring
  · rw [cis2_path_1_refined, cis2_path_2_refined]; simp; ring
  · rw [cis2_path_0_refined, cis2_path_2_refined, cis2_path_3_refined]; simp; ring
  · have h1 : 1 ≤ m + 4 := by omega
    have h3 : 3 ≤ m + 4 := by omega
    have h4 : 4 ≤ m + 4 := by omega
    simp only [h1, h3, h4, ↓reduceIte, show m + 4 ≠ 0 by omega, show m + 4 ≠ 1 by omega,
      show m + 4 ≠ 2 by omega, show m + 4 ≠ 3 by omega, add_zero]
    rw [cis2_path_refinedProfile_rec h4,
      show m + 4 - 1 = m + 3 by omega,
      show m + 4 - 3 = m + 1 by omega,
      show m + 4 - 4 = m by omega]
    ring

/-- Refined generating function for `Cis_2` played on `P_n` (`Paperv2.tex:517`). -/
theorem cis2_path_refinedGF :
    refinedProfileGF cis2Game SimpleGraph.pathGraph =
      (1 + (PowerSeries.C rVarX + PowerSeries.C rVarY) * PowerSeries.X +
          (PowerSeries.C rVarX * PowerSeries.X + PowerSeries.C rVarY * PowerSeries.X) ^ 2 +
          PowerSeries.C varE * PowerSeries.X *
            ((PowerSeries.C rVarX + PowerSeries.C rVarY) * PowerSeries.X +
              (PowerSeries.C rVarX * PowerSeries.X +
                PowerSeries.C rVarY * PowerSeries.X) ^ 2)) *
        PowerSeries.invOfUnit
          (1 - PowerSeries.C varE * PowerSeries.X -
            PowerSeries.C varE ^ 2 * PowerSeries.X ^ 2 *
              ((PowerSeries.C rVarX + PowerSeries.C rVarY) * PowerSeries.X +
                (PowerSeries.C rVarX * PowerSeries.X +
                  PowerSeries.C rVarY * PowerSeries.X) ^ 2))
          1 := by
  have hcc : PowerSeries.constantCoeff
      (1 - PowerSeries.C varE * PowerSeries.X -
        PowerSeries.C varE ^ 2 * PowerSeries.X ^ 2 *
          ((PowerSeries.C rVarX + PowerSeries.C rVarY) * PowerSeries.X +
            (PowerSeries.C rVarX * PowerSeries.X +
              PowerSeries.C rVarY * PowerSeries.X) ^ 2)) = 1 := by
    simp [map_sub, map_add, map_mul, map_pow]
  exact (eq_mul_invOfUnit_one_iff hcc).mpr cis2_path_refinedGF_mul

/-- Bivariate generating function for the polynomial profile of `Cis_2` on `P_n`, obtained by
setting `e = 1` in `cis2_path_refinedGF`. -/
theorem cis2_path_gf :
    profileGF cis2Game SimpleGraph.pathGraph =
      (1 + PowerSeries.C (varX + varY) * PowerSeries.X +
          PowerSeries.C (varX + varY + varX ^ 2 + varY ^ 2 + 2 * varX * varY) *
            PowerSeries.X ^ 2 +
          PowerSeries.C (varX ^ 2 + varY ^ 2 + 2 * varX * varY) * PowerSeries.X ^ 3) *
        PowerSeries.invOfUnit
          (1 - PowerSeries.X - PowerSeries.C (varX + varY) * PowerSeries.X ^ 3 -
            PowerSeries.C (varX ^ 2 + varY ^ 2 + 2 * varX * varY) * PowerSeries.X ^ 4)
          1 := by
  have hcc : PowerSeries.constantCoeff
      (1 - PowerSeries.C varE * PowerSeries.X -
        PowerSeries.C varE ^ 2 * PowerSeries.X ^ 2 *
          ((PowerSeries.C rVarX + PowerSeries.C rVarY) * PowerSeries.X +
            (PowerSeries.C rVarX * PowerSeries.X +
              PowerSeries.C rVarY * PowerSeries.X) ^ 2)) = 1 := by
    simp [map_sub, map_add, map_mul, map_pow]
  have hmap := congrArg (PowerSeries.map dropEmpty) cis2_path_refinedGF
  rw [map_dropEmpty_refinedProfileGF, map_mul, map_invOfUnit_one dropEmpty hcc] at hmap
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_C,
    PowerSeries.map_X, dropEmpty_varE, dropEmpty_rVarX, dropEmpty_rVarY] at hmap ⊢
  rw [hmap]
  congr 1
  · ring
  · congr 1
    ring

/-- Generating function for the total number of legal `Cis_2` positions on `P_n`
(`Paperv2.tex:520`). -/
theorem cis2_path_total_gf :
    totalGF cis2Game SimpleGraph.pathGraph =
      (1 + 2 * PowerSeries.X + 6 * PowerSeries.X ^ 2 + 4 * PowerSeries.X ^ 3) *
        PowerSeries.invOfUnit
          (1 - PowerSeries.X - 2 * PowerSeries.X ^ 3 - 4 * PowerSeries.X ^ 4)
          1 := by
  have hcc : PowerSeries.constantCoeff
      (1 - PowerSeries.X - PowerSeries.C (varX + varY) * PowerSeries.X ^ 3 -
        PowerSeries.C (varX ^ 2 + varY ^ 2 + 2 * varX * varY) * PowerSeries.X ^ 4) = 1 := by
    simp [map_sub, map_mul, map_pow]
  have hmap := congrArg (PowerSeries.map bivariateToTotal) cis2_path_gf
  rw [map_bivariateToTotal_profileGF, map_mul, map_invOfUnit_one bivariateToTotal hcc] at hmap
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_C,
    PowerSeries.map_X, bivariateToTotal_varX, bivariateToTotal_varY] at hmap
  rw [hmap]
  congr 1
  · ring
  · congr 1
    ring

end GeneratingFunctions

end Papers.arxiv_2111_09349
