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

public import Papers.arxiv_2111_09349.PathsEnCis

/-!
# Distance Games on Cycles: `Cis`, `Col`, and `Snort`

Polynomial profiles, total position counts, recurrences, and generating functions for `Cis`, `Col`,
and `Snort` played on cycle graphs `C_n`, following Section 4.1 and Section 4.2 of *The Polynomial
Profile of Distance Games on Paths and Cycles* (Svenja Huntemann and Lexi A. Nash,
`arXiv:2111.09349v1`), under standard Lean axioms. Includes formal disproofs and sharp repairs for
the `Cis` cycle recurrence and generating function numerator, as well as a check distinguishing the
`Col` cycle proposition statement from the proof-line typo.
-/

public section

namespace Papers.arxiv_2111_09349

/-! ### 1. Power-Series and Cycle-Adjacency Helpers -/

section Helpers

private lemma coeff_X_pow_mul_eq {R : Type*} [Semiring R] (d n : ℕ) (p : PowerSeries R) :
    PowerSeries.coeff n (PowerSeries.X ^ d * p) =
      if d ≤ n then PowerSeries.coeff (n - d) p else 0 := by
  split_ifs with h
  · nth_rw 1 [← Nat.sub_add_cancel h]; rw [PowerSeries.coeff_X_pow_mul]
  · rw [PowerSeries.coeff_mul, Finset.sum_eq_zero]
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_antidiagonal] at hab
    rw [PowerSeries.coeff_X_pow]
    split_ifs with ha <;> [omega; simp]

private lemma coeff_C_mul_X_pow_mul {R : Type*} [CommSemiring R] (a : R) (d n : ℕ)
    (p : PowerSeries R) :
    PowerSeries.coeff n (PowerSeries.C a * PowerSeries.X ^ d * p) =
      if d ≤ n then a * PowerSeries.coeff (n - d) p else 0 := by
  rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_eq]
  split_ifs <;> simp

private lemma coeff_C_mul_X_mul {R : Type*} [CommSemiring R] (a : R) (n : ℕ)
    (p : PowerSeries R) :
    PowerSeries.coeff n (PowerSeries.C a * PowerSeries.X * p) =
      if 1 ≤ n then a * PowerSeries.coeff (n - 1) p else 0 := by
  simpa only [pow_one] using coeff_C_mul_X_pow_mul a 1 n p

private lemma cycleGraph_adj_iff_val {k : ℕ} (u v : Fin (k + 2)) :
    (SimpleGraph.cycleGraph (k + 2)).Adj u v ↔
      (u.val + 1 = v.val ∨ v.val + 1 = u.val) ∨
        (u.val = 0 ∧ v.val = k + 1) ∨ (v.val = 0 ∧ u.val = k + 1) := by
  rw [SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add, sub_eq_iff_eq_add, Fin.ext_iff, Fin.ext_iff]
  have h1 : (1 : Fin (k + 2)).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  simp only [Fin.val_add, h1]
  rcases eq_or_ne u.val (k + 1) with hu | hu <;> rcases eq_or_ne v.val (k + 1) with hv | hv
  · rw [hu, hv, show 1 + (k + 1) = k + 2 by omega, Nat.mod_self]; omega
  · rw [hu, show 1 + (k + 1) = k + 2 by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [hv, show 1 + (k + 1) = k + 2 by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private lemma cycleGraph_adj_zero_iff {m : ℕ} (j : Fin (m + 3)) :
    (SimpleGraph.cycleGraph (m + 3)).Adj 0 j ↔ j = 1 ∨ j = Fin.last (m + 2) := by
  rw [cycleGraph_adj_iff_val, Fin.ext_iff, Fin.ext_iff]
  have h0 : (0 : Fin (m + 3)).val = 0 := rfl
  have h1 : (1 : Fin (m + 3)).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hl : (Fin.last (m + 2) : Fin (m + 3)).val = m + 2 := rfl
  rw [h0, h1, hl]
  have := j.isLt
  constructor <;> intro h
  · rcases h with (h | h) | (h | h) <;> omega
  · rcases h with h | h <;> omega

private lemma cycleGraph_adj_succ_iff {k : ℕ} (i j : Fin (k + 1)) :
    (SimpleGraph.cycleGraph (k + 2)).Adj i.succ j.succ ↔
      (SimpleGraph.pathGraph (k + 1)).Adj i j := by
  rw [cycleGraph_adj_iff_val, SimpleGraph.pathGraph_adj]
  simp only [Fin.val_succ]
  omega

private lemma cycleGraph_adj_shift2_iff {m : ℕ} (i j : Fin m) :
    (SimpleGraph.cycleGraph (m + 3)).Adj i.castSucc.succ.succ j.castSucc.succ.succ ↔
      (SimpleGraph.pathGraph m).Adj i j := by
  rw [cycleGraph_adj_succ_iff, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]
  simp [Fin.val_succ, Fin.val_castSucc]

end Helpers

/-! ### 2. `Cis` on Cycles -/

section CisCycles

private lemma fin_cons_none_mem_cis_cycle_iff {m : ℕ} (g : Fin (m + 2) → Option Player) :
    Fin.cons none g ∈ legalColorings cisGame (SimpleGraph.cycleGraph (m + 3)) ↔
      g ∈ legalColorings cisGame (SimpleGraph.pathGraph (m + 2)) := by
  simp only [mem_legalColorings, isLegalColoring_cis_cycle_iff, isLegalColoring_cis_path_iff]
  refine ⟨fun h i j hij ↦ ?_, fun h u v huv ↦ ?_⟩
  · simpa using h i.succ j.succ
      ((cycleGraph_adj_succ_iff i j).mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl hij)))
  · revert huv
    refine Fin.cases (fun _ ↦ Or.inl rfl) (fun i' hu ↦ ?_) u
    revert hu
    refine Fin.cases (fun _ ↦ Or.inr rfl) (fun j' hij ↦ ?_) v
    rw [cycleGraph_adj_succ_iff, SimpleGraph.pathGraph_adj] at hij
    rcases hij with hij | hji
    · simpa using h i' j' hij
    · simpa using (h j' i' hji).symm

private lemma cis_cycle_filter_head_none {m : ℕ} :
    (∑ f ∈ (legalColorings cisGame (SimpleGraph.cycleGraph (m + 3))).filter (fun f ↦ f 0 = none),
        refinedColoringWeight f) =
      varE * refinedProfile cisGame (SimpleGraph.pathGraph (m + 2)) := by
  rw [sum_filter_finCons_refinedColoringWeight _ _ _ fin_cons_none_mem_cis_cycle_iff,
    ← refinedProfile_eq_sum_refinedColoringWeight, varE_def]

private lemma cis_cycle_nbrs_none_of_zero_some {m : ℕ} {p : Player}
    {f : Fin (m + 3) → Option Player}
    (hf : f ∈ legalColorings cisGame (SimpleGraph.cycleGraph (m + 3))) (hf0 : f 0 = some p) :
    f 1 = none ∧ f (Fin.last (m + 2)) = none := by
  rw [mem_legalColorings, isLegalColoring_cis_cycle_iff] at hf
  have ha1 := hf 0 1 ((cycleGraph_adj_zero_iff 1).mpr (Or.inl rfl))
  have ha2 := hf 0 (Fin.last (m + 2)) ((cycleGraph_adj_zero_iff _).mpr (Or.inr rfl))
  simp only [hf0, reduceCtorEq, false_or] at ha1 ha2
  exact ⟨ha1, ha2⟩

private lemma cis_cycle_cons_some_mem_iff {m : ℕ} (p : Player) (g : Fin m → Option Player) :
    Fin.cons (some p) (Fin.cons none (Fin.snoc g none)) ∈
        legalColorings cisGame (SimpleGraph.cycleGraph (m + 3)) ↔
      g ∈ legalColorings cisGame (SimpleGraph.pathGraph m) := by
  simp only [mem_legalColorings, isLegalColoring_cis_cycle_iff, isLegalColoring_cis_path_iff]
  refine ⟨fun h i j hij ↦ ?_, fun h u v huv ↦ ?_⟩
  · simpa using h _ _
      ((cycleGraph_adj_shift2_iff i j).mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl hij)))
  · revert huv
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.lastCases ?_ fun i ↦ ?_)) u
    · intro huv; rw [cycleGraph_adj_zero_iff] at huv
      rcases huv with rfl | rfl <;> exact Or.inr (by simp)
    · intro _; exact Or.inl (by simp)
    · intro _; exact Or.inl (by simp)
    · refine Fin.cases ?_ (Fin.cases ?_ (Fin.lastCases ?_ fun j ↦ ?_)) v
      · intro huv; rw [SimpleGraph.adj_comm, cycleGraph_adj_zero_iff] at huv
        rcases huv with h0 | h0 <;> simp [Fin.ext_iff] at h0; omega
      · intro _; exact Or.inr (by simp)
      · intro _; exact Or.inr (by simp)
      · intro hij
        have h' : (SimpleGraph.cycleGraph (m + 3)).Adj
            i.castSucc.succ.succ j.castSucc.succ.succ := hij
        rw [cycleGraph_adj_shift2_iff, SimpleGraph.pathGraph_adj] at h'
        rcases h' with h1 | h2
        · simpa using h i j h1
        · simpa using (h j i h2).symm

private lemma cis_cycle_filter_head_some {m : ℕ} (p : Player) :
    (∑ f ∈ (legalColorings cisGame (SimpleGraph.cycleGraph (m + 3))).filter
        (fun f ↦ f 0 = some p), refinedColoringWeight f) =
      MvPolynomial.X (some p) * varE ^ 2 *
        refinedProfile cisGame (SimpleGraph.pathGraph m) := by
  rw [refinedProfile_eq_sum_refinedColoringWeight, Finset.mul_sum]
  refine Finset.sum_bij (fun f _ (i : Fin m) ↦ f i.castSucc.succ.succ) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, mem_legalColorings, isLegalColoring_cis_cycle_iff,
      isLegalColoring_cis_path_iff] at hf ⊢
    exact fun i j hij ↦ hf.1 _ _
      ((cycleGraph_adj_shift2_iff i j).mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl hij)))
  · intro f₁ hf₁ f₂ hf₂ heq
    rw [Finset.mem_filter] at hf₁ hf₂
    obtain ⟨hf1_1, hf1_last⟩ := cis_cycle_nbrs_none_of_zero_some hf₁.1 hf₁.2
    obtain ⟨hf2_1, hf2_last⟩ := cis_cycle_nbrs_none_of_zero_some hf₂.1 hf₂.2
    funext k
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.lastCases ?_ fun i ↦ ?_)) k
    · exact hf₁.2.trans hf₂.2.symm
    · exact hf1_1.trans hf2_1.symm
    · exact hf1_last.trans hf2_last.symm
    · exact congrFun heq i
  · intro g hg
    let f : Fin (m + 3) → Option Player := Fin.cons (some p) (Fin.cons none (Fin.snoc g none))
    exact ⟨f, Finset.mem_filter.mpr ⟨(cis_cycle_cons_some_mem_iff p g).mpr hg, by simp [f]⟩,
      funext fun i ↦ by simp [f]⟩
  · intro f hf
    rw [Finset.mem_filter] at hf
    obtain ⟨ha1, ha2⟩ := cis_cycle_nbrs_none_of_zero_some hf.1 hf.2
    have hf_eq : f = Fin.cons (some p) (Fin.cons none (Fin.snoc
        (fun i : Fin m ↦ f i.castSucc.succ.succ) none)) := by
      funext k
      refine Fin.cases hf.2 (Fin.cases ha1 (Fin.lastCases (by simpa using ha2) fun i ↦ ?_)) k
      simp
    conv_lhs => rw [hf_eq]
    simp only [refinedColoringWeight_cons, refinedColoringWeight_snoc, ← varE_def]; ring

/-- For `n ≥ 3`, the refined polynomial profile of `Cis` on `C_n` satisfies
`R_{Cis, C_n}(e, x, y) = e * R_{Cis, P_{n-1}}(e, x, y) + (x + y) * e^2 * R_{Cis, P_{n-3}}(e, x, y)`.
-/
theorem cis_cycle_refinedProfile_rec {n : ℕ} (hn : 3 ≤ n) :
    refinedProfile cisGame (SimpleGraph.cycleGraph n) =
      varE * refinedProfile cisGame (SimpleGraph.pathGraph (n - 1)) +
        (rVarX + rVarY) * varE ^ 2 * refinedProfile cisGame (SimpleGraph.pathGraph (n - 3)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 3 = m by omega,
    refinedProfile_eq_sum_refinedColoringWeight,
    sum_colorings_split_vertex _ (0 : Fin (m + 3)),
    cis_cycle_filter_head_none, cis_cycle_filter_head_some .left,
    cis_cycle_filter_head_some .right, ← rVarX_def, ← rVarY_def]
  ring

/-- Sharp recurrence for the bivariate polynomial profile of `Cis` on `C_n` (`n ≥ 4`):
`P_{Cis, C_n}(x, y) = P_{Cis, P_{n-1}}(x, y) + (x + y) * P_{Cis, P_{n-3}}(x, y)`. -/
theorem cis_cycle_profile_rec {n : ℕ} (hn : 4 ≤ n) :
    polynomialProfile cisGame (SimpleGraph.cycleGraph n) =
      polynomialProfile cisGame (SimpleGraph.pathGraph (n - 1)) +
        (varX + varY) * polynomialProfile cisGame (SimpleGraph.pathGraph (n - 3)) := by
  rw [← dropEmpty_refinedProfile, cis_cycle_refinedProfile_rec (by omega)]
  simp [dropEmpty_refinedProfile]

/-- Counterexample refuting the literal `Cis` cycle recurrence with `P_{n-2}` in place of
`P_{n-3}`: at `n = 4`, evaluating at `x = y = 1` gives `17 ≠ 21`. -/
theorem cis_cycle_4_rec_literal_false :
    polynomialProfile cisGame (SimpleGraph.cycleGraph 4) ≠
      polynomialProfile cisGame (SimpleGraph.pathGraph 3) +
        (varX + varY) * polynomialProfile cisGame (SimpleGraph.pathGraph 2) := by
  intro h
  have ht := congrArg bivariateToTotal h
  simp only [← totalPositions_eq_bivariateToTotal, map_add, map_mul, bivariateToTotal_varX,
    bivariateToTotal_varY] at ht
  have hp3 : (totalPositions cisGame (SimpleGraph.pathGraph 3) : ℤ) = 11 := by
    have hp := cis_path_total_eq 3; norm_num at hp; linarith
  have hp2 : (totalPositions cisGame (SimpleGraph.pathGraph 2) : ℤ) = 5 := by
    have hp := cis_path_total_eq 2; norm_num at hp; linarith
  have hp1 : (totalPositions cisGame (SimpleGraph.pathGraph 1) : ℤ) = 3 := by simp
  have hc4 : (totalPositions cisGame (SimpleGraph.cycleGraph 4) : ℤ) = 17 := by
    rw [totalPositions_eq_bivariateToTotal, cis_cycle_profile_rec (le_refl 4)]
    simp only [map_add, map_mul, bivariateToTotal_varX, bivariateToTotal_varY,
      ← totalPositions_eq_bivariateToTotal]
    rw [hp3, hp1]; norm_num
  rw [hc4, hp3, hp2] at ht; norm_num at ht

/-- Closed form for the total number of legal positions of `Cis` on `C_n` for `n ≥ 4`:
`T_{Cis, C_n} = 2^n + (-1)^n`. -/
theorem cis_cycle_total_eq {n : ℕ} (hn : 4 ≤ n) :
    (totalPositions cisGame (SimpleGraph.cycleGraph n) : ℤ) = 2 ^ n + (-1 : ℤ) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hrec : (totalPositions cisGame (SimpleGraph.cycleGraph (k + 4)) : ℤ) =
      (totalPositions cisGame (SimpleGraph.pathGraph (k + 3)) : ℤ) +
        2 * (totalPositions cisGame (SimpleGraph.pathGraph (k + 1)) : ℤ) := by
    rw [totalPositions_eq_bivariateToTotal, cis_cycle_profile_rec (by omega),
      show k + 4 - 1 = k + 3 by omega, show k + 4 - 3 = k + 1 by omega]
    simp [totalPositions_eq_bivariateToTotal]
  have hp1 := cis_path_total_eq (k + 3)
  have hp3 := cis_path_total_eq (k + 1)
  have hpow2 : (2 : ℤ) ^ (k + 3 + 2) + 2 * 2 ^ (k + 1 + 2) = 3 * 2 ^ (k + 4) := by ring
  have hneg1 : (-1 : ℤ) ^ (k + 3 + 2) + 2 * (-1 : ℤ) ^ (k + 1 + 2) = -3 * (-1 : ℤ) ^ (k + 4) := by
    rw [show k + 3 + 2 = (k + 4) + 1 by omega, pow_succ,
      show (-1 : ℤ) ^ (k + 4) = (-1 : ℤ) ^ (k + 1 + 2) * (-1 : ℤ) by
        rw [← pow_succ, show k + 1 + 2 + 1 = k + 4 by omega]]
    linarith
  linarith

private lemma cis_cycle_refinedProfile_two :
    refinedProfile cisGame (SimpleGraph.cycleGraph 2) =
      varE ^ 2 + 2 * rVarX * varE + 2 * rVarY * varE := by
  rw [SimpleGraph.cycleGraph_two_eq_top, ← SimpleGraph.pathGraph_two_eq_top,
    ← enCisGame_one, enCis_path_refinedProfile_rec (by omega : 1 < 2),
    enCisGame_one, refinedProfile_fin_one, refinedProfile_fin_zero]; ring

private lemma cis_cycle_refinedProfile_three :
    refinedProfile cisGame (SimpleGraph.cycleGraph 3) =
      varE ^ 3 + 3 * rVarX * varE ^ 2 + 3 * rVarY * varE ^ 2 := by
  rw [cis_cycle_refinedProfile_rec (by omega : 3 ≤ 3), ← enCisGame_one,
    enCis_path_refinedProfile_rec (by omega : 1 < 2), enCisGame_one,
    refinedProfile_fin_one, refinedProfile_fin_zero]; ring

private lemma cis_cycle_refinedProfile_step {n : ℕ} (hn : 4 ≤ n) :
    refinedProfile cisGame (SimpleGraph.cycleGraph n) =
      varE * refinedProfile cisGame (SimpleGraph.cycleGraph (n - 1)) +
        (rVarX + rVarY) * varE * refinedProfile cisGame (SimpleGraph.cycleGraph (n - 2)) := by
  rcases eq_or_lt_of_le hn with rfl | h5
  · rw [cis_cycle_refinedProfile_rec (by omega : 3 ≤ 4), cis_cycle_refinedProfile_three,
      cis_cycle_refinedProfile_two, ← enCisGame_one,
      enCis_path_refinedProfile_rec (by omega : 1 < 3),
      enCis_path_refinedProfile_rec (by omega : 1 < 2),
      enCisGame_one, refinedProfile_fin_one, refinedProfile_fin_zero]; ring
  · rw [cis_cycle_refinedProfile_rec (by omega : 3 ≤ n),
      cis_cycle_refinedProfile_rec (by omega : 3 ≤ n - 1),
      cis_cycle_refinedProfile_rec (by omega : 3 ≤ n - 2), ← enCisGame_one,
      enCis_path_refinedProfile_rec (k := 1) (n := n - 1) (by omega),
      enCis_path_refinedProfile_rec (k := 1) (n := n - 3) (by omega),
      show n - 1 - 1 = n - 2 by omega, show n - 1 - (1 + 1) = n - 3 by omega,
      show n - 1 - 3 = n - 4 by omega, show n - 2 - 1 = n - 3 by omega,
      show n - 2 - 3 = n - 5 by omega, show n - 3 - 1 = n - 4 by omega,
      show n - 3 - (1 + 1) = n - 5 by omega]; ring

private noncomputable def cisCycleRefinedSeries :
    PowerSeries (MvPolynomial (Option Player) ℤ) :=
  PowerSeries.mk fun n ↦ if n = 1 then varE else refinedProfile cisGame (SimpleGraph.cycleGraph n)

private lemma cisCycleRefinedSeries_eq :
    cisCycleRefinedSeries =
      (1 + PowerSeries.C rVarX * PowerSeries.C varE * PowerSeries.X ^ 2 +
          PowerSeries.C rVarY * PowerSeries.C varE * PowerSeries.X ^ 2) *
        PowerSeries.invOfUnit
          (1 - PowerSeries.C varE * PowerSeries.X -
            PowerSeries.C rVarX * PowerSeries.C varE * PowerSeries.X ^ 2 -
            PowerSeries.C rVarY * PowerSeries.C varE * PowerSeries.X ^ 2) 1 := by
  have hcc : PowerSeries.constantCoeff
      (1 - PowerSeries.C varE * PowerSeries.X -
        PowerSeries.C rVarX * PowerSeries.C varE * PowerSeries.X ^ 2 -
        PowerSeries.C rVarY * PowerSeries.C varE * PowerSeries.X ^ 2) = 1 := by
    simp [map_sub, map_mul, map_pow]
  refine (eq_mul_invOfUnit_one_iff hcc).mpr (PowerSeries.ext fun n ↦ ?_)
  have hrew : cisCycleRefinedSeries *
        (1 - PowerSeries.C varE * PowerSeries.X -
          PowerSeries.C rVarX * PowerSeries.C varE * PowerSeries.X ^ 2 -
          PowerSeries.C rVarY * PowerSeries.C varE * PowerSeries.X ^ 2) =
      cisCycleRefinedSeries - PowerSeries.C varE * PowerSeries.X * cisCycleRefinedSeries -
        PowerSeries.C ((rVarX + rVarY) * varE) * PowerSeries.X ^ 2 * cisCycleRefinedSeries := by
    simp only [map_add, map_mul]; ring
  have hrhs : (1 : PowerSeries (MvPolynomial (Option Player) ℤ)) +
        PowerSeries.C rVarX * PowerSeries.C varE * PowerSeries.X ^ 2 +
        PowerSeries.C rVarY * PowerSeries.C varE * PowerSeries.X ^ 2 =
      1 + PowerSeries.C ((rVarX + rVarY) * varE) * PowerSeries.X ^ 2 := by
    simp only [map_add, map_mul]; ring
  rw [hrew, hrhs]
  simp only [LinearMap.map_sub, LinearMap.map_add, coeff_C_mul_X_mul, coeff_C_mul_X_pow_mul,
    PowerSeries.coeff_one, PowerSeries.coeff_C_mul_X_pow, cisCycleRefinedSeries,
    PowerSeries.coeff_mk]
  match n with
  | 0 => simp
  | 1 => simp
  | 2 => simp [cis_cycle_refinedProfile_two]; ring
  | 3 => simp [cis_cycle_refinedProfile_three, cis_cycle_refinedProfile_two]; ring
  | m + 4 =>
    have h1 : 1 ≤ m + 4 := by omega
    have h2 : 2 ≤ m + 4 := by omega
    have hn0 : m + 4 ≠ 0 := by omega
    have hn1 : m + 4 ≠ 1 := by omega
    have hn2 : m + 4 ≠ 2 := by omega
    have hm1 : m + 4 - 1 ≠ 1 := by omega
    have hm2 : m + 4 - 2 ≠ 1 := by omega
    simp only [h1, h2, hn0, hn1, hn2, hm1, hm2, ↓reduceIte]
    rw [cis_cycle_refinedProfile_step (by omega)]; ring

/-- Coefficient-wise refined generating function for `Cis` on `C_n` (`n = 0` or `n ≥ 2`), equal to
`(1 + x*e*t^2 + y*e*t^2) / (1 - e*t - x*e*t^2 - y*e*t^2)`. At `n = 1`, `SimpleGraph.cycleGraph 1`
is loopless (`e + x + y`), whereas the generating function encodes a self-loop (`e`). -/
theorem cis_cycle_refinedGF_coeff {n : ℕ} (hn : n = 0 ∨ 2 ≤ n) :
    PowerSeries.coeff n (refinedProfileGF cisGame SimpleGraph.cycleGraph) =
      PowerSeries.coeff n
        ((1 + PowerSeries.C rVarX * PowerSeries.C varE * PowerSeries.X ^ 2 +
            PowerSeries.C rVarY * PowerSeries.C varE * PowerSeries.X ^ 2) *
          PowerSeries.invOfUnit
            (1 - PowerSeries.C varE * PowerSeries.X -
              PowerSeries.C rVarX * PowerSeries.C varE * PowerSeries.X ^ 2 -
              PowerSeries.C rVarY * PowerSeries.C varE * PowerSeries.X ^ 2) 1) := by
  have hn1 : n ≠ 1 := by omega
  rw [show PowerSeries.coeff n (refinedProfileGF cisGame SimpleGraph.cycleGraph) =
      PowerSeries.coeff n cisCycleRefinedSeries by simp [cisCycleRefinedSeries, hn1],
    cisCycleRefinedSeries_eq]

/-- Repaired bivariate generating function coefficient identity for `Cis` on `C_n` (`n = 0` or
`n ≥ 2`), giving `(1 + x*t^2 + y*t^2) / (1 - t - x*t^2 - y*t^2)`. -/
theorem cis_cycle_gf_coeff {n : ℕ} (hn : n = 0 ∨ 2 ≤ n) :
    PowerSeries.coeff n (profileGF cisGame SimpleGraph.cycleGraph) =
      PowerSeries.coeff n
        ((1 + PowerSeries.C varX * PowerSeries.X ^ 2 + PowerSeries.C varY * PowerSeries.X ^ 2) *
          PowerSeries.invOfUnit
            (1 - PowerSeries.X - PowerSeries.C varX * PowerSeries.X ^ 2 -
              PowerSeries.C varY * PowerSeries.X ^ 2) 1) := by
  have hcc : PowerSeries.constantCoeff
      (1 - PowerSeries.C varE * PowerSeries.X -
        PowerSeries.C rVarX * PowerSeries.C varE * PowerSeries.X ^ 2 -
        PowerSeries.C rVarY * PowerSeries.C varE * PowerSeries.X ^ 2) = 1 := by
    simp [map_sub, map_mul, map_pow]
  have hmap := congrArg (PowerSeries.map dropEmpty) cisCycleRefinedSeries_eq
  rw [map_mul, map_invOfUnit_one dropEmpty hcc] at hmap
  simp only [map_sub, map_add, map_mul, map_pow, map_one, PowerSeries.map_C, PowerSeries.map_X,
    dropEmpty_varE, dropEmpty_rVarX, dropEmpty_rVarY, one_mul, mul_one] at hmap
  have hco := congrArg (PowerSeries.coeff n) hmap
  have hn1 : n ≠ 1 := by omega
  rw [PowerSeries.coeff_map, show dropEmpty (PowerSeries.coeff n cisCycleRefinedSeries) =
      PowerSeries.coeff n (profileGF cisGame SimpleGraph.cycleGraph) by
    simp [cisCycleRefinedSeries, hn1, dropEmpty_refinedProfile]] at hco
  exact hco

/-- Generating function coefficient identity for the total number of `Cis` positions on `C_n`
(`n = 0` or `n ≥ 2`), giving `(1 + 2*t^2) / (1 - t - 2*t^2)`. -/
theorem cis_cycle_total_gf_coeff {n : ℕ} (hn : n = 0 ∨ 2 ≤ n) :
    PowerSeries.coeff n (totalGF cisGame SimpleGraph.cycleGraph) =
      PowerSeries.coeff n
        ((1 + 2 * PowerSeries.X ^ 2) *
          PowerSeries.invOfUnit (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2) 1) := by
  have hcc : PowerSeries.constantCoeff
      (1 - PowerSeries.X - PowerSeries.C varX * PowerSeries.X ^ 2 -
        PowerSeries.C varY * PowerSeries.X ^ 2) = 1 := by
    simp [map_sub, map_mul, map_pow]
  have hco := congrArg bivariateToTotal (cis_cycle_gf_coeff hn)
  rw [coeff_profileGF, ← totalPositions_eq_bivariateToTotal,
    ← coeff_totalGF _ SimpleGraph.cycleGraph, ← PowerSeries.coeff_map] at hco
  have hmap : PowerSeries.map bivariateToTotal
      ((1 + PowerSeries.C varX * PowerSeries.X ^ 2 + PowerSeries.C varY * PowerSeries.X ^ 2) *
        PowerSeries.invOfUnit
          (1 - PowerSeries.X - PowerSeries.C varX * PowerSeries.X ^ 2 -
            PowerSeries.C varY * PowerSeries.X ^ 2) 1) =
      (1 + 2 * PowerSeries.X ^ 2) *
        PowerSeries.invOfUnit (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2) 1 := by
    rw [map_mul, map_invOfUnit_one bivariateToTotal hcc]
    simp only [map_sub, map_add, map_mul, map_pow, map_one, PowerSeries.map_C, PowerSeries.map_X,
      bivariateToTotal_varX, bivariateToTotal_varY, one_mul]
    congr 1; · ring
    congr 1; ring
  rwa [hmap] at hco

/-- Counterexample refuting the literal `Cis` cycle bivariate generating function numerator
`1 + x^2 t^2 + y^2 t^2`: at `n = 4` and `x = y = 2`, the `t^4` coefficient evaluates to `49`,
whereas the literal formula evaluates to `69`. -/
theorem cis_cycle_gf_literal_false :
    PowerSeries.coeff 4 (profileGF cisGame SimpleGraph.cycleGraph) ≠
      PowerSeries.coeff 4
        ((1 + PowerSeries.C (varX ^ 2) * PowerSeries.X ^ 2 +
            PowerSeries.C (varY ^ 2) * PowerSeries.X ^ 2) *
          PowerSeries.invOfUnit
            (1 - PowerSeries.X - PowerSeries.C varX * PowerSeries.X ^ 2 -
              PowerSeries.C varY * PowerSeries.X ^ 2) 1) := by
  intro h
  let ev : MvPolynomial Player ℤ →+* ℤ := MvPolynomial.eval fun _ : Player ↦ (2 : ℤ)
  have hevL : ev (PowerSeries.coeff 4 (profileGF cisGame SimpleGraph.cycleGraph)) = 49 := by
    rw [coeff_profileGF, ← dropEmpty_refinedProfile, cis_cycle_refinedProfile_step (le_refl 4),
      cis_cycle_refinedProfile_three, cis_cycle_refinedProfile_two]
    simp only [ev, map_add, map_mul, map_pow, map_ofNat, dropEmpty_varE, dropEmpty_rVarX,
      dropEmpty_rVarY, eval_varX, eval_varY]
    norm_num
  have hcc : PowerSeries.constantCoeff
      (1 - PowerSeries.X - PowerSeries.C varX * PowerSeries.X ^ 2 -
        PowerSeries.C varY * PowerSeries.X ^ 2) = 1 := by simp [map_sub, map_mul, map_pow]
  let S : PowerSeries ℤ :=
    (1 + 8 * PowerSeries.X ^ 2) *
      PowerSeries.invOfUnit (1 - PowerSeries.X - 4 * PowerSeries.X ^ 2) 1
  have hevR : ev (PowerSeries.coeff 4
        ((1 + PowerSeries.C (varX ^ 2) * PowerSeries.X ^ 2 +
            PowerSeries.C (varY ^ 2) * PowerSeries.X ^ 2) *
          PowerSeries.invOfUnit
            (1 - PowerSeries.X - PowerSeries.C varX * PowerSeries.X ^ 2 -
              PowerSeries.C varY * PowerSeries.X ^ 2) 1)) = PowerSeries.coeff 4 S := by
    rw [← PowerSeries.coeff_map]
    congr 1
    rw [map_mul, map_invOfUnit_one ev hcc]
    simp only [ev, S, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_C,
      PowerSeries.map_X, eval_varX, eval_varY]
    congr 1
    · ring
    · congr 1; ring
  have hS : S - PowerSeries.X ^ 1 * S - PowerSeries.C (4 : ℤ) * PowerSeries.X ^ 2 * S =
      1 + PowerSeries.C (8 : ℤ) * PowerSeries.X ^ 2 := by
    have hccS :
        PowerSeries.constantCoeff ((1 : PowerSeries ℤ) - PowerSeries.X - 4 * PowerSeries.X ^ 2) =
          1 := by
      simp [map_sub, map_mul, map_pow]
    have hm := (eq_mul_invOfUnit_one_iff hccS).mp (rfl : S = _)
    have hL : S * (1 - PowerSeries.X - 4 * PowerSeries.X ^ 2) =
        S - PowerSeries.X ^ 1 * S - PowerSeries.C (4 : ℤ) * PowerSeries.X ^ 2 * S := by
      simp only [map_ofNat, pow_one]; ring
    have hR : (1 : PowerSeries ℤ) + 8 * PowerSeries.X ^ 2 =
        1 + PowerSeries.C (8 : ℤ) * PowerSeries.X ^ 2 := by simp
    rwa [hL, hR] at hm
  have hc0 := congrArg (PowerSeries.coeff 0) hS
  have hc1 := congrArg (PowerSeries.coeff 1) hS
  have hc2 := congrArg (PowerSeries.coeff 2) hS
  have hc3 := congrArg (PowerSeries.coeff 3) hS
  have hc4 := congrArg (PowerSeries.coeff 4) hS
  simp only [LinearMap.map_sub, LinearMap.map_add, coeff_X_pow_mul_eq, coeff_C_mul_X_pow_mul,
    PowerSeries.coeff_one, PowerSeries.coeff_C_mul_X_pow] at hc0 hc1 hc2 hc3 hc4
  norm_num at hc0 hc1 hc2 hc3 hc4
  have hceq := congrArg ev h
  rw [hevL, hevR] at hceq
  omega

end CisCycles

/-! ### 3. `Col` and `Snort` on Cycles -/

section ColSnortCycles

private lemma col_path_total_gf_cleared :
    totalGF colGame SimpleGraph.pathGraph * (1 - 2 * PowerSeries.X - PowerSeries.X ^ 2) =
      1 + PowerSeries.X := by
  have hcc : PowerSeries.constantCoeff
      (1 - (PowerSeries.C varX * PowerSeries.C varY * PowerSeries.X ^ 2 +
        PowerSeries.X * (1 + PowerSeries.C varX * PowerSeries.X) *
          (1 + PowerSeries.C varY * PowerSeries.X))) = 1 := by
    simp [map_sub, map_add, map_mul, map_pow]
  have hmap := congrArg (PowerSeries.map bivariateToTotal)
    ((eq_mul_invOfUnit_one_iff hcc).mp col_path_gf)
  rw [map_mul, map_bivariateToTotal_profileGF] at hmap
  simp only [map_sub, map_add, map_mul, map_pow, map_one, PowerSeries.map_C, PowerSeries.map_X,
    bivariateToTotal_varX, bivariateToTotal_varY, one_mul] at hmap
  have h1 : (1 - (PowerSeries.X ^ 2 + PowerSeries.X * (1 + PowerSeries.X) *
      (1 + PowerSeries.X)) : PowerSeries ℤ) =
      (1 - 2 * PowerSeries.X - PowerSeries.X ^ 2) * (1 + PowerSeries.X) := by ring
  rw [h1] at hmap
  have hinv : (1 + PowerSeries.X) * PowerSeries.invOfUnit (1 + PowerSeries.X) (1 : ℤˣ) = 1 :=
    PowerSeries.mul_invOfUnit (1 + PowerSeries.X) 1 (by simp [map_add])
  have hmul := congrArg (· * PowerSeries.invOfUnit (1 + PowerSeries.X) (1 : ℤˣ)) hmap
  simp only [mul_assoc, hinv, mul_one] at hmul
  exact hmul

private lemma snort_path_total_gf_cleared :
    totalGF snortGame SimpleGraph.pathGraph * (1 - 2 * PowerSeries.X - PowerSeries.X ^ 2) =
      1 + PowerSeries.X := by
  have hcc : PowerSeries.constantCoeff
      (1 - (PowerSeries.C varX * PowerSeries.X + PowerSeries.C varY * PowerSeries.X -
        PowerSeries.C varX * PowerSeries.C varY * PowerSeries.X ^ 2 +
        PowerSeries.X * (1 - PowerSeries.C varX * PowerSeries.C varY * PowerSeries.X ^ 2))) =
      1 := by
    simp [map_sub, map_add, map_mul, map_pow]
  have hmap := congrArg (PowerSeries.map bivariateToTotal)
    ((eq_mul_invOfUnit_one_iff hcc).mp snort_path_gf)
  rw [map_mul, map_bivariateToTotal_profileGF] at hmap
  simp only [map_sub, map_add, map_mul, map_pow, map_one, PowerSeries.map_C, PowerSeries.map_X,
    bivariateToTotal_varX, bivariateToTotal_varY, one_mul] at hmap
  have h1 : (1 - (PowerSeries.X + PowerSeries.X - PowerSeries.X ^ 2 +
      PowerSeries.X * (1 - PowerSeries.X ^ 2)) : PowerSeries ℤ) =
      (1 - 2 * PowerSeries.X - PowerSeries.X ^ 2) * (1 - PowerSeries.X) := by ring
  have h2 : (1 : PowerSeries ℤ) - PowerSeries.X ^ 2 =
      (1 + PowerSeries.X) * (1 - PowerSeries.X) := by ring
  rw [h1, h2] at hmap
  have hinv : (1 - PowerSeries.X) * PowerSeries.invOfUnit (1 - PowerSeries.X) (1 : ℤˣ) = 1 :=
    PowerSeries.mul_invOfUnit (1 - PowerSeries.X) 1 (by simp [map_sub])
  have hmul := congrArg (· * PowerSeries.invOfUnit (1 - PowerSeries.X) (1 : ℤˣ)) hmap
  simp only [mul_assoc, hinv, mul_one] at hmul
  exact hmul

private lemma path_total_rec_of_gf_cleared {G : DistanceGame}
    (hgf : totalGF G SimpleGraph.pathGraph * (1 - 2 * PowerSeries.X - PowerSeries.X ^ 2) =
      1 + PowerSeries.X) {m : ℕ} (hm : 2 ≤ m) :
    totalPositions G (SimpleGraph.pathGraph m) =
      2 * totalPositions G (SimpleGraph.pathGraph (m - 1)) +
        totalPositions G (SimpleGraph.pathGraph (m - 2)) := by
  let T := totalGF G SimpleGraph.pathGraph
  have hrew : T * (1 - 2 * PowerSeries.X - PowerSeries.X ^ 2) =
      T - PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 1 * T - PowerSeries.X ^ 2 * T := by
    simp only [map_ofNat, pow_one]; ring
  have hc := congrArg (PowerSeries.coeff m) hgf
  rw [hrew] at hc
  simp only [LinearMap.map_sub, LinearMap.map_add, coeff_C_mul_X_pow_mul, coeff_X_pow_mul_eq,
    PowerSeries.coeff_one, PowerSeries.coeff_X] at hc
  have hm1 : 1 ≤ m := by omega
  have hm0 : m ≠ 0 := by omega
  have hm1' : m ≠ 1 := by omega
  simp only [hm, hm1, hm0, hm1', ↓reduceIte, T, coeff_totalGF] at hc
  omega

private lemma col_path_total_rec {m : ℕ} (hm : 2 ≤ m) :
    totalPositions colGame (SimpleGraph.pathGraph m) =
      2 * totalPositions colGame (SimpleGraph.pathGraph (m - 1)) +
        totalPositions colGame (SimpleGraph.pathGraph (m - 2)) :=
  path_total_rec_of_gf_cleared col_path_total_gf_cleared hm

private lemma snort_path_total_rec {m : ℕ} (hm : 2 ≤ m) :
    totalPositions snortGame (SimpleGraph.pathGraph m) =
      2 * totalPositions snortGame (SimpleGraph.pathGraph (m - 1)) +
        totalPositions snortGame (SimpleGraph.pathGraph (m - 2)) :=
  path_total_rec_of_gf_cleared snort_path_total_gf_cleared hm

private def playerOpp : Player → Player
  | .left => .right
  | .right => .left

private lemma playerOpp_invol (p : Player) : playerOpp (playerOpp p) = p := by
  cases p <;> rfl

private lemma playerOpp_eq_iff_ne (p q : Player) : q = playerOpp p ↔ p ≠ q := by
  cases p <;> cases q <;> decide

private def isPartnerColoring {V : Type*} (σ : Player → Player) (B : SimpleGraph V)
    (f : V → Option Player) : Prop :=
  ∀ u v : V, B.Adj u v → ∀ p q : Player, f u = some p → f v = some q → q = σ p

private noncomputable def partnerColorings {V : Type*} [Fintype V]
    (σ : Player → Player) (B : SimpleGraph V) : Finset (V → Option Player) := by
  classical exact Finset.univ.filter (isPartnerColoring σ B)

private lemma mem_partnerColorings {V : Type*} [Fintype V] (σ : Player → Player)
    (B : SimpleGraph V) (f : V → Option Player) :
    f ∈ partnerColorings σ B ↔ isPartnerColoring σ B f := by
  classical simp [partnerColorings]

private lemma legalColorings_col_eq_partner {V : Type*} [Fintype V] (B : SimpleGraph V) :
    legalColorings colGame B = partnerColorings playerOpp B := by
  ext f; simp [mem_legalColorings, mem_partnerColorings, isLegalColoring_col_iff,
    isPartnerColoring, playerOpp_eq_iff_ne]

private lemma legalColorings_snort_eq_partner {V : Type*} [Fintype V] (B : SimpleGraph V) :
    legalColorings snortGame B = partnerColorings id B := by
  ext f
  simp only [mem_legalColorings, mem_partnerColorings, isLegalColoring_snort_iff,
    isPartnerColoring, id_eq]
  exact ⟨fun h u v huv p q hu hv ↦ (h u v huv p q hu hv).symm,
    fun h u v huv p q hu hv ↦ (h u v huv p q hu hv).symm⟩

private lemma fin_cons_none_mem_partner_cycle_iff (σ : Player → Player) (k : ℕ)
    (g : Fin (k + 1) → Option Player) :
    Fin.cons none g ∈ partnerColorings σ (SimpleGraph.cycleGraph (k + 2)) ↔
      g ∈ partnerColorings σ (SimpleGraph.pathGraph (k + 1)) := by
  simp only [mem_partnerColorings, isPartnerColoring]
  refine ⟨fun h i j hij p q hi hj ↦ h i.succ j.succ ((cycleGraph_adj_succ_iff i j).mpr hij)
      p q (by simpa using hi) (by simpa using hj), fun h u v huv p q hu hv ↦ ?_⟩
  revert huv hu hv
  refine Fin.cases (fun _ hu _ ↦ by simp at hu) (fun i' hu ↦ ?_) u
  revert hu
  refine Fin.cases (fun _ _ hv ↦ by simp at hv) (fun j' hij hi hj ↦ ?_) v
  rw [cycleGraph_adj_succ_iff] at hij
  exact h i' j' hij p q (by simpa using hi) (by simpa using hj)

private lemma fin_cons_none_mem_partner_path_iff (σ : Player → Player) (k : ℕ)
    (g : Fin k → Option Player) :
    Fin.cons none g ∈ partnerColorings σ (SimpleGraph.pathGraph (k + 1)) ↔
      g ∈ partnerColorings σ (SimpleGraph.pathGraph k) := by
  simp only [mem_partnerColorings, isPartnerColoring]
  refine ⟨fun h i j hij p q hi hj ↦ h i.succ j.succ (by simpa [SimpleGraph.pathGraph_adj] using hij)
      p q (by simpa using hi) (by simpa using hj), fun h u v huv p q hu hv ↦ ?_⟩
  revert huv hu hv
  refine Fin.cases (fun _ hu _ ↦ by simp at hu) (fun i' hu ↦ ?_) u
  revert hu
  refine Fin.cases (fun _ _ hv ↦ by simp at hv) (fun j' hij hi hj ↦ ?_) v
  exact h i' j' (by simpa [SimpleGraph.pathGraph_adj] using hij) p q
    (by simpa using hi) (by simpa using hj)

private lemma card_partner_cycle_head_none (σ : Player → Player) (k : ℕ) :
    ((partnerColorings σ (SimpleGraph.cycleGraph (k + 2))).filter (fun f ↦ f 0 = none)).card =
      (partnerColorings σ (SimpleGraph.pathGraph (k + 1))).card :=
  card_filter_finCons _ _ none (fin_cons_none_mem_partner_cycle_iff σ k)

private lemma card_partner_path_head_none (σ : Player → Player) (k : ℕ) :
    ((partnerColorings σ (SimpleGraph.pathGraph (k + 1))).filter (fun f ↦ f 0 = none)).card =
      (partnerColorings σ (SimpleGraph.pathGraph k)).card :=
  card_filter_finCons _ _ none (fin_cons_none_mem_partner_path_iff σ k)

private lemma isPartnerColoring_fin_of_lt {n : ℕ} (σ : Player → Player)
    (hσ : ∀ p, σ (σ p) = p) {B : SimpleGraph (Fin n)} {f : Fin n → Option Player}
    (h : ∀ u v : Fin n, u.val < v.val → B.Adj u v →
      ∀ p q : Player, f u = some p → f v = some q → q = σ p) :
    isPartnerColoring σ B f := by
  intro u v huv p q hu hv
  rcases lt_trichotomy u.val v.val with hlt | heq | hgt
  · exact h u v hlt huv p q hu hv
  · exact absurd (Fin.ext heq) huv.ne
  · rw [h v u hgt huv.symm q p hv hu, hσ]

private lemma cycleGraph_adj_of_lt {k : ℕ} {u v : Fin (k + 2)}
    (hlt : u.val < v.val) (huv : (SimpleGraph.cycleGraph (k + 2)).Adj u v) :
    u.val + 1 = v.val ∨ (u.val = 0 ∧ v.val = k + 1) := by
  rcases (cycleGraph_adj_iff_val u v).mp huv with (h | h) | (h | h) <;> omega

private lemma fin_cons_snoc_zero {m : ℕ} (c0 : Option Player) (h : Fin (m + 2) → Option Player)
    (clast : Option Player) :
    (Fin.cons c0 (Fin.snoc h clast) : Fin (m + 4) → Option Player) 0 = c0 := rfl

private lemma fin_cons_snoc_one {m : ℕ} (c0 : Option Player) (h : Fin (m + 2) → Option Player)
    (clast : Option Player) :
    (Fin.cons c0 (Fin.snoc h clast) : Fin (m + 4) → Option Player) 1 = h 0 := by
  rw [show (1 : Fin (m + 4)) = (0 : Fin (m + 2)).castSucc.succ from rfl,
    Fin.cons_succ, Fin.snoc_castSucc]

private lemma fin_cons_snoc_mid {m : ℕ} (c0 : Option Player) (h : Fin (m + 2) → Option Player)
    (clast : Option Player) (i : Fin (m + 2)) :
    (Fin.cons c0 (Fin.snoc h clast) : Fin (m + 4) → Option Player) i.castSucc.succ = h i := by
  rw [Fin.cons_succ, Fin.snoc_castSucc]

private lemma fin_cons_snoc_last {m : ℕ} (c0 : Option Player) (h : Fin (m + 2) → Option Player)
    (clast : Option Player) :
    (Fin.cons c0 (Fin.snoc h clast) : Fin (m + 4) → Option Player) (Fin.last (m + 3)) =
      clast := by
  rw [show (Fin.last (m + 3) : Fin (m + 4)) = (Fin.last (m + 2)).succ from rfl,
    Fin.cons_succ, Fin.snoc_last]

private lemma fin_cons_snoc_eta {m : ℕ} (f : Fin (m + 4) → Option Player) :
    (Fin.cons (f 0) (Fin.snoc (fun i : Fin (m + 2) ↦ f i.castSucc.succ)
      (f (Fin.last (m + 3)))) : Fin (m + 4) → Option Player) = f := by
  funext u
  rcases eq_or_ne u.val 0 with hu0 | hu0
  · have hu : u = 0 := Fin.ext hu0; rw [hu]; rfl
  · rcases eq_or_ne u.val (m + 3) with hul | hul
    · have hu : u = Fin.last (m + 3) := Fin.ext hul; rw [hu, fin_cons_snoc_last]
    · let i : Fin (m + 2) := ⟨u.val - 1, by omega⟩
      have hui : u = i.castSucc.succ := Fin.ext (by simp [i]; omega)
      rw [hui, fin_cons_snoc_mid]

private lemma partner_cycle_cons_snoc_iff (σ : Player → Player) (hσ : ∀ p, σ (σ p) = p)
    (m : ℕ) (a : Player) (h : Fin (m + 2) → Option Player) (clast : Option Player)
    (hh0 : h 0 = none ∨ h 0 = some (σ a))
    (hclast : clast = none ∨ clast = some (σ a)) :
    isPartnerColoring σ (SimpleGraph.cycleGraph (m + 4))
        (Fin.cons (some a) (Fin.snoc h clast)) ↔
      isPartnerColoring σ (SimpleGraph.pathGraph (m + 2)) h ∧
        (∀ p q : Player, h (Fin.last (m + 1)) = some p → clast = some q → q = σ p) := by
  refine ⟨fun hc ↦ ⟨fun i j hij p q hi hj ↦ ?_, fun p q hp hq ↦ ?_⟩, fun ⟨hp, hcl⟩ ↦ ?_⟩
  · have hadj : (SimpleGraph.cycleGraph (m + 4)).Adj i.castSucc.succ j.castSucc.succ := by
      rw [cycleGraph_adj_iff_val]; simp only [Fin.val_succ, Fin.val_castSucc]
      rcases SimpleGraph.pathGraph_adj.mp hij with h1 | h2 <;> omega
    exact hc _ _ hadj p q (by simpa [fin_cons_snoc_mid] using hi)
      (by simpa [fin_cons_snoc_mid] using hj)
  · have hadj : (SimpleGraph.cycleGraph (m + 4)).Adj
        (Fin.last (m + 1)).castSucc.succ (Fin.last (m + 3)) := by
      rw [cycleGraph_adj_iff_val]; simp
    exact hc _ _ hadj p q (by simpa [fin_cons_snoc_mid] using hp)
      (by simpa [fin_cons_snoc_last] using hq)
  · refine isPartnerColoring_fin_of_lt σ hσ fun u v hlt huv p q hu hv ↦ ?_
    rcases cycleGraph_adj_of_lt hlt huv with hstep | ⟨hu0, hvm⟩
    · by_cases hu0 : u.val = 0
      · have hu' : u = 0 := Fin.ext hu0
        have hv' : v = 1 := Fin.ext (by
          rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]; omega)
        rw [hu'] at hu; rw [hv'] at hv
        simp only [fin_cons_snoc_zero, fin_cons_snoc_one, Option.some.injEq] at hu hv
        subst hu; rcases hh0 with h0 | h0 <;> rw [h0] at hv
        · simp at hv
        · exact (Option.some.inj hv).symm
      · by_cases hvl : v.val = m + 3
        · have hu' : u = (Fin.last (m + 1)).castSucc.succ := Fin.ext (by simp; omega)
          have hv' : v = Fin.last (m + 3) := Fin.ext hvl
          rw [hu'] at hu; rw [hv'] at hv
          simp only [fin_cons_snoc_mid, fin_cons_snoc_last] at hu hv
          exact hcl p q hu hv
        · let i : Fin (m + 2) := ⟨u.val - 1, by omega⟩
          let j : Fin (m + 2) := ⟨v.val - 1, by omega⟩
          have hu' : u = i.castSucc.succ := Fin.ext (by simp [i]; omega)
          have hv' : v = j.castSucc.succ := Fin.ext (by simp [j]; omega)
          rw [hu'] at hu; rw [hv'] at hv
          simp only [fin_cons_snoc_mid] at hu hv
          exact hp i j (SimpleGraph.pathGraph_adj.mpr (Or.inl (by simp [i, j]; omega))) p q hu hv
    · have hu' : u = 0 := Fin.ext hu0
      have hv' : v = Fin.last (m + 3) := Fin.ext hvm
      rw [hu'] at hu; rw [hv'] at hv
      simp only [fin_cons_snoc_zero, fin_cons_snoc_last, Option.some.injEq] at hu hv
      subst hu; rcases hclast with hc | hc <;> rw [hc] at hv
      · simp at hv
      · exact (Option.some.inj hv).symm

private lemma isPartnerColoring_cycle_iff_path_and_wrap (σ : Player → Player)
    (hσ : ∀ p, σ (σ p) = p) (m : ℕ) (h : Fin (m + 2) → Option Player) :
    isPartnerColoring σ (SimpleGraph.cycleGraph (m + 2)) h ↔
      isPartnerColoring σ (SimpleGraph.pathGraph (m + 2)) h ∧
        (∀ p q : Player, h (Fin.last (m + 1)) = some p → h 0 = some q → q = σ p) := by
  refine ⟨fun hc ↦ ⟨fun i j hij ↦ hc i j ?_, fun p q hp hq ↦ hc (Fin.last (m + 1)) 0 ?_ p q hp hq⟩,
      fun ⟨hp, hw⟩ ↦ isPartnerColoring_fin_of_lt σ hσ fun u v hlt huv p q hu hv ↦ ?_⟩
  · rw [cycleGraph_adj_iff_val]; rcases SimpleGraph.pathGraph_adj.mp hij with h1 | h2 <;> omega
  · rw [cycleGraph_adj_iff_val]; simp
  · rcases cycleGraph_adj_of_lt hlt huv with hstep | ⟨hu0, hvm⟩
    · exact hp u v (SimpleGraph.pathGraph_adj.mpr (Or.inl hstep)) p q hu hv
    · have hu' : u = 0 := Fin.ext hu0
      have hv' : v = Fin.last (m + 1) := Fin.ext hvm
      rw [hu'] at hu; rw [hv'] at hv
      rw [hw q p hv hu, hσ]

private lemma partner_cycle_adj_neighbors (σ : Player → Player) (m : ℕ) (a : Player)
    {f : Fin (m + 4) → Option Player} (hf : isPartnerColoring σ (SimpleGraph.cycleGraph (m + 4)) f)
    (hf0 : f 0 = some a) :
    (f 1 = none ∨ f 1 = some (σ a)) ∧
      (f (Fin.last (m + 3)) = none ∨ f (Fin.last (m + 3)) = some (σ a)) := by
  have ha1 : (SimpleGraph.cycleGraph (m + 4)).Adj 0 1 := by rw [cycleGraph_adj_iff_val]; simp
  have halast : (SimpleGraph.cycleGraph (m + 4)).Adj 0 (Fin.last (m + 3)) := by
    rw [cycleGraph_adj_iff_val]; simp
  refine ⟨?_, ?_⟩
  · cases h1 : f 1 with
    | none => exact Or.inl rfl
    | some q => exact Or.inr (congrArg some (hf 0 1 ha1 a q hf0 h1))
  · cases hlast : f (Fin.last (m + 3)) with
    | none => exact Or.inl rfl
    | some q => exact Or.inr (congrArg some (hf 0 (Fin.last (m + 3)) halast a q hf0 hlast))

private lemma partner_cycle_case00_card (σ : Player → Player) (hσ : ∀ p, σ (σ p) = p)
    (m : ℕ) (a : Player) :
    ((partnerColorings σ (SimpleGraph.cycleGraph (m + 4))).filter
        (fun f ↦ f 0 = some a ∧ f 1 = none ∧ f (Fin.last (m + 3)) = none)).card =
      (partnerColorings σ (SimpleGraph.pathGraph (m + 1))).card := by
  refine Finset.card_bij (fun f _ (i : Fin (m + 1)) ↦ f i.castSucc.succ.succ) ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_filter, mem_partnerColorings] at hf
    rw [mem_partnerColorings, ← mem_partnerColorings,
      ← fin_cons_none_mem_partner_path_iff σ (m + 1), mem_partnerColorings]
    have h1 : f (0 : Fin (m + 2)).castSucc.succ = none := by
      simpa only [show (0 : Fin (m + 2)).castSucc.succ = (1 : Fin (m + 4)) from rfl] using hf.2.2.1
    have hf' := hf.1
    rw [← fin_cons_snoc_eta f, hf.2.1, hf.2.2.2] at hf'
    have hcon : (fun i : Fin (m + 2) ↦ f i.castSucc.succ) =
        Fin.cons none (fun i : Fin (m + 1) ↦ f i.castSucc.succ.succ) := by
      funext i; refine Fin.cases h1 (fun _ ↦ rfl) i
    rw [← hcon]
    exact ((partner_cycle_cons_snoc_iff σ hσ m a _ none (Or.inl h1) (Or.inl rfl)).mp hf').1
  · intro f₁ hf₁ f₂ hf₂ heq
    rw [Finset.mem_filter] at hf₁ hf₂
    funext u
    refine Fin.cases (hf₁.2.1.trans hf₂.2.1.symm) (Fin.cases (hf₁.2.2.1.trans hf₂.2.2.1.symm)
      (Fin.lastCases (by simpa using hf₁.2.2.2.trans hf₂.2.2.2.symm) (congrFun heq))) u
  · intro g hg
    rw [mem_partnerColorings] at hg
    let f : Fin (m + 4) → Option Player := Fin.cons (some a) (Fin.snoc (Fin.cons none g) none)
    have hcons : isPartnerColoring σ (SimpleGraph.pathGraph (m + 2)) (Fin.cons none g) :=
      (mem_partnerColorings _ _ _).mp
        ((fin_cons_none_mem_partner_path_iff σ (m + 1) g).mpr ((mem_partnerColorings _ _ _).mpr hg))
    refine ⟨f, Finset.mem_filter.mpr ⟨(mem_partnerColorings _ _ _).mpr ?_, ?_⟩, ?_⟩
    · exact (partner_cycle_cons_snoc_iff σ hσ m a _ none (Or.inl rfl) (Or.inl rfl)).mpr
        ⟨hcons, fun _ _ _ h' ↦ by simp at h'⟩
    · exact ⟨fin_cons_snoc_zero _ _ _, fin_cons_snoc_one _ _ _, fin_cons_snoc_last _ _ _⟩
    · funext i; exact fin_cons_snoc_mid (some a) (Fin.cons none g) none i.succ

private lemma partner_cycle_case10_card (σ : Player → Player) (hσ : ∀ p, σ (σ p) = p)
    (m : ℕ) (a : Player) :
    ((partnerColorings σ (SimpleGraph.cycleGraph (m + 4))).filter
        (fun f ↦ f 0 = some a ∧ f 1 = some (σ a) ∧ f (Fin.last (m + 3)) = none)).card =
      ((partnerColorings σ (SimpleGraph.pathGraph (m + 2))).filter
        (fun h ↦ h 0 = some (σ a))).card := by
  refine Finset.card_bij (fun f _ (i : Fin (m + 2)) ↦ f i.castSucc.succ) ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_filter, mem_partnerColorings] at hf
    rw [Finset.mem_filter, mem_partnerColorings]
    have h0 : f (0 : Fin (m + 2)).castSucc.succ = some (σ a) := by
      simpa only [show (0 : Fin (m + 2)).castSucc.succ = (1 : Fin (m + 4)) from rfl] using hf.2.2.1
    have hf' := hf.1
    rw [← fin_cons_snoc_eta f, hf.2.1, hf.2.2.2] at hf'
    exact ⟨((partner_cycle_cons_snoc_iff σ hσ m a _ none (Or.inr h0) (Or.inl rfl)).mp hf').1, h0⟩
  · intro f₁ hf₁ f₂ hf₂ heq
    rw [Finset.mem_filter] at hf₁ hf₂
    rw [← fin_cons_snoc_eta f₁, ← fin_cons_snoc_eta f₂, hf₁.2.1, hf₂.2.1, hf₁.2.2.2, hf₂.2.2.2,
      heq]
  · intro h hh
    rw [Finset.mem_filter, mem_partnerColorings] at hh
    let f : Fin (m + 4) → Option Player := Fin.cons (some a) (Fin.snoc h none)
    refine ⟨f, Finset.mem_filter.mpr ⟨(mem_partnerColorings _ _ _).mpr ?_, ?_⟩, ?_⟩
    · exact (partner_cycle_cons_snoc_iff σ hσ m a h none (Or.inr hh.2) (Or.inl rfl)).mpr
        ⟨hh.1, fun _ _ _ h' ↦ by simp at h'⟩
    · dsimp [f]
      exact ⟨fin_cons_snoc_zero _ _ _, by rw [fin_cons_snoc_one, hh.2], fin_cons_snoc_last _ _ _⟩
    · funext i; exact fin_cons_snoc_mid (some a) h none i

private lemma partner_cycle_case11_card (σ : Player → Player) (hσ : ∀ p, σ (σ p) = p)
    (m : ℕ) (a : Player) :
    ((partnerColorings σ (SimpleGraph.cycleGraph (m + 4))).filter
        (fun f ↦ f 0 = some a ∧ f 1 = some (σ a) ∧
          f (Fin.last (m + 3)) = some (σ a))).card =
      ((partnerColorings σ (SimpleGraph.cycleGraph (m + 2))).filter
        (fun h ↦ h 0 = some (σ a))).card := by
  refine Finset.card_bij (fun f _ (i : Fin (m + 2)) ↦ f i.castSucc.succ) ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_filter, mem_partnerColorings] at hf
    rw [Finset.mem_filter, mem_partnerColorings, isPartnerColoring_cycle_iff_path_and_wrap σ hσ]
    have h0 : f (0 : Fin (m + 2)).castSucc.succ = some (σ a) := by
      simpa only [show (0 : Fin (m + 2)).castSucc.succ = (1 : Fin (m + 4)) from rfl] using hf.2.2.1
    have hf' := hf.1
    rw [← fin_cons_snoc_eta f, hf.2.1, hf.2.2.2] at hf'
    have ⟨hp, hwrap⟩ :=
      (partner_cycle_cons_snoc_iff σ hσ m a _ (some (σ a)) (Or.inr h0) (Or.inr rfl)).mp hf'
    exact ⟨⟨hp, fun p q h1 hq ↦ hwrap p q h1 (hq ▸ h0.symm)⟩, h0⟩
  · intro f₁ hf₁ f₂ hf₂ heq
    rw [Finset.mem_filter] at hf₁ hf₂
    rw [← fin_cons_snoc_eta f₁, ← fin_cons_snoc_eta f₂, hf₁.2.1, hf₂.2.1, hf₁.2.2.2, hf₂.2.2.2,
      heq]
  · intro h hh
    rw [Finset.mem_filter, mem_partnerColorings,
      isPartnerColoring_cycle_iff_path_and_wrap σ hσ] at hh
    let f : Fin (m + 4) → Option Player := Fin.cons (some a) (Fin.snoc h (h 0))
    refine ⟨f, Finset.mem_filter.mpr ⟨(mem_partnerColorings _ _ _).mpr ?_, ?_⟩, ?_⟩
    · exact (partner_cycle_cons_snoc_iff σ hσ m a h (h 0) (Or.inr hh.2) (Or.inr hh.2)).mpr hh.1
    · dsimp [f]
      exact ⟨fin_cons_snoc_zero _ _ _, by rw [fin_cons_snoc_one, hh.2],
        by rw [fin_cons_snoc_last, hh.2]⟩
    · funext i; exact fin_cons_snoc_mid (some a) h (h 0) i

private lemma partner_cycle_case01_card (σ : Player → Player) (hσ : ∀ p, σ (σ p) = p)
    (m : ℕ) (a : Player) :
    ((partnerColorings σ (SimpleGraph.cycleGraph (m + 4))).filter
        (fun f ↦ f 0 = some a ∧ f 1 = none ∧ f (Fin.last (m + 3)) = some (σ a))).card =
      ((partnerColorings σ (SimpleGraph.pathGraph (m + 2))).filter
        (fun h ↦ h 0 = some (σ a))).card := by
  rw [← partner_cycle_case10_card σ hσ m a]
  have hneg1 : -(1 : Fin (m + 4)) = Fin.last (m + 3) := by
    rw [Fin.ext_iff, Fin.val_neg', Fin.val_one',
      Nat.mod_eq_of_lt (by omega : 1 < m + 4), Fin.val_last,
      Nat.mod_eq_of_lt (by omega : m + 4 - 1 < m + 4)]
    omega
  have hnegl : -(Fin.last (m + 3) : Fin (m + 4)) = 1 := neg_eq_iff_eq_neg.mpr hneg1.symm
  refine Finset.card_bij (fun f _ u ↦ f (-u)) ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_filter, mem_partnerColorings] at hf ⊢
    refine ⟨fun u v huv p q hu hv ↦ hf.1 (-u) (-v) ?_ p q hu hv, ?_⟩
    · rwa [SimpleGraph.cycleGraph_adj, neg_sub_neg, neg_sub_neg, or_comm,
        ← SimpleGraph.cycleGraph_adj]
    · simp only [neg_zero, hneg1, hnegl]; exact ⟨hf.2.1, hf.2.2.2, hf.2.2.1⟩
  · intro f₁ _ f₂ _ heq
    funext u; simpa using congrFun heq (-u)
  · intro g hg
    rw [Finset.mem_filter, mem_partnerColorings] at hg
    refine ⟨fun u ↦ g (-u), Finset.mem_filter.mpr ⟨(mem_partnerColorings _ _ _).mpr ?_, ?_⟩,
      funext fun u ↦ by simp⟩
    · exact fun u v huv p q hu hv ↦ hg.1 (-u) (-v)
        (by rwa [SimpleGraph.cycleGraph_adj, neg_sub_neg, neg_sub_neg, or_comm,
          ← SimpleGraph.cycleGraph_adj]) p q hu hv
    · simp only [neg_zero, hneg1, hnegl]; exact ⟨hg.2.1, hg.2.2.2, hg.2.2.1⟩

private lemma partner_cycle_head_some_card (σ : Player → Player) (hσ : ∀ p, σ (σ p) = p)
    (m : ℕ) (a : Player) :
    ((partnerColorings σ (SimpleGraph.cycleGraph (m + 4))).filter (fun f ↦ f 0 = some a)).card =
      (partnerColorings σ (SimpleGraph.pathGraph (m + 1))).card +
        ((partnerColorings σ (SimpleGraph.cycleGraph (m + 2))).filter
          (fun h ↦ h 0 = some (σ a))).card +
        2 * ((partnerColorings σ (SimpleGraph.pathGraph (m + 2))).filter
          (fun h ↦ h 0 = some (σ a))).card := by
  let S := partnerColorings σ (SimpleGraph.cycleGraph (m + 4))
  let Sa := S.filter (fun f ↦ f 0 = some a)
  have hsp1 := (Finset.card_filter_add_card_filter_not (s := Sa) (fun f ↦ f 1 = none)).symm
  have hsp0 := (Finset.card_filter_add_card_filter_not
    (s := Sa.filter (fun f ↦ f 1 = none)) (fun f ↦ f (Fin.last (m + 3)) = none)).symm
  have hsp2 := (Finset.card_filter_add_card_filter_not
    (s := Sa.filter (fun f ↦ ¬ f 1 = none)) (fun f ↦ f (Fin.last (m + 3)) = none)).symm
  have h00 : (Sa.filter (fun f ↦ f 1 = none)).filter (fun f ↦ f (Fin.last (m + 3)) = none) =
      S.filter (fun f ↦ f 0 = some a ∧ f 1 = none ∧ f (Fin.last (m + 3)) = none) := by
    ext f; simp [Sa, S, and_assoc]
  have h01 : (Sa.filter (fun f ↦ f 1 = none)).filter (fun f ↦ ¬ f (Fin.last (m + 3)) = none) =
      S.filter (fun f ↦ f 0 = some a ∧ f 1 = none ∧ f (Fin.last (m + 3)) = some (σ a)) := by
    ext f; simp only [Finset.mem_filter, Sa, S, mem_partnerColorings]
    exact ⟨fun ⟨⟨⟨hf, hf0⟩, hf1⟩, h⟩ ↦ ⟨hf, hf0, hf1,
      (partner_cycle_adj_neighbors σ m a hf hf0).2.resolve_left h⟩,
      fun ⟨hf, hf0, hf1, h⟩ ↦ ⟨⟨⟨hf, hf0⟩, hf1⟩, by simp [h]⟩⟩
  have h10 : (Sa.filter (fun f ↦ ¬ f 1 = none)).filter (fun f ↦ f (Fin.last (m + 3)) = none) =
      S.filter (fun f ↦ f 0 = some a ∧ f 1 = some (σ a) ∧ f (Fin.last (m + 3)) = none) := by
    ext f; simp only [Finset.mem_filter, Sa, S, mem_partnerColorings]
    exact ⟨fun ⟨⟨⟨hf, hf0⟩, h⟩, hl⟩ ↦ ⟨hf, hf0,
      (partner_cycle_adj_neighbors σ m a hf hf0).1.resolve_left h, hl⟩,
      fun ⟨hf, hf0, hf1, hl⟩ ↦ ⟨⟨⟨hf, hf0⟩, by simp [hf1]⟩, hl⟩⟩
  have h11 : (Sa.filter (fun f ↦ ¬ f 1 = none)).filter
        (fun f ↦ ¬ f (Fin.last (m + 3)) = none) =
      S.filter (fun f ↦ f 0 = some a ∧ f 1 = some (σ a) ∧
        f (Fin.last (m + 3)) = some (σ a)) := by
    ext f; simp only [Finset.mem_filter, Sa, S, mem_partnerColorings]
    exact ⟨fun ⟨⟨⟨hf, hf0⟩, h1⟩, h2⟩ ↦ ⟨hf, hf0,
      (partner_cycle_adj_neighbors σ m a hf hf0).1.resolve_left h1,
      (partner_cycle_adj_neighbors σ m a hf hf0).2.resolve_left h2⟩,
      fun ⟨hf, hf0, hf1, h2⟩ ↦ ⟨⟨⟨hf, hf0⟩, by simp [hf1]⟩, by simp [h2]⟩⟩
  rw [hsp1, hsp0, hsp2, h00, h01, h10, h11, partner_cycle_case00_card σ hσ m a,
    partner_cycle_case01_card σ hσ m a, partner_cycle_case10_card σ hσ m a,
    partner_cycle_case11_card σ hσ m a]
  omega

private lemma sum_filter_head_player_sigma {V : Type*}
    (σ : Player → Player) (hσ : ∀ p, σ (σ p) = p) (S : Finset (V → Option Player)) (v₀ : V) :
    (S.filter (fun f ↦ f v₀ = some (σ .left))).card +
        (S.filter (fun f ↦ f v₀ = some (σ .right))).card =
      (S.filter (fun f ↦ f v₀ = some .left)).card +
        (S.filter (fun f ↦ f v₀ = some .right)).card := by
  have hne : σ .left ≠ σ .right := fun heq ↦ by
    have := congrArg σ heq; rw [hσ, hσ] at this; cases this
  cases hl : σ .left <;> cases hr : σ .right <;> simp_all [add_comm]

private lemma partner_cycle_card_rec (σ : Player → Player) (hσ : ∀ p, σ (σ p) = p)
    (hpath : ∀ k : ℕ, 2 ≤ k →
      (partnerColorings σ (SimpleGraph.pathGraph k)).card =
        2 * (partnerColorings σ (SimpleGraph.pathGraph (k - 1))).card +
          (partnerColorings σ (SimpleGraph.pathGraph (k - 2))).card)
    {n : ℕ} (hn : 4 ≤ n) :
    (partnerColorings σ (SimpleGraph.cycleGraph n)).card =
      (partnerColorings σ (SimpleGraph.pathGraph (n - 1))).card +
        3 * (partnerColorings σ (SimpleGraph.pathGraph (n - 3))).card +
        2 * (partnerColorings σ (SimpleGraph.pathGraph (n - 4))).card +
        (partnerColorings σ (SimpleGraph.cycleGraph (n - 2))).card := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 3 = m + 1 by omega,
    show m + 4 - 4 = m by omega, show m + 4 - 2 = m + 2 by omega]
  have hcn := card_colorings_split_vertex (partnerColorings σ (SimpleGraph.cycleGraph (m + 4))) 0
  have hcn2 := card_colorings_split_vertex (partnerColorings σ (SimpleGraph.cycleGraph (m + 2))) 0
  have hpn2 := card_colorings_split_vertex (partnerColorings σ (SimpleGraph.pathGraph (m + 2))) 0
  have hc0 : ((partnerColorings σ (SimpleGraph.cycleGraph (m + 4))).filter
      (fun f ↦ f 0 = none)).card =
      (partnerColorings σ (SimpleGraph.pathGraph (m + 3))).card :=
    card_partner_cycle_head_none σ (m + 2)
  have hc2_0 := card_partner_cycle_head_none σ m
  have hp2_0 : ((partnerColorings σ (SimpleGraph.pathGraph (m + 2))).filter
      (fun f ↦ f 0 = none)).card =
      (partnerColorings σ (SimpleGraph.pathGraph (m + 1))).card :=
    card_partner_path_head_none σ (m + 1)
  have hL := partner_cycle_head_some_card σ hσ m .left
  have hR := partner_cycle_head_some_card σ hσ m .right
  have hsc := sum_filter_head_player_sigma σ hσ
    (partnerColorings σ (SimpleGraph.cycleGraph (m + 2))) 0
  have hsp := sum_filter_head_player_sigma σ hσ
    (partnerColorings σ (SimpleGraph.pathGraph (m + 2))) 0
  have hrec2 := hpath (m + 2) (by omega)
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega] at hrec2
  omega

/-- Recurrence for the total number of legal positions of `Col` on `C_n` for `n ≥ 4`. -/
theorem col_cycle_total_rec {n : ℕ} (hn : 4 ≤ n) :
    totalPositions colGame (SimpleGraph.cycleGraph n) =
      totalPositions colGame (SimpleGraph.pathGraph (n - 1)) +
        3 * totalPositions colGame (SimpleGraph.pathGraph (n - 3)) +
        2 * totalPositions colGame (SimpleGraph.pathGraph (n - 4)) +
        totalPositions colGame (SimpleGraph.cycleGraph (n - 2)) := by
  simp only [totalPositions_eq_card_legalColorings, legalColorings_col_eq_partner]
  refine partner_cycle_card_rec playerOpp playerOpp_invol (fun k hk ↦ ?_) hn
  simpa only [totalPositions_eq_card_legalColorings, legalColorings_col_eq_partner] using
    col_path_total_rec hk

/-- Recurrence for the total number of legal positions of `Snort` on `C_n` for `n ≥ 4`. -/
theorem snort_cycle_total_rec {n : ℕ} (hn : 4 ≤ n) :
    totalPositions snortGame (SimpleGraph.cycleGraph n) =
      totalPositions snortGame (SimpleGraph.pathGraph (n - 1)) +
        3 * totalPositions snortGame (SimpleGraph.pathGraph (n - 3)) +
        2 * totalPositions snortGame (SimpleGraph.pathGraph (n - 4)) +
        totalPositions snortGame (SimpleGraph.cycleGraph (n - 2)) := by
  simp only [totalPositions_eq_card_legalColorings, legalColorings_snort_eq_partner]
  refine partner_cycle_card_rec id (fun _ ↦ rfl) (fun k hk ↦ ?_) hn
  simpa only [totalPositions_eq_card_legalColorings, legalColorings_snort_eq_partner] using
    snort_path_total_rec hk

private lemma col_cycle_total_3 :
    totalPositions colGame (SimpleGraph.cycleGraph 3) = 13 := by
  have hpos : legalPositions colGame (SimpleGraph.cycleGraph 3) =
      Finset.univ.filter fun p : Finset (Fin 3) × Finset (Fin 3) ↦
        Disjoint p.1 p.2 ∧ (∀ u ∈ p.1, ∀ v ∈ p.1, u = v) ∧ (∀ u ∈ p.2, ∀ v ∈ p.2, u = v) := by
    ext ⟨L, R⟩
    rw [mem_legalPositions, isLegalPosition_iff, SimpleGraph.cycleGraph_three_eq_top]
    simp only [colGame_sameDist, colGame_oppDist, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      IsEmpty.forall_iff, implies_true, and_true, forall_eq, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨fun ⟨hd, hL, hR⟩ ↦ ⟨hd, fun u hu v hv ↦ by_contra fun hne ↦ hL u hu v hv hne
        (by simp [hne]), fun u hu v hv ↦ by_contra fun hne ↦ hR u hu v hv hne (by simp [hne])⟩,
      fun ⟨hd, hL, hR⟩ ↦ ⟨hd, fun u hu v hv huv _ ↦ huv (hL u hu v hv),
        fun u hu v hv huv _ ↦ huv (hR u hu v hv)⟩⟩
  rw [totalPositions_def, hpos]; decide

private lemma legalPositions_snort_top (n : ℕ) :
    legalPositions snortGame (⊤ : SimpleGraph (Fin n)) =
      Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) ↦
        Disjoint p.1 p.2 ∧ (p.1 = ∅ ∨ p.2 = ∅) := by
  ext ⟨L, R⟩
  rw [mem_legalPositions, isLegalPosition_iff]
  simp only [snortGame_sameDist, snortGame_oppDist, Set.mem_empty_iff_false, IsEmpty.forall_iff,
    implies_true, true_and, Set.mem_singleton_iff, forall_eq, Finset.mem_filter, Finset.mem_univ]
  refine ⟨fun ⟨hd, ho⟩ ↦ ⟨hd, ?_⟩, fun ⟨hd, hLR⟩ ↦ ⟨hd, fun u hu v hv ↦ by
      rcases hLR with rfl | rfl <;> simp at hu hv⟩⟩
  by_cases hL : L = ∅
  · exact Or.inl hL
  · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hL
    refine Or.inr (Finset.eq_empty_of_forall_notMem fun v hv ↦ ?_)
    have hne : u ≠ v := fun heq ↦ Finset.disjoint_left.mp hd hu (heq ▸ hv)
    exact ho u hu v hv (by simp [hne])

private lemma path_totals_small {G : DistanceGame}
    (hrec : ∀ m, 2 ≤ m → totalPositions G (SimpleGraph.pathGraph m) =
      2 * totalPositions G (SimpleGraph.pathGraph (m - 1)) +
        totalPositions G (SimpleGraph.pathGraph (m - 2))) :
    totalPositions G (SimpleGraph.pathGraph 0) = 1 ∧
      totalPositions G (SimpleGraph.pathGraph 1) = 3 ∧
      totalPositions G (SimpleGraph.pathGraph 2) = 7 ∧
      totalPositions G (SimpleGraph.pathGraph 3) = 17 ∧
      totalPositions G (SimpleGraph.pathGraph 4) = 41 ∧
      totalPositions G (SimpleGraph.pathGraph 5) = 99 ∧
      totalPositions G (SimpleGraph.pathGraph 6) = 239 := by
  have p0 : totalPositions G (SimpleGraph.pathGraph 0) = 1 := totalPositions_fin_zero _ _
  have p1 : totalPositions G (SimpleGraph.pathGraph 1) = 3 := totalPositions_fin_one _ _
  have p2 : totalPositions G (SimpleGraph.pathGraph 2) = 7 := by rw [hrec 2 (by omega), p1, p0]
  have p3 : totalPositions G (SimpleGraph.pathGraph 3) = 17 := by rw [hrec 3 (by omega), p2, p1]
  have p4 : totalPositions G (SimpleGraph.pathGraph 4) = 41 := by rw [hrec 4 (by omega), p3, p2]
  have p5 : totalPositions G (SimpleGraph.pathGraph 5) = 99 := by rw [hrec 5 (by omega), p4, p3]
  have p6 : totalPositions G (SimpleGraph.pathGraph 6) = 239 := by rw [hrec 6 (by omega), p5, p4]
  exact ⟨p0, p1, p2, p3, p4, p5, p6⟩

/-- Concrete values of total `Col` positions on `C_4`, `C_5`, and `C_6` (`35, 81, 199`),
matching OEIS A051927. -/
theorem col_cycle_total_4_5_6 :
    totalPositions colGame (SimpleGraph.cycleGraph 4) = 35 ∧
      totalPositions colGame (SimpleGraph.cycleGraph 5) = 81 ∧
      totalPositions colGame (SimpleGraph.cycleGraph 6) = 199 := by
  obtain ⟨p0, p1, p2, p3, p4, p5, _⟩ := path_totals_small fun _ ↦ col_path_total_rec
  have c2 : totalPositions colGame (SimpleGraph.cycleGraph 2) = 7 := by
    rw [SimpleGraph.cycleGraph_two_eq_top]; exact totalPositions_colGame_top_fin_two
  have c4 : totalPositions colGame (SimpleGraph.cycleGraph 4) = 35 := by
    rw [col_cycle_total_rec (le_refl 4), p3, p1, p0, c2]
  have c5 : totalPositions colGame (SimpleGraph.cycleGraph 5) = 81 := by
    rw [col_cycle_total_rec (by omega), p4, p2, p1, col_cycle_total_3]
  have c6 : totalPositions colGame (SimpleGraph.cycleGraph 6) = 199 := by
    rw [col_cycle_total_rec (by omega), p5, p3, p2, c4]
  exact ⟨c4, c5, c6⟩

/-- Concrete values of total `Snort` positions on `C_4`, `C_5`, and `C_6` (`35, 83, 199`),
matching OEIS A124696. -/
theorem snort_cycle_total_4_5_6 :
    totalPositions snortGame (SimpleGraph.cycleGraph 4) = 35 ∧
      totalPositions snortGame (SimpleGraph.cycleGraph 5) = 83 ∧
      totalPositions snortGame (SimpleGraph.cycleGraph 6) = 199 := by
  obtain ⟨p0, p1, p2, p3, p4, p5, _⟩ := path_totals_small fun _ ↦ snort_path_total_rec
  have c2 : totalPositions snortGame (SimpleGraph.cycleGraph 2) = 7 := by
    rw [SimpleGraph.cycleGraph_two_eq_top, totalPositions_def, legalPositions_snort_top]; decide
  have c3 : totalPositions snortGame (SimpleGraph.cycleGraph 3) = 15 := by
    rw [SimpleGraph.cycleGraph_three_eq_top, totalPositions_def, legalPositions_snort_top]; decide
  have c4 : totalPositions snortGame (SimpleGraph.cycleGraph 4) = 35 := by
    rw [snort_cycle_total_rec (le_refl 4), p3, p1, p0, c2]
  have c5 : totalPositions snortGame (SimpleGraph.cycleGraph 5) = 83 := by
    rw [snort_cycle_total_rec (by omega), p4, p2, p1, c3]
  have c6 : totalPositions snortGame (SimpleGraph.cycleGraph 6) = 199 := by
    rw [snort_cycle_total_rec (by omega), p5, p3, p2, c4]
  exact ⟨c4, c5, c6⟩

/-- Verification at `n = 7` that replacing `2 * P_{n-4}` by `2 * C_{n-4}` in the `Col` cycle
recurrence produces `469 ≠ 477`, confirming that the `2 * P_{n-4}` term is exact. -/
theorem col_cycle_7_proof_typo_ne :
    totalPositions colGame (SimpleGraph.cycleGraph 7) = 477 ∧
      totalPositions colGame (SimpleGraph.pathGraph 6) +
        3 * totalPositions colGame (SimpleGraph.pathGraph 4) +
        2 * totalPositions colGame (SimpleGraph.cycleGraph 3) +
        totalPositions colGame (SimpleGraph.cycleGraph 5) = 469 ∧
      totalPositions colGame (SimpleGraph.cycleGraph 7) ≠
        totalPositions colGame (SimpleGraph.pathGraph 6) +
          3 * totalPositions colGame (SimpleGraph.pathGraph 4) +
          2 * totalPositions colGame (SimpleGraph.cycleGraph 3) +
          totalPositions colGame (SimpleGraph.cycleGraph 5) := by
  obtain ⟨_, _, _, p3, p4, _, p6⟩ := path_totals_small fun _ ↦ col_path_total_rec
  obtain ⟨_, c5, _⟩ := col_cycle_total_4_5_6
  have c7 : totalPositions colGame (SimpleGraph.cycleGraph 7) = 477 := by
    rw [col_cycle_total_rec (by omega), p6, p4, p3, c5]
  have hbad : totalPositions colGame (SimpleGraph.pathGraph 6) +
      3 * totalPositions colGame (SimpleGraph.pathGraph 4) +
      2 * totalPositions colGame (SimpleGraph.cycleGraph 3) +
      totalPositions colGame (SimpleGraph.cycleGraph 5) = 469 := by
    rw [p6, p4, col_cycle_total_3, c5]
  exact ⟨c7, hbad, by omega⟩

end ColSnortCycles

end Papers.arxiv_2111_09349
