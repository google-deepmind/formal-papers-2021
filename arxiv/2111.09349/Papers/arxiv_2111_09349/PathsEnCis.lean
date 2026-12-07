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
# Distance Games on Paths: `EnCis(k)`, `Cis`, `Col`, and `Snort`

Polynomial profiles, refined polynomial profiles, recurrences, and generating functions on path
graphs `P_n` for `EnCis(k)`, `Cis`, `Col`, and `Snort`, following Section 3 and Section 3.1 of
*The Polynomial Profile of Distance Games on Paths and Cycles* (Svenja Huntemann and Lexi A. Nash,
`arXiv:2111.09349v1`), under standard Lean axioms. Includes a disproof of the sign error in the
`Snort` path generating function formula and a proof of the corrected formula.
-/

public section

namespace Papers.arxiv_2111_09349

/-! ### 1. Power Series and Path Casting Helpers -/

section Helpers

private def pathGraphCastIso {a b : ℕ} (h : a = b) :
    SimpleGraph.pathGraph a ≃g SimpleGraph.pathGraph b where
  toEquiv := finCongr h
  map_rel_iff' := by subst h; simp

private lemma sum_filter_zero_cast {a b : ℕ} [NeZero a] [NeZero b] (h : a = b)
    (G : DistanceGame) (c : Option Player) :
    (∑ f ∈ (legalColorings G (SimpleGraph.pathGraph a)).filter (fun f ↦ f 0 = c),
      refinedColoringWeight f) =
      ∑ f ∈ (legalColorings G (SimpleGraph.pathGraph b)).filter (fun f ↦ f 0 = c),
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

end Helpers

/-! ### 2. `EnCis(k)` on Paths: Base Cases and Recurrences -/

section EnCisRecurrence

private def singleColor {n : ℕ} (vp : Fin n × Player) : Fin n → Option Player :=
  Function.update (fun _ ↦ none) vp.1 (some vp.2)

private lemma singleColor_injective {n : ℕ} : Function.Injective (singleColor (n := n)) := by
  intro ⟨v₁, p₁⟩ ⟨v₂, p₂⟩ h
  have hv := congrFun h v₁
  simp only [singleColor, Function.update_self] at hv
  by_cases hveq : v₁ = v₂
  · subst hveq; simp only [Function.update_self, Option.some.injEq] at hv; exact Prod.ext rfl hv
  · simp [Function.update_of_ne hveq] at hv

private lemma singleColor_ne_none {n : ℕ} (vp : Fin n × Player) :
    singleColor vp ≠ (fun _ ↦ none) := by
  intro h; have hv := congrFun h vp.1; simp [singleColor] at hv

private lemma legalColorings_enCis_path_le {k n : ℕ} (hn : n ≤ k) :
    legalColorings (enCisGame k) (SimpleGraph.pathGraph n) =
      by classical exact insert (fun _ ↦ none) (Finset.univ.image (singleColor (n := n))) := by
  classical
  ext f
  simp only [mem_legalColorings, isLegalColoring_enCis_path_iff, Finset.mem_insert,
    Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · by_cases hex : ∃ v : Fin n, f v ≠ none
    · obtain ⟨v, hv⟩ := hex
      cases hfv : f v with
      | none => exact absurd hfv hv
      | some p =>
        refine Or.inr ⟨v, p, funext fun w ↦ ?_⟩
        by_cases hwv : w = v
        · subst hwv; simp [singleColor, hfv]
        · simp only [singleColor, Function.update_of_ne hwv]
          rcases lt_or_gt_of_ne hwv with hlt | hlt
          · rcases hf w v hlt (by omega) with h | h
            · exact h.symm
            · simp [hfv] at h
          · rcases hf v w hlt (by omega) with h | h
            · simp [hfv] at h
            · exact h.symm
    · push Not at hex; exact Or.inl (funext hex)
  · rcases hf with rfl | ⟨v, p, rfl⟩
    · intro i j _ _; exact Or.inl rfl
    · intro i j hij _
      by_cases hiv : i = v
      · subst hiv; exact Or.inr (Function.update_of_ne (ne_of_gt hij) _ _)
      · exact Or.inl (Function.update_of_ne hiv _ _)

private lemma refinedColoringWeight_singleColor {n : ℕ} (vp : Fin n × Player) :
    refinedColoringWeight (singleColor vp) = varE ^ (n - 1) * MvPolynomial.X (some vp.2) := by
  classical
  rw [refinedColoringWeight_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ vp.1)]
  have hcard : (Finset.univ.erase vp.1).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ vp.1), Finset.card_fin]
  have hprod : (∏ w ∈ Finset.univ.erase vp.1, MvPolynomial.X (singleColor vp w)) =
      varE ^ (n - 1) := by
    rw [← hcard, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun w hw ↦ ?_
    simp [singleColor, Function.update_of_ne (Finset.mem_erase.mp hw).1, varE_def]
  rw [hprod]
  simp [singleColor, mul_comm]

/-- For `n ≤ k`, the refined polynomial profile of `EnCis(k)` on `P_n` is
`e^n + n * e^(n-1) * x + n * e^(n-1) * y`. -/
theorem enCis_path_refinedProfile_le {k n : ℕ} (hn : n ≤ k) :
    refinedProfile (enCisGame k) (SimpleGraph.pathGraph n) =
      varE ^ n + (n : MvPolynomial (Option Player) ℤ) * varE ^ (n - 1) * rVarX +
        (n : MvPolynomial (Option Player) ℤ) * varE ^ (n - 1) * rVarY := by
  classical
  rw [refinedProfile_eq_sum_refinedColoringWeight, legalColorings_enCis_path_le hn,
    Finset.sum_insert (by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rintro ⟨vp, hvp⟩; exact singleColor_ne_none vp hvp),
    Finset.sum_image (fun _ _ _ _ h ↦ singleColor_injective h)]
  have hsum : (∑ vp ∈ (Finset.univ : Finset (Fin n × Player)),
      refinedColoringWeight (singleColor vp)) =
      (n : MvPolynomial (Option Player) ℤ) * varE ^ (n - 1) * rVarX +
        (n : MvPolynomial (Option Player) ℤ) * varE ^ (n - 1) * rVarY := by
    rw [Finset.sum_congr rfl fun vp _ ↦ refinedColoringWeight_singleColor vp,
      Fintype.sum_prod_type]
    simp only [Player.sum, ← rVarX_def, ← rVarY_def, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [refinedColoringWeight_const_none, Fintype.card_fin, hsum, add_assoc]

/-- For `n ≤ k`, the bivariate polynomial profile of `EnCis(k)` on `P_n` is `1 + nx + ny`. -/
theorem enCis_path_profile_le {k n : ℕ} (hn : n ≤ k) :
    polynomialProfile (enCisGame k) (SimpleGraph.pathGraph n) =
      1 + (n : MvPolynomial Player ℤ) * varX + (n : MvPolynomial Player ℤ) * varY := by
  rw [← dropEmpty_refinedProfile, enCis_path_refinedProfile_le hn]; simp

/-- For `n ≤ k`, the total number of legal positions of `EnCis(k)` on `P_n` is `2n + 1`. -/
theorem enCis_path_total_le {k n : ℕ} (hn : n ≤ k) :
    totalPositions (enCisGame k) (SimpleGraph.pathGraph n) = 2 * n + 1 := by
  have hz : (totalPositions (enCisGame k) (SimpleGraph.pathGraph n) : ℤ) = (2 * n + 1 : ℕ) := by
    rw [totalPositions_eq_bivariateToTotal, enCis_path_profile_le hn]; simp; ring
  exact Int.ofNat.inj hz

private lemma fin_cons_none_mem_enCis_iff {k m : ℕ} (g : Fin m → Option Player) :
    Fin.cons none g ∈ legalColorings (enCisGame k) (SimpleGraph.pathGraph (m + 1)) ↔
      g ∈ legalColorings (enCisGame k) (SimpleGraph.pathGraph m) := by
  simp only [mem_legalColorings, isLegalColoring_enCis_path_iff]
  refine ⟨fun h i j hij hle ↦ ?_, fun h i j hij hle ↦ ?_⟩
  · simpa using h i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
      (by simp only [Fin.val_succ]; omega)
  · revert hij hle
    refine Fin.cases (fun _ _ ↦ Or.inl rfl) (fun i' hj ↦ ?_) i
    refine Fin.cases (fun hlt _ ↦ absurd hlt (Fin.not_lt_zero _)) (fun j' hlt hle' ↦ ?_) j hj
    exact h i' j' (Fin.succ_lt_succ_iff.mp hlt) (by simp only [Fin.val_succ] at hle'; omega)

private lemma fin_append_some_mem_enCis_iff {k r : ℕ} (p : Player) (g : Fin r → Option Player) :
    Fin.append (Fin.cons (some p) (fun _ : Fin k ↦ none)) g ∈
        legalColorings (enCisGame k) (SimpleGraph.pathGraph (k + 1 + r)) ↔
      g ∈ legalColorings (enCisGame k) (SimpleGraph.pathGraph r) := by
  simp only [mem_legalColorings, isLegalColoring_enCis_path_iff]
  refine ⟨fun h i j hij hle ↦ ?_, fun h i j hij hle ↦ ?_⟩
  · have h' := h (Fin.natAdd (k + 1) i) (Fin.natAdd (k + 1) j)
      (Fin.lt_def.mpr (by simpa using hij)) (by simp only [Fin.val_natAdd]; omega)
    simpa [Fin.append_right] using h'
  · revert hij hle
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
      refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · intro hlt _; refine Or.inr ?_; revert hlt
      refine Fin.cases (fun h0 ↦ absurd h0 (Fin.not_lt_zero _)) (fun j₁' _ ↦ ?_) j₁
      simp only [Fin.append_left, Fin.cons_succ]
    · intro _ hle'; revert hle'
      refine Fin.cases (fun hle'' ↦ ?_) (fun i₁' _ ↦ ?_) i₁
      · simp only [Fin.val_castAdd, Fin.val_zero, Fin.val_natAdd, tsub_zero] at hle''; omega
      · simp only [Fin.append_left, Fin.cons_succ]; exact Or.inl trivial
    · intro hlt _; exfalso
      have hval : (Fin.natAdd (k + 1) i₂ : ℕ) < (Fin.castAdd r j₁ : ℕ) := Fin.lt_def.mp hlt
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hval; omega
    · intro hlt hle'
      simp only [Fin.append_right]
      exact h i₂ j₂ (Fin.lt_def.mp (by simpa using hlt))
        (by simp only [Fin.val_natAdd] at hle'; omega)

private lemma enCis_path_filter_head_none {k m : ℕ} :
    (∑ f ∈ (legalColorings (enCisGame k) (SimpleGraph.pathGraph (m + 1))).filter
        (fun f ↦ f 0 = none), refinedColoringWeight f) =
      varE * refinedProfile (enCisGame k) (SimpleGraph.pathGraph m) := by
  rw [sum_filter_finCons_refinedColoringWeight _ _ _ fin_cons_none_mem_enCis_iff,
    ← refinedProfile_eq_sum_refinedColoringWeight, varE_def]

private lemma enCis_path_filter_head_some {k r : ℕ} (p : Player) :
    (∑ f ∈ (legalColorings (enCisGame k) (SimpleGraph.pathGraph (k + 1 + r))).filter
        (fun f ↦ f 0 = some p), refinedColoringWeight f) =
      MvPolynomial.X (some p) * varE ^ k *
        refinedProfile (enCisGame k) (SimpleGraph.pathGraph r) := by
  let u : Fin (k + 1) → Option Player := Fin.cons (some p) (fun _ ↦ none)
  have hcast : Fin.castAdd r (0 : Fin (k + 1)) = (0 : Fin (k + 1 + r)) := Fin.ext (by simp)
  have hfilt : (legalColorings (enCisGame k) (SimpleGraph.pathGraph (k + 1 + r))).filter
      (fun f ↦ f 0 = some p) =
      (legalColorings (enCisGame k) (SimpleGraph.pathGraph (k + 1 + r))).filter
        (fun f ↦ (fun i : Fin (k + 1) ↦ f (Fin.castAdd r i)) = u) := by
    ext f
    simp only [Finset.mem_filter, mem_legalColorings, isLegalColoring_enCis_path_iff]
    refine ⟨fun ⟨hf, hf0⟩ ↦ ⟨hf, funext fun i ↦ ?_⟩, fun ⟨hf, hfu⟩ ↦ ⟨hf, ?_⟩⟩
    · refine Fin.cases (by rw [hcast]; simpa [u] using hf0) (fun j ↦ ?_) i
      have hj0 : (0 : Fin (k + 1 + r)) < Fin.castAdd r j.succ := Fin.lt_def.mpr (by simp)
      rcases hf 0 (Fin.castAdd r j.succ) hj0 (by simp) with h0 | hj'
      · simp [hf0] at h0
      · simpa [u] using hj'
    · have h0 := congrFun hfu 0; rw [hcast] at h0; simpa [u] using h0
  rw [hfilt, sum_filter_finAppend_left_refinedColoringWeight _ _ u
      (fin_append_some_mem_enCis_iff p),
    ← refinedProfile_eq_sum_refinedColoringWeight]
  have hu : refinedColoringWeight u = MvPolynomial.X (some p) * varE ^ k := by simp [u, varE_def]
  rw [hu]

/-- For `k < n`, the refined polynomial profile of `EnCis(k)` on `P_n` satisfies
`R_n = e * R_{n-1} + (x + y) * e^k * R_{n-(k+1)}`. -/
theorem enCis_path_refinedProfile_rec {k n : ℕ} (hn : k < n) :
    refinedProfile (enCisGame k) (SimpleGraph.pathGraph n) =
      varE * refinedProfile (enCisGame k) (SimpleGraph.pathGraph (n - 1)) +
        (rVarX + rVarY) * varE ^ k *
          refinedProfile (enCisGame k) (SimpleGraph.pathGraph (n - (k + 1))) := by
  let r := n - (k + 1)
  have hr1 : n = k + 1 + r := by omega
  have hr2 : n - 1 = k + r := by omega
  have : NeZero (k + 1 + r) := ⟨by omega⟩
  have : NeZero (k + r + 1) := ⟨by omega⟩
  rw [Iso.refinedProfile_eq (pathGraphCastIso hr1),
    Iso.refinedProfile_eq (pathGraphCastIso hr2),
    refinedProfile_eq_sum_refinedColoringWeight,
    sum_colorings_split_vertex _ (0 : Fin (k + 1 + r)),
    sum_filter_zero_cast (add_right_comm k 1 r) (enCisGame k) none,
    enCis_path_filter_head_none,
    enCis_path_filter_head_some .left, enCis_path_filter_head_some .right,
    ← rVarX_def, ← rVarY_def]
  ring

/-- For `k < n`, the bivariate polynomial profile of `EnCis(k)` on `P_n` satisfies
`P_n = P_{n-1} + (x + y) * P_{n-(k+1)}`. -/
theorem enCis_path_profile_rec {k n : ℕ} (hn : k < n) :
    polynomialProfile (enCisGame k) (SimpleGraph.pathGraph n) =
      polynomialProfile (enCisGame k) (SimpleGraph.pathGraph (n - 1)) +
        (varX + varY) * polynomialProfile (enCisGame k) (SimpleGraph.pathGraph (n - (k + 1))) := by
  rw [← dropEmpty_refinedProfile, enCis_path_refinedProfile_rec hn]
  simp [dropEmpty_refinedProfile]

/-- For `k < n`, the total number of legal positions of `EnCis(k)` on `P_n` satisfies
`T_n = T_{n-1} + 2 * T_{n-(k+1)}`. -/
theorem enCis_path_total_rec {k n : ℕ} (hn : k < n) :
    totalPositions (enCisGame k) (SimpleGraph.pathGraph n) =
      totalPositions (enCisGame k) (SimpleGraph.pathGraph (n - 1)) +
        2 * totalPositions (enCisGame k) (SimpleGraph.pathGraph (n - (k + 1))) := by
  have hz : (totalPositions (enCisGame k) (SimpleGraph.pathGraph n) : ℤ) =
      ((totalPositions (enCisGame k) (SimpleGraph.pathGraph (n - 1)) +
        2 * totalPositions (enCisGame k) (SimpleGraph.pathGraph (n - (k + 1))) : ℕ) : ℤ) := by
    rw [totalPositions_eq_bivariateToTotal, enCis_path_profile_rec hn]
    simp [totalPositions_eq_bivariateToTotal]
  exact Int.ofNat.inj hz

end EnCisRecurrence

/-! ### 3. Generating Functions for `EnCis(k)` and `Cis` on Paths -/

section EnCisGF

private lemma coeff_range_sum_varE_X (k j : ℕ) :
    PowerSeries.coeff j (∑ i ∈ Finset.range k, (PowerSeries.C varE * PowerSeries.X) ^ i) =
      if j < k then varE ^ j else 0 := by
  rw [map_sum]
  simp only [mul_pow, ← map_pow, PowerSeries.coeff_C_mul_X_pow]
  split_ifs with hj
  · rw [Finset.sum_eq_single j
      (fun i _ hij ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hij)
      (fun hmem ↦ absurd (Finset.mem_range.mpr hj) hmem)]
    simp
  · exact Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun hij ↦
      absurd (hij ▸ Finset.mem_range.mp hi) hj

/-- Cleared-denominator identity for the refined generating function of `EnCis(k)` on `P_n`. -/
theorem enCis_path_refinedGF_mul (k : ℕ) :
    refinedProfileGF (enCisGame k) SimpleGraph.pathGraph *
        (1 - PowerSeries.C varE * PowerSeries.X -
          (PowerSeries.C rVarX + PowerSeries.C rVarY) * PowerSeries.C varE ^ k *
            PowerSeries.X ^ (k + 1)) =
      1 + (PowerSeries.C rVarX + PowerSeries.C rVarY) * PowerSeries.X *
        ∑ i ∈ Finset.range k, (PowerSeries.C varE * PowerSeries.X) ^ i := by
  refine PowerSeries.ext fun n ↦ ?_
  have hlhs : refinedProfileGF (enCisGame k) SimpleGraph.pathGraph *
        (1 - PowerSeries.C varE * PowerSeries.X -
          (PowerSeries.C rVarX + PowerSeries.C rVarY) * PowerSeries.C varE ^ k *
            PowerSeries.X ^ (k + 1)) =
      refinedProfileGF (enCisGame k) SimpleGraph.pathGraph -
        PowerSeries.C varE * PowerSeries.X *
          refinedProfileGF (enCisGame k) SimpleGraph.pathGraph -
        PowerSeries.C ((rVarX + rVarY) * varE ^ k) * PowerSeries.X ^ (k + 1) *
          refinedProfileGF (enCisGame k) SimpleGraph.pathGraph := by
    simp only [map_add, map_mul, map_pow]; ring
  have hrhs : (1 : PowerSeries (MvPolynomial (Option Player) ℤ)) +
        (PowerSeries.C rVarX + PowerSeries.C rVarY) * PowerSeries.X *
          ∑ i ∈ Finset.range k, (PowerSeries.C varE * PowerSeries.X) ^ i =
      1 + PowerSeries.C (rVarX + rVarY) * PowerSeries.X *
        ∑ i ∈ Finset.range k, (PowerSeries.C varE * PowerSeries.X) ^ i := by
    simp [map_add]
  rw [hlhs, hrhs, map_sub, map_sub, map_add, coeff_C_mul_X_mul, coeff_C_mul_X_pow_mul,
    coeff_C_mul_X_mul, coeff_range_sum_varE_X]
  simp only [coeff_refinedProfileGF, PowerSeries.coeff_one]
  rcases Nat.lt_trichotomy n k with hlt | hnk | hgt
  · cases n with
    | zero => simp [enCis_path_refinedProfile_le (Nat.zero_le k)]
    | succ m =>
      have hm1 : ¬(k + 1 ≤ m + 1) := by omega
      have h1m : (1 : ℕ) ≤ m + 1 := by omega
      have hmk : m < k := by omega
      have hm0 : m + 1 ≠ 0 := by omega
      simp only [h1m, hm1, hm0, Nat.add_sub_cancel, hmk, ↓reduceIte]
      rw [Nat.add_sub_cancel, enCis_path_refinedProfile_le (by omega : m + 1 ≤ k),
        enCis_path_refinedProfile_le (by omega : m ≤ k)]
      cases m with
      | zero => simp; ring
      | succ j => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
  · subst hnk
    cases n with
    | zero => simp
    | succ m =>
      have hm1 : ¬(m + 2 ≤ m + 1) := by omega
      have h1m : (1 : ℕ) ≤ m + 1 := by omega
      have hmm : m < m + 1 := Nat.lt_succ_self m
      have hm0 : m + 1 ≠ 0 := by omega
      simp only [h1m, hm1, hm0, Nat.add_sub_cancel, hmm, ↓reduceIte]
      rw [Nat.add_sub_cancel, enCis_path_refinedProfile_le (le_refl (m + 1)),
        enCis_path_refinedProfile_le (Nat.le_succ m)]
      cases m with
      | zero => simp; ring
      | succ j => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
  · have h1n : 1 ≤ n := by omega
    have hkn : k + 1 ≤ n := by omega
    have hnl : ¬(n - 1 < k) := by omega
    have hn0 : n ≠ 0 := by omega
    simp only [h1n, hkn, hnl, hn0, ↓reduceIte]
    rw [enCis_path_refinedProfile_rec hgt]; ring

/-- Single-denominator generating function for the refined polynomial profile of `EnCis(k)` on
`P_n`. -/
theorem enCis_path_refinedGF_single (k : ℕ) :
    refinedProfileGF (enCisGame k) SimpleGraph.pathGraph =
      (1 - PowerSeries.C varE * PowerSeries.X +
          (PowerSeries.C rVarX + PowerSeries.C rVarY) * PowerSeries.X *
            (1 - (PowerSeries.C varE * PowerSeries.X) ^ k)) *
        PowerSeries.invOfUnit
          ((1 - PowerSeries.C varE * PowerSeries.X) *
            (1 - PowerSeries.C varE * PowerSeries.X -
              (PowerSeries.C rVarX + PowerSeries.C rVarY) * PowerSeries.C varE ^ k *
                PowerSeries.X ^ (k + 1))) 1 := by
  have hcc : PowerSeries.constantCoeff ((1 - PowerSeries.C varE * PowerSeries.X) *
      (1 - PowerSeries.C varE * PowerSeries.X -
        (PowerSeries.C rVarX + PowerSeries.C rVarY) * PowerSeries.C varE ^ k *
          PowerSeries.X ^ (k + 1))) = 1 := by
    simp [map_sub, map_mul, map_pow]
  rw [eq_mul_invOfUnit_one_iff hcc]
  have hmul := congrArg (· * (1 - PowerSeries.C varE * PowerSeries.X))
    (enCis_path_refinedGF_mul k)
  have hgeom : (∑ i ∈ Finset.range k, (PowerSeries.C varE * PowerSeries.X) ^ i) *
      (1 - PowerSeries.C varE * PowerSeries.X) =
      1 - (PowerSeries.C varE * PowerSeries.X) ^ k := by
    have hg := geom_sum_mul (PowerSeries.C varE * PowerSeries.X) k
    linear_combination -hg
  calc
    refinedProfileGF (enCisGame k) SimpleGraph.pathGraph *
        ((1 - PowerSeries.C varE * PowerSeries.X) *
          (1 - PowerSeries.C varE * PowerSeries.X -
            (PowerSeries.C rVarX + PowerSeries.C rVarY) * PowerSeries.C varE ^ k *
              PowerSeries.X ^ (k + 1)))
        = (refinedProfileGF (enCisGame k) SimpleGraph.pathGraph *
            (1 - PowerSeries.C varE * PowerSeries.X -
              (PowerSeries.C rVarX + PowerSeries.C rVarY) * PowerSeries.C varE ^ k *
                PowerSeries.X ^ (k + 1))) * (1 - PowerSeries.C varE * PowerSeries.X) := by ring
    _ = (1 + (PowerSeries.C rVarX + PowerSeries.C rVarY) * PowerSeries.X *
          ∑ i ∈ Finset.range k, (PowerSeries.C varE * PowerSeries.X) ^ i) *
          (1 - PowerSeries.C varE * PowerSeries.X) := hmul
    _ = 1 - PowerSeries.C varE * PowerSeries.X +
          (PowerSeries.C rVarX + PowerSeries.C rVarY) * PowerSeries.X *
            ((∑ i ∈ Finset.range k, (PowerSeries.C varE * PowerSeries.X) ^ i) *
              (1 - PowerSeries.C varE * PowerSeries.X)) := by ring
    _ = 1 - PowerSeries.C varE * PowerSeries.X +
          (PowerSeries.C rVarX + PowerSeries.C rVarY) * PowerSeries.X *
            (1 - (PowerSeries.C varE * PowerSeries.X) ^ k) := by rw [hgeom]

/-- Refined generating function for `EnCis(k)` on `P_n` tracking empty vertices with `e`. -/
theorem enCis_path_refinedGF (k : ℕ) :
    refinedProfileGF (enCisGame k) SimpleGraph.pathGraph =
      ((1 : PowerSeries (MvPolynomial (Option Player) ℤ)) +
          (PowerSeries.C rVarX + PowerSeries.C rVarY) * PowerSeries.X *
            (1 - (PowerSeries.C varE * PowerSeries.X) ^ k) *
            PowerSeries.invOfUnit (1 - PowerSeries.C varE * PowerSeries.X) 1) *
        PowerSeries.invOfUnit (1 - PowerSeries.C varE * PowerSeries.X) 1 *
        PowerSeries.invOfUnit
          (1 - (PowerSeries.C rVarX + PowerSeries.C rVarY) * PowerSeries.C varE ^ k *
            PowerSeries.X ^ (k + 1) *
            PowerSeries.invOfUnit (1 - PowerSeries.C varE * PowerSeries.X) 1) 1 := by
  let E : PowerSeries (MvPolynomial (Option Player) ℤ) := PowerSeries.C varE * PowerSeries.X
  let D1 : PowerSeries (MvPolynomial (Option Player) ℤ) := 1 - E
  let S : PowerSeries (MvPolynomial (Option Player) ℤ) :=
    (PowerSeries.C rVarX + PowerSeries.C rVarY) * PowerSeries.X
  let D : PowerSeries (MvPolynomial (Option Player) ℤ) :=
    D1 - (PowerSeries.C rVarX + PowerSeries.C rVarY) * PowerSeries.C varE ^ k *
      PowerSeries.X ^ (k + 1)
  let D2 : PowerSeries (MvPolynomial (Option Player) ℤ) :=
    1 - (PowerSeries.C rVarX + PowerSeries.C rVarY) * PowerSeries.C varE ^ k *
      PowerSeries.X ^ (k + 1) * PowerSeries.invOfUnit D1 1
  have hD1 : PowerSeries.constantCoeff D1 = 1 := by simp [D1, E, map_sub, map_mul]
  have hD2 : PowerSeries.constantCoeff D2 = 1 := by simp [D2, map_sub, map_mul, map_pow]
  have hD : PowerSeries.constantCoeff D = 1 := by simp [D, D1, E, map_sub, map_mul, map_pow]
  have hinv1 : PowerSeries.invOfUnit D1 1 * D1 = 1 :=
    PowerSeries.invOfUnit_mul D1 1 (by simpa using hD1)
  have hinv2 : PowerSeries.invOfUnit D2 1 * D2 = 1 :=
    PowerSeries.invOfUnit_mul D2 1 (by simpa using hD2)
  have hD2D1 : D2 * D1 = D := by
    calc
      D2 * D1 = D1 - (PowerSeries.C rVarX + PowerSeries.C rVarY) * PowerSeries.C varE ^ k *
          PowerSeries.X ^ (k + 1) * (PowerSeries.invOfUnit D1 1 * D1) := by dsimp [D2]; ring
      _ = D := by rw [hinv1, mul_one]
  have hgeom : 1 - E ^ k = (∑ i ∈ Finset.range k, E ^ i) * D1 := by
    dsimp [D1]; rw [← neg_sub (E ^ k) 1, ← geom_sum_mul E k]; ring
  have hinv12 : PowerSeries.invOfUnit D1 1 * PowerSeries.invOfUnit D2 1 =
      PowerSeries.invOfUnit D 1 := by
    rw [← one_mul (PowerSeries.invOfUnit D 1), eq_mul_invOfUnit_one_iff hD]
    calc
      PowerSeries.invOfUnit D1 1 * PowerSeries.invOfUnit D2 1 * D
          = (PowerSeries.invOfUnit D1 1 * D1) * (PowerSeries.invOfUnit D2 1 * D2) := by
            rw [← hD2D1]; ring
      _ = 1 := by rw [hinv1, hinv2, mul_one]
  change _ = (1 + S * (1 - E ^ k) * PowerSeries.invOfUnit D1 1) *
    PowerSeries.invOfUnit D1 1 * PowerSeries.invOfUnit D2 1
  rw [mul_assoc, hinv12, eq_mul_invOfUnit_one_iff hD]
  calc
    refinedProfileGF (enCisGame k) SimpleGraph.pathGraph * D
        = 1 + S * ∑ i ∈ Finset.range k, E ^ i := enCis_path_refinedGF_mul k
    _ = 1 + S * ((∑ i ∈ Finset.range k, E ^ i) * (D1 * PowerSeries.invOfUnit D1 1)) := by
        rw [mul_comm D1 _, hinv1, mul_one]
    _ = 1 + S * (1 - E ^ k) * PowerSeries.invOfUnit D1 1 := by
        rw [← mul_assoc (∑ i ∈ Finset.range k, E ^ i) D1 _, ← hgeom]; ring

/-- Bivariate generating function for the polynomial profile of `EnCis(k)` on `P_n`. -/
theorem enCis_path_gf (k : ℕ) :
    profileGF (enCisGame k) SimpleGraph.pathGraph =
      (1 - PowerSeries.X + PowerSeries.C varX * PowerSeries.X +
          PowerSeries.C varY * PowerSeries.X -
          PowerSeries.C varX * PowerSeries.X ^ (k + 1) -
          PowerSeries.C varY * PowerSeries.X ^ (k + 1)) *
        PowerSeries.invOfUnit
          ((1 - PowerSeries.X) *
            (1 - PowerSeries.X - PowerSeries.C varX * PowerSeries.X ^ (k + 1) -
              PowerSeries.C varY * PowerSeries.X ^ (k + 1))) 1 := by
  have hcc : PowerSeries.constantCoeff ((1 - PowerSeries.C varE * PowerSeries.X) *
      (1 - PowerSeries.C varE * PowerSeries.X -
        (PowerSeries.C rVarX + PowerSeries.C rVarY) * PowerSeries.C varE ^ k *
          PowerSeries.X ^ (k + 1))) = 1 := by
    simp [map_sub, map_mul, map_pow]
  have hmap := congrArg (PowerSeries.map dropEmpty) (enCis_path_refinedGF_single k)
  rw [map_dropEmpty_refinedProfileGF, map_mul, map_invOfUnit_one dropEmpty hcc] at hmap
  simp only [map_sub, map_add, map_mul, map_pow, map_one, PowerSeries.map_C, PowerSeries.map_X,
    dropEmpty_varE, dropEmpty_rVarX, dropEmpty_rVarY] at hmap
  rw [hmap]; congr 1; · ring
  congr 1; ring

/-- Total-position generating function for `EnCis(k)` on `P_n`. -/
theorem enCis_path_total_gf (k : ℕ) :
    totalGF (enCisGame k) SimpleGraph.pathGraph =
      (1 + PowerSeries.X - 2 * PowerSeries.X ^ (k + 1)) *
        PowerSeries.invOfUnit
          ((1 - PowerSeries.X) * (1 - PowerSeries.X - 2 * PowerSeries.X ^ (k + 1))) 1 := by
  have hcc : PowerSeries.constantCoeff ((1 - PowerSeries.X) *
      (1 - PowerSeries.X - PowerSeries.C varX * PowerSeries.X ^ (k + 1) -
        PowerSeries.C varY * PowerSeries.X ^ (k + 1))) = 1 := by
    simp [map_sub, map_mul, map_pow]
  have hmap := congrArg (PowerSeries.map bivariateToTotal) (enCis_path_gf k)
  rw [map_bivariateToTotal_profileGF, map_mul, map_invOfUnit_one bivariateToTotal hcc] at hmap
  simp only [map_sub, map_add, map_mul, map_pow, map_one, PowerSeries.map_C, PowerSeries.map_X,
    bivariateToTotal_varX, bivariateToTotal_varY] at hmap
  rw [hmap]; congr 1; · ring
  congr 1; ring

/-- Bivariate generating function for the polynomial profile of `Cis` on `P_n`. -/
theorem cis_path_gf :
    profileGF cisGame SimpleGraph.pathGraph =
      (1 + PowerSeries.C varX * PowerSeries.X + PowerSeries.C varY * PowerSeries.X) *
        PowerSeries.invOfUnit
          (1 - PowerSeries.X - PowerSeries.C varX * PowerSeries.X ^ 2 -
            PowerSeries.C varY * PowerSeries.X ^ 2) 1 := by
  have hcc1 : PowerSeries.constantCoeff
      ((1 : PowerSeries (MvPolynomial Player ℤ)) - PowerSeries.X) = 1 := by simp [map_sub]
  have hcc2 : PowerSeries.constantCoeff
      (1 - PowerSeries.X - PowerSeries.C varX * PowerSeries.X ^ 2 -
        PowerSeries.C varY * PowerSeries.X ^ 2) = 1 := by
    simp [map_sub, map_mul, map_pow]
  have hmul : profileGF cisGame SimpleGraph.pathGraph *
      ((1 - PowerSeries.X) * (1 - PowerSeries.X - PowerSeries.C varX * PowerSeries.X ^ 2 -
        PowerSeries.C varY * PowerSeries.X ^ 2)) =
      (1 + PowerSeries.C varX * PowerSeries.X + PowerSeries.C varY * PowerSeries.X) *
        (1 - PowerSeries.X) := by
    rw [← enCisGame_one, enCis_path_gf 1, mul_assoc,
      PowerSeries.invOfUnit_mul _ 1 (by simp [map_sub, map_mul, map_pow]), mul_one]
    ring
  have hcancel := congrArg (· * PowerSeries.invOfUnit (1 - PowerSeries.X) 1) hmul
  have hinv : (1 - PowerSeries.X) *
      PowerSeries.invOfUnit (1 - PowerSeries.X) (1 : (MvPolynomial Player ℤ)ˣ) = 1 :=
    PowerSeries.mul_invOfUnit (1 - PowerSeries.X) 1 (by simp [map_sub])
  have hcleared : profileGF cisGame SimpleGraph.pathGraph *
      (1 - PowerSeries.X - PowerSeries.C varX * PowerSeries.X ^ 2 -
        PowerSeries.C varY * PowerSeries.X ^ 2) =
      1 + PowerSeries.C varX * PowerSeries.X + PowerSeries.C varY * PowerSeries.X := by
    calc
      profileGF cisGame SimpleGraph.pathGraph *
          (1 - PowerSeries.X - PowerSeries.C varX * PowerSeries.X ^ 2 -
            PowerSeries.C varY * PowerSeries.X ^ 2)
          = profileGF cisGame SimpleGraph.pathGraph *
              ((1 - PowerSeries.X) * (1 - PowerSeries.X - PowerSeries.C varX * PowerSeries.X ^ 2 -
                PowerSeries.C varY * PowerSeries.X ^ 2)) *
              PowerSeries.invOfUnit (1 - PowerSeries.X) 1 := by
            rw [mul_comm (1 - PowerSeries.X) _, ← mul_assoc, mul_assoc, hinv, mul_one]
      _ = (1 + PowerSeries.C varX * PowerSeries.X + PowerSeries.C varY * PowerSeries.X) *
            ((1 - PowerSeries.X) * PowerSeries.invOfUnit (1 - PowerSeries.X) 1) := by
            rw [hcancel]; ring
      _ = 1 + PowerSeries.C varX * PowerSeries.X + PowerSeries.C varY * PowerSeries.X := by
            rw [hinv, mul_one]
  exact (eq_mul_invOfUnit_one_iff hcc2).mpr hcleared

/-- Total-position generating function for `Cis` on `P_n`. -/
theorem cis_path_total_gf :
    totalGF cisGame SimpleGraph.pathGraph =
      (1 + 2 * PowerSeries.X) *
        PowerSeries.invOfUnit (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2) 1 := by
  have hcc : PowerSeries.constantCoeff
      (1 - PowerSeries.X - PowerSeries.C varX * PowerSeries.X ^ 2 -
        PowerSeries.C varY * PowerSeries.X ^ 2) = 1 := by
    simp [map_sub, map_mul, map_pow]
  have hmap := congrArg (PowerSeries.map bivariateToTotal) cis_path_gf
  rw [map_bivariateToTotal_profileGF, map_mul, map_invOfUnit_one bivariateToTotal hcc] at hmap
  simp only [map_sub, map_add, map_mul, map_pow, map_one, PowerSeries.map_C, PowerSeries.map_X,
    bivariateToTotal_varX, bivariateToTotal_varY] at hmap
  rw [hmap]; congr 1; · ring
  congr 1; ring

/-- Closed form for the total number of `Cis` positions on `P_n`:
`3 * T_{Cis, P_n} = 2^(n + 2) - (-1)^(n + 2)`. -/
theorem cis_path_total_eq (n : ℕ) :
    3 * (totalPositions cisGame (SimpleGraph.pathGraph n) : ℤ) =
      2 ^ (n + 2) - (-1 : ℤ) ^ (n + 2) := by
  match n with
  | 0 => rw [← enCisGame_one, enCis_path_total_le (Nat.zero_le 1)]; norm_num
  | 1 => rw [← enCisGame_one, enCis_path_total_le (le_refl 1)]; norm_num
  | m + 2 =>
    have ih1 := cis_path_total_eq (m + 1)
    have ih0 := cis_path_total_eq m
    have hrec : totalPositions cisGame (SimpleGraph.pathGraph (m + 2)) =
        totalPositions cisGame (SimpleGraph.pathGraph (m + 1)) +
          2 * totalPositions cisGame (SimpleGraph.pathGraph m) := by
      rw [← enCisGame_one]; exact enCis_path_total_rec (by omega : 1 < m + 2)
    have hpow : (2 : ℤ) ^ (m + 4) = 2 ^ (m + 3) + 2 * 2 ^ (m + 2) := by ring
    have hsq : (-1 : ℤ) ^ (m + 4) = (-1 : ℤ) ^ (m + 2) := by
      rw [show m + 4 = (m + 2) + 2 by omega, pow_add]; ring
    have h1 : (-1 : ℤ) ^ (m + 3) + (-1 : ℤ) ^ (m + 2) = 0 := by
      rw [show m + 3 = (m + 2) + 1 by omega, pow_succ]; ring
    have hneg : (-1 : ℤ) ^ (m + 4) = (-1 : ℤ) ^ (m + 3) + 2 * (-1 : ℤ) ^ (m + 2) := by linarith
    calc
      3 * (totalPositions cisGame (SimpleGraph.pathGraph (m + 2)) : ℤ)
          = 3 * (totalPositions cisGame (SimpleGraph.pathGraph (m + 1)) : ℤ) +
              2 * (3 * (totalPositions cisGame (SimpleGraph.pathGraph m) : ℤ)) := by
            push_cast [hrec]; ring
      _ = (2 ^ (m + 3) - (-1 : ℤ) ^ (m + 3)) + 2 * (2 ^ (m + 2) - (-1 : ℤ) ^ (m + 2)) := by
            rw [ih1, ih0]
      _ = 2 ^ (m + 4) - (-1 : ℤ) ^ (m + 4) := by linarith

end EnCisGF

/-! ### 4. Generating Functions and Recurrences for `Col` and `Snort` on Paths -/

section ColAndSnort

private noncomputable def headSum (G : DistanceGame) (c : Option Player) (n : ℕ) :
    MvPolynomial Player ℤ :=
  match n with
  | 0 => 0
  | m + 1 =>
    ∑ f ∈ (legalColorings G (SimpleGraph.pathGraph (m + 1))).filter (fun f ↦ f 0 = c),
      coloringWeight f

private lemma headSum_one (G : DistanceGame) (c : Option Player) :
    headSum G c 1 = colorWeight c := by
  have hfilt : (legalColorings G (SimpleGraph.pathGraph 1)).filter (fun f ↦ f 0 = c) =
      {fun _ ↦ c} := by
    ext f
    simp only [Finset.mem_filter, mem_legalColorings, isLegalColoring_fin_one, true_and,
      Finset.mem_singleton]
    exact ⟨fun hf ↦ funext fun i ↦ by rw [Fin.eq_zero i, hf], fun hf ↦ by simp [hf]⟩
  simp [headSum, hfilt, coloringWeight_def]

private lemma profile_succ_eq_sum_headSum (G : DistanceGame) (m : ℕ) :
    polynomialProfile G (SimpleGraph.pathGraph (m + 1)) =
      headSum G none (m + 1) + headSum G (some .left) (m + 1) +
        headSum G (some .right) (m + 1) := by
  rw [polynomialProfile_eq_sum_coloringWeight, sum_colorings_split_vertex _ 0]; rfl

private lemma headSeries_eq_X_mul_profile (G : DistanceGame)
    (hhead : ∀ k : ℕ, headSum G none (k + 2) =
      polynomialProfile G (SimpleGraph.pathGraph (k + 1))) :
    PowerSeries.mk (headSum G none) = PowerSeries.X * profileGF G SimpleGraph.pathGraph := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero => simp [headSum]
  | succ m =>
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul, coeff_profileGF]
    cases m with
    | zero => simp [headSum_one]
    | succ k => exact hhead k

private lemma sum_filter_ne_head_coloringWeight (G : DistanceGame) (m : ℕ) (c : Option Player) :
    (∑ f ∈ (legalColorings G (SimpleGraph.pathGraph (m + 1))).filter (fun f ↦ f 0 ≠ c),
      coloringWeight f) =
      polynomialProfile G (SimpleGraph.pathGraph (m + 1)) - headSum G c (m + 1) := by
  have hadd := Finset.sum_filter_add_sum_filter_not
    (legalColorings G (SimpleGraph.pathGraph (m + 1))) (fun f ↦ f 0 = c) coloringWeight
  rw [← polynomialProfile_eq_sum_coloringWeight] at hadd
  have heq : (legalColorings G (SimpleGraph.pathGraph (m + 1))).filter (fun f ↦ ¬f 0 = c) =
      (legalColorings G (SimpleGraph.pathGraph (m + 1))).filter (fun f ↦ f 0 ≠ c) := by
    ext f; simp
  rw [heq] at hadd
  exact eq_sub_of_add_eq' hadd

private lemma fin_cons_adj_rel_iff {k : ℕ} (R : Player → Player → Prop) (c : Option Player)
    (g : Fin (k + 1) → Option Player) :
    (∀ i j : Fin (k + 2), (i : ℕ) + 1 = (j : ℕ) →
        ∀ p q : Player, Fin.cons (α := fun _ ↦ Option Player) c g i = some p →
          Fin.cons (α := fun _ ↦ Option Player) c g j = some q → R p q) ↔
      (∀ i j : Fin (k + 1), (i : ℕ) + 1 = (j : ℕ) →
        ∀ p q : Player, g i = some p → g j = some q → R p q) ∧
        (∀ p q : Player, c = some p → g 0 = some q → R p q) := by
  refine ⟨fun h ↦ ⟨fun i j hij p q hi hj ↦ ?_, fun p q hc hg ↦ ?_⟩, fun ⟨hg, h0⟩ ↦ ?_⟩
  · exact h i.succ j.succ (by simp [Fin.val_succ, hij]) p q
      (by simpa using hi) (by simpa using hj)
  · exact h 0 1 (by simp) p q (by simpa using hc) (by simpa using hg)
  · intro i j hij p q hi hj
    revert hij hi hj
    refine Fin.cases (fun hj' hi hj ↦ ?_) (fun i' hj' hi hj ↦ ?_) i
    · have hj1 : j = 1 := Fin.ext (by simpa using hj'.symm)
      subst hj1
      exact h0 p q (by simpa using hi) (by simpa using hj)
    · revert hj' hj
      refine Fin.cases (fun hbad _ ↦ absurd hbad (by simp)) (fun j' hsucc hj ↦ ?_) j
      exact hg i' j' (by simpa using hsucc) p q (by simpa using hi) (by simpa using hj)

private lemma col_headSum_none (k : ℕ) :
    headSum colGame none (k + 2) =
      polynomialProfile colGame (SimpleGraph.pathGraph (k + 1)) := by
  rw [show headSum colGame none (k + 2) = ∑ f ∈
      (legalColorings colGame (SimpleGraph.pathGraph (k + 2))).filter (fun f ↦ f 0 = none),
        coloringWeight f from rfl,
    sum_filter_finCons_coloringWeight _ (legalColorings colGame (SimpleGraph.pathGraph (k + 1)))
      none (fun g ↦ by
        simp only [mem_legalColorings, isLegalColoring_col_path_iff, fin_cons_adj_rel_iff]
        simp),
    colorWeight_none, one_mul, polynomialProfile_eq_sum_coloringWeight]

private lemma col_headSum_player (k : ℕ) (p : Player) :
    headSum colGame (some p) (k + 2) =
      colorWeight (some p) *
        (polynomialProfile colGame (SimpleGraph.pathGraph (k + 1)) -
          headSum colGame (some p) (k + 1)) := by
  rw [show headSum colGame (some p) (k + 2) = ∑ f ∈
      (legalColorings colGame (SimpleGraph.pathGraph (k + 2))).filter (fun f ↦ f 0 = some p),
        coloringWeight f from rfl,
    sum_filter_finCons_coloringWeight _
      ((legalColorings colGame (SimpleGraph.pathGraph (k + 1))).filter (fun g ↦ g 0 ≠ some p))
      (some p) (fun g ↦ by
        simp only [Finset.mem_filter, mem_legalColorings, isLegalColoring_col_path_iff,
          fin_cons_adj_rel_iff]
        rw [and_congr_right_iff]
        intro _
        refine ⟨fun h hg ↦ h p p rfl hg rfl, fun h a b ha hb heq ↦ ?_⟩
        cases ha; subst heq; exact h hb),
    sum_filter_ne_head_coloringWeight]

private lemma col_headSeries (p : Player) :
    (1 + PowerSeries.C (colorWeight (some p)) * PowerSeries.X) *
        PowerSeries.mk (headSum colGame (some p)) =
      PowerSeries.C (colorWeight (some p)) * PowerSeries.X *
        profileGF colGame SimpleGraph.pathGraph := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [add_mul, one_mul, map_add, coeff_C_mul_X_mul, coeff_C_mul_X_mul]
  cases n with
  | zero => simp [headSum]
  | succ m =>
    cases m with
    | zero =>
      simp only [PowerSeries.coeff_mk, coeff_profileGF]
      rw [headSum_one, polynomialProfile_fin_zero, mul_one,
        show headSum colGame (some p) 0 = 0 from rfl, mul_zero]
      simp
    | succ k =>
      have h1 : 1 ≤ k + 2 := by omega
      simp only [h1, ↓reduceIte, Nat.add_sub_cancel, PowerSeries.coeff_mk, coeff_profileGF]
      rw [col_headSum_player k p]; ring

private lemma col_path_gf_cleared :
    profileGF colGame SimpleGraph.pathGraph *
        (1 - (PowerSeries.C varX * PowerSeries.C varY * PowerSeries.X ^ 2 +
          PowerSeries.X * (1 + PowerSeries.C varX * PowerSeries.X) *
            (1 + PowerSeries.C varY * PowerSeries.X))) =
      (1 + PowerSeries.C varX * PowerSeries.X) * (1 + PowerSeries.C varY * PowerSeries.X) := by
  let P := profileGF colGame SimpleGraph.pathGraph
  let A := PowerSeries.mk (headSum colGame none)
  let B := PowerSeries.mk (headSum colGame (some .left))
  let C := PowerSeries.mk (headSum colGame (some .right))
  have hP : P = 1 + A + B + C := by
    refine PowerSeries.ext fun n ↦ ?_
    cases n with
    | zero => simp [P, A, B, C, headSum]
    | succ m => simpa [P, A, B, C] using profile_succ_eq_sum_headSum colGame m
  have hA : A = PowerSeries.X * P := headSeries_eq_X_mul_profile colGame col_headSum_none
  have hB : (1 + PowerSeries.C varX * PowerSeries.X) * B =
      PowerSeries.C varX * PowerSeries.X * P := by
    simpa [colorWeight_left] using col_headSeries .left
  have hC : (1 + PowerSeries.C varY * PowerSeries.X) * C =
      PowerSeries.C varY * PowerSeries.X * P := by
    simpa [colorWeight_right] using col_headSeries .right
  linear_combination
    (1 + PowerSeries.C varX * PowerSeries.X) * (1 + PowerSeries.C varY * PowerSeries.X) * hP +
    (1 + PowerSeries.C varX * PowerSeries.X) * (1 + PowerSeries.C varY * PowerSeries.X) * hA +
    (1 + PowerSeries.C varY * PowerSeries.X) * hB +
    (1 + PowerSeries.C varX * PowerSeries.X) * hC

/-- Bivariate generating function for the polynomial profile of `Col` on `P_n`. -/
theorem col_path_gf :
    profileGF colGame SimpleGraph.pathGraph =
      (1 + PowerSeries.C varX * PowerSeries.X) * (1 + PowerSeries.C varY * PowerSeries.X) *
        PowerSeries.invOfUnit
          (1 - (PowerSeries.C varX * PowerSeries.C varY * PowerSeries.X ^ 2 +
            PowerSeries.X * (1 + PowerSeries.C varX * PowerSeries.X) *
              (1 + PowerSeries.C varY * PowerSeries.X))) 1 := by
  have hcc : PowerSeries.constantCoeff
      (1 - (PowerSeries.C varX * PowerSeries.C varY * PowerSeries.X ^ 2 +
        PowerSeries.X * (1 + PowerSeries.C varX * PowerSeries.X) *
          (1 + PowerSeries.C varY * PowerSeries.X))) = 1 := by
    simp [map_sub, map_add, map_mul, map_pow]
  exact (eq_mul_invOfUnit_one_iff hcc).mpr col_path_gf_cleared

/-- For `n ≥ 3`, the polynomial profile of `Col` on `P_n` satisfies
`P_n = P_{n-1} + (x + y + xy) * P_{n-2} + xy * P_{n-3}`. -/
theorem col_path_profile_rec {n : ℕ} (hn : 3 ≤ n) :
    polynomialProfile colGame (SimpleGraph.pathGraph n) =
      polynomialProfile colGame (SimpleGraph.pathGraph (n - 1)) +
        (varX + varY + varX * varY) *
          polynomialProfile colGame (SimpleGraph.pathGraph (n - 2)) +
        varX * varY * polynomialProfile colGame (SimpleGraph.pathGraph (n - 3)) := by
  let P := profileGF colGame SimpleGraph.pathGraph
  have hrew : P * (1 - (PowerSeries.C varX * PowerSeries.C varY * PowerSeries.X ^ 2 +
        PowerSeries.X * (1 + PowerSeries.C varX * PowerSeries.X) *
          (1 + PowerSeries.C varY * PowerSeries.X))) =
      P - PowerSeries.C 1 * PowerSeries.X * P -
        PowerSeries.C (varX + varY + varX * varY) * PowerSeries.X ^ 2 * P -
        PowerSeries.C (varX * varY) * PowerSeries.X ^ 3 * P := by
    simp only [map_add, map_mul, map_one]; ring
  have hc := congrArg (PowerSeries.coeff n) col_path_gf_cleared
  have hnum : PowerSeries.coeff n
      ((1 + PowerSeries.C varX * PowerSeries.X) * (1 + PowerSeries.C varY * PowerSeries.X)) =
      0 := by
    have hmul : (1 + PowerSeries.C varX * PowerSeries.X) *
          (1 + PowerSeries.C varY * PowerSeries.X) =
        1 + PowerSeries.C (varX + varY) * PowerSeries.X +
          PowerSeries.C (varX * varY) * PowerSeries.X ^ 2 := by
      simp only [map_add, map_mul]; ring
    rw [hmul, map_add, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul_X_pow,
      show PowerSeries.C (varX + varY) * PowerSeries.X =
        PowerSeries.C (varX + varY) * PowerSeries.X ^ 1 by simp,
      PowerSeries.coeff_C_mul_X_pow]
    have hn0 : n ≠ 0 := by omega
    have hn1 : n ≠ 1 := by omega
    have hn2 : n ≠ 2 := by omega
    simp [hn0, hn1, hn2]
  rw [hrew, map_sub, map_sub, map_sub, coeff_C_mul_X_mul, coeff_C_mul_X_pow_mul,
    coeff_C_mul_X_pow_mul, hnum] at hc
  simp only [P, coeff_profileGF, show (1 : ℕ) ≤ n by omega, show (2 : ℕ) ≤ n by omega,
    show (3 : ℕ) ≤ n by omega, ↓reduceIte, one_mul] at hc
  linear_combination hc

private lemma snort_headSum_none (k : ℕ) :
    headSum snortGame none (k + 2) =
      polynomialProfile snortGame (SimpleGraph.pathGraph (k + 1)) := by
  rw [show headSum snortGame none (k + 2) = ∑ f ∈
      (legalColorings snortGame (SimpleGraph.pathGraph (k + 2))).filter (fun f ↦ f 0 = none),
        coloringWeight f from rfl,
    sum_filter_finCons_coloringWeight _ (legalColorings snortGame (SimpleGraph.pathGraph (k + 1)))
      none (fun g ↦ by
        simp only [mem_legalColorings, isLegalColoring_snort_path_iff, fin_cons_adj_rel_iff]
        simp),
    colorWeight_none, one_mul, polynomialProfile_eq_sum_coloringWeight]

private lemma snort_headSum_player (k : ℕ) (p q : Player) (hpq : p ≠ q) :
    headSum snortGame (some p) (k + 2) =
      colorWeight (some p) *
        (polynomialProfile snortGame (SimpleGraph.pathGraph (k + 1)) -
          headSum snortGame (some q) (k + 1)) := by
  rw [show headSum snortGame (some p) (k + 2) = ∑ f ∈
      (legalColorings snortGame (SimpleGraph.pathGraph (k + 2))).filter (fun f ↦ f 0 = some p),
        coloringWeight f from rfl,
    sum_filter_finCons_coloringWeight _
      ((legalColorings snortGame (SimpleGraph.pathGraph (k + 1))).filter (fun g ↦ g 0 ≠ some q))
      (some p) (fun g ↦ by
        simp only [Finset.mem_filter, mem_legalColorings, isLegalColoring_snort_path_iff,
          fin_cons_adj_rel_iff]
        rw [and_congr_right_iff]
        intro _
        refine ⟨fun h hg ↦ hpq (h p q rfl hg), fun h a b ha hb ↦ ?_⟩
        cases ha; cases p <;> cases q <;> cases b <;> simp_all),
    sum_filter_ne_head_coloringWeight]

private lemma snort_headSeries (p q : Player) (hpq : p ≠ q) :
    PowerSeries.mk (headSum snortGame (some p)) +
        PowerSeries.C (colorWeight (some p)) * PowerSeries.X *
          PowerSeries.mk (headSum snortGame (some q)) =
      PowerSeries.C (colorWeight (some p)) * PowerSeries.X *
        profileGF snortGame SimpleGraph.pathGraph := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [map_add, coeff_C_mul_X_mul, coeff_C_mul_X_mul]
  cases n with
  | zero => simp [headSum]
  | succ m =>
    cases m with
    | zero =>
      simp only [PowerSeries.coeff_mk, coeff_profileGF]
      rw [headSum_one, polynomialProfile_fin_zero, mul_one,
        show headSum snortGame (some q) 0 = 0 from rfl, mul_zero]
      simp
    | succ k =>
      have h1 : 1 ≤ k + 2 := by omega
      simp only [h1, ↓reduceIte, Nat.add_sub_cancel, PowerSeries.coeff_mk, coeff_profileGF]
      rw [snort_headSum_player k p q hpq]; ring

private lemma snort_path_gf_cleared :
    profileGF snortGame SimpleGraph.pathGraph *
        (1 - (PowerSeries.C varX * PowerSeries.X + PowerSeries.C varY * PowerSeries.X -
          PowerSeries.C varX * PowerSeries.C varY * PowerSeries.X ^ 2 +
          PowerSeries.X * (1 - PowerSeries.C varX * PowerSeries.C varY * PowerSeries.X ^ 2))) =
      1 - PowerSeries.C varX * PowerSeries.C varY * PowerSeries.X ^ 2 := by
  let P := profileGF snortGame SimpleGraph.pathGraph
  let A := PowerSeries.mk (headSum snortGame none)
  let B := PowerSeries.mk (headSum snortGame (some .left))
  let C := PowerSeries.mk (headSum snortGame (some .right))
  have hP : P = 1 + A + B + C := by
    refine PowerSeries.ext fun n ↦ ?_
    cases n with
    | zero => simp [P, A, B, C, headSum]
    | succ m => simpa [P, A, B, C] using profile_succ_eq_sum_headSum snortGame m
  have hA : A = PowerSeries.X * P := headSeries_eq_X_mul_profile snortGame snort_headSum_none
  have hB : B + PowerSeries.C varX * PowerSeries.X * C =
      PowerSeries.C varX * PowerSeries.X * P := by
    simpa [colorWeight_left] using snort_headSeries .left .right (by decide)
  have hC : C + PowerSeries.C varY * PowerSeries.X * B =
      PowerSeries.C varY * PowerSeries.X * P := by
    simpa [colorWeight_right] using snort_headSeries .right .left (by decide)
  linear_combination
    (1 - PowerSeries.C varX * PowerSeries.C varY * PowerSeries.X ^ 2) * hP +
    (1 - PowerSeries.C varX * PowerSeries.C varY * PowerSeries.X ^ 2) * hA +
    (1 - PowerSeries.C varY * PowerSeries.X) * hB +
    (1 - PowerSeries.C varX * PowerSeries.X) * hC

/-- Corrected bivariate generating function for the polynomial profile of `Snort` on `P_n` (with
`- x * y * t^2` inside the subtracted denominator terms). -/
theorem snort_path_gf :
    profileGF snortGame SimpleGraph.pathGraph =
      (1 - PowerSeries.C varX * PowerSeries.C varY * PowerSeries.X ^ 2) *
        PowerSeries.invOfUnit
          (1 - (PowerSeries.C varX * PowerSeries.X + PowerSeries.C varY * PowerSeries.X -
            PowerSeries.C varX * PowerSeries.C varY * PowerSeries.X ^ 2 +
            PowerSeries.X * (1 - PowerSeries.C varX * PowerSeries.C varY * PowerSeries.X ^ 2)))
          1 := by
  have hcc : PowerSeries.constantCoeff
      (1 - (PowerSeries.C varX * PowerSeries.X + PowerSeries.C varY * PowerSeries.X -
        PowerSeries.C varX * PowerSeries.C varY * PowerSeries.X ^ 2 +
        PowerSeries.X * (1 - PowerSeries.C varX * PowerSeries.C varY * PowerSeries.X ^ 2))) =
      1 := by
    simp [map_sub, map_add, map_mul, map_pow]
  exact (eq_mul_invOfUnit_one_iff hcc).mpr snort_path_gf_cleared

/-- For `n ≥ 3`, the polynomial profile of `Snort` on `P_n` satisfies
`P_n = (1 + x + y) * P_{n-1} - xy * P_{n-2} - xy * P_{n-3}`. -/
theorem snort_path_profile_rec {n : ℕ} (hn : 3 ≤ n) :
    polynomialProfile snortGame (SimpleGraph.pathGraph n) =
      (1 + varX + varY) * polynomialProfile snortGame (SimpleGraph.pathGraph (n - 1)) -
        varX * varY * polynomialProfile snortGame (SimpleGraph.pathGraph (n - 2)) -
        varX * varY * polynomialProfile snortGame (SimpleGraph.pathGraph (n - 3)) := by
  let P := profileGF snortGame SimpleGraph.pathGraph
  have hrew : P * (1 - (PowerSeries.C varX * PowerSeries.X + PowerSeries.C varY * PowerSeries.X -
        PowerSeries.C varX * PowerSeries.C varY * PowerSeries.X ^ 2 +
        PowerSeries.X * (1 - PowerSeries.C varX * PowerSeries.C varY * PowerSeries.X ^ 2))) =
      P - PowerSeries.C (1 + varX + varY) * PowerSeries.X * P +
        PowerSeries.C (varX * varY) * PowerSeries.X ^ 2 * P +
        PowerSeries.C (varX * varY) * PowerSeries.X ^ 3 * P := by
    simp only [map_add, map_mul, map_one]; ring
  have hc := congrArg (PowerSeries.coeff n) snort_path_gf_cleared
  have hnum : PowerSeries.coeff n
      (1 - PowerSeries.C varX * PowerSeries.C varY * PowerSeries.X ^ 2) = 0 := by
    rw [← map_mul, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul_X_pow]
    have hn0 : n ≠ 0 := by omega
    have hn2 : n ≠ 2 := by omega
    simp [hn0, hn2]
  rw [hrew, map_add, map_add, map_sub, coeff_C_mul_X_mul, coeff_C_mul_X_pow_mul,
    coeff_C_mul_X_pow_mul, hnum] at hc
  simp only [P, coeff_profileGF, show (1 : ℕ) ≤ n by omega, show (2 : ℕ) ≤ n by omega,
    show (3 : ℕ) ≤ n by omega, ↓reduceIte] at hc
  linear_combination hc

/-- Disproof of the literal `Snort` path generating function sign typo in the background formula
(which has `+ x * y * t^2` instead of `- x * y * t^2`): evaluating at `x = y = 1` gives `-3 ≠ -1`
at the `t^2` coefficient. -/
theorem snort_path_gf_paper_ne :
    profileGF snortGame SimpleGraph.pathGraph ≠
      (1 - PowerSeries.C varX * PowerSeries.C varY * PowerSeries.X ^ 2) *
        PowerSeries.invOfUnit
          (1 - (PowerSeries.C varX * PowerSeries.X + PowerSeries.C varY * PowerSeries.X +
            PowerSeries.C varX * PowerSeries.C varY * PowerSeries.X ^ 2 +
            PowerSeries.X * (1 - PowerSeries.C varX * PowerSeries.C varY * PowerSeries.X ^ 2)))
          1 := by
  intro h
  have hcc : PowerSeries.constantCoeff
      (1 - (PowerSeries.C varX * PowerSeries.X + PowerSeries.C varY * PowerSeries.X +
        PowerSeries.C varX * PowerSeries.C varY * PowerSeries.X ^ 2 +
        PowerSeries.X * (1 - PowerSeries.C varX * PowerSeries.C varY * PowerSeries.X ^ 2))) =
      1 := by
    simp [map_sub, map_add, map_mul, map_pow]
  have htot := congrArg (PowerSeries.map bivariateToTotal) ((eq_mul_invOfUnit_one_iff hcc).mp h)
  have htotTrue := congrArg (PowerSeries.map bivariateToTotal) snort_path_gf_cleared
  rw [map_mul, map_bivariateToTotal_profileGF] at htot htotTrue
  simp only [map_sub, map_add, map_mul, map_pow, map_one, PowerSeries.map_C, PowerSeries.map_X,
    bivariateToTotal_varX, bivariateToTotal_varY, one_mul] at htot htotTrue
  have hrewT : totalGF snortGame SimpleGraph.pathGraph *
        (1 - (PowerSeries.X + PowerSeries.X - PowerSeries.X ^ 2 +
          PowerSeries.X * (1 - PowerSeries.X ^ 2))) =
      totalGF snortGame SimpleGraph.pathGraph -
        PowerSeries.C 3 * PowerSeries.X * totalGF snortGame SimpleGraph.pathGraph +
        PowerSeries.X ^ 2 * totalGF snortGame SimpleGraph.pathGraph +
        PowerSeries.X ^ 3 * totalGF snortGame SimpleGraph.pathGraph := by
    simp only [map_ofNat]; ring
  have hrewB : totalGF snortGame SimpleGraph.pathGraph *
        (1 - (PowerSeries.X + PowerSeries.X + PowerSeries.X ^ 2 +
          PowerSeries.X * (1 - PowerSeries.X ^ 2))) =
      totalGF snortGame SimpleGraph.pathGraph -
        PowerSeries.C 3 * PowerSeries.X * totalGF snortGame SimpleGraph.pathGraph -
        PowerSeries.X ^ 2 * totalGF snortGame SimpleGraph.pathGraph +
        PowerSeries.X ^ 3 * totalGF snortGame SimpleGraph.pathGraph := by
    simp only [map_ofNat]; ring
  rw [hrewT] at htotTrue
  rw [hrewB] at htot
  have h0 := congrArg (PowerSeries.coeff 0) htotTrue
  have h1 := congrArg (PowerSeries.coeff 1) htotTrue
  have h2 := congrArg (PowerSeries.coeff 2) htotTrue
  have h2bad := congrArg (PowerSeries.coeff 2) htot
  simp only [map_add, map_sub, coeff_C_mul_X_mul, coeff_X_pow_mul_eq, coeff_totalGF,
    PowerSeries.coeff_one, PowerSeries.coeff_X_pow] at h0 h1 h2 h2bad
  rw [show (2 : ℕ) - 1 = 1 by decide, show (2 : ℕ) - 2 = 0 by decide] at h2 h2bad
  norm_num at h0 h1 h2 h2bad
  omega

end ColAndSnort

end Papers.arxiv_2111_09349
