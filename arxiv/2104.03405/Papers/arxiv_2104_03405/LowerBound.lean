module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Shulga, "Rational approximations to
   two irrational numbers", arXiv:2104.03405, https://arxiv.org/abs/2104.03405, DOI:
   https://doi.org/10.2140/moscow.2022.11.1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03405.Alternation
public import Papers.arxiv_2104_03405.Optimality

/-!
# Proof of the Main Lower Bound for `arXiv:2104.03405v2`

Formalizes Section 3 and the combined main theorem of Nikita Shulga, "Rational approximations to
two irrational numbers", `arXiv:2104.03405v2` (`main.tex`), under
standard Lean axioms.

## Main declarations

- `irrationalityMeasure_le_distInt_int`, `exists_int_eq_irrationalityMeasure`,
  `irrationalityMeasure_eq_distInt_convDen`, `lemma_conseq_pairs`, `lemma_conseq_one_pairs`
- `lemma_one_first`, `lemma_one_second`, `lemma_one`
- `case_one_one_left`, `case_one_one_right`, `inv_cfIter_gt_half_of_partQuot_one`,
  `inv_cfIter_lt_two_thirds_of_partQuot_ones`, `case_one_two_contradiction`
- `cfIter_eq_tau_of_partQuot_one`, `lemma_qqtt`, `case_two_contradiction`
- `theorem_one_part_one`, `theorem_one`

## Source correspondence

- `main.tex` (`\eqref{minimum}`, ``,
  ``, ``, `\eqref{first}`, `\eqref{second}`, `\eqref{1case}`,
  `\eqref{t_{s+1}}`, `\eqref{tailA}`, `\eqref{tailB}`, ``, `\eqref{option1}`,
  `\eqref{option2}`, ``, L141–151 and Section 3, L241–512).

## Formalization Notes

None.
-/

public section

open Filter GenContFract Dynamics

namespace Papers.arxiv_2104_03405

/-! ### Integer & Convergent `Real.distInt` Bridges (`\eqref{minimum}`, ``) -/

/-- Upper bound `irrationalityMeasure ξ t ≤ Real.distInt (q * ξ)` for any integer `1 ≤ q ≤ t`. -/
theorem irrationalityMeasure_le_distInt_int (ξ : ℝ) {t : ℝ} (ht : 1 ≤ t) {q : ℤ}
    (hq1 : 1 ≤ q) (hqt : (q : ℝ) ≤ t) :
    irrationalityMeasure ξ t ≤ Real.distInt ((q : ℝ) * ξ) := by
  lift q to ℕ using (by omega)
  exact irrationalityMeasure_le_distInt ξ ht (by omega) (by simpa using hqt)

/-- Attainment of `irrationalityMeasure ξ t` at a positive integer `1 ≤ q ≤ t`. -/
theorem exists_int_eq_irrationalityMeasure (ξ : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    ∃ q : ℤ, 1 ≤ q ∧ (q : ℝ) ≤ t ∧ irrationalityMeasure ξ t = Real.distInt ((q : ℝ) * ξ) := by
  obtain ⟨q, hq1, hqt, hq⟩ := exists_nat_eq_irrationalityMeasure ξ ht
  exact ⟨q, by exact_mod_cast hq1, by simpa using hqt, by simpa using hq⟩

/-- On `[convDen ξ r, convDen ξ (r + 1))`, `irrationalityMeasure ξ t` equals
`Real.distInt (convDen ξ r * ξ)`. -/
theorem irrationalityMeasure_eq_distInt_convDen {ξ : ℝ} (hξ : Irrational ξ) {t : ℝ} (ht : 1 ≤ t)
    {r : ℕ} (hlo : (convDen ξ r : ℝ) ≤ t) (hhi : t < (convDen ξ (r + 1) : ℝ)) :
    irrationalityMeasure ξ t = Real.distInt ((convDen ξ r : ℝ) * ξ) :=
  le_antisymm (irrationalityMeasure_le_distInt ξ ht (one_le_convDen hξ r) hlo)
    ((Real.distInt_le_abs_sub_int _ (ξ.convergent r).num).trans_eq
      (irrationalityMeasure_eq_abs_convergent hξ ht hlo hhi).symm)

/-- Finiteness of shared consecutive convergent-denominator value pairs when `α ± β ∉ ℤ`. -/
theorem lemma_conseq_pairs {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (hsub : ∀ k : ℤ, α - β ≠ k) (hadd : ∀ k : ℤ, α + β ≠ k) :
    {pq : ℕ × ℕ | (∃ n : ℕ, pq = (convDen α n, convDen α (n + 1))) ∧
      (∃ m : ℕ, pq = (convDen β m, convDen β (m + 1)))}.Finite := by
  refine ((lemma_conseq hα hβ hsub hadd).image
    (fun nm : ℕ × ℕ ↦ (convDen α nm.1, convDen α (nm.1 + 1)))).subset ?_
  rintro _ ⟨⟨n, rfl⟩, ⟨m, hm⟩⟩; rw [Prod.mk.injEq] at hm; exact ⟨(n, m), ⟨hm.1, hm.2⟩, rfl⟩

/-- Finiteness of shared skip-one convergent-denominator value pairs with unit partial quotient. -/
theorem lemma_conseq_one_pairs {α β : ℝ} (hα : Irrational α) (hβ : Irrational β) :
    {pq : ℕ × ℕ | (∃ n : ℕ, pq = (convDen α n, convDen α (n + 2)) ∧
        cfPartQuotNat α (n + 2) = 1) ∧
      (∃ m : ℕ, pq = (convDen β (m + 1), convDen β (m + 2)))}.Finite := by
  refine ((lemma_conseq_one hα hβ).image
    (fun nm : ℕ × ℕ ↦ (convDen α nm.1, convDen α (nm.1 + 2)))).subset ?_
  rintro _ ⟨⟨n, rfl, ha⟩, ⟨m, hm⟩⟩; rw [Prod.mk.injEq] at hm
  exact ⟨(n, m), ⟨hm.1, hm.2, ha⟩, rfl⟩

/-! ### Partial-Quotient Forcing (``, `\eqref{first}`, `\eqref{second}`) -/

private lemma convDenPred_eq_sub_one (ξ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    convDenPred ξ k = convDen ξ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; simp

private lemma convDen_succ_of_pos (ξ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    convDen ξ (k + 1) = cfPartQuotNat ξ (k + 1) * convDen ξ k + convDen ξ (k - 1) := by
  conv_lhs => rw [show k + 1 = (k - 1) + 2 by omega]
  rw [convDen_add_two, show k - 1 + 2 = k + 1 by omega, Nat.sub_add_cancel hk]

private lemma convDen_succ_of_partQuot_one (ξ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (h1 : cfPartQuotNat ξ (k + 1) = 1) :
    convDen ξ (k + 1) = convDen ξ k + convDen ξ (k - 1) := by
  rw [convDen_succ_of_pos ξ hk, h1, one_mul]

private lemma irrationalityMeasure_congr_interval {ξ : ℝ} (hξ : Irrational ξ) {t₁ t₂ : ℝ}
    {r : ℕ} (hlo₁ : (convDen ξ r : ℝ) ≤ t₁) (hhi₁ : t₁ < (convDen ξ (r + 1) : ℝ))
    (hlo₂ : (convDen ξ r : ℝ) ≤ t₂) (hhi₂ : t₂ < (convDen ξ (r + 1) : ℝ)) :
    irrationalityMeasure ξ t₁ = irrationalityMeasure ξ t₂ := by
  have hr1 : (1 : ℝ) ≤ convDen ξ r := by exact_mod_cast one_le_convDen hξ r
  rw [irrationalityMeasure_eq_abs_convergent hξ (hr1.trans hlo₁) hlo₁ hhi₁,
    irrationalityMeasure_eq_abs_convergent hξ (hr1.trans hlo₂) hlo₂ hhi₂]

private lemma cf_recip_step_gt {α : ℝ} (hα : Irrational α) {n : ℕ} (hn : 1 ≤ n) :
    (convDen α n : ℝ) * ((cfPartQuotNat α (n + 1) : ℝ) - 1) <
      ((convDen α (n + 1) : ℝ) + (convDen α n : ℝ) / cfIter α (n + 2)) -
        ((convDen α n : ℝ) + (convDen α (n - 1) : ℝ) / cfIter α (n + 1)) := by
  have hqn_pos : (0 : ℝ) < convDen α n := by exact_mod_cast one_le_convDen hα n
  have hqp_pos : (0 : ℝ) < convDen α (n - 1) := by exact_mod_cast one_le_convDen hα (n - 1)
  have hα2_pos : 0 < cfIter α (n + 2) := by linarith [one_lt_cfIter_succ hα (n + 1)]
  have hα1_gt1 : 1 < cfIter α (n + 1) := one_lt_cfIter_succ hα n
  have hdiv_pos : 0 < (convDen α n : ℝ) / cfIter α (n + 2) := div_pos hqn_pos hα2_pos
  have hdiv_lt : (convDen α (n - 1) : ℝ) / cfIter α (n + 1) < convDen α (n - 1) :=
    (div_lt_iff₀ (by linarith)).mpr (by linarith [mul_lt_mul_of_pos_left hα1_gt1 hqp_pos])
  have hrecR : (convDen α (n + 1) : ℝ) =
      (cfPartQuotNat α (n + 1) : ℝ) * convDen α n + convDen α (n - 1) := by
    exact_mod_cast convDen_succ_of_pos α hn
  linarith

/-- If `convDen α (n - 1) ≤ convDen β (m - 1) < convDen α n < convDen β m` and
`|diffRecip α β t| < shulgaC * t` for all `t ≥ convDen β (m - 1)`, then
`cfPartQuotNat α (n + 1) = 1`. -/
theorem lemma_one_first {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hlo : convDen α (n - 1) ≤ convDen β (m - 1))
    (hmid : convDen β (m - 1) < convDen α n)
    (hhi : convDen α n < convDen β m)
    (hcontr : ∀ t : ℝ, (convDen β (m - 1) : ℝ) ≤ t → |diffRecip α β t| < shulgaC * t) :
    cfPartQuotNat α (n + 1) = 1 := by
  have ht₁ : (1 : ℝ) ≤ convDen β (m - 1) := by exact_mod_cast one_le_convDen hβ (m - 1)
  have ht₂ : (1 : ℝ) ≤ convDen α n := by exact_mod_cast one_le_convDen hα n
  have hmidR : (convDen β (m - 1) : ℝ) < convDen α n := by exact_mod_cast hmid
  have hhiR : (convDen α n : ℝ) < convDen β m := by exact_mod_cast hhi
  have hβ_eq : irrationalityMeasure β (convDen β (m - 1) : ℝ) =
      irrationalityMeasure β (convDen α n : ℝ) :=
    irrationalityMeasure_congr_interval hβ (r := m - 1) le_rfl
      (by rw [Nat.sub_add_cancel hm]; exact hmidR.trans hhiR)
      hmidR.le (by rw [Nat.sub_add_cancel hm]; exact hhiR)
  have hα₁ : (irrationalityMeasure α (convDen β (m - 1) : ℝ))⁻¹ =
      (convDen α n : ℝ) + (convDen α (n - 1) : ℝ) / cfIter α (n + 1) := by
    have h := inv_irrationalityMeasure_eq_succ_add_div hα ht₁ (r := n - 1)
      (by exact_mod_cast hlo) (by rw [Nat.sub_add_cancel hn]; exact hmidR)
    rwa [Nat.sub_add_cancel hn, show n - 1 + 2 = n + 1 by omega] at h
  have hα₂ : (irrationalityMeasure α (convDen α n : ℝ))⁻¹ =
      (convDen α (n + 1) : ℝ) + (convDen α n : ℝ) / cfIter α (n + 2) :=
    inv_irrationalityMeasure_eq_succ_add_div hα ht₂ le_rfl
      (by exact_mod_cast convDen_lt_succ_of_pos hα hn)
  have hgt : (convDen α n : ℝ) * ((cfPartQuotNat α (n + 1) : ℝ) - 1) <
      diffRecip α β (convDen β (m - 1) : ℝ) - diffRecip α β (convDen α n : ℝ) := by
    rw [diffRecip_def, diffRecip_def, hβ_eq, hα₁, hα₂]; linarith [cf_recip_step_gt hα hn]
  have hc₁ := (le_abs_self _).trans_lt (hcontr _ le_rfl)
  have hc₂ := (neg_le_abs _).trans_lt (hcontr _ hmidR.le)
  have hlt1 := mul_lt_mul_of_pos_left hmidR shulgaC_pos
  have hlt2 := mul_lt_mul_of_pos_right two_mul_shulgaC_lt_one
    (show (0 : ℝ) < convDen α n by linarith)
  have ha_lt2 : (cfPartQuotNat α (n + 1) : ℝ) < 2 := by
    have hm := lt_of_mul_lt_mul_left (a := (convDen α n : ℝ))
      (by linarith : (convDen α n : ℝ) * ((cfPartQuotNat α (n + 1) : ℝ) - 1) <
        (convDen α n : ℝ) * 1) (by linarith)
    linarith
  have ha_lt2_nat : cfPartQuotNat α (n + 1) < 2 := by exact_mod_cast ha_lt2
  have ha_ge1 := one_le_cfPartQuotNat_succ hα n
  omega

/-- Symmetric partial-quotient forcing: if
`convDen β (m - 1) ≤ convDen α (n - 1) < convDen β m < convDen α n` and
`|diffRecip α β t| < shulgaC * t` for all `t ≥ convDen α (n - 1)`, then
`cfPartQuotNat β (m + 1) = 1`. -/
theorem lemma_one_second {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hlo : convDen β (m - 1) ≤ convDen α (n - 1))
    (hmid : convDen α (n - 1) < convDen β m)
    (hhi : convDen β m < convDen α n)
    (hcontr : ∀ t : ℝ, (convDen α (n - 1) : ℝ) ≤ t → |diffRecip α β t| < shulgaC * t) :
    cfPartQuotNat β (m + 1) = 1 := by
  refine lemma_one_first hβ hα hm hn hlo hmid hhi fun t ht ↦ ?_
  rw [← neg_diffRecip, abs_neg]; exact hcontr t ht

/-- Combined partial-quotient forcing lemma for both interleaving orders of convergent
denominators. -/
theorem lemma_one {α β : ℝ} (hα : Irrational α) (hβ : Irrational β) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (convDen α (n - 1) ≤ convDen β (m - 1) → convDen β (m - 1) < convDen α n →
      convDen α n < convDen β m →
      (∀ t : ℝ, (convDen β (m - 1) : ℝ) ≤ t → |diffRecip α β t| < shulgaC * t) →
      cfPartQuotNat α (n + 1) = 1) ∧
    (convDen β (m - 1) ≤ convDen α (n - 1) → convDen α (n - 1) < convDen β m →
      convDen β m < convDen α n →
      (∀ t : ℝ, (convDen α (n - 1) : ℝ) ≤ t → |diffRecip α β t| < shulgaC * t) →
      cfPartQuotNat β (m + 1) = 1) :=
  ⟨lemma_one_first hα hβ hn hm, lemma_one_second hα hβ hn hm⟩

/-! ### Case 1.1: Non-Shared Convergent Denominator (`\eqref{1case}`) -/

/-- If `2 ≤ n`, `2 ≤ cfPartQuotNat α (n + 1)`, `convDen α n` is not a convergent denominator of
`β`, and `|diffRecip α β t| < shulgaC * t` for all `t ≥ convDen α (n - 1)`, a contradiction
follows. -/
theorem case_one_one_left {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    {n : ℕ} (hn : 2 ≤ n) (ha : 2 ≤ cfPartQuotNat α (n + 1))
    (hnot : ∀ m : ℕ, convDen β m ≠ convDen α n)
    (hcontr : ∀ t : ℝ, (convDen α (n - 1) : ℝ) ≤ t → |diffRecip α β t| < shulgaC * t) :
    False := by
  have ht₁ : (1 : ℝ) ≤ convDen α (n - 1) := by exact_mod_cast one_le_convDen hα (n - 1)
  have ht₂ : (1 : ℝ) ≤ convDen α n := by exact_mod_cast one_le_convDen hα n
  have ht₁_lt_t₂ : (convDen α (n - 1) : ℝ) < convDen α n := by
    have hlt := convDen_lt_succ_of_pos hα (show 1 ≤ n - 1 by omega)
    rw [show n - 1 + 1 = n by omega] at hlt; exact_mod_cast hlt
  obtain ⟨r, hr_lo, hr_hi⟩ := exists_convDen_interval hβ ht₂
  have hr_lt_n : convDen β r < convDen α n := lt_of_le_of_ne (by exact_mod_cast hr_lo) (hnot r)
  have hr_lt_prev : convDen β r < convDen α (n - 1) := by
    by_contra hge; have hle := not_lt.mp hge
    have ha1 := lemma_one_first hα hβ (n := n) (m := r + 1) (by omega) (by omega)
      hle hr_lt_n (by exact_mod_cast hr_hi)
      fun t ht ↦ hcontr t ((by exact_mod_cast hle : (convDen α (n - 1) : ℝ) ≤ _).trans ht)
    omega
  have hβ_eq : irrationalityMeasure β (convDen α (n - 1) : ℝ) =
      irrationalityMeasure β (convDen α n : ℝ) :=
    irrationalityMeasure_congr_interval hβ (by exact_mod_cast hr_lt_prev.le)
      (ht₁_lt_t₂.trans hr_hi) hr_lo hr_hi
  have hα₁ : (irrationalityMeasure α (convDen α (n - 1) : ℝ))⁻¹ =
      (convDen α n : ℝ) + (convDen α (n - 1) : ℝ) / cfIter α (n + 1) := by
    have h := inv_irrationalityMeasure_eq_succ_add_div hα ht₁ (r := n - 1) le_rfl
      (by rw [show n - 1 + 1 = n by omega]; exact ht₁_lt_t₂)
    rwa [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega] at h
  have hα₂ : (irrationalityMeasure α (convDen α n : ℝ))⁻¹ =
      (convDen α (n + 1) : ℝ) + (convDen α n : ℝ) / cfIter α (n + 2) :=
    inv_irrationalityMeasure_eq_succ_add_div hα ht₂ le_rfl
      (by exact_mod_cast convDen_lt_succ_of_pos hα (show 1 ≤ n by omega))
  have haR : (2 : ℝ) ≤ cfPartQuotNat α (n + 1) := by exact_mod_cast ha
  have hge_qn : (convDen α n : ℝ) ≤ (convDen α n : ℝ) * ((cfPartQuotNat α (n + 1) : ℝ) - 1) := by
    simpa using mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (cfPartQuotNat α (n + 1) : ℝ) - 1 by
      linarith) (by linarith : (0 : ℝ) ≤ convDen α n)
  have hgt : (convDen α n : ℝ) <
      diffRecip α β (convDen α (n - 1) : ℝ) - diffRecip α β (convDen α n : ℝ) := by
    rw [diffRecip_def, diffRecip_def, hβ_eq, hα₁, hα₂]
    linarith [cf_recip_step_gt hα (show 1 ≤ n by omega)]
  have hc₁ := (le_abs_self _).trans_lt (hcontr _ le_rfl)
  have hc₂ := (neg_le_abs _).trans_lt (hcontr _ ht₁_lt_t₂.le)
  have hlt1 := mul_lt_mul_of_pos_left ht₁_lt_t₂ shulgaC_pos
  have hlt2 := mul_lt_mul_of_pos_right two_mul_shulgaC_lt_one
    (show (0 : ℝ) < convDen α n by linarith)
  linarith

/-- Symmetric contradiction when `2 ≤ m`, `2 ≤ cfPartQuotNat β (m + 1)`, and
`convDen β m` is not a convergent denominator of `α`. -/
theorem case_one_one_right {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    {m : ℕ} (hm : 2 ≤ m) (hb : 2 ≤ cfPartQuotNat β (m + 1))
    (hnot : ∀ n : ℕ, convDen α n ≠ convDen β m)
    (hcontr : ∀ t : ℝ, (convDen β (m - 1) : ℝ) ≤ t → |diffRecip α β t| < shulgaC * t) :
    False := by
  refine case_one_one_left hβ hα hm hb hnot fun t ht ↦ ?_
  rw [← neg_diffRecip, abs_neg]; exact hcontr t ht

/-! ### Case 1.2: Word Gaps & Fibonacci (`\eqref{t_{s+1}}`, `\eqref{tailA}`, `\eqref{tailB}`) -/

/-- Tail lower bound `(cfIter ξ (k + 1))⁻¹ > 1 / 2` whenever `cfPartQuotNat ξ (k + 1) = 1`. -/
theorem inv_cfIter_gt_half_of_partQuot_one {ξ : ℝ} (hξ : Irrational ξ) {k : ℕ}
    (h1 : cfPartQuotNat ξ (k + 1) = 1) : 1 / 2 < (cfIter ξ (k + 1))⁻¹ := by
  have hrec := cfIter_succ_eq_add_inv hξ k; rw [h1, Nat.cast_one] at hrec
  have hinv_lt1 : (cfIter ξ (k + 2))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_cfIter_succ hξ (k + 1))
  have hpos : 0 < cfIter ξ (k + 1) := by linarith [one_lt_cfIter_succ hξ k]
  rw [← one_div]; exact one_div_lt_one_div_of_lt hpos (by linarith)

/-- Tail upper bound `(cfIter ξ (k + 1))⁻¹ < 2 / 3` whenever two consecutive partial quotients
equal `1`. -/
theorem inv_cfIter_lt_two_thirds_of_partQuot_ones {ξ : ℝ} (hξ : Irrational ξ) {k : ℕ}
    (h1 : cfPartQuotNat ξ (k + 1) = 1) (h2 : cfPartQuotNat ξ (k + 2) = 1) :
    (cfIter ξ (k + 1))⁻¹ < 2 / 3 := by
  have hrec := cfIter_succ_eq_add_inv hξ k; rw [h1, Nat.cast_one] at hrec
  have hhalf := inv_cfIter_gt_half_of_partQuot_one hξ h2
  have hlt := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 3 / 2)
    (show (3 / 2 : ℝ) < cfIter ξ (k + 1) by linarith)
  rw [one_div] at hlt; linarith

private lemma fib_succ_of_pos {v : ℕ} (hv : 1 ≤ v) :
    Nat.fib (v + 1) = Nat.fib v + Nat.fib (v - 1) := by
  conv_lhs => rw [show v + 1 = (v - 1) + 2 by omega]
  rw [Nat.fib_add_two, Nat.sub_add_cancel hv, add_comm]

private lemma exists_fst_cutoff_of_finite {S : Set (ℕ × ℕ)} (hS : S.Finite) :
    ∃ M : ℕ, ∀ n s : ℕ, M ≤ n → (n, s) ∉ S := by
  classical
  refine ⟨hS.toFinset.sup Prod.fst + 1, fun n s hn hmem ↦ ?_⟩
  have hle := Finset.le_sup (f := Prod.fst) (hS.mem_toFinset.mpr hmem); omega

private lemma exists_convDen_gt_cutoff {α β : ℝ} (hα : Irrational α) (hβ : Irrational β) (T : ℝ) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ k : ℕ, K ≤ k → T < (convDen α k : ℝ) ∧ T < (convDen β k : ℝ) := by
  obtain ⟨B, hB⟩ := exists_nat_gt T
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp ((tendsto_convDen hα).eventually_ge_atTop B)
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp ((tendsto_convDen hβ).eventually_ge_atTop B)
  refine ⟨max 2 (max K₁ K₂), le_max_left _ _, fun k hk ↦ ⟨?_, ?_⟩⟩
  · have hk1 : K₁ ≤ k := ((le_max_left K₁ K₂).trans (le_max_right _ _)).trans hk
    exact hB.trans_le (by exact_mod_cast hK₁ k hk1)
  · have hk2 : K₂ ≤ k := ((le_max_right K₁ K₂).trans (le_max_right _ _)).trans hk
    exact hB.trans_le (by exact_mod_cast hK₂ k hk2)

private lemma exists_word_cutoffs {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (hsub : ∀ k : ℤ, α - β ≠ k) (hadd : ∀ k : ℤ, α + β ≠ k)
    {T : ℝ} (hcontr : ∀ t : ℝ, T < t → |diffRecip α β t| < shulgaC * t) :
    ∃ M₀ : ℕ, 2 ≤ M₀ ∧ (∀ k : ℕ, M₀ ≤ k → T < (convDen α k : ℝ) ∧ T < (convDen β k : ℝ)) ∧
      (∀ n s, M₀ ≤ n → M₀ ≤ s →
        ¬(convDen α n = convDen β s ∧ convDen α (n + 1) = convDen β (s + 1))) ∧
      (∀ n s, M₀ ≤ n → M₀ ≤ s →
        ¬(convDen α n = convDen β s ∧ convDen α (n + 2) = convDen β (s + 1))) ∧
      (∀ n s, M₀ ≤ n → M₀ ≤ s →
        ¬(convDen α n = convDen β s ∧ convDen α (n + 1) = convDen β (s + 2))) := by
  obtain ⟨K₀, hK₀2, hK₀T⟩ := exists_convDen_gt_cutoff hα hβ T
  obtain ⟨M₁, hM₁⟩ := exists_fst_cutoff_of_finite (lemma_conseq hα hβ hsub hadd)
  obtain ⟨M₂, hM₂⟩ := exists_fst_cutoff_of_finite (lemma_conseq_one hα hβ)
  obtain ⟨M₃, hM₃⟩ := exists_fst_cutoff_of_finite (lemma_conseq_one hβ hα)
  refine ⟨max (max K₀ M₁) (max M₂ M₃), hK₀2.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun k hk ↦ hK₀T k (((le_max_left K₀ M₁).trans (le_max_left _ _)).trans hk),
    fun n s hn _ h ↦ hM₁ n s (((le_max_right K₀ M₁).trans (le_max_left _ _)).trans hn) h,
    fun n s hn hs ⟨heq0, heq2⟩ ↦ ?_, fun n s hn hs ⟨heq0, heq2⟩ ↦ ?_⟩
  · have hK₀ : K₀ ≤ s := ((le_max_left K₀ M₁).trans (le_max_left _ _)).trans hs
    have h₂ : M₂ ≤ n := ((le_max_left M₂ M₃).trans (le_max_right _ _)).trans hn
    have ha1 : cfPartQuotNat α (n + 2) = 1 :=
      lemma_one_first hα hβ (n := n + 1) (m := s + 1) (by omega) (by omega)
        (by simpa using heq0.le)
        (by simpa [heq0.symm] using convDen_lt_succ_of_pos hα (show 1 ≤ n by omega))
        (by simpa [heq2.symm] using convDen_lt_succ_of_pos hα (show 1 ≤ n + 1 by omega))
        fun t ht ↦ hcontr t ((hK₀T s hK₀).2.trans_le (by simpa using ht))
    exact hM₂ n (s - 1) h₂ ⟨by simpa [Nat.sub_add_cancel (show 1 ≤ s by omega)] using heq0,
      by simpa [show s - 1 + 2 = s + 1 by omega] using heq2, ha1⟩
  · have hK₀ : K₀ ≤ n := ((le_max_left K₀ M₁).trans (le_max_left _ _)).trans hn
    have h₃ : M₃ ≤ s := ((le_max_right M₂ M₃).trans (le_max_right _ _)).trans hs
    have hb1 : cfPartQuotNat β (s + 2) = 1 :=
      lemma_one_second hα hβ (n := n + 1) (m := s + 1) (by omega) (by omega)
        (by simpa using heq0.ge)
        (by simpa [heq0] using convDen_lt_succ_of_pos hβ (show 1 ≤ s by omega))
        (by simpa [heq2] using convDen_lt_succ_of_pos hβ (show 1 ≤ s + 1 by omega))
        fun t ht ↦ hcontr t ((hK₀T n hK₀).1.trans_le (by simpa using ht))
    exact hM₃ s (n - 1) h₃ ⟨by simpa [Nat.sub_add_cancel (show 1 ≤ n by omega)] using heq0.symm,
      by simpa [show n - 1 + 2 = n + 1 by omega] using heq2.symm, hb1⟩

private lemma diffRecip_eq_at_shared_convDen {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) (heq : convDen α n = convDen β s) :
    diffRecip α β (convDen α n : ℝ) = (convDen β (s + 1) : ℝ) - (convDen α (n + 1) : ℝ) +
      (convDen α n : ℝ) * ((cfIter β (s + 2))⁻¹ - (cfIter α (n + 2))⁻¹) := by
  have ht : (1 : ℝ) ≤ convDen α n := by exact_mod_cast one_le_convDen hα n
  have hα_inv := inv_irrationalityMeasure_eq_succ_add_div hα ht le_rfl
    (by exact_mod_cast convDen_lt_succ_of_pos hα hn)
  have hβ_inv := inv_irrationalityMeasure_eq_succ_add_div hβ ht (by exact_mod_cast heq.symm.le)
    (by exact_mod_cast heq.symm ▸ convDen_lt_succ_of_pos hβ hs)
  rw [diffRecip_def, hβ_inv, hα_inv, ← heq, div_eq_mul_inv, div_eq_mul_inv]; ring

/-- Contradiction when `α` has infinitely many partial quotients `≥ 2` and
`|diffRecip α β t| < shulgaC * t` holds for all `t > T`. -/
theorem case_one_two_contradiction {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (hsub : ∀ k : ℤ, α - β ≠ k) (hadd : ∀ k : ℤ, α + β ≠ k)
    {T : ℝ} (hcontr : ∀ t : ℝ, T < t → |diffRecip α β t| < shulgaC * t)
    (hinf_a : ∀ K : ℕ, ∃ n : ℕ, K ≤ n ∧ 2 ≤ cfPartQuotNat α (n + 1)) : False := by
  obtain ⟨M, hM2, hMT, hno_conseq, hno_skip_a, hno_skip_b⟩ :=
    exists_word_cutoffs hα hβ hsub hadd hcontr
  have h12_a : ∀ n, M + 1 < n → 2 ≤ cfPartQuotNat α (n + 1) → ∃ s, convDen α n = convDen β s := by
    intro n hn ha; by_contra hnot; push Not at hnot
    exact case_one_one_left hα hβ (by omega) ha (fun s ↦ (hnot s).symm)
      fun t ht ↦ hcontr t ((hMT (n - 1) (by omega)).1.trans_le ht)
  have h12_b : ∀ m, M + 1 < m → 2 ≤ cfPartQuotNat β (m + 1) → ∃ r, convDen β m = convDen α r := by
    intro m hm hb; by_contra hnot; push Not at hnot
    exact case_one_one_right hα hβ (by omega) hb (fun r ↦ (hnot r).symm)
      fun t ht ↦ hcontr t ((hMT (m - 1) (by omega)).2.trans_le ht)
  obtain ⟨n, s, u, v, hMn, hMs, _, _, ha_ge2, hns_eq, h_end_eq, ha_ones, hb_ones, hcases⟩ :=
    case_one_two_gap_of_infinite hα hβ h12_a h12_b hinf_a hno_conseq hno_skip_a hno_skip_b
  have hqn_pos : (0 : ℝ) < convDen α n := by exact_mod_cast one_le_convDen hα n
  have hcontr_qn := hcontr (convDen α n : ℝ) (hMT n hMn).1
  have hd_eq := diffRecip_eq_at_shared_convDen hα hβ (by omega) (by omega) hns_eq
  have hqn1_gt2 : 2 * (convDen α n : ℝ) < convDen α (n + 1) := by
    have hrecR : (convDen α (n + 1) : ℝ) =
        (cfPartQuotNat α (n + 1) : ℝ) * convDen α n + convDen α (n - 1) := by
      exact_mod_cast convDen_succ_of_pos α (show 1 ≤ n by omega)
    have hqpR : (1 : ℝ) ≤ convDen α (n - 1) := by exact_mod_cast one_le_convDen hα (n - 1)
    have haR : (2 : ℝ) ≤ cfPartQuotNat α (n + 1) := by exact_mod_cast ha_ge2
    linarith [mul_le_mul_of_nonneg_right haR hqn_pos.le]
  have hα_pos : 0 < (cfIter α (n + 2))⁻¹ :=
    inv_pos.mpr (by linarith [one_lt_cfIter_succ hα (n + 1)])
  have hα_lt1 : (cfIter α (n + 2))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_cfIter_succ hα (n + 1))
  have hβ_pos : 0 < (cfIter β (s + 2))⁻¹ :=
    inv_pos.mpr (by linarith [one_lt_cfIter_succ hβ (s + 1)])
  have hβ_lt1 : (cfIter β (s + 2))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_cfIter_succ hβ (s + 1))
  have hC_lt : shulgaC * (convDen α n : ℝ) < (1 / 2 : ℝ) * convDen α n :=
    mul_lt_mul_of_pos_right shulgaC_lt_half hqn_pos
  rcases hcases with ⟨rfl, hu2, hts1⟩ | ⟨rfl, hv2, hqn1_eq⟩ | ⟨hu1, hv1, hne11⟩
  · have hq3 : convDen α (n + 3) = 2 * convDen α (n + 1) + convDen α n := by
      have h2 : convDen α (n + 2) = convDen α (n + 1) + convDen α n := by
        rw [convDen_add_two, ha_ones 1 le_rfl (by omega), one_mul]
      have h3 : convDen α (n + 3) = convDen α (n + 2) + convDen α (n + 1) := by
        rw [show n + 3 = (n + 1) + 2 by omega, convDen_add_two,
          show n + 1 + 2 = n + 3 by omega, ha_ones 2 (by omega) hu2, one_mul]
      omega
    have hts1_geR : 2 * (convDen α (n + 1) : ℝ) + convDen α n ≤ convDen β (s + 1) := by
      exact_mod_cast (show 2 * convDen α (n + 1) + convDen α n ≤ convDen β (s + 1) by
        rw [← hq3, hts1]; exact convDen_mono hα (by omega))
    have htail := mul_lt_mul_of_pos_left
      (show (-1 : ℝ) < (cfIter β (s + 2))⁻¹ - (cfIter α (n + 2))⁻¹ by linarith) hqn_pos
    have hd_lt := (le_abs_self _).trans_lt hcontr_qn
    rw [hd_eq] at hd_lt; linarith
  · have ht3 : convDen β (s + 3) = 2 * convDen β (s + 1) + convDen β s := by
      have h2 : convDen β (s + 2) = convDen β (s + 1) + convDen β s := by
        rw [convDen_add_two, hb_ones 1 le_rfl (by omega), one_mul]
      have h3 : convDen β (s + 3) = convDen β (s + 2) + convDen β (s + 1) := by
        rw [show s + 3 = (s + 1) + 2 by omega, convDen_add_two,
          show s + 1 + 2 = s + 3 by omega, hb_ones 2 (by omega) hv2, one_mul]
      omega
    have hqn1_geR : 2 * (convDen β (s + 1) : ℝ) + convDen α n ≤ convDen α (n + 1) := by
      exact_mod_cast (show 2 * convDen β (s + 1) + convDen α n ≤ convDen α (n + 1) by
        rw [hns_eq, ← ht3, hqn1_eq]; exact convDen_mono hβ (by omega))
    have hts1_gt : (convDen α n : ℝ) < convDen β (s + 1) := by
      have h := convDen_lt_succ_of_pos hβ (show 1 ≤ s by omega)
      rw [← hns_eq] at h; exact_mod_cast h
    have htail := mul_lt_mul_of_pos_left
      (show (-1 : ℝ) < (cfIter α (n + 2))⁻¹ - (cfIter β (s + 2))⁻¹ by linarith) hqn_pos
    have hd_lt := (neg_le_abs _).trans_lt hcontr_qn
    rw [hd_eq] at hd_lt; linarith
  · have hfib_eq : convDen α (n + 1) * Nat.fib (u + 1) + convDen α n * Nat.fib u =
        convDen β (s + 1) * Nat.fib (v + 1) + convDen α n * Nat.fib v := by
      rw [← convDen_succ_append_replicate_one α n u ha_ones, show n + 1 + u = n + u + 1 by omega,
        h_end_eq, show s + v + 1 = s + 1 + v by omega,
        convDen_succ_append_replicate_one β s v hb_ones, hns_eq]
    have hfib_eqR : (convDen α (n + 1) : ℝ) * Nat.fib (u + 1) + (convDen α n : ℝ) * Nat.fib u =
        (convDen β (s + 1) : ℝ) * Nat.fib (v + 1) + (convDen α n : ℝ) * Nat.fib v := by
      exact_mod_cast hfib_eq
    have hFv1_pos : (0 : ℝ) < Nat.fib (v + 1) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
    rcases lt_or_gt_of_ne hne11 with hlt11 | hgt11
    · have hv_lt_u : v < u := by
        by_contra hle
        have h1 := lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.fib_mono (by omega : u + 1 ≤ v + 1)))
          (Nat.mul_lt_mul_of_pos_right hlt11 (Nat.fib_pos.mpr (by omega)))
        have h2 := Nat.mul_le_mul_left (convDen α n) (Nat.fib_mono (not_lt.mp hle)); omega
      have hu2 : 2 ≤ u := by omega
      have hfu1_ge : (Nat.fib (v + 1) : ℝ) + Nat.fib v ≤ Nat.fib (u + 1) := by
        have h := Nat.fib_mono (show v + 2 ≤ u + 1 by omega)
        rw [Nat.fib_add_two, add_comm] at h; exact_mod_cast h
      have hfv1_split : (Nat.fib (v + 1) : ℝ) = Nat.fib v + Nat.fib (v - 1) := by
        exact_mod_cast fib_succ_of_pos hv1
      have hfu_ge : (Nat.fib v : ℝ) + Nat.fib (v - 1) ≤ Nat.fib u := by
        have h : (Nat.fib (v + 1) : ℝ) ≤ Nat.fib u := by
          exact_mod_cast Nat.fib_mono (show v + 1 ≤ u by omega)
        linarith
      have h2fv_ge : (Nat.fib (v + 1) : ℝ) ≤ 2 * Nat.fib v := by
        have hR : (Nat.fib (v - 1) : ℝ) ≤ Nat.fib v := by
          exact_mod_cast Nat.fib_mono (show v - 1 ≤ v by omega)
        linarith
      have hfv_pos : (1 : ℝ) ≤ Nat.fib v := by exact_mod_cast Nat.fib_pos.mpr hv1
      have hgap_mul : (3 / 2 : ℝ) * convDen α n * Nat.fib (v + 1) <
          ((convDen β (s + 1) : ℝ) - convDen α (n + 1)) * Nat.fib (v + 1) := by
        have hid : ((convDen β (s + 1) : ℝ) - convDen α (n + 1)) * Nat.fib (v + 1) =
            (convDen α (n + 1) : ℝ) * (Nat.fib (u + 1) - Nat.fib (v + 1)) +
              (convDen α n : ℝ) * (Nat.fib u - Nat.fib v) := by linarith [hfib_eqR]
        have h1 : (2 * (convDen α n : ℝ)) * Nat.fib v <
            (convDen α (n + 1) : ℝ) * (Nat.fib (u + 1) - Nat.fib (v + 1)) :=
          (mul_lt_mul_of_pos_right hqn1_gt2 (by linarith)).trans_le
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        have h2 := mul_le_mul_of_nonneg_left (by linarith : (Nat.fib (v - 1) : ℝ) ≤
          Nat.fib u - Nat.fib v) hqn_pos.le
        have h3 := congrArg ((convDen α n : ℝ) * ·) hfv1_split
        have h4 := mul_le_mul_of_nonneg_left h2fv_ge hqn_pos.le
        rw [hid]; linarith
      have hgap := lt_of_mul_lt_mul_right hgap_mul hFv1_pos.le
      have htail_b := inv_cfIter_gt_half_of_partQuot_one hβ (hb_ones 1 le_rfl hv1)
      have htail_a := inv_cfIter_lt_two_thirds_of_partQuot_ones hα (ha_ones 1 le_rfl (by omega))
        (ha_ones 2 (by omega) hu2)
      have htail := mul_lt_mul_of_pos_left
        (show (-1 / 6 : ℝ) < (cfIter β (s + 2))⁻¹ - (cfIter α (n + 2))⁻¹ by linarith) hqn_pos
      have hd_lt := (le_abs_self _).trans_lt hcontr_qn
      rw [hd_eq] at hd_lt; linarith
    · have hu_lt_v : u < v := by
        by_contra hle
        have h1 := lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.fib_mono (by omega : v + 1 ≤ u + 1)))
          (Nat.mul_lt_mul_of_pos_right hgt11 (Nat.fib_pos.mpr (by omega)))
        have h2 := Nat.mul_le_mul_left (convDen α n) (Nat.fib_mono (not_lt.mp hle)); omega
      have hv2 : 2 ≤ v := by omega
      have hfv1_rec := fib_succ_of_pos hv1
      have hfv_rec : Nat.fib v = Nat.fib (v - 1) + Nat.fib (v - 2) := by
        simpa [show v - 1 + 1 = v by omega, show v - 1 - 1 = v - 2 by omega] using
          fib_succ_of_pos (show 1 ≤ v - 1 by omega)
      have hfv1_ge : (Nat.fib (u + 1) : ℝ) + Nat.fib (v - 1) ≤ Nat.fib (v + 1) := by
        have := Nat.fib_mono (show u + 1 ≤ v by omega)
        exact_mod_cast (show Nat.fib (u + 1) + Nat.fib (v - 1) ≤ Nat.fib (v + 1) by omega)
      have hfv_ge : (Nat.fib u : ℝ) + Nat.fib (v - 2) ≤ Nat.fib v := by
        have := Nat.fib_mono (show u ≤ v - 1 by omega)
        exact_mod_cast (show Nat.fib u + Nat.fib (v - 2) ≤ Nat.fib v by omega)
      have hfv1_id : 2 * (Nat.fib (v - 1) : ℝ) + Nat.fib (v - 2) = Nat.fib (v + 1) := by
        exact_mod_cast (show 2 * Nat.fib (v - 1) + Nat.fib (v - 2) = Nat.fib (v + 1) by omega)
      have hfv_pred_pos : (1 : ℝ) ≤ Nat.fib (v - 1) := by
        exact_mod_cast Nat.fib_pos.mpr (by omega)
      have hgap_mul : (convDen α n : ℝ) * Nat.fib (v + 1) <
          ((convDen α (n + 1) : ℝ) - convDen β (s + 1)) * Nat.fib (v + 1) := by
        have hid : ((convDen α (n + 1) : ℝ) - convDen β (s + 1)) * Nat.fib (v + 1) =
            (convDen α (n + 1) : ℝ) * (Nat.fib (v + 1) - Nat.fib (u + 1)) +
              (convDen α n : ℝ) * (Nat.fib v - Nat.fib u) := by linarith [hfib_eqR]
        have h1 : (2 * (convDen α n : ℝ)) * Nat.fib (v - 1) <
            (convDen α (n + 1) : ℝ) * (Nat.fib (v + 1) - Nat.fib (u + 1)) :=
          (mul_lt_mul_of_pos_right hqn1_gt2 (by linarith)).trans_le
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        have h2 := mul_le_mul_of_nonneg_left (by linarith : (Nat.fib (v - 2) : ℝ) ≤
          Nat.fib v - Nat.fib u) hqn_pos.le
        have h3 := congrArg ((convDen α n : ℝ) * ·) hfv1_id
        rw [hid]; linarith
      have hgap := lt_of_mul_lt_mul_right hgap_mul hFv1_pos.le
      have htail_a := inv_cfIter_gt_half_of_partQuot_one hα (ha_ones 1 le_rfl hu1)
      have htail_b := inv_cfIter_lt_two_thirds_of_partQuot_ones hβ (hb_ones 1 le_rfl (by omega))
        (hb_ones 2 (by omega) hv2)
      have htail := mul_lt_mul_of_pos_left
        (show (-1 / 6 : ℝ) < (cfIter α (n + 2))⁻¹ - (cfIter β (s + 2))⁻¹ by linarith) hqn_pos
      have hd_lt := (neg_le_abs _).trans_lt hcontr_qn
      rw [hd_eq] at hd_lt; linarith

/-! ### Case 2: Golden-Ratio Tails (``, `\eqref{option1}`, `\eqref{option2}`) -/

/-- If all partial quotients `cfPartQuotNat ξ (k + 1)` from index `m` onward equal `1`, then
`cfIter ξ (m + 1) = tau`. -/
theorem cfIter_eq_tau_of_partQuot_one {ξ : ℝ} (hξ : Irrational ξ) {m : ℕ}
    (hones : ∀ k : ℕ, m ≤ k → cfPartQuotNat ξ (k + 1) = 1) : cfIter ξ (m + 1) = tau := by
  set a := cfDigit (Int.fract ξ)
  have ha : ∀ i, 1 ≤ i → 1 ≤ a i := fun i hi ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    dsimp only [a]; rw [cfDigit_fract_eq_cfPartQuotNat ξ hi]; exact one_le_cfPartQuotNat_succ hξ j
  have hshift : infEvalInt 0 (fun i ↦ a (m + i)) = infEvalInt 0 (fun _ ↦ 1) := by
    have hfin : finEvalInt 0 (fun i ↦ a (m + i)) = finEvalInt 0 (fun _ ↦ 1) := by
      ext n; rw [finEvalInt_def, finEvalInt_def]; congr 1; refine List.map_congr_left fun j _ ↦ ?_
      dsimp only [a]; rw [cfDigit_fract_eq_cfPartQuotNat ξ (by omega),
        show m + (j + 1) = (m + j) + 1 by omega, hones (m + j) (by omega)]
    rw [infEvalInt_def, infEvalInt_def, hfin]
  have hgold : infEvalInt 0 (fun _ ↦ 1) = phi := by rw [golden_ratio_infEval_witness.1, phi_def]
  rw [cfIter_succ_eq_inv_iterate_gaussMap, fract_eq_infEvalInt_cfDigit hξ,
    iterate_gaussMap_infEvalInt_zero ha m, hshift, hgold, ← tau_inv_eq_phi, inv_inv]

private lemma lemma_qqtt_Q {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    {N₀ : ℕ} (htail_a : ∀ n : ℕ, N₀ < n → cfPartQuotNat α (n + 1) = 1)
    {T : ℝ} (hcontr : ∀ t : ℝ, T < t → |diffRecip α β t| < shulgaC * t) :
    {k : ℕ | ∃ n : ℕ, cfWord α β k = .Q n ∧ cfWord α β (k + 1) = .Q (n + 1)}.Finite := by
  by_contra hinf; change Set.Infinite _ at hinf
  obtain ⟨K_T, _, hKT⟩ := exists_convDen_gt_cutoff hα hβ T
  obtain ⟨n, s, hnM, hsM, hn1, _, hprev, hqs, hqq, hqt⟩ :=
    cfWord_inf_QQ_start hα hβ hinf (max (N₀ + 2) K_T)
  have hnN : N₀ + 2 ≤ n := (le_max_left _ _).trans hnM
  have hsK : K_T ≤ s := (le_max_right _ _).trans hsM
  have ht₁ : (1 : ℝ) ≤ convDen β s := by exact_mod_cast one_le_convDen hβ s
  have ht₂ : (1 : ℝ) ≤ convDen α (n + 1) := by exact_mod_cast one_le_convDen hα (n + 1)
  have ht₁_T : T < convDen β s := (hKT s hsK).2
  have hqsR : (convDen β s : ℝ) < convDen α n := by exact_mod_cast hqs
  have hqqR : (convDen α n : ℝ) < convDen α (n + 1) := by exact_mod_cast hqq
  have hβ_eq : irrationalityMeasure β (convDen β s : ℝ) =
      irrationalityMeasure β (convDen α (n + 1) : ℝ) :=
    irrationalityMeasure_congr_interval hβ le_rfl (by exact_mod_cast hqs.trans (hqq.trans hqt))
      (hqsR.trans hqqR).le (by exact_mod_cast hqt)
  have hiter1 : cfIter α (n + 1) = tau :=
    cfIter_eq_tau_of_partQuot_one hα fun k hk ↦ htail_a k (by omega)
  have hiter2 : cfIter α (n + 2) = tau :=
    cfIter_eq_tau_of_partQuot_one hα fun k hk ↦ htail_a k (by omega)
  have hα₁ : (irrationalityMeasure α (convDen β s : ℝ))⁻¹ =
      (convDen α n : ℝ) + phi * convDen α (n - 1) := by
    have h := inv_irrationalityMeasure_eq_succ_add_div hα ht₁ (r := n - 1)
      (by exact_mod_cast hprev) (by rw [Nat.sub_add_cancel hn1]; exact hqsR)
    rwa [Nat.sub_add_cancel hn1, show n - 1 + 2 = n + 1 by omega, hiter1, div_eq_mul_inv,
      tau_inv_eq_phi, mul_comm] at h
  have hα₂ : (irrationalityMeasure α (convDen α (n + 1) : ℝ))⁻¹ =
      tau * convDen α (n + 1) + convDen α n := by
    have h := inv_irrationalityMeasure_eq_cfIter hα ht₂ le_rfl
      (by exact_mod_cast convDen_lt_succ_of_pos hα (show 1 ≤ n + 1 by omega))
    rwa [hiter2, convDenPred_succ, mul_comm] at h
  have hrec : (convDen α (n + 1) : ℝ) = convDen α n + convDen α (n - 1) := by
    exact_mod_cast convDen_succ_of_partQuot_one α hn1 (htail_a n (by omega))
  have hc₁ := (le_abs_self _).trans_lt (hcontr _ ht₁_T)
  have hc₂ := (neg_le_abs _).trans_lt (hcontr _ (ht₁_T.trans (hqsR.trans hqqR)))
  have hsub_eq : diffRecip α β (convDen β s : ℝ) - diffRecip α β (convDen α (n + 1) : ℝ) =
      tau * convDen α (n + 1) - phi * convDen α (n - 1) := by
    rw [diffRecip_def, diffRecip_def, hβ_eq, hα₂, hα₁]; ring
  have hqn_pos : (0 : ℝ) < convDen α n := by exact_mod_cast one_le_convDen hα n
  have hqn1_pos : (0 : ℝ) < convDen α (n + 1) := by linarith
  have h1 := mul_lt_mul_of_pos_left hqsR shulgaC_pos
  have h2 := mul_lt_mul_of_pos_right one_lt_tau_sub_shulgaC hqn1_pos
  rw [sub_mul, one_mul] at h2
  have h3 := mul_lt_mul_of_pos_right shulgaC_lt_phi hqn_pos
  have h4 := mul_lt_mul_of_pos_right phi_lt_one hqn1_pos
  have h5 := congrArg (phi * ·) hrec; rw [mul_add] at h5
  linarith

/-- Under eventual-ones tails on `α` and `β` and `|diffRecip α β t| < shulgaC * t` for `t > T`,
only finitely many consecutive `QQ` or `TT` pairs occur in `cfWord α β`. -/
theorem lemma_qqtt {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    {N₀ : ℕ} (htail_a : ∀ n : ℕ, N₀ < n → cfPartQuotNat α (n + 1) = 1)
    (htail_b : ∀ m : ℕ, N₀ < m → cfPartQuotNat β (m + 1) = 1)
    {T : ℝ} (hcontr : ∀ t : ℝ, T < t → |diffRecip α β t| < shulgaC * t) :
    {k : ℕ | ∃ n : ℕ, cfWord α β k = .Q n ∧ cfWord α β (k + 1) = .Q (n + 1)}.Finite ∧
      {k : ℕ | ∃ s : ℕ, cfWord α β k = .T s ∧ cfWord α β (k + 1) = .T (s + 1)}.Finite := by
  refine ⟨lemma_qqtt_Q hα hβ htail_a hcontr, ?_⟩
  have hcontr' : ∀ t : ℝ, T < t → |diffRecip β α t| < shulgaC * t := by
    intro t ht; rw [← neg_diffRecip, abs_neg]; exact hcontr t ht
  have hQ_swap := lemma_qqtt_Q hβ hα htail_b hcontr'
  have hset : {k : ℕ | ∃ s : ℕ, cfWord α β k = .T s ∧ cfWord α β (k + 1) = .T (s + 1)} =
      {k : ℕ | ∃ s : ℕ, cfWord β α k = .Q s ∧ cfWord β α (k + 1) = .Q (s + 1)} := by
    ext k; simp only [Set.mem_ofPred_eq, cfWord_eq_T_iff_swap hα hβ]
  rwa [hset]

private lemma exists_nat_cutoff_of_finite {S : Set ℕ} (hS : S.Finite) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → k ∉ S := by
  classical
  refine ⟨hS.toFinset.sup id + 1, fun k hk hmem ↦ ?_⟩
  have hle : k ≤ hS.toFinset.sup id := Finset.le_sup (f := id) (hS.mem_toFinset.mpr hmem); omega

private lemma irrationalityMeasure_eq_cfXi {ξ : ℝ} (hξ : Irrational ξ) {t : ℝ} {r : ℕ}
    (hlo : (convDen ξ r : ℝ) ≤ t) (hhi : t < (convDen ξ (r + 1) : ℝ)) :
    irrationalityMeasure ξ t = cfXi ξ r := by
  rw [cfXi_def]; exact irrationalityMeasure_congr_interval hξ hlo hhi le_rfl (hlo.trans_lt hhi)

private lemma phi_lt_ratio_or_next {ξ : ℝ} (hξ : Irrational ξ) {k : ℕ}
    (hrec : convDen ξ (k + 1) = convDen ξ k + convDen ξ (k - 1)) :
    phi < (convDen ξ (k - 1) : ℝ) / convDen ξ k ∨
      phi < (convDen ξ k : ℝ) / convDen ξ (k + 1) := by
  set r : ℝ := (convDen ξ (k - 1) : ℝ) / convDen ξ k
  have hqk_pos : (0 : ℝ) < convDen ξ k := by exact_mod_cast one_le_convDen hξ k
  have hqp_pos : (0 : ℝ) < convDen ξ (k - 1) := by exact_mod_cast one_le_convDen hξ (k - 1)
  have hr_pos : 0 < r := div_pos hqp_pos hqk_pos
  have hne : phi ≠ r := by
    have hrat : r = (((convDen ξ (k - 1) : ℚ) / convDen ξ k : ℚ) : ℝ) := by push_cast; rfl
    rw [hrat]; exact irrational_phi.ne_rat _
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl hlt
  · right
    have hrecR : (convDen ξ (k + 1) : ℝ) = convDen ξ k + convDen ξ (k - 1) := by
      exact_mod_cast hrec
    have hnext_eq : (convDen ξ k : ℝ) / convDen ξ (k + 1) = (1 + r)⁻¹ := by
      rw [hrecR]; dsimp only [r]
      field_simp [hqk_pos.ne', (by linarith : (convDen ξ k : ℝ) + convDen ξ (k - 1) ≠ 0)]
    rw [hnext_eq, phi_eq_inv_one_add_phi, ← one_div, ← one_div]
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

private lemma cfXi_inv_diff_gt_shulgaC {ξ : ℝ} (hξ : Irrational ξ) {k : ℕ} (hk : 1 ≤ k)
    (hiter : cfIter ξ (k + 1) = tau) {big : ℝ} (hrat : √tau ≤ big / cfXi ξ k)
    (hphi_lt : phi < (convDen ξ (k - 1) : ℝ) / convDen ξ k) :
    shulgaC * (convDen ξ k : ℝ) < (cfXi ξ k)⁻¹ - big⁻¹ := by
  have hxi_pos : 0 < cfXi ξ k := cfXi_pos hξ k
  have hst_pos : 0 < √tau := Real.sqrt_pos.mpr tau_pos
  have hphi_sqrt : √phi = (√tau)⁻¹ := by rw [← tau_inv_eq_phi, Real.sqrt_inv]
  have hbig_inv : big⁻¹ ≤ (cfXi ξ k)⁻¹ * √phi := by
    rw [hphi_sqrt, ← mul_inv, mul_comm (cfXi ξ k) √tau]
    exact inv_anti₀ (mul_pos hst_pos hxi_pos) ((le_div_iff₀ hxi_pos).mp hrat)
  have hqk_pos : (0 : ℝ) < convDen ξ k := by exact_mod_cast one_le_convDen hξ k
  have hcur : (cfXi ξ k)⁻¹ =
      (convDen ξ k : ℝ) * (tau + (convDen ξ (k - 1) : ℝ) / convDen ξ k) := by
    rw [cfXi_inv_eq hξ hk, hiter, convDenPred_eq_sub_one ξ hk]; field_simp [hqk_pos.ne']
  have h1_sub_pos : 0 < 1 - √phi := by
    have hlt : √phi < 1 := by simpa using Real.sqrt_lt_sqrt phi_pos.le phi_lt_one
    linarith
  have hstrict : shulgaC * (convDen ξ k : ℝ) < (cfXi ξ k)⁻¹ * (1 - √phi) := by
    rw [hcur, shulgaC_def, ← tau_add_phi]
    have hlt : tau + phi < tau + (convDen ξ (k - 1) : ℝ) / convDen ξ k := by linarith
    linarith [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt hqk_pos) h1_sub_pos]
  linarith

/-- Contradiction when both `α` and `β` have eventual-ones partial quotients and
`|diffRecip α β t| < shulgaC * t` holds for all `t > T`. -/
theorem case_two_contradiction {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (hsub : ∀ k : ℤ, α - β ≠ k) (hadd : ∀ k : ℤ, α + β ≠ k)
    {N₀ : ℕ} (htail_a : ∀ n : ℕ, N₀ < n → cfPartQuotNat α (n + 1) = 1)
    (htail_b : ∀ m : ℕ, N₀ < m → cfPartQuotNat β (m + 1) = 1)
    {T : ℝ} (hcontr : ∀ t : ℝ, T < t → |diffRecip α β t| < shulgaC * t) : False := by
  obtain ⟨M₀, _, hMT, hno_conseq, hno_skip_a, hno_skip_b⟩ :=
    exists_word_cutoffs hα hβ hsub hadd hcontr
  obtain ⟨hQQ_fin, hTT_fin⟩ := lemma_qqtt hα hβ htail_a htail_b hcontr
  obtain ⟨K₁, hK₁⟩ := exists_nat_cutoff_of_finite hQQ_fin
  obtain ⟨K₂, hK₂⟩ := exists_nat_cutoff_of_finite hTT_fin
  obtain ⟨n, s, hnM, hsM, _, _, _, _, halt⟩ :=
    cfWord_eventually_alternating hα hβ htail_a htail_b hno_conseq hno_skip_a hno_skip_b
      (K₀ := max K₁ K₂) (fun k hk j h ↦ hK₁ k ((le_max_left _ _).trans hk) ⟨j, h⟩)
      (fun k hk j h ↦ hK₂ k ((le_max_right _ _).trans hk) ⟨j, h⟩) (M := max (M₀ + 1) (N₀ + 3))
  have hn_M₀ : M₀ + 1 ≤ n := (le_max_left _ _).trans hnM
  have hs_M₀ : M₀ + 1 ≤ s := (le_max_left _ _).trans hsM
  have hn_N₀ : N₀ + 3 ≤ n := (le_max_right _ _).trans hnM
  have hs_N₀ : N₀ + 3 ≤ s := (le_max_right _ _).trans hsM
  obtain ⟨hc1, hc2, hc3⟩ := halt 0; obtain ⟨_, hc4, hc5⟩ := halt 1
  simp only [Nat.add_zero] at hc1 hc2 hc3
  have hc1R : (convDen α (n - 1) : ℝ) < convDen β s := by exact_mod_cast hc1
  have hc2R : (convDen β s : ℝ) < convDen α n := by exact_mod_cast hc2
  have hc3R : (convDen α n : ℝ) < convDen β (s + 1) := by exact_mod_cast hc3
  have hc4R : (convDen β (s + 1) : ℝ) < convDen α (n + 1) := by exact_mod_cast hc4
  have hc5R : (convDen α (n + 1) : ℝ) < convDen β (s + 2) := by exact_mod_cast hc5
  have hT_ts : T < convDen β s := (hMT s (by omega)).2
  have hT_ts1 : T < convDen β (s + 1) := hT_ts.trans (hc2R.trans hc3R)
  have hT_qn : T < convDen α n := hT_ts.trans hc2R
  have hT_qn1 : T < convDen α (n + 1) := hT_ts1.trans hc4R
  have hd_ts : diffRecip α β (convDen β s : ℝ) = (cfXi β s)⁻¹ - (cfXi α (n - 1))⁻¹ := by
    rw [diffRecip_def, cfXi_def β s,
      irrationalityMeasure_eq_cfXi hα hc1R.le (by rw [Nat.sub_add_cancel (by omega)]; exact hc2R)]
  have hd_ts1 : diffRecip α β (convDen β (s + 1) : ℝ) = (cfXi β (s + 1))⁻¹ - (cfXi α n)⁻¹ := by
    rw [diffRecip_def, cfXi_def β (s + 1), irrationalityMeasure_eq_cfXi hα hc3R.le hc4R]
  have hd_qn : -diffRecip α β (convDen α n : ℝ) = (cfXi α n)⁻¹ - (cfXi β s)⁻¹ := by
    rw [diffRecip_def, cfXi_def α n, irrationalityMeasure_eq_cfXi hβ hc2R.le hc3R]; ring
  have hd_qn1 : -diffRecip α β (convDen α (n + 1) : ℝ) =
      (cfXi α (n + 1))⁻¹ - (cfXi β (s + 1))⁻¹ := by
    rw [diffRecip_def, cfXi_def α (n + 1), irrationalityMeasure_eq_cfXi hβ hc4R.le hc5R]; ring
  have hα_n1 := cfIter_eq_tau_of_partQuot_one hα (m := n) fun k hk ↦ htail_a k (by omega)
  have hα_n2 := cfIter_eq_tau_of_partQuot_one hα (m := n + 1) fun k hk ↦ htail_a k (by omega)
  have hβ_s1 := cfIter_eq_tau_of_partQuot_one hβ (m := s) fun k hk ↦ htail_b k (by omega)
  have hβ_s2 := cfIter_eq_tau_of_partQuot_one hβ (m := s + 1) fun k hk ↦ htail_b k (by omega)
  have hrat_a1 := (cfXi_ratio hα (by omega : 1 ≤ n) (hc1.trans hc2)).trans hα_n1
  have hrat_a2 : cfXi α n / cfXi α (n + 1) = tau :=
    (cfXi_ratio hα (by omega : 1 ≤ n + 1) (hc3.trans hc4)).trans hα_n2
  have hrat_b2 : cfXi β s / cfXi β (s + 1) = tau :=
    (cfXi_ratio hβ (by omega : 1 ≤ s + 1) (hc2.trans hc3)).trans hβ_s2
  have hx_p := cfXi_pos hα (n - 1); have hx_n := cfXi_pos hα n; have hx_n1 := cfXi_pos hα (n + 1)
  have hy_s := cfXi_pos hβ s; have hy_s1 := cfXi_pos hβ (s + 1)
  have hst_sq : √tau * √tau = tau := Real.mul_self_sqrt tau_pos.le
  rcases le_total (cfXi β s / cfXi α n) √tau with hcase | hcase
  · have hprod1 : (cfXi α (n - 1) / cfXi β s) * (cfXi β s / cfXi α n) = √tau * √tau := by
      rw [hst_sq, ← hrat_a1]; field_simp [hy_s.ne', hx_n.ne']
    have hprod2 : (cfXi β s / cfXi α n) * (cfXi α n / cfXi β (s + 1)) = √tau * √tau := by
      rw [hst_sq, ← hrat_b2]; field_simp [hx_n.ne', hy_s1.ne']
    have hge1 : √tau ≤ cfXi α (n - 1) / cfXi β s := by
      nlinarith [div_pos hx_p hy_s, Real.sqrt_pos.mpr tau_pos]
    have hge2 : √tau ≤ cfXi α n / cfXi β (s + 1) := by
      nlinarith [div_pos hx_n hy_s1, Real.sqrt_pos.mpr tau_pos]
    have hrec_b := convDen_succ_of_partQuot_one β (by omega : 1 ≤ s) (htail_b s (by omega))
    rcases phi_lt_ratio_or_next hβ hrec_b with hphi1 | hphi2
    · have hgt := cfXi_inv_diff_gt_shulgaC hβ (by omega : 1 ≤ s) hβ_s1 hge1 hphi1
      have hc := (le_abs_self _).trans_lt (hcontr _ hT_ts); rw [hd_ts] at hc; linarith
    · have hgt := cfXi_inv_diff_gt_shulgaC hβ (by omega : 1 ≤ s + 1) hβ_s2 hge2
        (by simpa using hphi2)
      have hc := (le_abs_self _).trans_lt (hcontr _ hT_ts1); rw [hd_ts1] at hc; linarith
  · have hrat_eq : cfXi β (s + 1) / cfXi α (n + 1) = cfXi β s / cfXi α n := by
      have hb : cfXi β s = tau * cfXi β (s + 1) := (div_eq_iff hy_s1.ne').mp hrat_b2
      have ha : cfXi α n = tau * cfXi α (n + 1) := (div_eq_iff hx_n1.ne').mp hrat_a2
      rw [hb, ha, mul_div_mul_left _ _ tau_pos.ne']
    have hge2 : √tau ≤ cfXi β (s + 1) / cfXi α (n + 1) := hrat_eq ▸ hcase
    have hrec_a := convDen_succ_of_partQuot_one α (by omega : 1 ≤ n) (htail_a n (by omega))
    rcases phi_lt_ratio_or_next hα hrec_a with hphi1 | hphi2
    · have hgt := cfXi_inv_diff_gt_shulgaC hα (by omega : 1 ≤ n) hα_n1 hcase hphi1
      have hc := (neg_le_abs _).trans_lt (hcontr _ hT_qn); rw [hd_qn] at hc; linarith
    · have hgt := cfXi_inv_diff_gt_shulgaC hα (by omega : 1 ≤ n + 1) hα_n2 hge2
        (by simpa using hphi2)
      have hc := (neg_le_abs _).trans_lt (hcontr _ hT_qn1); rw [hd_qn1] at hc; linarith

/-! ### Main Theorem (``, `main.tex` L141–151) -/

/-- For any two irrational numbers `α, β` with `α ± β ∉ ℤ` and any `T ≥ 1`, there exists `t ≥ T`
such that `shulgaC * t ≤ |(irrationalityMeasure α t)⁻¹ - (irrationalityMeasure β t)⁻¹|`. -/
theorem theorem_one_part_one {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (hsub : ∀ k : ℤ, α - β ≠ k) (hadd : ∀ k : ℤ, α + β ≠ k) {T : ℝ} (hT : 1 ≤ T) :
    ∃ t : ℝ, T ≤ t ∧
      shulgaC * t ≤ |(irrationalityMeasure α t)⁻¹ - (irrationalityMeasure β t)⁻¹| := by
  by_contra hnot; push Not at hnot
  obtain ⟨r, _, hr⟩ := exists_convDen_interval hα hT
  have hcontr : ∀ t : ℝ, (convDen α (r + 1) : ℝ) < t → |diffRecip α β t| < shulgaC * t := by
    intro t ht; rw [abs_diffRecip_eq]; exact hnot t (hr.le.trans ht.le)
  by_cases hinf_a : ∀ K : ℕ, ∃ n : ℕ, K ≤ n ∧ 2 ≤ cfPartQuotNat α (n + 1)
  · exact case_one_two_contradiction hα hβ hsub hadd hcontr hinf_a
  · by_cases hinf_b : ∀ K : ℕ, ∃ m : ℕ, K ≤ m ∧ 2 ≤ cfPartQuotNat β (m + 1)
    · have hsub' : ∀ k : ℤ, β - α ≠ k := fun k hk ↦ hsub (-k) (by push_cast; linarith)
      have hadd' : ∀ k : ℤ, β + α ≠ k := fun k hk ↦ hadd k (by linarith)
      have hcontr' : ∀ t : ℝ, (convDen α (r + 1) : ℝ) < t → |diffRecip β α t| < shulgaC * t := by
        intro t ht; rw [← neg_diffRecip, abs_neg]; exact hcontr t ht
      exact case_one_two_contradiction hβ hα hsub' hadd' hcontr' hinf_b
    · push Not at hinf_a hinf_b; obtain ⟨K₁, hK₁⟩ := hinf_a; obtain ⟨K₂, hK₂⟩ := hinf_b
      have htail_a : ∀ n : ℕ, max K₁ K₂ < n → cfPartQuotNat α (n + 1) = 1 := fun n hn ↦ by
        have := hK₁ n ((le_max_left K₁ K₂).trans hn.le); have := one_le_cfPartQuotNat_succ hα n
        omega
      have htail_b : ∀ m : ℕ, max K₁ K₂ < m → cfPartQuotNat β (m + 1) = 1 := fun m hm ↦ by
        have := hK₂ m ((le_max_right K₁ K₂).trans hm.le); have := one_le_cfPartQuotNat_succ hβ m
        omega
      exact case_two_contradiction hα hβ hsub hadd htail_a htail_b hcontr

/-- Optimal reciprocal irrationality-measure separation for two irrational numbers:
(1) for all irrationals `α, β` with `α ± β ∉ ℤ` and every `T ≥ 1`, there exists `t ≥ T` with
`shulgaC * t ≤ |(irrationalityMeasure α t)⁻¹ - (irrationalityMeasure β t)⁻¹|`;
(2) for every `ε > 0`, there exist irrationals `α, β` with `α ± β ∉ ℤ` and `T ≥ 1` such that
`|(irrationalityMeasure α t)⁻¹ - (irrationalityMeasure β t)⁻¹| ≤ (shulgaC + ε) * t` for all
`t ≥ T`. -/
theorem theorem_one :
    (∀ {α β : ℝ}, Irrational α → Irrational β → (∀ k : ℤ, α - β ≠ k) → (∀ k : ℤ, α + β ≠ k) →
      ∀ {T : ℝ}, 1 ≤ T → ∃ t : ℝ, T ≤ t ∧
        shulgaC * t ≤ |(irrationalityMeasure α t)⁻¹ - (irrationalityMeasure β t)⁻¹|) ∧
    (∀ {ε : ℝ}, 0 < ε → ∃ α β : ℝ, Irrational α ∧ Irrational β ∧
      (∀ k : ℤ, α - β ≠ k) ∧ (∀ k : ℤ, α + β ≠ k) ∧ ∃ T : ℝ, 1 ≤ T ∧ ∀ t : ℝ, T ≤ t →
        |(irrationalityMeasure α t)⁻¹ - (irrationalityMeasure β t)⁻¹| ≤ (shulgaC + ε) * t) :=
  ⟨fun hα hβ hsub hadd _ hT ↦ theorem_one_part_one hα hβ hsub hadd hT,
   fun hε ↦ theorem_one_part_two hε⟩

end Papers.arxiv_2104_03405
