module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Baudot, "On Information Links",
   arXiv:2103.02002 (v3), https://arxiv.org/abs/2103.02002, DOI:
   https://doi.org/10.1007/978-3-030-80209-7_68. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02002.GeneralKLinks

/-!
# Full-Simplex Counterexamples for $k$-Brunnian Information Links and Section 2 Sign

Formalization of full-simplex counterexamples to the literal uniqueness claim of Theorem 3.2 and
to both the lower bound and uniqueness claims of Theorem 3.3 from Section 3, as well as the
Section 2 (line 89) sign identity $-I_4 = D(p \Vert \hat{p})$, from Pierre Baudot,
*On Information Links* (`arXiv:2103.02002v3`), under standard Lean axioms.

## Main declarations

Inside `namespace Papers.«arxiv-2103.02002»`:

- `antipodalProb`, `synchronizedProb`, `synchronizedFourProb`,
  `interactionInfoBits_antipodalProb_even`,
  `synchronizedProb_even_counterexample`, `synchronizedFourProb_counterexample`,
  `not_forall_isProbDist_fin_four_interactionInfoBits_eq_neg_one_imp_brunnian`,
  `not_forall_isProbDist_even_ge_four_interactionInfoBits_eq_neg_one_imp_brunnian`,
  `not_forall_ge_two_isProbDist_interactionInfoBits_eq_neg_one_imp_brunnian`: antipodal
  two-point distributions achieving $J_k = -1$ for all even $k \ge 4$ without subtuple independence,
  refuting literal uniqueness on the unrestricted probability simplex.
- `sixPointFiveProb`, `interactionInfoBits_sixPointFiveProb`,
  `interactionInfoBits_sixPointFiveProb_lt_neg_one`,
  `interactionInfoBits_sixPointFiveProb_lt_neg_singleton_entropy`,
  `exists_probDist_fin_five_interactionInfoBits_lt_neg_one`,
  `not_forall_isProbDist_fin_five_interactionInfoBits_ge_neg_one`,
  `not_forall_isProbDist_fin_five_interactionInfoBits_ge_neg_singleton_entropy`,
  `not_forall_ge_two_isProbDist_interactionInfoBits_ge_neg_one`,
  `not_forall_ge_two_isProbDist_interactionInfoBits_ge_neg_singleton_entropy`: 5-variable
  6-point uniform distribution refuting both $J_5 \ge -1$ and $J_5 \ge -\min_i H(X_i)$ (and the
  universal-over-$k$ bounds for $k \ge 2$) on the unrestricted probability simplex.
- `exists_probDist_fin_four_neg_mutualInfoBits_ne_klDivBits_kirkwoodApprox`: explicit 4-Brunnian
  parity witness refuting $-I_4 = D(p \Vert \hat{p})$.

## Source correspondence

In `paper1_GSI2021.tex`:
- Section 2 (line 89): `exists_probDist_fin_four_neg_mutualInfoBits_ne_klDivBits_kirkwoodApprox`
  refutes $-I_4 = D(p \Vert \hat{p})$ on `brunnianParityProb 4 false` (where
  $D(p \Vert \hat{p}) = -J_4 = I_4 = 1 \ne -1 = -I_4$).
- Section 3, Theorem 3.2 (lines 124–184): full-simplex uniqueness counterexamples
  `synchronizedFourProb_counterexample` and
  `not_forall_isProbDist_fin_four_interactionInfoBits_eq_neg_one_imp_brunnian` ($k = 4$).
- Section 3, Theorem 3.3 (lines 187–198): full-simplex uniqueness counterexamples
  `synchronizedProb_even_counterexample` and
  `not_forall_isProbDist_even_ge_four_interactionInfoBits_eq_neg_one_imp_brunnian` (even $k \ge 4$),
  full-simplex lower-bound refutations
  `exists_probDist_fin_five_interactionInfoBits_lt_neg_one`,
  `not_forall_isProbDist_fin_five_interactionInfoBits_ge_neg_one`, and
  `not_forall_isProbDist_fin_five_interactionInfoBits_ge_neg_singleton_entropy` ($k = 5$), and
  universal-over-$k$ ($k \ge 2$) refutations
  `not_forall_ge_two_isProbDist_interactionInfoBits_ge_neg_one`,
  `not_forall_ge_two_isProbDist_interactionInfoBits_ge_neg_singleton_entropy`, and
  `not_forall_ge_two_isProbDist_interactionInfoBits_eq_neg_one_imp_brunnian`.
-/

public section
noncomputable section

namespace Papers.arxiv_2103_02002

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

section AntipodalAndSynchronized

/-- The antipodal two-point probability distribution on `Fin k → Bool` assigning mass `1 / 2` to
`u` and its bitwise complement `fun i ↦ !u i`, and `0` elsewhere. -/
@[expose] def antipodalProb {k : ℕ} (u x : Fin k → Bool) : ℝ :=
  if x = u ∨ x = (fun i ↦ !u i) then 1 / 2 else 0

/-- Definitional unfolding of `antipodalProb`. -/
lemma antipodalProb_def {k : ℕ} (u x : Fin k → Bool) :
    antipodalProb u x = if x = u ∨ x = (fun i ↦ !u i) then 1 / 2 else 0 := rfl

/-- The synchronized $k$-variable distribution placing mass `1 / 2` on all-`false` and `1 / 2` on
all-`true`. -/
@[expose] def synchronizedProb (k : ℕ) (x : Fin k → Bool) : ℝ :=
  antipodalProb (fun _ : Fin k ↦ false) x

/-- Definitional unfolding of `synchronizedProb`. -/
lemma synchronizedProb_def (k : ℕ) (x : Fin k → Bool) :
    synchronizedProb k x = antipodalProb (fun _ : Fin k ↦ false) x := rfl

/-- The synchronized 4-variable probability distribution on `Fin 4 → Bool`. -/
@[expose] def synchronizedFourProb (x : Fin 4 → Bool) : ℝ :=
  synchronizedProb 4 x

/-- Definitional unfolding of `synchronizedFourProb`. -/
lemma synchronizedFourProb_def (x : Fin 4 → Bool) :
    synchronizedFourProb x = synchronizedProb 4 x := rfl

/-- Replacing `u` by its bitwise complement leaves `antipodalProb u` unchanged. -/
@[simp]
theorem antipodalProb_complement {k : ℕ} (u : Fin k → Bool) :
    antipodalProb (fun i ↦ !u i) = antipodalProb u := by
  ext x; simp only [antipodalProb_def, Bool.not_not, or_comm]

/-- For `1 ≤ k`, `antipodalProb u` is a valid probability distribution on `Fin k → Bool`. -/
theorem isProbDist_antipodalProb {k : ℕ} (hk : 1 ≤ k) (u : Fin k → Bool) :
    IsProbDist (antipodalProb u) := by
  refine ⟨fun x ↦ by rw [antipodalProb_def]; split_ifs <;> positivity, ?_⟩
  have hne : u ≠ (fun i ↦ !u i) := fun h ↦
    Bool.self_ne_not (u ⟨0, hk⟩) (congrFun h ⟨0, hk⟩)
  have hsub : ({u, (fun i ↦ !u i)} : Finset (Fin k → Bool)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hne, antipodalProb_def, antipodalProb_def]
    simp only [true_or, or_true, ↓reduceIte]; norm_num
  · intro x _ hx; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rw [antipodalProb_def, ite_eq_right_iff.mpr fun h ↦ False.elim ((not_or.mpr hx) h)]

/-- For any nonempty `S : Finset (Fin k)`, the `S`-marginal of `antipodalProb u` places mass
`1 / 2` on `S.restrict u` and `S.restrict (fun i ↦ !u i)`, and `0` elsewhere. -/
theorem marginalProb_antipodalProb_of_nonempty {k : ℕ} (u : Fin k → Bool) {S : Finset (Fin k)}
    (hS : S.Nonempty) (xS : S → Bool) :
    marginalProb (antipodalProb u) S xS =
      if xS = S.restrict u ∨ xS = S.restrict (fun i ↦ !u i) then 1 / 2 else 0 := by
  rcases hS with ⟨i₀, hi₀⟩
  have hne : u ≠ (fun i ↦ !u i) := fun h ↦ Bool.self_ne_not (u i₀) (congrFun h i₀)
  have hneS : S.restrict u ≠ S.restrict (fun i ↦ !u i) := fun h ↦
    Bool.self_ne_not (u i₀) (congrFun h ⟨i₀, hi₀⟩)
  rw [marginalProb_def, Finset.sum_filter]
  have hsub : ({u, (fun i ↦ !u i)} : Finset (Fin k → Bool)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hne]
    simp only [antipodalProb_def, true_or, or_true, ↓reduceIte]
    by_cases h1 : xS = S.restrict u
    · subst h1; simp [hneS.symm]
    · by_cases h2 : xS = S.restrict (fun i ↦ !u i)
      · subst h2; simp [hneS]
      · simp [Ne.symm h1, Ne.symm h2, h1, h2]
  · intro x _ hx; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [antipodalProb_def, hx.1, hx.2]

/-- Every nonempty coordinate subset `S : Finset (Fin k)` has subset entropy `1` bit under
`antipodalProb u`. -/
theorem subsetEntropyBits_antipodalProb_of_nonempty {k : ℕ} (u : Fin k → Bool)
    {S : Finset (Fin k)} (hS : S.Nonempty) :
    subsetEntropyBits (antipodalProb u) S = 1 := by
  rcases hS with ⟨i₀, hi₀⟩
  have hneS : S.restrict u ≠ S.restrict (fun i ↦ !u i) := fun h ↦
    Bool.self_ne_not (u i₀) (congrFun h ⟨i₀, hi₀⟩)
  have hlog2 : (Real.log 2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [subsetEntropyBits_def, entropyBits_def, infoConst_def]
  have hsub : ({S.restrict u, S.restrict (fun i ↦ !u i)} : Finset (S → Bool)) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hneS,
      marginalProb_antipodalProb_of_nonempty u ⟨i₀, hi₀⟩ (S.restrict u),
      marginalProb_antipodalProb_of_nonempty u ⟨i₀, hi₀⟩ (S.restrict (fun i ↦ !u i))]
    simp only [true_or, or_true, ↓reduceIte, one_div, Real.log_inv]; field_simp [hlog2]; ring
  · intro xS _ hxS; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxS
    rw [marginalProb_antipodalProb_of_nonempty u ⟨i₀, hi₀⟩ xS,
      ite_eq_right_iff.mpr fun h ↦ False.elim ((not_or.mpr hxS) h), zero_mul]

/-- For every even `k` with `2 ≤ k` and every `u : Fin k → Bool`,
`interactionInfoBits (antipodalProb u) = -1`. -/
theorem interactionInfoBits_antipodalProb_even {k : ℕ} (hk : 2 ≤ k) (heven : Even k)
    (u : Fin k → Bool) :
    interactionInfoBits (antipodalProb u) = -1 := by
  have hne_univ : (Finset.univ : Finset (Fin k)) ≠ ∅ := by
    have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (by omega)
    exact Finset.univ_nonempty.ne_empty
  rw [interactionInfoBits_def, subsetInteractionInfoBits_eq_sum]
  have hcongr : ∀ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅,
      (-1 : ℝ) ^ ((Finset.univ : Finset (Fin k)).card - S.card) *
        subsetEntropyBits (antipodalProb u) S = (-1 : ℝ) ^ S.card := by
    intro S hS
    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
    rw [subsetEntropyBits_antipodalProb_of_nonempty u hSne, mul_one,
      Finset.card_univ, Fintype.card_fin]
    have hle : S.card ≤ k := by simpa using Finset.card_le_univ S
    have hpow : (-1 : ℝ) ^ (k - S.card) * (-1 : ℝ) ^ S.card = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hle, heven.neg_one_pow]
    have hsq : (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ S.card = 1 := by
      rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨S.card, two_mul S.card⟩]
    calc (-1 : ℝ) ^ (k - S.card)
        = (-1 : ℝ) ^ (k - S.card) * ((-1 : ℝ) ^ S.card * (-1 : ℝ) ^ S.card) := by
            rw [hsq, mul_one]
      _ = ((-1 : ℝ) ^ (k - S.card) * (-1 : ℝ) ^ S.card) * (-1 : ℝ) ^ S.card := by ring
      _ = (-1 : ℝ) ^ S.card := by rw [hpow, one_mul]
  rw [Finset.sum_congr rfl hcongr]
  have hfull := sum_powerset_neg_one_pow_card (Finset.univ : Finset (Fin k))
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne_univ h)] at hfull
  have hmem : (∅ : Finset (Fin k)) ∈ (Finset.univ : Finset (Fin k)).powerset :=
    Finset.mem_powerset.mpr (Finset.empty_subset _)
  rw [← Finset.add_sum_erase _ _ hmem] at hfull
  simp only [Finset.card_empty, pow_zero] at hfull; linarith

/-- For `3 ≤ k`, `antipodalProb u` is not subtuple-independent (pairwise independence fails). -/
theorem not_isSubtupleIndependent_antipodalProb {k : ℕ} (hk : 3 ≤ k) (u : Fin k → Bool) :
    ¬ IsSubtupleIndependent (antipodalProb u) := by
  intro hind
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
  have hne : ({i₀, i₁} : Finset (Fin k)) ≠ Finset.univ := fun hEq ↦ by
    have hcard := congrArg Finset.card hEq
    rw [Finset.card_pair h01, Finset.card_univ, Fintype.card_fin] at hcard; omega
  let xS : ({i₀, i₁} : Finset (Fin k)) → Bool := ({i₀, i₁} : Finset (Fin k)).restrict u
  have hpair := hind {i₀, i₁} hne xS
  have hlhs : marginalProb (antipodalProb u) {i₀, i₁} xS = 1 / 2 := by
    rw [marginalProb_antipodalProb_of_nonempty u ⟨i₀, Finset.mem_insert_self i₀ {i₁}⟩ xS,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h (Or.inl rfl))]
  have h1 : ∀ j : ({i₀, i₁} : Finset (Fin k)),
      marginalProb (antipodalProb u) {j.1} (fun _ ↦ xS j) = 1 / 2 := fun j ↦ by
    have heq : (fun _ : ({j.1} : Finset (Fin k)) ↦ xS j) =
        ({j.1} : Finset (Fin k)).restrict u := by
      ext ⟨a, ha⟩; obtain rfl := Finset.mem_singleton.mp ha; rfl
    rw [heq, marginalProb_antipodalProb_of_nonempty u (Finset.singleton_nonempty j.1),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h (Or.inl rfl))]
  simp_rw [h1] at hpair
  rw [hlhs, Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_pair h01] at hpair
  norm_num at hpair

/-- For `3 ≤ k`, no antipodal distribution `antipodalProb u` equals `brunnianParityProb k b`. -/
theorem antipodalProb_ne_brunnianParityProb {k : ℕ} (hk : 3 ≤ k) (u : Fin k → Bool) (b : Bool) :
    antipodalProb u ≠ brunnianParityProb k b :=
  fun h ↦ not_isSubtupleIndependent_antipodalProb hk u
    (h ▸ isSubtupleIndependent_brunnianParityProb (by omega) b)

/-- Full-simplex counterexample to literal uniqueness of $k$-Brunnian links for all even `k ≥ 4`:
`synchronizedProb k` is a valid probability distribution with maximally entropic single-variable
marginals and $J_k = -1$, yet fails subtuple independence and differs from both chiral $k$-Brunnian
parity distributions. -/
theorem synchronizedProb_even_counterexample {k : ℕ} (hk : 4 ≤ k) (heven : Even k) :
    IsProbDist (synchronizedProb k) ∧
    (∀ i : Fin k, subsetEntropyBits (synchronizedProb k) {i} = 1) ∧
    interactionInfoBits (synchronizedProb k) = -1 ∧
    ¬ IsSubtupleIndependent (synchronizedProb k) ∧
    synchronizedProb k ≠ brunnianParityProb k false ∧
    synchronizedProb k ≠ brunnianParityProb k true :=
  ⟨isProbDist_antipodalProb (by omega) _,
    fun i ↦ subsetEntropyBits_antipodalProb_of_nonempty _ (Finset.singleton_nonempty i),
    interactionInfoBits_antipodalProb_even (by omega) heven _,
    not_isSubtupleIndependent_antipodalProb (by omega) _,
    antipodalProb_ne_brunnianParityProb (by omega) _ false,
    antipodalProb_ne_brunnianParityProb (by omega) _ true⟩

/-- Full-simplex counterexample to literal uniqueness of 4-Brunnian links at `k = 4`:
`synchronizedFourProb` achieves $J_4 = -1$ with $H(X_i) = 1$, yet is not subtuple-independent and
differs from both 4-Brunnian parity links. -/
theorem synchronizedFourProb_counterexample :
    IsProbDist synchronizedFourProb ∧
    (∀ i : Fin 4, subsetEntropyBits synchronizedFourProb {i} = 1) ∧
    interactionInfoBits synchronizedFourProb = -1 ∧
    ¬ IsSubtupleIndependent synchronizedFourProb ∧
    synchronizedFourProb ≠ brunnianParityProb 4 false ∧
    synchronizedFourProb ≠ brunnianParityProb 4 true :=
  synchronizedProb_even_counterexample (by decide) (by decide)

/-- Explicit refutation of the literal full-simplex uniqueness claim of Theorem 3.2
(`k = 4`): `synchronizedFourProb` is a probability distribution on `Fin 4 → Bool` with
`interactionInfoBits synchronizedFourProb = -1`, yet equals neither `brunnianParityProb 4 false`
nor `brunnianParityProb 4 true`. -/
theorem not_forall_isProbDist_fin_four_interactionInfoBits_eq_neg_one_imp_brunnian :
    ¬ (∀ p : (Fin 4 → Bool) → ℝ,
      IsProbDist p → interactionInfoBits p = -1 →
        p = brunnianParityProb 4 false ∨ p = brunnianParityProb 4 true) := by
  intro hall
  rcases synchronizedFourProb_counterexample with ⟨hp, _, hJ, _, hneF, hneT⟩
  rcases hall synchronizedFourProb hp hJ with hEq | hEq
  · exact hneF hEq
  · exact hneT hEq

/-- Explicit refutation of the literal full-simplex uniqueness claim of Theorem 3.3 for
every even `k ≥ 4`: `synchronizedProb k` is a probability distribution on `Fin k → Bool` with
`interactionInfoBits (synchronizedProb k) = -1`, yet equals neither
`brunnianParityProb k false` nor `brunnianParityProb k true`. -/
theorem not_forall_isProbDist_even_ge_four_interactionInfoBits_eq_neg_one_imp_brunnian
    {k : ℕ} (hk : 4 ≤ k) (heven : Even k) :
    ¬ (∀ p : (Fin k → Bool) → ℝ,
      IsProbDist p → interactionInfoBits p = -1 →
        p = brunnianParityProb k false ∨ p = brunnianParityProb k true) := by
  intro hall
  rcases synchronizedProb_even_counterexample hk heven with ⟨hp, _, hJ, _, hneF, hneT⟩
  rcases hall (synchronizedProb k) hp hJ with hEq | hEq
  · exact hneF hEq
  · exact hneT hEq

end AntipodalAndSynchronized

section FiveVariableCounterexample

/-- The symmetric 6-point uniform probability distribution on `Fin 5 → Bool` supported on the
all-`false` vector and the 5 weight-4 vectors (`(trueCoords x).card = 4`). -/
def sixPointFiveProb (x : Fin 5 → Bool) : ℝ :=
  if (trueCoords x).card = 0 ∨ (trueCoords x).card = 4 then (1 : ℝ) / 6 else 0

/-- Definitional unfolding of `sixPointFiveProb`. -/
lemma sixPointFiveProb_def (x : Fin 5 → Bool) :
    sixPointFiveProb x =
      if (trueCoords x).card = 0 ∨ (trueCoords x).card = 4 then (1 : ℝ) / 6 else 0 := by rfl

private def fiveZero : Fin 5 → Bool := fun _ ↦ false
private def fiveUnit (j : Fin 5) : Fin 5 → Bool := fun i ↦ decide (i ≠ j)

private lemma sixPointFive_supp_iff (x : Fin 5 → Bool) :
    ((trueCoords x).card = 0 ∨ (trueCoords x).card = 4) ↔
      x = fiveZero ∨ ∃ j : Fin 5, x = fiveUnit j := by
  constructor
  · rintro (h0 | h4)
    · left; ext i
      have hempty : trueCoords x = ∅ := Finset.card_eq_zero.mp h0
      have hi : i ∉ trueCoords x := by simp [hempty]
      simpa [fiveZero] using hi
    · right
      have hcompl : (trueCoords x)ᶜ.card = 1 := by
        rw [Finset.card_compl, Fintype.card_fin, h4]
      rcases Finset.card_eq_one.mp hcompl with ⟨j, hj⟩
      refine ⟨j, ?_⟩; ext i
      have hiff : i ∈ trueCoords x ↔ i ≠ j := by
        rw [← Finset.notMem_compl, hj, Finset.mem_singleton]
      by_cases hij : i = j
      · subst hij; have : i ∉ trueCoords x := by simp [hiff]
        simp [fiveUnit]; simpa using this
      · have : i ∈ trueCoords x := hiff.mpr hij
        simp [fiveUnit, hij, mem_trueCoords.mp this]
  · rintro (rfl | ⟨j, rfl⟩)
    · left; change (trueCoords (fun _ : Fin 5 ↦ false)).card = 0; simp
    · right
      have htc : trueCoords (fiveUnit j) = Finset.univ.erase j := by
        ext i; simp [fiveUnit]
      rw [htc, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]

private lemma sixPointFive_sum_eq (f : (Fin 5 → Bool) → ℝ) :
    (∑ x : Fin 5 → Bool, sixPointFiveProb x * f x) =
      (1 / 6) * (f fiveZero + ∑ j : Fin 5, f (fiveUnit j)) := by
  let supp : Finset (Fin 5 → Bool) := insert fiveZero (Finset.univ.image fiveUnit)
  have hsub : supp ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · have hnot : fiveZero ∉ Finset.univ.image fiveUnit := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
      have hne : ∃ i : Fin 5, i ≠ j := by fin_cases j <;> decide
      rcases hne with ⟨i, hij⟩
      have hi := congrFun hj i; simp [fiveUnit, fiveZero, hij] at hi
    have hinj : Set.InjOn fiveUnit (Finset.univ : Finset (Fin 5)) := fun j₁ _ j₂ _ hEq ↦ by
      by_contra hne
      have h1 := congrFun hEq j₁; simp [fiveUnit, hne] at h1
    rw [Finset.sum_insert hnot, Finset.sum_image hinj]
    have hv0 : sixPointFiveProb fiveZero = 1 / 6 := by
      rw [sixPointFiveProb_def, ite_eq_left_iff.mpr fun h ↦
        False.elim (h ((sixPointFive_supp_iff _).mpr (Or.inl rfl)))]
    have hvj : ∀ j : Fin 5, sixPointFiveProb (fiveUnit j) = 1 / 6 := fun j ↦ by
      rw [sixPointFiveProb_def, ite_eq_left_iff.mpr fun h ↦
        False.elim (h ((sixPointFive_supp_iff _).mpr (Or.inr ⟨j, rfl⟩)))]
    simp_rw [hv0, hvj, ← Finset.mul_sum, ← mul_add]
  · intro x _ hx
    have hnot : ¬((trueCoords x).card = 0 ∨ (trueCoords x).card = 4) := by
      rw [sixPointFive_supp_iff]
      rintro (rfl | ⟨j, rfl⟩)
      · exact hx (Finset.mem_insert_self _ _)
      · exact hx (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    rw [sixPointFiveProb_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h), zero_mul]

/-- `sixPointFiveProb` is a valid probability distribution on `Fin 5 → Bool`. -/
theorem isProbDist_sixPointFiveProb : IsProbDist sixPointFiveProb := by
  refine ⟨fun x ↦ by rw [sixPointFiveProb_def]; split_ifs <;> positivity, ?_⟩
  have h := sixPointFive_sum_eq (fun _ ↦ (1 : ℝ))
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [h]; norm_num

private lemma marginalProb_sixPointFive_eq (S : Finset (Fin 5)) (xS : S → Bool) :
    marginalProb sixPointFiveProb S xS =
      (1 / 6) * ((if S.restrict fiveZero = xS then (1 : ℝ) else 0) +
        ∑ j : Fin 5, if S.restrict (fiveUnit j) = xS then (1 : ℝ) else 0) := by
  rw [marginalProb_def, Finset.sum_filter]
  have h := sixPointFive_sum_eq (fun x ↦ if S.restrict x = xS then (1 : ℝ) else 0)
  simpa [mul_ite] using h

private lemma restrict_fiveUnit_eq_fiveZero_iff {S : Finset (Fin 5)} (hS : S.Nonempty) (j : Fin 5) :
    S.restrict (fiveUnit j) = S.restrict fiveZero ↔ S = {j} := by
  constructor
  · intro h; ext i; simp only [Finset.mem_singleton]
    constructor
    · intro hi; have := congrFun h ⟨i, hi⟩
      simpa [Finset.restrict, fiveUnit, fiveZero] using this
    · intro hi; rw [hi]; rcases hS with ⟨i₀, hi₀⟩
      have := congrFun h ⟨i₀, hi₀⟩
      have hi0 : i₀ = j := by simpa [Finset.restrict, fiveUnit, fiveZero] using this
      exact hi0 ▸ hi₀
  · rintro rfl; ext ⟨i, hi⟩; obtain rfl := Finset.mem_singleton.mp hi
    simp [Finset.restrict, fiveUnit, fiveZero]

private lemma restrict_fiveUnit_eq_iff {S : Finset (Fin 5)} (j j' : Fin 5) :
    S.restrict (fiveUnit j') = S.restrict (fiveUnit j) ↔ (j' = j ∨ (j' ∉ S ∧ j ∉ S)) := by
  constructor
  · intro h; by_cases hj : j ∈ S
    · left; have := congrFun h ⟨j, hj⟩
      exact (by simpa [Finset.restrict, fiveUnit] using this : j = j').symm
    · by_cases hj' : j' ∈ S
      · left; have := congrFun h ⟨j', hj'⟩; simpa [Finset.restrict, fiveUnit] using this
      · exact Or.inr ⟨hj', hj⟩
  · rintro (rfl | ⟨hj', hj⟩)
    · rfl
    · ext ⟨i, hi⟩
      have h1 : i ≠ j' := fun h ↦ hj' (h ▸ hi)
      have h2 : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp [Finset.restrict, fiveUnit, h1, h2]

private lemma subsetEntropyBits_sixPointFiveProb_formula {S : Finset (Fin 5)} (hS : S.Nonempty) :
    subsetEntropyBits sixPointFiveProb S =
      if S.card = 1 then Real.log 3 / Real.log 2 - 2 / 3
      else infoConst * (((1 + (S.card : ℝ)) / 6) * Real.log (1 / 6) +
        (((5 - S.card : ℕ) : ℝ) / 6) * Real.log (((5 - S.card : ℕ) : ℝ) / 6)) := by
  have hlog2 : (Real.log 2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [subsetEntropyBits_eq_infoConst_sum_full, sixPointFive_sum_eq]
  split_ifs with h1
  · rcases Finset.card_eq_one.mp h1 with ⟨i₀, rfl⟩
    have hm0 : marginalProb sixPointFiveProb {i₀}
        (({i₀} : Finset (Fin 5)).restrict fiveZero) = 1 / 3 := by
      rw [marginalProb_sixPointFive_eq]
      have hsum : (∑ j : Fin 5, if ({i₀} : Finset (Fin 5)).restrict (fiveUnit j) =
          ({i₀} : Finset (Fin 5)).restrict fiveZero then (1 : ℝ) else 0) = 1 := by
        have hcongr : ∀ j : Fin 5,
            (if ({i₀} : Finset (Fin 5)).restrict (fiveUnit j) =
              ({i₀} : Finset (Fin 5)).restrict fiveZero then (1 : ℝ) else 0) =
            if j = i₀ then 1 else 0 := fun j ↦ by
          simp only [restrict_fiveUnit_eq_fiveZero_iff (Finset.singleton_nonempty i₀),
            Finset.singleton_inj, eq_comm]
        simp [hcongr]
      simp only [↓reduceIte, hsum]; norm_num
    have hmi : marginalProb sixPointFiveProb {i₀}
        (({i₀} : Finset (Fin 5)).restrict (fiveUnit i₀)) = 1 / 3 := by
      have heq : ({i₀} : Finset (Fin 5)).restrict (fiveUnit i₀) =
          ({i₀} : Finset (Fin 5)).restrict fiveZero :=
        (restrict_fiveUnit_eq_fiveZero_iff (Finset.singleton_nonempty i₀) i₀).mpr rfl
      rw [heq, hm0]
    have hmj : ∀ j : Fin 5, j ≠ i₀ →
        marginalProb sixPointFiveProb {i₀} (({i₀} : Finset (Fin 5)).restrict (fiveUnit j)) =
          2 / 3 := fun j hji ↦ by
      rw [marginalProb_sixPointFive_eq]
      have h0ne : ({i₀} : Finset (Fin 5)).restrict fiveZero ≠
          ({i₀} : Finset (Fin 5)).restrict (fiveUnit j) := fun h ↦ by
        have := (restrict_fiveUnit_eq_fiveZero_iff (Finset.singleton_nonempty i₀) j).mp h.symm
        exact hji (Finset.singleton_injective this.symm)
      have hsum : (∑ j' : Fin 5, if ({i₀} : Finset (Fin 5)).restrict (fiveUnit j') =
          ({i₀} : Finset (Fin 5)).restrict (fiveUnit j) then (1 : ℝ) else 0) = 4 := by
        have hcongr : ∀ j' : Fin 5,
            (if ({i₀} : Finset (Fin 5)).restrict (fiveUnit j') =
              ({i₀} : Finset (Fin 5)).restrict (fiveUnit j) then (1 : ℝ) else 0) =
            if j' ≠ i₀ then 1 else 0 := fun j' ↦ by
          simp only [restrict_fiveUnit_eq_iff, Finset.mem_singleton, hji, not_false_eq_true,
            and_true]
          by_cases h' : j' = i₀
          · simp [h', hji.symm]
          · simp [h']
        simp only [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hc : (Finset.univ.filter (fun j' : Fin 5 ↦ j' ≠ i₀)).card = 4 := by
          fin_cases i₀ <;> decide
        rw [hc]; norm_num
      simp only [h0ne, ↓reduceIte, hsum]; norm_num
    rw [hm0, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hmi]
    have hrest : (∑ j ∈ Finset.univ.erase i₀,
        Real.log (marginalProb sixPointFiveProb {i₀}
          (({i₀} : Finset (Fin 5)).restrict (fiveUnit j)))) = 4 * Real.log (2 / 3) := by
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hmj j (Finset.mem_erase.mp hj).1]]
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
        Fintype.card_fin]; norm_num
    have hlog13 : Real.log ((1 : ℝ) / 3) = -Real.log 3 := by
      rw [one_div, Real.log_inv]
    have hlog23 : Real.log ((2 : ℝ) / 3) = Real.log 2 - Real.log 3 :=
      Real.log_div (by norm_num) (by norm_num)
    rw [hrest, infoConst_def, hlog13, hlog23]
    field_simp [hlog2]; ring
  · have hm0 : marginalProb sixPointFiveProb S (S.restrict fiveZero) = 1 / 6 := by
      rw [marginalProb_sixPointFive_eq]
      have hsum : (∑ j : Fin 5, if S.restrict (fiveUnit j) = S.restrict fiveZero
          then (1 : ℝ) else 0) = 0 := Finset.sum_eq_zero fun j _ ↦
        ite_eq_right_iff.mpr fun h ↦ by
          have := (restrict_fiveUnit_eq_fiveZero_iff hS j).mp h
          subst this; exact False.elim (h1 (Finset.card_singleton j))
      simp only [↓reduceIte, hsum]; norm_num
    have hmin : ∀ j ∈ S, marginalProb sixPointFiveProb S (S.restrict (fiveUnit j)) = 1 / 6 := by
      intro j hj; rw [marginalProb_sixPointFive_eq]
      have h0ne : S.restrict fiveZero ≠ S.restrict (fiveUnit j) := fun h ↦ by
        have := (restrict_fiveUnit_eq_fiveZero_iff hS j).mp h.symm
        subst this; exact h1 (Finset.card_singleton j)
      have hsum : (∑ j' : Fin 5, if S.restrict (fiveUnit j') = S.restrict (fiveUnit j)
          then (1 : ℝ) else 0) = 1 := by
        have hcongr : ∀ j' : Fin 5,
            (if S.restrict (fiveUnit j') = S.restrict (fiveUnit j) then (1 : ℝ) else 0) =
              if j' = j then 1 else 0 := fun j' ↦ by
          simp [restrict_fiveUnit_eq_iff, hj]
        simp [hcongr]
      simp only [h0ne, ↓reduceIte, hsum]; norm_num
    have hmout : ∀ j ∉ S,
        marginalProb sixPointFiveProb S (S.restrict (fiveUnit j)) =
          ((5 - S.card : ℕ) : ℝ) / 6 := by
      intro j hj; rw [marginalProb_sixPointFive_eq]
      have h0ne : S.restrict fiveZero ≠ S.restrict (fiveUnit j) := fun h ↦ by
        have := (restrict_fiveUnit_eq_fiveZero_iff hS j).mp h.symm
        exact hj (this.symm ▸ Finset.mem_singleton_self j)
      have hsum : (∑ j' : Fin 5, if S.restrict (fiveUnit j') = S.restrict (fiveUnit j)
          then (1 : ℝ) else 0) = ((5 - S.card : ℕ) : ℝ) := by
        have hcongr : ∀ j' : Fin 5,
            (if S.restrict (fiveUnit j') = S.restrict (fiveUnit j) then (1 : ℝ) else 0) =
              if j' ∉ S then 1 else 0 := fun j' ↦ by
          simp only [restrict_fiveUnit_eq_iff]
          by_cases hj' : j' ∈ S
          · have hne : j' ≠ j := fun h ↦ hj (h ▸ hj')
            simp [hj', hne]
          · simp [hj', hj]
        simp only [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hc : (Finset.univ.filter (fun j' : Fin 5 ↦ j' ∉ S)).card = 5 - S.card := by
          have : Finset.univ.filter (fun j' : Fin 5 ↦ j' ∉ S) = Sᶜ := by ext x; simp
          rw [this, Finset.card_compl, Fintype.card_fin]
        rw [hc]
      simp only [h0ne, ↓reduceIte, hsum]; ring
    rw [hm0, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin 5 ↦ j ∈ S)]
    have hs1 : (∑ j ∈ Finset.univ.filter (fun j : Fin 5 ↦ j ∈ S),
        Real.log (marginalProb sixPointFiveProb S (S.restrict (fiveUnit j)))) =
        (S.card : ℝ) * Real.log (1 / 6) := by
      have hf : Finset.univ.filter (fun j : Fin 5 ↦ j ∈ S) = S := by ext x; simp
      rw [hf, Finset.sum_congr rfl fun j hj ↦ by rw [hmin j hj]]
      simp [nsmul_eq_mul]
    have hs2 : (∑ j ∈ Finset.univ.filter (fun j : Fin 5 ↦ j ∉ S),
        Real.log (marginalProb sixPointFiveProb S (S.restrict (fiveUnit j)))) =
        ((5 - S.card : ℕ) : ℝ) * Real.log (((5 - S.card : ℕ) : ℝ) / 6) := by
      have hf : Finset.univ.filter (fun j : Fin 5 ↦ j ∉ S) = Sᶜ := by ext x; simp
      rw [hf, Finset.sum_congr rfl fun j hj ↦ by rw [hmout j (Finset.mem_compl.mp hj)]]
      rw [Finset.sum_const, Finset.card_compl, Fintype.card_fin, nsmul_eq_mul]
    rw [hs1, hs2]; ring

/-- Subset entropy of `sixPointFiveProb` on any singleton `S` (`S.card = 1`). -/
theorem subsetEntropyBits_sixPointFiveProb_card_one {S : Finset (Fin 5)} (hS : S.card = 1) :
    subsetEntropyBits sixPointFiveProb S = Real.log 3 / Real.log 2 - 2 / 3 := by
  rw [subsetEntropyBits_sixPointFiveProb_formula (Finset.card_pos.mp (by omega))]
  simp [hS]

private lemma subsetEntropyBits_sixPointFiveProb_of_card_ge_two {S : Finset (Fin 5)}
    (hge : 2 ≤ S.card) :
    subsetEntropyBits sixPointFiveProb S =
      (-1 / Real.log 2) * (((1 + (S.card : ℝ)) / 6) * (-(Real.log 2 + Real.log 3)) +
        (((5 - S.card : ℕ) : ℝ) / 6) * Real.log (((5 - S.card : ℕ) : ℝ) / 6)) := by
  rw [subsetEntropyBits_sixPointFiveProb_formula (Finset.card_pos.mp (by omega)),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), infoConst_def]
  have h6 : Real.log ((1 : ℝ) / 6) = -(Real.log 2 + Real.log 3) := by
    rw [one_div, Real.log_inv, show (6 : ℝ) = 2 * 3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
  rw [h6]

/-- Subset entropy of `sixPointFiveProb` on any pair `S` (`S.card = 2`). -/
theorem subsetEntropyBits_sixPointFiveProb_card_two {S : Finset (Fin 5)} (hS : S.card = 2) :
    subsetEntropyBits sixPointFiveProb S = 1 + (1 / 2) * (Real.log 3 / Real.log 2) := by
  have hlog2 : (Real.log 2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [subsetEntropyBits_sixPointFiveProb_of_card_ge_two (by omega), hS]
  have h36 : Real.log (((5 - 2 : ℕ) : ℝ) / 6) = -Real.log 2 := by
    rw [show (((5 - 2 : ℕ) : ℝ) / 6) = 2⁻¹ by norm_num, Real.log_inv]
  rw [h36]; push_cast; field_simp [hlog2]; ring

/-- Subset entropy of `sixPointFiveProb` on any triple `S` (`S.card = 3`). -/
theorem subsetEntropyBits_sixPointFiveProb_card_three {S : Finset (Fin 5)} (hS : S.card = 3) :
    subsetEntropyBits sixPointFiveProb S = 2 / 3 + Real.log 3 / Real.log 2 := by
  have hlog2 : (Real.log 2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [subsetEntropyBits_sixPointFiveProb_of_card_ge_two (by omega), hS]
  have h26 : Real.log (((5 - 3 : ℕ) : ℝ) / 6) = -Real.log 3 := by
    rw [show (((5 - 3 : ℕ) : ℝ) / 6) = 3⁻¹ by norm_num, Real.log_inv]
  rw [h26]; push_cast; field_simp [hlog2]; ring

/-- Subset entropy of `sixPointFiveProb` on any 4-element subset `S` (`S.card = 4`). -/
theorem subsetEntropyBits_sixPointFiveProb_card_four {S : Finset (Fin 5)} (hS : S.card = 4) :
    subsetEntropyBits sixPointFiveProb S = 1 + Real.log 3 / Real.log 2 := by
  have hlog2 : (Real.log 2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [subsetEntropyBits_sixPointFiveProb_of_card_ge_two (by omega), hS]
  have h16 : Real.log (((5 - 4 : ℕ) : ℝ) / 6) = -(Real.log 2 + Real.log 3) := by
    rw [show (((5 - 4 : ℕ) : ℝ) / 6) = (2 * 3 : ℝ)⁻¹ by norm_num, Real.log_inv,
      Real.log_mul (by norm_num) (by norm_num)]
  rw [h16]; push_cast; field_simp [hlog2]; ring

/-- Subset entropy of `sixPointFiveProb` on the full 5-element set (`S.card = 5`). -/
theorem subsetEntropyBits_sixPointFiveProb_card_five {S : Finset (Fin 5)} (hS : S.card = 5) :
    subsetEntropyBits sixPointFiveProb S = 1 + Real.log 3 / Real.log 2 := by
  have hlog2 : (Real.log 2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [subsetEntropyBits_sixPointFiveProb_of_card_ge_two (by omega), hS]
  norm_num; field_simp [hlog2]; ring

/-- Exact closed form for the 5-way interaction information of `sixPointFiveProb`:
$$J_5(\mathrm{sixPointFiveProb}) = 6 \log_2 3 - \frac{32}{3} \approx -1.1569.$$ -/
theorem interactionInfoBits_sixPointFiveProb :
    interactionInfoBits sixPointFiveProb = 6 * (Real.log 3 / Real.log 2) - 32 / 3 := by
  rw [interactionInfoBits_def, subsetInteractionInfoBits_eq_alternating_sum, Finset.card_univ,
    Fintype.card_fin]
  have hIcc : (Finset.Icc 1 5 : Finset ℕ) = {1, 2, 3, 4, 5} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  have hc : ∀ m : ℕ, ((Finset.univ : Finset (Fin 5)).powersetCard m).card = Nat.choose 5 m :=
    fun m ↦ by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hs1 : (∑ S ∈ (Finset.univ : Finset (Fin 5)).powersetCard 1,
      subsetEntropyBits sixPointFiveProb S) = 5 * (Real.log 3 / Real.log 2 - 2 / 3) := by
    rw [Finset.sum_congr rfl fun S hS ↦
      subsetEntropyBits_sixPointFiveProb_card_one (Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_const, hc 1, nsmul_eq_mul, show Nat.choose 5 1 = 5 by decide]; push_cast; ring
  have hs2 : (∑ S ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2,
      subsetEntropyBits sixPointFiveProb S) =
        10 * (1 + (1 / 2) * (Real.log 3 / Real.log 2)) := by
    rw [Finset.sum_congr rfl fun S hS ↦
      subsetEntropyBits_sixPointFiveProb_card_two (Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_const, hc 2, nsmul_eq_mul, show Nat.choose 5 2 = 10 by decide]; push_cast; ring
  have hs3 : (∑ S ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3,
      subsetEntropyBits sixPointFiveProb S) = 10 * (2 / 3 + Real.log 3 / Real.log 2) := by
    rw [Finset.sum_congr rfl fun S hS ↦
      subsetEntropyBits_sixPointFiveProb_card_three (Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_const, hc 3, nsmul_eq_mul, show Nat.choose 5 3 = 10 by decide]; push_cast; ring
  have hs4 : (∑ S ∈ (Finset.univ : Finset (Fin 5)).powersetCard 4,
      subsetEntropyBits sixPointFiveProb S) = 5 * (1 + Real.log 3 / Real.log 2) := by
    rw [Finset.sum_congr rfl fun S hS ↦
      subsetEntropyBits_sixPointFiveProb_card_four (Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_const, hc 4, nsmul_eq_mul, show Nat.choose 5 4 = 5 by decide]; push_cast; ring
  have hs5 : (∑ S ∈ (Finset.univ : Finset (Fin 5)).powersetCard 5,
      subsetEntropyBits sixPointFiveProb S) = 1 + Real.log 3 / Real.log 2 := by
    rw [Finset.sum_congr rfl fun S hS ↦
      subsetEntropyBits_sixPointFiveProb_card_five (Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_const, hc 5, nsmul_eq_mul, show Nat.choose 5 5 = 1 by decide]; push_cast; ring
  rw [hs1, hs2, hs3, hs4, hs5]; norm_num; ring

/-- Refutation of the unrestricted lower bound $J_5 \ge -1$:
`interactionInfoBits sixPointFiveProb < -1`. -/
theorem interactionInfoBits_sixPointFiveProb_lt_neg_one :
    interactionInfoBits sixPointFiveProb < -1 := by
  rw [interactionInfoBits_sixPointFiveProb]
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : ((3 : ℝ) ^ 18) < ((2 : ℝ) ^ 29) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog; norm_num at hlog
  have hdiv : Real.log 3 / Real.log 2 < 29 / 18 := (div_lt_iff₀ hlog2).mpr (by linarith)
  linarith

/-- Refutation of the intermediate bound $J_5 \ge -\min_i H(X_i)$ on the full simplex: for every
`i : Fin 5`, `interactionInfoBits sixPointFiveProb < -subsetEntropyBits sixPointFiveProb {i}`. -/
theorem interactionInfoBits_sixPointFiveProb_lt_neg_singleton_entropy (i : Fin 5) :
    interactionInfoBits sixPointFiveProb < -subsetEntropyBits sixPointFiveProb {i} := by
  have h1 := IsProbDist.subsetEntropyBits_singleton_le_one isProbDist_sixPointFiveProb i
  have h2 := interactionInfoBits_sixPointFiveProb_lt_neg_one
  linarith

/-- Existential counterexample at `k = 5`: there exists a probability distribution
`p : (Fin 5 → Bool) → ℝ` with `interactionInfoBits p < -1`. -/
theorem exists_probDist_fin_five_interactionInfoBits_lt_neg_one :
    ∃ p : (Fin 5 → Bool) → ℝ, IsProbDist p ∧ interactionInfoBits p < -1 :=
  ⟨sixPointFiveProb, isProbDist_sixPointFiveProb, interactionInfoBits_sixPointFiveProb_lt_neg_one⟩

/-- Explicit refutation of the unrestricted full-simplex lower bound $J_5 \ge -1$ in
Theorem 3.3 (`k = 5`), witnessed by `sixPointFiveProb`. -/
theorem not_forall_isProbDist_fin_five_interactionInfoBits_ge_neg_one :
    ¬ (∀ p : (Fin 5 → Bool) → ℝ, IsProbDist p → -1 ≤ interactionInfoBits p) := by
  intro hall
  have h1 := hall sixPointFiveProb isProbDist_sixPointFiveProb
  have h2 := interactionInfoBits_sixPointFiveProb_lt_neg_one
  linarith

/-- Explicit refutation of the unrestricted full-simplex intermediate lower bound
$J_5 \ge -\min_i H(X_i)$ in Theorem 3.3 (`k = 5`), witnessed by `sixPointFiveProb`. -/
theorem not_forall_isProbDist_fin_five_interactionInfoBits_ge_neg_singleton_entropy :
    ¬ (∀ p : (Fin 5 → Bool) → ℝ, IsProbDist p →
      ∀ i : Fin 5, -subsetEntropyBits p {i} ≤ interactionInfoBits p) := by
  intro hall
  have h1 := hall sixPointFiveProb isProbDist_sixPointFiveProb 0
  have h2 := interactionInfoBits_sixPointFiveProb_lt_neg_singleton_entropy 0
  linarith

/-- Universal-over-`k` refutation of the literal unrestricted lower bound $J_k \ge -1$ in
Theorem 3.3 for all `k ≥ 2`, witnessed at `k = 5` by `sixPointFiveProb`. -/
theorem not_forall_ge_two_isProbDist_interactionInfoBits_ge_neg_one :
    ¬ (∀ (k : ℕ), 2 ≤ k → ∀ p : (Fin k → Bool) → ℝ, IsProbDist p →
      -1 ≤ interactionInfoBits p) := by
  intro hall
  exact not_forall_isProbDist_fin_five_interactionInfoBits_ge_neg_one (hall 5 (by decide))

/-- Universal-over-`k` refutation of the literal unrestricted intermediate bound
$J_k \ge -\min_i H(X_i)$ in Theorem 3.3 for all `k ≥ 2`, witnessed at `k = 5` by
`sixPointFiveProb`. -/
theorem not_forall_ge_two_isProbDist_interactionInfoBits_ge_neg_singleton_entropy :
    ¬ (∀ (k : ℕ), 2 ≤ k → ∀ p : (Fin k → Bool) → ℝ, IsProbDist p →
      ∀ i : Fin k, -subsetEntropyBits p {i} ≤ interactionInfoBits p) := by
  intro hall
  exact not_forall_isProbDist_fin_five_interactionInfoBits_ge_neg_singleton_entropy
    (hall 5 (by decide))

/-- Universal-over-`k` refutation of the literal unrestricted uniqueness claim of
Theorem 3.3 for all `k ≥ 2`, witnessed at `k = 4` by `synchronizedFourProb`. -/
theorem not_forall_ge_two_isProbDist_interactionInfoBits_eq_neg_one_imp_brunnian :
    ¬ (∀ (k : ℕ), 2 ≤ k → ∀ p : (Fin k → Bool) → ℝ, IsProbDist p →
      interactionInfoBits p = -1 →
        p = brunnianParityProb k false ∨ p = brunnianParityProb k true) := by
  intro hall
  exact not_forall_isProbDist_fin_four_interactionInfoBits_eq_neg_one_imp_brunnian
    (hall 4 (by decide))

end FiveVariableCounterexample

section SectionTwoSignRefutation

/-- Explicit refutation of the Section 2 (line 89) sign claim
$-I_4 = D(p \Vert \hat{p})$: on `brunnianParityProb 4 false`, we have
$I_4(p) = (-1)^4 = 1$ and $J_4(p) = -1$, so
$D(p \Vert \hat{p}) = -J_4(p) = 1 \ne -1 = -I_4(p)$. -/
theorem exists_probDist_fin_four_neg_mutualInfoBits_ne_klDivBits_kirkwoodApprox :
    ∃ p : (Fin 4 → Bool) → ℝ,
      IsProbDist p ∧ -mutualInfoBits p ≠ klDivBits p (kirkwoodApprox p) := by
  refine ⟨brunnianParityProb 4 false, isProbDist_brunnianParityProb (by decide) false, ?_⟩
  rw [mutualInfoBits_brunnianParityProb (by decide) false,
    klDivBits_kirkwoodApprox_eq_neg_interactionInfoBits (brunnianParityProb_nonneg 4 false),
    interactionInfoBits_brunnianParityProb (by decide) false]
  norm_num

end SectionTwoSignRefutation

end Papers.arxiv_2103_02002
