module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Alho, Simone Calogero, Astrid
   Liljenberg, "Self-gravitating static balls of power-law elastic matter", arXiv:2104.11131
   (v1), https://arxiv.org/abs/2104.11131. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11131.PowerLawDefs

import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inadmissible Types and Classification of Lamé-Type Power-Law Stored Energy Functions

Formalization of Lemma 1 (``) and Lemma 2 (``,
``) of `arXiv:2104.11131v2`. Explicit formulas for type `(2, 2, 2)`, Figure 1
degeneration limits, and realizability witnesses for all five Lamé types live in
`Papers.arxiv_2104_11131.LameExplicit`.

## Main declarations

- `two_block_blockSums_unique`: unique determination of block sums in any $m = 2$ system.
- `not_isAdmissiblePowerLaw_of_m_eq_two_of_n_le_two`, `not_isAdmissiblePowerLaw_one_two`,
  `not_isAdmissiblePowerLaw_two_one`, `not_isAdmissiblePowerLaw_two_two`,
  `not_isAdmissiblePowerLaw_inadmissible_types`: Lemma 1 (``), ruling out
  types `(1, 2)`, `(2, 1)`, and `(2, 2)`.
- `IsLameType`, `powerLawLinearSystem_add_ker`, `unique_nonzero_powerLawLinearSystem_iff_unique`:
  definition of Lamé-type power-law stored energy functions and equivalence between uniqueness
  among nonzero solutions and full linear-system uniqueness.
- `lameType_sum_le`, `lameType_classification`, `lameType_classification_perm`: Lemma 2
  (``), proving that every Lamé-type power-law stored energy function has
  exponents of type `(1, 3)`, `(2, 3)` (for $m = 2$) or `(1, 1, 2)`, `(1, 2, 2)`, `(2, 2, 2)`
  (for $m = 3$), or a permutation thereof.

## Source correspondence

- `Power_law_revision.tex` (`arXiv:2104.11131v2`):
  ``, ``, `` (lines 234–311).
-/

public section

namespace Papers.arxiv_2104_11131

open Finset

/-! ### 1. Lemma 1: Inadmissibility of Types (1, 2), (2, 1), and (2, 2) -/

/-- In any $m = 2$ power-law linear system, both outer exponents are nonzero and the two block
sums are uniquely determined by $\theta_1, \theta_2$. -/
theorem two_block_blockSums_unique (e : PowerLawExponents) (hm : e.m = 2) {ν : ℝ}
    {α : (j : Fin e.m) → Fin (e.n j) → ℝ} (hsys : PowerLawLinearSystem e ν α) :
    let j0 : Fin e.m := ⟨0, by omega⟩
    let j1 : Fin e.m := ⟨1, by omega⟩
    e.θ j0 ≠ 0 ∧ e.θ j1 ≠ 0 ∧
      (∑ i : Fin (e.n j0), α j0 i) = (e.θ j0 * (e.θ j0 - e.θ j1))⁻¹ ∧
      (∑ i : Fin (e.n j1), α j1 i) = (e.θ j1 * (e.θ j1 - e.θ j0))⁻¹ := by
  let j0 : Fin e.m := ⟨0, by omega⟩
  let j1 : Fin e.m := ⟨1, by omega⟩
  let S0 : ℝ := ∑ i : Fin (e.n j0), α j0 i
  let S1 : ℝ := ∑ i : Fin (e.n j1), α j1 i
  have hsum_j : ∀ f : Fin e.m → ℝ, (∑ j : Fin e.m, f j) = f j0 + f j1 := by
    intro f
    have hfin : (Finset.univ : Finset (Fin e.m)) = {j0, j1} := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hj : j.val = 0 ∨ j.val = 1 := by omega
      rcases hj with h0 | h1
      · left; exact Fin.ext h0
      · right; exact Fin.ext h1
    rw [hfin, Finset.sum_pair (by intro h; have := congrArg Fin.val h; norm_num at this)]
  have h1 : S0 * e.θ j0 + S1 * e.θ j1 = 0 := by
    have h := hsys.sum_theta
    simp_rw [← Finset.sum_mul] at h
    rw [hsum_j] at h
    exact h
  have h2 : S0 * e.θ j0 ^ 2 + S1 * e.θ j1 ^ 2 = 1 := by
    have h := hsys.sum_theta_sq
    simp_rw [← Finset.sum_mul] at h
    rw [hsum_j] at h
    exact h
  have hlt : e.θ j0 < e.θ j1 := e.hθ_mono (by simp [j0, j1])
  have hne : e.θ j0 - e.θ j1 ≠ 0 := sub_ne_zero.mpr hlt.ne
  have hne' : e.θ j1 - e.θ j0 ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have ht0 : e.θ j0 ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_add] at h1
    rw [h0, show (0 : ℝ) ^ 2 = 0 by norm_num, mul_zero, zero_add] at h2
    have hmul : S1 * e.θ j1 ^ 2 = (S1 * e.θ j1) * e.θ j1 := by ring
    rw [hmul, h1, zero_mul] at h2
    norm_num at h2
  have ht1 : e.θ j1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero, add_zero] at h1
    rw [h0, show (0 : ℝ) ^ 2 = 0 by norm_num, mul_zero, add_zero] at h2
    have hmul : S0 * e.θ j0 ^ 2 = (S0 * e.θ j0) * e.θ j0 := by ring
    rw [hmul, h1, zero_mul] at h2
    norm_num at h2
  have hS0 : S0 = (e.θ j0 * (e.θ j0 - e.θ j1))⁻¹ := by
    have h_elim : S0 * e.θ j0 * (e.θ j0 - e.θ j1) = 1 := by
      calc
        S0 * e.θ j0 * (e.θ j0 - e.θ j1)
          = (S0 * e.θ j0 ^ 2 + S1 * e.θ j1 ^ 2) - e.θ j1 * (S0 * e.θ j0 + S1 * e.θ j1) := by
            ring
        _ = 1 - e.θ j1 * 0 := by rw [h1, h2]
        _ = 1 := by ring
    field_simp [ht0, hne]
    linarith
  have hS1 : S1 = (e.θ j1 * (e.θ j1 - e.θ j0))⁻¹ := by
    have h_elim : S1 * e.θ j1 * (e.θ j1 - e.θ j0) = 1 := by
      calc
        S1 * e.θ j1 * (e.θ j1 - e.θ j0)
          = (S0 * e.θ j0 ^ 2 + S1 * e.θ j1 ^ 2) - e.θ j0 * (S0 * e.θ j0 + S1 * e.θ j1) := by
            ring
        _ = 1 - e.θ j0 * 0 := by rw [h1, h2]
        _ = 1 := by ring
    field_simp [ht1, hne']
    linarith
  exact ⟨ht0, ht1, hS0, hS1⟩

private lemma block_beta_sq_sum_eq_of_n_le_two (e : PowerLawExponents) (j : Fin e.m)
    (hnj : e.n j ≤ 2) {S : ℝ} {αj : Fin (e.n j) → ℝ}
    (hsum : ∑ i : Fin (e.n j), αj i = S)
    (hiso : ∑ i : Fin (e.n j), αj i * (e.θ j - e.β j i) = 0) :
    ∑ i : Fin (e.n j), αj i * e.β j i ^ 2 =
      if h1 : e.n j = 1 then S * e.θ j ^ 2
      else
        let i0 : Fin (e.n j) := ⟨0, by have := e.hn_pos j; omega⟩
        let i1 : Fin (e.n j) := ⟨1, by have := e.hn_pos j; omega⟩
        S * ((e.θ j - e.β j i1) * e.β j i0 ^ 2 + (e.β j i0 - e.θ j) * e.β j i1 ^ 2) /
          (e.β j i0 - e.β j i1) := by
  have hpos := e.hn_pos j
  by_cases h1 : e.n j = 1
  · simp only [h1, ↓reduceDIte]
    have hfin : (Finset.univ : Finset (Fin (e.n j))) = {⟨0, by omega⟩} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Fin.ext (by omega)
    rw [hfin, Finset.sum_singleton] at hsum ⊢
    rw [hsum, e.beta_eq_theta_of_n_eq_one h1]
  · simp only [h1, ↓reduceDIte]
    have hn2 : e.n j = 2 := by omega
    let i0 : Fin (e.n j) := ⟨0, by omega⟩
    let i1 : Fin (e.n j) := ⟨1, by omega⟩
    have hfin : (Finset.univ : Finset (Fin (e.n j))) = {i0, i1} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hi : i.val = 0 ∨ i.val = 1 := by omega
      rcases hi with h0 | h1'
      · left; exact Fin.ext h0
      · right; exact Fin.ext h1'
    have hpair : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; norm_num [i0, i1] at this
    rw [hfin, Finset.sum_pair hpair] at hsum hiso ⊢
    have hlt : e.β j i0 < e.β j i1 := e.hβ_mono j (by simp [i0, i1])
    have hdb : e.β j i0 - e.β j i1 ≠ 0 := sub_ne_zero.mpr hlt.ne
    have ha0 : αj i0 * (e.β j i0 - e.β j i1) = S * (e.θ j - e.β j i1) := by
      linear_combination (e.θ j - e.β j i1) * hsum - hiso
    have ha1 : αj i1 * (e.β j i0 - e.β j i1) = S * (e.β j i0 - e.θ j) := by
      linear_combination hiso - (e.θ j - e.β j i0) * hsum
    have hnum : (αj i0 * e.β j i0 ^ 2 + αj i1 * e.β j i1 ^ 2) * (e.β j i0 - e.β j i1) =
        S * ((e.θ j - e.β j i1) * e.β j i0 ^ 2 + (e.β j i0 - e.θ j) * e.β j i1 ^ 2) := by
      linear_combination e.β j i0 ^ 2 * ha0 + e.β j i1 ^ 2 * ha1
    exact eq_div_of_mul_eq hdb hnum

/-- No exponent data with $m = 2$ and $\max(n_1, n_2) \le 2$ is admissible (covers `(1, 2)`,
`(2, 1)`, and `(2, 2)` simultaneously). -/
theorem not_isAdmissiblePowerLaw_of_m_eq_two_of_n_le_two (e : PowerLawExponents) (hm : e.m = 2)
    (hn : ∀ j : Fin e.m, e.n j ≤ 2) : ¬ IsAdmissiblePowerLaw e := by
  rw [isAdmissiblePowerLaw_iff]
  rintro ⟨V, hV, hsol⟩
  obtain ⟨a, b, hab, _, haV, hbV⟩ := hV.exists_Ioo
  obtain ⟨αa, _, hsysa⟩ := hsol a haV
  obtain ⟨αb, _, hsysb⟩ := hsol b hbV
  obtain ⟨_, _, hSa0, hSa1⟩ := two_block_blockSums_unique e hm hsysa
  obtain ⟨_, _, hSb0, hSb1⟩ := two_block_blockSums_unique e hm hsysb
  let j0 : Fin e.m := ⟨0, by omega⟩
  let j1 : Fin e.m := ⟨1, by omega⟩
  have hsum_j : ∀ f : Fin e.m → ℝ, (∑ j : Fin e.m, f j) = f j0 + f j1 := by
    intro f
    have hfin : (Finset.univ : Finset (Fin e.m)) = {j0, j1} := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hj : j.val = 0 ∨ j.val = 1 := by omega
      rcases hj with h0 | h1
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext h1)
    rw [hfin, Finset.sum_pair (by intro h; have := congrArg Fin.val h; norm_num [j0, j1] at this)]
  have ha_eq : ∑ j : Fin e.m, ∑ i : Fin (e.n j), αa j i * e.β j i ^ 2 =
      ∑ j : Fin e.m, ∑ i : Fin (e.n j), αb j i * e.β j i ^ 2 := by
    rw [hsum_j, hsum_j]
    have h0a := block_beta_sq_sum_eq_of_n_le_two e j0 (hn j0) hSa0 (hsysa.iso_block j0)
    have h0b := block_beta_sq_sum_eq_of_n_le_two e j0 (hn j0) hSb0 (hsysb.iso_block j0)
    have h1a := block_beta_sq_sum_eq_of_n_le_two e j1 (hn j1) hSa1 (hsysa.iso_block j1)
    have h1b := block_beta_sq_sum_eq_of_n_le_two e j1 (hn j1) hSb1 (hsysb.iso_block j1)
    rw [h0a, h0b, h1a, h1b]
  rw [hsysa.sum_beta_sq, hsysb.sum_beta_sq] at ha_eq
  have hV' := isIntervalInPoissonRange_iff.mp hV
  have ha_mem := hV'.2.2 haV
  have hb_mem := hV'.2.2 hbV
  have ha_pos : 0 < 1 + a := by linarith [ha_mem.1]
  have hb_pos : 0 < 1 + b := by linarith [hb_mem.1]
  have hcross : 3 * (1 - a) * (1 + b) = 3 * (1 - b) * (1 + a) := by
    have := congrArg (fun x ↦ x * ((1 + a) * (1 + b))) ha_eq
    field_simp [ha_pos.ne', hb_pos.ne'] at this
    linarith
  linarith

private lemma n_le_two_of_two_blocks (e : PowerLawExponents) (hm : e.m = 2)
    (h0 : e.n ⟨0, by omega⟩ ≤ 2) (h1 : e.n ⟨1, by omega⟩ ≤ 2) (j : Fin e.m) : e.n j ≤ 2 := by
  have hj : j.val = 0 ∨ j.val = 1 := by omega
  rcases hj with hj0 | hj1
  · have : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [this]; exact h0
  · have : j = ⟨1, by omega⟩ := Fin.ext hj1; rw [this]; exact h1

/-- Lemma 1 (``): there are no power-law stored energy functions of type
`(1, 2)`. -/
theorem not_isAdmissiblePowerLaw_one_two (e : PowerLawExponents) (hm : e.m = 2)
    (hn0 : e.n ⟨0, by omega⟩ = 1) (hn1 : e.n ⟨1, by omega⟩ = 2) : ¬ IsAdmissiblePowerLaw e :=
  not_isAdmissiblePowerLaw_of_m_eq_two_of_n_le_two e hm
    (n_le_two_of_two_blocks e hm (by omega) (by omega))

/-- Lemma 1 (``): there are no power-law stored energy functions of type
`(2, 1)`. -/
theorem not_isAdmissiblePowerLaw_two_one (e : PowerLawExponents) (hm : e.m = 2)
    (hn0 : e.n ⟨0, by omega⟩ = 2) (hn1 : e.n ⟨1, by omega⟩ = 1) : ¬ IsAdmissiblePowerLaw e :=
  not_isAdmissiblePowerLaw_of_m_eq_two_of_n_le_two e hm
    (n_le_two_of_two_blocks e hm (by omega) (by omega))

/-- Lemma 1 (``): there are no power-law stored energy functions of type
`(2, 2)`. -/
theorem not_isAdmissiblePowerLaw_two_two (e : PowerLawExponents) (hm : e.m = 2)
    (hn0 : e.n ⟨0, by omega⟩ = 2) (hn1 : e.n ⟨1, by omega⟩ = 2) : ¬ IsAdmissiblePowerLaw e :=
  not_isAdmissiblePowerLaw_of_m_eq_two_of_n_le_two e hm
    (n_le_two_of_two_blocks e hm (by omega) (by omega))

/-- Unified Lemma 1 (``): types `(1, 2)`, `(2, 1)`, and `(2, 2)` are
inadmissible. -/
theorem not_isAdmissiblePowerLaw_inadmissible_types (e : PowerLawExponents) (hm : e.m = 2)
    (htype : (e.n ⟨0, by omega⟩, e.n ⟨1, by omega⟩) = (1, 2) ∨
      (e.n ⟨0, by omega⟩, e.n ⟨1, by omega⟩) = (2, 1) ∨
      (e.n ⟨0, by omega⟩, e.n ⟨1, by omega⟩) = (2, 2)) :
    ¬ IsAdmissiblePowerLaw e := by
  rcases htype with h12 | h21 | h22
  · exact not_isAdmissiblePowerLaw_one_two e hm (congrArg Prod.fst h12) (congrArg Prod.snd h12)
  · exact not_isAdmissiblePowerLaw_two_one e hm (congrArg Prod.fst h21) (congrArg Prod.snd h21)
  · exact not_isAdmissiblePowerLaw_two_two e hm (congrArg Prod.fst h22) (congrArg Prod.snd h22)

/-! ### 2. Lemma 2: Classification of Lamé-Type Power-Law Stored Energy Functions -/

/-- A power-law stored energy function is of **Lamé type** (Section 2.1) if it is admissible and
the coefficients $\alpha_{ij}$ are uniquely determined by the exponents and Poisson ratio $\nu$
through `(2.1a)`–`(2.1b)` on some non-degenerate Poisson-ratio interval $V \subseteq (-1, 1/2]$. -/
def IsLameType (e : PowerLawExponents) : Prop :=
  IsAdmissiblePowerLaw e ∧
    ∃ V : Set ℝ, IsIntervalInPoissonRange V ∧
      ∀ ν ∈ V, ∃! α : (j : Fin e.m) → Fin (e.n j) → ℝ,
        (∀ j i, α j i ≠ 0) ∧ PowerLawLinearSystem e ν α

theorem isLameType_def (e : PowerLawExponents) :
    IsLameType e =
      (IsAdmissiblePowerLaw e ∧
        ∃ V : Set ℝ, IsIntervalInPoissonRange V ∧
          ∀ ν ∈ V, ∃! α : (j : Fin e.m) → Fin (e.n j) → ℝ,
            (∀ j i, α j i ≠ 0) ∧ PowerLawLinearSystem e ν α) := by rfl

/-- Adding any scalar multiple of a kernel vector of `(2.1a)`–`(2.1b)` preserves solutions of
`PowerLawLinearSystem`. -/
theorem powerLawLinearSystem_add_ker (e : PowerLawExponents) (ν : ℝ)
    {α₀ δ : (j : Fin e.m) → Fin (e.n j) → ℝ}
    (h0 : PowerLawLinearSystem e ν α₀)
    (hδ1 : ∑ j : Fin e.m, ∑ i : Fin (e.n j), δ j i * e.θ j = 0)
    (hδ2 : ∑ j : Fin e.m, ∑ i : Fin (e.n j), δ j i * e.θ j ^ 2 = 0)
    (hδ3 : ∑ j : Fin e.m, ∑ i : Fin (e.n j), δ j i * e.β j i ^ 2 = 0)
    (hδ4 : ∀ j : Fin e.m, ∑ i : Fin (e.n j), δ j i * (e.θ j - e.β j i) = 0) (t : ℝ) :
    PowerLawLinearSystem e ν (fun j i ↦ α₀ j i + t * δ j i) where
  sum_theta := by
    have : ∀ j i, (α₀ j i + t * δ j i) * e.θ j = α₀ j i * e.θ j + t * (δ j i * e.θ j) :=
      fun j i ↦ by ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h0.sum_theta, hδ1, mul_zero, add_zero]
  sum_theta_sq := by
    have : ∀ j i, (α₀ j i + t * δ j i) * e.θ j ^ 2 =
        α₀ j i * e.θ j ^ 2 + t * (δ j i * e.θ j ^ 2) := fun j i ↦ by ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h0.sum_theta_sq, hδ2, mul_zero, add_zero]
  sum_beta_sq := by
    have : ∀ j i, (α₀ j i + t * δ j i) * e.β j i ^ 2 =
        α₀ j i * e.β j i ^ 2 + t * (δ j i * e.β j i ^ 2) := fun j i ↦ by ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h0.sum_beta_sq, hδ3, mul_zero, add_zero]
  iso_block j := by
    have : ∀ i, (α₀ j i + t * δ j i) * (e.θ j - e.β j i) =
        α₀ j i * (e.θ j - e.β j i) + t * (δ j i * (e.θ j - e.β j i)) := fun i ↦ by ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h0.iso_block j, hδ4 j, mul_zero, add_zero]

/-- Whenever `(2.1a)`–`(2.1b)` has a nonzero solution at $\nu$, uniqueness among nonzero
solutions is equivalent to uniqueness among all real solutions. -/
theorem unique_nonzero_powerLawLinearSystem_iff_unique (e : PowerLawExponents) (ν : ℝ)
    {α₀ : (j : Fin e.m) → Fin (e.n j) → ℝ}
    (hα₀_nz : ∀ j i, α₀ j i ≠ 0) (hα₀ : PowerLawLinearSystem e ν α₀) :
    (∃! α, (∀ j i, α j i ≠ 0) ∧ PowerLawLinearSystem e ν α) ↔
      (∃! α, PowerLawLinearSystem e ν α) := by
  constructor
  · rintro ⟨α, ⟨hα_nz, hα⟩, huniq⟩
    refine ⟨α, hα, fun α' hα' ↦ ?_⟩
    by_contra hne
    let δ : (j : Fin e.m) → Fin (e.n j) → ℝ := fun j i ↦ α' j i - α j i
    have hδ_ne : δ ≠ 0 := by
      intro h; apply hne; ext j i; exact sub_eq_zero.mp (congrFun (congrFun h j) i)
    have hδ1 : ∑ j : Fin e.m, ∑ i : Fin (e.n j), δ j i * e.θ j = 0 := by
      have : ∀ j i, δ j i * e.θ j = α' j i * e.θ j - α j i * e.θ j := fun j i ↦ by ring
      simp_rw [this, Finset.sum_sub_distrib, hα'.sum_theta, hα.sum_theta, sub_self]
    have hδ2 : ∑ j : Fin e.m, ∑ i : Fin (e.n j), δ j i * e.θ j ^ 2 = 0 := by
      have : ∀ j i, δ j i * e.θ j ^ 2 = α' j i * e.θ j ^ 2 - α j i * e.θ j ^ 2 := fun j i ↦ by ring
      simp_rw [this, Finset.sum_sub_distrib, hα'.sum_theta_sq, hα.sum_theta_sq, sub_self]
    have hδ3 : ∑ j : Fin e.m, ∑ i : Fin (e.n j), δ j i * e.β j i ^ 2 = 0 := by
      have : ∀ j i, δ j i * e.β j i ^ 2 = α' j i * e.β j i ^ 2 - α j i * e.β j i ^ 2 :=
        fun j i ↦ by ring
      simp_rw [this, Finset.sum_sub_distrib, hα'.sum_beta_sq, hα.sum_beta_sq, sub_self]
    have hδ4 : ∀ j : Fin e.m, ∑ i : Fin (e.n j), δ j i * (e.θ j - e.β j i) = 0 := by
      intro j
      have : ∀ i, δ j i * (e.θ j - e.β j i) =
          α' j i * (e.θ j - e.β j i) - α j i * (e.θ j - e.β j i) := fun i ↦ by ring
      simp_rw [this, Finset.sum_sub_distrib, hα'.iso_block j, hα.iso_block j, sub_self]
    obtain ⟨t, ht0, ht_nz⟩ : ∃ t : ℝ, t ≠ 0 ∧ ∀ j i, α j i + t * δ j i ≠ 0 := by
      let S : Finset (Σ j : Fin e.m, Fin (e.n j)) := Finset.univ
      have hpos : ∀ p : (Σ j : Fin e.m, Fin (e.n j)),
          ∃ r > (0 : ℝ), ∀ t : ℝ, 0 < t → t < r → α p.1 p.2 + t * δ p.1 p.2 ≠ 0 := by
        intro p
        by_cases hp : δ p.1 p.2 = 0
        · exact ⟨1, one_pos, fun t _ _ ↦ by simp [hp, hα_nz p.1 p.2]⟩
        · refine ⟨|α p.1 p.2| / (2 * |δ p.1 p.2|), div_pos (abs_pos.mpr (hα_nz p.1 p.2))
              (mul_pos two_pos (abs_pos.mpr hp)), fun t ht_pos ht_lt ↦ ?_⟩
          have hmul : |t * δ p.1 p.2| < |α p.1 p.2| := by
            rw [abs_mul, abs_of_pos ht_pos]
            have := (lt_div_iff₀ (mul_pos two_pos (abs_pos.mpr hp))).mp ht_lt
            linarith [abs_pos.mpr (hα_nz p.1 p.2)]
          intro heq
          have : α p.1 p.2 = -(t * δ p.1 p.2) := by linarith
          rw [this, abs_neg] at hmul
          exact lt_irrefl _ hmul
      choose rad hrad_pos hrad_spec using hpos
      let hne_im : (S.image rad).Nonempty := Finset.image_nonempty.mpr
        ⟨⟨⟨0, by have := e.hm; omega⟩, ⟨0, e.hn_pos _⟩⟩, Finset.mem_univ _⟩
      let t₀ : ℝ := (S.image rad).min' hne_im / 2
      have hmin_pos : 0 < (S.image rad).min' hne_im := by
        obtain ⟨p, _, hpeq⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne_im)
        rw [← hpeq]; exact hrad_pos p
      have ht₀_pos : 0 < t₀ := half_pos hmin_pos
      refine ⟨t₀, ht₀_pos.ne', fun j i ↦ hrad_spec ⟨j, i⟩ t₀ ht₀_pos ?_⟩
      have hle : (S.image rad).min' hne_im ≤ rad ⟨j, i⟩ :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem rad (Finset.mem_univ _))
      exact lt_of_lt_of_le (half_lt_self hmin_pos) hle
    have hsol_t := powerLawLinearSystem_add_ker e ν hα hδ1 hδ2 hδ3 hδ4 t
    have heq_t := huniq (fun j i ↦ α j i + t * δ j i) ⟨ht_nz, hsol_t⟩
    apply hδ_ne
    ext j i
    have hji := congrFun (congrFun heq_t j) i
    have hmul : t * δ j i = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left ht0
  · rintro ⟨α, hα, huniq⟩
    refine ⟨α₀, ⟨hα₀_nz, hα₀⟩, fun α' ⟨_, hα'⟩ ↦ ?_⟩
    exact (huniq α' hα').trans (huniq α₀ hα₀).symm

/-- Linear map representing the `(2.1a)`–`(2.1b)` system with redundant singleton block rows
omitted. -/
private noncomputable def lameLinearMap (e : PowerLawExponents) :
    ((j : Fin e.m) → Fin (e.n j) → ℝ) →ₗ[ℝ]
      (Fin 3 → ℝ) × ({j : Fin e.m // e.n j ≠ 1} → ℝ) where
  toFun α :=
    (fun k ↦ match k with
      | 0 => ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * e.θ j
      | 1 => ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * e.θ j ^ 2
      | 2 => ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * e.β j i ^ 2,
     fun j ↦ ∑ i : Fin (e.n j.1), α j.1 i * (e.θ j.1 - e.β j.1 i))
  map_add' α₁ α₂ := by
    ext k
    · fin_cases k <;> simp [add_mul, Finset.sum_add_distrib]
    · simp [add_mul, Finset.sum_add_distrib]
  map_smul' c α := by
    ext k
    · fin_cases k <;> simp [smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    · simp [smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Rank-nullity dimension bound for Lamé types: letting $k = \#\{j : n_j = 1\}$,
$\sum_{j=1}^m n_j \le m + 3 - k$. -/
theorem lameType_sum_le (e : PowerLawExponents) (hL : IsLameType e) :
    ∑ j : Fin e.m, e.n j ≤
      e.m + 3 - (Finset.univ.filter (fun j : Fin e.m ↦ e.n j = 1)).card := by
  obtain ⟨_, V, hV, huniq⟩ := hL
  obtain ⟨a, _, _, _, haV, _⟩ := hV.exists_Ioo
  obtain ⟨α₀, ⟨hα₀_nz, hα₀⟩, _⟩ := huniq a haV
  have huniq_all : ∃! α, PowerLawLinearSystem e a α :=
    (unique_nonzero_powerLawLinearSystem_iff_unique e a hα₀_nz hα₀).mp (huniq a haV)
  have hinj : Function.Injective (lameLinearMap e) := by
    intro α₁ α₂ heq
    have hdiff : lameLinearMap e (α₁ - α₂) = 0 := by
      rw [map_sub, heq, sub_self]
    let δ := α₁ - α₂
    have hδ1 : ∑ j : Fin e.m, ∑ i : Fin (e.n j), δ j i * e.θ j = 0 :=
      congrFun (congrArg Prod.fst hdiff) 0
    have hδ2 : ∑ j : Fin e.m, ∑ i : Fin (e.n j), δ j i * e.θ j ^ 2 = 0 :=
      congrFun (congrArg Prod.fst hdiff) 1
    have hδ3 : ∑ j : Fin e.m, ∑ i : Fin (e.n j), δ j i * e.β j i ^ 2 = 0 :=
      congrFun (congrArg Prod.fst hdiff) 2
    have hδ4 : ∀ j : Fin e.m, ∑ i : Fin (e.n j), δ j i * (e.θ j - e.β j i) = 0 := by
      intro j
      by_cases h1 : e.n j = 1
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [e.beta_eq_theta_of_n_eq_one h1 i, sub_self, mul_zero]
      · exact congrFun (congrArg Prod.snd hdiff) ⟨j, h1⟩
    have hsol1 := powerLawLinearSystem_add_ker e a hα₀ hδ1 hδ2 hδ3 hδ4 1
    obtain ⟨α, _, hu⟩ := huniq_all
    have heq1 := (hu _ hsol1).trans (hu _ hα₀).symm
    ext j i
    have hji := congrFun (congrFun heq1 j) i
    change α₀ j i + 1 * (α₁ j i - α₂ j i) = α₀ j i at hji
    linarith
  have hrank := LinearMap.finrank_le_finrank_of_injective hinj
  have hdom : Module.finrank ℝ ((j : Fin e.m) → Fin (e.n j) → ℝ) = ∑ j : Fin e.m, e.n j := by
    rw [Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Module.finrank_pi_fintype]
    simp
  have hcod : Module.finrank ℝ ((Fin 3 → ℝ) × ({j : Fin e.m // e.n j ≠ 1} → ℝ)) =
      3 + (Finset.univ.filter (fun j : Fin e.m ↦ e.n j ≠ 1)).card := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp [Fintype.card_subtype]
  rw [hdom, hcod] at hrank
  have hpart : (Finset.univ.filter (fun j : Fin e.m ↦ e.n j = 1)).card +
      (Finset.univ.filter (fun j : Fin e.m ↦ e.n j ≠ 1)).card = e.m := by
    have hsum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin e.m))
      (fun j ↦ e.n j = 1) (fun _ ↦ (1 : ℕ))
    simpa using hsum
  omega

/-- Lemma 2 (``): the only possible Lamé-type power-law stored energy functions
have $m = 2$ with `(n 0, n 1) ∈ {(1, 3), (3, 1), (2, 3), (3, 2)}` or $m = 3$ with
`(n 0, n 1, n 2) ∈ {(1, 1, 2), (1, 2, 1), (2, 1, 1), (1, 2, 2), (2, 1, 2), (2, 2, 1),`
`  (2, 2, 2)}`. -/
theorem lameType_classification (e : PowerLawExponents) (hL : IsLameType e) :
    (e.m = 2 ∧ ∃ hm : e.m = 2,
      (e.n ⟨0, by omega⟩, e.n ⟨1, by omega⟩) = (1, 3) ∨
      (e.n ⟨0, by omega⟩, e.n ⟨1, by omega⟩) = (3, 1) ∨
      (e.n ⟨0, by omega⟩, e.n ⟨1, by omega⟩) = (2, 3) ∨
      (e.n ⟨0, by omega⟩, e.n ⟨1, by omega⟩) = (3, 2)) ∨
    (e.m = 3 ∧ ∃ hm : e.m = 3,
      (e.n ⟨0, by omega⟩, e.n ⟨1, by omega⟩, e.n ⟨2, by omega⟩) = (1, 1, 2) ∨
      (e.n ⟨0, by omega⟩, e.n ⟨1, by omega⟩, e.n ⟨2, by omega⟩) = (1, 2, 1) ∨
      (e.n ⟨0, by omega⟩, e.n ⟨1, by omega⟩, e.n ⟨2, by omega⟩) = (2, 1, 1) ∨
      (e.n ⟨0, by omega⟩, e.n ⟨1, by omega⟩, e.n ⟨2, by omega⟩) = (1, 2, 2) ∨
      (e.n ⟨0, by omega⟩, e.n ⟨1, by omega⟩, e.n ⟨2, by omega⟩) = (2, 1, 2) ∨
      (e.n ⟨0, by omega⟩, e.n ⟨1, by omega⟩, e.n ⟨2, by omega⟩) = (2, 2, 1) ∨
      (e.n ⟨0, by omega⟩, e.n ⟨1, by omega⟩, e.n ⟨2, by omega⟩) = (2, 2, 2)) := by
  have hbound := lameType_sum_le e hL
  let s1 := Finset.univ.filter (fun j : Fin e.m ↦ e.n j = 1)
  let s2 := Finset.univ.filter (fun j : Fin e.m ↦ e.n j ≠ 1)
  change ∑ j : Fin e.m, e.n j ≤ e.m + 3 - s1.card at hbound
  have hsplit_sum : ∑ j : Fin e.m, e.n j = ∑ j ∈ s1, e.n j + ∑ j ∈ s2, e.n j :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ e.n j = 1) e.n).symm
  have hs1_eq : ∑ j ∈ s1, e.n j = s1.card := by
    calc ∑ j ∈ s1, e.n j = ∑ _j ∈ s1, 1 :=
          Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2
      _ = s1.card := by simp
  have hs2_ge : 2 * s2.card ≤ ∑ j ∈ s2, e.n j := by
    calc 2 * s2.card = ∑ _j ∈ s2, 2 := by simp [mul_comm]
      _ ≤ ∑ j ∈ s2, e.n j := Finset.sum_le_sum fun j hj ↦ by
          have hpos := e.hn_pos j
          have hne := (Finset.mem_filter.mp hj).2
          omega
  have hpart : s1.card + s2.card = e.m := by
    have hsum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin e.m))
      (fun j ↦ e.n j = 1) (fun _ ↦ (1 : ℕ))
    simpa [s1, s2] using hsum
  have hs1_le_m : s1.card ≤ e.m := by omega
  have hm_le : e.m ≤ 3 := by omega
  have hm_cases : e.m = 2 ∨ e.m = 3 := by have := e.hm; omega
  rcases hm_cases with hm2 | hm3
  · left
    refine ⟨hm2, hm2, ?_⟩
    let j0 : Fin e.m := ⟨0, by omega⟩
    let j1 : Fin e.m := ⟨1, by omega⟩
    have hfin : (Finset.univ : Finset (Fin e.m)) = {j0, j1} := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have : j.val = 0 ∨ j.val = 1 := by omega
      rcases this with h0 | h1
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext h1)
    have hpair : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; norm_num [j0, j1] at this
    have hsum2 : ∑ j : Fin e.m, e.n j = e.n j0 + e.n j1 := by rw [hfin, Finset.sum_pair hpair]
    have h0_pos := e.hn_pos j0
    have h1_pos := e.hn_pos j1
    have hgt' : 1 < e.n j0 ∨ 1 < e.n j1 := by
      obtain ⟨j, hj⟩ := e.h_gt_one
      have : j = j0 ∨ j = j1 := by
        have := Finset.mem_univ j; rw [hfin] at this; simpa using this
      rcases this with rfl | rfl <;> tauto
    have hnot12 : ¬((e.n j0, e.n j1) = (1, 2) ∨ (e.n j0, e.n j1) = (2, 1) ∨
        (e.n j0, e.n j1) = (2, 2)) :=
      fun h ↦ not_isAdmissiblePowerLaw_inadmissible_types e hm2 h hL.1
    simp only [Prod.ext_iff, not_or, not_and] at hnot12
    by_cases hj0 : e.n j0 = 1
    · have hj1_s2 : j1 ∈ s2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hs1_ge : 1 ≤ s1.card :=
        Finset.card_pos.mpr ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩⟩
      have hs2_ge' : 1 ≤ s2.card := Finset.card_pos.mpr ⟨j1, hj1_s2⟩
      dsimp only [j0, j1] at *
      simp only [Prod.ext_iff] at *
      omega
    · by_cases hj1 : e.n j1 = 1
      · have hj0_s2 : j0 ∈ s2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩
        have hs1_ge : 1 ≤ s1.card :=
          Finset.card_pos.mpr ⟨j1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1⟩⟩
        have hs2_ge' : 1 ≤ s2.card := Finset.card_pos.mpr ⟨j0, hj0_s2⟩
        dsimp only [j0, j1] at *
        simp only [Prod.ext_iff] at *
        omega
      · have hsub2 : ({j0, j1} : Finset (Fin e.m)) ⊆ s2 := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;>
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
        have hs2_ge2 : 2 ≤ s2.card := by
          simpa [Finset.card_pair hpair] using Finset.card_le_card hsub2
        dsimp only [j0, j1] at *
        simp only [Prod.ext_iff] at *
        omega
  · right
    refine ⟨hm3, hm3, ?_⟩
    let j0 : Fin e.m := ⟨0, by omega⟩
    let j1 : Fin e.m := ⟨1, by omega⟩
    let j2 : Fin e.m := ⟨2, by omega⟩
    have hfin : (Finset.univ : Finset (Fin e.m)) = {j0, j1, j2} := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
      rcases this with h0 | h1 | h2
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Or.inl (Fin.ext h1))
      · exact Or.inr (Or.inr (Fin.ext h2))
    have h01 : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; norm_num [j0, j1] at this
    have h02 : j0 ≠ j2 := by intro h; have := congrArg Fin.val h; norm_num [j0, j2] at this
    have h12 : j1 ≠ j2 := by intro h; have := congrArg Fin.val h; norm_num [j1, j2] at this
    have h0_not : j0 ∉ ({j1, j2} : Finset (Fin e.m)) := by simp [h01, h02]
    have hsum3 : ∑ j : Fin e.m, e.n j = e.n j0 + e.n j1 + e.n j2 := by
      rw [hfin, Finset.sum_insert h0_not, Finset.sum_pair h12]; ring
    have hgt' : 1 < e.n j0 ∨ 1 < e.n j1 ∨ 1 < e.n j2 := by
      obtain ⟨j, hj⟩ := e.h_gt_one
      have : j = j0 ∨ j = j1 ∨ j = j2 := by
        have := Finset.mem_univ j; rw [hfin] at this; simpa using this
      rcases this with rfl | rfl | rfl <;> tauto
    have hle : ∑ j ∈ s2, e.n j ≤ 2 * s2.card := by omega
    have hs2_eq_zero : ∑ j ∈ s2, (e.n j - 2) = 0 := by
      have hall2 : ∀ j ∈ s2, e.n j = 2 := by
        intro j hj
        by_contra hne2
        have hpos := e.hn_pos j
        have hne1 := (Finset.mem_filter.mp hj).2
        have h3 : 3 ≤ e.n j := by omega
        have hlt : (∑ _k ∈ s2, 2) < ∑ k ∈ s2, e.n k := by
          refine Finset.sum_lt_sum (fun k hk ↦ ?_) ⟨j, hj, by omega⟩
          have hk_pos := e.hn_pos k
          have hk_ne1 := (Finset.mem_filter.mp hk).2
          omega
        have : ∑ _k ∈ s2, 2 = 2 * s2.card := by simp [mul_comm]
        omega
      refine Finset.sum_eq_zero fun j hj ↦ by rw [hall2 j hj]; norm_num
    have hall_le2 : e.n j0 ≤ 2 ∧ e.n j1 ≤ 2 ∧ e.n j2 ≤ 2 := by
      refine ⟨?_, ?_, ?_⟩ <;> by_contra hgt2
      · have hj0 : j0 ∈ s2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hle' := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (e.n j - 2)) hj0
        omega
      · have hj1 : j1 ∈ s2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hle' := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (e.n j - 2)) hj1
        omega
      · have hj2 : j2 ∈ s2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hle' := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (e.n j - 2)) hj2
        omega
    have h0_pos := e.hn_pos j0
    have h1_pos := e.hn_pos j1
    have h2_pos := e.hn_pos j2
    dsimp only [j0, j1, j2] at *
    simp only [Prod.ext_iff]
    omega

/-- Permutation formulation of Lemma 2 (``, `(2.9)`). -/
theorem lameType_classification_perm (e : PowerLawExponents) (hL : IsLameType e) :
    (e.m = 2 ∧ (List.Perm (List.ofFn e.n) [1, 3] ∨ List.Perm (List.ofFn e.n) [2, 3])) ∨
    (e.m = 3 ∧ (List.Perm (List.ofFn e.n) [1, 1, 2] ∨
      List.Perm (List.ofFn e.n) [1, 2, 2] ∨
      List.Perm (List.ofFn e.n) [2, 2, 2])) := by
  rcases lameType_classification e hL with ⟨hm2, _, hcases⟩ | ⟨hm3, _, hcases⟩
  · left
    refine ⟨hm2, ?_⟩
    have hlist : List.ofFn e.n = [e.n ⟨0, by omega⟩, e.n ⟨1, by omega⟩] := by
      refine List.ext_getElem (by simp [hm2]) fun i hi _ ↦ ?_
      match i with
      | 0 => simp
      | 1 => simp
    rw [hlist]
    rcases hcases with h | h | h | h
    · left; simp only [Prod.ext_iff] at h; rw [h.1, h.2]
    · left; simp only [Prod.ext_iff] at h; rw [h.1, h.2]; exact List.Perm.swap 1 3 []
    · right; simp only [Prod.ext_iff] at h; rw [h.1, h.2]
    · right; simp only [Prod.ext_iff] at h; rw [h.1, h.2]; exact List.Perm.swap 2 3 []
  · right
    refine ⟨hm3, ?_⟩
    have hlist : List.ofFn e.n =
        [e.n ⟨0, by omega⟩, e.n ⟨1, by omega⟩, e.n ⟨2, by omega⟩] := by
      refine List.ext_getElem (by simp [hm3]) fun i hi _ ↦ ?_
      match i with
      | 0 => simp
      | 1 => simp
      | 2 => simp
    rw [hlist]
    rcases hcases with h | h | h | h | h | h | h
    · left; simp only [Prod.ext_iff] at h; rcases h with ⟨h0, h1, h2⟩; rw [h0, h1, h2]
    · left; simp only [Prod.ext_iff] at h; rcases h with ⟨h0, h1, h2⟩
      rw [h0, h1, h2]; exact List.Perm.cons 1 (List.Perm.swap 1 2 [])
    · left; simp only [Prod.ext_iff] at h; rcases h with ⟨h0, h1, h2⟩
      rw [h0, h1, h2]
      exact (List.Perm.swap 1 2 [1]).trans (List.Perm.cons 1 (List.Perm.swap 1 2 []))
    · right; left; simp only [Prod.ext_iff] at h; rcases h with ⟨h0, h1, h2⟩; rw [h0, h1, h2]
    · right; left; simp only [Prod.ext_iff] at h; rcases h with ⟨h0, h1, h2⟩
      rw [h0, h1, h2]; exact List.Perm.swap 1 2 [2]
    · right; left; simp only [Prod.ext_iff] at h; rcases h with ⟨h0, h1, h2⟩
      rw [h0, h1, h2]
      exact (List.Perm.cons 2 (List.Perm.swap 1 2 [])).trans (List.Perm.swap 1 2 [2])
    · right; right; simp only [Prod.ext_iff] at h; rcases h with ⟨h0, h1, h2⟩
      rw [h0, h1, h2]

end Papers.arxiv_2104_11131
