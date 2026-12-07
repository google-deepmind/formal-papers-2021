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

public import Papers.arxiv_2104_11131.AffineSelfSimilar

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine Polytropic Power-Law Family `(2.18)` and `C(θ)` Display Analysis

Formalization of the affine polytropic power-law family `(2.18)` (``) in
`arXiv:2104.11131v2`, including admissibility for types `(3, 1)` ($\theta < -1$) and `(1, 3)`
($\theta > -1, \theta \ne 0$), exact general-$\beta$ formulas for `affineC`, closed forms at
$\beta = -1$ and $\beta = 2$, $\beta$-dependence, and erratum disproofs for `(2.15)` and the
unnumbered `C(θ)` display after `(2.18)` (line 457).

## Main declarations

- `polyBetaTriple`, `polyAlphaTriple`, `polyActiveIdx`, `polytropicExponents31`,
  `polytropicAlpha31`, `polytropicExponents13`, `polytropicAlpha13`.
- `polytropic31_activeOuter`, `polytropic13_activeOuter`, `polytropic31_powerLawLinearSystem`,
  `polytropic13_powerLawLinearSystem`, `polytropic31_isAdmissiblePowerLaw`,
  `polytropic13_isAdmissiblePowerLaw`.
- `polytropic31_affineC_eq`, `polytropic13_affineC_eq`, `polytropic31_affineC_neg_one`,
  `polytropic13_affineC_neg_one`, `polytropic13_affineC_neg_one_pos_iff`,
  `polytropic13_affineC_two`, `polytropic13_affineC_depends_on_beta`.
- `polytropic_paper_eq214_erratum`, `polytropic_paper_eq217_counterexample`.

## Source correspondence

- `Power_law_revision.tex` (`arXiv:2104.11131v2`):
  ``, eq. `(2.18)` and the unnumbered `C(θ)` display after `(2.18)` (line 457).
-/

public section

namespace Papers.arxiv_2104_11131

open Real Finset

private lemma sum_fin_one {β : Type*} [AddCommMonoid β] {m : ℕ} (hm : m = 1) (f : Fin m → β) :
    ∑ j : Fin m, f j = f ⟨0, hm ▸ by decide⟩ := by
  rw [← Equiv.sum_comp (finCongr hm).symm, Fin.sum_univ_one]; rfl

private lemma sum_fin_two {β : Type*} [AddCommMonoid β] {m : ℕ} (hm : m = 2) (f : Fin m → β) :
    ∑ j : Fin m, f j = f ⟨0, hm ▸ by decide⟩ + f ⟨1, hm ▸ by decide⟩ := by
  rw [← Equiv.sum_comp (finCongr hm).symm, Fin.sum_univ_two]; rfl

/-! ### 3. Affine Polytropic Model `(2.18)` (``) and `C(θ)` Display Analysis -/

/-- Sorted inner exponents $\{\beta - 1, -1, 0\}$ for the $\eta^\theta$-block of `(2.18)`. -/
@[expose] noncomputable def polyBetaTriple (β : ℝ) : Fin 3 → ℝ :=
  if β < 0 then ![β - 1, -1, 0] else if β < 1 then ![-1, β - 1, 0] else ![-1, 0, β - 1]

/-- Matching coefficients of the $\eta^\theta$-block of `(2.18)` ordered with `polyBetaTriple`. -/
@[expose] noncomputable def polyAlphaTriple (θ β ν : ℝ) : Fin 3 → ℝ :=
  let c1 := 3 * (1 - ν) / (β * (β - 1) * (1 + ν))
  let c2 := 3 * (1 - ν) / (β * (1 + ν)) - 1 / (1 + θ)
  let c3 := 1 / θ - 3 * (1 - ν) / ((β - 1) * (1 + ν))
  if β < 0 then ![c1, c2, c3] else if β < 1 then ![c2, c1, c3] else ![c2, c3, c1]

/-- Unique active inner index (where $\beta_i = \beta - 1 \notin \{-1, 0\}$) in `polyBetaTriple`. -/
@[expose] noncomputable def polyActiveIdx (β : ℝ) : Fin 3 :=
  if β < 0 then ⟨0, by decide⟩ else if β < 1 then ⟨1, by decide⟩ else ⟨2, by decide⟩

private lemma polyBetaTriple_strictMono {β : ℝ} (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) :
    StrictMono (polyBetaTriple β) := by
  intro a b hab; simp only [polyBetaTriple]
  split_ifs with h1 h2
  · fin_cases a <;> fin_cases b <;> simp_all; all_goals linarith
  · have h0 : 0 < β := lt_of_le_of_ne (not_lt.mp h1) hβ0.symm
    fin_cases a <;> fin_cases b <;> simp_all
  · have hgt : 1 < β := lt_of_le_of_ne (not_lt.mp h2) hβ1.symm
    fin_cases a <;> fin_cases b <;> simp_all; linarith

private lemma polyBetaTriple_activeIdx (β : ℝ) : polyBetaTriple β (polyActiveIdx β) = β - 1 := by
  simp only [polyBetaTriple, polyActiveIdx]; split_ifs <;> rfl

private lemma polyAlphaTriple_activeIdx (θ β ν : ℝ) :
    polyAlphaTriple θ β ν (polyActiveIdx β) = 3 * (1 - ν) / (β * (β - 1) * (1 + ν)) := by
  simp only [polyAlphaTriple, polyActiveIdx]; split_ifs <;> rfl

private lemma polyBetaTriple_filter_active {β : ℝ} (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) :
    Finset.univ.filter (fun i : Fin 3 ↦ polyBetaTriple β i ≠ -1 ∧ polyBetaTriple β i ≠ 0) =
      {polyActiveIdx β} := by
  ext i; simp only [Finset.mem_singleton, polyBetaTriple, polyActiveIdx]
  split_ifs <;> (fin_cases i <;>
    simp [sub_ne_zero.mpr hβ1, show β - 1 ≠ -1 from fun h ↦ hβ0 (by linarith)])

private lemma sum_polyTriple (θ β ν : ℝ) (f : ℝ → ℝ → ℝ) :
    ∑ i : Fin 3, f (polyAlphaTriple θ β ν i) (polyBetaTriple β i) =
      f (3 * (1 - ν) / (β * (β - 1) * (1 + ν))) (β - 1) +
        f (3 * (1 - ν) / (β * (1 + ν)) - 1 / (1 + θ)) (-1) +
        f (1 / θ - 3 * (1 - ν) / ((β - 1) * (1 + ν))) 0 := by
  rw [Fin.sum_univ_three]; simp only [polyAlphaTriple, polyBetaTriple]
  split_ifs <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] <;> ring

private lemma polyTriple_admissible_interval {θ β : ℝ} (hθ0 : θ ≠ 0) (hθm1 : θ ≠ -1)
    (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) :
    ∃ V : Set ℝ, IsIntervalInPoissonRange V ∧
      ∀ ν ∈ V, 1 + ν ≠ 0 ∧ 1 / (1 + θ) ≠ 0 ∧ ∀ i : Fin 3, polyAlphaTriple θ β ν i ≠ 0 := by
  set t2 : ℝ := β / (1 + θ); set t3 : ℝ := (β - 1) / θ
  set r2 : ℝ := (3 - t2) / (t2 + 3); set r3 : ℝ := (3 - t3) / (t3 + 3)
  have h1θ : 1 + θ ≠ 0 := fun h ↦ hθm1 (by linarith)
  have hchoose : ∃ a b : ℝ, a < b ∧ -1 ≤ a ∧ b ≤ 1 / 2 ∧
      r2 ∉ Set.Ioo a b ∧ r3 ∉ Set.Ioo a b := by
    by_cases hA : r2 ∉ Set.Ioo (-1 : ℝ) (-1 / 2) ∧ r3 ∉ Set.Ioo (-1 : ℝ) (-1 / 2)
    · exact ⟨-1, -1 / 2, by norm_num, le_rfl, by norm_num, hA.1, hA.2⟩
    · by_cases hB : r2 ∉ Set.Ioo (-1 / 2 : ℝ) 0 ∧ r3 ∉ Set.Ioo (-1 / 2 : ℝ) 0
      · exact ⟨-1 / 2, 0, by norm_num, by norm_num, by norm_num, hB.1, hB.2⟩
      · have hA' : r2 ∈ Set.Ioo (-1 : ℝ) (-1 / 2) ∨ r3 ∈ Set.Ioo (-1 : ℝ) (-1 / 2) := by tauto
        have hB' : r2 ∈ Set.Ioo (-1 / 2 : ℝ) 0 ∨ r3 ∈ Set.Ioo (-1 / 2 : ℝ) 0 := by tauto
        refine ⟨0, 1 / 2, by norm_num, by norm_num, le_rfl, ?_, ?_⟩ <;>
          (intro hr; rcases hA' with h2 | h3 <;> rcases hB' with h2' | h3' <;>
            simp only [Set.mem_Ioo] at * <;> linarith)
  obtain ⟨a, b, hab, ha, hb, hr2, hr3⟩ := hchoose
  refine ⟨Set.Ioo a b, isIntervalInPoissonRange_Ioo hab ha hb, fun ν hν ↦ ?_⟩
  have h1ν : 1 + ν ≠ 0 := by linarith [hν.1]
  have h1mν : 1 - ν ≠ 0 := by linarith [hν.2]
  have hc1 : 3 * (1 - ν) / (β * (β - 1) * (1 + ν)) ≠ 0 :=
    div_ne_zero (mul_ne_zero three_ne_zero h1mν)
      (mul_ne_zero (mul_ne_zero hβ0 (sub_ne_zero.mpr hβ1)) h1ν)
  have hc2 : 3 * (1 - ν) / (β * (1 + ν)) - 1 / (1 + θ) ≠ 0 := fun h ↦ by
    have heq : 3 * (1 - ν) = t2 * (1 + ν) := by
      simp only [t2]; field_simp [hβ0, h1ν, h1θ] at h ⊢; linarith
    have ht : t2 + 3 ≠ 0 := fun hz ↦ by rw [show t2 = -3 by linarith] at heq; linarith
    exact hr2 ((by simp only [r2]; field_simp [ht]; linarith : ν = r2) ▸ hν)
  have hc3 : 1 / θ - 3 * (1 - ν) / ((β - 1) * (1 + ν)) ≠ 0 := fun h ↦ by
    have heq : 3 * (1 - ν) = t3 * (1 + ν) := by
      simp only [t3]; field_simp [sub_ne_zero.mpr hβ1, h1ν, hθ0] at h ⊢; linarith
    have ht : t3 + 3 ≠ 0 := fun hz ↦ by rw [show t3 = -3 by linarith] at heq; linarith
    exact hr3 ((by simp only [r3]; field_simp [ht]; linarith : ν = r3) ▸ hν)
  refine ⟨h1ν, div_ne_zero one_ne_zero h1θ, fun i ↦ ?_⟩
  simp only [polyAlphaTriple]; split_ifs <;> fin_cases i <;> assumption

/-- Type `(3, 1)` exponent specification of `(2.18)` (``) for $\theta < -1$ and
$\beta \notin \{0, 1\}$. -/
@[expose] noncomputable def polytropicExponents31 (θ β : ℝ) (hθ : θ < -1) (hβ0 : β ≠ 0)
    (hβ1 : β ≠ 1) :
    PowerLawExponents where
  m := 2
  hm := by decide
  n := fun | 0 => 3 | 1 => 1
  hn_pos j := by fin_cases j <;> decide
  θ := ![θ, -1]
  hθ_mono a b hab := by fin_cases a <;> fin_cases b <;> simp_all
  β j := match j with | 0 => polyBetaTriple β | 1 => ![-1]
  hβ_mono j := by
    fin_cases j
    · exact polyBetaTriple_strictMono hβ0 hβ1
    · intro a b hab; fin_cases a; fin_cases b; simp at hab
  h_singleton j hj := by
    fin_cases j
    · exact absurd hj (by decide)
    · simp
  h_nontriv_β := ⟨⟨0, Nat.zero_lt_two⟩, polyActiveIdx β, by
    change polyBetaTriple β (polyActiveIdx β) ≠ 0 ∧ polyBetaTriple β (polyActiveIdx β) ≠ -1
    rw [polyBetaTriple_activeIdx]; exact ⟨sub_ne_zero.mpr hβ1, fun h ↦ hβ0 (by linarith)⟩⟩
  h_gt_one := ⟨⟨0, Nat.zero_lt_two⟩, by decide⟩

/-- Coefficients $\alpha_{ij}$ of `(2.18)` for $\theta < -1$ (type `(3, 1)`). -/
@[expose] noncomputable def polytropicAlpha31 (θ β ν : ℝ) (hθ : θ < -1) (hβ0 : β ≠ 0)
    (hβ1 : β ≠ 1) (j : Fin (polytropicExponents31 θ β hθ hβ0 hβ1).m) :
    Fin ((polytropicExponents31 θ β hθ hβ0 hβ1).n j) → ℝ :=
  fun i ↦ match j.val, i.val with
  | 0, 0 => polyAlphaTriple θ β ν ⟨0, by decide⟩
  | 0, 1 => polyAlphaTriple θ β ν ⟨1, by decide⟩
  | 0, _ => polyAlphaTriple θ β ν ⟨2, by decide⟩
  | _, _ => 1 / (1 + θ)

/-- Type `(1, 3)` exponent specification of `(2.18)` (``) for $\theta > -1$ and
$\beta \notin \{0, 1\}$. -/
@[expose] noncomputable def polytropicExponents13 (θ β : ℝ) (hθ : -1 < θ) (hβ0 : β ≠ 0)
    (hβ1 : β ≠ 1) :
    PowerLawExponents where
  m := 2
  hm := by decide
  n := fun | 0 => 1 | 1 => 3
  hn_pos j := by fin_cases j <;> decide
  θ := ![-1, θ]
  hθ_mono a b hab := by fin_cases a <;> fin_cases b <;> simp_all
  β j := match j with | 0 => ![-1] | 1 => polyBetaTriple β
  hβ_mono j := by
    fin_cases j
    · intro a b hab; fin_cases a; fin_cases b; simp at hab
    · exact polyBetaTriple_strictMono hβ0 hβ1
  h_singleton j hj := by
    fin_cases j
    · simp
    · exact absurd hj (by decide)
  h_nontriv_β := ⟨⟨1, Nat.one_lt_two⟩, polyActiveIdx β, by
    change polyBetaTriple β (polyActiveIdx β) ≠ 0 ∧ polyBetaTriple β (polyActiveIdx β) ≠ -1
    rw [polyBetaTriple_activeIdx]; exact ⟨sub_ne_zero.mpr hβ1, fun h ↦ hβ0 (by linarith)⟩⟩
  h_gt_one := ⟨⟨1, Nat.one_lt_two⟩, by decide⟩

/-- Coefficients $\alpha_{ij}$ of `(2.18)` for $\theta > -1$ (type `(1, 3)`). -/
@[expose] noncomputable def polytropicAlpha13 (θ β ν : ℝ) (hθ : -1 < θ) (hβ0 : β ≠ 0)
    (hβ1 : β ≠ 1) (j : Fin (polytropicExponents13 θ β hθ hβ0 hβ1).m) :
    Fin ((polytropicExponents13 θ β hθ hβ0 hβ1).n j) → ℝ :=
  fun i ↦ match j.val, i.val with
  | 0, _ => 1 / (1 + θ)
  | _, 0 => polyAlphaTriple θ β ν ⟨0, by decide⟩
  | _, 1 => polyAlphaTriple θ β ν ⟨1, by decide⟩
  | _, _ => polyAlphaTriple θ β ν ⟨2, by decide⟩

private lemma poly31_activeInner_zero (θ β : ℝ) (hθ : θ < -1) (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) :
    activeInner (polytropicExponents31 θ β hθ hβ0 hβ1) ⟨0, Nat.zero_lt_two⟩ =
      {polyActiveIdx β} := by
  rw [activeInner_def]
  exact polyBetaTriple_filter_active hβ0 hβ1

private lemma poly13_activeInner_one (θ β : ℝ) (hθ : -1 < θ) (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) :
    activeInner (polytropicExponents13 θ β hθ hβ0 hβ1) ⟨1, Nat.one_lt_two⟩ = {polyActiveIdx β} := by
  rw [activeInner_def]
  exact polyBetaTriple_filter_active hβ0 hβ1

/-- `(2.18)` for $\theta < -1$ has unique active outer block $q = 0$. -/
theorem polytropic31_activeOuter (θ β : ℝ) (hθ : θ < -1) (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) :
    HasUniqueActiveBlock (polytropicExponents31 θ β hθ hβ0 hβ1) ⟨0, Nat.zero_lt_two⟩ := by
  have h1 : activeInner (polytropicExponents31 θ β hθ hβ0 hβ1) ⟨1, Nat.one_lt_two⟩ = ∅ := by
    ext i; rw [mem_activeInner_iff]; rcases i with ⟨_ | _, hi⟩
    · change (-1 : ℝ) ≠ -1 ∧ (-1 : ℝ) ≠ 0 ↔ _; simp
    · exfalso; change _ < 1 at hi; omega
  rw [hasUniqueActiveBlock_iff]; ext j; rw [mem_activeOuter_iff, Finset.mem_singleton]
  rcases j with ⟨_ | _ | _, hj⟩
  · rw [poly31_activeInner_zero]; exact ⟨fun _ ↦ rfl, fun _ ↦ Finset.singleton_nonempty _⟩
  · rw [h1]; simp [Fin.ext_iff]
  · exfalso; change _ < 2 at hj; omega

/-- `(2.18)` for $\theta > -1$ has unique active outer block $q = 1$. -/
theorem polytropic13_activeOuter (θ β : ℝ) (hθ : -1 < θ) (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) :
    HasUniqueActiveBlock (polytropicExponents13 θ β hθ hβ0 hβ1) ⟨1, Nat.one_lt_two⟩ := by
  have h0 : activeInner (polytropicExponents13 θ β hθ hβ0 hβ1) ⟨0, Nat.zero_lt_two⟩ = ∅ := by
    ext i; rw [mem_activeInner_iff]; rcases i with ⟨_ | _, hi⟩
    · change (-1 : ℝ) ≠ -1 ∧ (-1 : ℝ) ≠ 0 ↔ _; simp
    · exfalso; change _ < 1 at hi; omega
  rw [hasUniqueActiveBlock_iff]; ext j; rw [mem_activeOuter_iff, Finset.mem_singleton]
  rcases j with ⟨_ | _ | _, hj⟩
  · rw [h0]; simp [Fin.ext_iff]
  · rw [poly13_activeInner_one]; exact ⟨fun _ ↦ rfl, fun _ ↦ Finset.singleton_nonempty _⟩
  · exfalso; change _ < 2 at hj; omega

private lemma poly_block_identities {θ β ν : ℝ} (hθ0 : θ ≠ 0) (h1θ : 1 + θ ≠ 0)
    (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) (hν : 1 + ν ≠ 0) :
    (∑ i : Fin 3, polyAlphaTriple θ β ν i * θ) + 1 / (1 + θ) * (-1) = 0 ∧
    (∑ i : Fin 3, polyAlphaTriple θ β ν i * θ ^ 2) + 1 / (1 + θ) * (-1) ^ 2 = 1 ∧
    (∑ i : Fin 3, polyAlphaTriple θ β ν i * polyBetaTriple β i ^ 2) + 1 / (1 + θ) * (-1) ^ 2 =
      3 * (1 - ν) / (1 + ν) ∧
    (∑ i : Fin 3, polyAlphaTriple θ β ν i * (θ - polyBetaTriple β i)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sum_polyTriple θ β ν (fun a _ ↦ a * θ)]
    field_simp [hθ0, h1θ, hβ0, sub_ne_zero.mpr hβ1, hν]; ring
  · rw [sum_polyTriple θ β ν (fun a _ ↦ a * θ ^ 2)]
    field_simp [hθ0, h1θ, hβ0, sub_ne_zero.mpr hβ1, hν]; ring
  · rw [sum_polyTriple θ β ν (fun a b ↦ a * b ^ 2)]
    field_simp [hθ0, h1θ, hβ0, sub_ne_zero.mpr hβ1, hν]; ring
  · rw [sum_polyTriple θ β ν (fun a b ↦ a * (θ - b))]
    field_simp [hθ0, h1θ, hβ0, sub_ne_zero.mpr hβ1, hν]; ring

private lemma polyAlpha31_zero_eq (θ β ν : ℝ) (hθ : θ < -1) (hβ0 : β ≠ 0) (hβ1 : β ≠ 1)
    (i : Fin 3) :
    polytropicAlpha31 θ β ν hθ hβ0 hβ1 ⟨0, Nat.zero_lt_two⟩ i = polyAlphaTriple θ β ν i := by
  fin_cases i <;> rfl

private lemma polyAlpha13_one_eq (θ β ν : ℝ) (hθ : -1 < θ) (hβ0 : β ≠ 0) (hβ1 : β ≠ 1)
    (i : Fin 3) :
    polytropicAlpha13 θ β ν hθ hβ0 hβ1 ⟨1, Nat.one_lt_two⟩ i = polyAlphaTriple θ β ν i := by
  fin_cases i <;> rfl

/-- `(2.18)` for $\theta < -1$ satisfies the linear system `(2.1a)`–`(2.1b)`. -/
theorem polytropic31_powerLawLinearSystem {θ β ν : ℝ} (hθ : θ < -1) (hβ0 : β ≠ 0)
    (hβ1 : β ≠ 1) (hν : 1 + ν ≠ 0) :
    PowerLawLinearSystem (polytropicExponents31 θ β hθ hβ0 hβ1) ν
      (polytropicAlpha31 θ β ν hθ hβ0 hβ1) := by
  obtain ⟨h1, h2, h3, h4⟩ := poly_block_identities (by linarith) (by linarith) hβ0 hβ1 hν
  set e := polytropicExponents31 θ β hθ hβ0 hβ1
  set α := polytropicAlpha31 θ β ν hθ hβ0 hβ1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sum_fin_two (rfl : e.m = 2), sum_fin_one (rfl : e.n ⟨1, Nat.one_lt_two⟩ = 1)]
    change (∑ i : Fin 3, α ⟨0, Nat.zero_lt_two⟩ i * θ) + 1 / (1 + θ) * (-1) = 0
    simpa only [α, polyAlpha31_zero_eq] using h1
  · rw [sum_fin_two (rfl : e.m = 2), sum_fin_one (rfl : e.n ⟨1, Nat.one_lt_two⟩ = 1)]
    change (∑ i : Fin 3, α ⟨0, Nat.zero_lt_two⟩ i * θ ^ 2) + 1 / (1 + θ) * (-1) ^ 2 = 1
    simpa only [α, polyAlpha31_zero_eq] using h2
  · rw [sum_fin_two (rfl : e.m = 2), sum_fin_one (rfl : e.n ⟨1, Nat.one_lt_two⟩ = 1)]
    change (∑ i : Fin 3, α ⟨0, Nat.zero_lt_two⟩ i * polyBetaTriple β i ^ 2) +
      1 / (1 + θ) * (-1) ^ 2 = 3 * (1 - ν) / (1 + ν)
    simpa only [α, polyAlpha31_zero_eq] using h3
  · intro j; rcases j with ⟨_ | _ | _, hj⟩
    · change ∑ i : Fin 3, α ⟨0, Nat.zero_lt_two⟩ i * (θ - polyBetaTriple β i) = 0
      simpa only [α, polyAlpha31_zero_eq] using h4
    · change ∑ i : Fin (e.n ⟨1, Nat.one_lt_two⟩), _ = 0
      rw [sum_fin_one (rfl : e.n ⟨1, Nat.one_lt_two⟩ = 1)]
      change 1 / (1 + θ) * (-1 - -1) = 0; ring
    · exfalso; change _ < 2 at hj; omega

/-- `(2.18)` for $\theta > -1, \theta \ne 0$ satisfies the linear system `(2.1a)`–`(2.1b)`. -/
theorem polytropic13_powerLawLinearSystem {θ β ν : ℝ} (hθ : -1 < θ) (hθ0 : θ ≠ 0)
    (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) (hν : 1 + ν ≠ 0) :
    PowerLawLinearSystem (polytropicExponents13 θ β hθ hβ0 hβ1) ν
      (polytropicAlpha13 θ β ν hθ hβ0 hβ1) := by
  obtain ⟨h1, h2, h3, h4⟩ := poly_block_identities hθ0 (by linarith) hβ0 hβ1 hν
  set e := polytropicExponents13 θ β hθ hβ0 hβ1
  set α := polytropicAlpha13 θ β ν hθ hβ0 hβ1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sum_fin_two (rfl : e.m = 2), sum_fin_one (rfl : e.n ⟨0, Nat.zero_lt_two⟩ = 1), add_comm]
    change (∑ i : Fin 3, α ⟨1, Nat.one_lt_two⟩ i * θ) + 1 / (1 + θ) * (-1) = 0
    simpa only [α, polyAlpha13_one_eq] using h1
  · rw [sum_fin_two (rfl : e.m = 2), sum_fin_one (rfl : e.n ⟨0, Nat.zero_lt_two⟩ = 1), add_comm]
    change (∑ i : Fin 3, α ⟨1, Nat.one_lt_two⟩ i * θ ^ 2) + 1 / (1 + θ) * (-1) ^ 2 = 1
    simpa only [α, polyAlpha13_one_eq] using h2
  · rw [sum_fin_two (rfl : e.m = 2), sum_fin_one (rfl : e.n ⟨0, Nat.zero_lt_two⟩ = 1), add_comm]
    change (∑ i : Fin 3, α ⟨1, Nat.one_lt_two⟩ i * polyBetaTriple β i ^ 2) +
      1 / (1 + θ) * (-1) ^ 2 = 3 * (1 - ν) / (1 + ν)
    simpa only [α, polyAlpha13_one_eq] using h3
  · intro j; rcases j with ⟨_ | _ | _, hj⟩
    · change ∑ i : Fin (e.n ⟨0, Nat.zero_lt_two⟩), _ = 0
      rw [sum_fin_one (rfl : e.n ⟨0, Nat.zero_lt_two⟩ = 1)]
      change 1 / (1 + θ) * (-1 - -1) = 0; ring
    · change ∑ i : Fin 3, α ⟨1, Nat.one_lt_two⟩ i * (θ - polyBetaTriple β i) = 0
      simpa only [α, polyAlpha13_one_eq] using h4
    · exfalso; change _ < 2 at hj; omega

/-- `(2.18)` is admissible (Definition 1) for every $\theta < -1$ and $\beta \notin \{0, 1\}$. -/
theorem polytropic31_isAdmissiblePowerLaw {θ β : ℝ} (hθ : θ < -1) (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) :
    IsAdmissiblePowerLaw (polytropicExponents31 θ β hθ hβ0 hβ1) := by
  rw [isAdmissiblePowerLaw_iff]
  obtain ⟨V, hV, hmem⟩ := polyTriple_admissible_interval (by linarith) (by linarith) hβ0 hβ1
  refine ⟨V, hV, fun ν hν ↦ ⟨polytropicAlpha31 θ β ν hθ hβ0 hβ1, fun j i ↦ ?_,
    polytropic31_powerLawLinearSystem hθ hβ0 hβ1 (hmem ν hν).1⟩⟩
  rcases j with ⟨_ | _ | _, hj⟩
  · exact (polyAlpha31_zero_eq θ β ν hθ hβ0 hβ1 i).symm ▸ (hmem ν hν).2.2 i
  · exact (hmem ν hν).2.1
  · exfalso; change _ < 2 at hj; omega

/-- `(2.18)` is admissible (Definition 1) for every $\theta > -1, \theta \ne 0$ and
$\beta \notin \{0, 1\}$. -/
theorem polytropic13_isAdmissiblePowerLaw {θ β : ℝ} (hθ : -1 < θ) (hθ0 : θ ≠ 0)
    (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) :
    IsAdmissiblePowerLaw (polytropicExponents13 θ β hθ hβ0 hβ1) := by
  rw [isAdmissiblePowerLaw_iff]
  obtain ⟨V, hV, hmem⟩ := polyTriple_admissible_interval hθ0 (by linarith) hβ0 hβ1
  refine ⟨V, hV, fun ν hν ↦ ⟨polytropicAlpha13 θ β ν hθ hβ0 hβ1, fun j i ↦ ?_,
    polytropic13_powerLawLinearSystem hθ hθ0 hβ0 hβ1 (hmem ν hν).1⟩⟩
  rcases j with ⟨_ | _ | _, hj⟩
  · exact (hmem ν hν).2.1
  · exact (polyAlpha13_one_eq θ β ν hθ hβ0 hβ1 i).symm ▸ (hmem ν hν).2.2 i
  · exfalso; change _ < 2 at hj; omega

private lemma polytropic_affineC_general_formula {κ θ β ν : ℝ}
    (hθ : θ ∉ Set.Icc (1 / 3 : ℝ) 1) (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) (hν : 1 + ν ≠ 0) :
    -(2 / (θ - 1)) * (κ * ((3 - 3 * θ) / (1 - 3 * θ)) ^ θ *
        (3 * (1 - ν) / (β * (β - 1) * (1 + ν)) * (β - 1) * (1 + (β - 1)) *
          (1 / ((3 - 3 * θ) / (1 - 3 * θ))) ^ (β - 1)) +
      (1 - θ) / (1 - 3 * θ) * (3 * κ * ((3 - 3 * θ) / (1 - 3 * θ)) ^ θ *
        (3 * (1 - ν) / (β * (β - 1) * (1 + ν)) * (θ - (β - 1)) *
          (((1 / ((3 - 3 * θ) / (1 - 3 * θ))) ^ (1 + (β - 1)) -
              1 / ((3 - 3 * θ) / (1 - 3 * θ))) / (1 - 1 / ((3 - 3 * θ) / (1 - 3 * θ))) +
            (β - 1) * (1 / ((3 - 3 * θ) / (1 - 3 * θ))) ^ (1 + (β - 1)))))) =
    κ * ((1 - ν) / (1 + ν)) * ((3 - 3 * θ) / (1 - 3 * θ)) ^ θ *
      (6 * (θ + 1) / (β * (1 - θ)) * ((1 - 3 * θ) / (3 - 3 * θ)) ^ (β - 1) +
        9 * (θ + 1 - β) / (β * (β - 1)) * (((1 - 3 * θ) / (3 - 3 * θ)) ^ (β - 1) - 1)) := by
  obtain ⟨hθ1, h13θ, _, _, hx_pos⟩ := alpha_props_of_theta hθ
  have h1θ : 1 - θ ≠ 0 := fun h ↦ hθ1 (by linarith)
  have h33θ : 3 - 3 * θ ≠ 0 := fun h ↦ hθ1 (by linarith)
  have hβm1 : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1
  set x := (1 - 3 * θ) / (3 - 3 * θ)
  have hx_eq : 1 / ((3 - 3 * θ) / (1 - 3 * θ)) = x := by simp only [x]; field_simp [h13θ, h33θ]
  have h1mx : 1 - x = 2 / (3 * (1 - θ)) := by simp only [x]; field_simp [h1θ, h33θ]; ring
  have hx_pow : x ^ (1 + (β - 1)) = x * x ^ (β - 1) := by
    rw [Real.rpow_add hx_pos, Real.rpow_one]
  rw [hx_eq, hx_pow, h1mx]
  have hmain : (x * x ^ (β - 1) - x) / (2 / (3 * (1 - θ))) + (β - 1) * (x * x ^ (β - 1)) =
      x * (3 * (1 - θ) / 2 * (x ^ (β - 1) - 1) + (β - 1) * x ^ (β - 1)) := by field_simp [h1θ]
  rw [hmain]
  set Y := ((3 - 3 * θ) / (1 - 3 * θ)) ^ θ; set X := x ^ (β - 1)
  have hx1 : (1 - θ) / (1 - 3 * θ) * (3 * x) = 1 := by
    simp only [x]
    rw [← mul_div_assoc, div_mul_div_comm,
      show (1 - θ) * (3 * (1 - 3 * θ)) = (1 - 3 * θ) * (3 - 3 * θ) by ring,
      div_self (mul_ne_zero h13θ h33θ)]
  have hcancel : (1 - θ) / (1 - 3 * θ) * (3 * κ * Y *
      (3 * (1 - ν) / (β * (β - 1) * (1 + ν)) * (θ - (β - 1)) *
        (x * (3 * (1 - θ) / 2 * (X - 1) + (β - 1) * X)))) =
      κ * Y * (3 * (1 - ν) / (β * (β - 1) * (1 + ν)) * (θ - (β - 1)) *
        (3 * (1 - θ) / 2 * (X - 1) + (β - 1) * X)) := by
    calc _ = ((1 - θ) / (1 - 3 * θ) * (3 * x)) * (κ * Y *
          (3 * (1 - ν) / (β * (β - 1) * (1 + ν)) * (θ - (β - 1)) *
            (3 * (1 - θ) / 2 * (X - 1) + (β - 1) * X))) := by ring
      _ = _ := by rw [hx1, one_mul]
  rw [hcancel, show θ - 1 = -(1 - θ) by ring]; field_simp [h1θ, hβ0, hβm1, hν]; ring

/-- Exact general-$\beta$ formula for `affineC` on `(2.18)` in type `(3, 1)` ($\theta < -1$). -/
theorem polytropic31_affineC_eq (κ : ℝ) {θ β ν : ℝ} (hθ : θ < -1) (hβ0 : β ≠ 0)
    (hβ1 : β ≠ 1) (hν : 1 + ν ≠ 0) :
    affineC (powerAHat (polytropicExponents31 θ β hθ hβ0 hβ1) κ
          (polytropicAlpha31 θ β ν hθ hβ0 hβ1))
        (powerBHat (polytropicExponents31 θ β hθ hβ0 hβ1) κ
          (polytropicAlpha31 θ β ν hθ hβ0 hβ1)) θ =
      κ * ((1 - ν) / (1 + ν)) * ((3 - 3 * θ) / (1 - 3 * θ)) ^ θ *
        (6 * (θ + 1) / (β * (1 - θ)) * ((1 - 3 * θ) / (3 - 3 * θ)) ^ (β - 1) +
          9 * (θ + 1 - β) / (β * (β - 1)) * (((1 - 3 * θ) / (3 - 3 * θ)) ^ (β - 1) - 1)) := by
  have hθ_out : θ ∉ Set.Icc (1 / 3 : ℝ) 1 := fun ⟨h, _⟩ ↦ by linarith
  obtain ⟨_, _, _, hy1, _⟩ := alpha_props_of_theta hθ_out
  obtain ⟨ha, hb⟩ := single_active_term_aHat_bHat (polytropic31_activeOuter θ β hθ hβ0 hβ1)
    (poly31_activeInner_zero θ β hθ hβ0 hβ1) κ (polytropicAlpha31 θ β ν hθ hβ0 hβ1) hy1
  rw [affineC_def, ha, hb, polyAlpha31_zero_eq, polyAlphaTriple_activeIdx]
  have hβi : (polytropicExponents31 θ β hθ hβ0 hβ1).β ⟨0, Nat.zero_lt_two⟩ (polyActiveIdx β) =
      β - 1 := polyBetaTriple_activeIdx β
  rw [hβi]; exact polytropic_affineC_general_formula hθ_out hβ0 hβ1 hν

/-- Exact general-$\beta$ formula for `affineC` on `(2.18)` in type `(1, 3)`
($\theta > -1, \theta \notin [1/3, 1]$). -/
theorem polytropic13_affineC_eq (κ : ℝ) {θ β ν : ℝ} (hθ : -1 < θ)
    (hθ_out : θ ∉ Set.Icc (1 / 3 : ℝ) 1) (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) (hν : 1 + ν ≠ 0) :
    affineC (powerAHat (polytropicExponents13 θ β hθ hβ0 hβ1) κ
          (polytropicAlpha13 θ β ν hθ hβ0 hβ1))
        (powerBHat (polytropicExponents13 θ β hθ hβ0 hβ1) κ
          (polytropicAlpha13 θ β ν hθ hβ0 hβ1)) θ =
      κ * ((1 - ν) / (1 + ν)) * ((3 - 3 * θ) / (1 - 3 * θ)) ^ θ *
        (6 * (θ + 1) / (β * (1 - θ)) * ((1 - 3 * θ) / (3 - 3 * θ)) ^ (β - 1) +
          9 * (θ + 1 - β) / (β * (β - 1)) * (((1 - 3 * θ) / (3 - 3 * θ)) ^ (β - 1) - 1)) := by
  obtain ⟨_, _, _, hy1, _⟩ := alpha_props_of_theta hθ_out
  obtain ⟨ha, hb⟩ := single_active_term_aHat_bHat (polytropic13_activeOuter θ β hθ hβ0 hβ1)
    (poly13_activeInner_one θ β hθ hβ0 hβ1) κ (polytropicAlpha13 θ β ν hθ hβ0 hβ1) hy1
  rw [affineC_def, ha, hb, polyAlpha13_one_eq, polyAlphaTriple_activeIdx]
  have hβi : (polytropicExponents13 θ β hθ hβ0 hβ1).β ⟨1, Nat.one_lt_two⟩ (polyActiveIdx β) =
      β - 1 := polyBetaTriple_activeIdx β
  rw [hβi]; exact polytropic_affineC_general_formula hθ_out hβ0 hβ1 hν

private lemma poly_neg_one_factor {θ : ℝ} (hθ : θ ∉ Set.Icc (1 / 3 : ℝ) 1) :
    6 * (θ + 1) / (-1 * (1 - θ)) * ((1 - 3 * θ) / (3 - 3 * θ)) ^ (-1 - 1 : ℝ) +
      9 * (θ + 1 - -1) / (-1 * (-1 - 1)) * (((1 - 3 * θ) / (3 - 3 * θ)) ^ (-1 - 1 : ℝ) - 1) =
    18 * (1 - 4 * θ) / (1 - 3 * θ) ^ 2 := by
  obtain ⟨hθ1, h13θ, _, _, hx_pos⟩ := alpha_props_of_theta hθ
  have h1θ : 1 - θ ≠ 0 := fun h ↦ hθ1 (by linarith)
  have h33θ : 3 - 3 * θ ≠ 0 := fun h ↦ hθ1 (by linarith)
  have h13sq : (1 - 3 * θ) ^ 2 ≠ 0 := pow_ne_zero 2 h13θ
  have hpow : ((1 - 3 * θ) / (3 - 3 * θ)) ^ (-1 - 1 : ℝ) =
      (3 - 3 * θ) ^ 2 / (1 - 3 * θ) ^ 2 := by
    rw [show (-1 - 1 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hx_pos.le, Real.rpow_natCast]
    field_simp [h13θ, h33θ]
  have hc1 : (3 - 3 * θ) ^ 2 / (1 - 3 * θ) ^ 2 * (1 - 3 * θ) ^ 2 = (3 - 3 * θ) ^ 2 :=
    div_mul_cancel₀ _ h13sq
  have hc2 : ((3 - 3 * θ) ^ 2 / (1 - 3 * θ) ^ 2 - 1) * (1 - 3 * θ) ^ 2 =
      (3 - 3 * θ) ^ 2 - (1 - 3 * θ) ^ 2 := by rw [sub_mul, hc1, one_mul]
  rw [hpow, eq_div_iff h13sq, add_mul, mul_assoc, hc1, mul_assoc, hc2]
  field_simp [h1θ]; ring

/-- At $\beta = -1$ and $\theta < -1$, `affineC` for `(2.18)` has numerator $(1 - 4\theta)$
rather than printed $(5 - 2\theta)$ in the unnumbered $C(\theta)$ display (line 457). -/
theorem polytropic31_affineC_neg_one (κ : ℝ) {θ ν : ℝ} (hθ : θ < -1) (hν : 1 + ν ≠ 0) :
    affineC (powerAHat (polytropicExponents31 θ (-1) hθ (by norm_num) (by norm_num)) κ
          (polytropicAlpha31 θ (-1) ν hθ (by norm_num) (by norm_num)))
        (powerBHat (polytropicExponents31 θ (-1) hθ (by norm_num) (by norm_num)) κ
          (polytropicAlpha31 θ (-1) ν hθ (by norm_num) (by norm_num))) θ =
      κ * ((1 - ν) / (1 + ν)) *
        (18 * ((3 - 3 * θ) / (1 - 3 * θ)) ^ θ * (1 - 4 * θ) / (1 - 3 * θ) ^ 2) := by
  rw [polytropic31_affineC_eq κ hθ (by norm_num) (by norm_num) hν,
    poly_neg_one_factor (fun ⟨h, _⟩ ↦ by linarith)]; ring

/-- At $\beta = -1$ and $\theta > -1, \theta \notin [1/3, 1]$, `affineC` for `(2.18)` has
numerator $(1 - 4\theta)$ rather than printed $(5 - 2\theta)$ in the line 457 display. -/
theorem polytropic13_affineC_neg_one (κ : ℝ) {θ ν : ℝ} (hθ : -1 < θ)
    (hθ_out : θ ∉ Set.Icc (1 / 3 : ℝ) 1) (hν : 1 + ν ≠ 0) :
    affineC (powerAHat (polytropicExponents13 θ (-1) hθ (by norm_num) (by norm_num)) κ
          (polytropicAlpha13 θ (-1) ν hθ (by norm_num) (by norm_num)))
        (powerBHat (polytropicExponents13 θ (-1) hθ (by norm_num) (by norm_num)) κ
          (polytropicAlpha13 θ (-1) ν hθ (by norm_num) (by norm_num))) θ =
      κ * ((1 - ν) / (1 + ν)) *
        (18 * ((3 - 3 * θ) / (1 - 3 * θ)) ^ θ * (1 - 4 * θ) / (1 - 3 * θ) ^ 2) := by
  rw [polytropic13_affineC_eq κ hθ hθ_out (by norm_num) (by norm_num) hν,
    poly_neg_one_factor hθ_out]; ring

/-- Positivity characterization of `affineC` for `(2.18)` at $\beta = -1$, $\theta > -1$,
$\theta \notin [1/3, 1]$: `affineC > 0` iff $\theta < 1/4$ (contrary to the line 457 display's
claim of $(-\infty, 1/3) \cup (1, 5/2)$). -/
theorem polytropic13_affineC_neg_one_pos_iff {κ θ ν : ℝ} (hκ : 0 < κ)
    (hν1 : -1 < ν) (hν2 : ν < 1) (hθ : -1 < θ) (hθ_out : θ ∉ Set.Icc (1 / 3 : ℝ) 1) :
    0 < affineC (powerAHat (polytropicExponents13 θ (-1) hθ (by norm_num) (by norm_num)) κ
          (polytropicAlpha13 θ (-1) ν hθ (by norm_num) (by norm_num)))
        (powerBHat (polytropicExponents13 θ (-1) hθ (by norm_num) (by norm_num)) κ
          (polytropicAlpha13 θ (-1) ν hθ (by norm_num) (by norm_num))) θ ↔
      θ < 1 / 4 := by
  rw [polytropic13_affineC_neg_one κ hθ hθ_out (by linarith)]
  obtain ⟨_, h13θ, hy_pos, _, _⟩ := alpha_props_of_theta hθ_out
  have hfac : 0 < κ * ((1 - ν) / (1 + ν)) := mul_pos hκ (div_pos (by linarith) (by linarith))
  have hyθ : 0 < ((3 - 3 * θ) / (1 - 3 * θ)) ^ θ := Real.rpow_pos_of_pos hy_pos θ
  rw [mul_pos_iff_of_pos_left hfac, div_pos_iff_of_pos_right (sq_pos_of_ne_zero h13θ),
    mul_pos_iff_of_pos_left (mul_pos (by norm_num) hyθ)]
  constructor <;> intro h <;> linarith

/-- Closed form of `affineC` for `(2.18)` at $\beta = 2$ ($\theta > -1, \theta \notin [1/3, 1]$),
demonstrating explicit $\beta$-dependence omitted by the line 457 display. -/
theorem polytropic13_affineC_two (κ : ℝ) {θ ν : ℝ} (hθ : -1 < θ)
    (hθ_out : θ ∉ Set.Icc (1 / 3 : ℝ) 1) (hν : 1 + ν ≠ 0) :
    affineC (powerAHat (polytropicExponents13 θ 2 hθ (by norm_num) (by norm_num)) κ
          (polytropicAlpha13 θ 2 ν hθ (by norm_num) (by norm_num)))
        (powerBHat (polytropicExponents13 θ 2 hθ (by norm_num) (by norm_num)) κ
          (polytropicAlpha13 θ 2 ν hθ (by norm_num) (by norm_num))) θ =
      κ * ((1 - ν) / (1 + ν)) *
        (4 * ((3 - 3 * θ) / (1 - 3 * θ)) ^ θ * (1 - 2 * θ) / (1 - θ) ^ 2) := by
  rw [polytropic13_affineC_eq κ hθ hθ_out (by norm_num) (by norm_num) hν]
  obtain ⟨hθ1, h13θ, _, _, _⟩ := alpha_props_of_theta hθ_out
  have h1θ : 1 - θ ≠ 0 := fun h ↦ hθ1 (by linarith)
  have h33θ : 3 - 3 * θ ≠ 0 := fun h ↦ hθ1 (by linarith)
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]; field_simp [h1θ, h13θ, h33θ]; ring

/-- `affineC` for `(2.18)` depends nontrivially on $\beta$: at $\theta = -2/3$, $\nu = 1/4$,
$\kappa = 1$, the values at $\beta = -1$ and $\beta = 2$ differ (contradicting line 457). -/
theorem polytropic13_affineC_depends_on_beta :
    let e1 := polytropicExponents13 (-2 / 3) (-1) (by norm_num) (by norm_num) (by norm_num)
    let α1 := polytropicAlpha13 (-2 / 3) (-1) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
    let e2 := polytropicExponents13 (-2 / 3) 2 (by norm_num) (by norm_num) (by norm_num)
    let α2 := polytropicAlpha13 (-2 / 3) 2 (1 / 4) (by norm_num) (by norm_num) (by norm_num)
    affineC (powerAHat e1 1 α1) (powerBHat e1 1 α1) (-2 / 3) ≠
      affineC (powerAHat e2 1 α2) (powerBHat e2 1 α2) (-2 / 3) := by
  intro e1 α1 e2 α2
  have hθ_out : (-2 / 3 : ℝ) ∉ Set.Icc (1 / 3 : ℝ) 1 := fun ⟨h, _⟩ ↦ by linarith
  rw [polytropic13_affineC_neg_one 1 (by norm_num) hθ_out (by norm_num),
    polytropic13_affineC_two 1 (by norm_num) hθ_out (by norm_num)]
  have hpow : 0 < (5 / 3 : ℝ) ^ (-2 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  intro h; norm_num at h; linarith

/-- Discrepancy disproof for printed `(2.15)` (`PaperAffineCondition`) on the affine polytropic
model `(2.18)` at $\theta = -1/2, \beta = -1, \nu = 1/4, \kappa = 1, G = 1, K = 1$: the repaired
self-similar profile `(c, -4/3)` satisfies `(1.3a)` for all $r > 0$, while `PaperAffineCondition`
is false. -/
theorem polytropic_paper_eq214_erratum :
    let e := polytropicExponents13 (-1 / 2) (-1) (by norm_num) (by norm_num) (by norm_num)
    let α := polytropicAlpha13 (-1 / 2) (-1) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
    let c := affineCoeff 1 1 (-1 / 2) (affineC (powerAHat e 1 α) (powerBHat e 1 α) (-1 / 2))
    0 < c ∧
    IsAffineConstitutive (powerAHat e 1 α) (powerBHat e 1 α) 1 1 c (-4 / 3) ∧
    SatisfiesStaticBallODE (generalAHat (powerPrad e 1 α))
      (generalBHat (powerPrad e 1 α) (powerPtan e 1 α))
      1 1 (selfSimilarDelta c (-4 / 3)) (selfSimilarEta c (-4 / 3)) ∧
    ¬ PaperAffineCondition (powerAHat e 1 α) (powerBHat e 1 α) 1 c (-4 / 3) := by
  intro e α c
  have hθ_out : (-1 / 2 : ℝ) ∉ Set.Icc (1 / 3 : ℝ) 1 := fun ⟨h, _⟩ ↦ by linarith
  have hC_pos : 0 < affineC (powerAHat e 1 α) (powerBHat e 1 α) (-1 / 2) :=
    (polytropic13_affineC_neg_one_pos_iff one_pos (by norm_num) (by norm_num)
      (by norm_num) hθ_out).mpr (by norm_num)
  have hc_pos : 0 < c := by
    rw [show c = affineCoeff 1 1 (-1 / 2) (affineC (powerAHat e 1 α) (powerBHat e 1 α) (-1 / 2))
      from rfl, affineCoeff_def]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_pos_of_pos (by norm_num) _)) (Real.rpow_pos_of_pos hC_pos _)
  have haff : IsAffineConstitutive (powerAHat e 1 α) (powerBHat e 1 α) 1 1 c (-4 / 3) := by
    rw [propsim_iff (polytropic13_activeOuter (-1 / 2) (-1) (by norm_num) (by norm_num)
      (by norm_num)) 1 α one_pos one_pos hc_pos (by norm_num)]
    exact ⟨hθ_out, hC_pos, by change (-4 / 3 : ℝ) = 2 / (-1 / 2 - 1); norm_num, rfl⟩
  have hb_ne : powerBHat e 1 α 1 (3 / (3 + (-4 / 3 : ℝ)) * 1) ≠ 0 := by
    rw [show (3 : ℝ) / (3 + -4 / 3) * 1 = 9 / 5 by norm_num]
    obtain ⟨_, hb⟩ := single_active_term_aHat_bHat
      (polytropic13_activeOuter (-1 / 2) (-1) (by norm_num) (by norm_num) (by norm_num))
      (poly13_activeInner_one (-1 / 2) (-1) (by norm_num) (by norm_num) (by norm_num))
      1 α (by norm_num : (9 / 5 : ℝ) ≠ 1)
    rw [hb]; simp only [α, polyAlpha13_one_eq, polyAlphaTriple_activeIdx]
    have hβi : e.β ⟨1, Nat.one_lt_two⟩ (polyActiveIdx (-1)) = -2 := by
      change polyBetaTriple (-1) (polyActiveIdx (-1)) = -2
      rw [polyBetaTriple_activeIdx]; norm_num
    rw [hβi, show e.θ ⟨1, Nat.one_lt_two⟩ = -1 / 2 from rfl,
      show (1 : ℝ) / (9 / 5) = 5 / 9 by norm_num, show (1 : ℝ) + -2 = -1 by norm_num,
      show (5 / 9 : ℝ) ^ (-1 : ℝ) = 9 / 5 by rw [Real.rpow_neg_one]; norm_num]
    intro h; norm_num at h
  exact ⟨hc_pos, haff,
    (selfSimilar_satisfiesStaticBallODE_power_iff e 1
      (polytropic13_powerLawLinearSystem (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).iso_block hc_pos (by norm_num) (by norm_num)).mpr haff,
    not_paperAffineCondition_of_isAffineConstitutive (by norm_num) (by norm_num) one_pos
      hb_ne haff⟩

/-- Counterexample to the unnumbered $C(\theta)$ display after `(2.18)` (line 457): at
$\theta = 2 \in (1, 5/2)$ (where line 457 claims $C(\theta) > 0$), with $\beta = -1, \nu = 1/4,
\kappa = 1, G = 1, K = 1$, the true constant `affineC` is strictly negative and `(2.18)` admits no
positive self-similar solution. -/
theorem polytropic_paper_eq217_counterexample :
    let e := polytropicExponents13 2 (-1) (by norm_num) (by norm_num) (by norm_num)
    let α := polytropicAlpha13 2 (-1) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
    affineC (powerAHat e 1 α) (powerBHat e 1 α) 2 < 0 ∧
    ∀ c α_exp : ℝ, 0 < c → -3 < α_exp →
      ¬ IsAffineConstitutive (powerAHat e 1 α) (powerBHat e 1 α) 1 1 c α_exp := by
  intro e α
  have hθ_out : (2 : ℝ) ∉ Set.Icc (1 / 3 : ℝ) 1 := fun ⟨_, h⟩ ↦ by linarith
  have hC_neg : affineC (powerAHat e 1 α) (powerBHat e 1 α) 2 < 0 := by
    rw [polytropic13_affineC_neg_one 1 (by norm_num) hθ_out (by norm_num)]; norm_num
  refine ⟨hC_neg, fun c α_exp hc hα haff ↦ ?_⟩
  rw [propsim_iff (polytropic13_activeOuter 2 (-1) (by norm_num) (by norm_num) (by norm_num))
    1 α one_pos one_pos hc hα] at haff
  exact absurd haff.2.1 (not_lt_of_gt hC_neg)

end Papers.arxiv_2104_11131
