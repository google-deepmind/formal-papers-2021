module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiyao Luo, Yilei Wang, Ke Yi, "Frequency
   Estimation in the Shuffle Model with (Almost) a Single Message", arXiv:2111.06833v1,
   https://arxiv.org/abs/2111.06833v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06833.BallsIntoBins
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Domain Shuffle Frequency Estimation Protocol (`P^FE0`)

This module formalizes Section 2.2 of Qiyao Luo, Yilei Wang, and Ke Yi,
*Frequency Estimation in the Shuffle Model with (Almost) a Single Message* (`arXiv:2111.06833v1`):
Algorithms 2 and 3 (`algo:lr-fe0`, `algo:a-fe0`), Lemma 2.2 (`lem:prife0`), Lemma 2.3
(`lem:accfe0`), Theorem 2.4 (`the:fe0`), and Corollary 2.4.1 (`main.tex:228-340`).

## Main definitions

* `Papers.arxiv_2111_06833.fe0Rho`: blanket-noise probability `ρ = (32 ln(2/δ) / ε²) (B / n)`.
* `Papers.arxiv_2111_06833.localRandomizerFE0`: local randomizer `R^FE0` (Algorithm 2).
* `Papers.arxiv_2111_06833.shuffleFE0`: shuffled mechanism `S ∘ (R^FE0)^n`.
* `Papers.arxiv_2111_06833.analyzerFE0`: unbiased frequency analyzer `A^FE0` (Algorithm 3).
* `Papers.arxiv_2111_06833.protocolFE0`: full small-domain protocol `P^FE0`.
* `Papers.arxiv_2111_06833.fe0Alpha`: error bound `α` from Lemma 2.3.

## Main results

* `Papers.arxiv_2111_06833.fe0_differentiallyPrivate`: Lemma 2.2 (`lem:prife0`).
* `Papers.arxiv_2111_06833.fe0_unbiased`: unbiasedness `E[ĝ(x)] = g(x)`.
* `Papers.arxiv_2111_06833.fe0_accurate`: Lemma 2.3 (`lem:accfe0`).
* `Papers.arxiv_2111_06833.fe0_expectedMessages`,
  `Papers.arxiv_2111_06833.fe0_expectedQueryTime`: communication and query-time expectations.
* `Papers.arxiv_2111_06833.fe0_main_theorem`: Theorem 2.4 (`the:fe0`).
* `Papers.arxiv_2111_06833.fe0_corollary`: Corollary 2.4.1 (`1 + o(1)` messages, `Õ(1)` error).
-/

open scoped ENNReal BigOperators

public section

namespace Papers.arxiv_2111_06833

/-! ### Protocol definitions (Algorithms 2 & 3, `algo:lr-fe0`, `algo:a-fe0`) -/

/-- Blanket-noise probability `ρ = (32 ln(2 / δ) / ε²) (B / n)` for `P^FE0` (`main.tex:239`). -/
noncomputable def fe0Rho (B n : ℕ) (ε δ : ℝ) : ℝ :=
  (32 * Real.log (2 / δ) / ε ^ 2) * ((B : ℝ) / (n : ℝ))

/-- Nonnegativity of `fe0Rho` for `0 < ε` and `0 < δ < 1`. -/
theorem fe0Rho_nonneg (B n : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 ≤ fe0Rho B n ε δ := by
  rw [fe0Rho]
  have hlog : 0 < Real.log (2 / δ) :=
    Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  positivity

/-- Equivalence between `fe0Rho B n ε δ ≤ 1` and the domain bound `B ≤ ε² n / (32 ln(2 / δ))`
from Theorem 2.4 (`main.tex:333`). -/
theorem fe0Rho_le_one_iff {B n : ℕ} (hn : 0 < n) {ε δ : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    fe0Rho B n ε δ ≤ 1 ↔ (B : ℝ) ≤ ε ^ 2 * (n : ℝ) / (32 * Real.log (2 / δ)) := by
  have hlog : 0 < Real.log (2 / δ) :=
    Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [fe0Rho, le_div_iff₀ (by positivity)]
  have hden : 0 < ε ^ 2 * (n : ℝ) := by positivity
  rw [show (32 * Real.log (2 / δ) / ε ^ 2) * ((B : ℝ) / (n : ℝ)) =
      (B : ℝ) * (32 * Real.log (2 / δ)) / (ε ^ 2 * (n : ℝ)) by ring,
    div_le_one hden]

/-- Local randomizer `R^FE0` (Algorithm 2, `algo:lr-fe0`, `main.tex:233-246`):
always emits `{x}`, and with probability `ρ` also emits a uniform blanket noise element `x' ∈ [B]`.
-/
noncomputable def localRandomizerFE0 (B n : ℕ) [NeZero B] (ε δ : ℝ)
    (h0 : 0 ≤ fe0Rho B n ε δ) (h1 : fe0Rho B n ε δ ≤ 1) (x : Fin B) : PMF (Multiset (Fin B)) :=
  (optionalUniformPMF (Fin B) (fe0Rho B n ε δ) h0 h1).map fun o ↦ {x} + optionToMultiset o

/-- Shuffled mechanism `S ∘ (R^FE0)^n` (`main.tex:261`). -/
noncomputable def shuffleFE0 (B n : ℕ) [NeZero B] (ε δ : ℝ)
    (h0 : 0 ≤ fe0Rho B n ε δ) (h1 : fe0Rho B n ε δ ≤ 1) :
    (Fin n → Fin B) → PMF (Multiset (Fin B)) :=
  shuffleMechanism (localRandomizerFE0 B n ε δ h0 h1)

/-- Analyzer `A^FE0` (Algorithm 3, `algo:a-fe0`, `main.tex:249-257`):
outputs `ĝ(x) = X - n ρ / B`, where `X` is the multiplicity of `x` in the shuffled multiset `T`.
-/
noncomputable def analyzerFE0 (B n : ℕ) (ε δ : ℝ) (T : Multiset (Fin B)) (x : Fin B) : ℝ :=
  (T.count x : ℝ) - (n : ℝ) * fe0Rho B n ε δ / (B : ℝ)

/-- Full frequency estimation protocol `P^FE0 = (R^FE0, S, A^FE0)` (`main.tex:231`). -/
noncomputable def protocolFE0 (B n : ℕ) [NeZero B] (ε δ : ℝ)
    (h0 : 0 ≤ fe0Rho B n ε δ) (h1 : fe0Rho B n ε δ ≤ 1)
    (D : Fin n → Fin B) : PMF (Fin B → ℝ) :=
  (shuffleFE0 B n ε δ h0 h1 D).map fun T x ↦ analyzerFE0 B n ε δ T x

/-- Accuracy error bound `α` for `P^FE0` from Lemma 2.3 (`main.tex:295`). -/
noncomputable def fe0Alpha (B : ℕ) (ε δ β : ℝ) : ℝ :=
  max (3 * Real.log (2 * (B : ℝ) / β))
    (Real.sqrt (3 * Real.log (2 * (B : ℝ) / β) * (32 * Real.log (2 / δ) / ε ^ 2)))

/-! ### Lemma 2.2 (`lem:prife0`): Privacy of `R^FE0` -/

/-- Exact reduction of `shuffleFE0` to `bibMechanism B 1 0 n ρ` after factoring out the
deterministic real inputs of all users other than `i₀` (`main.tex:278-290`). -/
private theorem shuffleFE0_eq_map_bibMechanism {B n : ℕ} [NeZero B] {ε δ : ℝ}
    (h0 : 0 ≤ fe0Rho B n ε δ) (h1 : fe0Rho B n ε δ ≤ 1)
    (D : Fin n → Fin B) (i₀ : Fin n) :
    shuffleFE0 B n ε δ h0 h1 D =
      (bibMechanism B 1 0 n (fe0Rho B n ε δ) h0 h1 zero_lt_one
        ⟨{D i₀}, Finset.card_singleton (D i₀)⟩).map
        ((∑ i ∈ Finset.univ.erase i₀, ({D i} : Multiset (Fin B))) + ·) := by
  set ρ := fe0Rho B n ε δ
  set C : Multiset (Fin B) := ∑ i ∈ Finset.univ.erase i₀, ({D i} : Multiset (Fin B))
  have hLHS : shuffleFE0 B n ε δ h0 h1 D =
      (Cslib.Probability.PMF.pi fun _ : Fin n ↦ optionalUniformPMF (Fin B) ρ h0 h1).map
        fun ω ↦ C + ({D i₀} + ∑ i : Fin n, optionToMultiset (ω i)) := by
    have hshuf : shuffleFE0 B n ε δ h0 h1 D =
        shuffleMechanism (fun x ↦ (optionalUniformPMF (Fin B) ρ h0 h1).map
          fun o ↦ {x} + optionToMultiset o) D := rfl
    rw [hshuf, shuffleMechanism_of_map]
    congr 1
    funext ω
    rw [Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    abel
  have hRHS : (bibMechanism B 1 0 n ρ h0 h1 zero_lt_one
      ⟨{D i₀}, Finset.card_singleton (D i₀)⟩).map (C + ·) =
      (bibNoiseRawPMF B 0 n ρ h0 h1).map
        fun ω ↦ C + ({D i₀} + bibNoiseToMultiset ω) := by
    have hunif : Cslib.Probability.PMF.uniformOfFinset {D i₀} (Finset.singleton_nonempty (D i₀)) =
        PMF.pure (D i₀) := by
      ext a
      by_cases ha : a = D i₀
      · subst ha; simp
      · simp [ha]
    rw [bibMechanism_eq_bind_noiseRaw]
    simp only [hunif, PMF.pure_bind, PMF.map_comp]
    rfl
  rw [hLHS, hRHS]
  let e : (Fin 0 ⊕ Fin n → Option (Fin B)) ≃ (Fin n → Option (Fin B)) :=
    { toFun := fun f j ↦ f (Sum.inr j)
      invFun := fun g idx ↦ match idx with
        | Sum.inl i => Fin.elim0 i
        | Sum.inr j => g j
      left_inv := fun f ↦ funext fun idx ↦ by cases idx with
        | inl i => exact Fin.elim0 i
        | inr j => rfl
      right_inv := fun _ ↦ rfl }
  have hpi : (bibNoiseRawPMF B 0 n ρ h0 h1).map e =
      Cslib.Probability.PMF.pi fun _ : Fin n ↦ optionalUniformPMF (Fin B) ρ h0 h1 := by
    ext g
    rw [Cslib.Probability.PMF.map_equiv_apply, bibNoiseRawPMF_eq_pi]
    simp only [Cslib.Probability.PMF.pi_apply, Fintype.prod_sum_type,
      Finset.univ_eq_empty, Finset.prod_empty, one_mul, bibNoiseCoordPMF_inr, e]
    rfl
  rw [← hpi, PMF.map_comp]
  congr 1
  funext ω
  simp only [Function.comp_apply, bibNoiseToMultiset_eq_sum, Fintype.sum_sum_type,
    Finset.univ_eq_empty, Finset.sum_empty, zero_add, e]
  rfl

/-- **Lemma 2.2 (`lem:prife0`, `main.tex:259-262`)**:
For any `n, B ∈ ℕ` (`n > 0`, `B > 0`), `0 < ε ≤ 3`, and `0 < δ < 1`, if
`ρ = (32 ln(2 / δ) / ε²) (B / n) ≤ 1`, then `S ∘ (R^FE0)^n` is `(ε, δ)`-differentially private.
-/
theorem fe0_differentiallyPrivate {B n : ℕ} [NeZero B] (hn : 0 < n)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε3 : ε ≤ 3) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h0 : 0 ≤ fe0Rho B n ε δ) (h1 : fe0Rho B n ε δ ≤ 1) :
    Cslib.Privacy.DifferentiallyPrivate
      (Cslib.Privacy.HammingAdjacent (ι := Fin n) (X := Fin B))
      (shuffleFE0 B n ε δ h0 h1) ε (ENNReal.ofReal δ) := by
  intro D D' hAdj E
  by_cases hEq : D = D'
  · subst hEq
    have h1' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε0.le)
    calc (shuffleFE0 B n ε δ h0 h1 D).toOuterMeasure E
        = 1 * (shuffleFE0 B n ε δ h0 h1 D).toOuterMeasure E := (one_mul _).symm
      _ ≤ ENNReal.ofReal (Real.exp ε) *
            (shuffleFE0 B n ε δ h0 h1 D).toOuterMeasure E := by gcongr
      _ ≤ ENNReal.ofReal (Real.exp ε) *
            (shuffleFE0 B n ε δ h0 h1 D).toOuterMeasure E + ENNReal.ofReal δ := le_self_add
  · have hex : ∃ i₀ : Fin n, D i₀ ≠ D' i₀ := by
      by_contra h
      push Not at h
      exact hEq (funext h)
    rcases hex with ⟨i₀, hi₀⟩
    have hupd : D' = Function.update D i₀ (D' i₀) := hAdj.eq_update hi₀
    have hCeq : (∑ i ∈ Finset.univ.erase i₀, ({D' i} : Multiset (Fin B))) =
        ∑ i ∈ Finset.univ.erase i₀, ({D i} : Multiset (Fin B)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hupd, Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [shuffleFE0_eq_map_bibMechanism h0 h1 D i₀,
      shuffleFE0_eq_map_bibMechanism h0 h1 D' i₀, hCeq]
    have hnoise : (32 * Real.log (2 / δ) / ε ^ 2) * ((B : ℝ) / ((1 : ℕ) : ℝ)) ≤
        ((0 : ℕ) : ℝ) + (n : ℝ) * fe0Rho B n ε δ := by
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      simp only [fe0Rho, Nat.cast_one, Nat.cast_zero, zero_add, div_one]
      field_simp [hnR]
      exact le_rfl
    have hdp := (bibMechanism_differentiallyPrivate_all (m := B) (s := 1) (k := 0) (n := n)
      h0 h1 zero_lt_one hε0 hε3 hδ0 hδ1 hnoise).map
      ((∑ i ∈ Finset.univ.erase i₀, ({D i} : Multiset (Fin B))) + ·)
    exact hdp trivial E

/-! ### Lemma 2.3 (`lem:accfe0`): Unbiasedness and accuracy of `P^FE0` -/

/-- Indicator score for whether a single user's blanket noise equals `some x`. -/
private def fe0Score {B : ℕ} (x : Fin B) : Option (Fin B) → ℝ
  | none => 0
  | some y => if y = x then 1 else 0

private theorem fe0Score_mem_Icc {B : ℕ} (x : Fin B) (o : Option (Fin B)) :
    fe0Score x o ∈ Set.Icc (0 : ℝ) 1 := by
  cases o with
  | none => simp [fe0Score]
  | some y => dsimp [fe0Score]; split_ifs <;> norm_num

private theorem count_fe0_eq_trueFreq_add_sum {B n : ℕ} (D : Fin n → Fin B)
    (ω : Fin n → Option (Fin B)) (x : Fin B) :
    (((∑ i : Fin n, ({D i} + optionToMultiset (ω i))).count x : ℕ) : ℝ) =
      (trueFreq D x : ℝ) + ∑ i : Fin n, fe0Score x (ω i) := by
  simp only [Finset.sum_add_distrib, Multiset.count_add, Multiset.count_sum',
    Multiset.count_singleton, Nat.cast_add, Nat.cast_sum]
  congr 1
  · rw [trueFreq_eq_card_filter, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : D i = x
    · simp [h]
    · simp [h, Ne.symm h]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases h : ω i with
    | none => simp [fe0Score]
    | some y =>
      simp only [fe0Score, optionToMultiset_some, Multiset.count_singleton]
      by_cases hy : y = x
      · simp [hy]
      · simp [hy, Ne.symm hy]

private theorem mean_fe0Score {B n : ℕ} [NeZero B] (hn : 0 < n) {ε δ : ℝ}
    (h0 : 0 ≤ fe0Rho B n ε δ) (h1 : fe0Rho B n ε δ ≤ 1) (x : Fin B) :
    ∑ _i : Fin n, ∑ o : Option (Fin B),
        (optionalUniformPMF (Fin B) (fe0Rho B n ε δ) h0 h1 o).toReal * fe0Score x o =
      32 * Real.log (2 / δ) / ε ^ 2 := by
  have hB : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hinner : ∑ o : Option (Fin B),
      (optionalUniformPMF (Fin B) (fe0Rho B n ε δ) h0 h1 o).toReal * fe0Score x o =
      fe0Rho B n ε δ / (B : ℝ) := by
    rw [sum_optionalUniformPMF_toReal_mul _ h0 h1 _ rfl]
    simp only [fe0Score, Fintype.card_fin, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hinner, fe0Rho]
  field_simp [hB, hnR]

/-- Unbiasedness of `A^FE0` (`main.tex:299`): `E[ĝ(x)] = g(x)` for every `x ∈ [B]`. -/
theorem fe0_unbiased {B n : ℕ} [NeZero B] (hn : 0 < n) {ε δ : ℝ}
    (h0 : 0 ≤ fe0Rho B n ε δ) (h1 : fe0Rho B n ε δ ≤ 1)
    (D : Fin n → Fin B) (x : Fin B) :
    ∑ ω : Fin n → Option (Fin B),
      ((Cslib.Probability.PMF.pi fun _ : Fin n ↦
          optionalUniformPMF (Fin B) (fe0Rho B n ε δ) h0 h1) ω).toReal *
        analyzerFE0 B n ε δ (∑ i : Fin n, ({D i} + optionToMultiset (ω i))) x =
      (trueFreq D x : ℝ) := by
  set P := Cslib.Probability.PMF.pi fun _ : Fin n ↦
    optionalUniformPMF (Fin B) (fe0Rho B n ε δ) h0 h1
  have hB : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hbias : (n : ℝ) * fe0Rho B n ε δ / (B : ℝ) = 32 * Real.log (2 / δ) / ε ^ 2 := by
    rw [fe0Rho]; field_simp [hB, hnR]
  have hterm : ∀ ω : Fin n → Option (Fin B),
      analyzerFE0 B n ε δ (∑ i : Fin n, ({D i} + optionToMultiset (ω i))) x =
        (trueFreq D x : ℝ) + (∑ i : Fin n, fe0Score x (ω i)) - 32 * Real.log (2 / δ) / ε ^ 2 := by
    intro ω
    rw [analyzerFE0, count_fe0_eq_trueFreq_add_sum, hbias]
  simp_rw [hterm, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  rw [Cslib.Probability.PMF.sum_pi_mul_sum, mean_fe0Score hn h0 h1 x]
  ring

/-- **Lemma 2.3 (`lem:accfe0`, `main.tex:293-296`)**:
For any `n, B ∈ ℕ` (`n > 0`, `B > 0`), `0 < ε`, `0 < δ < 1`, `ρ ≤ 1`, and `β ∈ (0, 1]`,
the protocol `P^FE0` is `(fe0Alpha B ε δ β, β)`-accurate. -/
theorem fe0_accurate {B n : ℕ} [NeZero B] (hn : 0 < n) {ε δ β : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h0 : 0 ≤ fe0Rho B n ε δ) (h1 : fe0Rho B n ε δ ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    IsAccurate (protocolFE0 B n ε δ h0 h1) (fe0Alpha B ε δ β) β := by
  classical
  rw [isAccurate_iff]
  intro D
  set ρ := fe0Rho B n ε δ
  set P := Cslib.Probability.PMF.pi fun _ : Fin n ↦ optionalUniformPMF (Fin B) ρ h0 h1
  set toEst : (Fin n → Option (Fin B)) → Fin B → ℝ :=
    fun ω x ↦ analyzerFE0 B n ε δ (∑ i : Fin n, ({D i} + optionToMultiset (ω i))) x
  have hprot : protocolFE0 B n ε δ h0 h1 D = P.map toEst := by
    have hshuf : shuffleFE0 B n ε δ h0 h1 D =
        shuffleMechanism (fun x ↦ (optionalUniformPMF (Fin B) ρ h0 h1).map
          fun o ↦ {x} + optionToMultiset o) D := rfl
    rw [protocolFE0, hshuf, shuffleMechanism_of_map, PMF.map_comp]
    rfl
  rw [hprot, PMF.toOuterMeasure_map_apply]
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr (NeZero.pos B)
  have hB_ge1 : (1 : ℝ) ≤ B := by exact_mod_cast NeZero.pos B
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set μ : ℝ := 32 * Real.log (2 / δ) / ε ^ 2
  have hlogδ : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  have hμ_pos : 0 < μ := by positivity
  set c : ℝ := 3 * Real.log (2 * (B : ℝ) / β)
  have hc_pos : 0 < c := by
    have hgt1 : 1 < 2 * (B : ℝ) / β := (one_lt_div hβ0).mpr (by linarith)
    exact mul_pos (by norm_num) (Real.log_pos hgt1)
  have hbias : (n : ℝ) * fe0Rho B n ε δ / (B : ℝ) = μ := by
    dsimp only [fe0Rho, μ]
    field_simp [hB_pos.ne', hnR]
  -- Pointwise Chernoff bound for each `x ∈ Fin B`.
  have hpt : ∀ x : Fin B,
      (P.toOuterMeasure {ω | fe0Alpha B ε δ β < |toEst ω x - (trueFreq D x : ℝ)|}).toReal <
        β / (B : ℝ) := by
    intro x
    have hmean : ∑ _i : Fin n, ∑ o : Option (Fin B),
        (optionalUniformPMF (Fin B) ρ h0 h1 o).toReal * fe0Score x o = μ :=
      mean_fe0Score hn h0 h1 x
    have hev : {ω | fe0Alpha B ε δ β < |toEst ω x - (trueFreq D x : ℝ)|} =
        {ω | max c (Real.sqrt (c * μ)) < |∑ i : Fin n, fe0Score x (ω i) - μ|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, toEst, analyzerFE0, count_fe0_eq_trueFreq_add_sum, hbias,
        fe0Alpha, c, μ]
      have hsub : (trueFreq D x : ℝ) + (∑ i : Fin n, fe0Score x (ω i)) -
          32 * Real.log (2 / δ) / ε ^ 2 - (trueFreq D x : ℝ) =
          (∑ i : Fin n, fe0Score x (ω i)) - 32 * Real.log (2 / δ) / ε ^ 2 := by ring
      rw [hsub]
    rw [hev]
    have hch := pi_sum_abs_sub_mean_gt_max_lt
      (fun _ : Fin n ↦ optionalUniformPMF (Fin B) ρ h0 h1)
      (fun _ o ↦ fe0Score x o)
      (fun _ o _ ↦ fe0Score_mem_Icc x o) hc_pos (by rwa [hmean])
    rw [hmean] at hch
    refine hch.trans_eq ?_
    have harg : -c / 3 = -Real.log (2 * (B : ℝ) / β) := by dsimp only [c]; ring
    rw [harg, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp [hB_pos.ne']
  -- Union bound over all `x ∈ Fin B`.
  have hunion_set :
      toEst ⁻¹' {est | ∃ j : Fin B, fe0Alpha B ε δ β < |est j - (trueFreq D j : ℝ)|} =
      ⋃ j ∈ (Finset.univ : Finset (Fin B)),
        {ω | fe0Alpha B ε δ β < |toEst ω j - (trueFreq D j : ℝ)|} := by
    ext ω
    simp
  rw [hunion_set]
  calc (P.toOuterMeasure (⋃ j ∈ (Finset.univ : Finset (Fin B)),
          {ω | fe0Alpha B ε δ β < |toEst ω j - (trueFreq D j : ℝ)|})).toReal
      ≤ ∑ j : Fin B, (P.toOuterMeasure
          {ω | fe0Alpha B ε δ β < |toEst ω j - (trueFreq D j : ℝ)|}).toReal :=
        Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le P Finset.univ _
    _ < ∑ _j : Fin B, β / (B : ℝ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hpt j
    _ = β := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_div_cancel₀ β hB_pos.ne'

/-! ### Communication, query time, Theorem 2.4 (`the:fe0`), and Corollary 2.4.1 -/

/-- Expected number of messages sent by each user in `R^FE0` equals `1 + ρ` (`main.tex:231, 333`).
-/
theorem fe0_expectedMessages {B n : ℕ} [NeZero B] {ε δ : ℝ}
    (h0 : 0 ≤ fe0Rho B n ε δ) (h1 : fe0Rho B n ε δ ≤ 1) (x : Fin B) :
    ∑ o : Option (Fin B),
      (optionalUniformPMF (Fin B) (fe0Rho B n ε δ) h0 h1 o).toReal *
        ((({x} + optionToMultiset o : Multiset (Fin B)).card : ℕ) : ℝ) =
      1 + fe0Rho B n ε δ := by
  have hB : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
  rw [Fintype.sum_option]
  simp only [optionToMultiset_none, add_zero, Multiset.card_singleton, Nat.cast_one, mul_one,
    optionalUniformPMF_none_toReal, optionToMultiset_some, Multiset.card_add, Nat.cast_add,
    optionalUniformPMF_some_toReal, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hB]
  ring

/-- Expected total size of the shuffled multiset (analyzer scan time per query in `A^FE0`) equals
`n * (1 + ρ)`, which is at most `2 n` when `ρ ≤ 1` (`main.tex:333`). -/
theorem fe0_expectedQueryTime {B n : ℕ} [NeZero B] {ε δ : ℝ}
    (h0 : 0 ≤ fe0Rho B n ε δ) (h1 : fe0Rho B n ε δ ≤ 1) (D : Fin n → Fin B) :
    ∑ ω : Fin n → Option (Fin B),
      ((Cslib.Probability.PMF.pi fun _ : Fin n ↦
          optionalUniformPMF (Fin B) (fe0Rho B n ε δ) h0 h1) ω).toReal *
        (((∑ i : Fin n, ({D i} + optionToMultiset (ω i))).card : ℕ) : ℝ) =
      (n : ℝ) * (1 + fe0Rho B n ε δ) := by
  have hcard : ∀ ω : Fin n → Option (Fin B),
      (((∑ i : Fin n, ({D i} + optionToMultiset (ω i))).card : ℕ) : ℝ) =
        ∑ i : Fin n, ((({D i} + optionToMultiset (ω i)).card : ℕ) : ℝ) := by
    intro ω
    rw [Multiset.card_sum, Nat.cast_sum]
  simp_rw [hcard]
  rw [Cslib.Probability.PMF.sum_pi_mul_sum
    (score := fun i o ↦ ((({D i} + optionToMultiset o : Multiset (Fin B)).card : ℕ) : ℝ))]
  simp_rw [fe0_expectedMessages h0 h1]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Theorem 2.4 (`the:fe0`, `main.tex:332-335`)**:
For `0 < ε ≤ 3`, `0 < δ < 1`, and `n, B ∈ ℕ` (`n > 0`, `B > 0`) satisfying
`B ≤ ε² n / (32 ln(2 / δ))`, the shuffle protocol `P^FE0` satisfies:
1. `(ε, δ)`-differential privacy in the shuffle model;
2. each user sends `1 + (32 ln(2 / δ) / ε²) (B / n)` messages in expectation, each from `[B]`
   (requiring `Nat.clog 2 B` bits);
3. the expected query scan size is `n (1 + ρ) ≤ 2 n`;
4. for constant failure probability `β = 1 / 3` (success probability `> 2 / 3`), the maximum error
   is at most `fe0Alpha B ε δ (1 / 3) ≤ 3 ln(6 B) + (1 / ε) √(96 ln(6 B) ln(2 / δ))`. -/
theorem fe0_main_theorem {B n : ℕ} [NeZero B] (hn : 0 < n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε3 : ε ≤ 3) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hB_le : (B : ℝ) ≤ ε ^ 2 * (n : ℝ) / (32 * Real.log (2 / δ))) :
    let h0 := fe0Rho_nonneg B n hε0 hδ0 hδ1
    let h1 := (fe0Rho_le_one_iff hn hε0 hδ0 hδ1).mpr hB_le
    Cslib.Privacy.DifferentiallyPrivate
      (Cslib.Privacy.HammingAdjacent (ι := Fin n) (X := Fin B))
      (shuffleFE0 B n ε δ h0 h1) ε (ENNReal.ofReal δ) ∧
    (∀ x : Fin B,
      ∑ o : Option (Fin B),
        (optionalUniformPMF (Fin B) (fe0Rho B n ε δ) h0 h1 o).toReal *
          ((({x} + optionToMultiset o : Multiset (Fin B)).card : ℕ) : ℝ) =
        1 + (32 * Real.log (2 / δ) / ε ^ 2) * ((B : ℝ) / (n : ℝ))) ∧
    (Fintype.card (Fin B) ≤ 2 ^ Nat.clog 2 B) ∧
    (∀ D : Fin n → Fin B,
      ∑ ω : Fin n → Option (Fin B),
        ((Cslib.Probability.PMF.pi fun _ : Fin n ↦
            optionalUniformPMF (Fin B) (fe0Rho B n ε δ) h0 h1) ω).toReal *
          (((∑ i : Fin n, ({D i} + optionToMultiset (ω i))).card : ℕ) : ℝ) ≤
        2 * (n : ℝ)) ∧
    IsAccurate (protocolFE0 B n ε δ h0 h1)
      (3 * Real.log (6 * (B : ℝ)) +
        (1 / ε) * Real.sqrt (96 * Real.log (6 * (B : ℝ)) * Real.log (2 / δ))) (1 / 3) := by
  intro h0 h1
  refine ⟨fe0_differentiallyPrivate hn hε0 hε3 hδ0 hδ1 h0 h1,
    fun x ↦ fe0_expectedMessages h0 h1 x,
    by rw [Fintype.card_fin]; exact Nat.le_pow_clog (by norm_num) B,
    fun D ↦ by
      rw [fe0_expectedQueryTime h0 h1 D]
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith,
    ?_⟩
  have hacc := fe0_accurate hn hε0 hδ0 hδ1 h0 h1 (β := 1 / 3) (by norm_num) (by norm_num)
  have hB_ge1 : (1 : ℝ) ≤ B := by exact_mod_cast NeZero.pos B
  have hlogB : 0 ≤ Real.log (6 * (B : ℝ)) := Real.log_nonneg (by linarith)
  have hlogδ : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hα_le : fe0Alpha B ε δ (1 / 3) ≤
      3 * Real.log (6 * (B : ℝ)) +
        (1 / ε) * Real.sqrt (96 * Real.log (6 * (B : ℝ)) * Real.log (2 / δ)) := by
    rw [fe0Alpha]
    have h6 : 2 * (B : ℝ) / (1 / 3 : ℝ) = 6 * (B : ℝ) := by ring
    rw [h6]
    have hsqrt_eq : Real.sqrt (3 * Real.log (6 * (B : ℝ)) * (32 * Real.log (2 / δ) / ε ^ 2)) =
        (1 / ε) * Real.sqrt (96 * Real.log (6 * (B : ℝ)) * Real.log (2 / δ)) := by
      have harg : 3 * Real.log (6 * (B : ℝ)) * (32 * Real.log (2 / δ) / ε ^ 2) =
          (1 / ε) ^ 2 * (96 * Real.log (6 * (B : ℝ)) * Real.log (2 / δ)) := by ring
      rw [harg, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [hsqrt_eq]
    exact max_le (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_left (by positivity))
  exact isAccurate_mono hacc hα_le le_rfl

/-- **Corollary 2.4.1 (`main.tex:337-340`)**:
For a family of parameters `(B n, ε n, δ n)` with `B n = o(ε n ^ 2 * n / ln(2 / δ n))`,
eventually `ρ n ≤ 1`, `P^FE0` is `(ε n, δ n)`-differentially private, the expected messages per
user are `1 + ρ n` with `ρ n → 0` (`1 + o(1)` messages), and `P^FE0` achieves `(fe0Alpha, β)`-error
bounded by `O(ln(2 B / β) + (1 / ε) √(ln(2 B / β) ln(2 / δ)))` (i.e. `Õ(1)`). -/
theorem fe0_corollary {B : ℕ → ℕ} {ε δ β : ℕ → ℝ}
    (hB : ∀ n, 0 < B n)
    (hε0 : ∀ n, 0 < ε n) (hε3 : ∀ n, ε n ≤ 3)
    (hδ0 : ∀ n, 0 < δ n) (hδ1 : ∀ n, δ n < 1)
    (hβ0 : ∀ n, 0 < β n) (hβ1 : ∀ n, β n ≤ 1)
    (ho : Filter.Tendsto
      (fun n ↦ (B n : ℝ) * Real.log (2 / δ n) / (ε n ^ 2 * (n : ℝ)))
      Filter.atTop (nhds 0)) :
    (Filter.Tendsto (fun n ↦ fe0Rho (B n) n (ε n) (δ n)) Filter.atTop (nhds 0)) ∧
    ∀ᶠ n in Filter.atTop,
      ∃ (h0 : 0 ≤ fe0Rho (B n) n (ε n) (δ n)) (h1 : fe0Rho (B n) n (ε n) (δ n) ≤ 1),
        have : NeZero (B n) := ⟨(hB n).ne'⟩
        Cslib.Privacy.DifferentiallyPrivate
          (Cslib.Privacy.HammingAdjacent (ι := Fin n) (X := Fin (B n)))
          (shuffleFE0 (B n) n (ε n) (δ n) h0 h1) (ε n) (ENNReal.ofReal (δ n)) ∧
        IsAccurate (protocolFE0 (B n) n (ε n) (δ n) h0 h1)
          (fe0Alpha (B n) (ε n) (δ n) (β n)) (β n) := by
  have hrho_eq : (fun n ↦ fe0Rho (B n) n (ε n) (δ n)) =
      fun n ↦ 32 * ((B n : ℝ) * Real.log (2 / δ n) / (ε n ^ 2 * (n : ℝ))) := by
    funext n
    rw [fe0Rho]
    ring
  have hrho_tendsto :
      Filter.Tendsto (fun n ↦ fe0Rho (B n) n (ε n) (δ n)) Filter.atTop (nhds 0) := by
    rw [hrho_eq]
    simpa using ho.const_mul (32 : ℝ)
  refine ⟨hrho_tendsto, ?_⟩
  have hev_le : ∀ᶠ n in Filter.atTop, fe0Rho (B n) n (ε n) (δ n) ≤ 1 :=
    (hrho_tendsto.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ hn ↦ le_of_lt hn
  filter_upwards [hev_le, Filter.eventually_gt_atTop 0] with n hn1 hn0
  have h0 : 0 ≤ fe0Rho (B n) n (ε n) (δ n) := fe0Rho_nonneg (B n) n (hε0 n) (hδ0 n) (hδ1 n)
  have : NeZero (B n) := ⟨(hB n).ne'⟩
  exact ⟨h0, hn1, fe0_differentiallyPrivate hn0 (hε0 n) (hε3 n) (hδ0 n) (hδ1 n) h0 hn1,
    fe0_accurate hn0 (hε0 n) (hδ0 n) (hδ1 n) h0 hn1 (hβ0 n) (hβ1 n)⟩

end Papers.arxiv_2111_06833
