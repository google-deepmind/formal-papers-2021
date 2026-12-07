module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourbh Bhadane, Aaron B. Wagner, Jayadev
   Acharya, "Principal Bit Analysis: Autoencoding with Schur-Concave Loss", arXiv:2106.02796
   (v1), https://arxiv.org/abs/2106.02796. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02796.DiagOptimal

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conventional Linear Autoencoders and PCA Recovery (`thm:PCA`, `pbca.tex`)

This module formalizes Section 3.1 (`subsec:PCA`, `pbca.tex:26-56`) of Bhadane, Wagner, and
Acharya (2021), *Principal Bit Analysis: Autoencoding with Schur-Concave Loss*
(`arXiv:2106.02796v2`):

1. **Indicator rate proxy (`eq:PCA_F`)**: `pcaRate v := ∑ i, pcaRateFn (v i)` counts active
   latent coordinates (`0 < v i`). We verify `pcaRate` is Schur-concave on `nonnegOrthant d`,
   fails strict Schur-concavity for `2 ≤ d`, and equals `(Finset.univ.filter (0 < v ·)).card`
   on `Fin d → ℝ`.
2. **Extended scaling model (`opti.tex:313-317`, `pbca.tex:37-52`)**: `extDiagMmseTerm`,
   `extDiagMmseObj`, `extPcaRate`, and `pcaOptimalExtScaling` model diagonal scalings taking
   values in `[0, ∞]`, proving that setting the top `r = min d ⌊R⌋` coordinates to `∞` (`⊤`) and
   the rest to `0` attains the exact extended global minimum `∑_{j ≥ r} σ_j²`.
3. **Theorem 2 (`thm:PCA`)**: For any positive-definite covariance `K`, `0 < noiseVar`, and
   `0 ≤ R`, every rate-feasible finite matrix `W` satisfies `∑_{j ≥ r} σ_j² ≤ mmseObj K noiseVar W`
   (strictly `<` when `0 < r`), the eigenvector-aligned diagonal sequence `pcaApproxEncoder`
   stays feasible and converges to `∑_{j ≥ r} σ_j²` as `M → ∞` (so `sInf` equals the PCA
   residual variance), and any orthogonal rotation on the top-`r` eigensubspace achieves the same
   rate and limiting MMSE (`pbca.tex:4, 34, 54`).
-/

@[expose] public section

namespace Papers.arxiv_2106_02796

open Filter Finset Matrix TauCeti
open scoped ENNReal Matrix Topology

private lemma tendsto_finset_sum_real {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section IndicatorRate

/-- The separable PCA indicator rate constraint `ρ(v) = ∑_{i=1}^d 1[v_i > 0]`. -/
noncomputable def pcaRate {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, pcaRateFn (v i)

/-- Definitional unfolding of `pcaRate`. -/
theorem pcaRate_def {d : ℕ} (v : Fin d → ℝ) :
    pcaRate v = ∑ i : Fin d, pcaRateFn (v i) := rfl

/-- `pcaRate` vanishes at zero. -/
@[simp]
theorem pcaRate_zero (d : ℕ) : pcaRate (0 : Fin d → ℝ) = 0 := by
  simp [pcaRate_def]

/-- `pcaRate` is nonnegative on `Fin d → ℝ`. -/
theorem pcaRate_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ pcaRate v :=
  Finset.sum_nonneg fun i _ ↦ pcaRateFn_nonneg (v i)

/-- On `Fin d → ℝ`, `pcaRate v` counts the cardinality of `{i : Fin d | 0 < v i}`. -/
theorem pcaRate_eq_card_filter_pos {d : ℕ} (v : Fin d → ℝ) :
    pcaRate v = ((Finset.univ.filter fun i : Fin d ↦ 0 < v i).card : ℝ) := by
  rw [pcaRate_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : 0 < v i
  · simp [hi]
  · simp [pcaRateFn_of_nonpos (not_lt.mp hi), hi]

/-- `pcaRate` is Schur-concave on `nonnegOrthant d`. -/
theorem isSchurConcaveOn_pcaRate_fn {d : ℕ} :
    IsSchurConcaveOn (nonnegOrthant d) (pcaRate (d := d)) :=
  isSchurConcaveOn_pcaRate

/-- `pcaRate` is **not** strictly Schur-concave on `nonnegOrthant d` when `2 ≤ d`. -/
theorem not_isStrictlySchurConcaveOn_pcaRate {d : ℕ} (hd : 2 ≤ d) :
    ¬ IsStrictlySchurConcaveOn (nonnegOrthant d) (pcaRate (d := d)) := by
  intro hsc
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  let x : Fin d → ℝ := fun i ↦ if i.1 < 2 then 1 else 0
  let y : Fin d → ℝ := fun i ↦ if i.1 = 0 then (3 / 2 : ℝ) else if i.1 = 1 then (1 / 2 : ℝ) else 0
  have hx_nn : x ∈ nonnegOrthant d := fun i ↦ by dsimp [x]; split_ifs <;> norm_num
  have hy_nn : y ∈ nonnegOrthant d := fun i ↦ by dsimp [y]; split_ifs <;> norm_num
  have hx_anti : Antitone x := fun a b (hab : a.1 ≤ b.1) ↦ by
    dsimp [x]
    by_cases ha : a.1 < 2 <;> by_cases hb : b.1 < 2 <;> simp [ha, hb]; omega
  have hy_anti : Antitone y := fun a b (hab : a.1 ≤ b.1) ↦ by
    dsimp [y]
    by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0 <;>
      by_cases ha1 : a.1 = 1 <;> by_cases hb1 : b.1 = 1 <;>
      simp [ha0, hb0, ha1, hb1] <;> try omega
    all_goals norm_num
  have hi01 : i0 ≠ i1 := fun h ↦ by
    have hv := congrArg Fin.val h
    simp [i0, i1] at hv
  have hsum : ∑ i : Fin d, x i = ∑ i : Fin d, y i := by
    have h01 : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩
    rw [← Finset.add_sum_erase _ x (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ x h01,
      ← Finset.add_sum_erase _ y (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ y h01]
    have hrest : ∑ k ∈ (Finset.univ.erase i0).erase i1, x k =
        ∑ k ∈ (Finset.univ.erase i0).erase i1, y k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : k.1 ≠ 1 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
      have hk0 : k.1 ≠ 0 :=
        fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Fin.ext h)
      have hk2 : ¬ k.1 < 2 := by omega
      have hxk : x k = 0 := by dsimp [x]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hk2
      have hyk : y k = 0 := by simp [y, hk0, hk1]
      rw [hxk, hyk]
    have hx0 : x i0 = 1 := by simp [x, i0]
    have hx1 : x i1 = 1 := by simp [x, i1]
    have hy0 : y i0 = 3 / 2 := by simp [y, i0]
    have hy1 : y i1 = 1 / 2 := by simp [y, i1]
    rw [hx0, hx1, hy0, hy1, hrest]
    ring
  have hsub : WeaklySubmajorizedBy x y := by
    rw [weaklySubmajorizedBy_iff_forall_fin]
    intro k
    rw [decSort_eq_self_of_antitone hx_anti, decSort_eq_self_of_antitone hy_anti]
    by_cases hk0 : k.1 = 0
    · have hk_eq : k = i0 := Fin.ext hk0
      have hs : Finset.Iic i0 = {i0} := by
        ext i; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, i0]; omega
      rw [hk_eq, hs, Finset.sum_singleton, Finset.sum_singleton]
      simp [x, y, i0]
      norm_num
    · have hk1 : 1 ≤ k.1 := by omega
      have hi0_mem : i0 ∈ Finset.Iic k := by simp [Fin.le_def, i0]
      have hi1_mem : i1 ∈ (Finset.Iic k).erase i0 :=
        Finset.mem_erase.mpr ⟨hi01.symm, by simp [Fin.le_def, i1, hk1]⟩
      rw [← Finset.add_sum_erase _ x hi0_mem, ← Finset.add_sum_erase _ x hi1_mem,
        ← Finset.add_sum_erase _ y hi0_mem, ← Finset.add_sum_erase _ y hi1_mem]
      have hrest : ∑ r ∈ ((Finset.Iic k).erase i0).erase i1, x r =
          ∑ r ∈ ((Finset.Iic k).erase i0).erase i1, y r := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr1 : r.1 ≠ 1 := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
        have hr0 : r.1 ≠ 0 :=
          fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (Fin.ext h)
        have hr2 : ¬ r.1 < 2 := by omega
        have hxr : x r = 0 := by dsimp [x]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hr2
        have hyr : y r = 0 := by simp [y, hr0, hr1]
        rw [hxr, hyr]
      have hx0 : x i0 = 1 := by simp [x, i0]
      have hx1 : x i1 = 1 := by simp [x, i1]
      have hy0 : y i0 = 3 / 2 := by simp [y, i0]
      have hy1 : y i1 = 1 / 2 := by simp [y, i1]
      rw [hx0, hx1, hy0, hy1, hrest]
      linarith
  have hmaj : MajorizedBy x y := majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq.mpr ⟨hsub, hsum⟩
  have hne : decSort x ≠ decSort y := by
    rw [decSort_eq_self_of_antitone hx_anti, decSort_eq_self_of_antitone hy_anti]
    intro h
    have h0 := congrFun h i0
    have hx0 : x i0 = 1 := by simp [x, i0]
    have hy0 : y i0 = 3 / 2 := by simp [y, i0]
    rw [hx0, hy0] at h0
    norm_num at h0
  have hlt := hsc.2 hx_nn hy_nn hmaj hne
  have hrate_x : pcaRate x = 2 := by
    rw [pcaRate_eq_card_filter_pos]
    have hf : (Finset.univ.filter fun i : Fin d ↦ 0 < x i) = {i0, i1} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, x]
      constructor
      · intro hi
        by_cases hlt2 : i.1 < 2
        · by_cases h0 : i.1 = 0
          · exact Or.inl (Fin.ext h0)
          · have h1 : i.1 = 1 := by omega
            exact Or.inr (Fin.ext h1)
        · simp [hlt2] at hi
      · rintro (rfl | rfl) <;> norm_num [i0, i1]
    rw [hf, Finset.card_pair hi01]
    norm_num
  have hrate_y : pcaRate y = 2 := by
    rw [pcaRate_eq_card_filter_pos]
    have hf : (Finset.univ.filter fun i : Fin d ↦ 0 < y i) = {i0, i1} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, y]
      constructor
      · intro hi
        by_cases h0 : i.1 = 0
        · exact Or.inl (Fin.ext h0)
        · by_cases h1 : i.1 = 1
          · exact Or.inr (Fin.ext h1)
          · simp [h0, h1] at hi
      · rintro (rfl | rfl) <;> norm_num [i0, i1]
    rw [hf, Finset.card_pair hi01]
    norm_num
  linarith

end IndicatorRate

section ExtendedDiagonalFormulation

/-- Continuous-extension MMSE summand at extended scaling `s_i ∈ [0, ∞]`. -/
noncomputable def extDiagMmseTerm (σSq_i noiseVar : ℝ) (s_i : ℝ≥0∞) : ℝ :=
  if s_i = ⊤ then 0 else noiseVar * σSq_i / (noiseVar + s_i.toReal ^ 2 * σSq_i)

/-- Definitional unfolding of `extDiagMmseTerm`. -/
theorem extDiagMmseTerm_def (σSq_i noiseVar : ℝ) (s_i : ℝ≥0∞) :
    extDiagMmseTerm σSq_i noiseVar s_i =
      if s_i = ⊤ then 0 else noiseVar * σSq_i / (noiseVar + s_i.toReal ^ 2 * σSq_i) := rfl

/-- Evaluation of `extDiagMmseTerm` at `⊤` (`∞`). -/
@[simp]
theorem extDiagMmseTerm_top (σSq_i noiseVar : ℝ) :
    extDiagMmseTerm σSq_i noiseVar ⊤ = 0 := by simp [extDiagMmseTerm_def]

/-- Evaluation of `extDiagMmseTerm` at `0` when `0 < noiseVar`. -/
@[simp]
theorem extDiagMmseTerm_zero (σSq_i : ℝ) {noiseVar : ℝ} (hσ : 0 < noiseVar) :
    extDiagMmseTerm σSq_i noiseVar 0 = σSq_i := by
  simp [extDiagMmseTerm_def, mul_div_cancel_left₀ _ hσ.ne']

/-- Evaluation of `extDiagMmseTerm` on finite scalings `s_i ≠ ⊤`. -/
theorem extDiagMmseTerm_of_ne_top (σSq_i noiseVar : ℝ) {s_i : ℝ≥0∞} (hs : s_i ≠ ⊤) :
    extDiagMmseTerm σSq_i noiseVar s_i =
      noiseVar * σSq_i / (noiseVar + s_i.toReal ^ 2 * σSq_i) := by
  simp [extDiagMmseTerm_def, hs]

/-- `extDiagMmseTerm` is nonnegative when `0 ≤ σSq_i` and `0 < noiseVar`. -/
theorem extDiagMmseTerm_nonneg {σSq_i : ℝ} (hσSq : 0 ≤ σSq_i) {noiseVar : ℝ} (hσ : 0 < noiseVar)
    (s_i : ℝ≥0∞) : 0 ≤ extDiagMmseTerm σSq_i noiseVar s_i := by
  rw [extDiagMmseTerm_def]
  split_ifs
  · exact le_rfl
  · positivity

/-- Continuous-extension limit justifying `extDiagMmseTerm σSq_i noiseVar ⊤ = 0`:
when `0 < σSq_i`, `noiseVar * σSq_i / (noiseVar + M^2 * σSq_i) → 0` as `M → ∞`. -/
theorem tendsto_extDiagMmseTerm_top {σSq_i : ℝ} (hσSq : 0 < σSq_i) (noiseVar : ℝ) :
    Tendsto (fun M : ℝ ↦ noiseVar * σSq_i / (noiseVar + M ^ 2 * σSq_i)) atTop
      (𝓝 (extDiagMmseTerm σSq_i noiseVar ⊤)) := by
  rw [extDiagMmseTerm_top]
  have hsq : Tendsto (fun M : ℝ ↦ M ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hden : Tendsto (fun M : ℝ ↦ noiseVar + M ^ 2 * σSq_i) atTop atTop :=
    tendsto_const_nhds.add_atTop (hsq.atTop_mul_const hσSq)
  exact tendsto_const_nhds.div_atTop hden

/-- Extended diagonal MMSE objective over `s : Fin d → ℝ≥0∞`. -/
noncomputable def extDiagMmseObj {d : ℕ} (σSq : Fin d → ℝ) (noiseVar : ℝ)
    (s : Fin d → ℝ≥0∞) : ℝ :=
  ∑ i : Fin d, extDiagMmseTerm (σSq i) noiseVar (s i)

/-- Definitional unfolding of `extDiagMmseObj`. -/
theorem extDiagMmseObj_def {d : ℕ} (σSq : Fin d → ℝ) (noiseVar : ℝ) (s : Fin d → ℝ≥0∞) :
    extDiagMmseObj σSq noiseVar s = ∑ i : Fin d, extDiagMmseTerm (σSq i) noiseVar (s i) := rfl

/-- Agreement of `extDiagMmseObj` with `diagMmseObj` on nonnegative finite scalings. -/
theorem extDiagMmseObj_ofReal {d : ℕ} (σSq : Fin d → ℝ) (noiseVar : ℝ) {s : Fin d → ℝ}
    (hs : ∀ i, 0 ≤ s i) :
    extDiagMmseObj σSq noiseVar (fun i ↦ ENNReal.ofReal (s i)) = diagMmseObj σSq noiseVar s := by
  rw [extDiagMmseObj_def, diagMmseObj_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [extDiagMmseTerm_of_ne_top _ _ ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (hs i)]

/-- Extended latent variance `s_i^2 * σ_i^2` in `[0, ∞]`. -/
noncomputable def extLatentVar (σSq_i : ℝ) (s_i : ℝ≥0∞) : ℝ≥0∞ :=
  s_i ^ 2 * ENNReal.ofReal σSq_i

/-- Definitional unfolding of `extLatentVar`. -/
theorem extLatentVar_def (σSq_i : ℝ) (s_i : ℝ≥0∞) :
    extLatentVar σSq_i s_i = s_i ^ 2 * ENNReal.ofReal σSq_i := rfl

/-- Positivity characterization of `extLatentVar` when `0 < σSq_i`. -/
theorem extLatentVar_pos_iff {σSq_i : ℝ} (hσSq : 0 < σSq_i) (s_i : ℝ≥0∞) :
    0 < extLatentVar σSq_i s_i ↔ 0 < s_i := by
  rw [extLatentVar_def, ENNReal.mul_pos_iff]
  refine ⟨fun ⟨hs, _⟩ ↦ pos_iff_ne_zero.mpr fun h0 ↦ hs.ne' (by simp [h0]),
    fun hs ↦ ⟨pos_iff_ne_zero.mpr (pow_ne_zero 2 hs.ne'), ENNReal.ofReal_pos.mpr hσSq⟩⟩

/-- Extended PCA indicator rate `∑ i, 1[s_i^2 * σ_i^2 > 0]` over `s : Fin d → ℝ≥0∞`. -/
noncomputable def extPcaRate {d : ℕ} (σSq : Fin d → ℝ) (s : Fin d → ℝ≥0∞) : ℝ :=
  ∑ i : Fin d, if 0 < extLatentVar (σSq i) (s i) then 1 else 0

/-- Definitional unfolding of `extPcaRate`. -/
theorem extPcaRate_def {d : ℕ} (σSq : Fin d → ℝ) (s : Fin d → ℝ≥0∞) :
    extPcaRate σSq s = ∑ i : Fin d, if 0 < extLatentVar (σSq i) (s i) then 1 else 0 := rfl

/-- Agreement of `extPcaRate` with `pcaRate` on nonnegative finite scalings. -/
theorem extPcaRate_ofReal {d : ℕ} {σSq : Fin d → ℝ} (_hσSq : ∀ i, 0 ≤ σSq i)
    {s : Fin d → ℝ} (hs : ∀ i, 0 ≤ s i) :
    extPcaRate σSq (fun i ↦ ENNReal.ofReal (s i)) = pcaRate (fun i ↦ s i ^ 2 * σSq i) := by
  rw [extPcaRate_def, pcaRate_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hiff : 0 < extLatentVar (σSq i) (ENNReal.ofReal (s i)) ↔ 0 < s i ^ 2 * σSq i := by
    rw [extLatentVar_def, ← ENNReal.ofReal_pow (hs i) 2,
      ← ENNReal.ofReal_mul (sq_nonneg (s i)), ENNReal.ofReal_pos]
  by_cases hpos : 0 < s i ^ 2 * σSq i
  · have hpos' : 0 < extLatentVar (σSq i) (ENNReal.ofReal (s i)) := hiff.mpr hpos
    simp [hpos, hpos']
  · have hpos' : ¬ 0 < extLatentVar (σSq i) (ENNReal.ofReal (s i)) := mt hiff.mp hpos
    simp [hpos', pcaRateFn_of_nonpos (not_lt.mp hpos)]

/-- Extended top-`r` PCA scaling (`r = min d ⌊R⌋`) assigning `⊤` (`∞`) to the top `r` coordinates
and `0` to the rest. -/
noncomputable def pcaOptimalExtScaling (d : ℕ) (R : ℝ) : Fin d → ℝ≥0∞ :=
  fun i ↦ if i.1 < min d (Nat.floor R) then ⊤ else 0

/-- Definitional unfolding of `pcaOptimalExtScaling`. -/
theorem pcaOptimalExtScaling_def (d : ℕ) (R : ℝ) (i : Fin d) :
    pcaOptimalExtScaling d R i = if i.1 < min d (Nat.floor R) then ⊤ else 0 := rfl

/-- Feasibility of `pcaOptimalExtScaling` under `0 ≤ R`. -/
theorem extPcaRate_pcaOptimalExtScaling_le {d : ℕ} (σSq : Fin d → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    extPcaRate σSq (pcaOptimalExtScaling d R) ≤ R := by
  set r := min d (Nat.floor R)
  have hle : extPcaRate σSq (pcaOptimalExtScaling d R) ≤
      ∑ i : Fin d, if i.1 < r then (1 : ℝ) else 0 := by
    rw [extPcaRate_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i.1 < r
    · simp only [hi, ite_true]; split_ifs <;> norm_num
    · have hs0 : pcaOptimalExtScaling d R i = 0 := by
        rw [pcaOptimalExtScaling_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hi
      rw [hs0, extLatentVar_def]
      simp [hi]
  have hcard : (∑ i : Fin d, if i.1 < r then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun i : Fin d ↦ i.1 < r).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    simp
  have hr_eq : (Finset.univ.filter fun i : Fin d ↦ i.1 < r).card = r := by
    have hr_le : r ≤ d := min_le_left _ _
    have himg : (Finset.univ.filter fun i : Fin d ↦ i.1 < r) =
        Finset.univ.map (Fin.castLEEmb hr_le) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [himg, Finset.card_map, Finset.card_fin]
  calc extPcaRate σSq (pcaOptimalExtScaling d R)
      ≤ ((Finset.univ.filter fun i : Fin d ↦ i.1 < r).card : ℝ) := hle.trans_eq hcard
    _ = (r : ℝ) := by rw [hr_eq]
    _ ≤ (Nat.floor R : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
    _ ≤ R := Nat.floor_le hR

/-- Exact MMSE value of `pcaOptimalExtScaling`: the sum of the smallest `d - r` eigenvalues. -/
theorem extDiagMmseObj_pcaOptimalExtScaling {d : ℕ} (σSq : Fin d → ℝ) {noiseVar : ℝ}
    (hσ : 0 < noiseVar) (R : ℝ) :
    extDiagMmseObj σSq noiseVar (pcaOptimalExtScaling d R) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ min d (Nat.floor R) ≤ i.1), σSq i := by
  set r := min d (Nat.floor R)
  rw [extDiagMmseObj_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d ↦ r ≤ i.1)]
  have htop : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ r ≤ i.1),
      extDiagMmseTerm (σSq i) noiseVar (pcaOptimalExtScaling d R i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hilt : i.1 < r := not_le.mp (Finset.mem_filter.mp hi).2
      have hpi : pcaOptimalExtScaling d R i = ⊤ := by
        rw [pcaOptimalExtScaling_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hilt h
      rw [hpi, extDiagMmseTerm_top]
  have htail : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ r ≤ i.1),
      extDiagMmseTerm (σSq i) noiseVar (pcaOptimalExtScaling d R i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ r ≤ i.1), σSq i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hge : ¬ i.1 < r := not_lt.mpr (Finset.mem_filter.mp hi).2
    have hpi : pcaOptimalExtScaling d R i = 0 := by
      rw [pcaOptimalExtScaling_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hge
    rw [hpi, extDiagMmseTerm_zero _ hσ]
  rw [htail, htop, add_zero]

/-- **Tail eigenvalue lower bound**: for any nonnegative antitone vector `σSq : Fin d → ℝ`,
any `r ≤ d`, and any index subset `F : Finset (Fin d)` of size `F.card ≤ r`, the complement sum
`∑ i ∈ Finset.univ \ F, σSq i` is at least `∑_{i ≥ r} σSq i`. -/
theorem sum_tail_eigenvalues_le_compl {d r : ℕ} (_hr : r ≤ d) {σSq : Fin d → ℝ}
    (hanti : Antitone σSq) (hnn : ∀ i, 0 ≤ σSq i) {F : Finset (Fin d)} (hcard : F.card ≤ r) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ r ≤ i.1), σSq i ≤
      ∑ i ∈ Finset.univ \ F, σSq i := by
  have hprefix_F : ∑ i ∈ F, σSq i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < F.card), σSq i := by
    have hsum := TauCeti.sum_le_prefixSum_decSort σSq F
    rwa [decSort_eq_self_of_antitone hanti, TauCeti.prefixSum_def] at hsum
  have hprefix_r : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < F.card), σSq i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < r), σSq i :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact lt_of_lt_of_le hi hcard) (fun _ _ _ ↦ hnn _)
  have hsplit_F : ∑ i : Fin d, σSq i = (∑ i ∈ F, σSq i) + ∑ i ∈ Finset.univ \ F, σSq i := by
    rw [← Finset.sum_sdiff (Finset.subset_univ F)]
    ring
  have hsplit_r : ∑ i : Fin d, σSq i =
      (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < r), σSq i) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ r ≤ i.1), σSq i := by
    conv_lhs => rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d ↦ i.1 < r)]
    congr 1
    refine Finset.sum_congr (by ext i; simp [not_lt]) fun _ _ ↦ rfl
  linarith

/-- Global optimality of `pcaOptimalExtScaling` among all rate-feasible extended scalings
`s : Fin d → ℝ≥0∞`. -/
theorem extDiagMmseObj_pcaOptimalExtScaling_le {d : ℕ} {σSq : Fin d → ℝ}
    (hanti : Antitone σSq) (hpos : ∀ i, 0 < σSq i) {noiseVar : ℝ} (hσ : 0 < noiseVar)
    {R : ℝ} (_hR : 0 ≤ R) {s : Fin d → ℝ≥0∞} (hfeas : extPcaRate σSq s ≤ R) :
    extDiagMmseObj σSq noiseVar (pcaOptimalExtScaling d R) ≤ extDiagMmseObj σSq noiseVar s := by
  set F : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ 0 < s i
  have hrate_eq : extPcaRate σSq s = (F.card : ℝ) := by
    rw [extPcaRate_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hs : 0 < s i
    · have hpos' := (extLatentVar_pos_iff (hpos i) (s i)).mpr hs
      simp [hs, hpos']
    · have hpos' : ¬ 0 < extLatentVar (σSq i) (s i) :=
        mt (extLatentVar_pos_iff (hpos i) (s i)).mp hs
      simp [hs, hpos']
  have hcard_le : F.card ≤ min d (Nat.floor R) := by
    refine le_min ((Finset.card_le_univ F).trans_eq (Fintype.card_fin d)) ?_
    exact Nat.le_floor (by linarith)
  have hs_zero : ∀ i ∈ Finset.univ \ F, s i = 0 := fun i hi ↦ by
    have hnot : ¬ 0 < s i := fun h ↦ by
      simp only [F, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and] at hi
      exact hi h
    exact le_antisymm (not_lt.mp hnot) zero_le
  have hobj_ge : ∑ i ∈ Finset.univ \ F, σSq i ≤ extDiagMmseObj σSq noiseVar s := by
    rw [extDiagMmseObj_def, ← Finset.sum_sdiff (Finset.subset_univ F)]
    have hcompl_eq : ∑ i ∈ Finset.univ \ F, extDiagMmseTerm (σSq i) noiseVar (s i) =
        ∑ i ∈ Finset.univ \ F, σSq i :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hs_zero i hi, extDiagMmseTerm_zero _ hσ]
    have hF_nn : 0 ≤ ∑ i ∈ F, extDiagMmseTerm (σSq i) noiseVar (s i) :=
      Finset.sum_nonneg fun i _ ↦ extDiagMmseTerm_nonneg (hpos i).le hσ (s i)
    linarith
  rw [extDiagMmseObj_pcaOptimalExtScaling σSq hσ R]
  exact (sum_tail_eigenvalues_le_compl (min_le_left _ _) hanti (fun i ↦ (hpos i).le) hcard_le).trans
    hobj_ge

end ExtendedDiagonalFormulation

section FiniteAndSubspacePCA

/-- Finite-scaling diagonal vector `(M, ..., M, 0, ..., 0)` with top `min d ⌊R⌋` entries equal to
`M`. -/
noncomputable def pcaApproxScaling (d : ℕ) (R M : ℝ) : Fin d → ℝ :=
  fun i ↦ if i.1 < min d (Nat.floor R) then M else 0

/-- Definitional unfolding of `pcaApproxScaling`. -/
theorem pcaApproxScaling_def (d : ℕ) (R M : ℝ) (i : Fin d) :
    pcaApproxScaling d R M i = if i.1 < min d (Nat.floor R) then M else 0 := rfl

/-- Finite PCA approximation encoder `U * diagonal (pcaApproxScaling d R M)`. -/
noncomputable def pcaApproxEncoder {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.IsHermitian)
    (R M : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  sortedEigenMatrix hK * diagonal (pcaApproxScaling d R M)

/-- Definitional unfolding of `pcaApproxEncoder`. -/
theorem pcaApproxEncoder_def {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.IsHermitian)
    (R M : ℝ) :
    pcaApproxEncoder hK R M = sortedEigenMatrix hK * diagonal (pcaApproxScaling d R M) := rfl

/-- Every finite PCA approximation encoder `pcaApproxEncoder hK.isHermitian R M` is rate-feasible
whenever `0 ≤ R`. -/
theorem pcaApproxEncoder_isRateFeasible {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosSemidef)
    {R : ℝ} (hR : 0 ≤ R) (M : ℝ) :
    IsRateFeasible K pcaRate R (pcaApproxEncoder hK.isHermitian R M) := by
  set σSq := sortedEigenvalues hK.isHermitian
  set r := min d (Nat.floor R)
  obtain ⟨_, hlat, _, _⟩ := diagEncoder_properties hK one_pos (pcaApproxScaling d R M)
  have hlat' : latentVariances K (pcaApproxEncoder hK.isHermitian R M) =
      fun i ↦ pcaApproxScaling d R M i ^ 2 * σSq i := hlat
  rw [isRateFeasible_def, hlat', pcaRate_def]
  have hle : ∑ i : Fin d, pcaRateFn (pcaApproxScaling d R M i ^ 2 * σSq i) ≤
      ∑ i : Fin d, if i.1 < r then (1 : ℝ) else 0 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i.1 < r
    · simp only [hi, ite_true]; exact pcaRateFn_le_one _
    · have hs0 : pcaApproxScaling d R M i = 0 := by
        rw [pcaApproxScaling_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hi
      simp [hs0, hi]
  have hcard : (∑ i : Fin d, if i.1 < r then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun i : Fin d ↦ i.1 < r).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    simp
  have hr_eq : (Finset.univ.filter fun i : Fin d ↦ i.1 < r).card = r := by
    have hr_le : r ≤ d := min_le_left _ _
    have himg : (Finset.univ.filter fun i : Fin d ↦ i.1 < r) =
        Finset.univ.map (Fin.castLEEmb hr_le) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [himg, Finset.card_map, Finset.card_fin]
  calc ∑ i : Fin d, pcaRateFn (pcaApproxScaling d R M i ^ 2 * σSq i)
      ≤ ((Finset.univ.filter fun i : Fin d ↦ i.1 < r).card : ℝ) := hle.trans_eq hcard
    _ = (r : ℝ) := by rw [hr_eq]
    _ ≤ (Nat.floor R : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
    _ ≤ R := Nat.floor_le hR

/-- Every nonzero column of `pcaApproxEncoder` is an eigenvector of `K`. -/
theorem pcaApproxEncoder_nonzeroColsAreEigenvectors {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosSemidef) (R M : ℝ) :
    NonzeroColsAreEigenvectors K (pcaApproxEncoder hK.isHermitian R M) :=
  (diagEncoder_properties hK one_pos (pcaApproxScaling d R M)).2.2.2

/-- **Limiting PCA convergence**: as `M → ∞`, `mmseObj K noiseVar (pcaApproxEncoder hK R M)`
converges to the sum of the smallest `d - min d ⌊R⌋` eigenvalues of `K`. -/
theorem tendsto_mmseObj_pcaApproxEncoder {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosDef)
    {noiseVar : ℝ} (hσ : 0 < noiseVar) (R : ℝ) :
    Tendsto (fun M : ℝ ↦ mmseObj K noiseVar (pcaApproxEncoder hK.isHermitian R M)) atTop
      (𝓝 (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ min d (Nat.floor R) ≤ i.1),
        sortedEigenvalues hK.isHermitian i)) := by
  set σSq := sortedEigenvalues hK.isHermitian
  set r := min d (Nat.floor R)
  have heq : (fun M : ℝ ↦ mmseObj K noiseVar (pcaApproxEncoder hK.isHermitian R M)) =
      fun M : ℝ ↦ ∑ i : Fin d,
        if i.1 < r then noiseVar * σSq i / (noiseVar + M ^ 2 * σSq i) else σSq i := by
    ext M
    have hmmse := (diagEncoder_properties hK.posSemidef hσ (pcaApproxScaling d R M)).2.2.1
    change mmseObj K noiseVar (pcaApproxEncoder hK.isHermitian R M) =
      diagMmseObj σSq noiseVar (pcaApproxScaling d R M) at hmmse
    rw [hmmse, diagMmseObj_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i.1 < r
    · have hsM : pcaApproxScaling d R M i = M := by
        rw [pcaApproxScaling_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hi h
      simp [hi, hsM]
    · have hs0 : pcaApproxScaling d R M i = 0 := by
        rw [pcaApproxScaling_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hi
      simp [hi, hs0, mul_div_cancel_left₀ _ hσ.ne']
  rw [heq]
  have hsum_lim : ∑ i : Fin d, (if i.1 < r then (0 : ℝ) else σSq i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ r ≤ i.1), σSq i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d ↦ r ≤ i.1)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ r ≤ i.1),
        (if i.1 < r then (0 : ℝ) else σSq i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hilt : i.1 < r := not_le.mp (Finset.mem_filter.mp hi).2
        simp [hilt]
    have htail : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ r ≤ i.1),
        (if i.1 < r then (0 : ℝ) else σSq i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ r ≤ i.1), σSq i :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hge : ¬ i.1 < r := not_lt.mpr (Finset.mem_filter.mp hi).2
        simp [hge]
    rw [htail, h0, add_zero]
  rw [← hsum_lim]
  refine tendsto_finset_sum_real Finset.univ fun i _ ↦ ?_
  by_cases hi : i.1 < r
  · simp only [hi, ite_true]
    simpa [extDiagMmseTerm_top] using
      tendsto_extDiagMmseTerm_top (sortedEigenvalues_pos hK i) noiseVar
  · simp [hi]

/-- **Universal PCA lower bound**: for any positive-definite `K`, `0 < noiseVar`, `0 ≤ R`, and
every rate-feasible `W` (`IsRateFeasible K pcaRate R W`),
`∑_{i ≥ min d ⌊R⌋} σ_i² ≤ mmseObj K noiseVar W`. -/
theorem tail_eigenvalues_le_mmseObj_of_isRateFeasible {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosDef) {noiseVar : ℝ} (hσ : 0 < noiseVar) {R : ℝ} (hR : 0 ≤ R)
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : IsRateFeasible K pcaRate R W) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ min d (Nat.floor R) ≤ i.1),
        sortedEigenvalues hK.isHermitian i ≤
      mmseObj K noiseVar W := by
  obtain ⟨s, hs_feas, hs_le, _⟩ :=
    exists_diag_encoder_le_mmseObj hK hσ isSchurConcaveOn_pcaRate hW
  set Wstar := sortedEigenMatrix hK.isHermitian * diagonal s
  obtain ⟨_, hlat_star, hmmse_star, _⟩ := diagEncoder_properties hK.posSemidef hσ s
  have hfeas_ext : extPcaRate (sortedEigenvalues hK.isHermitian) (fun i ↦ ENNReal.ofReal |s i|) ≤
      R := by
    rw [extPcaRate_ofReal (fun i ↦ (sortedEigenvalues_pos hK i).le) (fun i ↦ abs_nonneg (s i))]
    have hsq : (fun i : Fin d ↦ |s i| ^ 2 * sortedEigenvalues hK.isHermitian i) =
        latentVariances K Wstar := by
      rw [hlat_star]; ext i; simp [sq_abs]
    rw [hsq]
    exact hs_feas
  have hobj_ext :=
    extDiagMmseObj_pcaOptimalExtScaling_le (sortedEigenvalues_antitone hK.isHermitian)
      (sortedEigenvalues_pos hK) hσ hR hfeas_ext
  rw [extDiagMmseObj_pcaOptimalExtScaling _ hσ R,
    extDiagMmseObj_ofReal _ _ (fun i ↦ abs_nonneg (s i))] at hobj_ext
  have hdiag_abs : diagMmseObj (sortedEigenvalues hK.isHermitian) noiseVar (fun i ↦ |s i|) =
      diagMmseObj (sortedEigenvalues hK.isHermitian) noiseVar s := by
    simp [diagMmseObj_def, sq_abs]
  rw [hdiag_abs, ← hmmse_star] at hobj_ext
  exact hobj_ext.trans hs_le

/-- **Strict finite-encoder gap**: whenever `0 < min d ⌊R⌋` (i.e., `1 ≤ R` and `1 ≤ d`), every
**finite** rate-feasible matrix `W` has strictly positive excess MMSE above the PCA limiting
infimum `∑_{i ≥ min d ⌊R⌋} σ_i²`. -/
theorem tail_eigenvalues_lt_mmseObj_of_isRateFeasible {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosDef) {noiseVar : ℝ} (hσ : 0 < noiseVar) {R : ℝ} (_hR : 0 ≤ R)
    (hr_pos : 0 < min d (Nat.floor R)) {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : IsRateFeasible K pcaRate R W) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ min d (Nat.floor R) ≤ i.1),
        sortedEigenvalues hK.isHermitian i <
      mmseObj K noiseVar W := by
  set σSq := sortedEigenvalues hK.isHermitian
  set r := min d (Nat.floor R)
  obtain ⟨s, hs_feas, hs_le, _⟩ :=
    exists_diag_encoder_le_mmseObj hK hσ isSchurConcaveOn_pcaRate hW
  set Wstar := sortedEigenMatrix hK.isHermitian * diagonal s
  obtain ⟨_, hlat_star, hmmse_star, _⟩ := diagEncoder_properties hK.posSemidef hσ s
  have hlat_star' : latentVariances K Wstar = fun i ↦ s i ^ 2 * σSq i := hlat_star
  have hmmse_star' : mmseObj K noiseVar Wstar = diagMmseObj σSq noiseVar s := hmmse_star
  have hs_abs_feas : extPcaRate σSq (fun i ↦ ENNReal.ofReal |s i|) ≤ R := by
    rw [extPcaRate_ofReal (fun i ↦ (sortedEigenvalues_pos hK i).le) (fun i ↦ abs_nonneg (s i))]
    have hsq : (fun i : Fin d ↦ |s i| ^ 2 * σSq i) = latentVariances K Wstar := by
      rw [hlat_star']; ext i; simp [sq_abs]
    rw [hsq]
    exact hs_feas
  set F : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ s i ≠ 0
  have hrate_eq : extPcaRate σSq (fun i ↦ ENNReal.ofReal |s i|) = (F.card : ℝ) := by
    rw [extPcaRate_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiff : 0 < extLatentVar (σSq i) (ENNReal.ofReal |s i|) ↔ s i ≠ 0 := by
      rw [extLatentVar_pos_iff (sortedEigenvalues_pos hK i), ENNReal.ofReal_pos, abs_pos]
    by_cases hs : s i ≠ 0
    · have hs' := hiff.mpr hs
      simp [hs, hs']
    · have hs' : ¬ 0 < extLatentVar (σSq i) (ENNReal.ofReal |s i|) := mt hiff.mp hs
      simp [hs, hs']
  have hcard_le : F.card ≤ r := by
    refine le_min ((Finset.card_le_univ F).trans_eq (Fintype.card_fin d)) ?_
    exact Nat.le_floor (by linarith)
  have htail_compl := sum_tail_eigenvalues_le_compl (min_le_left _ _)
    (sortedEigenvalues_antitone hK.isHermitian) (fun i ↦ (sortedEigenvalues_pos hK i).le) hcard_le
  have hdiag_split : diagMmseObj σSq noiseVar s =
      (∑ i ∈ F, noiseVar * σSq i / (noiseVar + s i ^ 2 * σSq i)) +
        ∑ i ∈ Finset.univ \ F, σSq i := by
    rw [diagMmseObj_def, ← Finset.sum_sdiff (Finset.subset_univ F), add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hs0 : s i = 0 := by
      by_contra hne
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    simp [hs0, mul_div_cancel_left₀ _ hσ.ne']
  have hlt_diag : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ r ≤ i.1), σSq i <
      diagMmseObj σSq noiseVar s := by
    by_cases hne : F.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hne
      have hterm_pos : 0 < noiseVar * σSq i₀ / (noiseVar + s i₀ ^ 2 * σSq i₀) :=
        div_pos (mul_pos hσ (sortedEigenvalues_pos hK i₀))
          (add_pos_of_pos_of_nonneg hσ (mul_nonneg (sq_nonneg _) (sortedEigenvalues_pos hK i₀).le))
      have hsum_pos : 0 < ∑ i ∈ F, noiseVar * σSq i / (noiseVar + s i ^ 2 * σSq i) :=
        lt_of_lt_of_le hterm_pos (Finset.single_le_sum (fun i _ ↦
          div_nonneg (mul_nonneg hσ.le (sortedEigenvalues_pos hK i).le)
            (add_pos_of_pos_of_nonneg hσ
              (mul_nonneg (sq_nonneg _) (sortedEigenvalues_pos hK i).le)).le) hi₀)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hcompl_univ : Finset.univ \ F = Finset.univ := by simp [hne]
      have hd_pos : 0 < d := lt_of_lt_of_le hr_pos (min_le_left _ _)
      let i₀ : Fin d := ⟨0, hd_pos⟩
      have hi₀_lt : i₀.1 < r := hr_pos
      have hi₀_mem : i₀ ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < r) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_lt⟩
      have hpref_pos : 0 < ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < r), σSq i :=
        lt_of_lt_of_le (sortedEigenvalues_pos hK i₀)
          (Finset.single_le_sum (fun i _ ↦ (sortedEigenvalues_pos hK i).le) hi₀_mem)
      have hsplit_univ : ∑ i : Fin d, σSq i =
          (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < r), σSq i) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ r ≤ i.1), σSq i := by
        conv_lhs =>
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d ↦ i.1 < r)]
        congr 1
        refine Finset.sum_congr (by ext i; simp [not_lt]) fun _ _ ↦ rfl
      rw [hdiag_split, hcompl_univ, hne, Finset.sum_empty, zero_add]
      linarith
  linarith [hmmse_star', hs_le]

/-- **PCA infimum characterization**: for `K.PosDef`, `0 < noiseVar`, and `0 ≤ R`, the infimum of
`mmseObj K noiseVar W` over all rate-feasible encoders `W` equals the sum of the smallest
`d - min d ⌊R⌋` eigenvalues of `K`. -/
theorem sInf_mmseObj_pca {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosDef)
    {noiseVar : ℝ} (hσ : 0 < noiseVar) {R : ℝ} (hR : 0 ≤ R) :
    sInf {v : ℝ | ∃ W : Matrix (Fin d) (Fin d) ℝ,
        IsRateFeasible K pcaRate R W ∧ mmseObj K noiseVar W = v} =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ min d (Nat.floor R) ≤ i.1),
        sortedEigenvalues hK.isHermitian i := by
  set S : Set ℝ := {v : ℝ | ∃ W : Matrix (Fin d) (Fin d) ℝ,
    IsRateFeasible K pcaRate R W ∧ mmseObj K noiseVar W = v}
  set L : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ min d (Nat.floor R) ≤ i.1),
    sortedEigenvalues hK.isHermitian i
  have hne : S.Nonempty := by
    refine ⟨mmseObj K noiseVar 0, 0, ?_, rfl⟩
    rw [isRateFeasible_def]
    have hlat0 : latentVariances K (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
      ext i; simp [latentVariances_def]
    rw [hlat0, pcaRate_zero]
    exact hR
  have hlb : L ≤ sInf S := le_csInf hne fun v ⟨W, hW, hv⟩ ↦ by
    rw [← hv]
    exact tail_eigenvalues_le_mmseObj_of_isRateFeasible hK hσ hR hW
  have hub : sInf S ≤ L := by
    have hbdd : BddBelow S := ⟨L, fun v ⟨W, hW, hv⟩ ↦ hv ▸
      tail_eigenvalues_le_mmseObj_of_isRateFeasible hK hσ hR hW⟩
    have hev : ∀ M : ℝ, sInf S ≤ mmseObj K noiseVar (pcaApproxEncoder hK.isHermitian R M) :=
      fun M ↦ csInf_le hbdd ⟨_, pcaApproxEncoder_isRateFeasible hK.posSemidef hR M, rfl⟩
    exact ge_of_tendsto (tendsto_mmseObj_pcaApproxEncoder hK hσ R) (Eventually.of_forall hev)
  exact le_antisymm hub hlb

/-- **Subspace rotational invariance**: multiplying `pcaApproxEncoder` on the right by any
block-orthogonal matrix `V` acting on the top `r` coordinates (`V` orthogonal and preserving the
`i.1 < r` subspace) leaves both `IsRateFeasible K pcaRate R` and `mmseObj` invariant. -/
theorem subspace_orthogonal_invariance_pca {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosDef)
    {noiseVar : ℝ} (hσ : 0 < noiseVar) {R : ℝ} (hR : 0 ≤ R) (M : ℝ)
    {V : Matrix (Fin d) (Fin d) ℝ} (hV1 : V * Vᵀ = 1) (hV2 : Vᵀ * V = 1)
    (hblock : ∀ i j : Fin d, i.1 < min d (Nat.floor R) → min d (Nat.floor R) ≤ j.1 → V i j = 0) :
    IsRateFeasible K pcaRate R (pcaApproxEncoder hK.isHermitian R M * V) ∧
      mmseObj K noiseVar (pcaApproxEncoder hK.isHermitian R M * V) =
        mmseObj K noiseVar (pcaApproxEncoder hK.isHermitian R M) := by
  set W := pcaApproxEncoder hK.isHermitian R M
  set r := min d (Nat.floor R)
  have hmmse : mmseObj K noiseVar (W * V) = mmseObj K noiseVar W :=
    mmseObj_mul_orthogonal hK.posSemidef hσ W V hV1 hV2
  have hcol_zero : ∀ j : Fin d, r ≤ j.1 → latentVariances K (W * V) j = 0 := by
    intro j hj
    have hgram : Wᵀ * K * W =
        diagonal (fun i ↦ pcaApproxScaling d R M i ^ 2 * sortedEigenvalues hK.isHermitian i) :=
      (diagEncoder_properties hK.posSemidef hσ (pcaApproxScaling d R M)).1
    rw [latentVariances_def]
    calc ((W * V)ᵀ * K * (W * V)) j j
        = (Vᵀ * (Wᵀ * K * W) * V) j j := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = ∑ i : Fin d, V i j *
            ((pcaApproxScaling d R M i ^ 2 * sortedEigenvalues hK.isHermitian i) * V i j) := by
          rw [hgram]
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite,
            mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := Finset.sum_eq_zero fun i _ ↦ by
          by_cases hi : i.1 < r
          · rw [hblock i j hi hj, zero_mul]
          · have hs0 : pcaApproxScaling d R M i = 0 := by
              rw [pcaApproxScaling_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hi
            simp [hs0]
  have hfeas : IsRateFeasible K pcaRate R (W * V) := by
    rw [isRateFeasible_def, pcaRate_def]
    have hle : ∑ j : Fin d, pcaRateFn (latentVariances K (W * V) j) ≤
        ∑ j : Fin d, if j.1 < r then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hj : j.1 < r
      · simp only [hj, ite_true]; exact pcaRateFn_le_one _
      · rw [hcol_zero j (not_lt.mp hj), pcaRateFn_of_nonpos le_rfl]
        simp [hj]
    have hcard : (∑ j : Fin d, if j.1 < r then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun j : Fin d ↦ j.1 < r).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      simp
    have hr_eq : (Finset.univ.filter fun j : Fin d ↦ j.1 < r).card = r := by
      have hr_le : r ≤ d := min_le_left _ _
      have himg : (Finset.univ.filter fun j : Fin d ↦ j.1 < r) =
          Finset.univ.map (Fin.castLEEmb hr_le) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castLEEmb_apply]
        exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.isLt⟩
      rw [himg, Finset.card_map, Finset.card_fin]
    calc ∑ j : Fin d, pcaRateFn (latentVariances K (W * V) j)
        ≤ ((Finset.univ.filter fun j : Fin d ↦ j.1 < r).card : ℝ) := hle.trans_eq hcard
      _ = (r : ℝ) := by rw [hr_eq]
      _ ≤ (Nat.floor R : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
      _ ≤ R := Nat.floor_le hR
  exact ⟨hfeas, hmmse⟩

/-- **PCA optimality under the indicator rate proxy**: When `ρ_sl(x) = 1[x > 0]` (`pcaRate`),
`K.PosDef`, `0 < noiseVar`, and `0 ≤ R`, letting `r = min d ⌊R⌋` and `σSq = sortedEigenvalues hK`:
1. The extended scaling `pcaOptimalExtScaling d R` (top `r` entries `∞`, rest `0`) is rate-feasible
   and achieves the exact extended global minimum `∑_{i ≥ r} σ_i²`.
2. Every rate-feasible finite matrix `W` satisfies `∑_{i ≥ r} σ_i² ≤ mmseObj K noiseVar W`
   (strictly `<` when `0 < r`).
3. The eigenvector-aligned diagonal sequence `pcaApproxEncoder hK R M` is rate-feasible for all `M`,
   has nonzero columns aligned with eigenvectors of `K`, and converges to `∑_{i ≥ r} σ_i²` as
   `M → ∞`, matching `sInf`. -/
theorem thm_PCA {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosDef)
    {noiseVar : ℝ} (hσ : 0 < noiseVar) {R : ℝ} (hR : 0 ≤ R) :
    let σSq := sortedEigenvalues hK.isHermitian
    let r := min d (Nat.floor R)
    let L := ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ r ≤ i.1), σSq i
    (extPcaRate σSq (pcaOptimalExtScaling d R) ≤ R ∧
      extDiagMmseObj σSq noiseVar (pcaOptimalExtScaling d R) = L ∧
      ∀ s : Fin d → ℝ≥0∞, extPcaRate σSq s ≤ R → L ≤ extDiagMmseObj σSq noiseVar s) ∧
    (∀ W : Matrix (Fin d) (Fin d) ℝ, IsRateFeasible K pcaRate R W → L ≤ mmseObj K noiseVar W) ∧
    (0 < r → ∀ W : Matrix (Fin d) (Fin d) ℝ, IsRateFeasible K pcaRate R W →
      L < mmseObj K noiseVar W) ∧
    (∀ M : ℝ, IsRateFeasible K pcaRate R (pcaApproxEncoder hK.isHermitian R M) ∧
      NonzeroColsAreEigenvectors K (pcaApproxEncoder hK.isHermitian R M)) ∧
    Tendsto (fun M : ℝ ↦ mmseObj K noiseVar (pcaApproxEncoder hK.isHermitian R M)) atTop (𝓝 L) ∧
    sInf {v : ℝ | ∃ W : Matrix (Fin d) (Fin d) ℝ,
      IsRateFeasible K pcaRate R W ∧ mmseObj K noiseVar W = v} = L := by
  refine ⟨⟨extPcaRate_pcaOptimalExtScaling_le _ hR,
    extDiagMmseObj_pcaOptimalExtScaling _ hσ R, ?_⟩,
    fun _ hW ↦ tail_eigenvalues_le_mmseObj_of_isRateFeasible hK hσ hR hW,
    fun hr _ hW ↦ tail_eigenvalues_lt_mmseObj_of_isRateFeasible hK hσ hR hr hW,
    fun M ↦ ⟨pcaApproxEncoder_isRateFeasible hK.posSemidef hR M,
      pcaApproxEncoder_nonzeroColsAreEigenvectors hK.posSemidef R M⟩,
    tendsto_mmseObj_pcaApproxEncoder hK hσ R,
    sInf_mmseObj_pca hK hσ hR⟩
  intro s hs
  rw [← extDiagMmseObj_pcaOptimalExtScaling (sortedEigenvalues hK.isHermitian) hσ R]
  exact extDiagMmseObj_pcaOptimalExtScaling_le (sortedEigenvalues_antitone hK.isHermitian)
    (sortedEigenvalues_pos hK) hσ hR hs

end FiniteAndSubspacePCA

end Papers.arxiv_2106_02796
