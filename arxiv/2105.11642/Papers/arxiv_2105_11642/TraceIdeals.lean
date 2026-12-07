/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John J. F. Fournier, "Fourier majorants
   that match norms", arXiv:2105.11642, https://arxiv.org/abs/2105.11642. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GammaRadonifying.SchattenSquareFunction
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PaperLib.Analysis.OperatorIdeal.SchattenGeometry.PolarSpectral
import PaperLib.Analysis.OperatorIdeal.SchattenHolder

/-!
# Trace Ideals on Hilbert Spaces (Remark 4.6)

This module formalizes the Hilbert-space trace-ideal portion of Remark 4.6
(`main.tex:1370-1374`) of John J. F. Fournier, *Fourier majorants
that match norms* (`arXiv:2105.11642`):

1. **`schatten_trace_hoelder_hilbert`**: for an arbitrary complete complex Hilbert space $H$,
   integer $j \ge 1$, and Schatten-$C_{2j}$ operators $A, K \in \mathcal{S}_{2j}(H)$,
   $$\left|\mathrm{Tr}\!\left(K^* (A A^*)^{j-1} A\right)\right| \le
   \left(\mathrm{Tr}\!\left((K^* K)^j\right)\right)^{1/(2j)}
   \left(\mathrm{Tr}\!\left((A^* A)^j\right)\right)^{(2j-1)/(2j)}.$$
2. **`hasDerivAt_operatorTrace_gramPow_hilbert`**: the trace-ideal directional derivative formula
   corresponding to Remark 4.3 on an arbitrary complete complex Hilbert space $H$:
   $$\left.\frac{d}{dt}\right|_{t=0} \mathrm{Re}\,\mathrm{Tr}\!\left(((B + tE)^*(B + tE))^j\right)
   = 2j\,\mathrm{Re}\,\mathrm{Tr}\!\left(E^* (B B^*)^{j-1} B\right).$$

See `Papers.arxiv_2105_11642.MatrixMajorant` for the finite-matrix Schatten-$C_{2j}$
majorant theorem `theorem_light_matrix`.

## Source correspondence

* `main.tex:1370-1374` (Remark 4.6).
-/

public section

noncomputable section

open Complex Filter Matrix Set Topology
open scoped BigOperators ComplexConjugate ComplexOrder CStarAlgebra ENNReal
  InnerProduct InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2105_11642

section HilbertSpaceTraceIdeals

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma adjoint_comp_pow_eq_rpow_modulus (X : H →L[ℂ] H) (j : ℕ) :
    (ContinuousLinearMap.adjoint X ∘L X) ^ j = X.modulus ^ (2 * (j : ℝ)) := by
  have hcast : (2 * (j : ℝ)) = ((2 * j : ℕ) : ℝ) := by push_cast; ring
  rw [hcast, CFC.rpow_natCast X.modulus (2 * j) X.modulus_nonneg, pow_mul, sq]
  congr 1
  exact X.modulus_comp_modulus.symm

private lemma comp_mul_adjoint_pow_mul (X : H →L[ℂ] H) (k : ℕ) :
    ((X ∘L ContinuousLinearMap.adjoint X) ^ k) ∘L X =
      X ∘L ((ContinuousLinearMap.adjoint X ∘L X) ^ k) := by
  induction k with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ k ih =>
      calc ((X ∘L ContinuousLinearMap.adjoint X) ^ (k + 1)) ∘L X
          = ((X ∘L ContinuousLinearMap.adjoint X) ^ k *
              (X ∘L ContinuousLinearMap.adjoint X)) * X := by rw [pow_succ]; rfl
        _ = (((X ∘L ContinuousLinearMap.adjoint X) ^ k) ∘L X) *
              (ContinuousLinearMap.adjoint X ∘L X) := rfl
        _ = (X ∘L ((ContinuousLinearMap.adjoint X ∘L X) ^ k)) *
              (ContinuousLinearMap.adjoint X ∘L X) := by rw [ih]
        _ = X ∘L ((ContinuousLinearMap.adjoint X ∘L X) ^ k *
              (ContinuousLinearMap.adjoint X ∘L X)) := rfl
        _ = X ∘L ((ContinuousLinearMap.adjoint X ∘L X) ^ (k + 1)) := by rw [← pow_succ]

private lemma adjoint_comp_mul_adjoint_pow (X : H →L[ℂ] H) (k : ℕ) :
    ((ContinuousLinearMap.adjoint X ∘L X) ^ k) ∘L ContinuousLinearMap.adjoint X =
      ContinuousLinearMap.adjoint X ∘L ((X ∘L ContinuousLinearMap.adjoint X) ^ k) := by
  induction k with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ k ih =>
      calc ((ContinuousLinearMap.adjoint X ∘L X) ^ (k + 1)) ∘L ContinuousLinearMap.adjoint X
          = ((ContinuousLinearMap.adjoint X ∘L X) ^ k *
              (ContinuousLinearMap.adjoint X ∘L X)) * ContinuousLinearMap.adjoint X := by
              rw [pow_succ]; rfl
        _ = (((ContinuousLinearMap.adjoint X ∘L X) ^ k) ∘L ContinuousLinearMap.adjoint X) *
              (X ∘L ContinuousLinearMap.adjoint X) := rfl
        _ = (ContinuousLinearMap.adjoint X ∘L ((X ∘L ContinuousLinearMap.adjoint X) ^ k)) *
              (X ∘L ContinuousLinearMap.adjoint X) := by rw [ih]
        _ = ContinuousLinearMap.adjoint X ∘L ((X ∘L ContinuousLinearMap.adjoint X) ^ k *
              (X ∘L ContinuousLinearMap.adjoint X)) := rfl
        _ = ContinuousLinearMap.adjoint X ∘L ((X ∘L ContinuousLinearMap.adjoint X) ^ (k + 1)) := by
              rw [← pow_succ]

private lemma schatten_congr_op {p₁ p₂ : ℝ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (h : p₁ = p₂) :
    TauCeti.OperatorIdealFamily.schatten ℂ p₁ hp₁ =
      TauCeti.OperatorIdealFamily.schatten ℂ p₂ hp₂ := by
  subst h; rfl

private lemma isSchatten_congr {p₁ p₂ : ℝ} {hp₁ : 1 ≤ p₁} {hp₂ : 1 ≤ p₂} (h : p₁ = p₂)
    {T : H →L[ℂ] H} : TauCeti.IsSchatten p₁ hp₁ T → TauCeti.IsSchatten p₂ hp₂ T := by
  subst h; exact id

private lemma list_ofFn_prod_schatten {p : ℝ} {hp : 1 ≤ p} :
    ∀ (m : ℕ) (_hm : 1 ≤ m) (hr : 1 ≤ p / (m : ℝ)) (f : Fin m → H →L[ℂ] H),
      (∀ i, TauCeti.IsSchatten p hp (f i)) →
      TauCeti.IsSchatten (p / (m : ℝ)) hr (List.ofFn f).prod ∧
        (TauCeti.OperatorIdealFamily.schatten ℂ (p / (m : ℝ)) hr).gauge (List.ofFn f).prod ≤
          ∏ i : Fin m, (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge (f i)
  | 0, hm, _, _, _ => by omega
  | 1, _, hr, f, hf => by
      have hp1 : p / ((1 : ℕ) : ℝ) = p := by simp
      refine ⟨?_, ?_⟩
      · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
        exact isSchatten_congr hp1.symm (hf 0)
      · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
          Fin.prod_univ_one]
        rw [schatten_congr_op hr hp hp1]
  | k + 2, _, hr, f, hf => by
      have hk1 : 1 ≤ k + 1 := by omega
      have hpos_m : (0 : ℝ) < (k + 2 : ℕ) := by positivity
      have hpos_k : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hr_prev : 1 ≤ p / ((k + 1 : ℕ) : ℝ) := by
        rw [one_le_div hpos_k]
        rw [one_le_div hpos_m] at hr
        have hle : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : k + 1 ≤ k + 2)
        linarith
      have ih := list_ofFn_prod_schatten (k + 1) hk1 hr_prev (Fin.tail f) fun i ↦ hf i.succ
      have hpqr : 1 / (p / ((k + 2 : ℕ) : ℝ)) =
          1 / p + 1 / (p / ((k + 1 : ℕ) : ℝ)) := by
        rw [one_div_div, one_div_div]
        have hp_ne : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
        push_cast
        field_simp [hp_ne]
        ring
      have hprod_eq : (List.ofFn f).prod = f 0 ∘L (List.ofFn (Fin.tail f)).prod := by
        rw [List.ofFn_succ, List.prod_cons]
        rfl
      refine ⟨?_, ?_⟩
      · rw [hprod_eq]
        exact TauCeti.OperatorIdealFamily.comp_mem_finiteSubmodule_schatten
          hp hr_prev hr hpqr (hf 0) ih.1
      · rw [hprod_eq, Fin.prod_univ_succ]
        refine (TauCeti.OperatorIdealFamily.gauge_schatten_comp_le
          hp hr_prev hr hpqr (f 0) (List.ofFn (Fin.tail f)).prod).trans ?_
        exact mul_le_mul_of_nonneg_left ih.2 bot_le

private lemma altPow_eq_list_prod (X : H →L[ℂ] H) :
    ∀ k : ℕ, ∃ f : Fin (2 * k + 1) → H →L[ℂ] H,
      (∀ i, f i = X ∨ f i = ContinuousLinearMap.adjoint X) ∧
      ((X ∘L ContinuousLinearMap.adjoint X) ^ k) ∘L X = (List.ofFn f).prod
  | 0 => by
      refine ⟨fun _ ↦ X, fun _ ↦ Or.inl rfl, ?_⟩
      simp [ContinuousLinearMap.one_def, ContinuousLinearMap.mul_def]
  | k + 1 => by
      obtain ⟨f, hf, hprod⟩ := altPow_eq_list_prod X k
      have heq : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
      let g : Fin ((2 * k + 1) + 1 + 1) → H →L[ℂ] H :=
        Fin.cons X (Fin.cons (ContinuousLinearMap.adjoint X) f)
      refine ⟨g ∘ Fin.cast heq, fun i ↦ ?_, ?_⟩
      · dsimp only [Function.comp_apply]
        refine Fin.cases ?_ (Fin.cases ?_ (fun m ↦ ?_)) (Fin.cast heq i)
        · exact Or.inl (Fin.cons_zero _ _)
        · exact Or.inr (by simp [g])
        · simpa [g] using hf m
      · have hg_prod : (List.ofFn (g ∘ Fin.cast heq)).prod =
            X ∘L ContinuousLinearMap.adjoint X ∘L (List.ofFn f).prod := by
          have hcast : ∀ {a b : ℕ} (h : a = b) (u : Fin b → H →L[ℂ] H),
              (List.ofFn (u ∘ Fin.cast h)).prod = (List.ofFn u).prod := by
            intro a b h u; subst h; rfl
          rw [hcast heq g]
          dsimp [g]
          rw [List.ofFn_succ, List.prod_cons]
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [List.ofFn_succ, List.prod_cons]
          simp only [Fin.cons_zero, Fin.cons_succ]
          rfl
        rw [hg_prod, ← hprod, pow_succ']
        rfl

private lemma operatorTrace_gramPow_eq_norm_rpow {j : ℕ}
    {hp2j : 1 ≤ 2 * (j : ℝ)} (A : TauCeti.SchattenEnd ℂ H (2 * (j : ℝ)) hp2j) :
    ((ContinuousLinearMap.adjoint A.toContinuousLinearMap ∘L
        A.toContinuousLinearMap) ^ j).operatorTrace =
      ((‖A‖ ^ (2 * (j : ℝ)) : ℝ) : ℂ) := by
  rw [adjoint_comp_pow_eq_rpow_modulus]
  exact TauCeti.SchattenEnd.operatorTrace_rpow_modulus_self A

/-- **Remark 4.6 (`main.tex:1370-1374`) — Hilbert-space Schatten $C_{2j}$ trace Hölder
inequality**: for any complete complex Hilbert space $H$, integer $j \ge 1$, and Schatten
$C_{2j}$ operators $A, K \in \mathcal{S}_{2j}(H)$,
$$\left|\mathrm{Tr}\!\left(K^* (A A^*)^{j-1} A\right)\right| \le
\left(\mathrm{Tr}\!\left((K^* K)^j\right)\right)^{1/(2j)}
\left(\mathrm{Tr}\!\left((A^* A)^j\right)\right)^{(2j-1)/(2j)}.$$ -/
theorem schatten_trace_hoelder_hilbert {j : ℕ} (hj : 1 ≤ j) {hp2j : 1 ≤ 2 * (j : ℝ)}
    (A K : TauCeti.SchattenEnd ℂ H (2 * (j : ℝ)) hp2j) :
    let X : H →L[ℂ] H := A.toContinuousLinearMap
    let Y : H →L[ℂ] H := K.toContinuousLinearMap
    ‖(ContinuousLinearMap.adjoint Y ∘L ((X ∘L ContinuousLinearMap.adjoint X) ^ (j - 1)) ∘L
        X).operatorTrace‖ ≤
      (((ContinuousLinearMap.adjoint Y ∘L Y) ^ j).operatorTrace.re) ^ (1 / (2 * (j : ℝ))) *
        (((ContinuousLinearMap.adjoint X ∘L X) ^ j).operatorTrace.re) ^
          ((2 * (j : ℝ) - 1) / (2 * (j : ℝ))) := by
  intro X Y
  have htr_A : (((ContinuousLinearMap.adjoint X ∘L X) ^ j).operatorTrace.re) =
      ‖A‖ ^ (2 * (j : ℝ)) := by
    have h := congrArg Complex.re (operatorTrace_gramPow_eq_norm_rpow A)
    simpa using h
  have htr_K : (((ContinuousLinearMap.adjoint Y ∘L Y) ^ j).operatorTrace.re) =
      ‖K‖ ^ (2 * (j : ℝ)) := by
    have h := congrArg Complex.re (operatorTrace_gramPow_eq_norm_rpow K)
    simpa using h
  have hK_pow : (((ContinuousLinearMap.adjoint Y ∘L Y) ^ j).operatorTrace.re) ^
      (1 / (2 * (j : ℝ))) = ‖K‖ := by
    rw [htr_K, ← Real.rpow_mul (norm_nonneg K),
      mul_one_div_cancel (by positivity), Real.rpow_one]
  have hA_pow : (((ContinuousLinearMap.adjoint X ∘L X) ^ j).operatorTrace.re) ^
      ((2 * (j : ℝ) - 1) / (2 * (j : ℝ))) = ‖A‖ ^ (2 * (j : ℝ) - 1) := by
    rw [htr_A, ← Real.rpow_mul (norm_nonneg A),
      mul_div_cancel₀ _ (by positivity)]
  rw [hK_pow, hA_pow]
  rcases eq_or_lt_of_le hj with rfl | hj2
  · have h2 : 1 / (2 * ((1 : ℕ) : ℝ)) + 1 / (2 * ((1 : ℕ) : ℝ)) = 1 := by norm_num
    have hbase := TauCeti.SchattenEnd.norm_operatorTrace_adjoint_comp_le h2 K A
    simpa [X, Y, ContinuousLinearMap.one_def, Real.rpow_one,
      show (2 : ℝ) - 1 = 1 by norm_num] using hbase
  · have hj_ge2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
    let p : ℝ := 2 * (j : ℝ) / (2 * (j : ℝ) - 1)
    let q : ℝ := 2 * (j : ℝ)
    have hm : 1 ≤ 2 * (j - 1) + 1 := by omega
    have hm_eq : ((2 * (j - 1) + 1 : ℕ) : ℝ) = 2 * (j : ℝ) - 1 := by
      push_cast [Nat.cast_sub hj]; ring
    have hp_eq : p = q / ((2 * (j - 1) + 1 : ℕ) : ℝ) := by
      dsimp [p, q]; rw [hm_eq]
    have hp1 : 1 ≤ p := by
      dsimp [p]
      rw [one_le_div (by linarith)]
      linarith
    have hpq : 1 / p + 1 / q = 1 := by
      dsimp [p, q]
      rw [one_div_div]
      field_simp [(by linarith : (j : ℝ) ≠ 0)]
      ring
    obtain ⟨f, hf, hprod⟩ := altPow_eq_list_prod X (j - 1)
    have hf_mem : ∀ i, TauCeti.IsSchatten q hp2j (f i) := fun i ↦ by
      rcases hf i with hX | hXa
      · rw [hX]; exact A.mem_finiteSubmodule
      · rw [hXa]
        refine TauCeti.OperatorGauge.mem_finiteSubmodule.mpr ?_
        rw [TauCeti.OperatorIdealFamily.operatorGauge_apply,
          TauCeti.gauge_schatten_adjoint]
        simpa only [TauCeti.OperatorIdealFamily.operatorGauge_apply] using
          TauCeti.OperatorGauge.mem_finiteSubmodule.mp A.mem_finiteSubmodule
    have hlist := list_ofFn_prod_schatten (2 * (j - 1) + 1) hm (hp_eq ▸ hp1) f hf_mem
    have hT_mem : TauCeti.IsSchatten p hp1
        (((X ∘L ContinuousLinearMap.adjoint X) ^ (j - 1)) ∘L X) := by
      rw [hprod]
      exact isSchatten_congr hp_eq.symm hlist.1
    have hT_gauge :
        ((TauCeti.OperatorIdealFamily.schatten ℂ p hp1).gauge
          (((X ∘L ContinuousLinearMap.adjoint X) ^ (j - 1)) ∘L X)).toReal ≤
          ‖A‖ ^ (2 * (j : ℝ) - 1) := by
      have h_enorm : (TauCeti.OperatorIdealFamily.schatten ℂ p hp1).gauge
            (((X ∘L ContinuousLinearMap.adjoint X) ^ (j - 1)) ∘L X) ≤
          ‖A‖ₑ ^ (2 * (j - 1) + 1) := by
        rw [hprod, schatten_congr_op hp1 _ hp_eq]
        refine hlist.2.trans ?_
        have hfin : ∏ i : Fin (2 * (j - 1) + 1),
              (TauCeti.OperatorIdealFamily.schatten ℂ q hp2j).gauge (f i) =
            ∏ _ : Fin (2 * (j - 1) + 1), ‖A‖ₑ := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [TauCeti.SchattenSpace.enorm_eq_gauge]
          rcases hf i with hX | hXa
          · rw [hX]
          · rw [hXa, TauCeti.gauge_schatten_adjoint]
        rw [hfin, Finset.prod_const, Finset.card_fin]
      have h_ne_top : ‖A‖ₑ ^ (2 * (j - 1) + 1) ≠ ⊤ :=
        ENNReal.pow_ne_top (ne_of_lt (by simpa [TauCeti.SchattenSpace.enorm_eq_gauge] using
          TauCeti.OperatorGauge.mem_finiteSubmodule.mp A.mem_finiteSubmodule))
      have h_toReal := ENNReal.toReal_mono h_ne_top h_enorm
      rw [ENNReal.toReal_pow, toReal_eNorm] at h_toReal
      refine h_toReal.trans ?_
      rw [← Real.rpow_natCast, hm_eq]
    have hnorm := TauCeti.norm_operatorTrace_adjoint_comp_le hp1 hp2j hpq
      K.mem_finiteSubmodule hT_mem
    have hK_norm : ((TauCeti.OperatorIdealFamily.schatten ℂ q hp2j).gauge Y).toReal = ‖K‖ :=
      (TauCeti.SchattenSpace.norm_def K).symm
    rw [hK_norm] at hnorm
    calc ‖(ContinuousLinearMap.adjoint Y ∘L
            ((X ∘L ContinuousLinearMap.adjoint X) ^ (j - 1)) ∘L X).operatorTrace‖
        ≤ ‖K‖ * ((TauCeti.OperatorIdealFamily.schatten ℂ p hp1).gauge
            (((X ∘L ContinuousLinearMap.adjoint X) ^ (j - 1)) ∘L X)).toReal := hnorm
      _ ≤ ‖K‖ * ‖A‖ ^ (2 * (j : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left hT_gauge (norm_nonneg K)

private lemma adjoint_mem_schatten_op {p : ℝ} {hp : 1 ≤ p} {T : H →L[ℂ] H}
    (hT : TauCeti.IsSchatten p hp T) :
    TauCeti.IsSchatten p hp (ContinuousLinearMap.adjoint T) := by
  refine TauCeti.OperatorGauge.mem_finiteSubmodule.mpr ?_
  rw [TauCeti.OperatorIdealFamily.operatorGauge_apply, TauCeti.gauge_schatten_adjoint]
  simpa only [TauCeti.OperatorIdealFamily.operatorGauge_apply] using
    TauCeti.OperatorGauge.mem_finiteSubmodule.mp hT

private lemma comp_two_mem_schatten_half {p : ℝ} (hp : 1 ≤ p) (hp2 : 1 ≤ p / 2)
    {S T : H →L[ℂ] H}
    (hS : TauCeti.IsSchatten p hp S)
    (hT : TauCeti.IsSchatten p hp T) :
    TauCeti.IsSchatten (p / 2) hp2 (S ∘L T) := by
  have hpqr : 1 / (p / 2) = 1 / p + 1 / p := by
    rw [one_div_div]
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    field_simp [hp0]
    ring
  exact TauCeti.OperatorIdealFamily.comp_mem_finiteSubmodule_schatten hp hp hp2 hpqr hS hT

private lemma operatorTrace_finset_sum_mem {ι : Type*} (s : Finset ι)
    (f : ι → H →L[ℂ] H)
    (hf : ∀ i ∈ s, f i ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    (∑ i ∈ s, f i) ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule ∧
      (∑ i ∈ s, f i).operatorTrace = ∑ i ∈ s, (f i).operatorTrace := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha_mem := hf a (Finset.mem_insert_self a s)
      have hs_mem := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine ⟨Submodule.add_mem _ ha_mem hs_mem.1, ?_⟩
      rw [ContinuousLinearMap.operatorTrace_add_of_mem_traceClass ha_mem hs_mem.1, hs_mem.2]

/-- **Remark 4.6 — Hilbert-space trace-ideal directional derivative**: for any complete complex
Hilbert space $H$, integer $j \ge 1$, and $B, E \in \mathcal{S}_{2j}(H)$,
$$\left.\frac{d}{dt}\right|_{t=0} \mathrm{Re}\,\mathrm{Tr}\!\left(((B + tE)^*(B + tE))^j\right)
= 2j\,\mathrm{Re}\,\mathrm{Tr}\!\left(E^* (B B^*)^{j-1} B\right).$$ -/
theorem hasDerivAt_operatorTrace_gramPow_hilbert {j : ℕ} (hj : 1 ≤ j) {hp2j : 1 ≤ 2 * (j : ℝ)}
    (B E : TauCeti.SchattenEnd ℂ H (2 * (j : ℝ)) hp2j) :
    let X : H →L[ℂ] H := B.toContinuousLinearMap
    let Y : H →L[ℂ] H := E.toContinuousLinearMap
    HasDerivAt
      (fun t : ℝ ↦
        ((ContinuousLinearMap.adjoint (X + (t : ℂ) • Y) ∘L
          (X + (t : ℂ) • Y)) ^ j).operatorTrace.re)
      (2 * (j : ℝ) *
        (ContinuousLinearMap.adjoint Y ∘L
          ((X ∘L ContinuousLinearMap.adjoint X) ^ (j - 1)) ∘L X).operatorTrace.re)
      0 := by
  intro X Y
  let P : H →L[ℂ] H := ContinuousLinearMap.adjoint X ∘L X
  let Q : H →L[ℂ] H := ContinuousLinearMap.adjoint Y ∘L X + ContinuousLinearMap.adjoint X ∘L Y
  let S : H →L[ℂ] H := ContinuousLinearMap.adjoint Y ∘L Y
  have hj_real : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
  have hj_half : (2 * (j : ℝ)) / 2 = (j : ℝ) := by ring
  have hj_div_real : 1 ≤ (2 * (j : ℝ)) / 2 := by rw [hj_half]; exact hj_real
  have hX_mem : TauCeti.IsSchatten (2 * (j : ℝ)) hp2j X := B.mem_finiteSubmodule
  have hY_mem : TauCeti.IsSchatten (2 * (j : ℝ)) hp2j Y := E.mem_finiteSubmodule
  have hXa_mem := adjoint_mem_schatten_op hX_mem
  have hYa_mem := adjoint_mem_schatten_op hY_mem
  have hP_mem : TauCeti.IsSchatten (j : ℝ) hj_real P :=
    isSchatten_congr hj_half (comp_two_mem_schatten_half hp2j hj_div_real hXa_mem hX_mem)
  have hS_mem : TauCeti.IsSchatten (j : ℝ) hj_real S :=
    isSchatten_congr hj_half (comp_two_mem_schatten_half hp2j hj_div_real hYa_mem hY_mem)
  have hYX_mem : TauCeti.IsSchatten (j : ℝ) hj_real (ContinuousLinearMap.adjoint Y ∘L X) :=
    isSchatten_congr hj_half (comp_two_mem_schatten_half hp2j hj_div_real hYa_mem hX_mem)
  have hXY_mem : TauCeti.IsSchatten (j : ℝ) hj_real (ContinuousLinearMap.adjoint X ∘L Y) :=
    isSchatten_congr hj_half (comp_two_mem_schatten_half hp2j hj_div_real hXa_mem hY_mem)
  have hQ_mem : TauCeti.IsSchatten (j : ℝ) hj_real Q := Submodule.add_mem _ hYX_mem hXY_mem
  have hd_prod : ∀ t : ℝ,
      ContinuousLinearMap.adjoint (X + (t : ℂ) • Y) ∘L (X + (t : ℂ) • Y) =
        P + (t : ℂ) • Q + ((t ^ 2 : ℝ) : ℂ) • S := by
    intro t
    have hadj : ContinuousLinearMap.adjoint (X + (t : ℂ) • Y) =
        ContinuousLinearMap.adjoint X + (t : ℂ) • ContinuousLinearMap.adjoint Y := by
      rw [map_add, ContinuousLinearMap.adjoint.map_smulₛₗ, Complex.conj_ofReal]
    rw [hadj]
    dsimp [P, Q, S]
    ext v
    simp [ContinuousLinearMap.comp_apply, sq, smul_smul]
    abel_nf
  let term : Fin 3 → H →L[ℂ] H := ![P, Q, S]
  have hterm_mem : ∀ k : Fin 3, TauCeti.IsSchatten (j : ℝ) hj_real (term k) := by
    intro k
    fin_cases k
    · exact hP_mem
    · exact hQ_mem
    · exact hS_mem
  let weight : (Fin j → Fin 3) → ℕ := fun u ↦ ∑ i : Fin j, (u i).1
  let wordProd : ∀ {m : ℕ}, (Fin m → Fin 3) → H →L[ℂ] H :=
    fun u ↦ (List.ofFn fun i ↦ term (u i)).prod
  have hword_tc : ∀ u : Fin j → Fin 3, wordProd u ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
    intro u
    have hdiv1 : (j : ℝ) / (j : ℝ) = 1 := div_self (by positivity)
    have h1 := (list_ofFn_prod_schatten j hj (hdiv1 ▸ le_rfl)
      (fun i ↦ term (u i)) fun i ↦ hterm_mem (u i)).1
    rw [TauCeti.IsSchatten, schatten_congr_op _ le_rfl hdiv1,
      TauCeti.OperatorIdealFamily.schatten_one] at h1
    exact h1
  have hprod_expand : ∀ (m : ℕ) (t : ℝ),
      (P + (t : ℂ) • Q + ((t ^ 2 : ℝ) : ℂ) • S) ^ m =
        ∑ u : Fin m → Fin 3,
          ((t ^ (∑ i : Fin m, (u i).1) : ℝ) : ℂ) • wordProd u := by
    intro m t
    have hsum3 : P + (t : ℂ) • Q + ((t ^ 2 : ℝ) : ℂ) • S =
        ∑ k : Fin 3, ((t ^ k.1 : ℝ) : ℂ) • term k := by
      simp [Fin.sum_univ_three, term, add_assoc]
    rw [hsum3]
    clear hsum3
    induction m with
    | zero =>
        simp only [pow_zero]
        rw [Finset.sum_eq_single (fun i ↦ Fin.elim0 i)]
        · simp [wordProd]
        · intro u _ hu; exfalso; apply hu; ext i; exact Fin.elim0 i
        · intro h; exfalso; apply h; exact Finset.mem_univ _
    | succ k ih =>
        rw [pow_succ', ih, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun (p : Fin 3 × (Fin k → Fin 3)) _ ↦ Fin.cons p.1 p.2)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun p₁ _ p₂ _ h ↦ Prod.ext
            (Fin.ext (congrArg Fin.val (congrFun h 0)))
            (funext fun i ↦ Fin.ext (congrArg Fin.val (congrFun h i.succ))))
          (fun u _ ↦ ⟨(u 0, Fin.tail u), Finset.mem_univ _, Fin.cons_self_tail u⟩)
          (fun p _ ↦ ?_)
        simp only [wordProd, List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ,
          Fin.cons_zero, Fin.cons_succ, pow_add, Complex.ofReal_mul, smul_smul,
          Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
        rw [mul_comm ((t ^ ∑ i : Fin k, (p.2 i).1 : ℝ) : ℂ)]
  let c_coeff : (Fin j → Fin 3) → ℝ := fun u ↦ (wordProd u).operatorTrace.re
  have hcoeff_sum : ∀ t : ℝ,
      ((ContinuousLinearMap.adjoint (X + (t : ℂ) • Y) ∘L
        (X + (t : ℂ) • Y)) ^ j).operatorTrace.re =
        ∑ u : Fin j → Fin 3, t ^ weight u * c_coeff u := by
    intro t
    rw [hd_prod t, hprod_expand j t]
    have hsum := operatorTrace_finset_sum_mem Finset.univ
      (fun u : Fin j → Fin 3 ↦ ((t ^ weight u : ℝ) : ℂ) • wordProd u)
      fun u _ ↦ Submodule.smul_mem _ _ (hword_tc u)
    rw [hsum.2, Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [ContinuousLinearMap.operatorTrace_smul, Complex.re_ofReal_mul]
  let U0 := Finset.univ.filter (fun u : Fin j → Fin 3 ↦ weight u = 0)
  let U1 := Finset.univ.filter (fun u : Fin j → Fin 3 ↦ weight u = 1)
  let U2 := Finset.univ.filter (fun u : Fin j → Fin 3 ↦ 2 ≤ weight u)
  have hU0_eq : ∑ u ∈ U0, c_coeff u = (P ^ j).operatorTrace.re := by
    rw [Finset.sum_eq_single (fun _ ↦ 0)]
    · simp [c_coeff, wordProd, term, List.ofFn_const, List.prod_replicate]
    · intro u hu hne
      simp only [U0, Finset.mem_filter, Finset.mem_univ, true_and, weight] at hu
      exfalso; apply hne; ext i
      exact Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ Nat.zero_le _) |>.mp hu i
        (Finset.mem_univ i)
    · intro hnot; exfalso; apply hnot; simp [U0, weight]
  have hU1_eq : ∑ u ∈ U1, c_coeff u =
      2 * (j : ℝ) *
        (ContinuousLinearMap.adjoint Y ∘L
          ((X ∘L ContinuousLinearMap.adjoint X) ^ (j - 1)) ∘L X).operatorTrace.re := by
    have hbij : ∑ r ∈ Finset.range j, ((P ^ r) ∘L Q ∘L (P ^ (j - 1 - r))).operatorTrace.re =
        ∑ u ∈ U1, c_coeff u := by
      refine Finset.sum_bij (fun r _ ↦ fun i : Fin j ↦ if i.1 = r then 1 else 0)
        (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ h ↦ ?_) (fun u hu ↦ ?_) (fun r hr ↦ ?_)
      · simp only [U1, Finset.mem_filter, Finset.mem_univ, true_and, weight, Finset.mem_range]
          at hr ⊢
        have hsum_ite : (∑ i : Fin j, (if i.1 = r then (1 : Fin 3) else 0).1) =
            ∑ i : Fin j, if i = ⟨r, hr⟩ then 1 else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : i = ⟨r, hr⟩
          · subst hi; simp
          · have hne : i.1 ≠ r := fun h ↦ hi (Fin.ext h)
            simp [hi, hne]
        rw [hsum_ite, Finset.sum_ite_eq']
        simp
      · have hr₁_lt : r₁ < j := Finset.mem_range.mp hr₁
        have hval := congrFun h ⟨r₁, hr₁_lt⟩
        simp only [↓reduceIte] at hval
        split_ifs at hval with heq
        · exact heq
        · exact absurd (congrArg Fin.val hval) (by simp)
      · simp only [U1, Finset.mem_filter, Finset.mem_univ, true_and, weight] at hu
        have hex : ∃ i₀ : Fin j, (u i₀).1 = 1 ∧ ∀ i : Fin j, i ≠ i₀ → (u i).1 = 0 := by
          by_contra! hall
          have hle : ∀ i : Fin j, (u i).1 ≤ 1 := fun i ↦ by
            have hle1 : (u i).1 ≤ ∑ r : Fin j, (u r).1 :=
              Finset.single_le_sum (f := fun r : Fin j ↦ (u r).1)
                (fun r _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            omega
          have hne0 : ∃ i₀ : Fin j, (u i₀).1 ≠ 0 := by
            by_contra! h0
            simp [h0] at hu
          obtain ⟨i₀, hi₀⟩ := hne0
          have hi₀_eq : (u i₀).1 = 1 := by have := hle i₀; omega
          obtain ⟨i₁, hi₁_ne, hi₁_pos⟩ := hall i₀ hi₀_eq
          have hge2 : 2 ≤ ∑ r : Fin j, (u r).1 := by
            have hsub : ({i₀, i₁} : Finset (Fin j)) ⊆ Finset.univ := Finset.subset_univ _
            have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg
              (f := fun r : Fin j ↦ (u r).1) hsub (fun r _ _ ↦ Nat.zero_le _)
            rw [Finset.sum_pair hi₁_ne.symm] at hsum2
            omega
          omega
        obtain ⟨i₀, hi₀_1, hi₀_0⟩ := hex
        refine ⟨i₀.1, Finset.mem_range.mpr i₀.2, ?_⟩
        ext i
        by_cases hi : i = i₀
        · subst hi; simp only [↓reduceIte]; exact hi₀_1.symm
        · have hne_val : i.1 ≠ i₀.1 := fun h ↦ hi (Fin.ext h)
          simp only [hne_val, ↓reduceIte]
          exact (hi₀_0 i hi).symm
      · have hr_lt : r < j := Finset.mem_range.mp hr
        dsimp [c_coeff, wordProd]
        congr 2
        have hprod : ∀ (m : ℕ) (s : ℕ) (hs : s < m),
            (List.ofFn fun i : Fin m ↦ term (if i.1 = s then (1 : Fin 3) else 0)).prod =
              (P ^ s) ∘L Q ∘L (P ^ (m - 1 - s)) := by
          intro m
          induction m with
          | zero => intro s hs; omega
          | succ k ih =>
              intro s hs
              rw [List.ofFn_succ, List.prod_cons]
              rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs_pos
              · simp only [Fin.val_zero, ↓reduceIte, term, Matrix.cons_val_zero,
                  Matrix.cons_val_one, pow_zero, Nat.sub_zero]
                have htail : (List.ofFn fun i : Fin k ↦
                    (![P, Q, S] : Fin 3 → H →L[ℂ] H)
                      (if (i.succ).1 = 0 then 1 else 0)).prod = P ^ k := by
                  simp [List.ofFn_const, List.prod_replicate]
                rw [htail]
                change Q * P ^ k = 1 * (Q * P ^ k)
                rw [one_mul]
              · obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs_pos.ne'
                have hs'_lt : s' < k := Nat.lt_of_succ_lt_succ hs
                have h0 : ¬ ((0 : Fin (k + 1)).1 = s' + 1) := by simp
                simp only [h0, ↓reduceIte, term, Matrix.cons_val_zero, Fin.val_succ,
                  Nat.succ_inj]
                rw [ih s' hs'_lt]
                have hexp : k + 1 - 1 - s'.succ = k - 1 - s' := by omega
                rw [hexp]
                change P * (P ^ s' * (Q * P ^ (k - 1 - s'))) = P ^ (s' + 1) * (Q * P ^ (k - 1 - s'))
                rw [← mul_assoc, ← pow_succ']
        exact (hprod j r hr_lt).symm
    rw [← hbij]
    have hpow_schatten : ∀ (k : ℕ) (hk : 1 ≤ k) (hjk : k ≤ j),
        TauCeti.IsSchatten ((j : ℝ) / (k : ℝ))
          (by
            rw [one_le_div (by positivity)]
            exact_mod_cast hjk)
          (P ^ k) := by
      intro k hk hjk
      have hr : 1 ≤ (j : ℝ) / (k : ℝ) := by
        rw [one_le_div (by positivity)]
        exact_mod_cast hjk
      have hp_eq : (List.ofFn (fun _ : Fin k ↦ P)).prod = P ^ k := by
        simp [List.ofFn_const, List.prod_replicate]
      rw [← hp_eq]
      exact (list_ofFn_prod_schatten k hk hr (fun _ ↦ P) (fun _ ↦ hP_mem)).1
    have hQP_schatten : ∀ (k : ℕ) (hjk : k + 1 ≤ j),
        TauCeti.IsSchatten ((j : ℝ) / ((k + 1 : ℕ) : ℝ))
          (by
            rw [one_le_div (by positivity)]
            exact_mod_cast hjk)
          (Q ∘L (P ^ k)) := by
      intro k hjk
      have hr : 1 ≤ (j : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        rw [one_le_div (by positivity)]
        exact_mod_cast hjk
      let g : Fin (k + 1) → H →L[ℂ] H := Fin.cons Q (fun _ : Fin k ↦ P)
      have hg_mem : ∀ i, TauCeti.IsSchatten (j : ℝ) hj_real (g i) :=
        Fin.cases hQ_mem fun _ ↦ hP_mem
      have hg_prod : (List.ofFn g).prod = Q ∘L (P ^ k) := by
        rw [List.ofFn_succ, List.prod_cons]
        simp [g, List.ofFn_const, List.prod_replicate]
        rfl
      rw [← hg_prod]
      exact (list_ofFn_prod_schatten (k + 1) (Nat.succ_pos k) hr g hg_mem).1
    have hQP_trace :
        (Q ∘L (P ^ (j - 1))).operatorTrace.re =
          2 * (ContinuousLinearMap.adjoint Y ∘L
            ((X ∘L ContinuousLinearMap.adjoint X) ^ (j - 1)) ∘L X).operatorTrace.re := by
      have hsplit : Q ∘L (P ^ (j - 1)) =
          (ContinuousLinearMap.adjoint Y ∘L X ∘L (P ^ (j - 1))) +
            (ContinuousLinearMap.adjoint X ∘L Y ∘L (P ^ (j - 1))) := by
        dsimp [Q]
        ext v
        simp [ContinuousLinearMap.comp_apply, add_apply]
      have hm1 : ContinuousLinearMap.adjoint Y ∘L X ∘L (P ^ (j - 1)) ∈
          ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
        have hcomp : X ∘L (P ^ (j - 1)) =
            ((X ∘L ContinuousLinearMap.adjoint X) ^ (j - 1)) ∘L X :=
          (comp_mul_adjoint_pow_mul X (j - 1)).symm
        rcases eq_or_lt_of_le hj with rfl | hj2
        · simp only [Nat.sub_self, pow_zero, ContinuousLinearMap.one_def,
            ContinuousLinearMap.comp_id]
          have h1 := isSchatten_congr (hp₂ := le_rfl) (Nat.cast_one : ((1 : ℕ) : ℝ) = 1) hYX_mem
          rw [TauCeti.IsSchatten, TauCeti.OperatorIdealFamily.schatten_one] at h1
          exact h1
        · have hj_ge2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
          let p' : ℝ := 2 * (j : ℝ) / (2 * (j : ℝ) - 1)
          have hm : 1 ≤ 2 * (j - 1) + 1 := by omega
          have hm_eq : ((2 * (j - 1) + 1 : ℕ) : ℝ) = 2 * (j : ℝ) - 1 := by
            push_cast [Nat.cast_sub hj]; ring
          have hp'_eq : p' = (2 * (j : ℝ)) / ((2 * (j - 1) + 1 : ℕ) : ℝ) := by
            dsimp [p']; rw [hm_eq]
          have hp'1 : 1 ≤ p' := by
            dsimp [p']; rw [one_le_div (by linarith)]; linarith
          have hpq' : 1 / p' + 1 / (2 * (j : ℝ)) = 1 := by
            dsimp [p']; rw [one_div_div]; field_simp [(by linarith : (j : ℝ) ≠ 0)]; ring
          obtain ⟨f, hf, hprod⟩ := altPow_eq_list_prod X (j - 1)
          have hf_mem : ∀ i, TauCeti.IsSchatten (2 * (j : ℝ)) hp2j (f i) := fun i ↦ by
            rcases hf i with hX1 | hXa1
            · rw [hX1]; exact hX_mem
            · rw [hXa1]; exact hXa_mem
          have hT := (list_ofFn_prod_schatten (2 * (j - 1) + 1) hm (hp'_eq ▸ hp'1) f hf_mem).1
          have hT' : TauCeti.IsSchatten p' hp'1 (X ∘L (P ^ (j - 1))) := by
            rw [hcomp, hprod]
            exact isSchatten_congr hp'_eq.symm hT
          rw [← ContinuousLinearMap.comp_assoc]
          exact TauCeti.adjoint_comp_mem_traceClass_of_holder hp'1 hp2j hpq' hY_mem hT'
      have hm2 : ContinuousLinearMap.adjoint X ∘L Y ∘L (P ^ (j - 1)) ∈
          ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
        have hdiff : ContinuousLinearMap.adjoint X ∘L Y ∘L (P ^ (j - 1)) =
            Q ∘L (P ^ (j - 1)) - ContinuousLinearMap.adjoint Y ∘L X ∘L (P ^ (j - 1)) := by
          rw [hsplit]; abel
        have hQP_tc : Q ∘L (P ^ (j - 1)) ∈
            ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
          have h1 := hQP_schatten (j - 1) (by omega)
          have hdiv1 : (j : ℝ) / ((j - 1 + 1 : ℕ) : ℝ) = 1 := by
            have heq : j - 1 + 1 = j := Nat.sub_add_cancel hj
            rw [heq, div_self (by positivity)]
          rw [TauCeti.IsSchatten, schatten_congr_op _ le_rfl hdiv1,
            TauCeti.OperatorIdealFamily.schatten_one] at h1
          exact h1
        rw [hdiff]
        exact Submodule.sub_mem _ hQP_tc hm1
      have hm2_tr : (ContinuousLinearMap.adjoint X ∘L Y ∘L (P ^ (j - 1))).operatorTrace.re =
          (ContinuousLinearMap.adjoint Y ∘L
            ((X ∘L ContinuousLinearMap.adjoint X) ^ (j - 1)) ∘L X).operatorTrace.re := by
        have hcyc2 : (ContinuousLinearMap.adjoint X ∘L Y ∘L (P ^ (j - 1))).operatorTrace =
            ((P ^ (j - 1)) ∘L (ContinuousLinearMap.adjoint X ∘L Y)).operatorTrace := by
          rcases eq_or_lt_of_le hj with rfl | hj2
          · simp [ContinuousLinearMap.one_def]
          · have h1m : 1 ≤ j - 1 := by omega
            have hlt : j - 1 ≤ j := by omega
            have hr1 : 1 ≤ (j : ℝ) / ((j - 1 : ℕ) : ℝ) := by
              rw [one_le_div (by positivity)]; exact_mod_cast hlt
            have hpq : 1 / (j : ℝ) + 1 / ((j : ℝ) / ((j - 1 : ℕ) : ℝ)) = 1 := by
              rw [one_div_div, Nat.cast_sub hj, Nat.cast_one]
              have hj0 : (j : ℝ) ≠ 0 := by positivity
              field_simp [hj0]
              ring
            rw [← ContinuousLinearMap.comp_assoc]
            exact TauCeti.operatorTrace_comp_comm_of_holder hj_real hr1 hpq hXY_mem
              (hpow_schatten (j - 1) h1m hlt)
        have hadj_id : (P ^ (j - 1)) ∘L (ContinuousLinearMap.adjoint X ∘L Y) =
            ContinuousLinearMap.adjoint
              (ContinuousLinearMap.adjoint Y ∘L
                ((X ∘L ContinuousLinearMap.adjoint X) ^ (j - 1)) ∘L X) := by
          have hadj_pow : ContinuousLinearMap.adjoint
              ((X ∘L ContinuousLinearMap.adjoint X) ^ (j - 1)) =
              (X ∘L ContinuousLinearMap.adjoint X) ^ (j - 1) := by
            have hbase : ContinuousLinearMap.adjoint (X ∘L ContinuousLinearMap.adjoint X) =
                X ∘L ContinuousLinearMap.adjoint X := by
              rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
            induction j - 1 with
            | zero => exact ContinuousLinearMap.adjoint_one
            | succ k ih =>
                calc ContinuousLinearMap.adjoint ((X ∘L ContinuousLinearMap.adjoint X) ^ (k + 1))
                    = ContinuousLinearMap.adjoint
                        (((X ∘L ContinuousLinearMap.adjoint X) ^ k) ∘L
                          (X ∘L ContinuousLinearMap.adjoint X)) := by
                        rw [pow_succ, ContinuousLinearMap.mul_def]
                  _ = ContinuousLinearMap.adjoint (X ∘L ContinuousLinearMap.adjoint X) ∘L
                        ContinuousLinearMap.adjoint ((X ∘L ContinuousLinearMap.adjoint X) ^ k) :=
                        ContinuousLinearMap.adjoint_comp _ _
                  _ = (X ∘L ContinuousLinearMap.adjoint X) ∘L
                        ((X ∘L ContinuousLinearMap.adjoint X) ^ k) := by rw [hbase, ih]
                  _ = (X ∘L ContinuousLinearMap.adjoint X) ^ (k + 1) := by
                        rw [← ContinuousLinearMap.mul_def, ← pow_succ']
          rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
            ContinuousLinearMap.adjoint_adjoint, hadj_pow, ← ContinuousLinearMap.comp_assoc,
            ← adjoint_comp_mul_adjoint_pow X (j - 1), ContinuousLinearMap.comp_assoc]
        rw [hcyc2, hadj_id, ContinuousLinearMap.operatorTrace_adjoint, Complex.star_def,
          Complex.conj_re]
      have hcomp_assoc : ContinuousLinearMap.adjoint Y ∘L X ∘L (P ^ (j - 1)) =
          ContinuousLinearMap.adjoint Y ∘L
            ((X ∘L ContinuousLinearMap.adjoint X) ^ (j - 1)) ∘L X := by
        rw [comp_mul_adjoint_pow_mul X (j - 1)]
      rw [hsplit, ContinuousLinearMap.operatorTrace_add_of_mem_traceClass hm1 hm2,
        Complex.add_re, hm2_tr, hcomp_assoc]
      ring
    have hterm_eq : ∀ r ∈ Finset.range j,
        ((P ^ r) ∘L Q ∘L (P ^ (j - 1 - r))).operatorTrace.re =
          2 * (ContinuousLinearMap.adjoint Y ∘L
            ((X ∘L ContinuousLinearMap.adjoint X) ^ (j - 1)) ∘L X).operatorTrace.re := by
      intro r hr
      have hr_lt : r < j := Finset.mem_range.mp hr
      have hcyc : ((P ^ r) ∘L Q ∘L (P ^ (j - 1 - r))).operatorTrace =
          (Q ∘L (P ^ (j - 1))).operatorTrace := by
        rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr_pos
        · simp [ContinuousLinearMap.one_def]
        · have hjk : r ≤ j := by omega
          have hjk2 : (j - 1 - r) + 1 ≤ j := by omega
          have hr1 : 1 ≤ (j : ℝ) / (r : ℝ) := by
            rw [one_le_div (by positivity)]; exact_mod_cast hjk
          have hr2 : 1 ≤ (j : ℝ) / (((j - 1 - r) + 1 : ℕ) : ℝ) := by
            rw [one_le_div (by positivity)]; exact_mod_cast hjk2
          have hpq : 1 / ((j : ℝ) / (r : ℝ)) +
              1 / ((j : ℝ) / (((j - 1 - r) + 1 : ℕ) : ℝ)) = 1 := by
            rw [one_div_div, one_div_div]
            have hr_eq : (j - 1 - r + 1 : ℕ) = j - r := by omega
            rw [hr_eq, Nat.cast_sub (by omega : r ≤ j)]
            have hj0 : (j : ℝ) ≠ 0 := by positivity
            field_simp [hj0]
            ring
          rw [TauCeti.operatorTrace_comp_comm_of_holder hr1 hr2 hpq
            (hpow_schatten r hr_pos hjk) (hQP_schatten (j - 1 - r) hjk2)]
          have hsum_exp : j - 1 - r + r = j - 1 := by omega
          rw [ContinuousLinearMap.comp_assoc Q,
            ← ContinuousLinearMap.mul_def (P ^ (j - 1 - r)) (P ^ r), ← pow_add, hsum_exp]
      rw [hcyc, hQP_trace]
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hpoly : ∃ (rem : ℝ → ℝ) (C : ℝ),
      (∀ t : ℝ,
        ((ContinuousLinearMap.adjoint (X + (t : ℂ) • Y) ∘L
          (X + (t : ℂ) • Y)) ^ j).operatorTrace.re =
        (P ^ j).operatorTrace.re +
          t * (2 * (j : ℝ) *
            (ContinuousLinearMap.adjoint Y ∘L
              ((X ∘L ContinuousLinearMap.adjoint X) ^ (j - 1)) ∘L X).operatorTrace.re) +
          t ^ 2 * rem t) ∧
      (∀ t : ℝ, |t| ≤ 1 → |rem t| ≤ C) := by
    refine ⟨fun t ↦ ∑ u ∈ U2, t ^ (weight u - 2) * c_coeff u,
      ∑ u ∈ U2, |c_coeff u|, fun t ↦ ?_, fun t ht ↦ ?_⟩
    · rw [hcoeff_sum t]
      have hpart : (Finset.univ : Finset (Fin j → Fin 3)) = U0 ∪ U1 ∪ U2 := by
        ext u
        simp only [Finset.mem_univ, Finset.mem_union, U0, U1, U2, Finset.mem_filter, true_and,
          true_iff]
        omega
      have hdisj01 : Disjoint U0 U1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
      have hdisj012 : Disjoint (U0 ∪ U1) U2 :=
        Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_filter.mpr fun _ _ h0 h2 ↦ by omega,
           Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega⟩
      rw [hpart, Finset.sum_union hdisj012, Finset.sum_union hdisj01]
      have hs0 : ∑ u ∈ U0, t ^ weight u * c_coeff u = (P ^ j).operatorTrace.re := by
        rw [← hU0_eq]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        simp only [U0, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp [hu]
      have hs1 : ∑ u ∈ U1, t ^ weight u * c_coeff u =
          t * (2 * (j : ℝ) *
            (ContinuousLinearMap.adjoint Y ∘L
              ((X ∘L ContinuousLinearMap.adjoint X) ^ (j - 1)) ∘L X).operatorTrace.re) := by
        rw [← hU1_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        simp only [U1, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp [hu]
      have hs2 : ∑ u ∈ U2, t ^ weight u * c_coeff u =
          t ^ 2 * ∑ u ∈ U2, t ^ (weight u - 2) * c_coeff u := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        simp only [U2, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hu]
      rw [hs0, hs1, hs2]
    · calc |∑ u ∈ U2, t ^ (weight u - 2) * c_coeff u|
          ≤ ∑ u ∈ U2, |t ^ (weight u - 2) * c_coeff u| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ u ∈ U2, |t| ^ (weight u - 2) * |c_coeff u| := by
              refine Finset.sum_congr rfl fun u _ ↦ by rw [abs_mul, abs_pow]
        _ ≤ ∑ u ∈ U2, 1 * |c_coeff u| := by
              refine Finset.sum_le_sum fun u _ ↦ ?_
              exact mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg t) ht) (abs_nonneg _)
        _ = ∑ u ∈ U2, |c_coeff u| := by simp
  obtain ⟨rem, C, hrem_eq, hrem_bd⟩ := hpoly
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hslope : ∀ᶠ t : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ,
      t⁻¹ • (((ContinuousLinearMap.adjoint (X + ((0 + t : ℝ) : ℂ) • Y) ∘L
          (X + ((0 + t : ℝ) : ℂ) • Y)) ^ j).operatorTrace.re -
        ((ContinuousLinearMap.adjoint (X + ((0 : ℝ) : ℂ) • Y) ∘L
          (X + ((0 : ℝ) : ℂ) • Y)) ^ j).operatorTrace.re) =
        (2 * (j : ℝ) *
          (ContinuousLinearMap.adjoint Y ∘L
            ((X ∘L ContinuousLinearMap.adjoint X) ^ (j - 1)) ∘L X).operatorTrace.re) +
          t * rem t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_ne : t ≠ 0 := by simpa using ht
    have h0 : ((ContinuousLinearMap.adjoint (X + ((0 : ℝ) : ℂ) • Y) ∘L
          (X + ((0 : ℝ) : ℂ) • Y)) ^ j).operatorTrace.re = (P ^ j).operatorTrace.re := by
      simp [P]
    rw [zero_add, h0, hrem_eq t, smul_eq_mul]
    field_simp [ht_ne]
    ring
  have htend_rem : Tendsto (fun t : ℝ ↦ t * rem t) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hC0 : 0 ≤ C := (abs_nonneg (rem 0)).trans (hrem_bd 0 (by norm_num))
    refine ⟨min 1 (ε / (C + 1)), lt_min zero_lt_one (div_pos hε (by positivity)),
      fun {t} _ ht_lt ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at ht_lt ⊢
    have ht1 : |t| ≤ 1 := (lt_of_lt_of_le ht_lt (min_le_left _ _)).le
    have htε : |t| < ε / (C + 1) := lt_of_lt_of_le ht_lt (min_le_right _ _)
    calc |t * rem t| = |t| * |rem t| := abs_mul _ _
      _ ≤ |t| * C := mul_le_mul_of_nonneg_left (hrem_bd t ht1) (abs_nonneg t)
      _ ≤ |t| * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
      _ < (ε / (C + 1)) * (C + 1) := by
            exact mul_lt_mul_of_pos_right htε (by positivity)
      _ = ε := div_mul_cancel₀ ε (by linarith)
  have htend_sum :
      Tendsto (fun t : ℝ ↦
        (2 * (j : ℝ) *
          (ContinuousLinearMap.adjoint Y ∘L
            ((X ∘L ContinuousLinearMap.adjoint X) ^ (j - 1)) ∘L X).operatorTrace.re) +
          t * rem t)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ)
        (𝓝 (2 * (j : ℝ) *
          (ContinuousLinearMap.adjoint Y ∘L
            ((X ∘L ContinuousLinearMap.adjoint X) ^ (j - 1)) ∘L X).operatorTrace.re)) := by
    simpa using tendsto_const_nhds.add htend_rem
  exact htend_sum.congr' (hslope.mono fun t ht ↦ ht.symm)

end HilbertSpaceTraceIdeals

end Papers.arxiv_2105_11642
