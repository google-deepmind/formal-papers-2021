module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaomeng Chen, Lingying Huang, Lidong He,
   Subhrakanti Dey, Ling Shi, "A Differential Private Method for Distributed Optimization in
   Directed Networks via State Decomposition", arXiv:2107.04370 (v2),
   https://arxiv.org/abs/2107.04370. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_04370.LyapunovRows12
public import Papers.arxiv_2107_04370.LyapunovRow3

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Expected Lyapunov System of SD-Push-Pull (Lemma 9, `\label{mainl}`)

Formalizes Lemma 9 (`\label{mainl}`, `\label{ine}`, `(13)`–`(15)`) of Chen, Huang, He, Dey, and
Shi (`arXiv:2107.04370v2`), proving:

* `Papers.«arxiv-2107.04370».sdPushPull_lyapunov_step`: under Assumptions 1–3, when `0 < η`,
  `η < 1 / L`, and `η' = effStepSize η u v < 1 / (μ + L)`, the expected Lyapunov vector
  `V_k = [𝔼‖x̄_k - x*‖₂², 𝔼‖x_k - 1_n x̄_k‖_{R'}², 𝔼‖ỹ_k - v ȳ_k‖_{C'}²]ᵀ` satisfies the
  componentwise linear system of inequalities `V_{k+1} ≤ A V_k + b` for every `k + 1 ≤ K`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix InnerProductSpace NNReal

namespace Papers.arxiv_2107_04370

private lemma integrable_finsetSum {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset β} {f : β → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finsetSum {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset β} {f : β → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finsetSum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_pi_coord_eq {n p K : ℕ} {θ : Fin n → ℝ}
    (hθ : ∀ i : Fin n, 0 < θ i) (t : Fin (K + 1))
    {F : (Fin (K + 1) → StepVec n p) → ℝ}
    (hFm : Measurable F) (hFnn : ∀ ξ, 0 ≤ F ξ)
    (hFi : Integrable F (noiseHorizonMeasure (p := p) θ K))
    (hFstep : ∀ ξ, Integrable (fun w : StepVec n p ↦ F (Function.update ξ t w))
      (noiseStepMeasure (p := p) θ))
    (hGi : Integrable (fun ξ ↦ ∫ w : StepVec n p, F (Function.update ξ t w) ∂
      (noiseStepMeasure (p := p) θ)) (noiseHorizonMeasure (p := p) θ K)) :
    ∫ ξ, (∫ w : StepVec n p, F (Function.update ξ t w) ∂(noiseStepMeasure (p := p) θ)) ∂
        (noiseHorizonMeasure (p := p) θ K) =
      ∫ ξ, F ξ ∂(noiseHorizonMeasure (p := p) θ K) := by
  let S := noiseStepMeasure (p := p) θ
  have _ := isProbabilityMeasure_noiseStepMeasure (p := p) hθ
  let P : Measure (Fin (K + 1) → StepVec n p) := Measure.pi (fun _ ↦ S)
  let κ : (Fin (K + 1) → StepVec n p) → Measure (Fin (K + 1) → StepVec n p) :=
    fun ξ ↦ S.map (Function.update ξ t)
  have hκ_meas : Measurable κ := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    let g : (Fin (K + 1) → StepVec n p) → StepVec n p → ℝ≥0∞ :=
      fun ξ w ↦ (Function.update ξ t ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) w
    have hg : Measurable (Function.uncurry g) :=
      measurable_const.indicator (hs.preimage (measurable_update' (a := t)))
    have hrew : (fun ξ ↦ κ ξ s) = fun ξ ↦ ∫⁻ w, g ξ w ∂S := by
      ext ξ
      rw [Measure.map_apply (measurable_update ξ) hs, ← one_mul (S _),
        ← lintegral_indicator_const ((measurable_update ξ) hs) (1 : ℝ≥0∞)]
    rw [hrew]; exact hg.lintegral_prod_right
  have hsplit : P = P.bind κ := by
    refine Measure.pi_eq fun s hs ↦ ?_
    have hS : MeasurableSet (Set.univ.pi s) :=
      MeasurableSet.pi Set.countable_univ fun k _ ↦ hs k
    rw [Measure.bind_apply hS hκ_meas.aemeasurable]
    let S₀ : Set (Fin (K + 1)) := {k : Fin (K + 1) | k ≠ t}
    have hinner : ∀ ξ, κ ξ (Set.univ.pi s) = (S₀.pi s).indicator (fun _ ↦ S (s t)) ξ := fun ξ ↦ by
      rw [Measure.map_apply (measurable_update ξ) hS]
      by_cases hx : ξ ∈ S₀.pi s
      · rw [show Function.update ξ t ⁻¹' Set.univ.pi s = s t by
            ext w; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
            exact ⟨fun h ↦ by simpa using h t, fun hw k ↦ if hk : k = t then
              by subst hk; simpa using hw else by rw [Function.update_of_ne hk]; exact hx k hk⟩,
          Set.indicator_of_mem hx]
      · rw [show Function.update ξ t ⁻¹' Set.univ.pi s = ∅ by
            ext w; simp only [S₀, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
              Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall] at hx ⊢
            obtain ⟨k, hk, hxk⟩ := hx; exact ⟨k, by rwa [Function.update_of_ne hk]⟩,
          measure_empty, Set.indicator_of_notMem hx]
    have hS0 : S₀.pi s = Set.univ.pi (Function.update s t Set.univ) := by
      ext ξ; simp only [S₀, Set.mem_pi, Set.mem_ofPred_eq, Set.mem_univ, forall_true_left]
      exact ⟨fun hx k ↦ if hk : k = t then by subst hk; simp else by simpa [hk] using hx k hk,
        fun hx k hk ↦ by simpa [hk] using hx k⟩
    simp_rw [hinner]
    rw [lintegral_indicator (MeasurableSet.pi (Set.to_countable _) fun k _ ↦ hs k),
      setLIntegral_const, hS0, Measure.pi_pi,
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ S (Function.update s t Set.univ k))
        (Finset.mem_univ t),
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ S (s k)) (Finset.mem_univ t)]
    simp only [Function.update_self, measure_univ, one_mul]
    exact congrArg (S (s t) * ·) (Finset.prod_congr rfl fun k hk ↦
      congrArg S (Function.update_of_ne (Finset.ne_of_mem_erase hk) Set.univ s))
  have hFiP : Integrable F P := hFi
  have hGiP : Integrable (fun ξ ↦ ∫ w : StepVec n p, F (Function.update ξ t w) ∂S) P := hGi
  have hGnn : ∀ ξ, 0 ≤ ∫ w : StepVec n p, F (Function.update ξ t w) ∂S :=
    fun ξ ↦ integral_nonneg fun w ↦ hFnn _
  change ∫ ξ, (∫ w : StepVec n p, F (Function.update ξ t w) ∂S) ∂P = ∫ ξ, F ξ ∂P
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hGnn) hGiP.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hFnn) hFiP.aestronglyMeasurable]
  refine congrArg ENNReal.toReal ?_
  conv_rhs => rw [hsplit]
  rw [Measure.lintegral_bind hκ_meas.aemeasurable (by fun_prop)]
  refine lintegral_congr fun ξ ↦ ?_
  have hmap : ∫⁻ η, ENNReal.ofReal (F η) ∂(κ ξ) =
      ∫⁻ w, ENNReal.ofReal (F (Function.update ξ t w)) ∂S :=
    lintegral_map (by fun_prop) (measurable_update ξ)
  rw [hmap, ← ofReal_integral_eq_lintegral_ofReal (hFstep ξ) (ae_of_all _ fun w ↦ hFnn _)]

private lemma sdLyapVec_ext_nonneg {n p : ℕ} [NeZero n] {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hCost : IsStrongConvexSmoothCost μ L f g)
    (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    (normR' : (Fin n → ℝ) → ℝ) (normC' : (Fin n ⊕ Fin n → ℝ) → ℝ)
    (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ)
    (ξ : ℕ → StepVec n p) (m : ℕ) (i : Fin 3) :
    0 ≤ sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ m i := by
  rw [sdLyapVec_def]
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · change 0 ≤ ‖_‖ ^ 2; positivity
  · change 0 ≤ (_) ^ 2; positivity
  · change 0 ≤ (_) ^ 2; positivity
  · omega

private lemma integrable_extendHorizonNoise_update_coord {n p K : ℕ} {θ : Fin n → ℝ}
    (hθ : ∀ i : Fin n, 0 < θ i) (ξ : Fin (K + 1) → StepVec n p)
    (t : Fin (K + 1)) (s : ℕ) (j : Fin n) :
    Integrable (fun w : StepVec n p ↦
      ‖extendHorizonNoise (Function.update ξ t w) s j‖ ^ 2)
      (noiseStepMeasure (p := p) θ) := by
  have _ := isProbabilityMeasure_noiseStepMeasure (p := p) hθ
  by_cases hsK : s ≤ K
  · by_cases hst : (⟨s, Nat.lt_succ_of_le hsK⟩ : Fin (K + 1)) = t
    · subst hst
      simp only [extendHorizonNoise_def, hsK, ↓reduceDIte, Function.update_self]
      exact integrable_noiseStep_norm_sq hθ j
    · simp only [extendHorizonNoise_def, hsK, ↓reduceDIte, Function.update_of_ne hst]
      exact integrable_const _
  · simp only [extendHorizonNoise_def, hsK, ↓reduceDIte]
    exact integrable_const _

private lemma sdLyapVec_extendHorizon_update_one {n p : ℕ} [NeZero n] {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hCost : IsStrongConvexSmoothCost μ L f g)
    (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    (normR' : (Fin n → ℝ) → ℝ) (normC' : (Fin n ⊕ Fin n → ℝ) → ℝ)
    (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ)
    {K k m : ℕ} (hk : k ≤ K) (hm : m ≤ K) (j : Fin 3)
    (ξ : Fin (K + 1) → StepVec n p) (w : StepVec n p) :
    sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
      (extendHorizonNoise (Function.update ξ ⟨k, Nat.lt_succ_of_le hk⟩ w)) m j =
    sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
      (Function.update (extendHorizonNoise ξ) k w) m j := by
  refine congrFun (sdLyapVec_congr_prefix hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
    fun s hs ↦ ?_) j
  have hsK : s ≤ K := by omega
  by_cases hsk : s = k
  · subst hsk; simp [extendHorizonNoise_def, hsK]
  · have hne : (⟨s, Nat.lt_succ_of_le hsK⟩ : Fin (K + 1)) ≠ ⟨k, Nat.lt_succ_of_le hk⟩ := by
      intro h; exact hsk (congrArg Fin.val h)
    simp [extendHorizonNoise_def, hsK, Function.update_of_ne hne, Function.update_of_ne hsk]

private lemma integral_sum_extendHorizon_update_le {n p K : ℕ} [NeZero n] {θ : Fin n → ℝ}
    (hθ : ∀ i : Fin n, 0 < θ i) (ξ : Fin (K + 1) → StepVec n p)
    {m r : ℕ} (hrK : r ≤ K) (hrm : r < m) :
    ∫ w : StepVec n p, ∑ s ∈ Finset.range m, ∑ j : Fin n,
        ‖extendHorizonNoise (Function.update ξ ⟨r, Nat.lt_succ_of_le hrK⟩ w) s j‖ ^ 2 ∂
        (noiseStepMeasure (p := p) θ) ≤
      2 * (p : ℝ) * (Finset.univ.sup' Finset.univ_nonempty θ) ^ 2 * (n : ℝ) +
        ∑ s ∈ Finset.range m, ∑ j : Fin n, ‖extendHorizonNoise ξ s j‖ ^ 2 := by
  have _ := isProbabilityMeasure_noiseStepMeasure (p := p) hθ
  let t : Fin (K + 1) := ⟨r, Nat.lt_succ_of_le hrK⟩
  rw [integral_finsetSum fun s _ ↦ integrable_finsetSum fun j _ ↦
    integrable_extendHorizonNoise_update_coord hθ ξ t s j]
  have hr_mem : r ∈ Finset.range m := Finset.mem_range.mpr hrm
  rw [← Finset.add_sum_erase _ _ hr_mem,
    ← Finset.add_sum_erase (Finset.range m)
      (fun s ↦ ∑ j : Fin n, ‖extendHorizonNoise ξ s j‖ ^ 2) hr_mem]
  have htr : ∫ w : StepVec n p, ∑ j : Fin n,
      ‖extendHorizonNoise (Function.update ξ t w) r j‖ ^ 2 ∂(noiseStepMeasure (p := p) θ) ≤
      2 * (p : ℝ) * (Finset.univ.sup' Finset.univ_nonempty θ) ^ 2 * (n : ℝ) +
        ∑ j : Fin n, ‖extendHorizonNoise ξ r j‖ ^ 2 := by
    simp_rw [show ∀ w : StepVec n p, ∀ j : Fin n,
        extendHorizonNoise (Function.update ξ t w) r j = w j by
      intro w j; simp [extendHorizonNoise_def, hrK, t]]
    rw [integral_finsetSum fun j _ ↦ integrable_noiseStep_norm_sq hθ j]
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      integral_noiseStep_norm_sq_le (p := p) hθ j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hnn_r : 0 ≤ ∑ j : Fin n, ‖extendHorizonNoise ξ r j‖ ^ 2 := by positivity
    linarith [show (n : ℝ) * (2 * (p : ℝ) * (Finset.univ.sup' Finset.univ_nonempty θ) ^ 2) =
      2 * (p : ℝ) * (Finset.univ.sup' Finset.univ_nonempty θ) ^ 2 * (n : ℝ) by ring]
  have hrest : ∑ s ∈ (Finset.range m).erase r,
      ∫ w : StepVec n p, ∑ j : Fin n,
        ‖extendHorizonNoise (Function.update ξ t w) s j‖ ^ 2 ∂(noiseStepMeasure (p := p) θ) =
      ∑ s ∈ (Finset.range m).erase r, ∑ j : Fin n, ‖extendHorizonNoise ξ s j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hne : s ≠ r := Finset.ne_of_mem_erase hs
    by_cases hsK : s ≤ K
    · have hst : (⟨s, Nat.lt_succ_of_le hsK⟩ : Fin (K + 1)) ≠ t := by
        intro h; exact hne (congrArg Fin.val h)
      simp [extendHorizonNoise_def, hsK, Function.update_of_ne hst, integral_const, probReal_univ]
    · simp [extendHorizonNoise_def, hsK]
  dsimp only [t] at htr hrest
  linarith

/-- Lemma 9 (`\label{mainl}`, `\label{ine}`, `(13)`–`(15)`): Under Assumptions 1–3
(`IsStrongConvexSmoothCost`, `IsValidWeightMatrices`, `CommonSpanningRoot`), when `0 < η`,
`η < 1 / L`, and `η' = effStepSize η u v < 1 / (μ + L)`, the expected Lyapunov vector
`V_k = [𝔼‖x̄_k - x*‖₂², 𝔼‖x_k - 1_n x̄_k‖_{R'}², 𝔼‖ỹ_k - v ȳ_k‖_{C'}²]ᵀ` satisfies the
componentwise linear system of inequalities `V_{k+1} ≤ A V_k + b` for every `k + 1 ≤ K`. -/
theorem sdPushPull_lyapunov_step {n p : ℕ} [NeZero n] {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hCost : IsStrongConvexSmoothCost μ L f g)
    {R Ctilde : Matrix (Fin n) (Fin n) ℝ} {α β : Fin n → ℝ}
    (hValid : IsValidWeightMatrices R Ctilde α β)
    {u : Fin n → ℝ} (hunn : ∀ i, 0 ≤ u i) (huR : ∀ j, ∑ i, u i * R i j = u j)
    (huSum : ∑ i, u i = n)
    {v : Fin n ⊕ Fin n → ℝ}
    (hvC : ∀ a : Fin n ⊕ Fin n, ∑ b : Fin n ⊕ Fin n, stateDecompMatrix Ctilde α β a b * v b = v a)
    (hvSum : ∑ a : Fin n ⊕ Fin n, v a = n)
    (huTv : 0 < ∑ i : Fin n, u i * v (Sum.inl i))
    {η : ℝ} (hη0 : 0 < η) (hηL : η < 1 / L) (hη' : effStepSize η u v < 1 / (μ + L))
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    {normR' : (Fin n → ℝ) → ℝ} (hnormR' : IsVectorNorm normR')
    (hR'_low : ∀ x, l2VecNorm x ≤ normR' x)
    {normC' : (Fin n ⊕ Fin n → ℝ) → ℝ} (hnormC' : IsVectorNorm normC')
    (hC'_low : ∀ y, l2VecNorm y ≤ normC' y)
    {σ_R σ_C δ_R2 δ_RC δ_C2 : ℝ}
    (hσR0 : 0 ≤ σ_R) (hσR1 : σ_R < 1) (hσC0 : 0 ≤ σ_C) (hσC1 : σ_C < 1)
    (hδR2 : 1 ≤ δ_R2) (hδRC : 1 ≤ δ_RC) (hδC2 : 1 ≤ δ_C2)
    (hcontrR : ∀ x : Fin n → ℝ,
      normR' ((R - (1 / (n : ℝ)) • Matrix.vecMulVec (fun _ ↦ 1) u).mulVec x) ≤ σ_R * normR' x)
    (hcontrC : ∀ y : Fin n ⊕ Fin n → ℝ,
      normC' ((stateDecompMatrix Ctilde α β -
        (1 / (n : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)).mulVec y) ≤ σ_C * normC' y)
    (hC2_up : ∀ y : Fin n ⊕ Fin n → ℝ, normC' y ≤ δ_C2 * l2VecNorm y)
    {θ : Fin n → ℝ} (hθ : ∀ i : Fin n, 0 < θ i) (K k : ℕ) (hk : k + 1 ≤ K) (i : Fin 3) :
    let P := noiseHorizonMeasure (p := p) θ K
    let V (m : ℕ) (j : Fin 3) : ℝ :=
      ∫ ξ, sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
        (extendHorizonNoise ξ) m j ∂P
    let A := sdTransitionMatrix μ L η σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v
    let b := sdNoiseVec n p η σ_R σ_C δ_R2 δ_C2 R normR' u v θ
    V (k + 1) i ≤ (A.mulVec (V k)) i + b i := by
  dsimp only
  set P := noiseHorizonMeasure (p := p) θ K
  set S := noiseStepMeasure (p := p) θ
  have _ := isProbabilityMeasure_noiseStepMeasure (p := p) hθ
  have _ := isProbabilityMeasure_noiseHorizonMeasure (p := p) hθ K
  set V : ℕ → Fin 3 → ℝ := fun m j ↦
    ∫ ξ, sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
      (extendHorizonNoise ξ) m j ∂P
  set A := sdTransitionMatrix μ L η σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v
  set b := sdNoiseVec n p η σ_R σ_C δ_R2 δ_C2 R normR' u v θ
  have hC := hValid.stateDecompMatrix_mem_colStochastic
  have hint_V (m : ℕ) (j : Fin 3) : Integrable (fun ξ : Fin (K + 1) → StepVec n p ↦
      sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
        (extendHorizonNoise ξ) m j) P :=
    integrable_sdLyapVec_horizon hCost R Ctilde α β η x₀ y₀α y₀β hnormR' hnormC' u v hθ K m j
  let t₀ : Fin (K + 1) := ⟨k, by omega⟩
  let t₁ : Fin (K + 1) := ⟨k + 1, by omega⟩
  have hupd_eq_k (ξ : Fin (K + 1) → StepVec n p) (w : StepVec n p) :
      sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
        (extendHorizonNoise (Function.update ξ t₀ w)) k 2 =
      sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
        (Function.update (extendHorizonNoise ξ) k w) k 2 :=
    sdLyapVec_extendHorizon_update_one hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
      (by omega) (by omega) 2 ξ w
  have hint_cond_k2 : Integrable (fun ξ : Fin (K + 1) → StepVec n p ↦
      ∫ w : StepVec n p, sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
        (Function.update (extendHorizonNoise ξ) k w) k 2 ∂S) P := by
    simp_rw [← hupd_eq_k]
    obtain ⟨hm, A_m, B_m, _, hBm, hbd⟩ :=
      sdLyapVec_measurable_and_sq_bound hCost R Ctilde α β η x₀ y₀α y₀β hnormR' hnormC' u v k 2
    have hmeas : Measurable (fun ξ : Fin (K + 1) → StepVec n p ↦
        ∫ w : StepVec n p, sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
          (extendHorizonNoise (Function.update ξ t₀ w)) k 2 ∂S) := by
      have hp : Measurable (fun q : (Fin (K + 1) → StepVec n p) × StepVec n p ↦
          sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
            (extendHorizonNoise (Function.update q.1 t₀ q.2)) k 2) :=
        (hm.comp measurable_extendHorizon').comp (measurable_update' (a := t₀))
      exact hp.stronglyMeasurable.integral_prod_right'.measurable
    have hdom : Integrable (fun ξ : Fin (K + 1) → StepVec n p ↦
        A_m + B_m * (2 * (p : ℝ) * (Finset.univ.sup' Finset.univ_nonempty θ) ^ 2 * (n : ℝ) +
          ∑ s ∈ Finset.range (k + 2), ∑ j : Fin n, ‖extendHorizonNoise ξ s j‖ ^ 2)) P :=
      (integrable_const A_m).add (((integrable_const _).add
        (integrable_finsetSum fun s _ ↦ integrable_finsetSum fun j _ ↦
          integrable_extendHorizon_norm_sq hθ K s j)).const_mul B_m)
    refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    have hnn : 0 ≤ ∫ w : StepVec n p, sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
        (extendHorizonNoise (Function.update ξ t₀ w)) k 2 ∂S :=
      integral_nonneg fun w ↦ sdLyapVec_ext_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rw [Real.norm_of_nonneg hnn]
    have hdom_w : Integrable (fun w : StepVec n p ↦
        B_m * ∑ s ∈ Finset.range (k + 2), ∑ j : Fin n,
          ‖extendHorizonNoise (Function.update ξ t₀ w) s j‖ ^ 2) S :=
      (integrable_finsetSum (s := Finset.range (k + 2)) fun s _ ↦
        integrable_finsetSum (s := Finset.univ) fun j _ ↦
          integrable_extendHorizonNoise_update_coord hθ ξ t₀ s j).const_mul B_m
    refine (integral_mono
      (integrable_sdLyapVec_horizon_coord hCost R Ctilde α β η x₀ y₀α y₀β hnormR' hnormC' u v
        hθ K k 2 t₀ ξ)
      ((integrable_const A_m).add hdom_w)
      fun w ↦ hbd _).trans ?_
    have ha1 := integral_add (integrable_const A_m) hdom_w
    simp only [Pi.add_apply]
    rw [ha1, integral_const_mul, integral_const, probReal_univ, one_smul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (integral_sum_extendHorizon_update_le hθ ξ (m := k + 2) (r := k) (by omega) (by omega)) hBm)
  have hint_cond_k2_eq : ∫ ξ : Fin (K + 1) → StepVec n p,
      (∫ w : StepVec n p, sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
        (Function.update (extendHorizonNoise ξ) k w) k 2 ∂S) ∂P = V k 2 := by
    have h1 : (fun ξ : Fin (K + 1) → StepVec n p ↦
        ∫ w : StepVec n p, sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
          (Function.update (extendHorizonNoise ξ) k w) k 2 ∂S) =
        fun ξ ↦ ∫ w : StepVec n p, sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
          (extendHorizonNoise (Function.update ξ t₀ w)) k 2 ∂S := by
      ext ξ; exact integral_congr_ae (ae_of_all _ fun w ↦ (hupd_eq_k ξ w).symm)
    rw [h1]
    obtain ⟨hm, _, _, _, _, _⟩ :=
      sdLyapVec_measurable_and_sq_bound hCost R Ctilde α β η x₀ y₀α y₀β hnormR' hnormC' u v k 2
    have hres := integral_pi_coord_eq hθ t₀ (hm.comp measurable_extendHorizon')
      (fun ξ ↦ sdLyapVec_ext_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      (hint_V k 2)
      (fun ξ ↦ integrable_sdLyapVec_horizon_coord hCost R Ctilde α β η x₀ y₀α y₀β hnormR' hnormC'
        u v hθ K k 2 t₀ ξ)
      (by have h1' := hint_cond_k2; rw [h1] at h1'; exact h1')
    dsimp only [Function.comp_apply] at hres
    exact hres
  rcases i with ⟨_ | _ | _ | r, hr⟩
  · -- Row 0
    obtain ⟨hm0, _, _, _, _, _⟩ :=
      sdLyapVec_measurable_and_sq_bound hCost R Ctilde α β η x₀ y₀α y₀β hnormR' hnormC' u v
        (k + 1) 0
    let G0 (ξ : Fin (K + 1) → StepVec n p) : ℝ :=
      (1 - effStepSize η u v * μ) *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v (extendHorizonNoise ξ) k 0 +
      sdConst1 μ L u v * η *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v (extendHorizonNoise ξ) k 1 +
      sdConst2 μ u v * η * ∫ w : StepVec n p,
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
          (Function.update (extendHorizonNoise ξ) k w) k 2 ∂S +
      sdConst3Rep n p u v * η ^ 2 * (Finset.univ.sup' Finset.univ_nonempty θ) ^ 2
    have hGi0 : Integrable G0 P :=
      ((((hint_V k 0).const_mul _).add ((hint_V k 1).const_mul _)).add
        (hint_cond_k2.const_mul _)).add (integrable_const _)
    have hGnn0 : ∀ ξ, 0 ≤ G0 ξ := by
      intro ξ
      have h1 : 0 ≤ 1 - effStepSize η u v * μ := by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
        have hsum_pos : 0 < μ + L := add_pos hCost.1 hCost.2.1
        have hlt := (lt_div_iff₀ hsum_pos).mp hη'
        have hpos : 0 < effStepSize η u v := mul_pos (div_pos hη0 hn_pos) huTv
        nlinarith [hCost.1, hCost.2.1]
      have hμ := hCost.1
      have h2 : 0 ≤ sdConst1 μ L u v := by simp only [sdConst1_def]; positivity
      have h3 : 0 ≤ sdConst2 μ u v := by simp only [sdConst2_def]; positivity
      have h4 : 0 ≤ sdConst3Rep n p u v := by
        simp only [sdConst3Rep_def, sdConst3_def]; positivity
      have hv0 := sdLyapVec_ext_nonneg hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
        (extendHorizonNoise ξ) k 0
      have hv1 := sdLyapVec_ext_nonneg hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
        (extendHorizonNoise ξ) k 1
      have hv2 : 0 ≤ ∫ w : StepVec n p, sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
          (Function.update (extendHorizonNoise ξ) k w) k 2 ∂S :=
        integral_nonneg fun w ↦ sdLyapVec_ext_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      dsimp [G0]; positivity
    have hmono0 := integral_pi_coord_mono hθ t₀ (hm0.comp measurable_extendHorizon')
      (fun ξ ↦ sdLyapVec_ext_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      (fun ξ ↦ integrable_sdLyapVec_horizon_coord hCost R Ctilde α β η x₀ y₀α y₀β hnormR' hnormC'
        u v hθ K (k + 1) 0 t₀ ξ)
      hGi0 hGnn0 fun ξ ↦ by
        dsimp only [Function.comp_apply, t₀]
        simp_rw [sdLyapVec_extendHorizon_update_one
          hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v (k := k) (by omega) hk 0 ξ]
        exact sdLyap_row0_cond hCost hC hunn huR huSum huTv hη0 hη' x₀ y₀α y₀β hnormR' hR'_low
          hnormC' hC'_low hθ (extendHorizonNoise ξ) k
    have hG0_int : ∫ ξ, G0 ξ ∂P = (A.mulVec (V k)) 0 + b 0 := by
      dsimp [G0]
      have hi0 := (hint_V k 0).const_mul (1 - effStepSize η u v * μ)
      have hi1 := (hint_V k 1).const_mul (sdConst1 μ L u v * η)
      have hi2 := hint_cond_k2.const_mul (sdConst2 μ u v * η)
      have hi3 : Integrable (fun _ : Fin (K + 1) → StepVec n p ↦
          sdConst3Rep n p u v * η ^ 2 * (Finset.univ.sup' Finset.univ_nonempty θ) ^ 2) P :=
        integrable_const _
      have ha1 := integral_add ((hi0.add hi1).add hi2) hi3
      have ha2 := integral_add (hi0.add hi1) hi2
      have ha3 := integral_add hi0 hi1
      simp only [Pi.add_apply] at ha1 ha2 ha3
      rw [ha1, ha2, ha3, integral_const_mul, integral_const_mul, integral_const_mul,
        hint_cond_k2_eq]
      simp only [integral_const, probReal_univ, one_smul, A, b, sdTransitionMatrix_def,
        sdNoiseVec_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, V]
    dsimp only [Function.comp_apply] at hmono0
    change V (k + 1) 0 ≤ ∫ ξ, G0 ξ ∂P at hmono0
    change V (k + 1) 0 ≤ (A.mulVec (V k)) 0 + b 0
    linarith [hmono0, hG0_int]
  · -- Row 1
    obtain ⟨hm1, _, _, _, _, _⟩ :=
      sdLyapVec_measurable_and_sq_bound hCost R Ctilde α β η x₀ y₀α y₀β hnormR' hnormC' u v
        (k + 1) 1
    let G1 (ξ : Fin (K + 1) → StepVec n p) : ℝ :=
      sdConst4 L σ_R δ_R2 normR' v * η ^ 2 *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v (extendHorizonNoise ξ) k 0 +
      ((1 + σ_R ^ 2) / 2 + sdConst5 L σ_R δ_R2 normR' v * η ^ 2) *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v (extendHorizonNoise ξ) k 1 +
      sdConst6 σ_R δ_RC normR' normC' * η ^ 2 * ∫ w : StepVec n p,
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
          (Function.update (extendHorizonNoise ξ) k w) k 2 ∂S +
      sdConst7 n p σ_R δ_R2 normR' v * η ^ 2 * (Finset.univ.sup' Finset.univ_nonempty θ) ^ 2
    have hGi1 : Integrable G1 P :=
      ((((hint_V k 0).const_mul _).add ((hint_V k 1).const_mul _)).add
        (hint_cond_k2.const_mul _)).add (integrable_const _)
    have hGnn1 : ∀ ξ, 0 ≤ G1 ξ := by
      intro ξ
      have h1mR : 0 < 1 - σ_R ^ 2 := by nlinarith
      have h1 : 0 ≤ sdConst4 L σ_R δ_R2 normR' v := by
        simp only [sdConst4_def]; have := hnormR'.nonneg (fun i ↦ v (Sum.inl i)); positivity
      have h2 : 0 ≤ sdConst5 L σ_R δ_R2 normR' v := by
        simp only [sdConst5_def]; have := hnormR'.nonneg (fun i ↦ v (Sum.inl i)); positivity
      have h3 : 0 ≤ sdConst6 σ_R δ_RC normR' normC' := by
        simp only [sdConst6_def, sdOpNormT_def]; positivity
      have h4 : 0 ≤ sdConst7 n p σ_R δ_R2 normR' v := by
        simp only [sdConst7_def]; have := hnormR'.nonneg (fun i ↦ v (Sum.inl i)); positivity
      have hv0 := sdLyapVec_ext_nonneg hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
        (extendHorizonNoise ξ) k 0
      have hv1 := sdLyapVec_ext_nonneg hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
        (extendHorizonNoise ξ) k 1
      have hv2 : 0 ≤ ∫ w : StepVec n p, sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
          (Function.update (extendHorizonNoise ξ) k w) k 2 ∂S :=
        integral_nonneg fun w ↦ sdLyapVec_ext_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      dsimp [G1]; positivity
    have hmono1 := integral_pi_coord_mono hθ t₀ (hm1.comp measurable_extendHorizon')
      (fun ξ ↦ sdLyapVec_ext_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      (fun ξ ↦ integrable_sdLyapVec_horizon_coord hCost R Ctilde α β η x₀ y₀α y₀β hnormR' hnormC'
        u v hθ K (k + 1) 1 t₀ ξ)
      hGi1 hGnn1 fun ξ ↦ by
        dsimp only [Function.comp_apply, t₀]
        simp_rw [sdLyapVec_extendHorizon_update_one
          hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v (k := k) (by omega) hk 1 ξ]
        exact sdLyap_row1_cond hCost hValid.1 hC huR huSum hη0 x₀ y₀α y₀β
          hnormR' hR'_low hnormC' hσR0 hσR1 hδR2 hδRC hcontrR hθ (extendHorizonNoise ξ) k
    have hG1_int : ∫ ξ, G1 ξ ∂P = (A.mulVec (V k)) 1 + b 1 := by
      dsimp [G1]
      have hi0 := (hint_V k 0).const_mul (sdConst4 L σ_R δ_R2 normR' v * η ^ 2)
      have hi1 := (hint_V k 1).const_mul
        ((1 + σ_R ^ 2) / 2 + sdConst5 L σ_R δ_R2 normR' v * η ^ 2)
      have hi2 := hint_cond_k2.const_mul (sdConst6 σ_R δ_RC normR' normC' * η ^ 2)
      have hi3 : Integrable (fun _ : Fin (K + 1) → StepVec n p ↦
          sdConst7 n p σ_R δ_R2 normR' v * η ^ 2 *
            (Finset.univ.sup' Finset.univ_nonempty θ) ^ 2) P :=
        integrable_const _
      have ha1 := integral_add ((hi0.add hi1).add hi2) hi3
      have ha2 := integral_add (hi0.add hi1) hi2
      have ha3 := integral_add hi0 hi1
      simp only [Pi.add_apply] at ha1 ha2 ha3
      rw [ha1, ha2, ha3, integral_const_mul, integral_const_mul, integral_const_mul,
        hint_cond_k2_eq]
      simp only [integral_const, probReal_univ, one_smul, A, b, sdTransitionMatrix_def,
        sdNoiseVec_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, V]
    dsimp only [Function.comp_apply] at hmono1
    change V (k + 1) 1 ≤ ∫ ξ, G1 ξ ∂P at hmono1
    change V (k + 1) 1 ≤ (A.mulVec (V k)) 1 + b 1
    linarith [hmono1, hG1_int]
  · -- Row 2: iterated integration over `t₁ = k + 1` and `t₀ = k`
    obtain ⟨hm2, A_m, B_m, _, hBm, hbd⟩ :=
      sdLyapVec_measurable_and_sq_bound hCost R Ctilde α β η x₀ y₀α y₀β hnormR' hnormC' u v
        (k + 1) 2
    let H1 (ξ : Fin (K + 1) → StepVec n p) : ℝ :=
      ∫ w₁ : StepVec n p, sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
        (extendHorizonNoise (Function.update ξ t₁ w₁)) (k + 1) 2 ∂S
    have hH1_meas : Measurable H1 := by
      have hp : Measurable (fun q : (Fin (K + 1) → StepVec n p) × StepVec n p ↦
          sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
            (extendHorizonNoise (Function.update q.1 t₁ q.2)) (k + 1) 2) :=
        (hm2.comp measurable_extendHorizon').comp (measurable_update' (a := t₁))
      exact hp.stronglyMeasurable.integral_prod_right'.measurable
    have hH1_bound (ξ : Fin (K + 1) → StepVec n p) :
        H1 ξ ≤ A_m + B_m * (2 * (p : ℝ) * (Finset.univ.sup' Finset.univ_nonempty θ) ^ 2 * (n : ℝ) +
          ∑ s ∈ Finset.range (k + 3), ∑ j : Fin n, ‖extendHorizonNoise ξ s j‖ ^ 2) := by
      have hdom_w : Integrable (fun w₁ : StepVec n p ↦
          B_m * ∑ s ∈ Finset.range (k + 3), ∑ j : Fin n,
            ‖extendHorizonNoise (Function.update ξ t₁ w₁) s j‖ ^ 2) S :=
        (integrable_finsetSum (s := Finset.range (k + 3)) fun s _ ↦
          integrable_finsetSum (s := Finset.univ) fun j _ ↦
            integrable_extendHorizonNoise_update_coord hθ ξ t₁ s j).const_mul B_m
      refine (integral_mono
        (integrable_sdLyapVec_horizon_coord hCost R Ctilde α β η x₀ y₀α y₀β hnormR' hnormC' u v
          hθ K (k + 1) 2 t₁ ξ)
        ((integrable_const A_m).add hdom_w)
        fun w₁ ↦ hbd _).trans ?_
      have ha1 := integral_add (integrable_const A_m) hdom_w
      simp only [Pi.add_apply]
      rw [ha1, integral_const_mul, integral_const, probReal_univ, one_smul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (integral_sum_extendHorizon_update_le hθ ξ (m := k + 3) (r := k + 1) hk (by omega)) hBm)
    have hH1_int : Integrable H1 P := by
      have hdom : Integrable (fun ξ : Fin (K + 1) → StepVec n p ↦
          A_m + B_m * (2 * (p : ℝ) * (Finset.univ.sup' Finset.univ_nonempty θ) ^ 2 * (n : ℝ) +
            ∑ s ∈ Finset.range (k + 3), ∑ j : Fin n, ‖extendHorizonNoise ξ s j‖ ^ 2)) P :=
        (integrable_const A_m).add (((integrable_const _).add
          (integrable_finsetSum fun s _ ↦ integrable_finsetSum fun j _ ↦
            integrable_extendHorizon_norm_sq hθ K s j)).const_mul B_m)
      refine hdom.mono' hH1_meas.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
      have hnn : 0 ≤ H1 ξ :=
        integral_nonneg fun w₁ ↦ sdLyapVec_ext_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      rw [Real.norm_of_nonneg hnn]
      exact hH1_bound ξ
    have hstep_t1 := integral_pi_coord_mono hθ t₁ (hm2.comp measurable_extendHorizon')
      (fun ξ ↦ sdLyapVec_ext_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      (fun ξ ↦ integrable_sdLyapVec_horizon_coord hCost R Ctilde α β η x₀ y₀α y₀β hnormR' hnormC'
        u v hθ K (k + 1) 2 t₁ ξ)
      hH1_int
      (fun ξ ↦ integral_nonneg fun w₁ ↦ sdLyapVec_ext_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      (fun _ ↦ le_rfl)
    have hH1_step_int (ξ : Fin (K + 1) → StepVec n p) :
        Integrable (fun w₀ : StepVec n p ↦ H1 (Function.update ξ t₀ w₀)) S := by
      have hdom : Integrable (fun w₀ : StepVec n p ↦
          A_m + B_m * (2 * (p : ℝ) * (Finset.univ.sup' Finset.univ_nonempty θ) ^ 2 * (n : ℝ) +
            ∑ s ∈ Finset.range (k + 3), ∑ j : Fin n,
              ‖extendHorizonNoise (Function.update ξ t₀ w₀) s j‖ ^ 2)) S :=
        (integrable_const A_m).add (((integrable_const _).add
          (integrable_finsetSum fun s _ ↦ integrable_finsetSum fun j _ ↦
            integrable_extendHorizonNoise_update_coord hθ ξ t₀ s j)).const_mul B_m)
      refine hdom.mono' ((hH1_meas.comp (measurable_update ξ)).aestronglyMeasurable)
        (ae_of_all _ fun w₀ ↦ ?_)
      have hnn : 0 ≤ H1 (Function.update ξ t₀ w₀) :=
        integral_nonneg fun w₁ ↦ sdLyapVec_ext_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      rw [Real.norm_of_nonneg hnn]
      exact hH1_bound (Function.update ξ t₀ w₀)
    have hupd2 (ξ : Fin (K + 1) → StepVec n p) (w₀ w₁ : StepVec n p) :
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
          (extendHorizonNoise (Function.update (Function.update ξ t₀ w₀) t₁ w₁)) (k + 1) 2 =
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
          (Function.update (Function.update (extendHorizonNoise ξ) k w₀) (k + 1) w₁) (k + 1) 2 := by
      refine congrFun (sdLyapVec_congr_prefix hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
        fun s hs ↦ ?_) 2
      have hsK : s ≤ K := by omega
      by_cases hsk1 : s = k + 1
      · subst hsk1; simp [t₁, extendHorizonNoise_def, hsK]
      · have hne1 : (⟨s, Nat.lt_succ_of_le hsK⟩ : Fin (K + 1)) ≠ t₁ := by
          intro h; exact hsk1 (congrArg Fin.val h)
        by_cases hsk0 : s = k
        · subst hsk0
          simp [t₀, extendHorizonNoise_def, hsK, Function.update_of_ne hne1]
        · have hne0 : (⟨s, Nat.lt_succ_of_le hsK⟩ : Fin (K + 1)) ≠ t₀ := by
            intro h; exact hsk0 (congrArg Fin.val h)
          simp [extendHorizonNoise_def, hsK, Function.update_of_ne hne1, Function.update_of_ne hne0,
            Function.update_of_ne hsk1, Function.update_of_ne hsk0]
    let G2 (ξ : Fin (K + 1) → StepVec n p) : ℝ :=
      sdConst8 L σ_C δ_C2 R v * η ^ 2 *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v (extendHorizonNoise ξ) k 0 +
      sdConst9 L σ_C δ_C2 R v *
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v (extendHorizonNoise ξ) k 1 +
      ((1 + σ_C ^ 2) / 2 + sdConst10 L σ_C δ_C2 R v * η ^ 2) * ∫ w₀ : StepVec n p,
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
          (Function.update (extendHorizonNoise ξ) k w₀) k 2 ∂S +
      sdConst11 n p σ_C δ_C2 R v * (Finset.univ.sup' Finset.univ_nonempty θ) ^ 2
    have hGi2 : Integrable G2 P :=
      ((((hint_V k 0).const_mul _).add ((hint_V k 1).const_mul _)).add
        (hint_cond_k2.const_mul _)).add (integrable_const _)
    have hGnn2 : ∀ ξ, 0 ≤ G2 ξ := by
      intro ξ
      have h1mC : 0 < 1 - σ_C ^ 2 := by nlinarith
      have h1 : 0 ≤ sdConst8 L σ_C δ_C2 R v := by simp only [sdConst8_def]; positivity
      have h2 : 0 ≤ sdConst9 L σ_C δ_C2 R v := by simp only [sdConst9_def]; positivity
      have h3 : 0 ≤ sdConst10 L σ_C δ_C2 R v := by simp only [sdConst10_def]; positivity
      have h4 : 0 ≤ sdConst11 n p σ_C δ_C2 R v := by
        simp only [sdConst11_def, sdConst11Paper_def]; positivity
      have hv0 := sdLyapVec_ext_nonneg hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
        (extendHorizonNoise ξ) k 0
      have hv1 := sdLyapVec_ext_nonneg hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
        (extendHorizonNoise ξ) k 1
      have hv2 : 0 ≤ ∫ w₀ : StepVec n p, sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
          (Function.update (extendHorizonNoise ξ) k w₀) k 2 ∂S :=
        integral_nonneg fun w₀ ↦ sdLyapVec_ext_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      dsimp [G2]; positivity
    have hmono2 := integral_pi_coord_mono hθ t₀ hH1_meas
      (fun ξ ↦ integral_nonneg fun w₁ ↦ sdLyapVec_ext_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      hH1_step_int hGi2 hGnn2 fun ξ ↦ by
        dsimp [H1]
        simp_rw [hupd2]
        exact sdLyap_row2_cond hCost hValid.1 hC hvC hvSum hη0 hηL x₀ y₀α y₀β
          hnormR' hR'_low hnormC' hC'_low hσC0 hσC1 hδC2 hcontrC hC2_up hθ
          (extendHorizonNoise ξ) k
    have hG2_int : ∫ ξ, G2 ξ ∂P = (A.mulVec (V k)) 2 + b 2 := by
      dsimp [G2]
      have hi0 := (hint_V k 0).const_mul (sdConst8 L σ_C δ_C2 R v * η ^ 2)
      have hi1 := (hint_V k 1).const_mul (sdConst9 L σ_C δ_C2 R v)
      have hi2 := hint_cond_k2.const_mul
        ((1 + σ_C ^ 2) / 2 + sdConst10 L σ_C δ_C2 R v * η ^ 2)
      have hi3 : Integrable (fun _ : Fin (K + 1) → StepVec n p ↦
          sdConst11 n p σ_C δ_C2 R v * (Finset.univ.sup' Finset.univ_nonempty θ) ^ 2) P :=
        integrable_const _
      have ha1 := integral_add ((hi0.add hi1).add hi2) hi3
      have ha2 := integral_add (hi0.add hi1) hi2
      have ha3 := integral_add hi0 hi1
      simp only [Pi.add_apply] at ha1 ha2 ha3
      rw [ha1, ha2, ha3, integral_const_mul, integral_const_mul, integral_const_mul,
        hint_cond_k2_eq]
      simp only [integral_const, probReal_univ, one_smul, A, b, sdTransitionMatrix_def,
        sdNoiseVec_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, V]
    dsimp only [Function.comp_apply] at hstep_t1
    change V (k + 1) 2 ≤ ∫ ξ, H1 ξ ∂P at hstep_t1
    change ∫ ξ, H1 ξ ∂P ≤ ∫ ξ, G2 ξ ∂P at hmono2
    change V (k + 1) 2 ≤ (A.mulVec (V k)) 2 + b 2
    linarith [hstep_t1, hmono2, hG2_int]
  · omega

end Papers.arxiv_2107_04370
