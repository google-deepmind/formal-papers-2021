module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Guo, Junya Chen, Dong Wang, Yuewei
   Yang, Xinwei Deng, Lawrence Carin, Fan Li, Jing Huang, Chenyang Tao, "Tight Mutual
   Information Estimation With Contrastive Fenchel-Legendre Optimization", arXiv:2107.01131
   (v1), https://arxiv.org/abs/2107.01131. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01131.VariationalBounds

/-!
# Multi-Sample InfoNCE Asymptotics, Alpha-InfoNCE Interpolation, and Benchmark Witnesses

Formalizes the multi-sample `InfoNCE` mutual information lower bound, its $\log K$ ceiling,
Proposition 2.1 (validity and $K \to \infty$ asymptotic tightness to `ubaLowerBound` and
`mutualInfo`), the interpolated $\alpha$-`InfoNCE` family with exact boundary reductions at
$\alpha = 1$ (`InfoNCE`) and $\alpha = 0$ (`TUBA`), and finite non-vacuity benchmark witnesses
on `diagonalBoolMeasure` from `arXiv:2107.01131v3`.

## Source correspondence & formalization notes

`FLO-neurips-2022-camera-ready.tex`: Section 2.1 (Eq. (3),
line 318), Proposition 2.1 (``), Table 1 (``, lines 791,
813–815), and Appendix A (lines 1657–1748).
- Table 1 (lines 791, 813–815) swaps `\alpha \to 1` (`InfoNCE`) and `\alpha \to 0` (`TUBA`/`NWJ`)
  and misprints line 813; we formalize `alphaInfoNCE` with exact reductions at `1` and `0`.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2107_01131

section InfoNCEHelpers
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private lemma integrable_comp_fst'' {ρ : Measure (α × β)} {f : α → ℝ} (hf : Integrable f ρ.fst) :
    Integrable (fun z : α × β ↦ f z.1) ρ :=
  (integrable_map_measure hf.aestronglyMeasurable measurable_fst.aemeasurable).1 hf

private lemma integral_comp_fst'' {ρ : Measure (α × β)} {f : α → ℝ} (hf : Integrable f ρ.fst) :
    ∫ z : α × β, f z.1 ∂ρ = ∫ x : α, f x ∂ρ.fst :=
  (integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable).symm

private lemma integrable_of_abs_le'' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) :
    Integrable f μ :=
  .of_bound hf.aestronglyMeasurable C (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hC ω)

private lemma integrable_of_nonneg_le'' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (h0 : ∀ ω, 0 ≤ f ω) {C : ℝ}
    (hC : ∀ ω, f ω ≤ C) : Integrable f μ :=
  .of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (h0 ω)]; exact hC ω)

private lemma abs_log_le_of_exp_bounds'' {x C : ℝ} (hlo : Real.exp (-C) ≤ x)
    (hhi : x ≤ Real.exp C) : |Real.log x| ≤ C := abs_le.2
  ⟨by linarith [Real.log_exp (-C), Real.log_le_log (Real.exp_pos (-C)) hlo],
    by linarith [Real.log_exp C, Real.log_le_log (lt_of_lt_of_le (Real.exp_pos (-C)) hlo) hhi]⟩

private lemma integrable_finset_sum'' {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.forall_mem_cons] at hf; simp_rw [Finset.sum_cons]; exact hf.1.add (ih hf.2)

private lemma integral_finset_sum'' {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.forall_mem_cons] at hf; simp_rw [Finset.sum_cons]
    rw [integral_add hf.1 (integrable_finset_sum'' μ s _ hf.2), ih hf.2]

private lemma bounded_critic_integrabilities'' (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    {g : α → β → ℝ} (hg : Measurable (Function.uncurry g)) {C : ℝ} (hC : ∀ x y, |g x y| ≤ C) :
    Integrable (fun z : α × β ↦ g z.1 z.2) ρ ∧
      (∀ x, Integrable (fun y' ↦ Real.exp (g x y')) ρ.snd) ∧
      (∀ x, Real.exp (-C) ≤ ∫ y', Real.exp (g x y') ∂ρ.snd) ∧
      (∀ x, ∫ y', Real.exp (g x y') ∂ρ.snd ≤ Real.exp C) ∧
      (∀ x, |Real.log (∫ y', Real.exp (g x y') ∂ρ.snd)| ≤ C) ∧
      Integrable (fun x : α ↦ Real.log (∫ y', Real.exp (g x y') ∂ρ.snd)) ρ.fst ∧
      Integrable (fun x : α ↦ ∫ y', Real.exp (g x y') ∂ρ.snd) ρ.fst ∧
      Integrable (fun z : α × β ↦ Real.exp (g z.1 z.2)) (ρ.fst.prod ρ.snd) := by
  have hExpInt : ∀ x, Integrable (fun y' ↦ Real.exp (g x y')) ρ.snd := fun x ↦
    integrable_of_nonneg_le'' (hg.comp (measurable_const.prodMk measurable_id)).exp (fun _ ↦
      (Real.exp_pos _).le) fun y' ↦ Real.exp_le_exp.2 (le_of_abs_le (hC x y'))
  have hZ_meas : Measurable (fun x : α ↦ ∫ y', Real.exp (g x y') ∂ρ.snd) :=
    (StronglyMeasurable.integral_prod_right hg.exp.stronglyMeasurable).measurable
  have hZ_lo : ∀ x, Real.exp (-C) ≤ ∫ y', Real.exp (g x y') ∂ρ.snd := fun x ↦ by
    simpa using integral_mono (integrable_const (Real.exp (-C))) (hExpInt x)
      fun y' ↦ Real.exp_le_exp.2 (abs_le.mp (hC x y')).1
  have hZ_hi : ∀ x, ∫ y', Real.exp (g x y') ∂ρ.snd ≤ Real.exp C := fun x ↦ by
    simpa using integral_mono (hExpInt x) (integrable_const (Real.exp C))
      fun y' ↦ Real.exp_le_exp.2 (le_of_abs_le (hC x y'))
  have hZ_log_bd : ∀ x, |Real.log (∫ y', Real.exp (g x y') ∂ρ.snd)| ≤ C := fun x ↦
    abs_log_le_of_exp_bounds'' (hZ_lo x) (hZ_hi x)
  exact ⟨integrable_of_abs_le'' hg fun z ↦ hC z.1 z.2, hExpInt, hZ_lo, hZ_hi, hZ_log_bd,
    integrable_of_abs_le'' hZ_meas.log hZ_log_bd, integrable_of_nonneg_le'' hZ_meas (fun x ↦
      (integral_exp_pos (hExpInt x)).le) hZ_hi, integrable_of_nonneg_le'' hg.exp (fun _ ↦
      (Real.exp_pos _).le) fun z ↦ Real.exp_le_exp.2 (le_of_abs_le (hC z.1 z.2))⟩

end InfoNCEHelpers

section InfoNCEAndProp21
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private lemma exp_div_sum_le_card {ι : Type*} [Fintype ι] (f : ι → ℝ) (k : ι) : Real.exp (f k) /
    ((1 / (Fintype.card ι : ℝ)) * ∑ j : ι, Real.exp (f j)) ≤ (Fintype.card ι : ℝ) := by
  have hK_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨k⟩)
  rw [div_le_iff₀ (mul_pos (one_div_pos.mpr hK_pos) (Finset.sum_pos (fun j _ ↦ Real.exp_pos (f j))
    ⟨k, Finset.mem_univ k⟩))]
  exact (Finset.single_le_sum (f := fun j ↦ Real.exp (f j)) (fun _ _ ↦ (Real.exp_pos _).le)
    (Finset.mem_univ k)).trans_eq (by field_simp [hK_pos.ne'])

private lemma exp_sum_mean_bounds {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) {C : ℝ} (hC : ∀
    j, |f j| ≤ C) : Real.exp (-C) ≤ (1 / (Fintype.card ι : ℝ)) * ∑ j : ι, Real.exp (f j) ∧ (1 /
    (Fintype.card ι : ℝ)) * ∑ j : ι, Real.exp (f j) ≤ Real.exp C := by
  have hK_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hlo : (Fintype.card ι : ℝ) * Real.exp (-C) ≤ ∑ j : ι, Real.exp (f j) := by
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun j _ ↦ Real.exp_le_exp.2
      (abs_le.mp (hC j)).1
  have hhi : ∑ j : ι, Real.exp (f j) ≤ (Fintype.card ι : ℝ) * Real.exp C := by
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun j _ ↦ Real.exp_le_exp.2
      (le_of_abs_le (hC j))
  exact ⟨(show Real.exp (-C) = (1 / (Fintype.card ι : ℝ)) * ((Fintype.card ι : ℝ) * Real.exp (-C))
      by field_simp [hK_pos.ne']).trans_le (mul_le_mul_of_nonneg_left hlo (by positivity)),
    (mul_le_mul_of_nonneg_left hhi (by positivity)).trans_eq (by field_simp [hK_pos.ne'])⟩

private lemma integral_pi_eval_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (K : ℕ) [NeZero K] {f : Ω → ℝ} (hf : Measurable f) : ∫ batch : Fin K
    → Ω, f (batch 0) ∂(Measure.pi fun _ : Fin K ↦ μ) = ∫ z : Ω, f z ∂μ := by
  rw [← integral_map (measurable_pi_apply (0 : Fin K)).aemeasurable hf.aestronglyMeasurable,
    (measurePreserving_eval (fun _ : Fin K ↦ μ) (0 : Fin K)).map_eq]

/-- Multi-sample `InfoNCE` mutual information lower bound (Eq. (3), line 318). -/
noncomputable def infonceLowerBound (ρ : Measure (α × β)) (g : α → β → ℝ) (K : ℕ) : ℝ :=
  if hK : 0 < K then ∫ batch : Fin K → α × β, Real.log (Real.exp (g (batch ⟨0, hK⟩).1 (batch ⟨0,
    hK⟩).2) / ((1 / (K : ℝ)) * ∑ j : Fin K, Real.exp (g (batch ⟨0, hK⟩).1 (batch j).2)))
    ∂(Measure.pi fun _ : Fin K ↦ ρ)
  else 0

/-- Definitional unfolding of `infonceLowerBound`. -/
theorem infonceLowerBound_def (ρ : Measure (α × β)) (g : α → β → ℝ) (K : ℕ) : infonceLowerBound ρ
    g K = if hK : 0 < K then ∫ batch : Fin K → α × β, Real.log (Real.exp (g (batch ⟨0, hK⟩).1
    (batch ⟨0, hK⟩).2) / ((1 / (K : ℝ)) * ∑ j : Fin K, Real.exp (g (batch ⟨0, hK⟩).1 (batch
    j).2))) ∂(Measure.pi fun _ : Fin K ↦ ρ) else 0 := (rfl)

/-- Pointwise evaluation of `infonceLowerBound` when `[NeZero K]`. -/
@[simp, grind =]
theorem infonceLowerBound_apply (ρ : Measure (α × β)) (g : α → β → ℝ) (K : ℕ) [NeZero K] :
    infonceLowerBound ρ g K = ∫ batch : Fin K → α × β, Real.log (Real.exp (g (batch 0).1 (batch
    0).2) / ((1 / (K : ℝ)) * ∑ j : Fin K, Real.exp (g (batch 0).1 (batch j).2))) ∂(Measure.pi fun
    _ : Fin K ↦ ρ) := by
  rw [infonceLowerBound_def, dite_eq_left (Nat.pos_of_ne_zero (NeZero.ne K))]; rfl

/-- Intrinsic $\log K$ ceiling of `InfoNCE` for `K ≥ 1`. -/
theorem infonceLowerBound_le_log (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (g : α → β → ℝ) {K
    : ℕ} (hK : 1 ≤ K) : infonceLowerBound ρ g K ≤ Real.log K := by
  have : NeZero K := ⟨by omega⟩; rw [infonceLowerBound_apply]
  let μK := Measure.pi fun _ : Fin K ↦ ρ
  by_cases hInt : Integrable (fun batch : Fin K → α × β ↦ Real.log (Real.exp (g (batch 0).1 (batch
    0).2) / ((1 / (K : ℝ)) * ∑ j : Fin K, Real.exp (g (batch 0).1 (batch j).2)))) μK
  · have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK
    have hmono := integral_mono hInt (integrable_const (Real.log K) (μ := μK)) fun batch ↦
      Real.log_le_log (div_pos (Real.exp_pos _) (mul_pos (one_div_pos.mpr hK_pos) (Finset.sum_pos
        (fun j _ ↦ Real.exp_pos _) ⟨(0 : Fin K), Finset.mem_univ _⟩)))
        (by simpa only [Fintype.card_fin] using exp_div_sum_le_card (fun j : Fin K ↦ g (batch 0).1
          (batch j).2) 0)
    simpa [μK] using hmono
  · rw [integral_undef hInt]; exact Real.log_nonneg (by exact_mod_cast hK)

private def multiSampleMap (K : ℕ) [NeZero K] (batch : Fin K → α × β) : α × (Fin K → β) := ((batch
    0).1, fun j ↦ (batch j).2)

private lemma measurable_multiSampleMap (K : ℕ) [NeZero K] : Measurable (multiSampleMap (α := α)
    (β := β) K) := (measurable_fst.comp (measurable_pi_apply (0 : Fin K))).prodMk
    (measurable_pi_iff.2 fun j ↦ measurable_snd.comp (measurable_pi_apply j))

private lemma multiSampleLaw_fst (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (K : ℕ) [NeZero K]
    : ((Measure.pi fun _ : Fin K ↦ ρ).map (multiSampleMap K)).fst = ρ.fst := by
  rw [Measure.fst, Measure.map_map measurable_fst (measurable_multiSampleMap K)]
  change (Measure.pi fun _ : Fin K ↦ ρ).map (Prod.fst ∘ Function.eval (0 : Fin K)) = _
  rw [← Measure.map_map measurable_fst (measurable_pi_apply (0 : Fin K)), (measurePreserving_eval
    (fun _ : Fin K ↦ ρ) (0 : Fin K)).map_eq]; rfl

private lemma multiSampleLaw_snd (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (K : ℕ) [NeZero K]
    : ((Measure.pi fun _ : Fin K ↦ ρ).map (multiSampleMap K)).snd = Measure.pi (fun _ : Fin K ↦
    ρ.snd) := by
  rw [Measure.snd, Measure.map_map measurable_snd (measurable_multiSampleMap K)]
  change (Measure.pi fun _ : Fin K ↦ ρ).map (fun batch j ↦ (batch j).2) = _
  rw [Measure.pi_map_pi fun j ↦ measurable_snd.aemeasurable]; rfl

private lemma map_multiSampleMap_eq (ν : Measure (α × β)) [IsProbabilityMeasure ν] (m : ℕ) :
    ((Measure.pi fun _ : Fin (m + 1) ↦ ν).map (multiSampleMap (α := α) (β := β) (m + 1))).map
    (((MeasurableEquiv.refl α).prodCongr (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ β)
    0)).trans MeasurableEquiv.prodAssoc.symm) = ν.prod (Measure.pi fun _ : Fin m ↦ ν.snd) := by
  let eFin := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ β) 0
  let φ := ((MeasurableEquiv.refl α).prodCongr eFin).trans MeasurableEquiv.prodAssoc.symm
  let eFull := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α × β) 0
  have hm_snd : Measurable (fun r : Fin m → α × β ↦ fun j ↦ (r j).2) := measurable_pi_iff.2 fun j
    ↦ measurable_snd.comp (measurable_pi_apply j)
  rw [Measure.map_map φ.measurable (measurable_multiSampleMap (m + 1)), show (φ ∘ multiSampleMap
    (α := α) (β := β) (m + 1)) = (Prod.map id (fun r : Fin m → α × β ↦ fun j ↦ (r j).2)) ∘ eFull
    from by ext b <;> rfl, ← Measure.map_map (measurable_id.prodMap hm_snd) eFull.measurable,
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν) 0).map_eq, ← Measure.map_prod_map _
    _ measurable_id hm_snd, Measure.map_id, Measure.pi_map_pi fun j ↦ measurable_snd.aemeasurable]
  rfl

private lemma map_multiSampleMap_prod (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] {K : ℕ}
    [NeZero K] : (Measure.pi fun _ : Fin K ↦ (ρ.fst.prod ρ.snd)).map (multiSampleMap (α := α)
    (β := β) K) = ρ.fst.prod (Measure.pi fun _ : Fin K ↦ ρ.snd) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne K)
  let eFin := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ β) 0
  let φ := ((MeasurableEquiv.refl α).prodCongr eFin).trans MeasurableEquiv.prodAssoc.symm
  have h1 : ((Measure.pi fun _ : Fin (m + 1) ↦ (ρ.fst.prod ρ.snd)).map (multiSampleMap (m +
    1))).map φ = (ρ.fst.prod (Measure.pi fun _ : Fin (m + 1) ↦ ρ.snd)).map φ := by
    rw [map_multiSampleMap_eq (ρ.fst.prod ρ.snd) m, show (φ : α × (Fin (m + 1) → β) → (α × β) ×
      (Fin m → β)) = MeasurableEquiv.prodAssoc.symm ∘ Prod.map id eFin from rfl, ← Measure.map_map
      MeasurableEquiv.prodAssoc.symm.measurable (measurable_id.prodMap eFin.measurable), ←
      Measure.map_prod_map _ _ measurable_id eFin.measurable, Measure.map_id,
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ρ.snd) 0).map_eq, Measure.snd_prod,
      ← (measurePreserving_prodAssoc ρ.fst ρ.snd (Measure.pi fun _ : Fin m ↦ ρ.snd)).symm.map_eq]
  rw [← φ.map_symm_map (μ := (Measure.pi fun _ : Fin (m + 1) ↦ (ρ.fst.prod ρ.snd)).map
    (multiSampleMap (m + 1))), h1, φ.map_symm_map]

/-- Multi-sample mutual information invariance (Appendix A, Eq. (12)): $I(X_0; Y_0, Y_1, \dots,
Y_{K-1}) = I(X_0; Y_0)$. -/
theorem mutualInfo_multiSample_eq (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] {K : ℕ} (hK : 1 ≤
    K) : mutualInfo ((Measure.pi fun _ : Fin K ↦ ρ).map (fun batch ↦ ((batch ⟨0, hK⟩).1, fun j ↦
    (batch j).2))) = mutualInfo ρ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  let ρK := (Measure.pi fun _ : Fin (m + 1) ↦ ρ).map (multiSampleMap (α := α) (β := β) (m + 1))
  let eFin := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ β) 0
  let φ := ((MeasurableEquiv.refl α).prodCongr eFin).trans MeasurableEquiv.prodAssoc.symm
  let ν : Measure (Fin m → β) := Measure.pi fun _ : Fin m ↦ ρ.snd
  have hprod_map : (ρK.fst.prod ρK.snd).map φ = (ρ.fst.prod ρ.snd).prod ν := by
    rw [multiSampleLaw_fst ρ (m + 1), multiSampleLaw_snd ρ (m + 1), show (φ : α × (Fin (m + 1) →
      β) → (α × β) × (Fin m → β)) = MeasurableEquiv.prodAssoc.symm ∘ Prod.map id eFin from rfl, ←
      Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (measurable_id.prodMap
      eFin.measurable), ← Measure.map_prod_map _ _ measurable_id eFin.measurable, Measure.map_id,
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ρ.snd) 0).map_eq, ←
      (measurePreserving_prodAssoc ρ.fst ρ.snd ν).symm.map_eq]
  have hkl : klDiv ρK (ρK.fst.prod ρK.snd) = klDiv (ρK.map φ) ((ρK.fst.prod ρK.snd).map φ) := by
    refine le_antisymm ?_ (klDiv_map_le ρK (ρK.fst.prod ρK.snd) φ.measurable)
    have h := klDiv_map_le (ρK.map φ) ((ρK.fst.prod ρK.snd).map φ) φ.symm.measurable
    rwa [φ.map_symm_map, φ.map_symm_map] at h
  change mutualInfo ρK = mutualInfo ρ
  rw [mutualInfo_def, mutualInfo_def, hkl, map_multiSampleMap_eq ρ m, hprod_map,
    Measure.klDiv_prod_left, measure_univ, one_mul]

private lemma integral_pi_ratio_eq_one (ν : Measure β) [IsProbabilityMeasure ν] (g : α → β → ℝ)
    (hg : Measurable (Function.uncurry g)) (K : ℕ) [NeZero K] (hK : 1 ≤ K) (x : α) : ∫ ys : Fin K
    → β, Real.exp (g x (ys 0)) / ((1 / (K : ℝ)) * ∑ j : Fin K, Real.exp (g x (ys j))) ∂(Measure.pi
    fun _ : Fin K ↦ ν) = 1 := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK; let μν := Measure.pi fun _ : Fin K ↦ ν
  let term : Fin K → (Fin K → β) → ℝ := fun k ys ↦ Real.exp (g x (ys k)) / ((1 / (K : ℝ)) * ∑ j :
    Fin K, Real.exp (g x (ys j)))
  have hterm_meas : ∀ k, Measurable (term k) := fun k ↦ (hg.comp (measurable_const.prodMk
    (measurable_pi_apply k))).exp.div (measurable_const.mul (Finset.measurable_sum Finset.univ fun
    j _ ↦ (hg.comp (measurable_const.prodMk (measurable_pi_apply j))).exp))
  have hsymm : ∀ k : Fin K, ∫ ys, term 0 ys ∂μν = ∫ ys, term k ys ∂μν := fun k ↦ by
    let σ : Fin K ≃ Fin K := Equiv.swap 0 k; let e := MeasurableEquiv.piCongrLeft (fun _ ↦ β) σ
    have hcomp : ∀ ys : Fin K → β, term k (e ys) = term 0 ys := fun ys ↦ by
      dsimp only [term, e]
      have he0 : MeasurableEquiv.piCongrLeft (fun _ : Fin K ↦ β) σ ys k = ys 0 := by
        rw [← Equiv.swap_apply_left (0 : Fin K) k]
        exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin K ↦ β) σ ys 0
      have hsum : ∑ j : Fin K, Real.exp (g x (MeasurableEquiv.piCongrLeft (fun _ : Fin K ↦ β) σ ys
        j)) = ∑ j : Fin K, Real.exp (g x (ys j)) := by
        rw [← σ.sum_comp (fun j ↦ Real.exp (g x (MeasurableEquiv.piCongrLeft (fun _ : Fin K ↦ β) σ
          ys j)))]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin K ↦ β)]
      rw [he0, hsum]
    simp_rw [← hcomp]
    rw [← integral_map e.measurable.aemeasurable (hterm_meas k).aestronglyMeasurable, show μν.map
      e = μν from Measure.pi_map_piCongrLeft σ (fun _ : Fin K ↦ ν)]
  have hr_int : ∀ k : Fin K, Integrable (term k) μν := fun k ↦ integrable_of_nonneg_le''
    (hterm_meas k) (fun ys ↦ div_nonneg (Real.exp_pos _).le (by positivity)) fun ys ↦ by
      simpa only [Fintype.card_fin] using exp_div_sum_le_card (fun j : Fin K ↦ g x (ys j)) k
  have h1 : (∑ k : Fin K, ∫ ys, term k ys ∂μν) = K := by
    rw [← integral_finset_sum'' μν Finset.univ _ fun k _ ↦ hr_int k]
    have hpt : (fun ys : Fin K → β ↦ ∑ k : Fin K, term k ys) = fun _ ↦ (K : ℝ) := by
      ext ys; dsimp only [term]; rw [← Finset.sum_div]
      have hne := (Finset.sum_pos (fun j _ ↦ Real.exp_pos (g x (ys j))) ⟨(0 : Fin K),
        Finset.mem_univ _⟩).ne'
      field_simp [hne, hK_pos.ne']
    rw [hpt, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [Finset.sum_congr rfl fun k _ ↦ (hsymm k).symm, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h1
  exact mul_left_cancel₀ hK_pos.ne' (h1.trans (mul_one _).symm)

private lemma ofReal_ratioInfoNCE_le_mutualInfo (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] {K
    : ℕ} [NeZero K] (hK : 1 ≤ K) (q : α × (Fin K → β) → ℝ) (hq_meas : Measurable q) (hq_pos : ∀ z,
    0 < q z) (hlog_int : Integrable (fun batch : Fin K → α × β ↦ Real.log (q (multiSampleMap K
    batch))) (Measure.pi fun _ : Fin K ↦ ρ)) (hq_int : Integrable q (ρ.fst.prod (Measure.pi fun _ :
    Fin K ↦ ρ.snd))) (hExpInt : ∀ x : α, Integrable (fun ys : Fin K → β ↦ q (x, ys)) (Measure.pi
    fun _ : Fin K ↦ ρ.snd)) (hZ_pos : ∀ x : α, 0 < ∫ ys : Fin K → β, q (x, ys) ∂(Measure.pi fun _ :
    Fin K ↦ ρ.snd)) (hZ_int : Integrable (fun x : α ↦ ∫ ys : Fin K → β, q (x, ys) ∂(Measure.pi fun
    _ : Fin K ↦ ρ.snd)) ρ.fst) (hLogInt : Integrable (fun x : α ↦ Real.log (∫ ys : Fin K → β, q (x,
    ys) ∂(Measure.pi fun _ : Fin K ↦ ρ.snd))) ρ.fst) : ENNReal.ofReal (1 + (∫ batch : Fin K → α ×
    β, Real.log (q (multiSampleMap K batch)) ∂(Measure.pi fun _ : Fin K ↦ ρ)) - (∫ batch : Fin K →
    α × β, q (multiSampleMap K batch) ∂(Measure.pi fun _ : Fin K ↦ (ρ.fst.prod ρ.snd)))) ≤
    mutualInfo ρ := by
  let ρK := (Measure.pi fun _ : Fin K ↦ ρ).map (multiSampleMap (α := α) (β := β) K)
  let μβ := Measure.pi fun _ : Fin K ↦ ρ.snd
  let fTilted : α → (Fin K → β) → ℝ := fun x ys ↦ 1 + Real.log (q (x, ys))
  have hlog_ρK : Integrable (fun z ↦ Real.log (q z)) ρK := (integrable_map_measure
    hq_meas.log.aestronglyMeasurable (measurable_multiSampleMap K).aemeasurable).2 hlog_int
  have hexp_f : ∀ x ys, Real.exp (fTilted x ys) = Real.exp 1 * q (x, ys) := fun x ys ↦ by
    dsimp only [fTilted]; rw [Real.exp_add, Real.exp_log (hq_pos (x, ys))]
  have hZ_eq : ∀ x, ∫ ys : Fin K → β, Real.exp (fTilted x ys) ∂μβ = Real.exp 1 * ∫ ys : Fin K → β,
    q (x, ys) ∂μβ := fun x ↦ by simp_rw [hexp_f x, integral_const_mul]
  have hf1 : ∫ z : α × (Fin K → β), fTilted z.1 z.2 ∂ρK = 1 + ∫ batch, Real.log (q (multiSampleMap
    K batch)) ∂(Measure.pi fun _ : Fin K ↦ ρ) := by
    rw [show (fun z : α × (Fin K → β) ↦ fTilted z.1 z.2) = fun z ↦ 1 + Real.log (q z) from rfl,
      integral_add (integrable_const 1) hlog_ρK, integral_const, probReal_univ, smul_eq_mul,
      one_mul, integral_map (measurable_multiSampleMap K).aemeasurable
      hq_meas.log.aestronglyMeasurable]
  have hf2 : ∫ x : α, Real.exp (-1) * (∫ ys : Fin K → β, Real.exp (fTilted x ys) ∂ρK.snd) ∂ρK.fst
    = ∫ batch, q (multiSampleMap K batch) ∂(Measure.pi fun _ : Fin K ↦ (ρ.fst.prod ρ.snd)) := by
    rw [multiSampleLaw_fst ρ K, show ρK.snd = μβ from multiSampleLaw_snd ρ K]
    simp_rw [hZ_eq, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [← integral_prod _ hq_int, ← map_multiSampleMap_prod ρ, integral_map
      (measurable_multiSampleMap K).aemeasurable hq_meas.aestronglyMeasurable]
  rw [← hf1, ← hf2, ← nwjLowerBound_def]
  have hfst := multiSampleLaw_fst ρ K; have hsnd := multiSampleLaw_snd ρ K
  have hZ_eq' : (fun x : α ↦ Real.log (∫ ys : Fin K → β, Real.exp (fTilted x ys) ∂μβ)) = fun x ↦ 1
    + Real.log (∫ ys : Fin K → β, q (x, ys) ∂μβ) := funext fun x ↦ by
    rw [hZ_eq, Real.log_mul (Real.exp_pos 1).ne' (hZ_pos x).ne', Real.log_exp]
  have hZ_eq_pi : (fun x : α ↦ ∫ ys : Fin K → β, Real.exp (fTilted x ys) ∂μβ) = fun x ↦ Real.exp 1
    * ∫ ys : Fin K → β, q (x, ys) ∂μβ := funext hZ_eq
  exact (ofReal_nwjLowerBound_le_mutualInfo ρK fTilted (measurable_const.add hq_meas.log)
    ((integrable_const 1).add hlog_ρK)
    (fun x ↦ by rw [hsnd]; simp_rw [hexp_f x]; exact (hExpInt x).const_mul _)
    (by rw [hfst, hsnd, show Measure.pi (fun _ : Fin K ↦ ρ.snd) = μβ from rfl, hZ_eq_pi]
        exact hZ_int.const_mul _)
    (by rw [hfst, hsnd, show Measure.pi (fun _ : Fin K ↦ ρ.snd) = μβ from rfl, hZ_eq']
        exact (integrable_const 1).add hLogInt)).trans_eq (mutualInfo_multiSample_eq ρ hK)

/-- Proposition 2.1 (Part 1): $K$-sample `InfoNCE` lower-bounds mutual information. -/
theorem ofReal_infonceLowerBound_le_mutualInfo (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (g :
    α → β → ℝ) (hg : Measurable (Function.uncurry g)) {K : ℕ} (hK : 1 ≤ K) : ENNReal.ofReal
    (infonceLowerBound ρ g K) ≤ mutualInfo ρ := by
  have : NeZero K := ⟨by omega⟩
  let q : α × (Fin K → β) → ℝ := fun z ↦ Real.exp (g z.1 (z.2 0)) / ((1 / (K : ℝ)) * ∑ j : Fin K,
    Real.exp (g z.1 (z.2 j)))
  by_cases hInt : Integrable (fun batch : Fin K → α × β ↦ Real.log (q (multiSampleMap K batch)))
    (Measure.pi fun _ : Fin K ↦ ρ)
  · have hq_meas : Measurable q := (hg.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp
      measurable_snd))).exp.div (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
      (hg.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))).exp))
    have hq_pos : ∀ z, 0 < q z := fun z ↦ div_pos (Real.exp_pos _) (mul_pos (by positivity)
      (Finset.sum_pos (fun j _ ↦ Real.exp_pos _) ⟨(0 : Fin K), Finset.mem_univ _⟩))
    have hq_bd : ∀ z, q z ≤ K := fun z ↦ by
      simpa only [Fintype.card_fin] using exp_div_sum_le_card (fun j : Fin K ↦ g z.1 (z.2 j)) 0
    have hq_int : Integrable q (ρ.fst.prod (Measure.pi fun _ : Fin K ↦ ρ.snd)) :=
      integrable_of_nonneg_le'' hq_meas (fun z ↦ (hq_pos z).le) hq_bd
    have hZ_eq : ∀ x : α, ∫ ys : Fin K → β, q (x, ys) ∂(Measure.pi fun _ : Fin K ↦ ρ.snd) = 1 :=
      fun x ↦ integral_pi_ratio_eq_one ρ.snd g hg K hK x
    have hsec : ∫ batch : Fin K → α × β, q (multiSampleMap K batch) ∂(Measure.pi fun _ : Fin K ↦
      (ρ.fst.prod ρ.snd)) = 1 := by
      rw [← integral_map (measurable_multiSampleMap K).aemeasurable hq_meas.aestronglyMeasurable,
        map_multiSampleMap_prod ρ, integral_prod _ hq_int]
      simp_rw [hZ_eq, integral_const, probReal_univ, smul_eq_mul, mul_one]
    rw [show infonceLowerBound ρ g K = 1 + (∫ batch, Real.log (q (multiSampleMap K batch))
      ∂(Measure.pi fun _ : Fin K ↦ ρ)) - (∫ batch, q (multiSampleMap K batch) ∂(Measure.pi fun _ :
      Fin K ↦ (ρ.fst.prod ρ.snd)))
      from by rw [infonceLowerBound_apply, hsec]; dsimp only [q, multiSampleMap]; ring]
    exact ofReal_ratioInfoNCE_le_mutualInfo ρ hK q hq_meas hq_pos hInt hq_int (fun x ↦
      integrable_of_nonneg_le'' (hq_meas.comp (measurable_const.prodMk measurable_id)) (C := (K :
      ℝ)) (fun _ ↦ (hq_pos _).le) fun _ ↦ hq_bd _) (fun x ↦ by rw [hZ_eq]; exact zero_lt_one)
      (by simp_rw [hZ_eq]; exact integrable_const (1 : ℝ)) (by
        rw [show (fun x : α ↦ Real.log (∫ ys : Fin K → β, q (x, ys) ∂(Measure.pi fun _ : Fin K ↦
          ρ.snd))) = fun _ ↦ 0 from funext fun x ↦ by rw [hZ_eq x, Real.log_one]]
        exact integrable_const (0 : ℝ))
  · dsimp only [q, multiSampleMap] at hInt
    rw [infonceLowerBound_apply, integral_undef hInt, ENNReal.ofReal_zero]; exact bot_le

private lemma exp_sub_Z_integral_zero (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] {g : α → β →
    ℝ} (hg : Measurable (Function.uncurry g)) {C : ℝ} (hC : ∀ x y, |g x y| ≤ C) (x : α) : ∫ z : α
    × β, (Real.exp (g x z.2) - ∫ y', Real.exp (g x y') ∂ρ.snd) ∂ρ = 0 := by
  have hInt : Integrable (fun y' : β ↦ Real.exp (g x y')) ρ.snd := integrable_of_nonneg_le''
    (hg.comp (measurable_const.prodMk measurable_id)).exp (fun _ ↦ (Real.exp_pos _).le) fun y' ↦
    Real.exp_le_exp.2 (le_of_abs_le (hC x y'))
  have hInt' : Integrable (fun z : α × β ↦ Real.exp (g x z.2)) ρ := (integrable_map_measure
    hInt.aestronglyMeasurable measurable_snd.aemeasurable).1 hInt
  rw [integral_sub hInt' (integrable_const _), ← integral_map measurable_snd.aemeasurable
    hInt.aestronglyMeasurable]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]; exact sub_self _

/-- Proposition 2.1 (Part 2a): for any bounded measurable critic `g`, $K$-sample `InfoNCE`
converges to `ubaLowerBound ρ g` as $K \to \infty$. -/
theorem tendsto_infonceLowerBound_ubaLowerBound (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (g
    : α → β → ℝ) (hg : Measurable (Function.uncurry g)) {C : ℝ} (hC : ∀ x y, |g x y| ≤ C) :
    Tendsto (fun K ↦ infonceLowerBound ρ g K) atTop (𝓝 (ubaLowerBound ρ g)) := by
  obtain ⟨_, _, hZ_lo, hZ_hi, hZ_log_bd, _, _, _⟩ := bounded_critic_integrabilities'' ρ hg hC
  let Z : α → ℝ := fun x ↦ ∫ y', Real.exp (g x y') ∂ρ.snd
  have hZ_meas : Measurable Z := (StronglyMeasurable.integral_prod_right
    hg.exp.stronglyMeasurable).measurable
  have hbd_Z : ∀ x y, |Real.exp (g x y) - Z x| ≤ 2 * Real.exp C := fun x y ↦ abs_le.2 ⟨by
    linarith [Real.exp_le_exp.2 (le_of_abs_le (hC x y)), hZ_hi x, Real.exp_pos (g x y),
      lt_of_lt_of_le (Real.exp_pos (-C)) (hZ_lo x)], by
    linarith [Real.exp_le_exp.2 (le_of_abs_le (hC x y)), hZ_hi x, Real.exp_pos (g x y),
      lt_of_lt_of_le (Real.exp_pos (-C)) (hZ_lo x)]⟩
  have hlog_lip : ∀ {a b : ℝ}, Real.exp (-C) ≤ a → Real.exp (-C) ≤ b → |Real.log a - Real.log b| ≤
    Real.exp C * |a - b| := by
    have h1 : ∀ {a b : ℝ}, Real.exp (-C) ≤ a → Real.exp (-C) ≤ b → Real.log a - Real.log b ≤
      Real.exp C * |a - b| := fun {a b} ha hb ↦ by
      have ha_pos := lt_of_lt_of_le (Real.exp_pos (-C)) ha
      have hb_pos := lt_of_lt_of_le (Real.exp_pos (-C)) hb
      rw [← Real.log_div ha_pos.ne' hb_pos.ne']
      exact (Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)).trans
        ((show a / b - 1 = (a - b) / b by field_simp [hb_pos.ne']).trans_le
        ((div_le_div₀ (abs_nonneg _) (le_abs_self _) (Real.exp_pos (-C)) hb).trans_eq
        (by rw [Real.exp_neg, div_inv_eq_mul, mul_comm])))
    intro a b ha hb
    have h2 := h1 hb ha; rw [abs_sub_comm] at h2; exact abs_le.2 ⟨by linarith, h1 ha hb⟩
  have hrate : ∀ {K : ℕ}, 1 ≤ K → ‖infonceLowerBound ρ g K - ubaLowerBound ρ g‖ ≤ (5 / 2) *
    Real.exp (2 * C) * (Real.sqrt K)⁻¹ := by
    intro K hK; have : NeZero K := ⟨by omega⟩
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK; let μK := Measure.pi fun _ : Fin K ↦ ρ
    let S : (Fin K → α × β) → ℝ := fun batch ↦ (1 / (K : ℝ)) * ∑ j : Fin K, Real.exp (g (batch
      0).1 (batch j).2)
    have hterm_m : ∀ j : Fin K, Measurable (fun batch : Fin K → α × β ↦ Real.exp (g (batch 0).1
      (batch j).2)) := fun j ↦ by fun_prop
    have hS_meas : Measurable S := measurable_const.mul (Finset.measurable_sum Finset.univ fun j _
      ↦ hterm_m j)
    have hS_bd : ∀ batch, Real.exp (-C) ≤ S batch ∧ S batch ≤ Real.exp C := fun batch ↦ by
      simpa only [Fintype.card_fin] using exp_sum_mean_bounds (fun j : Fin K ↦ g (batch 0).1
        (batch j).2) fun j ↦ hC _ _
    have hSZ_bd : ∀ batch, |S batch - Z (batch 0).1| ≤ 2 * Real.exp C := fun batch ↦ abs_le.2 ⟨by
      linarith [(hS_bd batch).2, hZ_hi (batch 0).1,
        lt_of_lt_of_le (Real.exp_pos (-C)) (hS_bd batch).1,
        lt_of_lt_of_le (Real.exp_pos (-C)) (hZ_lo (batch 0).1)], by
      linarith [(hS_bd batch).2, hZ_hi (batch 0).1,
        lt_of_lt_of_le (Real.exp_pos (-C)) (hS_bd batch).1,
        lt_of_lt_of_le (Real.exp_pos (-C)) (hZ_lo (batch 0).1)]⟩
    have hdiff_eq : infonceLowerBound ρ g K - ubaLowerBound ρ g = ∫ batch : Fin K → α × β,
      (Real.log (Z (batch 0).1) - Real.log (S batch)) ∂μK := by
      have h1 : infonceLowerBound ρ g K = ∫ batch : Fin K → α × β, (g (batch 0).1 (batch 0).2 -
        Real.log (S batch)) ∂μK := by
        rw [infonceLowerBound_apply]; exact integral_congr_ae (ae_of_all _ fun batch ↦ by
          dsimp only [S]
          rw [Real.log_div (Real.exp_pos _).ne' (lt_of_lt_of_le (Real.exp_pos (-C)) (hS_bd
            batch).1).ne', Real.log_exp])
      have h2 := integral_pi_eval_zero ρ K (f := fun z : α × β ↦ g z.1 z.2) hg
      have h3 : ∫ x : α, Real.log (Z x) ∂ρ.fst = ∫ batch : Fin K → α × β, Real.log (Z (batch 0).1)
        ∂μK := by
        rw [integral_pi_eval_zero ρ K (f := fun z : α × β ↦ Real.log (Z z.1)) (hZ_meas.log.comp
          measurable_fst), integral_comp_fst'' (integrable_of_abs_le'' hZ_meas.log hZ_log_bd)]
      have hZ0_int : Integrable (fun batch : Fin K → α × β ↦ Real.log (Z (batch 0).1)) μK :=
        integrable_of_abs_le'' (hZ_meas.log.comp (measurable_fst.comp (measurable_pi_apply 0))) fun
        _ ↦ hZ_log_bd _
      rw [h1, ubaLowerBound_def, integral_sub (integrable_of_abs_le'' (by fun_prop) fun _ ↦ hC _ _)
        (integrable_of_abs_le'' hS_meas.log fun b ↦ abs_log_le_of_exp_bounds'' (hS_bd b).1 (hS_bd
        b).2), h2, h3, sub_sub_sub_cancel_left, ← integral_sub hZ0_int (integrable_of_abs_le''
        hS_meas.log fun b ↦ abs_log_le_of_exp_bounds'' (hS_bd b).1 (hS_bd b).2)]
    let D : Fin K → (Fin K → α × β) → ℝ := fun j batch ↦ Real.exp (g (batch 0).1 (batch j).2) - Z
      (batch 0).1
    have hD_meas : ∀ j, Measurable (D j) := fun j ↦ (hterm_m j).sub (hZ_meas.comp
      (measurable_fst.comp (measurable_pi_apply (0 : Fin K))))
    have hpair_int : ∀ i j : Fin K, Integrable (fun batch ↦ D i batch * D j batch) μK := fun i j ↦
      integrable_of_abs_le'' (f := fun batch ↦ D i batch * D j batch) ((hD_meas i).mul (hD_meas j))
        (C := (2 * Real.exp C) ^ 2) fun batch ↦ by
          rw [abs_mul, sq (2 * Real.exp C)]
          exact mul_le_mul (hbd_Z _ _) (hbd_Z _ _) (abs_nonneg _) (by positivity)
    have hpair_zero_ne : ∀ {i j : Fin K}, j ≠ 0 → i ≠ j → ∫ batch, D i batch * D j batch ∂μK = 0
      := fun {i j} hj0 hij ↦ by
      obtain ⟨m, hKm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0); subst hKm
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α × β) j
      obtain ⟨r0, hr0⟩ := Fin.exists_succAbove_eq (Ne.symm hj0)
      obtain ⟨ri, hri⟩ := Fin.exists_succAbove_eq hij
      let ψ : (α × β) × (Fin m → α × β) → ℝ := fun p ↦ (Real.exp (g (p.2 r0).1 (p.2 ri).2) - Z
        (p.2 r0).1) * (Real.exp (g (p.2 r0).1 p.1.2) - Z (p.2 r0).1)
      have hψ_int : Integrable ψ (ρ.prod (Measure.pi fun _ : Fin m ↦ ρ)) := integrable_of_abs_le''
        (by fun_prop) (C := (2 * Real.exp C) ^ 2) fun p ↦ by
          rw [abs_mul, sq (2 * Real.exp C)]
          exact mul_le_mul (hbd_Z _ _) (hbd_Z _ _) (abs_nonneg _) (by positivity)
      have hcomp : ∀ p, D i (e.symm p) * D j (e.symm p) = ψ p := fun p ↦ by
        change D i (Fin.insertNth j p.1 p.2) * D j (Fin.insertNth j p.1 p.2) = ψ p
        dsimp only [D, ψ]; rw [← hr0, ← hri]
        simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
      rw [← (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ρ) j).symm.integral_comp' (g
        := fun batch ↦ D i batch * D j batch), show (fun p ↦ (fun batch ↦ D i batch * D j batch)
        (e.symm p)) = ψ from funext hcomp, integral_prod_symm _ hψ_int]
      dsimp only [Z, ψ]; simp_rw [integral_const_mul, exp_sub_Z_integral_zero ρ hg hC]; simp
    have hL2 : ∫ batch : Fin K → α × β, (S batch - Z (batch 0).1) ^ 2 ∂μK ≤ (2 * Real.exp C) ^ 2 /
      K := by
      have hSZ_eq : ∀ batch, S batch - Z (batch 0).1 = (1 / (K : ℝ)) * ∑ j : Fin K, D j batch :=
        fun batch ↦ by
          dsimp only [S, D]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]; field_simp [hK_pos.ne']
      rw [show (fun batch : Fin K → α × β ↦ (S batch - Z (batch 0).1) ^ 2) = fun batch ↦ ((1 / (K
        : ℝ)) ^ 2) * ∑ i : Fin K, ∑ j : Fin K, D i batch * D j batch from funext fun batch ↦ by
            rw [hSZ_eq, mul_pow, sq (∑ j : Fin K, D j batch), Finset.sum_mul_sum],
        integral_const_mul, integral_finset_sum'' μK Finset.univ _ fun i _ ↦ integrable_finset_sum''
          μK Finset.univ _ fun j _ ↦ hpair_int i j]
      simp_rw [integral_finset_sum'' μK Finset.univ _ fun j _ ↦ hpair_int _ j]
      have hpair_le : ∀ i j : Fin K, ∫ batch, D i batch * D j batch ∂μK ≤ if i = j then (2 *
        Real.exp C) ^ 2 else 0 := fun i j ↦ by
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte]
            have hm := integral_mono (hpair_int i i) (integrable_const ((2 * Real.exp C) ^ 2)
              (μ := μK)) fun batch ↦ by
                have h1 := mul_self_le_mul_self (abs_nonneg _) (hbd_Z (batch 0).1 (batch i).2)
                dsimp only [D]; rw [abs_mul_abs_self, ← sq] at h1
                rw [← sq (2 * Real.exp C)] at h1; rw [← sq]; exact h1
            simpa [μK] using hm
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
            by_cases hj0 : j = 0
            · subst hj0
              rw [show (fun batch ↦ D i batch * D 0 batch) = fun batch ↦ D 0 batch * D i batch
                from funext fun _ ↦ mul_comm _ _, hpair_zero_ne hij (Ne.symm hij)]
            · rw [hpair_zero_ne hj0 hij]
      have hsum_le : ∑ i : Fin K, ∑ j : Fin K, ∫ batch, D i batch * D j batch ∂μK ≤
          (K : ℝ) * (2 * Real.exp C) ^ 2 := by
        calc ∑ i : Fin K, ∑ j : Fin K, ∫ batch, D i batch * D j batch ∂μK
            ≤ ∑ i : Fin K, ∑ j : Fin K, (if i = j then (2 * Real.exp C) ^ 2 else 0) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair_le i j
          _ = (K : ℝ) * (2 * Real.exp C) ^ 2 := by simp
      calc (1 / (K : ℝ)) ^ 2 * ∑ i : Fin K, ∑ j : Fin K, ∫ batch, D i batch * D j batch ∂μK
          ≤ (1 / (K : ℝ)) ^ 2 * ((K : ℝ) * (2 * Real.exp C) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (2 * Real.exp C) ^ 2 / K := by field_simp [hK_pos.ne']
    let r : ℝ := Real.exp C / Real.sqrt K
    have hr_pos : 0 < r := div_pos (Real.exp_pos C) (Real.sqrt_pos.2 hK_pos)
    have hdiff_meas : Measurable (fun batch : Fin K → α × β ↦ S batch - Z (batch 0).1) :=
      hS_meas.sub (hZ_meas.comp (measurable_fst.comp (measurable_pi_apply 0)))
    have habs_int : Integrable (fun batch : Fin K → α × β ↦ Real.exp C * |S batch - Z (batch
      0).1|) μK := integrable_of_nonneg_le'' (measurable_const.mul hdiff_meas.norm) (fun _ ↦ by
      positivity) fun batch ↦ mul_le_mul_of_nonneg_left (hSZ_bd batch) (Real.exp_pos C).le
    have hsq_int : Integrable (fun batch : Fin K → α × β ↦ (S batch - Z (batch 0).1) ^ 2) μK :=
      integrable_of_nonneg_le'' (hdiff_meas.pow_const 2) (fun _ ↦ sq_nonneg _) fun batch ↦
      sq_le_sq.2 (by rw [abs_of_nonneg (by positivity : 0 ≤ 2 * Real.exp C)]; exact hSZ_bd batch)
    have hlip_int : Integrable (fun batch : Fin K → α × β ↦ |Real.log (Z (batch 0).1) - Real.log
      (S batch)|) μK := integrable_of_nonneg_le'' ((hZ_meas.comp (measurable_fst.comp
      (measurable_pi_apply 0))).log.sub hS_meas.log).norm (fun _ ↦ abs_nonneg _) fun batch ↦ by
          rw [abs_sub_comm]; exact (hlog_lip (hS_bd _).1 (hZ_lo _)).trans
            (mul_le_mul_of_nonneg_left (hSZ_bd batch) (Real.exp_pos C).le)
    rw [Real.norm_eq_abs, hdiff_eq]
    have h1 : |∫ batch : Fin K → α × β, (Real.log (Z (batch 0).1) - Real.log (S batch)) ∂μK| ≤ ∫
      batch : Fin K → α × β, Real.exp C * |S batch - Z (batch 0).1| ∂μK :=
      abs_integral_le_integral_abs.trans (integral_mono hlip_int habs_int fun batch ↦ by
        rw [abs_sub_comm]; exact hlog_lip (hS_bd _).1 (hZ_lo _))
    have hrhs_int : Integrable (fun batch : Fin K → α × β ↦
        Real.exp C * (r / 2 + (S batch - Z (batch 0).1) ^ 2 / (2 * r))) μK :=
      ((integrable_const (r / 2)).add (hsq_int.div_const (2 * r))).const_mul (Real.exp C)
    have h2 : ∫ batch : Fin K → α × β, Real.exp C * |S batch - Z (batch 0).1| ∂μK ≤ Real.exp C *
      (r / 2 + (∫ batch, (S batch - Z (batch 0).1) ^ 2 ∂μK) / (2 * r)) :=
      (integral_mono habs_int hrhs_int fun batch ↦ mul_le_mul_of_nonneg_left (by
          have h0 : 0 ≤ (|S batch - Z (batch 0).1| - r) ^ 2 := sq_nonneg _
          have hsq : |S batch - Z (batch 0).1| ^ 2 = (S batch - Z (batch 0).1) ^ 2 := sq_abs _
          rw [show r / 2 + (S batch - Z (batch 0).1) ^ 2 / (2 * r) =
            (r ^ 2 + (S batch - Z (batch 0).1) ^ 2) / (2 * r) by field_simp [hr_pos.ne']]
          exact (le_div_iff₀ (mul_pos two_pos hr_pos)).2 (by nlinarith)) (Real.exp_pos C).le
      ).trans_eq (by
        rw [integral_const_mul, integral_add (integrable_const _) (hsq_int.div_const _),
          integral_const, probReal_univ, smul_eq_mul, one_mul, integral_div])
    exact (h1.trans h2).trans ((mul_le_mul_of_nonneg_left (add_le_add_right
      (div_le_div_of_nonneg_right hL2 (by positivity)) (r / 2)) (Real.exp_pos C).le).trans_eq (by
        dsimp only [r]
        have hsqK : Real.sqrt K * Real.sqrt K = (K : ℝ) := Real.mul_self_sqrt hK_pos.le
        rw [show Real.exp (2 * C) = Real.exp C * Real.exp C by rw [two_mul, Real.exp_add]]
        field_simp [(Real.sqrt_pos.2 hK_pos).ne', (Real.exp_pos C).ne']; nlinarith [hsqK]))
  exact tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' (f := fun K ↦ infonceLowerBound ρ g K -
    ubaLowerBound ρ g) (eventually_atTop.2 ⟨1, fun K hK ↦ hrate hK⟩) (by simpa only
    [Function.comp_apply, mul_zero] using ((tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul ((5 / 2) * Real.exp (2 *
    C)))))

/-- Proposition 2.1 (Part 2): the supremum of $K$-sample `InfoNCE` over bounded measurable critics
converges to `mutualInfo ρ` as $K \to \infty$. -/
theorem tendsto_iSup_infonceLowerBound_eq_mutualInfo (ρ : Measure (α × β)) [IsProbabilityMeasure
    ρ] : Tendsto (fun K ↦ ⨆ (g : α → β → ℝ) (_ : Measurable (Function.uncurry g)) (_ : ∃ C, ∀ x y,
    |g x y| ≤ C), ENNReal.ofReal (infonceLowerBound ρ g K)) atTop (𝓝 (mutualInfo ρ)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rw [← iSup_ubaLowerBound_eq_mutualInfo ρ] at ha
    obtain ⟨g, h1⟩ := lt_iSup_iff.1 ha; obtain ⟨hg, h2⟩ := lt_iSup_iff.1 h1
    obtain ⟨⟨C, hC⟩, ha_lt⟩ := lt_iSup_iff.1 h2
    exact ((ENNReal.tendsto_ofReal (tendsto_infonceLowerBound_ubaLowerBound ρ g hg hC)).eventually
      (lt_mem_nhds ha_lt)).mono fun K hK ↦ hK.trans_le (le_iSup_of_le g (le_iSup_of_le hg
      (le_iSup_of_le ⟨C, hC⟩ le_rfl)))
  · refine Filter.Eventually.of_forall fun K ↦ lt_of_le_of_lt ?_ hb
    refine iSup₂_le fun g hg ↦ iSup_le fun _ ↦ ?_
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp [infonceLowerBound_def]
    · exact ofReal_infonceLowerBound_le_mutualInfo ρ g hg hK

end InfoNCEAndProp21

section AlphaInfoNCE
section Denom
variable {α β : Type*}

/-- Interpolated $\alpha$-`InfoNCE` contrast normalizer $m_{\alpha, u}(x_0, y_0, \dots, y_{K-1}) =
\alpha \cdot \frac{1}{K}\sum_{j=0}^{K-1} e^{g(x_0, y_j)} + (1 - \alpha) e^{u(x_0)}$ (Table 1, line
791; Poole et al. 2019, Eq. (17)). -/
noncomputable def alphaInfoNCEDenom (g : α → β → ℝ) (u : α → ℝ) (αParam : ℝ) (K : ℕ) (batch : Fin
    K → α × β) : ℝ :=
  if hK : 0 < K then αParam * ((1 / (K : ℝ)) * ∑ j : Fin K, Real.exp (g (batch ⟨0, hK⟩).1 (batch
    j).2)) + (1 - αParam) * Real.exp (u (batch ⟨0, hK⟩).1)
  else 0

/-- Definitional unfolding of `alphaInfoNCEDenom`. -/
theorem alphaInfoNCEDenom_def (g : α → β → ℝ) (u : α → ℝ) (αParam : ℝ) (K : ℕ) (batch : Fin K → α
    × β) : alphaInfoNCEDenom g u αParam K batch = if hK : 0 < K then αParam * ((1 / (K : ℝ)) * ∑ j
    : Fin K, Real.exp (g (batch ⟨0, hK⟩).1 (batch j).2)) + (1 - αParam) * Real.exp (u (batch ⟨0,
    hK⟩).1) else 0 := (rfl)

/-- Pointwise evaluation of `alphaInfoNCEDenom` when `[NeZero K]`. -/
@[simp, grind =]
theorem alphaInfoNCEDenom_apply (g : α → β → ℝ) (u : α → ℝ) (αParam : ℝ) (K : ℕ) [NeZero K] (batch
    : Fin K → α × β) : alphaInfoNCEDenom g u αParam K batch = αParam * ((1 / (K : ℝ)) * ∑ j : Fin
    K, Real.exp (g (batch 0).1 (batch j).2)) + (1 - αParam) * Real.exp (u (batch 0).1) := by
  rw [alphaInfoNCEDenom_def, dite_eq_left (Nat.pos_of_ne_zero (NeZero.ne K))]; rfl
end Denom

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Interpolated $\alpha$-`InfoNCE` mutual information lower bound $I_{\alpha\text{-InfoNCE}}(\rho
\mid g, u, K) = 1 + \mathbb{E}[\log(e^{g(x_0, y_0)} / m_{\alpha, u})] - \mathbb{E}[e^{g(x_0,
y'_0)} / m_{\alpha, u}]$ (Poole et al. 2019, Eq. (17); Table 1, lines 813–815). -/
noncomputable def alphaInfoNCE (ρ : Measure (α × β)) (g : α → β → ℝ) (u : α → ℝ) (αParam : ℝ) (K :
    ℕ) : ℝ :=
  if hK : 0 < K then 1 + (∫ batch : Fin K → α × β, Real.log (Real.exp (g (batch ⟨0, hK⟩).1 (batch
    ⟨0, hK⟩).2) / alphaInfoNCEDenom g u αParam K batch) ∂(Measure.pi fun _ : Fin K ↦ ρ)) - (∫
    batch : Fin K → α × β, Real.exp (g (batch ⟨0, hK⟩).1 (batch ⟨0, hK⟩).2) / alphaInfoNCEDenom g
    u αParam K batch ∂(Measure.pi fun _ : Fin K ↦ (ρ.fst.prod ρ.snd)))
  else 0

/-- Definitional unfolding of `alphaInfoNCE`. -/
theorem alphaInfoNCE_def (ρ : Measure (α × β)) (g : α → β → ℝ) (u : α → ℝ) (αParam : ℝ) (K : ℕ) :
    alphaInfoNCE ρ g u αParam K = if hK : 0 < K then 1 + (∫ batch : Fin K → α × β, Real.log
    (Real.exp (g (batch ⟨0, hK⟩).1 (batch ⟨0, hK⟩).2) / alphaInfoNCEDenom g u αParam K batch)
    ∂(Measure.pi fun _ : Fin K ↦ ρ)) - (∫ batch : Fin K → α × β, Real.exp (g (batch ⟨0, hK⟩).1
    (batch ⟨0, hK⟩).2) / alphaInfoNCEDenom g u αParam K batch ∂(Measure.pi fun _ : Fin K ↦
    (ρ.fst.prod ρ.snd))) else 0 := (rfl)

/-- Pointwise evaluation of `alphaInfoNCE` when `[NeZero K]`. -/
@[simp, grind =]
theorem alphaInfoNCE_apply (ρ : Measure (α × β)) (g : α → β → ℝ) (u : α → ℝ) (αParam : ℝ) (K : ℕ)
    [NeZero K] : alphaInfoNCE ρ g u αParam K = 1 + (∫ batch : Fin K → α × β, Real.log (Real.exp (g
    (batch 0).1 (batch 0).2) / alphaInfoNCEDenom g u αParam K batch) ∂(Measure.pi fun _ : Fin K ↦
    ρ)) - (∫ batch : Fin K → α × β, Real.exp (g (batch 0).1 (batch 0).2) / alphaInfoNCEDenom g u
    αParam K batch ∂(Measure.pi fun _ : Fin K ↦ (ρ.fst.prod ρ.snd))) := by
  rw [alphaInfoNCE_def, dite_eq_left (Nat.pos_of_ne_zero (NeZero.ne K))]; rfl

/-- Boundary reduction at $\alpha = 1$: `alphaInfoNCE ρ g u 1 K = infonceLowerBound ρ g K`. -/
theorem alphaInfoNCE_one_eq_infonceLowerBound (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (g :
    α → β → ℝ) (hg : Measurable (Function.uncurry g)) (u : α → ℝ) {K : ℕ} (hK : 1 ≤ K) :
    alphaInfoNCE ρ g u 1 K = infonceLowerBound ρ g K := by
  have : NeZero K := ⟨by omega⟩; rw [alphaInfoNCE_apply, infonceLowerBound_apply]
  simp_rw [show ∀ batch : Fin K → α × β, alphaInfoNCEDenom g u 1 K batch = (1 / (K : ℝ)) * ∑ j :
    Fin K, Real.exp (g (batch 0).1 (batch j).2) from
    fun batch ↦ by simp [alphaInfoNCEDenom_apply]]
  let ψ : α × (Fin K → β) → ℝ := fun z ↦ Real.exp (g z.1 (z.2 0)) / ((1 / (K : ℝ)) * ∑ j : Fin K,
    Real.exp (g z.1 (z.2 j)))
  have hψ_meas : Measurable ψ := (hg.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp
    measurable_snd))).exp.div (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
    (hg.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))).exp))
  have hψ_int : Integrable ψ (ρ.fst.prod (Measure.pi fun _ : Fin K ↦ ρ.snd)) :=
    integrable_of_nonneg_le'' hψ_meas (fun _ ↦ div_nonneg (Real.exp_pos _).le (by positivity))
      fun z ↦ by simpa only [Fintype.card_fin] using exp_div_sum_le_card (fun j ↦ g z.1 (z.2 j)) 0
  have hsec : ∫ batch : Fin K → α × β, ψ (multiSampleMap K batch) ∂(Measure.pi fun _ : Fin K ↦
    (ρ.fst.prod ρ.snd)) = 1 := by
    rw [← integral_map (measurable_multiSampleMap K).aemeasurable hψ_meas.aestronglyMeasurable,
      map_multiSampleMap_prod ρ, integral_prod _ hψ_int]
    simp_rw [ψ, integral_pi_ratio_eq_one ρ.snd g hg K hK, integral_const, probReal_univ,
      smul_eq_mul, mul_one]
  change 1 + _ - ∫ batch, ψ (multiSampleMap K batch) ∂_ = _; rw [hsec]; ring

/-- Boundary reduction at $\alpha = 0$: `alphaInfoNCE ρ g u 0 K = tubaLowerBound ρ g u`. -/
theorem alphaInfoNCE_zero_eq_tubaLowerBound (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (g : α
    → β → ℝ) (hg : Measurable (Function.uncurry g)) (u : α → ℝ) (hu : Measurable u) (hgInt :
    Integrable (fun z : α × β ↦ g z.1 z.2) ρ) (huInt : Integrable u ρ.fst) (hExpProd : Integrable
    (fun z : α × β ↦ Real.exp (-u z.1) * Real.exp (g z.1 z.2)) (ρ.fst.prod ρ.snd)) (hCrossInt :
    Integrable (fun z : α × β ↦ Real.exp (-u z.1) * ∫ y', Real.exp (g z.1 y') ∂ρ.snd) ρ) {K : ℕ}
    (hK : 1 ≤ K) : alphaInfoNCE ρ g u 0 K = tubaLowerBound ρ g u := by
  have : NeZero K := ⟨by omega⟩; rw [alphaInfoNCE_apply]
  simp_rw [show ∀ batch : Fin K → α × β, alphaInfoNCEDenom g u 0 K batch = Real.exp (u (batch
    0).1) from fun batch ↦ by simp [alphaInfoNCEDenom_apply]]
  have h1 : ∫ batch : Fin K → α × β, Real.log (Real.exp (g (batch 0).1 (batch 0).2) / Real.exp (u
    (batch 0).1)) ∂(Measure.pi fun _ : Fin K ↦ ρ) = ∫ z : α × β, (g z.1 z.2 - u z.1) ∂ρ := by
    rw [integral_pi_eval_zero ρ K (f := fun z : α × β ↦ Real.log (Real.exp (g z.1 z.2) / Real.exp
      (u z.1))) (by fun_prop)]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by
      dsimp only
      rw [Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp])
  have hZ_m : Measurable (fun x : α ↦ ∫ y', Real.exp (g x y') ∂ρ.snd) :=
    (StronglyMeasurable.integral_prod_right hg.exp.stronglyMeasurable).measurable
  have hcross_fst : Integrable (fun x : α ↦ Real.exp (-u x) * ∫ y', Real.exp (g x y') ∂ρ.snd)
    ρ.fst := (integrable_map_measure (hu.neg.exp.mul hZ_m).aestronglyMeasurable
    measurable_fst.aemeasurable).2 hCrossInt
  have h2 : ∫ batch : Fin K → α × β, Real.exp (g (batch 0).1 (batch 0).2) / Real.exp (u (batch
    0).1) ∂(Measure.pi fun _ : Fin K ↦ (ρ.fst.prod ρ.snd)) = ∫ z : α × β, Real.exp (-u z.1) * ∫
    y', Real.exp (g z.1 y') ∂ρ.snd ∂ρ := by
    rw [integral_pi_eval_zero (ρ.fst.prod ρ.snd) K (f := fun z : α × β ↦ Real.exp (g z.1 z.2) /
      Real.exp (u z.1)) (by fun_prop), show (fun z : α × β ↦ Real.exp (g z.1 z.2) / Real.exp (u
      z.1)) = fun z : α × β ↦ Real.exp (-u z.1) * Real.exp (g z.1 z.2) from
        funext fun z ↦ by rw [div_eq_mul_inv, mul_comm, ← Real.exp_neg],
      integral_prod _ hExpProd]
    simp_rw [integral_const_mul]; exact (integral_comp_fst'' hcross_fst).symm
  have h12 : Integrable (fun z : α × β ↦ g z.1 z.2 - u z.1) ρ := hgInt.sub (integrable_comp_fst''
    huInt)
  have h121 : Integrable (fun z : α × β ↦ g z.1 z.2 - u z.1 + 1) ρ := h12.add (integrable_const 1)
  rw [h1, h2, tubaLowerBound_def, integral_sub h121 hCrossInt, integral_add h12 (integrable_const
    (1 : ℝ)), integral_const, probReal_univ, smul_eq_mul, one_mul]; ring

/-- For $\alpha \in [0, 1]$ and bounded measurable critics `g`, `u`, `alphaInfoNCE ρ g u α K`
lower-bounds mutual information. -/
theorem ofReal_alphaInfoNCE_le_mutualInfo (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (g : α →
    β → ℝ) (hg : Measurable (Function.uncurry g)) {C : ℝ} (hC : ∀ x y, |g x y| ≤ C) (u : α → ℝ)
    (hu : Measurable u) {D : ℝ} (hD : ∀ x, |u x| ≤ D) {αParam : ℝ} (hα0 : 0 ≤ αParam) (hα1 :
    αParam ≤ 1) {K : ℕ} (hK : 1 ≤ K) : ENNReal.ofReal (alphaInfoNCE ρ g u αParam K) ≤ mutualInfo ρ
    := by
  have : NeZero K := ⟨by omega⟩; rw [alphaInfoNCE_apply]; simp_rw [alphaInfoNCEDenom_apply]
  set M := max C D
  let den : α → (Fin K → β) → ℝ := fun x ys ↦ αParam * ((1 / (K : ℝ)) * ∑ j : Fin K, Real.exp (g x
    (ys j))) + (1 - αParam) * Real.exp (u x)
  have hden_meas : Measurable (Function.uncurry den) := (measurable_const.mul
    (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ (hg.comp
    (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))).exp))).add
    (measurable_const.mul (hu.comp measurable_fst).exp)
  have hmean_bd : ∀ (x : α) (ys : Fin K → β), Real.exp (-M) ≤ (1 / (K : ℝ)) * ∑ j : Fin K,
      Real.exp (g x (ys j)) ∧ (1 / (K : ℝ)) * ∑ j : Fin K, Real.exp (g x (ys j)) ≤ Real.exp M :=
    fun x ys ↦ by
      simpa only [Fintype.card_fin] using exp_sum_mean_bounds (fun j : Fin K ↦ g x (ys j))
        (fun j ↦ (hC x (ys j)).trans (le_max_left C D))
  have hden_lo : ∀ x ys, Real.exp (-M) ≤ den x ys := fun x ys ↦ by
    nlinarith [mul_le_mul_of_nonneg_left (hmean_bd x ys).1 hα0, mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (le_trans (neg_le_neg (le_max_right C D)) (abs_le.mp (hD x)).1))
      (sub_nonneg.2 hα1)]
  have hden_hi : ∀ x ys, den x ys ≤ Real.exp M := fun x ys ↦ by
    nlinarith [mul_le_mul_of_nonneg_left (hmean_bd x ys).2 hα0, mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 ((le_of_abs_le (hD x)).trans (le_max_right C D))) (sub_nonneg.2 hα1)]
  have hratio_le : ∀ x ys, Real.exp (g x (ys 0)) / den x ys ≤ Real.exp (2 * M) := fun x ys ↦
    (div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 ((le_of_abs_le (hC _ _)).trans
      (le_max_left C D))) (Real.exp_pos (-M)) (hden_lo x ys)).trans_eq
      (by rw [← Real.exp_sub]; congr 1; ring)
  have hratio_ge : ∀ x ys, Real.exp (-2 * M) ≤ Real.exp (g x (ys 0)) / den x ys := fun x ys ↦
    (show Real.exp (-2 * M) = Real.exp (-M) / Real.exp M by rw [← Real.exp_sub]; congr 1; ring
    ).trans_le (div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (le_trans (neg_le_neg
      (le_max_left C D)) (abs_le.mp (hC _ _)).1)) (lt_of_lt_of_le (Real.exp_pos (-M))
      (hden_lo x ys)) (hden_hi x ys))
  let μβ := Measure.pi fun _ : Fin K ↦ ρ.snd
  let q : α × (Fin K → β) → ℝ := fun z ↦ Real.exp (g z.1 (z.2 0)) / den z.1 z.2
  have hq_meas : Measurable q := (hg.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp
    measurable_snd))).exp.div hden_meas
  have hq_pos : ∀ z, 0 < q z := fun z ↦ div_pos (Real.exp_pos _) (lt_of_lt_of_le (Real.exp_pos
    (-M)) (hden_lo z.1 z.2))
  have hExpInt : ∀ x : α, Integrable (fun ys : Fin K → β ↦ q (x, ys)) μβ := fun x ↦
    integrable_of_nonneg_le'' (hq_meas.comp (measurable_const.prodMk measurable_id)) (fun _ ↦
    (hq_pos _).le) (hratio_le x)
  have hZ_meas : Measurable (fun x : α ↦ ∫ ys : Fin K → β, q (x, ys) ∂μβ) :=
    (StronglyMeasurable.integral_prod_right hq_meas.stronglyMeasurable).measurable
  have hZ_hi : ∀ x, ∫ ys : Fin K → β, q (x, ys) ∂μβ ≤ Real.exp (2 * M) := fun x ↦ by
    simpa [μβ] using integral_mono (hExpInt x) (integrable_const (Real.exp (2 * M))) (hratio_le x)
  have hZ_lo : ∀ x, Real.exp (-2 * M) ≤ ∫ ys : Fin K → β, q (x, ys) ∂μβ := fun x ↦ by
    simpa [μβ] using integral_mono (integrable_const (Real.exp (-2 * M))) (hExpInt x) (hratio_ge x)
  exact ofReal_ratioInfoNCE_le_mutualInfo ρ hK q hq_meas hq_pos (integrable_of_abs_le''
    (hq_meas.log.comp (measurable_multiSampleMap K)) fun batch ↦ abs_log_le_of_exp_bounds'' (by
    simpa only [neg_mul] using hratio_ge _ _) (hratio_le _ _)) (integrable_of_nonneg_le'' hq_meas
    (fun z ↦ (hq_pos z).le) fun z ↦ hratio_le z.1 z.2) hExpInt (fun x ↦ lt_of_lt_of_le
    (Real.exp_pos _) (hZ_lo x)) (integrable_of_nonneg_le'' hZ_meas (fun x ↦ (lt_of_lt_of_le
    (Real.exp_pos _) (hZ_lo x)).le) hZ_hi) (integrable_of_abs_le'' hZ_meas.log fun x ↦
    abs_log_le_of_exp_bounds'' (by simpa only [neg_mul] using hZ_lo x) (hZ_hi x))

end AlphaInfoNCE

section Witnesses

private lemma integral_uniformBoolMeasure (f : Bool → ℝ) : ∫ b : Bool, f b ∂uniformBoolMeasure =
    2⁻¹ * f false + 2⁻¹ * f true := by
  rw [integral_fintype (μ := uniformBoolMeasure) .of_finite, Fintype.sum_bool, Measure.real,
    Measure.real, uniformBoolMeasure_singleton, uniformBoolMeasure_singleton]
  norm_num [smul_eq_mul]; ring

private lemma integral_diagonalBoolMeasure (f : Bool × Bool → ℝ) : ∫ z : Bool × Bool, f z
    ∂diagonalBoolMeasure = 2⁻¹ * f (false, false) + 2⁻¹ * f (true, true) := by
  rw [diagonalBoolMeasure_def, integral_map (by fun_prop) (by fun_prop),
    integral_uniformBoolMeasure]

/-- Non-vacuity benchmark witness on `diagonalBoolMeasure` comparing `NWJ`, `TUBA`, `UBA`, `DV`,
and `2`-sample `InfoNCE` with inverse temperature $\tau = \log 3$. -/
theorem witnesses_diagonalBoolMeasure :
    let g := bilinearCritic diagonalBoolEncoder diagonalBoolEncoder (Real.log 3)
    nwjLowerBound diagonalBoolMeasure (fun _ _ ↦ 1) = 0 ∧ tubaLowerBound diagonalBoolMeasure g
    (fun _ ↦ Real.log 2) = Real.log 2 - Real.log (4 / 3) ∧ ubaLowerBound diagonalBoolMeasure g =
    Real.log 2 - Real.log (4 / 3) ∧ dvLowerBound diagonalBoolMeasure g = Real.log 2 - Real.log (4
    / 3) ∧ infonceLowerBound diagonalBoolMeasure g 2 = 2⁻¹ * (Real.log 2 - Real.log (4 / 3)) ∧
    infonceLowerBound diagonalBoolMeasure g 2 < ubaLowerBound diagonalBoolMeasure g ∧ ubaLowerBound
    diagonalBoolMeasure g < (mutualInfo diagonalBoolMeasure).toReal := by
  intro g
  have hg_val : ∀ x y : Bool, g x y = if x = y then Real.log 3 else 0 := fun x y ↦ by
    cases x <;> cases y <;> simp [g, bilinearCritic_apply, diagonalBoolEncoder_apply,
      PiLp.inner_apply, PiLp.single_apply]
  have h43 : Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h32 : Real.log (3 / 2) = Real.log 3 - Real.log 2 := Real.log_div (by norm_num) two_ne_zero
  have huba : ubaLowerBound diagonalBoolMeasure g = Real.log 2 - Real.log (4 / 3) := by
    rw [ubaLowerBound_def, integral_diagonalBoolMeasure, fst_diagonalBoolMeasure,
      snd_diagonalBoolMeasure]; simp_rw [integral_uniformBoolMeasure]
    simp only [hg_val, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Real.exp_zero,
      Real.exp_log (by norm_num : (0 : ℝ) < 3)]; norm_num [h43]; ring
  have htuba : tubaLowerBound diagonalBoolMeasure g (fun _ ↦ Real.log 2) = Real.log 2 - Real.log
    (4 / 3) := by
    rw [tubaLowerBound_def, integral_diagonalBoolMeasure, snd_diagonalBoolMeasure]
    simp_rw [integral_uniformBoolMeasure]
    simp only [hg_val, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Real.exp_zero,
      Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3), Real.exp_log two_pos]
    norm_num [h43]; ring
  have hdv : dvLowerBound diagonalBoolMeasure g = Real.log 2 - Real.log (4 / 3) := by
    rw [dvLowerBound_def, integral_diagonalBoolMeasure, fst_diagonalBoolMeasure,
      snd_diagonalBoolMeasure, integral_prod _ .of_finite]; simp_rw [integral_uniformBoolMeasure]
    simp only [hg_val, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Real.exp_zero,
      Real.exp_log (by norm_num : (0 : ℝ) < 3)]; norm_num [h43]; ring
  have hinfonce : infonceLowerBound diagonalBoolMeasure g 2 = 2⁻¹ * (Real.log 2 - Real.log (4 /
    3)) := by
    have hmp := (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ diagonalBoolMeasure)).map_eq
    have h2 : ∫ p : (Bool × Bool) × (Bool × Bool), Real.log (Real.exp (g p.1.1 p.1.2) / ((1 / (2 :
      ℝ)) * (Real.exp (g p.1.1 p.1.2) + Real.exp (g p.1.1 p.2.2)))) ∂(diagonalBoolMeasure.prod
      diagonalBoolMeasure) = infonceLowerBound diagonalBoolMeasure g 2 := by
      rw [← hmp, integral_map (MeasurableEquiv.piFinTwo _).measurable.aemeasurable
        (Measurable.of_discrete (α := (Bool × Bool) × (Bool × Bool))).aestronglyMeasurable,
        infonceLowerBound_apply]
      simp only [MeasurableEquiv.piFinTwo_apply, Fin.sum_univ_two, Fin.isValue]; norm_num
    rw [← h2, integral_prod _ .of_finite]; simp_rw [integral_diagonalBoolMeasure]
    simp only [hg_val, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Real.exp_zero,
      Real.exp_log (by norm_num : (0 : ℝ) < 3)]; norm_num [Real.log_one, h32, h43]; ring
  have hpos : 0 < Real.log 2 - Real.log (4 / 3) := by
    rw [← Real.log_div two_ne_zero (by norm_num)]; norm_num; exact Real.log_pos (by norm_num)
  refine ⟨?_, htuba, huba, hdv, hinfonce, by linarith, ?_⟩
  · rw [nwjLowerBound_def, integral_diagonalBoolMeasure, fst_diagonalBoolMeasure,
      snd_diagonalBoolMeasure]; simp_rw [integral_uniformBoolMeasure]
    rw [show 2⁻¹ * (1 : ℝ) + 2⁻¹ * 1 - (2⁻¹ * (Real.exp (-1) * (2⁻¹ * Real.exp 1 + 2⁻¹ * Real.exp
      1)) + 2⁻¹ * (Real.exp (-1) * (2⁻¹ * Real.exp 1 + 2⁻¹ * Real.exp 1))) =
        1 - Real.exp (-1) * Real.exp 1 by ring,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, sub_self]
  · rw [huba, mutualInfo_diagonalBoolMeasure, ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 4 / 3)]

end Witnesses

end Papers.arxiv_2107_01131
