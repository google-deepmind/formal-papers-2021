module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farid Shahandeh, "Quantum computational
   advantage implies contextuality", arXiv:2112.00024, https://arxiv.org/abs/2112.00024.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00024.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.ToMeasure
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Invertible Stochastic Maps and the Lemma of `arXiv:2112.00024`

This module formalizes the stochastic-map analysis surrounding the Lemma of
`main.tex` (`main.tex:330-341`):

1. **Farahat–Schwarz–Attal theorem (`main.tex:340`)**: Every two-sided invertible Markov kernel
   on a measurable space with measurable singletons (`[MeasurableSingletonClass Λ]`, covering
   both finite and infinite/continuous ontic spaces) is a measurable bijection
   (`invertible_markovKernel_deterministic`), specializing to permutation matrices for
   `Matrix.colStochastic` (`invertible_colStochastic_isPermMatrix`).
2. **Repaired Lemma (`main.tex:330-341`)**: In any *unital* NCOM (`M.IsUnital`, i.e.
   `τ(I) = Kernel.id`) on a `[MeasurableSingletonClass Λ]` space, every operationally invertible
   transformation is represented by a bijectively deterministic Markov kernel
   (`unital_ncom_opInvertible_deterministic`).
3. **Disproof of the literal Lemma without unitality (`main.tex:330-331`)**: Doubling any NCOM
   `Λ ↦ Λ × Bool` preserves Eq. (2), functorial composition, and all three broad noncontextuality
   axioms while making every transformation strictly non-deterministic
   (`OntologicalModel.double_isNCOM`, `OntologicalModel.double_not_deterministic`,
   `not_literal_lemma_deterministic_gates`).
4. **Disproof of the restrictively-invertible extension claim (`main.tex:339`)**: On `Fin 3`,
   column-stochastic matrices can invertibly map `(1/2, 1/2, 0)` to `(1/3, 1/3, 1/3)` and back,
   yet no invertible stochastic matrix maps `(1/2, 1/2, 0)` to `(1/3, 1/3, 1/3)`
   (`not_restrictively_invertible_extension`).

## Main results

* `Papers.arxiv_2112_00024.invertible_markovKernel_deterministic`
* `Papers.arxiv_2112_00024.invertible_colStochastic_isPermMatrix`
* `Papers.arxiv_2112_00024.unital_ncom_opInvertible_deterministic`
* `Papers.arxiv_2112_00024.not_literal_lemma_deterministic_gates`
* `Papers.arxiv_2112_00024.not_forall_ncom_opInvertible_deterministic`
* `Papers.arxiv_2112_00024.not_restrictively_invertible_extension`
* `Papers.arxiv_2112_00024.not_forall_restrictively_invertible_extension`
-/

public section

namespace Papers.arxiv_2112_00024

open Cslib.Quantum MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal ProbabilityTheory

/-! ### Farahat–Schwarz–Attal theorem for general measurable spaces and finite matrices -/

private lemma eq_dirac_of_compl_singleton_eq_zero {Λ : Type*} [MeasurableSpace Λ]
    {μ : Measure Λ} [IsProbabilityMeasure μ] {x : Λ}
    (hx : μ ({x}ᶜ) = 0) : μ = Measure.dirac x := by
  ext s hs
  by_cases hxs : x ∈ s
  · rw [Measure.dirac_apply' _ hs, Set.indicator_of_mem hxs, Pi.one_apply]
    have hsc : μ sᶜ = 0 :=
      le_antisymm ((measure_mono (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hxs)))
        |>.trans hx.le) zero_le
    have hsum := measure_add_measure_compl (μ := μ) hs
    rw [hsc, add_zero, measure_univ] at hsum
    exact hsum
  · rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem hxs]
    exact le_antisymm
      ((measure_mono (Set.subset_compl_singleton_iff.mpr hxs)).trans hx.le) zero_le

private lemma exists_dirac_of_comp_id {Λ : Type*} [MeasurableSpace Λ]
    [MeasurableSingletonClass Λ] {κ κ' : Kernel Λ Λ} [IsMarkovKernel κ] [IsMarkovKernel κ']
    (hleft : κ' ∘ₖ κ = Kernel.id) (hright : κ ∘ₖ κ' = Kernel.id) (x : Λ) :
    ∃ y : Λ, κ x = Measure.dirac y := by
  have hcomp : (κ' ∘ₖ κ) x ({x}ᶜ) = 0 := by
    rw [hleft, Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton x).compl]
    simp
  have hae : (fun y => κ' y ({x}ᶜ)) =ᵐ[κ x] 0 :=
    (Kernel.comp_null x (measurableSet_singleton x).compl).mp hcomp
  obtain ⟨y, hy⟩ := Filter.Eventually.exists hae
  have hdir : κ' y = Measure.dirac x := eq_dirac_of_compl_singleton_eq_zero hy
  refine ⟨y, ?_⟩
  ext s hs
  calc κ x s
      = ∫⁻ z, κ z s ∂Measure.dirac x := (lintegral_dirac' x (κ.measurable_coe hs)).symm
    _ = ∫⁻ z, κ z s ∂κ' y := by rw [← hdir]
    _ = (κ ∘ₖ κ') y s := (Kernel.comp_apply' κ κ' y hs).symm
    _ = Measure.dirac y s := by rw [hright, Kernel.id_apply]

private lemma measurable_of_eq_dirac {Λ : Type*} [MeasurableSpace Λ]
    {κ : Kernel Λ Λ} {f : Λ → Λ} (hf : ∀ x, κ x = Measure.dirac (f x)) :
    Measurable f := by
  intro s hs
  have hpre : f ⁻¹' s = (fun x => κ x s) ⁻¹' {1} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hf x, Measure.dirac_apply' _ hs]
    by_cases hfx : f x ∈ s
    · simp [hfx]
    · simp [hfx]
  rw [hpre]
  exact (κ.measurable_coe hs) (measurableSet_singleton 1)

/-- **Farahat–Schwarz–Attal theorem** (`main.tex:340`): every two-sided invertible Markov kernel
on a measurable space with measurable singletons (finite or infinite/continuous) is deterministic
and given by a measurable bijection `e : Λ ≃ᵐ Λ`. -/
theorem invertible_markovKernel_deterministic {Λ : Type*} [MeasurableSpace Λ]
    [MeasurableSingletonClass Λ] {κ κ' : Kernel Λ Λ} [IsMarkovKernel κ] [IsMarkovKernel κ']
    (hleft : κ' ∘ₖ κ = Kernel.id) (hright : κ ∘ₖ κ' = Kernel.id) :
    ∃ e : Λ ≃ᵐ Λ, (∀ l, κ l = Measure.dirac (e l)) ∧ (∀ l, κ' l = Measure.dirac (e.symm l)) := by
  classical
  have hκ : ∀ x, ∃ y, κ x = Measure.dirac y := exists_dirac_of_comp_id hleft hright
  have hκ' : ∀ y, ∃ x, κ' y = Measure.dirac x := exists_dirac_of_comp_id hright hleft
  let f : Λ → Λ := fun x => Classical.choose (hκ x)
  let g : Λ → Λ := fun y => Classical.choose (hκ' y)
  have hf : ∀ x, κ x = Measure.dirac (f x) := fun x => Classical.choose_spec (hκ x)
  have hg : ∀ y, κ' y = Measure.dirac (g y) := fun y => Classical.choose_spec (hκ' y)
  have hgf : ∀ x, g (f x) = x := fun x => by
    have h1 : Measure.dirac (g (f x)) {x} = 1 := by
      calc Measure.dirac (g (f x)) {x}
          = κ' (f x) {x} := (congrArg (fun μ => μ {x}) (hg (f x))).symm
        _ = ∫⁻ y, κ' y {x} ∂Measure.dirac (f x) :=
            (lintegral_dirac' (f x) (κ'.measurable_coe (measurableSet_singleton x))).symm
        _ = ∫⁻ y, κ' y {x} ∂κ x := by rw [← hf x]
        _ = (κ' ∘ₖ κ) x {x} := (Kernel.comp_apply' κ' κ x (measurableSet_singleton x)).symm
        _ = Measure.dirac x {x} := by rw [hleft, Kernel.id_apply]
        _ = 1 := by simp
    rw [Measure.dirac_apply' _ (measurableSet_singleton x)] at h1
    by_contra hne
    simp [Set.indicator_of_notMem (show g (f x) ∉ ({x} : Set Λ) from hne)] at h1
  have hfg : ∀ y, f (g y) = y := fun y => by
    have h1 : Measure.dirac (f (g y)) {y} = 1 := by
      calc Measure.dirac (f (g y)) {y}
          = κ (g y) {y} := (congrArg (fun μ => μ {y}) (hf (g y))).symm
        _ = ∫⁻ x, κ x {y} ∂Measure.dirac (g y) :=
            (lintegral_dirac' (g y) (κ.measurable_coe (measurableSet_singleton y))).symm
        _ = ∫⁻ x, κ x {y} ∂κ' y := by rw [← hg y]
        _ = (κ ∘ₖ κ') y {y} := (Kernel.comp_apply' κ κ' y (measurableSet_singleton y)).symm
        _ = Measure.dirac y {y} := by rw [hright, Kernel.id_apply]
        _ = 1 := by simp
    rw [Measure.dirac_apply' _ (measurableSet_singleton y)] at h1
    by_contra hne
    simp [Set.indicator_of_notMem (show f (g y) ∉ ({y} : Set Λ) from hne)] at h1
  refine ⟨{
    toFun := f
    invFun := g
    left_inv := hgf
    right_inv := hfg
    measurable_toFun := measurable_of_eq_dirac hf
    measurable_invFun := measurable_of_eq_dirac hg
  }, hf, hg⟩

private noncomputable def colStochasticKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A ∈ Matrix.colStochastic ℝ ι) :
    @Kernel ι ι ⊤ ⊤ :=
  let _ : MeasurableSpace ι := ⊤
  { toFun := fun j =>
      (PMF.ofFintype (fun i => ENNReal.ofReal (A i j)) <| by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Matrix.nonneg_of_mem_colStochastic hA),
          Matrix.sum_col_of_mem_colStochastic hA j, ENNReal.ofReal_one]).toMeasure
    measurable' := measurable_of_finite _ }

private lemma isMarkov_colStochasticKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A ∈ Matrix.colStochastic ℝ ι) :
    @IsMarkovKernel ι ι ⊤ ⊤ (colStochasticKernel A hA) := by
  let _ : MeasurableSpace ι := ⊤
  constructor
  intro j
  change IsProbabilityMeasure (PMF.toMeasure _)
  infer_instance

private lemma colStochasticKernel_apply_singleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A ∈ Matrix.colStochastic ℝ ι) (j i : ι) :
    colStochasticKernel A hA j {i} = ENNReal.ofReal (A i j) := by
  let _ : MeasurableSpace ι := ⊤
  simp [colStochasticKernel]

private lemma colStochasticKernel_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A ∈ Matrix.colStochastic ℝ ι)
    (hB : B ∈ Matrix.colStochastic ℝ ι) :
    let _ : MeasurableSpace ι := ⊤
    colStochasticKernel B hB ∘ₖ colStochasticKernel A hA =
      colStochasticKernel (B * A) (Submonoid.mul_mem _ hB hA) := by
  let _ : MeasurableSpace ι := ⊤
  have _ : IsMarkovKernel (colStochasticKernel A hA) := isMarkov_colStochasticKernel A hA
  have _ : IsMarkovKernel (colStochasticKernel B hB) := isMarkov_colStochasticKernel B hB
  ext j s _
  have hsing : ∀ i : ι, (colStochasticKernel B hB ∘ₖ colStochasticKernel A hA) j {i} =
      colStochasticKernel (B * A) (Submonoid.mul_mem _ hB hA) j {i} := fun i => by
    have hsi : MeasurableSet ({i} : Set ι) := trivial
    rw [Kernel.comp_apply' _ _ _ hsi]
    rw [colStochasticKernel_apply_singleton]
    have hlint : ∫⁻ k, colStochasticKernel B hB k {i} ∂colStochasticKernel A hA j =
        ∑ k : ι, colStochasticKernel A hA j {k} * colStochasticKernel B hB k {i} := by
      let pA : PMF ι := PMF.ofFintype (fun r => ENNReal.ofReal (A r j)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => Matrix.nonneg_of_mem_colStochastic hA),
          Matrix.sum_col_of_mem_colStochastic hA j, ENNReal.ofReal_one])
      have hpA : colStochasticKernel A hA j = pA.toMeasure := rfl
      rw [hpA, PMF.lintegral_toMeasure _ (measurable_of_finite _), tsum_fintype]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsk : MeasurableSet ({k} : Set ι) := trivial
      rw [PMF.toMeasure_apply_singleton _ _ hsk]
    rw [hlint]
    simp_rw [colStochasticKernel_apply_singleton]
    rw [Matrix.mul_apply,
      ENNReal.ofReal_sum_of_nonneg (fun k _ =>
        mul_nonneg (Matrix.nonneg_of_mem_colStochastic hB)
          (Matrix.nonneg_of_mem_colStochastic hA))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ENNReal.ofReal_mul (Matrix.nonneg_of_mem_colStochastic hB), mul_comm]
  have hEq : (colStochasticKernel B hB ∘ₖ colStochasticKernel A hA) j =
      colStochasticKernel (B * A) (Submonoid.mul_mem _ hB hA) j := by
    refine Measure.ext_of_singleton fun i => hsing i
  exact congrArg (fun μ => μ s) hEq

private lemma colStochasticKernel_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    let _ : MeasurableSpace ι := ⊤
    colStochasticKernel (1 : Matrix ι ι ℝ) (Submonoid.one_mem _) = Kernel.id := by
  let _ : MeasurableSpace ι := ⊤
  ext j s _
  have hEq : colStochasticKernel (1 : Matrix ι ι ℝ) (Submonoid.one_mem _) j =
      Measure.dirac j := by
    refine Measure.ext_of_singleton fun i => ?_
    have hsi : MeasurableSet ({i} : Set ι) := trivial
    rw [colStochasticKernel_apply_singleton, Matrix.one_apply, Measure.dirac_apply' _ hsi]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Kernel.id_apply]
  exact congrArg (fun μ => μ s) hEq

/-- **Farahat (1966) / Schwarz (1967) finite-dimensional theorem** (`main.tex:340`): every
column-stochastic matrix with a column-stochastic inverse is a permutation matrix. -/
theorem invertible_colStochastic_isPermMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A ∈ Matrix.colStochastic ℝ ι)
    (hB : B ∈ Matrix.colStochastic ℝ ι) (hBA : B * A = 1) :
    ∃ σ : Equiv.Perm ι, A = σ.permMatrix ℝ := by
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have _ : IsMarkovKernel (colStochasticKernel A hA) := isMarkov_colStochasticKernel A hA
  have _ : IsMarkovKernel (colStochasticKernel B hB) := isMarkov_colStochasticKernel B hB
  have hAB : A * B = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl ι)).mpr hBA
  have hleft : colStochasticKernel B hB ∘ₖ colStochasticKernel A hA = Kernel.id := by
    rw [colStochasticKernel_mul, ← colStochasticKernel_one (ι := ι)]
    congr 1
  have hright : colStochasticKernel A hA ∘ₖ colStochasticKernel B hB = Kernel.id := by
    rw [colStochasticKernel_mul, ← colStochasticKernel_one (ι := ι)]
    congr 1
  obtain ⟨e, he, _⟩ := invertible_markovKernel_deterministic hleft hright
  refine ⟨e.toEquiv.symm, ?_⟩
  ext i j
  have hsi : MeasurableSet ({i} : Set ι) := trivial
  have hval : ENNReal.ofReal (A i j) = Measure.dirac (e j) {i} := by
    rw [← colStochasticKernel_apply_singleton A hA j i, he j]
  rw [Measure.dirac_apply' _ hsi] at hval
  have hnonneg : 0 ≤ A i j := Matrix.nonneg_of_mem_colStochastic hA
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
    Option.some.injEq]
  by_cases h : e.toEquiv.symm i = j
  · have hje : e j = i := by rw [← h]; exact e.apply_symm_apply i
    simp only [h, ite_true]
    rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr hje), Pi.one_apply] at hval
    have h1 := congrArg ENNReal.toReal hval
    simpa [ENNReal.toReal_ofReal hnonneg] using h1
  · have hje : e j ≠ i := fun hEq => h (by rw [← hEq]; exact e.symm_apply_apply j)
    simp only [h, ite_false]
    rw [Set.indicator_of_notMem (show e j ∉ ({i} : Set ι) from hje)] at hval
    have h0 := congrArg ENNReal.toReal hval
    simpa [ENNReal.toReal_ofReal hnonneg] using h0

/-! ### Repaired Lemma: unital NCOMs force invertible gates to be deterministic -/

/-- **Repaired Lemma** (`main.tex:330-341`): in any *unital* (`M.IsUnital`, i.e.
`τ(I) = Kernel.id`) noncontextual ontological model on a measurable space with measurable
singletons, every operationally invertible transformation is represented by a bijectively
deterministic Markov kernel. -/
theorem unital_ncom_opInvertible_deterministic {O : OperationalCircuitTheory} {Λ : Type}
    [MeasurableSpace Λ] [MeasurableSingletonClass Λ] (M : OntologicalModel O Λ)
    (hNCOM : M.IsNCOM) (hUnital : M.IsUnital) {t : O.Trans} (ht : O.IsOpInvertible t) :
    OntologicalModel.IsBijectiveDeterministicKernel (M.trans t) := by
  obtain ⟨tInv, hL, hR⟩ := ht
  have htransL : M.trans tInv ∘ₖ M.trans t = Kernel.id := by
    rw [← M.comp_trans, ← hUnital]
    exact (hNCOM.2.1 _ _).mp hL
  have htransR : M.trans t ∘ₖ M.trans tInv = Kernel.id := by
    rw [← M.comp_trans, ← hUnital]
    exact (hNCOM.2.1 _ _).mp hR
  obtain ⟨e, he, _⟩ := invertible_markovKernel_deterministic htransL htransR
  exact ⟨e, he⟩

/-- Every quantum circuit `C : Circuit n` is operationally invertible in
`fullQuantumCircuitTheory n`. -/
theorem fullQuantumCircuitTheory_isOpInvertible (n : ℕ) (C : Circuit n) :
    (fullQuantumCircuitTheory n).IsOpInvertible C := by
  let Cinv : Circuit n := [⟨n, C.matrix⁻¹, Function.Embedding.refl (Fin n)⟩]
  have hinv_mat : Cinv.matrix = C.matrix⁻¹ := by
    simp only [Cinv, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix]
    apply Subtype.ext
    ext y x
    rw [place_apply]
    have hcond : ∀ j : Fin n, (¬∃ i : Fin n, Function.Embedding.refl (Fin n) i = j) → y j = x j :=
      fun j hj => False.elim (hj ⟨j, rfl⟩)
    rw [ite_eq_left hcond]
    rfl
  refine ⟨Cinv, ?_, ?_⟩
  · intro ρ (Cpre : Circuit n) (Cpost : Circuit n) M x
    change M.outcomePMF (PureState.evolve (Cpre ++ (C ++ Cinv) ++ Cpost).matrix ρ) x =
      M.outcomePMF (PureState.evolve (Cpre ++ [] ++ Cpost).matrix ρ) x
    simp [Circuit.matrix_append, hinv_mat, mul_assoc]
  · intro ρ (Cpre : Circuit n) (Cpost : Circuit n) M x
    change M.outcomePMF (PureState.evolve (Cpre ++ (Cinv ++ C) ++ Cpost).matrix ρ) x =
      M.outcomePMF (PureState.evolve (Cpre ++ [] ++ Cpost).matrix ρ) x
    simp [Circuit.matrix_append, hinv_mat, mul_assoc]

/-- Specialization of the repaired Lemma to `fullQuantumCircuitTheory n`: in any unital NCOM on a
`[MeasurableSingletonClass Λ]` space, every quantum circuit (and in particular every single- or
two-qubit gate) acts as a measurable bijection on `Λ`. -/
theorem unital_ncom_fullQuantum_deterministic {n : ℕ} {Λ : Type} [MeasurableSpace Λ]
    [MeasurableSingletonClass Λ] (M : OntologicalModel (fullQuantumCircuitTheory n) Λ)
    (hNCOM : M.IsNCOM) (hUnital : M.IsUnital) (C : Circuit n) :
    OntologicalModel.IsBijectiveDeterministicKernel (M.trans C) :=
  unital_ncom_opInvertible_deterministic M hNCOM hUnital
    (fullQuantumCircuitTheory_isOpInvertible n C)

/-! ### Refutation of the literal Lemma without unitality (`main.tex:330-331`) -/

private noncomputable def fairCoin : @Measure Bool ⊤ :=
  let _ : MeasurableSpace Bool := ⊤
  (Cslib.Probability.PMF.uniformOfFintype Bool).toMeasure

private lemma isProb_fairCoin : @IsProbabilityMeasure Bool ⊤ fairCoin := by
  let _ : MeasurableSpace Bool := ⊤
  change IsProbabilityMeasure (PMF.toMeasure _)
  infer_instance

private lemma fairCoin_singleton (b : Bool) : fairCoin {b} = (2 : ℝ≥0∞)⁻¹ := by
  let _ : MeasurableSpace Bool := ⊤
  simp [fairCoin, Cslib.Probability.PMF.uniformOfFintype_apply]

private noncomputable def doubleKernel {Λ : Type} [MeasurableSpace Λ] (κ : Kernel Λ Λ) :
    @Kernel (Λ × Bool) (Λ × Bool) (@Prod.instMeasurableSpace Λ Bool _ ⊤)
      (@Prod.instMeasurableSpace Λ Bool _ ⊤) :=
  let _ : MeasurableSpace Bool := ⊤
  (κ.prod (Kernel.const Λ fairCoin)).comap Prod.fst measurable_fst

private lemma doubleKernel_apply {Λ : Type} [MeasurableSpace Λ] (κ : Kernel Λ Λ)
    [IsMarkovKernel κ] (q : Λ × Bool) :
    doubleKernel κ q = (κ q.1).prod fairCoin := by
  let _ : MeasurableSpace Bool := ⊤
  have _ : IsProbabilityMeasure fairCoin := isProb_fairCoin
  simp [doubleKernel, Kernel.comap_apply, Kernel.prod_apply]

/-- Doubling an ontological model `Λ ↦ Λ × Bool` by taking the product with an independent fair
coin at every preparation and every transformation. This preserves Eq. (2), functorial
composition, and all three broad noncontextuality conditions while destroying determinism of
every transformation. -/
noncomputable def OntologicalModel.double {O : OperationalCircuitTheory} {Λ : Type}
    [MeasurableSpace Λ] (M : OntologicalModel O Λ) :
    @OntologicalModel O (Λ × Bool) (@Prod.instMeasurableSpace Λ Bool _ ⊤) :=
  let _ : MeasurableSpace Bool := ⊤
  let _ : MeasurableSpace O.Outcome := ⊤
  have _ : IsProbabilityMeasure fairCoin := isProb_fairCoin
  { prep := fun p => (M.prep p).prod fairCoin
    isProb_prep := fun _ => inferInstance
    trans := fun t => doubleKernel (M.trans t)
    isMarkov_trans := fun t => by
      change IsMarkovKernel ((M.trans t).prod (Kernel.const Λ fairCoin) |>.comap Prod.fst
        measurable_fst)
      infer_instance
    comp_trans := fun t₂ t₁ => by
      have _ : IsMarkovKernel (doubleKernel (M.trans t₁)) := by
        change IsMarkovKernel (((M.trans t₁).prod (Kernel.const Λ fairCoin)).comap Prod.fst
          measurable_fst)
        infer_instance
      have _ : IsMarkovKernel (doubleKernel (M.trans t₂)) := by
        change IsMarkovKernel (((M.trans t₂).prod (Kernel.const Λ fairCoin)).comap Prod.fst
          measurable_fst)
        infer_instance
      ext ⟨l, b⟩ s hs
      rw [Kernel.comp_apply' _ _ _ hs, doubleKernel_apply, doubleKernel_apply]
      simp_rw [doubleKernel_apply]
      rw [M.comp_trans, MeasureTheory.lintegral_prod]
      · simp_rw [lintegral_const, measure_univ, mul_one]
        rw [Measure.prod_apply hs]
        have hcomp : ∫⁻ l', ((M.trans t₂ l').prod fairCoin) s ∂M.trans t₁ l =
            ∫⁻ l', (∫⁻ l'', fairCoin (Prod.mk l'' ⁻¹' s) ∂M.trans t₂ l') ∂M.trans t₁ l :=
          lintegral_congr fun l' => Measure.prod_apply hs
        rw [hcomp, Kernel.comp_apply]
        rw [Measure.lintegral_bind (M.trans t₂).measurable.aemeasurable
          (measurable_measure_prodMk_left hs).aemeasurable]
      · have hmeas : Measurable (fun q : Λ × Bool => doubleKernel (M.trans t₂) q s) :=
          Kernel.measurable_coe _ hs
        simpa only [doubleKernel_apply] using hmeas.aemeasurable
    meas := fun m => (M.meas m).comap Prod.fst measurable_fst
    isMarkov_meas := fun _ => inferInstance
    reproduces := fun p t m x => by
      have hmeas : MeasurableSet ({x} : Set O.Outcome) := trivial
      rw [Measure.bind_apply hmeas
        ((M.meas m).comap Prod.fst measurable_fst).measurable.aemeasurable]
      have hbind : ((M.prep p).prod fairCoin).bind (doubleKernel (M.trans t)) =
          ((M.prep p).bind (M.trans t)).prod fairCoin := by
        ext s hs
        rw [Measure.bind_apply hs (Kernel.measurable _).aemeasurable, Measure.prod_apply hs]
        simp_rw [doubleKernel_apply]
        rw [MeasureTheory.lintegral_prod]
        · simp_rw [lintegral_const, measure_univ, mul_one]
          have h1 : ∫⁻ l, ((M.trans t l).prod fairCoin) s ∂M.prep p =
              ∫⁻ l, (∫⁻ l', fairCoin (Prod.mk l' ⁻¹' s) ∂M.trans t l) ∂M.prep p :=
            lintegral_congr fun l => Measure.prod_apply hs
          rw [h1, Measure.lintegral_bind (M.trans t).measurable.aemeasurable
            (measurable_measure_prodMk_left hs).aemeasurable]
        · have hmeas' : Measurable (fun q : Λ × Bool => doubleKernel (M.trans t) q s) :=
            Kernel.measurable_coe _ hs
          simpa only [doubleKernel_apply] using hmeas'.aemeasurable
      rw [hbind]
      change ∫⁻ q, M.meas m q.1 {x} ∂((M.prep p).bind (M.trans t)).prod fairCoin = O.prob p t m x
      rw [MeasureTheory.lintegral_prod]
      · simp_rw [lintegral_const, measure_univ, mul_one]
        rw [← Measure.bind_apply hmeas (M.meas m).measurable.aemeasurable]
        exact M.reproduces p t m x
      · exact (((M.meas m).measurable_coe hmeas).comp measurable_fst).aemeasurable }

/-- Doubling preserves all three broad noncontextuality axioms (`main.tex:277, 282, 285`). -/
theorem OntologicalModel.double_isNCOM {O : OperationalCircuitTheory} {Λ : Type}
    [MeasurableSpace Λ] (M : OntologicalModel O Λ) (hNCOM : M.IsNCOM) :
    @OntologicalModel.IsNCOM O (Λ × Bool) (@Prod.instMeasurableSpace Λ Bool _ ⊤) M.double := by
  let _ : MeasurableSpace Bool := ⊤
  have _ : IsProbabilityMeasure fairCoin := isProb_fairCoin
  have hprod_inj : ∀ μ₁ μ₂ : Measure Λ, IsProbabilityMeasure μ₁ → IsProbabilityMeasure μ₂ →
      μ₁.prod fairCoin = μ₂.prod fairCoin → μ₁ = μ₂ := fun μ₁ μ₂ _ _ h => by
    have hfst := congrArg (Measure.map Prod.fst) h
    simpa only [Measure.map_fst_prod, measure_univ, one_smul] using hfst
  refine ⟨?_, ?_, ?_⟩
  · intro p₁ p₂
    rw [hNCOM.1 p₁ p₂]
    constructor
    · intro h; simp only [OntologicalModel.double, h]
    · intro h; exact hprod_inj _ _ inferInstance inferInstance h
  · intro t₁ t₂
    rw [hNCOM.2.1 t₁ t₂]
    constructor
    · intro h; simp only [OntologicalModel.double, h]
    · intro h
      ext l s hs
      have h' : (M.trans t₁ l).prod fairCoin = (M.trans t₂ l).prod fairCoin := by
        have h0 := congrArg (fun κ => κ (l, false)) h
        simpa only [OntologicalModel.double, doubleKernel_apply] using h0
      exact congrArg (fun μ => μ s) (hprod_inj _ _ inferInstance inferInstance h')
  · intro m₁ m₂
    rw [hNCOM.2.2 m₁ m₂]
    constructor
    · intro h; simp only [OntologicalModel.double, h]
    · intro h
      let _ : MeasurableSpace O.Outcome := ⊤
      ext l s hs
      have h0 := congrArg (fun κ => κ (l, false) s) h
      exact h0

/-- Every transformation in `M.double` is strictly non-deterministic (when `Λ` is nonempty). -/
theorem OntologicalModel.double_not_deterministic {O : OperationalCircuitTheory} {Λ : Type}
    [MeasurableSpace Λ] [Nonempty Λ] (M : OntologicalModel O Λ) (t : O.Trans) :
    ¬ @OntologicalModel.IsDeterministicKernel (Λ × Bool) (@Prod.instMeasurableSpace Λ Bool _ ⊤)
        (M.double.trans t) := by
  let _ : MeasurableSpace Bool := ⊤
  have _ : IsProbabilityMeasure fairCoin := isProb_fairCoin
  rintro ⟨f, _, hf⟩
  obtain ⟨l₀⟩ := ‹Nonempty Λ›
  have htrue : MeasurableSet ({true} : Set Bool) := trivial
  have hset : MeasurableSet ((Set.univ : Set Λ) ×ˢ ({true} : Set Bool)) :=
    MeasurableSet.univ.prod htrue
  have h1 := congrArg (fun μ => μ ((Set.univ : Set Λ) ×ˢ ({true} : Set Bool))) (hf (l₀, false))
  have hval : M.double.trans t (l₀, false) = (M.trans t l₀).prod fairCoin :=
    doubleKernel_apply (M.trans t) (l₀, false)
  rw [hval, Measure.prod_prod, measure_univ, one_mul, fairCoin_singleton,
    Measure.dirac_apply' _ hset] at h1
  by_cases hmem : f (l₀, false) ∈ (Set.univ : Set Λ) ×ˢ ({true} : Set Bool)
  · rw [Set.indicator_of_mem hmem, Pi.one_apply] at h1
    have h2 : ((2 : ℝ≥0∞)⁻¹).toReal = (1 : ℝ≥0∞).toReal := congrArg ENNReal.toReal h1
    norm_num at h2
  · rw [Set.indicator_of_notMem hmem] at h1
    have h2 : ((2 : ℝ≥0∞)⁻¹).toReal = (0 : ℝ≥0∞).toReal := congrArg ENNReal.toReal h1
    norm_num at h2

/-- A single-qubit `NOT` placed gate on wire `0`. -/
noncomputable def singleNotGate : PlacedGate 1 where
  arity := 1
  gate := Gate.not
  wires := Function.Embedding.refl (Fin 1)

/-- The 1-qubit reversible gate set `{NOT}` (single-qubit gate, `NOT² = I`). -/
noncomputable def notGateSet : Set (Σ k, Gate k) :=
  {⟨1, Gate.not⟩}

private theorem circuit_not_parity (C : Circuit 1) (hC : C.IsOver notGateSet) :
    ∀ x : Fin 1 → Bool,
      C.eval (ket x) = ket (fun _ => xor (x 0) (C.length % 2 == 1)) := by
  induction C with
  | nil =>
    intro x
    simp only [Circuit.eval_nil, List.length_nil, Nat.zero_mod, Nat.reduceBEq, Bool.xor_false]
    congr 1
    funext i
    fin_cases i
    rfl
  | cons g rest ih =>
    intro x
    have hg : ⟨g.arity, g.gate⟩ ∈ notGateSet := hC g List.mem_cons_self
    have hrest : Circuit.IsOver notGateSet rest := fun g' hg' => hC g' (List.mem_cons_of_mem g hg')
    simp only [notGateSet, Set.mem_singleton_iff, Sigma.mk.inj_iff] at hg
    rcases hg with ⟨ha, hgate⟩
    rcases g with ⟨arity, gate, wires⟩
    dsimp only at ha hgate
    subst ha
    have hgate' : gate = Gate.not := eq_of_heq hgate
    subst hgate'
    have hw : wires = Function.Embedding.refl (Fin 1) := by
      apply Function.Embedding.ext
      intro i
      exact Subsingleton.elim _ _
    subst hw
    have hstep : (PlacedGate.mk 1 Gate.not (Function.Embedding.refl (Fin 1))).eval (ket x) =
        ket (fun _ => !x 0) := by
      unfold Gate.not Gate.ofInvolutive
      rw [PlacedGate.eval_ofPerm_ket]
      congr 1
      funext i
      fin_cases i
      exact splitEquiv_symm_apply_wire (Function.Embedding.refl (Fin 1)) _ _ 0
    rw [Circuit.eval_cons, hstep, ih hrest]
    congr 1
    funext i
    fin_cases i
    simp only [List.length_cons]
    cases h0 : x 0 <;> cases hlen : rest.length % 2 with
    | zero => simp [Nat.add_mod, hlen]
    | succ k =>
      have hk : k = 0 := by omega
      subst hk
      simp [Nat.add_mod, hlen]

private lemma oneQubitNot_prob_eq (x : Fin 1 → Bool)
    (C : { C : Circuit 1 // C.IsOver notGateSet }) (M : SubsetMeas 1) (y : List Bool) :
    M.outcomePMF (PureState.evolve C.1.matrix (PureState.ofKet x)) y =
      ({y} : Set (List Bool)).indicator 1
        (List.replicate M.numQubits (xor (x 0) (C.1.length % 2 == 1))) := by
  rw [PureState.evolve_ofKet, SubsetMeas.outcomePMF_apply]
  have hev : unitaryEquiv C.1.matrix (ket x) =
      ket (fun _ => xor (x 0) (C.1.length % 2 == 1)) :=
    circuit_not_parity C.1 C.2 x
  have hstate : PureState.ofUnit (unitaryEquiv C.1.matrix (ket x))
      (by rw [(unitaryEquiv C.1.matrix).norm_map, norm_ket]) =
      PureState.ofKet (fun _ => xor (x 0) (C.1.length % 2 == 1)) := by
    rw [PureState.ofKet_eq_ofUnit]
    exact PureState.ofUnit_congr hev
  rw [hstate, SubsetMeas.outcomeProb_ofKet]
  have hcomp : List.ofFn ((fun _ : Fin 1 => xor (x 0) (C.1.length % 2 == 1)) ∘ M.wires) =
      List.replicate M.numQubits (xor (x 0) (C.1.length % 2 == 1)) := by
    simp [Function.comp_def]
  rw [hcomp]
  split_ifs with h
  · simp [h]
  · simp [h]

private noncomputable def oneQubitNotBasicNCOM :
    @OntologicalModel (quantumCircuitTheory 1 notGateSet) Bool ⊤ :=
  let _ : MeasurableSpace Bool := ⊤
  let _ : MeasurableSpace (List Bool) := ⊤
  { prep := fun x => Measure.dirac (x 0)
    isProb_prep := fun _ => inferInstance
    trans := fun C =>
      Kernel.deterministic (fun b : Bool => xor b (C.1.length % 2 == 1)) (measurable_of_finite _)
    isMarkov_trans := fun _ => inferInstance
    comp_trans := fun C₂ C₁ => by
      ext b s hs
      rw [Kernel.comp_apply' _ _ _ hs]
      simp only [Kernel.deterministic_apply, quantumCircuitTheory_compTrans_val, List.length_append]
      rw [lintegral_dirac' _ (measurable_of_finite _)]
      congr 1
      rcases Nat.mod_two_eq_zero_or_one C₁.1.length with h1 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one C₂.1.length with h2 | h2 <;>
        cases b <;> simp [Nat.add_mod, h1, h2]
    meas := fun M =>
      @Kernel.deterministic Bool (List Bool) ⊤ ⊤
        (fun b : Bool => List.replicate M.numQubits b) (fun _ _ => trivial)
    isMarkov_meas := fun _ => ⟨fun _ => by
      change @IsProbabilityMeasure (List Bool) ⊤ (Measure.dirac _)
      infer_instance⟩
    reproduces := fun (x : Fin 1 → Bool) (C : { C : Circuit 1 // C.IsOver notGateSet })
        (M : SubsetMeas 1) (y : List Bool) => by
      let fT : Bool → Bool := fun b => xor b (C.1.length % 2 == 1)
      let fM : Bool → List Bool := fun b => List.replicate M.numQubits b
      have hfT : @Measurable Bool Bool ⊤ ⊤ fT := fun _ _ => trivial
      have hfM : @Measurable Bool (List Bool) ⊤ ⊤ fM := fun _ _ => trivial
      let kT : @Kernel Bool Bool ⊤ ⊤ := @Kernel.deterministic Bool Bool ⊤ ⊤ fT hfT
      let kM : @Kernel Bool (List Bool) ⊤ ⊤ := @Kernel.deterministic Bool (List Bool) ⊤ ⊤ fM hfM
      have hmeas : @MeasurableSet (List Bool) ⊤ {y} := trivial
      have hdirM : ∀ b : Bool, kM b {y} = ({y} : Set (List Bool)).indicator 1 (fM b) := fun b => by
        rw [show kM b = @Measure.dirac (List Bool) ⊤ (fM b) from
          @Kernel.deterministic_apply Bool (List Bool) ⊤ ⊤ fM hfM b,
          @Measure.dirac_apply' (List Bool) ⊤ _ _ hmeas]
      have hdirT : kT (x 0) = @Measure.dirac Bool ⊤ (fT (x 0)) :=
        @Kernel.deterministic_apply Bool Bool ⊤ ⊤ fT hfT (x 0)
      have hlhs : @Measure.bind Bool (List Bool) ⊤ ⊤
          (@Measure.bind Bool Bool ⊤ ⊤ (@Measure.dirac Bool ⊤ (x 0)) kT) kM {y} =
          ({y} : Set (List Bool)).indicator 1 (fM (fT (x 0))) := by
        rw [@Measure.bind_apply Bool (List Bool) ⊤ ⊤ _ kM _ hmeas kM.measurable.aemeasurable,
          @Measure.lintegral_bind Bool Bool ⊤ ⊤ _ kT _ kT.measurable.aemeasurable
            (kM.measurable_coe hmeas).aemeasurable,
          @lintegral_dirac' Bool ⊤ _ _ (fun _ _ => trivial), hdirT,
          @lintegral_dirac' Bool ⊤ _ _ (fun _ _ => trivial), hdirM]
      exact hlhs.trans (oneQubitNot_prob_eq x C M y).symm }

private lemma oneQubitNotBasicNCOM_isNCOM :
    @OntologicalModel.IsNCOM (quantumCircuitTheory 1 notGateSet) Bool ⊤ oneQubitNotBasicNCOM := by
  let _ : MeasurableSpace Bool := ⊤
  let _ : MeasurableSpace (List Bool) := ⊤
  refine ⟨?_, ?_, ?_⟩
  · intro x₁ x₂
    constructor
    · intro h
      let idC : { C : Circuit 1 // C.IsOver notGateSet } :=
        ⟨[], fun _ h => False.elim (List.not_mem_nil h)⟩
      have h0 := h idC (SubsetMeas.full 1) [x₁ 0]
      have h1 := oneQubitNot_prob_eq x₁ idC (SubsetMeas.full 1) [x₁ 0]
      have h2 := oneQubitNot_prob_eq x₂ idC (SubsetMeas.full 1) [x₁ 0]
      have heq := h1.symm.trans (h0.trans h2)
      simp only [idC, List.length_nil, Nat.zero_mod, Nat.reduceBEq, Bool.xor_false,
        SubsetMeas.numQubits_full, List.replicate_one,
        Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply] at heq
      by_cases hbx : x₁ 0 = x₂ 0
      · simp [oneQubitNotBasicNCOM, hbx]
      · exfalso
        have hne : ([x₂ 0] : List Bool) ∉ ({[x₁ 0]} : Set (List Bool)) := by
          simp [Ne.symm hbx]
        rw [Set.indicator_of_notMem hne] at heq
        exact one_ne_zero heq
    · intro h t m y
      rw [← oneQubitNotBasicNCOM.reproduces x₁ t m y, ← oneQubitNotBasicNCOM.reproduces x₂ t m y,
        h]
  · intro C₁ C₂
    constructor
    · intro h
      have h0 := h (fun _ => false) (quantumCircuitTheory 1 notGateSet).idTrans
        (quantumCircuitTheory 1 notGateSet).idTrans (SubsetMeas.full 1)
        [C₁.1.length % 2 == 1]
      rw [(quantumCircuitTheory 1 notGateSet).id_comp,
        (quantumCircuitTheory 1 notGateSet).comp_id,
        (quantumCircuitTheory 1 notGateSet).id_comp,
        (quantumCircuitTheory 1 notGateSet).comp_id] at h0
      have h1 := oneQubitNot_prob_eq (fun _ => false) C₁ (SubsetMeas.full 1)
        [C₁.1.length % 2 == 1]
      have h2 := oneQubitNot_prob_eq (fun _ => false) C₂ (SubsetMeas.full 1)
        [C₁.1.length % 2 == 1]
      have heq := h1.symm.trans (h0.trans h2)
      simp only [Bool.false_xor, SubsetMeas.numQubits_full, List.replicate_one,
        Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply] at heq
      have hpar : (C₁.1.length % 2 == 1) = (C₂.1.length % 2 == 1) := by
        by_contra hne
        have hne' : ([C₂.1.length % 2 == 1] : List Bool) ∉
            ({[C₁.1.length % 2 == 1]} : Set (List Bool)) := by
          simp [Ne.symm hne]
        rw [Set.indicator_of_notMem hne'] at heq
        exact one_ne_zero heq
      ext b s _
      simp [oneQubitNotBasicNCOM, hpar]
    · intro h p tPre tPost m y
      rw [← oneQubitNotBasicNCOM.reproduces p _ m y, ← oneQubitNotBasicNCOM.reproduces p _ m y,
        oneQubitNotBasicNCOM.comp_trans, oneQubitNotBasicNCOM.comp_trans,
        oneQubitNotBasicNCOM.comp_trans, oneQubitNotBasicNCOM.comp_trans, h]
  · intro M₁ M₂
    constructor
    · intro h
      let idC : { C : Circuit 1 // C.IsOver notGateSet } :=
        ⟨[], fun _ h => False.elim (List.not_mem_nil h)⟩
      have h0 := h (fun _ => false) idC (List.replicate M₁.numQubits false)
      have h1 := oneQubitNot_prob_eq (fun _ => false) idC M₁ (List.replicate M₁.numQubits false)
      have h2 := oneQubitNot_prob_eq (fun _ => false) idC M₂ (List.replicate M₁.numQubits false)
      have heq := h1.symm.trans (h0.trans h2)
      simp only [idC, List.length_nil, Nat.zero_mod, Nat.reduceBEq, Bool.xor_false,
        Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply] at heq
      have hnum : M₁.numQubits = M₂.numQubits := by
        by_contra hne
        have hlist : List.replicate M₂.numQubits false ∉
            ({List.replicate M₁.numQubits false} : Set (List Bool)) := by
          intro hmem
          have hlen := congrArg List.length (Set.mem_singleton_iff.mp hmem)
          simp only [List.length_replicate] at hlen
          exact hne hlen.symm
        rw [Set.indicator_of_notMem hlist] at heq
        exact one_ne_zero heq
      ext b
      simp [oneQubitNotBasicNCOM, hnum]
    · intro h p t y
      rw [← oneQubitNotBasicNCOM.reproduces p t M₁ y, ← oneQubitNotBasicNCOM.reproduces p t M₂ y,
        h]

/-- **Refutation of the literal Lemma without unitality** (`main.tex:330-331`): the 1-qubit
quantum circuit over `{NOT}` admits a finite 4-state NCOM (`Λ = Bool × Bool`) satisfying Eq. (2),
functorial composition, and all three broad noncontextuality axioms in which the invertible
`NOT` gate is NOT represented by a deterministic transformation. -/
theorem not_literal_lemma_deterministic_gates :
    ∃ (Λ : Type) (_ : MeasurableSpace Λ) (_ : MeasurableSingletonClass Λ)
      (M : OntologicalModel (quantumCircuitTheory 1 notGateSet) Λ),
      M.IsNCOM ∧
      let notCirc : (quantumCircuitTheory 1 notGateSet).Trans :=
        ⟨[singleNotGate], fun g hg => by
          rw [List.mem_singleton.mp hg]
          exact Set.mem_singleton _⟩
      (quantumCircuitTheory 1 notGateSet).IsOpInvertible notCirc ∧
      ¬ OntologicalModel.IsDeterministicKernel (M.trans notCirc) := by
  have hsing : @MeasurableSingletonClass (Bool × Bool) (@Prod.instMeasurableSpace Bool Bool ⊤ ⊤) :=
    ⟨fun ⟨a, b⟩ => by
      have heq : ({(a, b)} : Set (Bool × Bool)) = {a} ×ˢ {b} := by
        ext ⟨x, y⟩; simp
      rw [heq]
      have ha : @MeasurableSet Bool ⊤ {a} := trivial
      have hb : @MeasurableSet Bool ⊤ {b} := trivial
      exact ha.prod hb⟩
  refine ⟨Bool × Bool, @Prod.instMeasurableSpace Bool Bool ⊤ ⊤, hsing,
    @OntologicalModel.double _ Bool ⊤ oneQubitNotBasicNCOM,
    @OntologicalModel.double_isNCOM _ Bool ⊤ oneQubitNotBasicNCOM oneQubitNotBasicNCOM_isNCOM, ?_,
    @OntologicalModel.double_not_deterministic _ Bool ⊤ inferInstance oneQubitNotBasicNCOM _⟩
  let notCirc : (quantumCircuitTheory 1 notGateSet).Trans :=
    ⟨[singleNotGate], fun g hg => by
      rw [List.mem_singleton.mp hg]
      exact Set.mem_singleton _⟩
  have hnot_sq : Gate.not * Gate.not = 1 := by
    let f : (Fin 1 → Bool) → (Fin 1 → Bool) := fun z _ => !z 0
    have hf : Function.Involutive f := fun z => by funext i; fin_cases i; simp [f]
    have hperm : hf.toPerm f = (hf.toPerm f)⁻¹ := by
      ext z; rfl
    apply Subtype.ext
    change (hf.toPerm f)⁻¹.permMatrix ℂ * (hf.toPerm f)⁻¹.permMatrix ℂ = 1
    rw [← Matrix.permMatrix_mul]
    have h1 : (hf.toPerm f)⁻¹ * (hf.toPerm f)⁻¹ = 1 := by
      ext z i
      fin_cases i
      simp [Function.Involutive.toPerm, f]
    rw [h1, Matrix.permMatrix_one]
  have hsq : notCirc.1.matrix * notCirc.1.matrix = 1 := by
    simp only [notCirc, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix,
      singleNotGate, ← map_mul, hnot_sq, map_one]
  refine ⟨notCirc, ?_, ?_⟩ <;>
  · intro x Cpre Cpost M y
    change M.outcomePMF (PureState.evolve (Cpre.1 ++ (notCirc.1 ++ notCirc.1) ++ Cpost.1).matrix
      (PureState.ofKet x)) y =
      M.outcomePMF (PureState.evolve (Cpre.1 ++ [] ++ Cpost.1).matrix (PureState.ofKet x)) y
    simp only [Circuit.matrix_append, Circuit.matrix_nil, mul_assoc]
    rw [← mul_assoc notCirc.1.matrix notCirc.1.matrix, hsq, one_mul]

/-- Direct negation of the literal universal Lemma (`main.tex:330-331`): it is false that every
operationally invertible gate in every NCOM (even on a finite `[MeasurableSingletonClass Λ]` space)
must be represented by a deterministic Markov kernel. -/
theorem not_forall_ncom_opInvertible_deterministic :
    ¬ ∀ (O : OperationalCircuitTheory) (Λ : Type) [MeasurableSpace Λ] [MeasurableSingletonClass Λ]
      (M : OntologicalModel O Λ), M.IsNCOM →
        ∀ t : O.Trans, O.IsOpInvertible t →
          OntologicalModel.IsDeterministicKernel (M.trans t) := by
  intro hall
  obtain ⟨Λ, hms, hsing, M, hNCOM, hinv, hndet⟩ := not_literal_lemma_deterministic_gates
  exact hndet (@hall (quantumCircuitTheory 1 notGateSet) Λ hms hsing M hNCOM _ hinv)

/-! ### Refutation of the line-339 restrictively-invertible extension claim (`main.tex:339`) -/

/-- Distribution `μ₀ = (1/2, 1/2, 0)` on `Fin 3`. -/
noncomputable def counterexampleMu0 : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]

/-- Distribution `μ₁ = (1/3, 1/3, 1/3)` on `Fin 3`. -/
noncomputable def counterexampleMu1 : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]

/-- Column-stochastic matrix mapping `μ₀` to `μ₁`. -/
noncomputable def counterexampleA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 2 / 3
    | 1, 0 => 1 / 3
    | 2, 0 => 0
    | 0, 1 => 0
    | 1, 1 => 1 / 3
    | 2, 1 => 2 / 3
    | 0, 2 => 0
    | 1, 2 => 0
    | 2, 2 => 1

/-- Column-stochastic matrix mapping `μ₁` back to `μ₀`. -/
noncomputable def counterexampleB : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 1
    | 1, 0 => 0
    | 2, 0 => 0
    | 0, 1 => 1 / 2
    | 1, 1 => 1 / 2
    | 2, 1 => 0
    | 0, 2 => 0
    | 1, 2 => 1
    | 2, 2 => 0

/-- **Refutation of the restrictively-invertible extension claim** (`main.tex:339`):
there exist column-stochastic matrices `A, B` on `Fin 3` with `A *ᵥ μ₀ = μ₁` and `B *ᵥ μ₁ = μ₀`
(so `A` is restrictively invertible on `{μ₀, μ₁}` with inverse `B`), yet NO globally invertible
column-stochastic matrix on `Fin 3` maps `μ₀` to `μ₁`. -/
theorem not_restrictively_invertible_extension :
    counterexampleA ∈ Matrix.colStochastic ℝ (Fin 3) ∧
    counterexampleB ∈ Matrix.colStochastic ℝ (Fin 3) ∧
    counterexampleA *ᵥ counterexampleMu0 = counterexampleMu1 ∧
    counterexampleB *ᵥ counterexampleMu1 = counterexampleMu0 ∧
    ¬ ∃ S ∈ Matrix.colStochastic ℝ (Fin 3),
        (∃ T ∈ Matrix.colStochastic ℝ (Fin 3), T * S = 1 ∧ S * T = 1) ∧
        S *ᵥ counterexampleMu0 = counterexampleMu1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mem_colStochastic_iff_sum]
    refine ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num [counterexampleA],
      fun j => by fin_cases j <;> norm_num [Fin.sum_univ_three, counterexampleA]⟩
  · rw [Matrix.mem_colStochastic_iff_sum]
    refine ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num [counterexampleB],
      fun j => by fin_cases j <;> norm_num [Fin.sum_univ_three, counterexampleB]⟩
  · ext i
    fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, counterexampleA,
        counterexampleMu0, counterexampleMu1]
  · ext i
    fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, counterexampleB,
        counterexampleMu0, counterexampleMu1]
  · rintro ⟨S, hS, ⟨T, hT, hTS, _⟩, hSmu⟩
    obtain ⟨σ, rfl⟩ := invertible_colStochastic_isPermMatrix hS hT hTS
    have h0 := congrFun hSmu 0
    rw [Matrix.permMatrix_mulVec, Function.comp_apply] at h0
    generalize hk : σ 0 = k at h0
    fin_cases k <;> simp [counterexampleMu0, counterexampleMu1] at h0

/-- Direct negation of the line-339 universal extension claim (`main.tex:339`): it is false that
every column-stochastic matrix invertibly mapping a pair of distributions `{μ₀, μ₁}` extends to a
globally invertible column-stochastic matrix agreeing on `μ₀`. -/
theorem not_forall_restrictively_invertible_extension :
    ¬ ∀ (A B : Matrix (Fin 3) (Fin 3) ℝ) (μ₀ μ₁ : Fin 3 → ℝ),
      (∀ i, 0 ≤ μ₀ i) → (∑ i, μ₀ i = 1) →
      (∀ i, 0 ≤ μ₁ i) → (∑ i, μ₁ i = 1) →
      A ∈ Matrix.colStochastic ℝ (Fin 3) → B ∈ Matrix.colStochastic ℝ (Fin 3) →
      A *ᵥ μ₀ = μ₁ → B *ᵥ μ₁ = μ₀ →
      ∃ S ∈ Matrix.colStochastic ℝ (Fin 3),
        (∃ T ∈ Matrix.colStochastic ℝ (Fin 3), T * S = 1 ∧ S * T = 1) ∧ S *ᵥ μ₀ = μ₁ := by
  intro hall
  obtain ⟨hA, hB, hAB, hBA, hno⟩ := not_restrictively_invertible_extension
  have hμ₀_nonneg : ∀ i, 0 ≤ counterexampleMu0 i := fun i => by
    fin_cases i <;> norm_num [counterexampleMu0]
  have hμ₀_sum : ∑ i, counterexampleMu0 i = 1 := by
    norm_num [Fin.sum_univ_three, counterexampleMu0]
  have hμ₁_nonneg : ∀ i, 0 ≤ counterexampleMu1 i := fun i => by
    fin_cases i <;> norm_num [counterexampleMu1]
  have hμ₁_sum : ∑ i, counterexampleMu1 i = 1 := by
    norm_num [Fin.sum_univ_three, counterexampleMu1]
  exact hno (hall counterexampleA counterexampleB counterexampleMu0 counterexampleMu1
    hμ₀_nonneg hμ₀_sum hμ₁_nonneg hμ₁_sum hA hB hAB hBA)

end Papers.arxiv_2112_00024
