module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allen G. Hart, Kevin R. Olding, A. M. G.
   Cox, Olga Isupova, J. H. P. Dawes, "Using Echo State Networks to Approximate Value Functions
   for Control", arXiv:2102.06258 (v2), https://arxiv.org/abs/2102.06258. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2102_06258.Defs
public import Papers.arxiv_2102_06258.MarketMaking
public import Papers.arxiv_2102_06258.RandomESNApprox

import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Benchmark Processes and Compiling Counterexamples for Source Discrepancies

This module constructs genuine intended-domain benchmark input processes on `SeqSpace 1` and
compiling Lean counterexamples for all five mathematical discrepancies documented in
`Papers/arxiv_2102_06258/README.md` (`## Formalization Notes`) for `arXiv:2102.06258v2`. Joint
intended-domain non-vacuity witnesses inhabiting the main theorems live in
`Papers/arxiv_2102_06258/NonVacuity.lean`.

## Main declarations

### Part 1: Intended-domain benchmark processes
- `rademacherVec`, `rademacherOneMeasure`, `rademacherSeqMeasure`: two-sided i.i.d. Rademacher
  process on `SeqSpace 1`, proved compactly supported, admissible, stationary, ergodic, and i.i.d.,
  with explicit coordinate moments and past-future independence.
- `altSeqPos`, `altSeqNeg`, `alternatingSeqMeasure`: non-trivial deterministic two-cycle
  stationary ergodic compactly supported process on `SeqSpace 1`.

### Part 2: Compiling counterexamples for `arXiv:2102.06258v2` discrepancies
- `counterexample_td_bellman_identity_fails` and `counterexample_offline_q_learning_td_bias`:
  sample temporal-difference bias on `rademacherSeqMeasure` (`main.tex:696-798`, Theorem 3.6 and
  the identity at `main.tex:771`), giving a uniform positive lower bound on the true Bellman
  residual independent of `N`, `T₀`, and random weights `(a, ζ)`.
- `counterexample_delayed_indexing_approx`: uniform lower bound `≥ 1` showing that delayed
  indexing `x_{k+1} = F(x_k, z_k)` (`main.tex:351,478-489`) cannot approximate `R(z) = z_0`.
- `counterexample_clt_all_borel_sets`: disproof of convergence in probability over all Borel sets
  in the literal wording of Theorem 3.5 (`main.tex:608-618`) on `rademacherSeqMeasure`.
- `counterexample_mmContRate_source_formula`: failure of the continuous-time HJB equation for the
  literal formula of `h` missing the factor `α` inside the discriminant (`main.tex:1159`).
- `counterexample_mmDiscControl_source_formula`: strict suboptimality of the literal discrete-time
  control `π* = -p y` compared to `π* = -k₁ y` (`main.tex:1182-1183`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Matrix

namespace Papers.arxiv_2102_06258

public section

/-! ### Part 1: Genuine Intended-Domain Benchmark Processes -/

/-- The `±1` Rademacher vector in `ℝ¹` indexed by `b : Bool`. -/
def rademacherVec (b : Bool) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ if b then (1 : ℝ) else -1)

/-- Definitional equation for `rademacherVec`. -/
theorem rademacherVec_def :
    rademacherVec = fun b ↦ WithLp.toLp 2 (fun _ ↦ if b then (1 : ℝ) else -1) := by rfl

/-- Coordinate evaluation of `rademacherVec`. -/
@[simp]
lemma rademacherVec_apply (b : Bool) (i : Fin 1) :
    rademacherVec b i = if b then (1 : ℝ) else -1 := by rfl

/-- Every Rademacher vector in `ℝ¹` has Euclidean norm `1`. -/
lemma norm_rademacherVec (b : Bool) : ‖rademacherVec b‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; cases b <;> simp

/-- Symmetric Rademacher distribution on `ℝ¹`, assigning mass `1/2` to `+1` and `-1`. -/
noncomputable def rademacherOneMeasure : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac (rademacherVec true) + Measure.dirac (rademacherVec false))

/-- Definitional equation for `rademacherOneMeasure`. -/
theorem rademacherOneMeasure_def :
    rademacherOneMeasure =
      (2⁻¹ : ℝ≥0∞) •
        (Measure.dirac (rademacherVec true) + Measure.dirac (rademacherVec false)) := by rfl

/-- `rademacherOneMeasure` is a probability measure on `ℝ¹`. -/
theorem isProbabilityMeasure_rademacherOneMeasure :
    IsProbabilityMeasure rademacherOneMeasure := by
  constructor
  rw [rademacherOneMeasure_def, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

private lemma integral_rademacherOneMeasure (f : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ∫ x, f x ∂rademacherOneMeasure = (f (rademacherVec true) + f (rademacherVec false)) / 2 := by
  rw [rademacherOneMeasure_def, integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private lemma ae_mem_pair_rademacherOneMeasure :
    ∀ᵐ x ∂rademacherOneMeasure, x ∈ ({rademacherVec true, rademacherVec false} :
      Set (EuclideanSpace ℝ (Fin 1))) := by
  have hmeas : MeasurableSet
      {x : EuclideanSpace ℝ (Fin 1) | ¬ x ∈ ({rademacherVec true, rademacherVec false} :
        Set (EuclideanSpace ℝ (Fin 1)))} := (Set.Finite.measurableSet (by simp)).compl
  rw [ae_iff, rademacherOneMeasure_def, smul_apply, add_apply, smul_eq_mul,
    Measure.dirac_apply' _ hmeas, Measure.dirac_apply' _ hmeas]
  simp

/-- Two-sided i.i.d. Rademacher process on `SeqSpace 1 = (ℝ¹)^ℤ`. -/
noncomputable def rademacherSeqMeasure : Measure (SeqSpace 1) :=
  Measure.infinitePi (fun _ : ℤ ↦ rademacherOneMeasure)

/-- Definitional equation for `rademacherSeqMeasure`. -/
theorem rademacherSeqMeasure_def :
    rademacherSeqMeasure = Measure.infinitePi (fun _ : ℤ ↦ rademacherOneMeasure) := by rfl

/-- `rademacherSeqMeasure` is a probability measure on `SeqSpace 1`. -/
theorem isProbabilityMeasure_rademacherSeqMeasure : IsProbabilityMeasure rademacherSeqMeasure := by
  have : IsProbabilityMeasure rademacherOneMeasure := isProbabilityMeasure_rademacherOneMeasure
  rw [rademacherSeqMeasure_def]
  infer_instance

/-- Every coordinate of `rademacherSeqMeasure` lies almost surely in the compact two-point set
`{rademacherVec true, rademacherVec false}`. -/
theorem supportedInSet_rademacherSeqMeasure :
    SupportedInSet rademacherSeqMeasure {rademacherVec true, rademacherVec false} := by
  have : IsProbabilityMeasure rademacherOneMeasure := isProbabilityMeasure_rademacherOneMeasure
  rw [supportedInSet_iff]
  intro k
  have hmap : rademacherSeqMeasure.map (fun z : SeqSpace 1 ↦ z k) = rademacherOneMeasure := by
    rw [rademacherSeqMeasure_def]
    exact Measure.infinitePi_map_eval (fun _ : ℤ ↦ rademacherOneMeasure) k
  have hmeas : MeasurableSet
      ({rademacherVec true, rademacherVec false} : Set (EuclideanSpace ℝ (Fin 1))) :=
    Set.Finite.measurableSet (by simp)
  exact (ae_map_iff (measurable_pi_apply k).aemeasurable hmeas).mp
    (by rw [hmap]; exact ae_mem_pair_rademacherOneMeasure)

/-- The two-sided i.i.d. Rademacher process is admissible. -/
theorem isAdmissibleProcess_rademacherSeqMeasure : IsAdmissibleProcess rademacherSeqMeasure :=
  isAdmissibleProcess_of_supportedIn_isCompact (Set.Finite.isCompact (by simp))
    supportedInSet_rademacherSeqMeasure

/-- The two-sided i.i.d. Rademacher process is stationary under `timeShift 1`. -/
theorem isStationaryProcess_rademacherSeqMeasure : IsStationaryProcess rademacherSeqMeasure := by
  have : IsProbabilityMeasure rademacherOneMeasure := isProbabilityMeasure_rademacherOneMeasure
  rw [isStationaryProcess_iff]
  refine ⟨(timeShift 1).continuous.measurable, ?_⟩
  have hshift : (⇑(timeShift 1) : SeqSpace 1 → SeqSpace 1) = fun z k ↦ z (k + 1) := by
    ext z k i; simp
  rw [hshift, rademacherSeqMeasure_def]
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ ↦ rademacherOneMeasure)
    (add_left_injective (1 : ℤ))

private lemma biUnion_range_mem_measurableCylinders {α : ℤ → Type*} [∀ i, MeasurableSpace (α i)]
    (N : ℕ) (C : ℕ → Set (∀ i, α i)) (hC : ∀ n < N, C n ∈ measurableCylinders α) :
    (⋃ n ∈ Finset.range N, C n) ∈ measurableCylinders α := by
  induction N with
  | zero => simpa using empty_mem_measurableCylinders α
  | succ N ih =>
    rw [Finset.range_add_one]
    have hEq : (⋃ n ∈ insert N (Finset.range N), C n) = C N ∪ ⋃ n ∈ Finset.range N, C n := by
      ext x; simp
    rw [hEq]
    exact union_mem_measurableCylinders (hC N (Nat.lt_succ_self N))
      (ih fun n hn ↦ hC n (Nat.lt_succ_of_lt hn))

private lemma exists_cylinder_symmDiff_lt {μ : Measure (SeqSpace 1)} [IsFiniteMeasure μ]
    {s : Set (SeqSpace 1)} (hs : MeasurableSet s) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ∈ measurableCylinders (fun _ : ℤ ↦ EuclideanSpace ℝ (Fin 1)),
      μ.real (symmDiff s C) < ε := by
  let m' : MeasurableSpace (SeqSpace 1) :=
    { MeasurableSet' := fun t ↦ MeasurableSet t ∧
        ∀ δ : ℝ, 0 < δ → ∃ C ∈ measurableCylinders (fun _ : ℤ ↦ EuclideanSpace ℝ (Fin 1)),
          μ.real (symmDiff t C) < δ
      measurableSet_empty := ⟨MeasurableSet.empty, fun δ hδ ↦
        ⟨∅, empty_mem_measurableCylinders _, by simpa using hδ⟩⟩
      measurableSet_compl := fun t ⟨ht, happrox⟩ ↦ ⟨ht.compl, fun δ hδ ↦ by
        obtain ⟨C, hC, hlt⟩ := happrox δ hδ
        refine ⟨Cᶜ, compl_mem_measurableCylinders hC, ?_⟩
        have hsd : symmDiff tᶜ Cᶜ = symmDiff t C := by
          ext x; simp only [Set.mem_symmDiff, Set.mem_compl_iff]; tauto
        rwa [hsd]⟩
      measurableSet_iUnion := fun f hf ↦ ⟨MeasurableSet.iUnion fun n ↦ (hf n).1, fun δ hδ ↦ by
        classical
        let U : Set (SeqSpace 1) := ⋃ n, f n
        let UN : ℕ → Set (SeqSpace 1) := fun N ↦ ⋃ n ∈ Finset.range N, f n
        have hmono : Monotone UN := fun a b hab ↦
          Set.biUnion_subset_biUnion_left (Finset.range_mono hab)
        have hUnion : (⋃ N, UN N) = U := by
          ext x; simp only [Set.mem_iUnion, Finset.mem_range, UN, U]
          exact ⟨fun ⟨_, n, _, hx⟩ ↦ ⟨n, hx⟩, fun ⟨n, hx⟩ ↦ ⟨n + 1, n, Nat.lt_succ_self n, hx⟩⟩
        have htend : Tendsto (fun N ↦ μ.real (UN N)) atTop (𝓝 (μ.real U)) :=
          (ENNReal.tendsto_toReal (measure_ne_top μ U)).comp
            (by rw [← hUnion]; exact tendsto_measure_iUnion_atTop hmono)
        have htend_diff : Tendsto (fun N ↦ μ.real U - μ.real (UN N)) atTop (𝓝 0) := by
          simpa [sub_self] using (tendsto_const_nhds (x := μ.real U)).sub htend
        obtain ⟨N, hN⟩ :=
          (htend_diff.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 2))).exists
        have hsub : UN N ⊆ U := fun x hx ↦ by
          simp only [Set.mem_iUnion, Finset.mem_range, UN, U] at hx ⊢
          obtain ⟨n, _, hxn⟩ := hx; exact ⟨n, hxn⟩
        have htail : μ.real (U \ UN N) < δ / 2 := by
          rw [measureReal_sdiff hsub (Finset.measurableSet_biUnion _ fun n _ ↦ (hf n).1)
            (measure_ne_top μ U)]
          exact hN
        choose C hC_mem hC_lt using fun n ↦ (hf n).2 (δ / (2 * ((N : ℝ) + 1))) (by positivity)
        refine ⟨⋃ n ∈ Finset.range N, C n,
          biUnion_range_mem_measurableCylinders N C fun n _ ↦ hC_mem n, ?_⟩
        have hinc : symmDiff U (⋃ n ∈ Finset.range N, C n) ⊆
            (U \ UN N) ∪ ⋃ n ∈ Finset.range N, symmDiff (f n) (C n) := by
          intro x hx
          rcases hx with ⟨hxU, hxC⟩ | ⟨hxC, hxU⟩
          · by_cases hxUN : x ∈ UN N
            · right; simp only [Set.mem_iUnion, Finset.mem_range, UN] at hxUN ⊢
              obtain ⟨n, hn, hxn⟩ := hxUN
              exact ⟨n, hn, Or.inl ⟨hxn, fun hxc ↦
                hxC (Set.mem_biUnion (Finset.mem_range.mpr hn) hxc)⟩⟩
            · exact Or.inl ⟨hxU, hxUN⟩
          · right; simp only [Set.mem_iUnion, Finset.mem_range] at hxC ⊢
            obtain ⟨n, hn, hxc⟩ := hxC
            exact ⟨n, hn, Or.inr ⟨hxc, fun hxf ↦ hxU (Set.mem_iUnion.mpr ⟨n, hxf⟩)⟩⟩
        have h1 : μ.real (symmDiff U (⋃ n ∈ Finset.range N, C n)) ≤
            μ.real (U \ UN N) + μ.real (⋃ n ∈ Finset.range N, symmDiff (f n) (C n)) :=
          (measureReal_mono hinc).trans (measureReal_union_le _ _)
        have h2 : μ.real (⋃ n ∈ Finset.range N, symmDiff (f n) (C n)) ≤
            ∑ n ∈ Finset.range N, μ.real (symmDiff (f n) (C n)) :=
          measureReal_biUnion_finset_le _ _
        have hsum : ∑ n ∈ Finset.range N, μ.real (symmDiff (f n) (C n)) ≤
            (N : ℝ) * (δ / (2 * ((N : ℝ) + 1))) := by
          calc ∑ n ∈ Finset.range N, μ.real (symmDiff (f n) (C n))
              ≤ ∑ _n ∈ Finset.range N, (δ / (2 * ((N : ℝ) + 1))) :=
                Finset.sum_le_sum fun n _ ↦ (hC_lt n).le
            _ = (N : ℝ) * (δ / (2 * ((N : ℝ) + 1))) := by
                simp [Finset.sum_const, nsmul_eq_mul]
        have hfrac : (N : ℝ) * (δ / (2 * ((N : ℝ) + 1))) < δ / 2 := by
          have hpos : (0 : ℝ) < 2 * ((N : ℝ) + 1) := by positivity
          rw [← mul_div_assoc, div_lt_div_iff₀ hpos zero_lt_two]; nlinarith
        linarith⟩ }
  have hle : (MeasurableSpace.pi : MeasurableSpace (SeqSpace 1)) ≤ m' := by
    rw [← generateFrom_measurableCylinders]
    exact MeasurableSpace.generateFrom_le fun C hC ↦
      ⟨MeasurableSet.of_mem_measurableCylinders hC, fun δ hδ ↦ ⟨C, hC, by simpa using hδ⟩⟩
  exact (hle s hs).2 ε hε

private lemma abs_measureReal_sub_le_symmDiff {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (A B : Set α) :
    |μ.real A - μ.real B| ≤ μ.real (symmDiff A B) := by
  have hA : μ.real A ≤ μ.real B + μ.real (symmDiff A B) :=
    (measureReal_mono fun x hx ↦ by
      by_cases hB : x ∈ B; · exact Or.inl hB
      · exact Or.inr (Or.inl ⟨hx, hB⟩)).trans (measureReal_union_le _ _)
  have hB : μ.real B ≤ μ.real A + μ.real (symmDiff A B) :=
    (measureReal_mono fun x hx ↦ by
      by_cases hA' : x ∈ A; · exact Or.inl hA'
      · exact Or.inr (Or.inr ⟨hx, hA'⟩)).trans (measureReal_union_le _ _)
  rw [abs_le]; constructor <;> linarith

/-- The two-sided i.i.d. Rademacher process is ergodic under `timeShift 1`. -/
theorem isErgodicProcess_rademacherSeqMeasure : IsErgodicProcess rademacherSeqMeasure := by
  have hprob1 : IsProbabilityMeasure rademacherOneMeasure :=
    isProbabilityMeasure_rademacherOneMeasure
  have hprob : IsProbabilityMeasure rademacherSeqMeasure :=
    isProbabilityMeasure_rademacherSeqMeasure
  have hmp : MeasurePreserving (timeShift 1) rademacherSeqMeasure rademacherSeqMeasure :=
    isStationaryProcess_iff.mp isStationaryProcess_rademacherSeqMeasure
  rw [isErgodicProcess_iff]
  refine Ergodic.of_preimage_eq hmp fun s hs hinv ↦ ?_
  have hiter_inv : ∀ m : ℕ, ((⇑(timeShift 1))^[m]) ⁻¹' s = s := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ, Set.preimage_comp, ih, hinv]
  have hindep : iIndepFun (fun i (z : SeqSpace 1) ↦ z i) rademacherSeqMeasure := by
    rw [rademacherSeqMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id
  have hsq : rademacherSeqMeasure.real s = (rademacherSeqMeasure.real s) ^ 2 := by
    by_contra hne
    set d := |rademacherSeqMeasure.real s - (rademacherSeqMeasure.real s) ^ 2|
    have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨C, hC_cyl, hC_lt⟩ := exists_cylinder_symmDiff_lt (μ := rademacherSeqMeasure) hs
      (by positivity : 0 < d / 4)
    obtain ⟨I, S, hS_meas, rfl⟩ := (mem_measurableCylinders C).mp hC_cyl
    let m : ℕ := 2 * I.sup Int.natAbs + 1
    let C' : Set (SeqSpace 1) := ((⇑(timeShift 1))^[m]) ⁻¹' cylinder I S
    have hdisj : Disjoint (I : Set ℤ) ((fun k : ℤ ↦ k + (m : ℤ)) '' (I : Set ℤ)) := by
      rw [Set.disjoint_left]
      rintro x hxI ⟨y, hyI, hxy⟩
      let M : ℕ := I.sup Int.natAbs
      have hxle : x.natAbs ≤ M := Finset.le_sup (f := Int.natAbs) hxI
      have hyle : y.natAbs ≤ M := Finset.le_sup (f := Int.natAbs) hyI
      have hxb : -(M : ℤ) ≤ x ∧ x ≤ (M : ℤ) := by omega
      have hyb : -(M : ℤ) ≤ y ∧ y ≤ (M : ℤ) := by omega
      dsimp only [m, M] at hxy hxb hyb; omega
    have hind_m := indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le)
      hindep.iIndep hdisj
    have hC_m1 : MeasurableSet[⨆ i ∈ (I : Set ℤ),
        MeasurableSpace.comap (fun z : SeqSpace 1 ↦ z i) inferInstance] (cylinder I S) := by
      have hres : Measurable[⨆ i ∈ (I : Set ℤ),
          MeasurableSpace.comap (fun z : SeqSpace 1 ↦ z i) inferInstance]
          (I.restrict : SeqSpace 1 → ∀ i : I, EuclideanSpace ℝ (Fin 1)) :=
        (@measurable_pi_iff _ _ _ (⨆ i ∈ (I : Set ℤ),
            MeasurableSpace.comap (fun z : SeqSpace 1 ↦ z i) inferInstance) _ _).mpr fun i ↦
          (Measurable.of_comap_le le_rfl).mono (le_iSup₂_of_le (i : ℤ) i.2 le_rfl) le_rfl
      exact hS_meas.preimage hres
    have hC'_m2 : MeasurableSet[⨆ i ∈ ((fun k : ℤ ↦ k + (m : ℤ)) '' (I : Set ℤ)),
        MeasurableSpace.comap (fun z : SeqSpace 1 ↦ z i) inferInstance] C' := by
      have hres : Measurable[⨆ i ∈ ((fun k : ℤ ↦ k + (m : ℤ)) '' (I : Set ℤ)),
          MeasurableSpace.comap (fun z : SeqSpace 1 ↦ z i) inferInstance]
          (fun z : SeqSpace 1 ↦ fun i : I ↦ z ((i : ℤ) + (m : ℤ))) :=
        (@measurable_pi_iff _ _ _ (⨆ i ∈ ((fun k : ℤ ↦ k + (m : ℤ)) '' (I : Set ℤ)),
            MeasurableSpace.comap (fun z : SeqSpace 1 ↦ z i) inferInstance) _ _).mpr fun i ↦
          (Measurable.of_comap_le le_rfl).mono
            (le_iSup₂_of_le ((i : ℤ) + (m : ℤ)) ⟨(i : ℤ), i.2, rfl⟩ le_rfl) le_rfl
      have hEq : C' = (fun z : SeqSpace 1 ↦ fun i : I ↦ z ((i : ℤ) + (m : ℤ))) ⁻¹' S := by
        ext z; simp only [C', Set.mem_preimage, mem_cylinder]
        have hfun : I.restrict (((⇑(timeShift 1))^[m]) z) =
            fun i : I ↦ z ((i : ℤ) + (m : ℤ)) := by
          ext i j; simp [Finset.restrict]
        rw [hfun]
      rw [hEq]; exact hS_meas.preimage hres
    have hinter : rademacherSeqMeasure (cylinder I S ∩ C') =
        rademacherSeqMeasure (cylinder I S) * rademacherSeqMeasure C' :=
      (Indep_iff _ _ _).mp hind_m _ _ hC_m1 hC'_m2
    have hmp_m := hmp.iterate m
    have hC_meas : MeasurableSet (cylinder I S : Set (SeqSpace 1)) :=
      MeasurableSet.of_mem_measurableCylinders hC_cyl
    have hC'_eq : rademacherSeqMeasure C' = rademacherSeqMeasure (cylinder I S) :=
      hmp_m.measure_preimage hC_meas.nullMeasurableSet
    have hsd' : rademacherSeqMeasure.real (symmDiff s C') =
        rademacherSeqMeasure.real (symmDiff s (cylinder I S)) := by
      have hpre : symmDiff s C' = ((⇑(timeShift 1))^[m]) ⁻¹' symmDiff s (cylinder I S) := by
        ext z; simp only [C', Set.mem_symmDiff, Set.mem_preimage]
        have hz : z ∈ s ↔ ((⇑(timeShift 1))^[m]) z ∈ s := by
          conv_lhs => rw [← hiter_inv m]
          rfl
        tauto
      rw [hpre, measureReal_def,
        hmp_m.measure_preimage (hs.symmDiff hC_meas).nullMeasurableSet, ← measureReal_def]
    have hinter_real : rademacherSeqMeasure.real (cylinder I S ∩ C') =
        (rademacherSeqMeasure.real (cylinder I S)) ^ 2 := by
      rw [measureReal_def, hinter, hC'_eq, ENNReal.toReal_mul, ← measureReal_def, sq]
    have hsub_inter : symmDiff s (cylinder I S ∩ C') ⊆
        symmDiff s (cylinder I S) ∪ symmDiff s C' := fun z hz ↦ by
      simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union] at hz ⊢; tauto
    have h1 : |rademacherSeqMeasure.real s - rademacherSeqMeasure.real (cylinder I S)| < d / 4 :=
      (abs_measureReal_sub_le_symmDiff _ _ _).trans_lt hC_lt
    have h2 : |rademacherSeqMeasure.real s - (rademacherSeqMeasure.real (cylinder I S)) ^ 2| <
        d / 2 := by
      rw [← hinter_real]
      have hle :=
        (abs_measureReal_sub_le_symmDiff rademacherSeqMeasure s (cylinder I S ∩ C')).trans
          ((measureReal_mono (μ := rademacherSeqMeasure) hsub_inter).trans
            (measureReal_union_le _ _))
      rw [hsd'] at hle; linarith
    have hs_le : rademacherSeqMeasure.real s ≤ 1 := by simp
    have hC_le : rademacherSeqMeasure.real (cylinder I S) ≤ 1 := by simp
    have h3 : |(rademacherSeqMeasure.real (cylinder I S)) ^ 2 -
        (rademacherSeqMeasure.real s) ^ 2| < d / 2 := by
      have hfac : (rademacherSeqMeasure.real (cylinder I S)) ^ 2 -
            (rademacherSeqMeasure.real s) ^ 2 =
          (rademacherSeqMeasure.real (cylinder I S) - rademacherSeqMeasure.real s) *
            (rademacherSeqMeasure.real (cylinder I S) + rademacherSeqMeasure.real s) := by ring
      rw [hfac, abs_mul, abs_sub_comm]
      have hsum_le : |rademacherSeqMeasure.real (cylinder I S) + rademacherSeqMeasure.real s| ≤
          2 := by
        rw [abs_of_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg)]; linarith
      have hnn :=
        abs_nonneg (rademacherSeqMeasure.real s - rademacherSeqMeasure.real (cylinder I S))
      nlinarith
    have htri : d ≤
        |rademacherSeqMeasure.real s - (rademacherSeqMeasure.real (cylinder I S)) ^ 2| +
        |(rademacherSeqMeasure.real (cylinder I S)) ^ 2 - (rademacherSeqMeasure.real s) ^ 2| :=
      abs_sub_le _ _ _
    linarith
  have h01 : rademacherSeqMeasure.real s = 0 ∨ rademacherSeqMeasure.real s = 1 := by
    rcases mul_eq_zero.mp (by linarith :
      rademacherSeqMeasure.real s * (1 - rademacherSeqMeasure.real s) = 0) with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  rcases h01 with h0 | h1
  · have hmeas0 : rademacherSeqMeasure s = 0 := by
      rw [measureReal_def] at h0
      exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)
    exact eventuallyEmptyOrUniv_iff.mpr (Or.inr (ae_iff.mpr (by simpa using hmeas0)))
  · have hmeas1 : rademacherSeqMeasure s = 1 := by
      rw [measureReal_def] at h1
      exact (ENNReal.toReal_eq_one_iff _).mp h1
    exact eventuallyEmptyOrUniv_iff.mpr (Or.inl ((mem_ae_iff_prob_eq_one hs).mpr hmeas1))

/-- Every continuous map on `SeqSpace 1` is bounded on the compact Rademacher cube and hence lies
in `L²(rademacherSeqMeasure)`. -/
theorem memLp_of_continuous_rademacher {E : Type*} [NormedAddCommGroup E]
    {f : SeqSpace 1 → E} (hf : Continuous f) : MemLp f 2 rademacherSeqMeasure := by
  have hprob : IsProbabilityMeasure rademacherSeqMeasure :=
    isProbabilityMeasure_rademacherSeqMeasure
  let K : Set (SeqSpace 1) :=
    Set.univ.pi fun _ : ℤ ↦ ({rademacherVec true, rademacherVec false} :
      Set (EuclideanSpace ℝ (Fin 1)))
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ Set.Finite.isCompact (by simp)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  have hae : ∀ᵐ z ∂rademacherSeqMeasure, z ∈ K := by
    have hall := ae_all_iff.mpr (supportedInSet_iff.mp supportedInSet_rademacherSeqMeasure)
    filter_upwards [hall] with z hz k _
    exact hz k
  filter_upwards [hae] with z hz
  exact hC z hz

/-- Expectation of `f (z k)` under `rademacherSeqMeasure` for any continuous `f : ℝ¹ → ℝ`. -/
theorem integral_rademacher_comp_eval (k : ℤ) {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf : Continuous f) :
    ∫ z : SeqSpace 1, f (z k) ∂rademacherSeqMeasure =
      (f (rademacherVec true) + f (rademacherVec false)) / 2 := by
  have : IsProbabilityMeasure rademacherOneMeasure := isProbabilityMeasure_rademacherOneMeasure
  have hmap : rademacherSeqMeasure.map (fun z : SeqSpace 1 ↦ z k) = rademacherOneMeasure := by
    rw [rademacherSeqMeasure_def]
    exact Measure.infinitePi_map_eval (fun _ : ℤ ↦ rademacherOneMeasure) k
  calc ∫ z : SeqSpace 1, f (z k) ∂rademacherSeqMeasure
      = ∫ x : EuclideanSpace ℝ (Fin 1), f x
          ∂(rademacherSeqMeasure.map (fun z : SeqSpace 1 ↦ z k)) :=
        (integral_map (φ := fun z : SeqSpace 1 ↦ z k)
          (measurable_pi_apply k).aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ x : EuclideanSpace ℝ (Fin 1), f x ∂rademacherOneMeasure := by rw [hmap]
    _ = (f (rademacherVec true) + f (rademacherVec false)) / 2 := integral_rademacherOneMeasure f

/-- Mean zero of each coordinate `z k 0` under `rademacherSeqMeasure`. -/
theorem integral_rademacher_eval (k : ℤ) :
    ∫ z : SeqSpace 1, z k 0 ∂rademacherSeqMeasure = 0 := by
  have h := integral_rademacher_comp_eval k (f := fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1))
  rw [h]; norm_num [rademacherVec_apply]

/-- Unit second moment of each coordinate `z k 0` under `rademacherSeqMeasure`. -/
theorem integral_rademacher_eval_sq (k : ℤ) :
    ∫ z : SeqSpace 1, (z k 0) ^ 2 ∂rademacherSeqMeasure = 1 := by
  have h := integral_rademacher_comp_eval k (f := fun v : EuclideanSpace ℝ (Fin 1) ↦ (v 0) ^ 2)
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).pow 2)
  rw [h]; norm_num [rademacherVec_apply]

/-- Distinct coordinates `z j 0` and `z k 0` (`j ≠ k`) are uncorrelated under
`rademacherSeqMeasure`. -/
theorem integral_rademacher_eval_mul_ne {j k : ℤ} (hjk : j ≠ k) :
    ∫ z : SeqSpace 1, z j 0 * z k 0 ∂rademacherSeqMeasure = 0 := by
  have : IsProbabilityMeasure rademacherOneMeasure := isProbabilityMeasure_rademacherOneMeasure
  have hmap : rademacherSeqMeasure.map (fun z : SeqSpace 1 ↦ (z j, z k)) =
      rademacherOneMeasure.prod rademacherOneMeasure := by
    rw [rademacherSeqMeasure_def]
    exact Measure.infinitePi_map_eval_prod hjk
  have hf : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      p.1 0 * p.2 0) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp continuous_fst).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp continuous_snd)
  have hpair : Measurable (fun z : SeqSpace 1 ↦ (z j, z k)) :=
    (measurable_pi_apply j).prodMk (measurable_pi_apply k)
  calc ∫ z : SeqSpace 1, z j 0 * z k 0 ∂rademacherSeqMeasure
      = ∫ p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1), p.1 0 * p.2 0
          ∂(rademacherSeqMeasure.map (fun z : SeqSpace 1 ↦ (z j, z k))) :=
        (integral_map (φ := fun z : SeqSpace 1 ↦ (z j, z k)) hpair.aemeasurable
          hf.aestronglyMeasurable).symm
    _ = ∫ p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1), p.1 0 * p.2 0
          ∂(rademacherOneMeasure.prod rademacherOneMeasure) := by rw [hmap]
    _ = (∫ x, x 0 ∂rademacherOneMeasure) * (∫ y, y 0 ∂rademacherOneMeasure) :=
        integral_prod_mul (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
          (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
    _ = 0 := by rw [integral_rademacherOneMeasure]; norm_num [rademacherVec_apply]

/-- The strict-past σ-algebra `σ(z_j : j < 0)` on `SeqSpace 1`. -/
@[instance_reducible]
def strictPastSigmaAlgebra : MeasurableSpace (SeqSpace 1) :=
  ⨆ (j : ℤ) (_ : j < 0), MeasurableSpace.comap (fun z : SeqSpace 1 ↦ z j) inferInstance

/-- Definitional equation for `strictPastSigmaAlgebra`. -/
theorem strictPastSigmaAlgebra_def :
    strictPastSigmaAlgebra =
      ⨆ (j : ℤ) (_ : j < 0), MeasurableSpace.comap (fun z : SeqSpace 1 ↦ z j) inferInstance := by
  rfl

/-- The coordinate projections `z ↦ z k` (`k : ℤ`) are mutually independent under
`rademacherSeqMeasure`. -/
theorem iIndepFun_rademacherSeqMeasure :
    iIndepFun (fun k : ℤ ↦ fun z : SeqSpace 1 ↦ z k) rademacherSeqMeasure := by
  have : IsProbabilityMeasure rademacherOneMeasure := isProbabilityMeasure_rademacherOneMeasure
  rw [rademacherSeqMeasure_def]
  exact iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id

private lemma indep_eval_zero_set {k : ℤ} {S : Set ℤ} (hk : k ∉ S) :
    Indep (MeasurableSpace.comap (fun z : SeqSpace 1 ↦ z k 0) inferInstance)
      (⨆ i ∈ S, MeasurableSpace.comap (fun z : SeqSpace 1 ↦ z i) inferInstance)
      rademacherSeqMeasure := by
  have h1 := indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le)
    iIndepFun_rademacherSeqMeasure.iIndep (Set.disjoint_singleton_left.mpr hk)
  have hleft : MeasurableSpace.comap (fun z : SeqSpace 1 ↦ z k 0) inferInstance ≤
      ⨆ i ∈ ({k} : Set ℤ), MeasurableSpace.comap (fun z : SeqSpace 1 ↦ z i) inferInstance := by
    rw [iSup_singleton]
    have hm : Measurable (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).measurable
    simpa [MeasurableSpace.comap_comp, Function.comp_def] using
      MeasurableSpace.comap_mono hm.comap_le
  exact (Indep_iff _ _ _).mpr fun t1 t2 ht1 ht2 ↦
    (Indep_iff _ _ _).mp h1 t1 t2 (hleft t1 ht1) ht2

/-- Under `rademacherSeqMeasure`, `z 0 0` is independent of the strict past `σ(z_j : j < 0)`. -/
theorem indep_rademacher_eval_zero_past :
    Indep (MeasurableSpace.comap (fun z : SeqSpace 1 ↦ z 0 0) inferInstance)
      strictPastSigmaAlgebra rademacherSeqMeasure :=
  indep_eval_zero_set (k := 0) (S := {j : ℤ | j < 0}) (by simp)

/-- Under `rademacherSeqMeasure`, `z 1 0` is independent of `pastSigmaAlgebra 1`. -/
theorem indep_rademacher_eval_one_past :
    Indep (MeasurableSpace.comap (fun z : SeqSpace 1 ↦ z 1 0) inferInstance)
      (pastSigmaAlgebra 1) rademacherSeqMeasure := by
  rw [pastSigmaAlgebra_def]
  exact indep_eval_zero_set (k := 1) (S := {j : ℤ | j ≤ 0}) (by simp)

/-! #### Deterministic alternating two-cycle process -/

/-- Even-positive alternating sequence `(+1, -1, +1, -1, ...)` in `SeqSpace 1`. -/
def altSeqPos : SeqSpace 1 := fun k ↦ rademacherVec (decide (k % 2 = 0))

/-- Even-negative alternating sequence `(-1, +1, -1, +1, ...)` in `SeqSpace 1`. -/
def altSeqNeg : SeqSpace 1 := fun k ↦ rademacherVec (decide (k % 2 ≠ 0))

/-- Evaluation formula for `altSeqPos`. -/
theorem altSeqPos_apply (k : ℤ) : altSeqPos k = rademacherVec (decide (k % 2 = 0)) := by rfl

/-- Evaluation formula for `altSeqNeg`. -/
theorem altSeqNeg_apply (k : ℤ) : altSeqNeg k = rademacherVec (decide (k % 2 ≠ 0)) := by rfl

/-- Shifting `altSeqPos` forward by one step gives `altSeqNeg`. -/
lemma timeShift_altSeqPos : timeShift 1 altSeqPos = altSeqNeg := by
  ext k i
  simp only [timeShift_apply, altSeqPos, altSeqNeg, rademacherVec_apply]
  by_cases hk : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [hk, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [hk, h1]

/-- Shifting `altSeqNeg` forward by one step gives `altSeqPos`. -/
lemma timeShift_altSeqNeg : timeShift 1 altSeqNeg = altSeqPos := by
  ext k i
  simp only [timeShift_apply, altSeqPos, altSeqNeg, rademacherVec_apply]
  by_cases hk : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [hk, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [hk, h1]

/-- Negating `altSeqPos` pointwise yields `altSeqNeg`. -/
lemma altSeqPos_neg_eq : (fun k ↦ -(altSeqPos k)) = altSeqNeg := by
  ext k i; simp only [altSeqPos, altSeqNeg, PiLp.neg_apply, rademacherVec_apply]
  by_cases hk : k % 2 = 0 <;> simp [hk]

/-- Negating `altSeqNeg` pointwise yields `altSeqPos`. -/
lemma altSeqNeg_neg_eq : (fun k ↦ -(altSeqNeg k)) = altSeqPos := by
  ext k i; simp only [altSeqPos, altSeqNeg, PiLp.neg_apply, rademacherVec_apply]
  by_cases hk : k % 2 = 0 <;> simp [hk]

/-- Uniform probability measure on the two-cycle `{altSeqPos, altSeqNeg}` in `SeqSpace 1`. -/
noncomputable def alternatingSeqMeasure : Measure (SeqSpace 1) :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac altSeqPos + Measure.dirac altSeqNeg)

/-- Definitional equation for `alternatingSeqMeasure`. -/
theorem alternatingSeqMeasure_def :
    alternatingSeqMeasure =
      (2⁻¹ : ℝ≥0∞) • (Measure.dirac altSeqPos + Measure.dirac altSeqNeg) := by rfl

/-- `alternatingSeqMeasure` is a probability measure on `SeqSpace 1`. -/
theorem isProbabilityMeasure_alternatingSeqMeasure :
    IsProbabilityMeasure alternatingSeqMeasure := by
  constructor
  rw [alternatingSeqMeasure_def, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- `alternatingSeqMeasure` is supported in `{rademacherVec true, rademacherVec false}`. -/
theorem supportedInSet_alternatingSeqMeasure :
    SupportedInSet alternatingSeqMeasure {rademacherVec true, rademacherVec false} := by
  rw [supportedInSet_iff]
  intro k
  have hpair : MeasurableSet
      ({rademacherVec true, rademacherVec false} : Set (EuclideanSpace ℝ (Fin 1))) :=
    Set.Finite.measurableSet (by simp)
  have hmeas : MeasurableSet
      {z : SeqSpace 1 | ¬ z k ∈ ({rademacherVec true, rademacherVec false} :
        Set (EuclideanSpace ℝ (Fin 1)))} := (hpair.preimage (measurable_pi_apply k)).compl
  rw [ae_iff, alternatingSeqMeasure_def, smul_apply, add_apply, smul_eq_mul,
    Measure.dirac_apply' _ hmeas, Measure.dirac_apply' _ hmeas]
  have hp : altSeqPos k = rademacherVec true ∨ altSeqPos k = rademacherVec false := by
    simp only [altSeqPos]; cases decide (k % 2 = 0) <;> simp
  have hn : altSeqNeg k = rademacherVec true ∨ altSeqNeg k = rademacherVec false := by
    simp only [altSeqNeg]; cases decide (k % 2 ≠ 0) <;> simp
  rcases hp with hp | hp <;> rcases hn with hn | hn <;> simp [hp, hn]

/-- `alternatingSeqMeasure` is an admissible input process. -/
theorem isAdmissibleProcess_alternatingSeqMeasure : IsAdmissibleProcess alternatingSeqMeasure :=
  isAdmissibleProcess_of_supportedIn_isCompact (Set.Finite.isCompact (by simp))
    supportedInSet_alternatingSeqMeasure

/-- `alternatingSeqMeasure` is stationary under `timeShift 1`. -/
theorem isStationaryProcess_alternatingSeqMeasure : IsStationaryProcess alternatingSeqMeasure := by
  rw [isStationaryProcess_iff]
  have hm : Measurable (timeShift 1) := (timeShift 1).continuous.measurable
  refine ⟨hm, ?_⟩
  rw [alternatingSeqMeasure_def, Measure.map_smul, Measure.map_add _ _ hm,
    Measure.map_dirac' hm altSeqPos, Measure.map_dirac' hm altSeqNeg,
    timeShift_altSeqPos, timeShift_altSeqNeg, add_comm]
  exact hm.aemeasurable

/-- `alternatingSeqMeasure` is ergodic under `timeShift 1`. -/
theorem isErgodicProcess_alternatingSeqMeasure : IsErgodicProcess alternatingSeqMeasure := by
  rw [isErgodicProcess_iff]
  refine Ergodic.of_preimage_eq (isStationaryProcess_iff.mp
    isStationaryProcess_alternatingSeqMeasure) fun s hs hinv ↦ ?_
  have hiff : altSeqPos ∈ s ↔ altSeqNeg ∈ s :=
    ⟨fun h ↦ by have h' : altSeqNeg ∈ timeShift 1 ⁻¹' s := by simpa [timeShift_altSeqNeg] using h
                rwa [hinv] at h',
     fun h ↦ by have h' : altSeqPos ∈ timeShift 1 ⁻¹' s := by simpa [timeShift_altSeqPos] using h
                rwa [hinv] at h'⟩
  by_cases hp : altSeqPos ∈ s
  · have hn : altSeqNeg ∈ s := hiff.mp hp
    have hcompl : alternatingSeqMeasure {z : SeqSpace 1 | z ∉ s} = 0 := by
      have hset : ({z : SeqSpace 1 | z ∉ s} : Set (SeqSpace 1)) = sᶜ := rfl
      rw [hset, alternatingSeqMeasure_def, smul_apply, add_apply, smul_eq_mul,
        Measure.dirac_apply' _ hs.compl, Measure.dirac_apply' _ hs.compl]
      simp [hp, hn]
    exact eventuallyEmptyOrUniv_iff.mpr (Or.inl (ae_iff.mpr hcompl))
  · have hn : altSeqNeg ∉ s := mt hiff.mpr hp
    have hzero : alternatingSeqMeasure s = 0 := by
      rw [alternatingSeqMeasure_def, smul_apply, add_apply, smul_eq_mul,
        Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
      simp [hp, hn]
    exact eventuallyEmptyOrUniv_iff.mpr (Or.inr (ae_iff.mpr (by simpa using hzero)))

/-- Under `alternatingSeqMeasure`, `timeShift 1 z = fun k ↦ -(z k)` almost surely. -/
theorem timeShift_ae_eq_past_alternating :
    ∀ᵐ z ∂alternatingSeqMeasure, timeShift 1 z = fun k ↦ -(z k) := by
  have hmeas : MeasurableSet {z : SeqSpace 1 | ¬ timeShift 1 z = fun k ↦ -(z k)} :=
    (isClosed_eq (timeShift 1).continuous
      (continuous_pi fun k ↦ (continuous_apply k).neg)).measurableSet.compl
  rw [ae_iff, alternatingSeqMeasure_def, smul_apply, add_apply, smul_eq_mul,
    Measure.dirac_apply' _ hmeas, Measure.dirac_apply' _ hmeas]
  simp [timeShift_altSeqPos, timeShift_altSeqNeg, altSeqPos_neg_eq, altSeqNeg_neg_eq]

/-! ### Part 2: Compiling Counterexamples for Source Discrepancies -/

/-! #### Counterexample 1: Sample TD bias on stochastic processes -/

private lemma condExp_rademacher_eval_one_past :
    rademacherSeqMeasure[(fun z : SeqSpace 1 ↦ z 1 0) | pastSigmaAlgebra 1] =ᵐ[rademacherSeqMeasure]
      0 := by
  have hprob : IsProbabilityMeasure rademacherSeqMeasure :=
    isProbabilityMeasure_rademacherSeqMeasure
  have hsm : StronglyMeasurable[MeasurableSpace.comap (fun z : SeqSpace 1 ↦ z 1 0) inferInstance]
      (fun z : SeqSpace 1 ↦ z 1 0) := (Measurable.of_comap_le le_rfl).stronglyMeasurable
  have hle1 : MeasurableSpace.comap (fun z : SeqSpace 1 ↦ z 1 0) inferInstance ≤
      (inferInstance : MeasurableSpace (SeqSpace 1)) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
      (continuous_apply (1 : ℤ))).measurable.comap_le
  filter_upwards [condExp_indep_eq hle1 (pastSigmaAlgebra_le 1) hsm
    indep_rademacher_eval_one_past] with z hz
  rw [hz, integral_rademacher_eval 1]; rfl

private lemma norm_toLp_sq_eq_integral {μ : Measure (SeqSpace 1)} {f : SeqSpace 1 → ℝ}
    (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ z, (f z) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with z hz
  simp [hz, sq]

/-- The proof identity equating the true Bellman residual to the sample temporal-difference
objective fails on `rademacherSeqMeasure` at `H(z) = z 0 0` (realized by every Procedure 1 ESN):
the true Bellman residual is `0`, whereas the sample TD objective is `1 / 4 ≠ 0`. -/
theorem counterexample_td_bellman_identity_fails (N T₀ : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin (1 * (T₀ + 1)))) (ζ : Fin N → ℝ) :
    ∃ W : EuclideanSpace ℝ (Fin (esnDim 1 N T₀)),
      (∀ z : SeqSpace 1,
        esnOutputFunctional (procESNParams 1 N T₀ a ζ) (procESN_hasCausalESP 1 N T₀ a ζ) W z =
          z 0 0) ∧
      ∫ z, (esnOutputFunctional (procESNParams 1 N T₀ a ζ) (procESN_hasCausalESP 1 N T₀ a ζ) W z -
          (z 0 0 + (1 / 2 : ℝ) *
            rademacherSeqMeasure[(fun y ↦ esnOutputFunctional (procESNParams 1 N T₀ a ζ)
              (procESN_hasCausalESP 1 N T₀ a ζ) W (timeShift 1 y)) | pastSigmaAlgebra 1] z)) ^ 2
        ∂rademacherSeqMeasure = 0 ∧
      ∫ z, (esnOutputFunctional (procESNParams 1 N T₀ a ζ) (procESN_hasCausalESP 1 N T₀ a ζ) W z -
          (1 / 2 : ℝ) * esnOutputFunctional (procESNParams 1 N T₀ a ζ)
            (procESN_hasCausalESP 1 N T₀ a ζ) W (timeShift 1 z) - z 0 0) ^ 2
        ∂rademacherSeqMeasure = 1 / 4 := by
  obtain ⟨W, hW⟩ := exists_readout_coord 1 N T₀ a ζ 0 0
  have hW' : ∀ z : SeqSpace 1,
      esnOutputFunctional (procESNParams 1 N T₀ a ζ) (procESN_hasCausalESP 1 N T₀ a ζ) W z =
        z 0 0 := fun z ↦ by simpa using hW z
  refine ⟨W, hW', ?_, ?_⟩
  · have hshift : (fun y : SeqSpace 1 ↦ esnOutputFunctional (procESNParams 1 N T₀ a ζ)
        (procESN_hasCausalESP 1 N T₀ a ζ) W (timeShift 1 y)) = fun y ↦ y 1 0 := by
      ext y; rw [hW', timeShift_apply, zero_add]
    rw [hshift]
    have hcongr : (fun z : SeqSpace 1 ↦ (esnOutputFunctional (procESNParams 1 N T₀ a ζ)
        (procESN_hasCausalESP 1 N T₀ a ζ) W z -
        (z 0 0 + (1 / 2 : ℝ) *
          rademacherSeqMeasure[(fun y : SeqSpace 1 ↦ y 1 0) | pastSigmaAlgebra 1] z)) ^ 2) =ᵐ[
        rademacherSeqMeasure] fun _ ↦ (0 : ℝ) := by
      filter_upwards [condExp_rademacher_eval_one_past] with z hz
      rw [hW' z, hz]; simp
    rw [integral_congr_ae hcongr, integral_zero]
  · have hfun : (fun z : SeqSpace 1 ↦ (esnOutputFunctional (procESNParams 1 N T₀ a ζ)
        (procESN_hasCausalESP 1 N T₀ a ζ) W z -
        (1 / 2 : ℝ) * esnOutputFunctional (procESNParams 1 N T₀ a ζ)
          (procESN_hasCausalESP 1 N T₀ a ζ) W (timeShift 1 z) - z 0 0) ^ 2) =
        fun z ↦ (1 / 4 : ℝ) * (z 1 0) ^ 2 := by
      ext z; simp only [hW', timeShift_apply, zero_add]; ring
    rw [hfun, integral_const_mul, integral_rademacher_eval_sq 1, mul_one]

/-- Sample temporal-difference bias counterexample on `rademacherSeqMeasure` with reward
`R(z) = z 0 0` and discount `γ = 1 / 2`: for every `(N, T₀)`, every random weight draw `(a, ζ)`,
and every population minimizer `W_star` of the sample TD objective, the sample TD objective is
`≤ 1 / 5 < 1 / 4`, and `W_star` incurs uniform strictly positive lower bounds on both its `L²`
distance from `V(z) = z 0 0` and its true Bellman residual. -/
theorem counterexample_offline_q_learning_td_bias (N T₀ : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin (1 * (T₀ + 1)))) (ζ : Fin N → ℝ)
    (W_star : EuclideanSpace ℝ (Fin (esnDim 1 N T₀)))
    (hmin : ∀ W : EuclideanSpace ℝ (Fin (esnDim 1 N T₀)),
      ∫ z, (esnOutputFunctional (procESNParams 1 N T₀ a ζ) (procESN_hasCausalESP 1 N T₀ a ζ)
          W_star z -
        (1 / 2 : ℝ) * esnOutputFunctional (procESNParams 1 N T₀ a ζ)
          (procESN_hasCausalESP 1 N T₀ a ζ) W_star (timeShift 1 z) - z 0 0) ^ 2
        ∂rademacherSeqMeasure ≤
      ∫ z, (esnOutputFunctional (procESNParams 1 N T₀ a ζ) (procESN_hasCausalESP 1 N T₀ a ζ)
          W z -
        (1 / 2 : ℝ) * esnOutputFunctional (procESNParams 1 N T₀ a ζ)
          (procESN_hasCausalESP 1 N T₀ a ζ) W (timeShift 1 z) - z 0 0) ^ 2
        ∂rademacherSeqMeasure) :
    let H := esnOutputFunctional (procESNParams 1 N T₀ a ζ)
      (procESN_hasCausalESP 1 N T₀ a ζ) W_star
    (∫ z, (H z - (1 / 2 : ℝ) * H (timeShift 1 z) - z 0 0) ^ 2 ∂rademacherSeqMeasure ≤ 1 / 5) ∧
    (((1 / 2 : ℝ) - Real.sqrt (1 / 5)) / (3 / 2)) ^ 2 ≤
      ∫ z, (H z - z 0 0) ^ 2 ∂rademacherSeqMeasure ∧
    0 < (((1 / 2 : ℝ) - Real.sqrt (1 / 5)) / 3) ^ 2 ∧
    (((1 / 2 : ℝ) - Real.sqrt (1 / 5)) / 3) ^ 2 ≤
      ∫ z, (H z - (z 0 0 + (1 / 2 : ℝ) *
        rademacherSeqMeasure[(fun y ↦ H (timeShift 1 y)) | pastSigmaAlgebra 1] z)) ^ 2
        ∂rademacherSeqMeasure := by
  intro H
  have hprob : IsProbabilityMeasure rademacherSeqMeasure :=
    isProbabilityMeasure_rademacherSeqMeasure
  have hmp : MeasurePreserving (timeShift 1) rademacherSeqMeasure rademacherSeqMeasure :=
    isStationaryProcess_iff.mp isStationaryProcess_rademacherSeqMeasure
  -- Step 1: evaluate the sample TD objective at the scaled readout realizing `(4 / 5) * z 0 0`.
  obtain ⟨W₀, hW₀⟩ := exists_readout_coord 1 N T₀ a ζ 0 0
  have hW₀' : ∀ z : SeqSpace 1,
      esnOutputFunctional (procESNParams 1 N T₀ a ζ) (procESN_hasCausalESP 1 N T₀ a ζ) W₀ z =
        z 0 0 := fun z ↦ by simpa using hW₀ z
  let W_scaled : EuclideanSpace ℝ (Fin (esnDim 1 N T₀)) := (4 / 5 : ℝ) • W₀
  have hW_scaled : ∀ z : SeqSpace 1,
      esnOutputFunctional (procESNParams 1 N T₀ a ζ) (procESN_hasCausalESP 1 N T₀ a ζ) W_scaled z =
        (4 / 5 : ℝ) * z 0 0 := fun z ↦ by
    rw [esnOutputFunctional_apply, inner_smul_left]
    simpa [esnOutputFunctional_apply] using congr_arg ((4 / 5 : ℝ) * ·) (hW₀' z)
  have hV0_L2 : MemLp (fun z : SeqSpace 1 ↦ z 0 0) 2 rademacherSeqMeasure :=
    memLp_of_continuous_rademacher
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp (continuous_apply (0 : ℤ)))
  have hV1_L2 : MemLp (fun z : SeqSpace 1 ↦ z 1 0) 2 rademacherSeqMeasure :=
    memLp_of_continuous_rademacher
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp (continuous_apply (1 : ℤ)))
  have htd_scaled :
      ∫ z, (esnOutputFunctional (procESNParams 1 N T₀ a ζ) (procESN_hasCausalESP 1 N T₀ a ζ)
          W_scaled z -
        (1 / 2 : ℝ) * esnOutputFunctional (procESNParams 1 N T₀ a ζ)
          (procESN_hasCausalESP 1 N T₀ a ζ) W_scaled (timeShift 1 z) - z 0 0) ^ 2
        ∂rademacherSeqMeasure = 1 / 5 := by
    have hfun :
        (fun z : SeqSpace 1 ↦ (esnOutputFunctional (procESNParams 1 N T₀ a ζ)
            (procESN_hasCausalESP 1 N T₀ a ζ) W_scaled z -
          (1 / 2 : ℝ) * esnOutputFunctional (procESNParams 1 N T₀ a ζ)
            (procESN_hasCausalESP 1 N T₀ a ζ) W_scaled (timeShift 1 z) - z 0 0) ^ 2) =
        fun z ↦ ((1 / 25 : ℝ) * (z 0 0) ^ 2 + (4 / 25 : ℝ) * (z 0 0 * z 1 0)) +
          (4 / 25 : ℝ) * (z 1 0) ^ 2 := by
      ext z; simp only [hW_scaled, timeShift_apply, zero_add]; ring
    have hi0 := hV0_L2.integrable_sq.const_mul (1 / 25 : ℝ)
    have hi01 := (hV0_L2.integrable_mul hV1_L2).const_mul (4 / 25 : ℝ)
    have hi1 := hV1_L2.integrable_sq.const_mul (4 / 25 : ℝ)
    rw [hfun,
      integral_add
        (f := fun z : SeqSpace 1 ↦ (1 / 25 : ℝ) * (z 0 0) ^ 2 + (4 / 25 : ℝ) * (z 0 0 * z 1 0))
        (g := fun z : SeqSpace 1 ↦ (4 / 25 : ℝ) * (z 1 0) ^ 2) (hi0.add hi01) hi1,
      integral_add (f := fun z : SeqSpace 1 ↦ (1 / 25 : ℝ) * (z 0 0) ^ 2)
        (g := fun z : SeqSpace 1 ↦ (4 / 25 : ℝ) * (z 0 0 * z 1 0)) hi0 hi01,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_rademacher_eval_sq 0, integral_rademacher_eval_sq 1,
      integral_rademacher_eval_mul_ne (by norm_num : (0 : ℤ) ≠ 1)]
    norm_num
  have htd_le : ∫ z, (H z - (1 / 2 : ℝ) * H (timeShift 1 z) - z 0 0) ^ 2 ∂rademacherSeqMeasure ≤
      1 / 5 := (hmin W_scaled).trans_eq htd_scaled
  -- Step 2: L² lower bound on `H - V` where `V z = z 0 0`.
  let V : SeqSpace 1 → ℝ := fun z ↦ z 0 0
  have hH_cont : Continuous H := by
    have h1 : Continuous (fun z : SeqSpace 1 ↦ inner ℝ W_star (procFullState 1 N T₀ a ζ z)) :=
      continuous_const.inner (continuous_procFullState 1 N T₀ a ζ)
    simpa only [H, esnOutputFunctional_def, esnFunctional_procESN_eq] using h1
  have hH_L2 : MemLp H 2 rademacherSeqMeasure := memLp_of_continuous_rademacher hH_cont
  have hVT_L2 : MemLp (V ∘ timeShift 1) 2 rademacherSeqMeasure := hV0_L2.comp_measurePreserving hmp
  have hHT_L2 : MemLp (H ∘ timeShift 1) 2 rademacherSeqMeasure := hH_L2.comp_measurePreserving hmp
  let v := hV0_L2.toLp V
  let vT := hVT_L2.toLp (V ∘ timeShift 1)
  let h := hH_L2.toLp H
  let hT := hHT_L2.toLp (H ∘ timeShift 1)
  have hshift_norm : ‖hT - vT‖ = ‖h - v‖ := by
    have hsq1 : ‖h - v‖ ^ 2 = ∫ z, (H z - V z) ^ 2 ∂rademacherSeqMeasure := by
      rw [show h - v = (hH_L2.sub hV0_L2).toLp (H - V) from (MemLp.toLp_sub hH_L2 hV0_L2).symm,
        norm_toLp_sq_eq_integral]; rfl
    have hsq2 : ‖hT - vT‖ ^ 2 =
        ∫ z, (H (timeShift 1 z) - V (timeShift 1 z)) ^ 2 ∂rademacherSeqMeasure := by
      rw [show hT - vT = (hHT_L2.sub hVT_L2).toLp ((H - V) ∘ timeShift 1) from
        (MemLp.toLp_sub hHT_L2 hVT_L2).symm, norm_toLp_sq_eq_integral]; rfl
    have heq_int : ∫ z, (H (timeShift 1 z) - V (timeShift 1 z)) ^ 2 ∂rademacherSeqMeasure =
        ∫ z, (H z - V z) ^ 2 ∂rademacherSeqMeasure :=
      hmp.integral_comp (timeShift 1).toMeasurableEquiv.measurableEmbedding
        (fun z ↦ (H z - V z) ^ 2)
    rw [← Real.sqrt_sq (norm_nonneg (hT - vT)), ← Real.sqrt_sq (norm_nonneg (h - v)),
      hsq2, heq_int, ← hsq1]
  have htd_v : ‖-(1 / 2 : ℝ) • vT‖ = 1 / 2 := by
    have hsq : ‖vT‖ ^ 2 = 1 := by
      rw [norm_toLp_sq_eq_integral]
      simpa [V, Function.comp_def, timeShift_apply] using integral_rademacher_eval_sq 1
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num),
      ← Real.sqrt_sq (norm_nonneg vT), hsq, Real.sqrt_one, mul_one]
  have htd_h : ‖h - (1 / 2 : ℝ) • hT - v‖ ≤ Real.sqrt (1 / 5) := by
    have hres_L2 : MemLp (fun z ↦ H z - (1 / 2 : ℝ) * H (timeShift 1 z) - V z) 2
        rademacherSeqMeasure := (hH_L2.sub (hHT_L2.const_mul (1 / 2))).sub hV0_L2
    have hEq : h - (1 / 2 : ℝ) • hT - v =
        hres_L2.toLp (fun z ↦ H z - (1 / 2 : ℝ) * H (timeShift 1 z) - V z) := by
      rw [show (1 / 2 : ℝ) • hT = (hHT_L2.const_mul (1 / 2)).toLp ((1 / 2 : ℝ) • (H ∘ timeShift 1))
          from (MemLp.toLp_const_smul (1 / 2 : ℝ) hHT_L2).symm,
        ← MemLp.toLp_sub, ← MemLp.toLp_sub]; rfl
    rw [← Real.sqrt_sq (norm_nonneg _), hEq, norm_toLp_sq_eq_integral]
    exact Real.sqrt_le_sqrt htd_le
  have hnorm_hv : ((1 / 2 : ℝ) - Real.sqrt (1 / 5)) / (3 / 2) ≤ ‖h - v‖ := by
    have hdiff : (-(1 / 2 : ℝ) • vT) - (h - (1 / 2 : ℝ) • hT - v) =
        -(h - v) + (1 / 2 : ℝ) • (hT - vT) := by
      rw [neg_smul, smul_sub]; abel
    have hle1 : ‖-(1 / 2 : ℝ) • vT‖ - ‖h - (1 / 2 : ℝ) • hT - v‖ ≤
        ‖(-(1 / 2 : ℝ) • vT) - (h - (1 / 2 : ℝ) • hT - v)‖ := norm_sub_norm_le _ _
    have hle2 : ‖-(h - v) + (1 / 2 : ℝ) • (hT - vT)‖ ≤ (3 / 2 : ℝ) * ‖h - v‖ := by
      calc ‖-(h - v) + (1 / 2 : ℝ) • (hT - vT)‖
          ≤ ‖-(h - v)‖ + ‖(1 / 2 : ℝ) • (hT - vT)‖ := norm_add_le _ _
        _ = ‖h - v‖ + (1 / 2 : ℝ) * ‖hT - vT‖ := by
            rw [norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num)]
        _ = (3 / 2 : ℝ) * ‖h - v‖ := by rw [hshift_norm]; ring
    rw [hdiff] at hle1; linarith
  have hgap_pos : 0 < (1 / 2 : ℝ) - Real.sqrt (1 / 5) := by
    have hlt : Real.sqrt (1 / 5 : ℝ) < 1 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hdist_sq : (((1 / 2 : ℝ) - Real.sqrt (1 / 5)) / (3 / 2)) ^ 2 ≤
      ∫ z, (H z - z 0 0) ^ 2 ∂rademacherSeqMeasure := by
    have hsq_eq : ‖h - v‖ ^ 2 = ∫ z, (H z - z 0 0) ^ 2 ∂rademacherSeqMeasure := by
      rw [show h - v = (hH_L2.sub hV0_L2).toLp (H - V) from (MemLp.toLp_sub hH_L2 hV0_L2).symm,
        norm_toLp_sq_eq_integral]; rfl
    rw [← hsq_eq]; exact pow_le_pow_left₀ (by positivity) hnorm_hv 2
  -- Step 3: lower bound on the true Bellman residual via `L²`-contractivity of `condExp`.
  let cH : SeqSpace 1 → ℝ :=
    rademacherSeqMeasure[(fun y ↦ H (timeShift 1 y)) | pastSigmaAlgebra 1]
  have hcH_L2 : MemLp cH 2 rademacherSeqMeasure :=
    MemLp.condExp (m := pastSigmaAlgebra 1) one_le_two hHT_L2
  have hcH_ae : cH =ᵐ[rademacherSeqMeasure]
      rademacherSeqMeasure[(fun y ↦ H (timeShift 1 y) - V (timeShift 1 y)) |
        pastSigmaAlgebra 1] := by
    have hsub := condExp_sub (m := pastSigmaAlgebra 1) (μ := rademacherSeqMeasure)
      (f := fun y ↦ H (timeShift 1 y)) (g := fun y ↦ V (timeShift 1 y))
      (hHT_L2.integrable one_le_two) (hVT_L2.integrable one_le_two)
    have hVce : rademacherSeqMeasure[(fun y ↦ V (timeShift 1 y)) | pastSigmaAlgebra 1] =ᵐ[
        rademacherSeqMeasure] 0 := by
      have hfun : (fun y : SeqSpace 1 ↦ V (timeShift 1 y)) = fun y ↦ y 1 0 := by
        ext y; simp [V]
      rw [hfun]; exact condExp_rademacher_eval_one_past
    filter_upwards [hsub, hVce] with z hz1 hz2
    have hsub_z : rademacherSeqMeasure[(fun y ↦ H (timeShift 1 y) - V (timeShift 1 y)) |
        pastSigmaAlgebra 1] z = cH z -
        rademacherSeqMeasure[(fun y ↦ V (timeShift 1 y)) | pastSigmaAlgebra 1] z := hz1
    have hzero_z : rademacherSeqMeasure[(fun y ↦ V (timeShift 1 y)) | pastSigmaAlgebra 1] z = 0 :=
      hz2
    linarith
  have hcH_norm : ‖hcH_L2.toLp cH‖ ≤ ‖h - v‖ := by
    have hdiffT_L2 : MemLp (fun y ↦ H (timeShift 1 y) - V (timeShift 1 y)) 2
        rademacherSeqMeasure := hHT_L2.sub hVT_L2
    have heLp : eLpNorm cH 2 rademacherSeqMeasure ≤
        eLpNorm (fun y ↦ H (timeShift 1 y) - V (timeShift 1 y)) 2 rademacherSeqMeasure := by
      rw [eLpNorm_congr_ae hcH_ae]
      exact eLpNorm_condExp_le_eLpNorm _ one_le_two
    rw [← hshift_norm, Lp.norm_toLp,
      show hT - vT = hdiffT_L2.toLp (fun y ↦ H (timeShift 1 y) - V (timeShift 1 y)) from
        (MemLp.toLp_sub hHT_L2 hVT_L2).symm, Lp.norm_toLp]
    exact ENNReal.toReal_mono hdiffT_L2.eLpNorm_ne_top heLp
  have hbell_L2 : MemLp (fun z ↦ H z - (z 0 0 + (1 / 2 : ℝ) * cH z)) 2 rademacherSeqMeasure :=
    hH_L2.sub (hV0_L2.add (hcH_L2.const_mul (1 / 2)))
  have hbell_eq : hbell_L2.toLp (fun z ↦ H z - (z 0 0 + (1 / 2 : ℝ) * cH z)) =
      (h - v) - (1 / 2 : ℝ) • hcH_L2.toLp cH := by
    rw [show (1 / 2 : ℝ) • hcH_L2.toLp cH = (hcH_L2.const_mul (1 / 2)).toLp ((1 / 2 : ℝ) • cH)
        from (MemLp.toLp_const_smul (1 / 2 : ℝ) hcH_L2).symm,
      ← MemLp.toLp_sub, ← MemLp.toLp_sub]
    have hfun_eq : (fun z ↦ H z - (z 0 0 + (1 / 2 : ℝ) * cH z)) =
        (H - V) - (1 / 2 : ℝ) • cH := by
      ext z; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, V]; ring
    simp_rw [hfun_eq]
  have hbell_norm : ((1 / 2 : ℝ) - Real.sqrt (1 / 5)) / 3 ≤
      ‖hbell_L2.toLp (fun z ↦ H z - (z 0 0 + (1 / 2 : ℝ) * cH z))‖ := by
    rw [hbell_eq]
    have hle1 := norm_sub_norm_le (h - v) ((1 / 2 : ℝ) • hcH_L2.toLp cH)
    have hsmul : ‖(1 / 2 : ℝ) • hcH_L2.toLp cH‖ = (1 / 2 : ℝ) * ‖hcH_L2.toLp cH‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hbell_sq : (((1 / 2 : ℝ) - Real.sqrt (1 / 5)) / 3) ^ 2 ≤
      ∫ z, (H z - (z 0 0 + (1 / 2 : ℝ) * cH z)) ^ 2 ∂rademacherSeqMeasure := by
    rw [← norm_toLp_sq_eq_integral hbell_L2]
    exact pow_le_pow_left₀ (by positivity) hbell_norm 2
  exact ⟨htd_le, hdist_sq, by positivity, hbell_sq⟩

/-! #### Counterexample 2: Delayed indexing `x_{k+1} = F(x_k, z_k)` vs `R(z) = z 0 0` -/

/-- Under delayed indexing `x_{k+1} = F(x_k, z_k)`, every Procedure 1 ESN output depends only on
the strict past `(z_j)_{j < 0}`, which is independent of `z 0 0` under `rademacherSeqMeasure`,
giving squared `L²` approximation error `≥ 1` to `R(z) = z 0 0` for all `N`, `T₀`, `(a, ζ)`, `W`.
-/
theorem counterexample_delayed_indexing_approx (N T₀ : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin (1 * (T₀ + 1)))) (ζ : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (esnDim 1 N T₀))) :
    1 ≤ ∫ z, (inner ℝ W (delayedReservoirFunctional (procESN_hasDelayedESP 1 N T₀ a ζ) z) -
        z 0 0) ^ 2 ∂rademacherSeqMeasure := by
  have hprob : IsProbabilityMeasure rademacherSeqMeasure :=
    isProbabilityMeasure_rademacherSeqMeasure
  let f : SeqSpace 1 → ℝ := fun z ↦
    inner ℝ W (delayedReservoirFunctional (procESN_hasDelayedESP 1 N T₀ a ζ) z)
  have hf_eq : f = fun z ↦ inner ℝ W (procFullState 1 N T₀ a ζ ((timeShift 1).symm z)) := by
    ext z; dsimp only [f]; rw [delayedReservoirFunctional_procESN_eq]
  have hshift_meas : Measurable[strictPastSigmaAlgebra, pastSigmaAlgebra 1]
      (⇑(timeShift 1).symm : SeqSpace 1 → SeqSpace 1) := by
    rw [measurable_iff_comap_le, pastSigmaAlgebra_def, MeasurableSpace.comap_iSup]
    refine iSup_le fun j ↦ ?_
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun hj ↦ ?_
    have hfn : (fun z : SeqSpace 1 ↦ z j) ∘ ⇑(timeShift 1).symm = fun z ↦ z (j - 1) := by
      ext z i; simp [timeShift_symm_apply]
    rw [MeasurableSpace.comap_comp, hfn, strictPastSigmaAlgebra_def]
    exact le_iSup₂_of_le (j - 1) (by omega) le_rfl
  have hf_strict : Measurable[strictPastSigmaAlgebra] f := by
    have h1 : Measurable[pastSigmaAlgebra 1]
        (fun z : SeqSpace 1 ↦ inner ℝ W (procFullState 1 N T₀ a ζ z)) :=
      (continuous_const.inner continuous_id).measurable.comp
        (measurable_past_procFullState 1 N T₀ a ζ)
    rw [hf_eq]; exact h1.comp hshift_meas
  have hind : IndepFun f (fun z : SeqSpace 1 ↦ z 0 0) rademacherSeqMeasure := by
    rw [IndepFun_iff_Indep, Indep_iff]
    intro t1 t2 ht1 ht2
    rw [Set.inter_comm, mul_comm]
    exact (Indep_iff _ _ _).mp indep_rademacher_eval_zero_past t2 t1 ht2
      (hf_strict.comap_le t1 ht1)
  have hf_L2 : MemLp f 2 rademacherSeqMeasure := by
    rw [hf_eq]
    exact memLp_of_continuous_rademacher
      (continuous_const.inner ((continuous_procFullState 1 N T₀ a ζ).comp
        (timeShift 1).symm.continuous))
  have hz_L2 : MemLp (fun z : SeqSpace 1 ↦ z 0 0) 2 rademacherSeqMeasure :=
    memLp_of_continuous_rademacher
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp (continuous_apply (0 : ℤ)))
  have hcross : ∫ z, f z * z 0 0 ∂rademacherSeqMeasure = 0 := by
    have hm := IndepFun.integral_mul_eq_mul_integral hind hf_L2.aestronglyMeasurable
      hz_L2.aestronglyMeasurable
    simpa [Pi.mul_apply, integral_rademacher_eval 0] using hm
  have hexp : (fun z : SeqSpace 1 ↦ (f z - z 0 0) ^ 2) =
      fun z ↦ (f z) ^ 2 + ((-2 : ℝ) * (f z * z 0 0) + (z 0 0) ^ 2) := by
    ext z; ring
  have hi_f2 := hf_L2.integrable_sq
  have hi_z2 := hz_L2.integrable_sq
  have hi_fz := (hf_L2.integrable_mul hz_L2).const_mul (-2 : ℝ)
  change 1 ≤ ∫ z, (f z - z 0 0) ^ 2 ∂rademacherSeqMeasure
  rw [hexp,
    integral_add (f := fun z ↦ (f z) ^ 2) (g := fun z ↦ (-2 : ℝ) * (f z * z 0 0) + (z 0 0) ^ 2)
      hi_f2 (hi_fz.add hi_z2),
    integral_add (f := fun z ↦ (-2 : ℝ) * (f z * z 0 0)) (g := fun z ↦ (z 0 0) ^ 2) hi_fz hi_z2,
    integral_const_mul, hcross, integral_rademacher_eval_sq 0]
  have hnn : 0 ≤ ∫ z, (f z) ^ 2 ∂rademacherSeqMeasure := integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-! #### Counterexample 3: Literal CLT over all Borel sets -/

/-- Disproof of the literal all-Borel-sets central limit statement on `rademacherSeqMeasure`:
there is no variance `v : ℝ≥0` such that rescaled partial sums converge in probability to
`gaussianReal 0 v` simultaneously on every Borel set. -/
theorem counterexample_clt_all_borel_sets :
    ¬ ∃ v : ℝ≥0, ∀ A : Set ℝ, MeasurableSet A →
      Tendsto
        (fun ℓ : ℕ ↦ rademacherSeqMeasure.real
          {z : SeqSpace 1 | ((ℓ : ℝ).sqrt)⁻¹ * ∑ k ∈ Finset.range ℓ, z (k : ℤ) 0 ∈ A})
        atTop (𝓝 ((ProbabilityTheory.gaussianReal 0 v).real A)) := by
  have hprob : IsProbabilityMeasure rademacherSeqMeasure :=
    isProbabilityMeasure_rademacherSeqMeasure
  have hae_all : ∀ᵐ z ∂rademacherSeqMeasure, ∀ k : ℤ,
      z k = rademacherVec true ∨ z k = rademacherVec false := by
    filter_upwards [ae_all_iff.mpr (supportedInSet_iff.mp supportedInSet_rademacherSeqMeasure)]
      with z hz k
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hz k
  rintro ⟨v, hv⟩
  by_cases hv0 : v = 0
  · subst hv0
    have hlim := hv {0} (MeasurableSet.singleton 0)
    rw [ProbabilityTheory.gaussianReal_zero_var] at hlim
    have hdirac : (Measure.dirac (0 : ℝ)).real {0} = 1 := by simp [measureReal_def]
    rw [hdirac] at hlim
    have hodd : ∀ m : ℕ, rademacherSeqMeasure.real
        {z : SeqSpace 1 | (((2 * m + 1 : ℕ) : ℝ).sqrt)⁻¹ *
          ∑ k ∈ Finset.range (2 * m + 1), z (k : ℤ) 0 ∈ ({0} : Set ℝ)} = 0 := fun m ↦ by
      have hnull : rademacherSeqMeasure
          {z : SeqSpace 1 | (((2 * m + 1 : ℕ) : ℝ).sqrt)⁻¹ *
            ∑ k ∈ Finset.range (2 * m + 1), z (k : ℤ) 0 ∈ ({0} : Set ℝ)} = 0 := by
        refine measure_mono_null (t := {z : SeqSpace 1 | ¬ ∀ k : ℤ,
            z k = rademacherVec true ∨ z k = rademacherVec false}) ?_ (ae_iff.mp hae_all)
        intro z hz hgood
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hz
        have hsqrt_ne : (((2 * m + 1 : ℕ) : ℝ).sqrt)⁻¹ ≠ 0 :=
          inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
        have hsum0 : ∑ k ∈ Finset.range (2 * m + 1), z (k : ℤ) 0 = 0 :=
          (mul_eq_zero.mp hz).resolve_left hsqrt_ne
        classical
        let s : ℕ → ℤ := fun k ↦ if z (k : ℤ) 0 = 1 then 1 else -1
        have hcast : ∀ k ∈ Finset.range (2 * m + 1), z (k : ℤ) 0 = (s k : ℝ) := fun k _ ↦ by
          rcases hgood (k : ℤ) with h | h <;> simp [s, h]
        have hint0 : ∑ k ∈ Finset.range (2 * m + 1), s k = 0 :=
          (Int.cast_eq_zero (α := ℝ)).mp
            (by rw [Int.cast_sum]; simpa [Finset.sum_congr rfl hcast] using hsum0)
        have hmod : ∀ n : ℕ, (∑ k ∈ Finset.range n, s k) % 2 = (n : ℤ) % 2 := fun n ↦ by
          induction n with
          | zero => simp
          | succ n ih =>
            have hterm : s n % 2 = 1 := by dsimp only [s]; split_ifs <;> norm_num
            rw [Finset.sum_range_succ, Int.add_emod, ih, hterm]; omega
        have h1 := hmod (2 * m + 1)
        omega
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
    have hsub_tend : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
      tendsto_atTop_mono (fun m ↦ by dsimp only [id]; omega) tendsto_id
    have hlim0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 1) :=
      (hlim.comp hsub_tend).congr fun m ↦ hodd m
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hlim0
    norm_num at h01
  · let A : Set ℝ := ⋃ (ℓ : ℕ) (m : ℤ), {((ℓ : ℝ).sqrt)⁻¹ * (m : ℝ)}
    have hA_count : A.Countable :=
      Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦ Set.countable_singleton _
    have hA_meas : MeasurableSet A := hA_count.measurableSet
    have hA_gauss : (ProbabilityTheory.gaussianReal 0 v).real A = 0 := by
      have h0 : ProbabilityTheory.gaussianReal 0 v A = 0 :=
        (ProbabilityTheory.gaussianReal_absolutelyContinuous 0 hv0) (hA_count.measure_zero volume)
      rw [measureReal_def, h0, ENNReal.toReal_zero]
    have hlim := hv A hA_meas
    rw [hA_gauss] at hlim
    have hall : ∀ ℓ : ℕ, rademacherSeqMeasure.real
        {z : SeqSpace 1 | ((ℓ : ℝ).sqrt)⁻¹ * ∑ k ∈ Finset.range ℓ, z (k : ℤ) 0 ∈ A} = 1 :=
      fun ℓ ↦ by
        have hae_mem : ∀ᵐ z ∂rademacherSeqMeasure,
            z ∈ {z : SeqSpace 1 | ((ℓ : ℝ).sqrt)⁻¹ * ∑ k ∈ Finset.range ℓ, z (k : ℤ) 0 ∈ A} := by
          filter_upwards [hae_all] with z hz
          classical
          let m : ℤ := ∑ k ∈ Finset.range ℓ, if z (k : ℤ) 0 = 1 then (1 : ℤ) else -1
          have hsum : ∑ k ∈ Finset.range ℓ, z (k : ℤ) 0 = (m : ℝ) := by
            dsimp only [m]; rw [Int.cast_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rcases hz (k : ℤ) with h | h <;> simp [h]
          simp only [A, Set.mem_iUnion, Set.mem_singleton_iff]
          exact ⟨ℓ, m, by rw [hsum]⟩
        have hset_meas : MeasurableSet
            {z : SeqSpace 1 | ((ℓ : ℝ).sqrt)⁻¹ * ∑ k ∈ Finset.range ℓ, z (k : ℤ) 0 ∈ A} := by
          have hm : Measurable (fun z : SeqSpace 1 ↦
              ((ℓ : ℝ).sqrt)⁻¹ * ∑ k ∈ Finset.range ℓ, z (k : ℤ) 0) :=
            measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
              (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).measurable.comp
                (measurable_pi_apply (k : ℤ)))
          exact hA_meas.preimage hm
        rw [measureReal_def, (mem_ae_iff_prob_eq_one hset_meas).mp hae_mem, ENNReal.toReal_one]
    have hlim1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := hlim.congr fun ℓ ↦ hall ℓ
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim1
    norm_num at h10

/-! #### Counterexample 4: Continuous-time market making `h` missing factor `α` -/

/-- Counterexample showing that the literal continuous-time formula
`h_src = (-α δ + √(α² δ² + 4 β)) / (2 α)` (missing the factor `α` inside the discriminant) fails
both the Riccati equation and the HJB equation at `α = 2, β = 1, δ = 1, σ = 1, r = 0, y = 1`. -/
theorem counterexample_mmContRate_source_formula :
    let h_src : ℝ := (-2 * 1 + Real.sqrt (2 ^ 2 * 1 ^ 2 + 4 * 1)) / (2 * 2)
    let v_src : ℝ → ℝ := fun y ↦ -2 * h_src * y ^ 2 + (0 - 2 * h_src * 1 ^ 2) / 1
    2 * h_src ^ 2 + 2 * 1 * h_src - 1 = -(1 / 2) ∧
    mmContHJB 2 1 1 0 v_src 1 (-h_src * 1) ≠ 1 * v_src 1 := by
  intro h_src v_src
  have hsq8 : (Real.sqrt 8) ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hric : 2 * h_src ^ 2 + 2 * 1 * h_src - 1 = -(1 / 2) := by
    dsimp only [h_src]; ring_nf; linarith [hsq8]
  have hd1 : ∀ y : ℝ, HasDerivAt v_src (-4 * h_src * y) y := fun y ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
    convert (h1.const_mul (-2 * h_src)).add_const ((0 - 2 * h_src * 1 ^ 2) / 1) using 1; ring
  have hd1_eq : deriv v_src = fun y ↦ -4 * h_src * y := funext fun y ↦ (hd1 y).deriv
  have hd2_1 : deriv (deriv v_src) 1 = -4 * h_src := by
    rw [hd1_eq]; simp
  refine ⟨hric, ?_⟩
  rw [mmContHJB_def]; dsimp only
  rw [hd2_1, hd1_eq]; dsimp only [v_src]
  intro heq; linarith

/-! #### Counterexample 5: Discrete-time market making `π* = -p y` vs `-k₁ y` -/

/-- Counterexample showing that at `α = 1, β = 1, γ = 1 / 2, σ = 1, r = 0, ε = 1, y = 1`, we have
`p = √2 ≠ mmDiscGain 1 1 (1 / 2) 1 = √2 - 1`, and the literal control `π_src = -p * 1` gives
strictly lower discrete Bellman value than the optimal control `mmDiscControl 1 1 (1 / 2) 1 1`. -/
theorem counterexample_mmDiscControl_source_formula :
    let p : ℝ := mmDiscParamP 1 1 (1 / 2)
    let π_src : ℝ := -p * 1
    let π_opt : ℝ := mmDiscControl 1 1 (1 / 2) 1 1
    p = Real.sqrt 2 ∧
    p ≠ mmDiscGain 1 1 (1 / 2) 1 ∧
    1 * (0 - 1 * π_src ^ 2 - 1 * 1 ^ 2) +
        (1 / 2 : ℝ) * ∫ w, mmDiscValue 1 1 (1 / 2) 1 0 1 (1 + 1 * π_src + 1 * Real.sqrt 1 * w)
          ∂(ProbabilityTheory.gaussianReal 0 1) <
      1 * (0 - 1 * π_opt ^ 2 - 1 * 1 ^ 2) +
        (1 / 2 : ℝ) * ∫ w, mmDiscValue 1 1 (1 / 2) 1 0 1 (1 + 1 * π_opt + 1 * Real.sqrt 1 * w)
          ∂(ProbabilityTheory.gaussianReal 0 1) := by
  intro p π_src π_opt
  have hp : p = Real.sqrt 2 := by dsimp only [p]; rw [mmDiscParamP_def]; norm_num
  have hgain : mmDiscGain 1 1 (1 / 2) 1 = p - 1 := by
    simpa [p] using mmDiscGain_one_eq_sub (α := 1) (β := 1) (γ := 1 / 2)
      zero_lt_one zero_lt_one (by norm_num)
  have hne : p ≠ mmDiscGain 1 1 (1 / 2) 1 := by rw [hgain]; linarith
  have hsrc_eq := mmDisc_bellman_eq (α := 1) (β := 1) (γ := 1 / 2) (ε := 1)
    zero_lt_one zero_lt_one (by norm_num) (by norm_num) zero_lt_one 1 0 1 π_src
  have hopt_eq := (mmDisc_bellman_eq_iff (α := 1) (β := 1) (γ := 1 / 2) (ε := 1)
    zero_lt_one zero_lt_one (by norm_num) (by norm_num) zero_lt_one 1 0 1 π_opt).mpr rfl
  have hA_pos : 0 < mmDiscQuad 1 1 (1 / 2) 1 :=
    mmDiscQuad_pos zero_lt_one zero_lt_one (by norm_num) zero_lt_one
  have hdiff_ne : π_src - π_opt ≠ 0 := by
    dsimp only [π_src, π_opt]; rw [mmDiscControl_apply, hgain]; linarith
  have hpen_pos : 0 < 1 * (1 + 1 * (1 / 2 : ℝ) * mmDiscQuad 1 1 (1 / 2) 1) *
      (π_src - π_opt) ^ 2 := by
    have hsq : 0 < (π_src - π_opt) ^ 2 := sq_pos_of_ne_zero hdiff_ne
    positivity
  refine ⟨hp, hne, ?_⟩
  rw [hsrc_eq, hopt_eq]; linarith

end

end Papers.arxiv_2102_06258

