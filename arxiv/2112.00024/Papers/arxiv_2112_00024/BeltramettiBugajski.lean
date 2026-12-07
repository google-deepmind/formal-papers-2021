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
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import CslibFrontier.Computability.Complexity.Classes.QMA.MA
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Universal NCOM Existence and Main Theorem Equivalence (`arXiv:2112.00024`)

This module constructs two canonical families of unital, compositional, deterministic
noncontextual ontological models (NCOMs) and establishes their immediate consequences for
Definitions 1–2 (`main.tex:288-293`) and the literal Main Theorem (`main.tex:308-310`):

1. **Canonical Operational-Quotient NCOM (`operationalQuotientModel`)**: Every
   `OperationalCircuitTheory` admits a unital, compositional, deterministic NCOM on
   `OpState O = Quotient (reachSetoid O)` satisfying all three broad noncontextuality
   equivalences (`main.tex:277, 282, 285`). Consequently, every quantum circuit instance
   satisfies Definition 1 (`every_quantumCircuit_isOntologicallyNoncontextual`), and every
   `Cslib.Quantum.UniformCircuitFamily` satisfies Definition 2 with `N = 0`
   (`every_uniformCircuitFamily_isOntologicallyNoncontextual`).
2. **Beltrametti–Bugajski Pure-State NCOM (`beltramettiBugajskiModel`)**: On the canonical
   Borel measurable space `(PureState n, borel (PureState n))` of rank-1 density matrices
   `|ψ⟩⟨ψ|` on `Cslib.Quantum.Qubits n`, unitary conjugation `ρ ↦ U ρ U†` and Born-rule
   measurements form a unital, compositional, bijectively deterministic NCOM of
   `fullQuantumCircuitTheory n`, proved directly via complex Householder unitary tomography
   (`exists_unitary_map_unit`, `beltramettiBugajskiModel_isNCOM`).
3. **Collapse Equivalence for the Literal Main Theorem (`main.tex:308-310`)**: Using
   `Cslib.Complexity.BPP_subset_BQP`, `MainClaim enc` holds if and only if
   `BQP enc = BPP enc` (`mainClaim_iff_BQP_eq_BPP`), and is therefore false whenever
   `BQP enc ≠ BPP enc` (`not_mainClaim_of_BQP_ne_BPP`).

## Main results

* `Papers.arxiv_2112_00024.operationalQuotientModel_isNCOM`
* `Papers.arxiv_2112_00024.every_uniformCircuitFamily_isOntologicallyNoncontextual`
* `Papers.arxiv_2112_00024.exists_unitary_map_unit`
* `Papers.arxiv_2112_00024.beltramettiBugajskiModel_isNCOM`
* `Papers.arxiv_2112_00024.mainClaim_iff_BQP_eq_BPP`
* `Papers.arxiv_2112_00024.not_mainClaim_of_BQP_ne_BPP`
-/

public section

namespace Papers.arxiv_2112_00024

open Cslib.Quantum Cslib.Complexity MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal ProbabilityTheory ComplexInnerProductSpace

/-! ### Construction 1: Canonical operational-quotient NCOM for any circuit theory -/

/-- Operational equivalence on reachable preparation-transformation pairs `(p, t)` under all
subsequent circuit suffixes `tPost` and measurements `m`. -/
@[expose] def reachSetoid (O : OperationalCircuitTheory) : Setoid (O.Prep × O.Trans) where
  r a b := ∀ (tPost : O.Trans) (m : O.Meas) (x : O.Outcome),
    O.prob a.1 (O.compTrans tPost a.2) m x = O.prob b.1 (O.compTrans tPost b.2) m x
  iseqv :=
    { refl := fun _ _ _ _ => rfl
      symm := fun h tPost m x => (h tPost m x).symm
      trans := fun h₁ h₂ tPost m x => (h₁ tPost m x).trans (h₂ tPost m x) }

/-- The canonical operational state space `(Prep × Trans) / ≈` of an operational circuit theory. -/
abbrev OpState (O : OperationalCircuitTheory) : Type :=
  Quotient (reachSetoid O)

/-- The deterministic transition induced by transformation `t` on `OpState O`. -/
def opStateStep (O : OperationalCircuitTheory) (t : O.Trans) : OpState O → OpState O :=
  Quotient.lift (fun pt => ⟦(pt.1, O.compTrans t pt.2)⟧) fun a b hab =>
    Quotient.sound fun tPost m x => by
      rw [← O.comp_assoc, ← O.comp_assoc]
      exact hab (O.compTrans tPost t) m x

@[simp] theorem opStateStep_mk (O : OperationalCircuitTheory) (t : O.Trans) (p : O.Prep)
    (t₀ : O.Trans) :
    opStateStep O t (⟦(p, t₀)⟧ : OpState O) = ⟦(p, O.compTrans t t₀)⟧ := by rfl

private lemma measurable_opStateStep (O : OperationalCircuitTheory) (t : O.Trans) :
    @Measurable (OpState O) (OpState O) ⊤ ⊤ (opStateStep O t) :=
  fun _ _ => trivial

/-- The canonical operational-quotient ontological model of any `OperationalCircuitTheory` `O`,
equipped with the discrete measurable space `⊤` on `OpState O`. -/
noncomputable def operationalQuotientModel (O : OperationalCircuitTheory) :
    @OntologicalModel O (OpState O) ⊤ :=
  let _ : MeasurableSpace (OpState O) := ⊤
  let _ : MeasurableSpace O.Outcome := ⊤
  { prep := fun p => @Measure.dirac (OpState O) ⊤ (⟦(p, O.idTrans)⟧ : OpState O)
    isProb_prep := fun _ => inferInstance
    trans := fun t =>
      @Kernel.deterministic (OpState O) (OpState O) ⊤ ⊤ (opStateStep O t)
        (measurable_opStateStep O t)
    isMarkov_trans := fun t => ⟨fun q => by
      rw [@Kernel.deterministic_apply (OpState O) (OpState O) ⊤ ⊤ (opStateStep O t)
        (measurable_opStateStep O t) q]
      infer_instance⟩
    comp_trans := fun t₂ t₁ => by
      ext q s hs
      have hm1 : @Measurable (OpState O) (OpState O) ⊤ ⊤ (opStateStep O t₁) :=
        measurable_opStateStep O t₁
      have hm2 : @Measurable (OpState O) (OpState O) ⊤ ⊤ (opStateStep O t₂) :=
        measurable_opStateStep O t₂
      have hm12 : @Measurable (OpState O) (OpState O) ⊤ ⊤ (opStateStep O (O.compTrans t₂ t₁)) :=
        measurable_opStateStep O (O.compTrans t₂ t₁)
      rw [Kernel.comp_apply' _ _ _ hs,
        @Kernel.deterministic_apply (OpState O) (OpState O) ⊤ ⊤ _ hm12 q,
        @Kernel.deterministic_apply (OpState O) (OpState O) ⊤ ⊤ _ hm1 q,
        @lintegral_dirac' (OpState O) ⊤ _ _ (fun _ _ => trivial),
        @Kernel.deterministic_apply (OpState O) (OpState O) ⊤ ⊤ _ hm2 _]
      refine Quotient.inductionOn q fun ⟨p, t₀⟩ => ?_
      simp only [opStateStep_mk, O.comp_assoc]
    meas := fun m =>
      { toFun := Quotient.lift (fun pt => (O.prob pt.1 pt.2 m).toMeasure) fun a b hab => by
          have hpmf : O.prob a.1 a.2 m = O.prob b.1 b.2 m := by
            ext x
            simpa only [O.comp_id] using hab O.idTrans m x
          rw [hpmf]
        measurable' := fun _ _ => trivial }
    isMarkov_meas := fun m => ⟨fun q => Quotient.inductionOn q fun ⟨p, t₀⟩ => by
      change IsProbabilityMeasure (O.prob p t₀ m).toMeasure
      infer_instance⟩
    reproduces := fun p t m x => by
      have hmeas : @MeasurableSet O.Outcome ⊤ {x} := trivial
      have hmT : @Measurable (OpState O) (OpState O) ⊤ ⊤ (opStateStep O t) :=
        measurable_opStateStep O t
      let kT : @Kernel (OpState O) (OpState O) ⊤ ⊤ :=
        @Kernel.deterministic (OpState O) (OpState O) ⊤ ⊤ (opStateStep O t) hmT
      let kM : @Kernel (OpState O) O.Outcome ⊤ ⊤ :=
        { toFun := Quotient.lift (fun pt => (O.prob pt.1 pt.2 m).toMeasure) fun a b hab => by
            have hpmf : O.prob a.1 a.2 m = O.prob b.1 b.2 m := by
              ext y
              simpa only [O.comp_id] using hab O.idTrans m y
            rw [hpmf]
          measurable' := fun _ _ => trivial }
      have hlhs : @Measure.bind (OpState O) O.Outcome ⊤ ⊤
          (@Measure.bind (OpState O) (OpState O) ⊤ ⊤
            (@Measure.dirac (OpState O) ⊤ (⟦(p, O.idTrans)⟧ : OpState O)) kT) kM {x} =
          O.prob p t m x := by
        rw [@Measure.bind_apply (OpState O) O.Outcome ⊤ ⊤ _ kM _ hmeas kM.measurable.aemeasurable,
          @Measure.lintegral_bind (OpState O) (OpState O) ⊤ ⊤ _ kT _ kT.measurable.aemeasurable
            (kM.measurable_coe hmeas).aemeasurable,
          @lintegral_dirac' (OpState O) ⊤ _ _ (fun _ _ => trivial)]
        have hdirT : kT (⟦(p, O.idTrans)⟧ : OpState O) =
            @Measure.dirac (OpState O) ⊤ (⟦(p, O.compTrans t O.idTrans)⟧ : OpState O) :=
          @Kernel.deterministic_apply (OpState O) (OpState O) ⊤ ⊤ (opStateStep O t) hmT _
        rw [hdirT, @lintegral_dirac' (OpState O) ⊤ _ _ (fun _ _ => trivial)]
        change (O.prob p (O.compTrans t O.idTrans) m).toMeasure {x} = O.prob p t m x
        rw [O.id_comp, PMF.toMeasure_apply_singleton _ _ hmeas]
      exact hlhs }

/-- Applying `operationalQuotientModel O`'s transformation kernel returns the Dirac mass at
`opStateStep O t q`. -/
theorem operationalQuotientModel_trans_apply (O : OperationalCircuitTheory) (t : O.Trans)
    (q : OpState O) :
    @OntologicalModel.trans O (OpState O) ⊤ (operationalQuotientModel O) t q =
      @Measure.dirac (OpState O) ⊤ (opStateStep O t q) :=
  @Kernel.deterministic_apply (OpState O) (OpState O) ⊤ ⊤ (opStateStep O t)
    (measurable_opStateStep O t) q

/-- `operationalQuotientModel O` is unital (`τ(I) = Kernel.id`). -/
theorem operationalQuotientModel_isUnital (O : OperationalCircuitTheory) :
    @OntologicalModel.IsUnital O (OpState O) ⊤ (operationalQuotientModel O) := by
  let _ : MeasurableSpace (OpState O) := ⊤
  ext q s hs
  rw [Kernel.id_apply, operationalQuotientModel_trans_apply]
  refine Quotient.inductionOn q fun ⟨p, t₀⟩ => ?_
  simp only [opStateStep_mk, O.comp_id]

/-- Every transformation in `operationalQuotientModel O` is deterministic. -/
theorem operationalQuotientModel_deterministic (O : OperationalCircuitTheory) (t : O.Trans) :
    @OntologicalModel.IsDeterministicKernel (OpState O) ⊤
      (@OntologicalModel.trans O (OpState O) ⊤ (operationalQuotientModel O) t) :=
  ⟨opStateStep O t, measurable_opStateStep O t, operationalQuotientModel_trans_apply O t⟩

/-- `operationalQuotientModel O` satisfies all three broad noncontextuality equivalences
(`main.tex:277, 282, 285`). -/
theorem operationalQuotientModel_isNCOM (O : OperationalCircuitTheory) :
    @OntologicalModel.IsNCOM O (OpState O) ⊤ (operationalQuotientModel O) := by
  let _ : MeasurableSpace (OpState O) := ⊤
  let _ : MeasurableSpace O.Outcome := ⊤
  refine ⟨?_, ?_, ?_⟩
  · intro p₁ p₂
    constructor
    · intro h
      have hq : (⟦(p₁, O.idTrans)⟧ : OpState O) = ⟦(p₂, O.idTrans)⟧ :=
        Quotient.sound fun tPost m x => by
          dsimp only
          rw [O.id_comp]
          exact h tPost m x
      change Measure.dirac (⟦(p₁, O.idTrans)⟧ : OpState O) = Measure.dirac ⟦(p₂, O.idTrans)⟧
      rw [hq]
    · intro h t m x
      rw [← (operationalQuotientModel O).reproduces p₁ t m x,
        ← (operationalQuotientModel O).reproduces p₂ t m x, h]
  · intro t₁ t₂
    constructor
    · intro h
      ext q s hs
      rw [operationalQuotientModel_trans_apply, operationalQuotientModel_trans_apply]
      refine Quotient.inductionOn q fun ⟨p, tPre⟩ => ?_
      have hq : (⟦(p, O.compTrans t₁ tPre)⟧ : OpState O) = ⟦(p, O.compTrans t₂ tPre)⟧ :=
        Quotient.sound fun tPost m x => h p tPre tPost m x
      simp only [opStateStep_mk, hq]
    · intro h p tPre tPost m x
      rw [← (operationalQuotientModel O).reproduces p _ m x,
        ← (operationalQuotientModel O).reproduces p _ m x,
        (operationalQuotientModel O).comp_trans, (operationalQuotientModel O).comp_trans,
        (operationalQuotientModel O).comp_trans, (operationalQuotientModel O).comp_trans, h]
  · intro m₁ m₂
    constructor
    · intro h
      ext q s hs
      refine Quotient.inductionOn q fun ⟨p, t₀⟩ => ?_
      have hpmf : O.prob p t₀ m₁ = O.prob p t₀ m₂ := by
        ext x
        exact h p t₀ x
      change (O.prob p t₀ m₁).toMeasure s = (O.prob p t₀ m₂).toMeasure s
      rw [hpmf]
    · intro h p t x
      rw [← (operationalQuotientModel O).reproduces p t m₁ x,
        ← (operationalQuotientModel O).reproduces p t m₂ x, h]

/-- Every operational circuit theory admits a unital NCOM on a `[MeasurableSingletonClass]`
space. -/
theorem every_theory_isUnitalOntologicallyNoncontextual (O : OperationalCircuitTheory) :
    IsUnitalOntologicallyNoncontextual O :=
  ⟨OpState O, ⊤, @MeasurableSingletonClass.mk (OpState O) ⊤ (fun _ => trivial),
    operationalQuotientModel O,
    operationalQuotientModel_isNCOM O, operationalQuotientModel_isUnital O⟩

/-- Every quantum circuit theory over any gate set `B` is ontologically noncontextual under
Definition 1 (`main.tex:288-289`). -/
theorem every_quantumCircuit_isOntologicallyNoncontextual (n : ℕ) (B : Set (Σ k, Gate k)) :
    IsOntologicallyNoncontextual (quantumCircuitTheory n B) :=
  ⟨OpState _, ⊤, operationalQuotientModel _, operationalQuotientModel_isNCOM _⟩

/-- **Unconditional universal noncontextuality under Definition 2 (`main.tex:292-293`)**:
every `Cslib.Quantum.UniformCircuitFamily` is ontologically noncontextual (already with `N = 0`),
even via a unital, compositional, deterministic NCOM. -/
theorem every_uniformCircuitFamily_isOntologicallyNoncontextual (F : UniformCircuitFamily) :
    IsOntologicallyNoncontextualAlgorithm F :=
  ⟨0, fun n _ => every_quantumCircuit_isOntologicallyNoncontextual (F.width n) uniformGateSet⟩

/-! ### Construction 2: Beltrametti–Bugajski pure-state NCOM on `(PureState n, borel _)` -/

/-- Complex Householder unitary lemma: for any two unit vectors `u, v` in `EuclideanSpace ℂ ι`,
there exists a unitary matrix `U ∈ unitaryGroup ι ℂ` mapping `u` to `v`. -/
theorem exists_unitary_map_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : EuclideanSpace ℂ ι) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ U : unitaryGroup ι ℂ, unitaryEquiv U u = v := by
  let z : ℂ := inner ℂ u v
  let c : ℂ := if z = 0 then 1 else star z / (‖z‖ : ℂ)
  have hc_norm : ‖c‖ = 1 := by
    by_cases hz : z = 0
    · simp [c, hz]
    · simp [c, hz]
  have hc_mul : star c * c = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm]
    norm_num
  have hc_mul' : c * star c = 1 := by rw [mul_comm, hc_mul]
  let w : EuclideanSpace ℂ ι := c • v
  have hw_norm : ‖w‖ = 1 := by rw [norm_smul, hc_norm, hv, one_mul]
  have huw : inner ℂ u w = (‖z‖ : ℂ) := by
    simp only [w, inner_smul_right]
    by_cases hz : z = 0
    · simp [c, hz, z]
    · simp only [c, hz, ite_false]
      change (star z / (‖z‖ : ℂ)) * z = (‖z‖ : ℂ)
      rw [div_mul_eq_mul_div, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, sq]
      push_cast
      have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      exact mul_div_cancel_right₀ _ hnz
  have hwu : inner ℂ w u = (‖z‖ : ℂ) := by
    rw [← inner_conj_symm, huw, Complex.conj_ofReal]
  by_cases heq : u = w
  · refine ⟨⟨star c • (1 : Matrix ι ι ℂ), ?_⟩, ?_⟩
    · rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_smul, conjTranspose_one,
        star_star, smul_mul_smul_comm, mul_one, hc_mul', one_smul]
    · ext i
      simp only [unitaryEquiv_apply, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
      rw [heq]
      simp only [w, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, hc_mul, one_mul]
  · let d : EuclideanSpace ℂ ι := u - w
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr heq
    have hd_norm_pos : (0 : ℝ) < ‖d‖ ^ 2 := by positivity
    have hd_sq_inner : (‖d‖ ^ 2 : ℂ) = 2 * (1 - (‖z‖ : ℂ)) := by
      have h1 : inner ℂ d d = (‖d‖ ^ 2 : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; rfl
      rw [← h1]
      simp only [d, inner_sub_left, inner_sub_right]
      have huu : inner ℂ u u = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; norm_num
      have hww : inner ℂ w w = 1 := by rw [inner_self_eq_norm_sq_to_K, hw_norm]; norm_num
      rw [huu, hww, huw, hwu]
      ring
    have hdu : inner ℂ d u = 1 - (‖z‖ : ℂ) := by
      simp only [d, inner_sub_left]
      have huu : inner ℂ u u = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; norm_num
      rw [huu, hwu]
    have h1z_ne : (1 : ℂ) - (‖z‖ : ℂ) ≠ 0 := by
      intro h0
      have hd0 : (‖d‖ ^ 2 : ℂ) = 0 := by rw [hd_sq_inner, h0, mul_zero]
      have hd0' : ‖d‖ ^ 2 = 0 := Complex.ofReal_eq_zero.mp (by simpa using hd0)
      linarith
    let α : ℝ := 2 / ‖d‖ ^ 2
    let H : Matrix ι ι ℂ := 1 - (α : ℂ) • pureState d
    have hP_herm : (pureState d)ᴴ = pureState d := by
      ext i j
      simp only [conjTranspose_apply, pureState_apply, star_mul', star_star, mul_comm]
    have hP_sq : pureState d * pureState d = ((‖d‖ ^ 2 : ℝ) : ℂ) • pureState d := by
      ext i j
      simp only [Matrix.mul_apply, pureState_apply, Matrix.smul_apply, smul_eq_mul,
        EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hnormk : ((‖d.ofLp k‖ ^ 2 : ℝ) : ℂ) = star (d.ofLp k) * d.ofLp k := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hnormk]
      ring
    have hH_herm : Hᴴ = H := by
      simp only [H, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hP_herm,
        Complex.star_def, Complex.conj_ofReal]
    have hH_sq : H * H = 1 := by
      have hα_mul : (α : ℂ) * ((‖d‖ ^ 2 : ℝ) : ℂ) = 2 := by
        have hne : ((‖d‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_norm_pos.ne'
        simp only [α, Complex.ofReal_div, Complex.ofReal_ofNat]
        exact div_mul_cancel₀ _ hne
      simp only [H, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hP_sq,
        smul_smul, hα_mul]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    let Umat : Matrix ι ι ℂ := star c • H
    have hUmem : Umat ∈ unitaryGroup ι ℂ := by
      rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
      simp only [Umat, conjTranspose_smul, star_star, hH_herm, smul_mul_smul_comm, hc_mul',
        hH_sq, one_smul]
    refine ⟨⟨Umat, hUmem⟩, ?_⟩
    have hPu : pureState d *ᵥ u.ofLp = (inner ℂ d u) • d.ofLp := by
      ext i
      simp only [Matrix.mulVec, dotProduct, pureState_apply, Pi.smul_apply, smul_eq_mul,
        PiLp.inner_apply, RCLike.inner_apply, ← Complex.star_def]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hHu : H *ᵥ u.ofLp = w.ofLp := by
      ext i
      simp only [H, sub_mulVec, one_mulVec, smul_mulVec, hPu, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, hdu]
      have hα_val : (α : ℂ) * (1 - (‖z‖ : ℂ)) = 1 := by
        have hαc : (α : ℂ) = 2 / (2 * (1 - (‖z‖ : ℂ))) := by
          simp only [α, Complex.ofReal_div, Complex.ofReal_ofNat]
          rw [← hd_sq_inner]
          push_cast
          rfl
        rw [hαc]
        field_simp [h1z_ne]
      rw [← mul_assoc, hα_val, one_mul]
      simp [d]
    ext i
    simp only [unitaryEquiv_apply, Umat, smul_mulVec, hHu, Pi.smul_apply, smul_eq_mul]
    simp only [w, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, hc_mul, one_mul]

/-- Pure-state tomography lemma: two unit vectors yielding identical measurement statistics
under all unitaries define the exact same rank-1 density matrix `|ψ₁⟩⟨ψ₁| = |ψ₂⟩⟨ψ₂|`. -/
theorem pureState_eq_of_forall_unitary_diagProb_eq {n : ℕ} {ψ₁ ψ₂ : Qubits n}
    (h₁ : ‖ψ₁‖ = 1) (h₂ : ‖ψ₂‖ = 1)
    (h : ∀ (U : unitaryGroup (Fin n → Bool) ℂ) (y : Fin n → Bool),
      ‖(unitaryEquiv U ψ₁).ofLp y‖ ^ 2 = ‖(unitaryEquiv U ψ₂).ofLp y‖ ^ 2) :
    pureState ψ₁ = pureState ψ₂ := by
  let x₀ : Fin n → Bool := fun _ => false
  obtain ⟨U, hU⟩ := exists_unitary_map_unit ψ₁ (ket x₀) h₁ (norm_ket x₀)
  have hprob0 : ‖(unitaryEquiv U ψ₂).ofLp x₀‖ ^ 2 = 1 := by
    rw [← h U x₀, hU, ket_apply, ite_eq_left rfl, norm_one, one_pow]
  have hnorm_sum : ∑ y : Fin n → Bool, ‖(unitaryEquiv U ψ₂).ofLp y‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, (unitaryEquiv U).norm_map, h₂, one_pow]
  have hrest : ∑ y ∈ Finset.univ.erase x₀, ‖(unitaryEquiv U ψ₂).ofLp y‖ ^ 2 = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun y : Fin n → Bool => ‖(unitaryEquiv U ψ₂).ofLp y‖ ^ 2) (Finset.mem_univ x₀)
    linarith
  have hzero : ∀ y : Fin n → Bool, y ≠ x₀ → (unitaryEquiv U ψ₂).ofLp y = 0 := fun y hy => by
    have hsq : ‖(unitaryEquiv U ψ₂).ofLp y‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hrest y
        (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  let c : ℂ := (unitaryEquiv U ψ₂).ofLp x₀
  have hc_norm : ‖c‖ = 1 := by
    have hnn : 0 ≤ ‖c‖ := norm_nonneg c
    nlinarith [hprob0]
  have hUeq : unitaryEquiv U ψ₂ = c • unitaryEquiv U ψ₁ := by
    rw [hU]
    ext y
    by_cases hy : y = x₀
    · subst hy
      simp [c, ket_apply]
    · simp [hzero y hy, ket_apply, hy]
  have hψeq : ψ₂ = c • ψ₁ := by
    apply (unitaryEquiv U).injective
    rw [map_smul, hUeq]
  rw [hψeq, pureState_smul_of_norm_eq_one c hc_norm ψ₁]

private lemma outcomePMF_toMeasure_apply {n : ℕ} (M : SubsetMeas n) (ρ : PureState n)
    (s : Set (List Bool)) [DecidablePred (fun z : Fin n → Bool => List.ofFn (z ∘ M.wires) ∈ s)] :
    @MeasureTheory.Measure.toOuterMeasure (List Bool) ⊤
      (@PMF.toMeasure (List Bool) ⊤ (M.outcomePMF ρ)) s =
      ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => List.ofFn (z ∘ M.wires) ∈ s),
        ENNReal.ofReal (PureState.diagProb ρ z) := by
  classical
  let _ : MeasurableSpace (List Bool) := ⊤
  change (M.outcomePMF ρ).toMeasure s = _
  rw [PMF.toMeasure_apply_eq_tsum (M.outcomePMF ρ) s]
  have hmap : ∀ y : List Bool, M.outcomePMF ρ y =
      ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => List.ofFn (z ∘ M.wires) = y),
        ENNReal.ofReal (PureState.diagProb ρ z) := fun y => by
    rw [SubsetMeas.outcomePMF_apply]
    have hprob : M.outcomeProb ρ y =
        ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => List.ofFn (z ∘ M.wires) = y),
          PureState.diagProb ρ z := by
      rcases ρ.2 with ⟨ψ, hψ, hρ⟩
      have hρeq : ρ = PureState.ofUnit ψ hψ :=
        Subtype.ext (hρ.trans (PureState.val_ofUnit ψ hψ).symm)
      rw [hρeq, SubsetMeas.outcomeProb_ofUnit]
      refine Finset.sum_congr rfl fun z _ => (PureState.diagProb_ofUnit ψ hψ z).symm
    rw [hprob, ENNReal.ofReal_sum_of_nonneg (fun z _ => PureState.diagProb_nonneg ρ z)]
  let img : Finset (List Bool) :=
    (Finset.univ.filter (fun z : Fin n → Bool => List.ofFn (z ∘ M.wires) ∈ s)).image
      (fun z : Fin n → Bool => List.ofFn (z ∘ M.wires))
  have htsum : ∑' y : List Bool, s.indicator (M.outcomePMF ρ) y =
      ∑ y ∈ img, M.outcomePMF ρ y := by
    rw [tsum_eq_sum (s := img)]
    · refine Finset.sum_congr rfl fun y hy => ?_
      rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
      exact Set.indicator_of_mem (Finset.mem_filter.mp hz).2 _
    · intro y hy
      by_cases hys : y ∈ s
      · rw [Set.indicator_of_mem hys, hmap]
        refine Finset.sum_eq_zero fun z hz => ?_
        exfalso
        apply hy
        exact Finset.mem_image.mpr
          ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2 ▸ hys⟩,
            (Finset.mem_filter.mp hz).2⟩
      · exact Set.indicator_of_notMem hys _
  rw [htsum]
  simp_rw [hmap]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, img,
      Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨z', hz', rfl⟩, hyz⟩
      rw [hyz]
      exact hz'
    · intro hz
      exact ⟨List.ofFn (z ∘ M.wires), ⟨z, hz, rfl⟩, rfl⟩
  · intro y₁ _ y₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- The canonical Borel σ-algebra `borel (PureState n)` has measurable singletons since
`PureState n` is a `T1Space` subtype of `Matrix (Fin n → Bool) (Fin n → Bool) ℂ`. -/
theorem measurableSingletonClass_borel_pureState (n : ℕ) :
    @MeasurableSingletonClass (PureState n) (borel (PureState n)) := by
  let _ : MeasurableSpace (PureState n) := borel (PureState n)
  have _ : BorelSpace (PureState n) := ⟨rfl⟩
  infer_instance

private lemma measurable_outcomePMF_toMeasure {n : ℕ} (M : SubsetMeas n) :
    @Measurable (PureState n) (@Measure (List Bool) ⊤) (borel (PureState n))
      (@Measure.instMeasurableSpace (List Bool) ⊤)
      (fun ρ => @PMF.toMeasure (List Bool) ⊤ (M.outcomePMF ρ)) := by
  classical
  let _ : MeasurableSpace (PureState n) := borel (PureState n)
  have _ : BorelSpace (PureState n) := ⟨rfl⟩
  let _ : MeasurableSpace (List Bool) := ⊤
  refine Measure.measurable_of_measurable_coe _ fun s _ => ?_
  have heq : (fun ρ : PureState n => (M.outcomePMF ρ).toMeasure s) =
      fun ρ => ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool =>
        List.ofFn (z ∘ M.wires) ∈ s), ENNReal.ofReal (PureState.diagProb ρ z) :=
    funext fun ρ => outcomePMF_toMeasure_apply M ρ s
  rw [heq]
  have hcont : Continuous (fun ρ : PureState n =>
      ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool =>
        List.ofFn (z ∘ M.wires) ∈ s), ENNReal.ofReal (PureState.diagProb ρ z)) := by
    classical
    refine Finset.induction_on
      (Finset.univ.filter (fun z : Fin n → Bool => List.ofFn (z ∘ M.wires) ∈ s))
      (by simpa using continuous_const) (fun a t hat ih => ?_)
    have hstep : (fun ρ : PureState n =>
        ∑ z ∈ insert a t, ENNReal.ofReal (PureState.diagProb ρ z)) =
        fun ρ => ENNReal.ofReal (PureState.diagProb ρ a) +
          ∑ z ∈ t, ENNReal.ofReal (PureState.diagProb ρ z) :=
      funext fun ρ => Finset.sum_insert hat
    rw [hstep]
    exact (ENNReal.continuous_ofReal.comp (PureState.continuous_diagProb a)).add ih
  exact hcont.measurable

/-- **Beltrametti–Bugajski pure-state ontological model** on the canonical Borel space
`(PureState n, borel (PureState n))` for `fullQuantumCircuitTheory n`: preparations are Dirac
masses `δ_ρ`, circuits act deterministically by unitary conjugation `ρ ↦ U ρ U†`, and
measurements act by Born's rule `Tr((|y⟩⟨y| ⊗ I) ρ)`. -/
noncomputable def beltramettiBugajskiModel (n : ℕ) :
    @OntologicalModel (fullQuantumCircuitTheory n) (PureState n) (borel (PureState n)) :=
  let _ : MeasurableSpace (PureState n) := borel (PureState n)
  let _ : MeasurableSpace (List Bool) := ⊤
  { prep := fun (ρ : PureState n) => @Measure.dirac (PureState n) (borel (PureState n)) ρ
    isProb_prep := fun (ρ : PureState n) =>
      @Measure.dirac.isProbabilityMeasure (PureState n) (borel (PureState n)) ρ
    trans := fun (C : Circuit n) =>
      @Kernel.deterministic (PureState n) (PureState n) (borel (PureState n))
        (borel (PureState n)) (PureState.evolve C.matrix)
        (PureState.continuous_evolve C.matrix).borel_measurable
    isMarkov_trans := fun (C : Circuit n) => ⟨fun ρ => by
      rw [@Kernel.deterministic_apply (PureState n) (PureState n) (borel (PureState n))
        (borel (PureState n)) (PureState.evolve C.matrix)
        (PureState.continuous_evolve C.matrix).borel_measurable ρ]
      exact @Measure.dirac.isProbabilityMeasure (PureState n) (borel (PureState n)) _⟩
    comp_trans := fun (C₂ C₁ : Circuit n) => by
      ext ρ s hs
      have hm1 := (PureState.continuous_evolve C₁.matrix).borel_measurable
      have hm2 := (PureState.continuous_evolve C₂.matrix).borel_measurable
      have hm12 := (PureState.continuous_evolve (Circuit.matrix (C₁ ++ C₂))).borel_measurable
      change (@Kernel.deterministic (PureState n) (PureState n) (borel _) (borel _)
        (PureState.evolve (Circuit.matrix (C₁ ++ C₂))) hm12 ρ) s = _
      rw [Kernel.comp_apply' _ _ _ hs,
        @Kernel.deterministic_apply (PureState n) (PureState n) (borel _) (borel _) _ hm12 ρ,
        @Kernel.deterministic_apply (PureState n) (PureState n) (borel _) (borel _) _ hm1 ρ]
      have hmeas2 : Measurable (fun ρ' : PureState n =>
          (@Kernel.deterministic (PureState n) (PureState n) (borel _) (borel _)
            (PureState.evolve C₂.matrix) hm2 ρ') s) :=
        Kernel.measurable_coe _ hs
      rw [lintegral_dirac' _ hmeas2,
        @Kernel.deterministic_apply (PureState n) (PureState n) (borel _) (borel _) _ hm2 _,
        Circuit.matrix_append, PureState.evolve_mul]
    meas := fun (M : SubsetMeas n) =>
      @Kernel.mk (PureState n) (List Bool) (borel (PureState n)) ⊤
        (fun ρ => @PMF.toMeasure (List Bool) ⊤ (M.outcomePMF ρ))
        (measurable_outcomePMF_toMeasure M)
    isMarkov_meas := fun (M : SubsetMeas n) => ⟨fun ρ => by
      change @IsProbabilityMeasure (List Bool) ⊤ (@PMF.toMeasure (List Bool) ⊤ (M.outcomePMF ρ))
      infer_instance⟩
    reproduces := fun (ρ : PureState n) (C : Circuit n) (M : SubsetMeas n) (x : List Bool) => by
      have hmeas : @MeasurableSet (List Bool) ⊤ {x} := trivial
      have hmC := (PureState.continuous_evolve C.matrix).borel_measurable
      let kT : Kernel (PureState n) (PureState n) :=
        @Kernel.deterministic (PureState n) (PureState n) (borel _) (borel _)
          (PureState.evolve C.matrix) hmC
      let kM : Kernel (PureState n) (List Bool) :=
        @Kernel.mk (PureState n) (List Bool) (borel (PureState n)) ⊤
          (fun ρ' => @PMF.toMeasure (List Bool) ⊤ (M.outcomePMF ρ'))
          (measurable_outcomePMF_toMeasure M)
      have hmeasInt : Measurable (fun a : PureState n => ∫⁻ x₁, (kM x₁) {x} ∂kT a) := by
        simpa only [Kernel.comp_apply' _ _ _ hmeas] using Kernel.measurable_coe (kM ∘ₖ kT) hmeas
      have hlhs : ((Measure.dirac ρ).bind kT |>.bind kM) {x} =
          M.outcomePMF (PureState.evolve C.matrix ρ) x := by
        rw [Measure.bind_apply hmeas kM.measurable.aemeasurable,
          Measure.lintegral_bind kT.measurable.aemeasurable
            (kM.measurable_coe hmeas).aemeasurable,
          lintegral_dirac' _ hmeasInt]
        have hdir : kT ρ = Measure.dirac (PureState.evolve C.matrix ρ) :=
          @Kernel.deterministic_apply (PureState n) (PureState n) (borel _) (borel _) _ hmC ρ
        rw [hdir, lintegral_dirac' _ (kM.measurable_coe hmeas)]
        change (M.outcomePMF (PureState.evolve C.matrix ρ)).toMeasure {x} = _
        rw [PMF.toMeasure_apply_singleton _ _ hmeas]
      exact hlhs }

/-- Applying `beltramettiBugajskiModel n`'s transformation kernel returns the Dirac mass at
`PureState.evolve C.matrix ρ`. -/
theorem beltramettiBugajskiModel_trans_apply (n : ℕ) (C : Circuit n) (ρ : PureState n) :
    @OntologicalModel.trans (fullQuantumCircuitTheory n) (PureState n) (borel (PureState n))
      (beltramettiBugajskiModel n) C ρ =
      @Measure.dirac (PureState n) (borel (PureState n)) (PureState.evolve C.matrix ρ) :=
  @Kernel.deterministic_apply (PureState n) (PureState n) (borel _) (borel _)
    (PureState.evolve C.matrix) (PureState.continuous_evolve C.matrix).borel_measurable ρ

/-- `beltramettiBugajskiModel n` is unital (`τ([]) = Kernel.id`). -/
theorem beltramettiBugajskiModel_isUnital (n : ℕ) :
    @OntologicalModel.IsUnital (fullQuantumCircuitTheory n) (PureState n) (borel (PureState n))
      (beltramettiBugajskiModel n) := by
  let _ : MeasurableSpace (PureState n) := borel (PureState n)
  ext ρ s hs
  change (@OntologicalModel.trans (fullQuantumCircuitTheory n) (PureState n)
    (borel (PureState n)) (beltramettiBugajskiModel n) ([] : Circuit n) ρ) s = _
  rw [Kernel.id_apply, beltramettiBugajskiModel_trans_apply, Circuit.matrix_nil,
    PureState.evolve_one]

/-- Every quantum circuit acts as a bijectively deterministic measurable equivalence on
`(PureState n, borel (PureState n))` in `beltramettiBugajskiModel n`. -/
theorem beltramettiBugajskiModel_bijectiveDeterministic (n : ℕ) (C : Circuit n) :
    @OntologicalModel.IsBijectiveDeterministicKernel (PureState n) (borel (PureState n))
      (@OntologicalModel.trans (fullQuantumCircuitTheory n) (PureState n) (borel (PureState n))
        (beltramettiBugajskiModel n) C) := by
  let _ : MeasurableSpace (PureState n) := borel (PureState n)
  refine ⟨{
    toFun := PureState.evolve C.matrix
    invFun := PureState.evolve C.matrix⁻¹
    left_inv := fun ρ => by rw [← PureState.evolve_mul, inv_mul_cancel, PureState.evolve_one]
    right_inv := fun ρ => by rw [← PureState.evolve_mul, mul_inv_cancel, PureState.evolve_one]
    measurable_toFun := (PureState.continuous_evolve C.matrix).borel_measurable
    measurable_invFun := (PureState.continuous_evolve C.matrix⁻¹).borel_measurable
  }, beltramettiBugajskiModel_trans_apply n C⟩

private lemma fullMeas_outcomePMF_eq_diagProb {n : ℕ} (ρ : PureState n) (y : Fin n → Bool) :
    (SubsetMeas.full n).outcomePMF ρ (List.ofFn y) = ENNReal.ofReal (PureState.diagProb ρ y) := by
  classical
  rw [SubsetMeas.outcomePMF_apply]
  congr 1
  rcases ρ.2 with ⟨ψ, hψ, hρ⟩
  have hρeq : ρ = PureState.ofUnit ψ hψ := Subtype.ext (hρ.trans (PureState.val_ofUnit ψ hψ).symm)
  rw [hρeq, SubsetMeas.outcomeProb_ofUnit, PureState.diagProb_ofUnit]
  have hfilt : Finset.univ.filter (fun z : Fin n → Bool =>
      List.ofFn (z ∘ (SubsetMeas.full n).wires) = List.ofFn y) = {y} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      have h' : List.ofFn z = List.ofFn y := h
      exact List.ofFn_injective h'
    · intro h
      subst h
      rfl
  rw [hfilt, Finset.sum_singleton]

private lemma singleUnitaryCircuit_matrix {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ) :
    Circuit.matrix ([⟨n, U, Function.Embedding.refl (Fin n)⟩] : Circuit n) = U := by
  simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix]
  apply Subtype.ext
  ext y x
  rw [place_apply]
  have hcond : ∀ j : Fin n, (¬∃ i : Fin n, Function.Embedding.refl (Fin n) i = j) → y j = x j :=
    fun j hj => False.elim (hj ⟨j, rfl⟩)
  rw [ite_eq_left hcond]
  rfl

/-- **Beltrametti–Bugajski NCOM theorem**: for every `n : ℕ`, `beltramettiBugajskiModel n` on the
canonical Borel space `(PureState n, borel (PureState n))` satisfies all three broad
noncontextuality equivalences (`main.tex:277, 282, 285`) of `fullQuantumCircuitTheory n`. -/
theorem beltramettiBugajskiModel_isNCOM (n : ℕ) :
    @OntologicalModel.IsNCOM (fullQuantumCircuitTheory n) (PureState n) (borel (PureState n))
      (beltramettiBugajskiModel n) := by
  let _ : MeasurableSpace (PureState n) := borel (PureState n)
  let _ : MeasurableSpace (List Bool) := ⊤
  refine ⟨?_, ?_, ?_⟩
  · intro (ρ₁ : PureState n) (ρ₂ : PureState n)
    constructor
    · intro h
      rcases ρ₁.2 with ⟨ψ₁, hψ₁, hρ₁⟩
      rcases ρ₂.2 with ⟨ψ₂, hψ₂, hρ₂⟩
      have hdiag : ∀ (U : unitaryGroup (Fin n → Bool) ℂ) (y : Fin n → Bool),
          ‖(unitaryEquiv U ψ₁).ofLp y‖ ^ 2 = ‖(unitaryEquiv U ψ₂).ofLp y‖ ^ 2 := fun U y => by
        let CU : Circuit n := [⟨n, U, Function.Embedding.refl (Fin n)⟩]
        have h0 : (SubsetMeas.full n).outcomePMF (PureState.evolve CU.matrix ρ₁) (List.ofFn y) =
            (SubsetMeas.full n).outcomePMF (PureState.evolve CU.matrix ρ₂) (List.ofFn y) :=
          h CU (SubsetMeas.full n) (List.ofFn y)
        rw [singleUnitaryCircuit_matrix, fullMeas_outcomePMF_eq_diagProb,
          fullMeas_outcomePMF_eq_diagProb] at h0
        have h1eq : ρ₁ = PureState.ofUnit ψ₁ hψ₁ :=
          Subtype.ext (hρ₁.trans (PureState.val_ofUnit ψ₁ hψ₁).symm)
        have h2eq : ρ₂ = PureState.ofUnit ψ₂ hψ₂ :=
          Subtype.ext (hρ₂.trans (PureState.val_ofUnit ψ₂ hψ₂).symm)
        rw [h1eq, h2eq, PureState.evolve_ofUnit, PureState.evolve_ofUnit,
          PureState.diagProb_ofUnit, PureState.diagProb_ofUnit] at h0
        exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp h0
      have heq : ρ₁ = ρ₂ := Subtype.ext (by
        rw [hρ₁, hρ₂]
        exact pureState_eq_of_forall_unitary_diagProb_eq hψ₁ hψ₂ hdiag)
      change @Measure.dirac (PureState n) (borel (PureState n)) ρ₁ =
        @Measure.dirac (PureState n) (borel (PureState n)) ρ₂
      rw [heq]
    · intro h C M x
      rw [← (beltramettiBugajskiModel n).reproduces ρ₁ C M x,
        ← (beltramettiBugajskiModel n).reproduces ρ₂ C M x, h]
  · intro C₁ C₂
    constructor
    · intro h
      ext ρ s hs
      have h1 : @OntologicalModel.trans (fullQuantumCircuitTheory n) (PureState n)
          (borel (PureState n)) (beltramettiBugajskiModel n) C₁ ρ =
          @Measure.dirac (PureState n) (borel (PureState n))
            (PureState.evolve (Circuit.matrix C₁) ρ) :=
        beltramettiBugajskiModel_trans_apply n C₁ ρ
      have h2 : @OntologicalModel.trans (fullQuantumCircuitTheory n) (PureState n)
          (borel (PureState n)) (beltramettiBugajskiModel n) C₂ ρ =
          @Measure.dirac (PureState n) (borel (PureState n))
            (PureState.evolve (Circuit.matrix C₂) ρ) :=
        beltramettiBugajskiModel_trans_apply n C₂ ρ
      rw [h1, h2]
      rcases ρ.2 with ⟨ψ, hψ, hρ⟩
      have hρeq : ρ = PureState.ofUnit ψ hψ :=
        Subtype.ext (hρ.trans (PureState.val_ofUnit ψ hψ).symm)
      have hdiag : ∀ (W : unitaryGroup (Fin n → Bool) ℂ) (y : Fin n → Bool),
          ‖(unitaryEquiv W (unitaryEquiv (Circuit.matrix C₁) ψ)).ofLp y‖ ^ 2 =
            ‖(unitaryEquiv W (unitaryEquiv (Circuit.matrix C₂) ψ)).ofLp y‖ ^ 2 := fun W y => by
        let CW : Circuit n := [⟨n, W, Function.Embedding.refl (Fin n)⟩]
        let C₁' : Circuit n := C₁
        let C₂' : Circuit n := C₂
        have h0 : (SubsetMeas.full n).outcomePMF
              (PureState.evolve (Circuit.matrix ((([] : Circuit n) ++ C₁') ++ CW)) ρ)
                (List.ofFn y) =
            (SubsetMeas.full n).outcomePMF
              (PureState.evolve (Circuit.matrix ((([] : Circuit n) ++ C₂') ++ CW)) ρ)
                (List.ofFn y) :=
          h ρ [] CW (SubsetMeas.full n) (List.ofFn y)
        rw [List.nil_append, List.nil_append, Circuit.matrix_append, Circuit.matrix_append,
          singleUnitaryCircuit_matrix, fullMeas_outcomePMF_eq_diagProb,
          fullMeas_outcomePMF_eq_diagProb, hρeq, PureState.evolve_ofUnit, PureState.evolve_ofUnit,
          PureState.diagProb_ofUnit, PureState.diagProb_ofUnit,
          unitaryEquiv_mul, unitaryEquiv_mul] at h0
        exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp h0
      have hev : PureState.evolve (Circuit.matrix C₁) ρ =
          PureState.evolve (Circuit.matrix C₂) ρ := by
        rw [hρeq, PureState.evolve_ofUnit, PureState.evolve_ofUnit]
        apply Subtype.ext
        rw [PureState.val_ofUnit, PureState.val_ofUnit]
        exact pureState_eq_of_forall_unitary_diagProb_eq
          (by rw [(unitaryEquiv (Circuit.matrix C₁)).norm_map, hψ])
          (by rw [(unitaryEquiv (Circuit.matrix C₂)).norm_map, hψ]) hdiag
      rw [hev]
    · intro h ρ Cpre Cpost M x
      rw [← (beltramettiBugajskiModel n).reproduces ρ _ M x,
        ← (beltramettiBugajskiModel n).reproduces ρ _ M x,
        (beltramettiBugajskiModel n).comp_trans, (beltramettiBugajskiModel n).comp_trans,
        (beltramettiBugajskiModel n).comp_trans, (beltramettiBugajskiModel n).comp_trans, h]
  · intro (M₁ : SubsetMeas n) (M₂ : SubsetMeas n)
    constructor
    · intro h
      refine @Kernel.ext (PureState n) (List Bool) (borel (PureState n)) ⊤ _ _ fun ρ => ?_
      refine @Measure.ext (List Bool) ⊤ _ _ fun s _ => ?_
      have hpmf : M₁.outcomePMF ρ = M₂.outcomePMF ρ := by
        ext x
        have h0 := h ρ [] x
        change M₁.outcomePMF (PureState.evolve (Circuit.matrix ([] : Circuit n)) ρ) x =
          M₂.outcomePMF (PureState.evolve (Circuit.matrix ([] : Circuit n)) ρ) x at h0
        simpa only [Circuit.matrix_nil, PureState.evolve_one] using h0
      change (M₁.outcomePMF ρ).toMeasure s = (M₂.outcomePMF ρ).toMeasure s
      rw [hpmf]
    · intro h ρ C x
      rw [← (beltramettiBugajskiModel n).reproduces ρ C M₁ x,
        ← (beltramettiBugajskiModel n).reproduces ρ C M₂ x, h]

/-! ### Consequence for the Literal Main Theorem (`main.tex:308-310`) -/

/-- **Collapse Equivalence for the Main Theorem (`main.tex:308-310`)**:
because every `UniformCircuitFamily` is unconditionally ontologically noncontextual under
Definition 2 (`every_uniformCircuitFamily_isOntologicallyNoncontextual`), the literal statement
of the Main Theorem (`MainClaim enc`) holds if and only if `BQP enc = BPP enc`. -/
theorem mainClaim_iff_BQP_eq_BPP {α : Type} (enc : α ↪ List Bool) :
    MainClaim enc ↔ BQP enc = BPP enc := by
  constructor
  · intro hMain
    by_contra hne
    have hnotSub : ¬ BQP enc ⊆ BPP enc := fun hsub =>
      hne (Set.Subset.antisymm hsub (BPP_subset_BQP (enc := enc)))
    rw [Set.not_subset] at hnotSub
    obtain ⟨A, hABQP, hAnBPP⟩ := hnotSub
    obtain ⟨F, hF⟩ := (mem_BQP (enc := enc)).mp hABQP
    exact hMain hne A hABQP hAnBPP F hF
      (every_uniformCircuitFamily_isOntologicallyNoncontextual F)
  · intro heq hne
    exact False.elim (hne heq)

/-- **Conditional Refutation of the Literal Main Theorem (`main.tex:308-310`)**:
under the paper's own hypothesis `BQP enc ≠ BPP enc`, the literal Main Theorem is false. -/
theorem not_mainClaim_of_BQP_ne_BPP {α : Type} (enc : α ↪ List Bool)
    (hsep : BQP enc ≠ BPP enc) : ¬ MainClaim enc :=
  mt (mainClaim_iff_BQP_eq_BPP enc).mp hsep

end Papers.arxiv_2112_00024
