module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bartosz Regula, "Tight constraints on probabilistic convertibility of quantum states",
arXiv:2112.11321 (v4), https://arxiv.org/abs/2112.11321 (Quantum 6, 817 (2022),
DOI: 10.22331/q-2022-09-22-817). Original paper copyright (c) 2021 Bartosz Regula, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Basic.ENNReal.Basic
public import Papers.arxiv_2112_11321.Channels
public import Papers.arxiv_2112_11321.Monotones
public import Papers.arxiv_2112_11321.Operations
public import Papers.arxiv_2112_11321.RobustnessDuality
public import TauCeti.Analysis.Matrix.Order

import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Topology.Instances.Matrix

/-!
# General Bounds on Achievable Conversion Probability (`arXiv:2112.11321v4`)

Formalization of Section 5.1 of Bartosz Regula, *"Tight constraints on probabilistic
convertibility of quantum states"* (`arXiv:2112.11321v4`, <https://arxiv.org/abs/2112.11321>),
proving general upper and lower bounds on the maximal exact conversion probability `P(ρ → ρ')`
under maximal resource-non-generating operations, under standard Lean axioms.

## Main declarations (`namespace Papers.arxiv_2112_11321`)

- `maxProb`, `maxProb_def`, `maxProb_nonneg`, `maxProb_le_one`, `le_maxProb_of_isFreeOp`,
  `maxProb_le_iff`, `exists_maxProb_eq` (Section 5.1, L1380–1382).
- `IsProbProgramFeasible`, `IsProbProgramAffFeasible`, `probProgram`, `probProgramAff`,
  `probProgram_zero_eq_one`, `probProgramAff_zero_eq_one`, `probProgram_antitone`,
  `probProgramAff_le_probProgram`, `exists_probProgram_eq`, `exists_probProgramAff_eq`
  (L1419–1423; `\label{eq:HPaff}`, L1437–1441).
- `min_one_div_le_maxProb` (Eq. 49, L1400–1414).
- `maxProb_le_probProgram`, `maxProb_le_probProgramAff` (Prop. 18,
  L1461–1491).
- `probProgram_le_maxProb`, `probProgramAff_le_maxProb` (Prop. 19,
  L1493–1523).
- `maxProb_bounds`, `maxProb_bounds_aff` (Thms. 16–17, L1427–1449).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ComplexOrder CStarAlgebra ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2112_11321

/-! ### Private Helpers -/

section Helpers

private lemma trace_re_eq_one {m : Type*} [Fintype m] {ρ : Matrix m m ℂ}
    (hρ : ρ.IsDensityMatrix) : ρ.trace.re = 1 := hρ.re_trace

private lemma hermTraceInner_one_left {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix m m ℂ) : Matrix.hermTraceInner 1 X = X.trace.re := by
  rw [Matrix.hermTraceInner_def, Matrix.one_mul]

private lemma hermTraceInner_le_of_le_left {m : Type*} [Fintype m]
    {A B X : Matrix m m ℂ} (hAB : A ≤ B) (hX : X.PosSemidef) :
    Matrix.hermTraceInner A X ≤ Matrix.hermTraceInner B X := by
  have h := (Matrix.le_iff.mp hAB).hermTraceInner_nonneg hX
  rw [Matrix.hermTraceInner_sub_left] at h; linarith

private lemma hermTraceInner_hsAdjoint_cp {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : Matrix m m ℂ →CP Matrix n n ℂ)
    (X : Matrix m m ℂ) (Y : Matrix n n ℂ) :
    Matrix.hermTraceInner (hsAdjoint Φ.toLinearMap Y) X = Matrix.hermTraceInner Y (Φ X) := by
  rw [Matrix.hermTraceInner_def, trace_mul_hsAdjoint, Matrix.hermTraceInner_def]; rfl

private lemma continuous_hermTraceInner_left {m : Type*} [Fintype m] (B : Matrix m m ℂ) :
    Continuous (fun A : Matrix m m ℂ ↦ Matrix.hermTraceInner A B) :=
  LinearMap.continuous_of_finiteDimensional
    ⟨⟨fun A ↦ Matrix.hermTraceInner A B, fun A₁ A₂ ↦ Matrix.hermTraceInner_add_left A₁ A₂ B⟩,
      fun r A ↦ Matrix.hermTraceInner_smul_left r A B⟩

private lemma hermTraceInner_suppProj_le_stateOverlap {m : Type*} [Fintype m] [DecidableEq m]
    {F : Set (Matrix m m ℂ)} {ρ σ : Matrix m m ℂ} (hσ : σ ∈ F) :
    ENNReal.ofReal (Matrix.hermTraceInner (suppProj ρ) σ) ≤ stateOverlap F ρ := by
  rw [stateOverlap_def]; exact le_iSup_of_le σ (le_iSup (fun _ : σ ∈ F ↦ _) hσ)

private def choiEval {m n : Type*} [Fintype m]
    (J : Matrix (m × n) (m × n) ℂ) (X : Matrix m m ℂ) : Matrix n n ℂ :=
  fun a b ↦ ∑ i : m, ∑ j : m, X i j * J (i, a) (j, b)

private lemma choiEval_choiMatrix {m n : Type*} [Fintype m] [DecidableEq m]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (X : Matrix m m ℂ) :
    choiEval (choiMatrix Φ) X = Φ X := by
  have hX : X = ∑ i : m, ∑ j : m, X i j • Matrix.single i j 1 := by
    ext a b; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  ext a b; conv_rhs => rw [hX]
  simp only [choiEval, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    choiMatrix_apply]

private lemma continuous_choiEval {m n : Type*} [Fintype m] (X : Matrix m m ℂ) :
    Continuous (fun J : Matrix (m × n) (m × n) ℂ ↦ choiEval J X) :=
  continuous_pi fun a ↦ continuous_pi fun b ↦
    continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul ((continuous_apply (j, b)).comp (continuous_apply (i, a)))

private lemma exists_cp_add {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ₁ Φ₂ : Matrix m m ℂ →CP Matrix n n ℂ) :
    ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ, ∀ X, Φ X = Φ₁ X + Φ₂ X := by
  refine ⟨⟨Φ₁.toLinearMap + Φ₂.toLinearMap, fun k M hM ↦ ?_⟩, fun _ ↦ rfl⟩
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro x
  have h1 := Matrix.nonneg_iff_posSemidef.mp
    (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp (Φ₁.map_cstarMatrix_nonneg' k M hM) x)
  have h2 := Matrix.nonneg_iff_posSemidef.mp
    (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp (Φ₂.map_cstarMatrix_nonneg' k M hM) x)
  rw [Matrix.nonneg_iff_posSemidef, show (∑ i : Fin k, ∑ j : Fin k,
        star (x i) * (M.map (Φ₁.toLinearMap + Φ₂.toLinearMap)) i j * x j) =
      (∑ i : Fin k, ∑ j : Fin k, star (x i) * (M.map Φ₁.toLinearMap) i j * x j) +
      (∑ i : Fin k, ∑ j : Fin k, star (x i) * (M.map Φ₂.toLinearMap) i j * x j) by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      change star (x i) * (Φ₁ (M i j) + Φ₂ (M i j)) * x j = _
      rw [Matrix.mul_add, Matrix.add_mul]; rfl]
  exact h1.add h2

private lemma isFreeOp_of_mapsTo_freeCone {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : ∀ σ ∈ F_in, σ.IsDensityMatrix) (hF_out : ∀ σ ∈ F_out, σ.IsDensityMatrix)
    {Φ : Matrix m m ℂ →CP Matrix n n ℂ} (hCPTNI : IsCPTNI Φ)
    (hmaps : ∀ σ ∈ F_in, Φ σ ∈ freeCone F_out) : IsFreeOp F_in F_out Φ :=
  isFreeOp_iff.mpr ⟨hCPTNI, fun σ hσ ↦ by
    obtain ⟨c, hc, σ', hσ', heq⟩ := mem_freeCone_iff.mp (hmaps σ hσ)
    have htr : (Φ σ).trace.re = c := by
      rw [heq, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
        trace_re_eq_one (hF_out σ' hσ'), mul_one]
    exact ⟨σ', hσ', c, hc, by
      linarith [hCPTNI.le_trace_of_posSemidef (hF_in σ hσ).posSemidef,
        trace_re_eq_one (hF_in σ hσ)], heq⟩⟩

private lemma mem_of_robustness_eq_one {m : Type*} [Fintype m] {F : Set (Matrix m m ℂ)}
    (hF : IsResourceSet F) (hne : F.Nonempty) {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix)
    (hrob : robustness F ρ = 1) : ρ ∈ F := by
  obtain ⟨σ, hσ, heq⟩ := exists_robustness_eq hF.1 hF.2 hne ρ
  obtain ⟨c, hc_nn, hceq, hle⟩ :=
    exists_le_of_rMax_lt_top (by rw [← heq, hrob]; exact ENNReal.one_lt_top)
  rw [(ENNReal.ofReal_eq_ofReal_iff hc_nn zero_le_one).mp
    (by rw [hceq, ← heq, hrob, ENNReal.ofReal_one]), one_smul] at hle
  have hdiff0 : σ - ρ = 0 := by
    by_contra hne0; have hpos := (Matrix.le_iff.mp hle).re_trace_pos_of_ne_zero hne0
    rw [Matrix.trace_sub, map_sub, (hF.isDensityMatrix hσ).re_trace, hρ.re_trace, sub_self] at hpos
    exact lt_irrefl 0 hpos
  rwa [← sub_eq_zero.mp hdiff0]

private lemma toReal_gt_one_of_gt_one {x : ℝ≥0∞} (h1 : 1 < x) (htop : x < ⊤) :
    1 < x.toReal ∧ ENNReal.ofReal x.toReal = x := by
  have heq : ENNReal.ofReal x.toReal = x := ENNReal.ofReal_toReal htop.ne
  have hge1 : 1 ≤ x.toReal := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
    (by rw [ENNReal.ofReal_one, heq]; exact h1.le)
  exact ⟨(ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans_le hge1)).mp
    (by rwa [ENNReal.ofReal_one, heq]), heq⟩

private lemma exists_stdRobustness_witness {n : Type*} [Fintype n] {F : Set (Matrix n n ℂ)}
    (hF : IsResourceSet F) (hne : F.Nonempty) {ρ' : Matrix n n ℂ}
    (h1 : 1 < stdRobustness F ρ') (hlt : stdRobustness F ρ' < ⊤) :
    1 < (stdRobustness F ρ').toReal ∧
      ENNReal.ofReal (stdRobustness F ρ').toReal = stdRobustness F ρ' ∧
      ∃ σ ∈ F, (stdRobustness F ρ').toReal • σ - ρ' ∈ freeCone F := by
  obtain ⟨hlam1, hlam_eq⟩ := toReal_gt_one_of_gt_one h1 hlt
  obtain ⟨σ, hσ, hstd_eq⟩ := exists_stdRobustness_eq hF.1 hF.2 hne ρ'
  obtain ⟨c, hc_nn, hc_eq, hdiff⟩ := exists_mem_of_rMaxFree_lt_top hF.1 hF.2 (hstd_eq ▸ hlt)
  exact ⟨hlam1, hlam_eq, σ, hσ, ((ENNReal.ofReal_eq_ofReal_iff hc_nn ENNReal.toReal_nonneg).mp
    (by rw [hc_eq, ← hstd_eq, hlam_eq])) ▸ hdiff⟩

private lemma isDensityMatrix_scaled_diff {n : Type*} [Fintype n] {ρ' σ : Matrix n n ℂ}
    (hρ' : ρ'.IsDensityMatrix) (hσ : σ.IsDensityMatrix) {lam : ℝ} (hlam : 1 < lam)
    (hpsd : (lam • σ - ρ').PosSemidef) : ((lam - 1)⁻¹ • (lam • σ - ρ')).IsDensityMatrix := by
  have hlam1 : 0 < lam - 1 := sub_pos.mpr hlam
  refine Matrix.isDensityMatrix_iff.mpr ⟨hpsd.smul (inv_nonneg.mpr hlam1.le), ?_⟩
  rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, hσ.trace, hρ'.trace,
    Complex.real_smul, Complex.real_smul, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_mul, inv_mul_cancel₀ hlam1.ne', Complex.ofReal_one]

private lemma smul_add_scaled_diff {n : Type*} {ρ' σ : Matrix n n ℂ} {lam a r : ℝ}
    (hlam : 1 < lam) :
    a • ρ' + ((lam - 1) * a + r) • ((lam - 1)⁻¹ • (lam • σ - ρ')) =
      (a * lam) • σ + (r * (lam - 1)⁻¹) • (lam • σ - ρ') := by
  have hne : lam - 1 ≠ 0 := (sub_pos.mpr hlam).ne'
  rw [add_smul, smul_smul, smul_smul, show (lam - 1) * a * (lam - 1)⁻¹ = a by field_simp [hne],
    smul_sub, smul_smul, ← add_assoc, add_sub_cancel, mul_comm a lam]

private lemma ofReal_le_top_mul_of_le {m : Type*} [Fintype m] {W Z σ : Matrix m m ℂ}
    (hWZ : W ≤ Z) (hσ : σ.PosSemidef) :
    ENNReal.ofReal (Matrix.hermTraceInner W σ) ≤
      (0 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Matrix.hermTraceInner Z σ) := by
  rw [ENNReal.inv_zero]
  rcases eq_or_ne (ENNReal.ofReal (Matrix.hermTraceInner Z σ)) 0 with h0 | hne
  · simp [nonpos_iff_eq_zero.mp ((ENNReal.ofReal_le_ofReal
      (hermTraceInner_le_of_le_left hWZ hσ)).trans_eq h0)]
  · rw [ENNReal.top_mul hne]; exact le_top

end Helpers

/-! ### 1. Maximal Exact Conversion Probability -/

section MaxProb

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Maximal exact probabilistic conversion probability `P(ρ → ρ')` under free operations
`IsFreeOp F_in F_out`. -/
noncomputable def maxProb (F_in : Set (Matrix m m ℂ)) (F_out : Set (Matrix n n ℂ))
    (ρ : Matrix m m ℂ) (ρ' : Matrix n n ℂ) : ℝ :=
  sSup {p : ℝ | 0 ≤ p ∧ ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ,
    IsFreeOp F_in F_out Φ ∧ Φ ρ = p • ρ'}

/-- Definitional unfolding of `maxProb`. -/
theorem maxProb_def (F_in : Set (Matrix m m ℂ)) (F_out : Set (Matrix n n ℂ))
    (ρ : Matrix m m ℂ) (ρ' : Matrix n n ℂ) :
    maxProb F_in F_out ρ ρ' = sSup {p : ℝ | 0 ≤ p ∧ ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ,
      IsFreeOp F_in F_out Φ ∧ Φ ρ = p • ρ'} := rfl

private lemma prob_le_one_of_isFreeOp {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    {p : ℝ} {Φ : Matrix m m ℂ →CP Matrix n n ℂ}
    (hΦ : IsFreeOp F_in F_out Φ) (heq : Φ ρ = p • ρ') : p ≤ 1 := by
  have hle := hΦ.isCPTNI.le_trace_of_posSemidef hρ.posSemidef
  rwa [heq, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, trace_re_eq_one hρ',
    mul_one, trace_re_eq_one hρ] at hle

/-- The maximal conversion probability is always nonnegative. -/
theorem maxProb_nonneg (F_in : Set (Matrix m m ℂ)) (F_out : Set (Matrix n n ℂ))
    (ρ : Matrix m m ℂ) (ρ' : Matrix n n ℂ) : 0 ≤ maxProb F_in F_out ρ ρ' :=
  Real.sSup_nonneg fun _ hp ↦ hp.1

/-- The maximal conversion probability between density matrices is at most `1`. -/
theorem maxProb_le_one {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix) :
    maxProb F_in F_out ρ ρ' ≤ 1 :=
  Real.sSup_le (fun _ ⟨_, _, hΦ, heq⟩ ↦ prob_le_one_of_isFreeOp hρ hρ' hΦ heq) zero_le_one

/-- Any exact free probabilistic conversion `Φ(ρ) = p • ρ'` with `0 ≤ p` lower-bounds `maxProb`. -/
theorem le_maxProb_of_isFreeOp {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    {p : ℝ} (hp : 0 ≤ p) {Φ : Matrix m m ℂ →CP Matrix n n ℂ}
    (hΦ : IsFreeOp F_in F_out Φ) (heq : Φ ρ = p • ρ') : p ≤ maxProb F_in F_out ρ ρ' :=
  le_csSup ⟨1, fun _ ⟨_, _, hΨ, hΨeq⟩ ↦ prob_le_one_of_isFreeOp hρ hρ' hΨ hΨeq⟩ ⟨hp, Φ, hΦ, heq⟩

/-- Upper-bound characterization of `maxProb` for nonnegative thresholds. -/
theorem maxProb_le_iff {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    {a : ℝ} (ha : 0 ≤ a) :
    maxProb F_in F_out ρ ρ' ≤ a ↔ ∀ p : ℝ, 0 ≤ p →
      (∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ, IsFreeOp F_in F_out Φ ∧ Φ ρ = p • ρ') → p ≤ a :=
  ⟨fun h _ hp ⟨_, hΦ, heq⟩ ↦ (le_maxProb_of_isFreeOp hρ hρ' hp hΦ heq).trans h,
   fun h ↦ Real.sSup_le (fun p ⟨hp, hex⟩ ↦ h p hp hex) ha⟩

/-- Attainment of `maxProb F_in F_out ρ ρ'` by a free operation when `F_out` is a nonempty
resource set. -/
theorem exists_maxProb_eq {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_out : IsResourceSet F_out) (hne : F_out.Nonempty)
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix) :
    ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ,
      IsFreeOp F_in F_out Φ ∧ Φ ρ = maxProb F_in F_out ρ ρ' • ρ' := by
  let K : Set (Matrix (m × n) (m × n) ℂ × ℝ) :=
    ({J | ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ, IsFreeOp F_in F_out Φ ∧ J = choiMatrix Φ} ×ˢ
      Set.Icc (0 : ℝ) 1) ∩ {x | choiEval x.1 ρ = x.2 • ρ'}
  have hK : IsCompact K :=
    ((isCompact_choiMatrix_isFreeOp (F_in := F_in) hF_out).prod isCompact_Icc).inter_right
      (isClosed_eq ((continuous_choiEval ρ).comp continuous_fst)
        (continuous_snd.smul continuous_const))
  obtain ⟨Φ₀, hΦ₀, hΦ₀_zero⟩ := IsFreeOp.zero (F_in := F_in) (F_out := F_out) hne
  obtain ⟨⟨J₀, p₀⟩, ⟨⟨⟨Φ, hΦ, hJ₀⟩, hp₀⟩, heval₀⟩, hmax⟩ := hK.exists_isMaxOn
    ⟨(choiMatrix Φ₀.toLinearMap, 0), ⟨⟨Φ₀, hΦ₀, rfl⟩, ⟨le_rfl, zero_le_one⟩⟩, by
      change choiEval (choiMatrix Φ₀.toLinearMap) ρ = (0 : ℝ) • ρ'
      rw [choiEval_choiMatrix]; change Φ₀ ρ = (0 : ℝ) • ρ'; rw [hΦ₀_zero, zero_smul]⟩
    continuous_snd.continuousOn
  dsimp only at hJ₀ hp₀
  have hΦρ : Φ ρ = p₀ • ρ' := by
    change choiEval J₀ ρ = p₀ • ρ' at heval₀; rw [hJ₀, choiEval_choiMatrix] at heval₀; exact heval₀
  have hp₀_eq : p₀ = maxProb F_in F_out ρ ρ' := le_antisymm
    (le_maxProb_of_isFreeOp hρ hρ' hp₀.1 hΦ hΦρ)
    ((maxProb_le_iff hρ hρ' hp₀.1).mpr fun p hp ⟨Ψ, hΨ, hΨρ⟩ ↦
      hmax (a := (choiMatrix Ψ.toLinearMap, p))
        ⟨⟨⟨Ψ, hΨ, rfl⟩, ⟨hp, prob_le_one_of_isFreeOp hρ hρ' hΨ hΨρ⟩⟩, by
          change choiEval (choiMatrix Ψ.toLinearMap) ρ = p • ρ'
          rw [choiEval_choiMatrix]; exact hΨρ⟩)
  exact ⟨Φ, hΦ, hp₀_eq ▸ hΦρ⟩

private lemma hermTraceInner_le_maxProb_of_twoTerm {F_in : Set (Matrix m m ℂ)}
    {F_out : Set (Matrix n n ℂ)} (hF_in : IsResourceSet F_in) (hF_out : IsResourceSet F_out)
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    {A₁ A₂ : Matrix m m ℂ} {B₂ : Matrix n n ℂ} (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef)
    (hA_le : A₁ + A₂ ≤ 1) (hB₂ : B₂.IsDensityMatrix) (hA₂ρ : Matrix.hermTraceInner A₂ ρ = 0)
    (hmaps : ∀ σ ∈ F_in, Matrix.hermTraceInner A₁ σ • ρ' +
      Matrix.hermTraceInner A₂ σ • B₂ ∈ freeCone F_out) :
    Matrix.hermTraceInner A₁ ρ ≤ maxProb F_in F_out ρ ρ' := by
  obtain ⟨Φ, hΦ_eq⟩ := exists_cp_add (measurePrepareCP A₁ ρ' hA₁ hρ'.posSemidef)
    (measurePrepareCP A₂ B₂ hA₂ hB₂.posSemidef)
  have hΦ_herm : ∀ X : Matrix m m ℂ, X.IsHermitian →
      Φ X = Matrix.hermTraceInner A₁ X • ρ' + Matrix.hermTraceInner A₂ X • B₂ := fun X hX ↦ by
    rw [hΦ_eq, measurePrepareCP_hermitian_apply A₁ ρ' hA₁ hρ'.posSemidef hX,
      measurePrepareCP_hermitian_apply A₂ B₂ hA₂ hB₂.posSemidef hX]
  have hCPTNI : IsCPTNI Φ := isCPTNI_iff.mpr fun X hX ↦ by
    rw [hΦ_herm X hX.isHermitian, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Complex.add_re, Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, trace_re_eq_one hρ', trace_re_eq_one hB₂, mul_one, mul_one,
      ← Matrix.hermTraceInner_add_left, ← hermTraceInner_one_left X]
    exact hermTraceInner_le_of_le_left hA_le hX
  exact le_maxProb_of_isFreeOp hρ hρ' (hA₁.hermTraceInner_nonneg hρ.posSemidef)
    (isFreeOp_of_mapsTo_freeCone hF_in.1 hF_out.1 hCPTNI fun σ hσ ↦ by
      rw [hΦ_herm σ (hF_in.isDensityMatrix hσ).isHermitian]; exact hmaps σ hσ)
    (by rw [hΦ_herm ρ hρ.isHermitian, hA₂ρ, zero_smul, add_zero])

end MaxProb

/-! ### 2. Optimization Programs `probProgram` and `probProgramAff` -/

section ProbPrograms

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Feasibility predicate for the probability optimization program `probProgram F ρ t`. -/
def IsProbProgramFeasible (F : Set (Matrix m m ℂ)) (ρ : Matrix m m ℂ) (t : ℝ≥0∞)
    (W Z : Matrix m m ℂ) : Prop :=
  0 ≤ W ∧ W ≤ Z ∧ Z ≤ 1 ∧ Matrix.hermTraceInner W ρ = Matrix.hermTraceInner Z ρ ∧
    ∀ σ ∈ F, ENNReal.ofReal (Matrix.hermTraceInner W σ) ≤
      t⁻¹ * ENNReal.ofReal (Matrix.hermTraceInner Z σ)

/-- Definitional unfolding of `IsProbProgramFeasible`. -/
theorem isProbProgramFeasible_def (F : Set (Matrix m m ℂ)) (ρ : Matrix m m ℂ) (t : ℝ≥0∞)
    (W Z : Matrix m m ℂ) : IsProbProgramFeasible F ρ t W Z = (0 ≤ W ∧ W ≤ Z ∧ Z ≤ 1 ∧
      Matrix.hermTraceInner W ρ = Matrix.hermTraceInner Z ρ ∧
      ∀ σ ∈ F, ENNReal.ofReal (Matrix.hermTraceInner W σ) ≤
        t⁻¹ * ENNReal.ofReal (Matrix.hermTraceInner Z σ)) := rfl

/-- Characterization of `IsProbProgramFeasible`. -/
theorem isProbProgramFeasible_iff {F : Set (Matrix m m ℂ)} {ρ : Matrix m m ℂ} {t : ℝ≥0∞}
    {W Z : Matrix m m ℂ} : IsProbProgramFeasible F ρ t W Z ↔ 0 ≤ W ∧ W ≤ Z ∧ Z ≤ 1 ∧
      Matrix.hermTraceInner W ρ = Matrix.hermTraceInner Z ρ ∧
      ∀ σ ∈ F, ENNReal.ofReal (Matrix.hermTraceInner W σ) ≤
        t⁻¹ * ENNReal.ofReal (Matrix.hermTraceInner Z σ) := Iff.rfl

/-- Feasibility predicate for the affine probability optimization program `probProgramAff F ρ t`. -/
def IsProbProgramAffFeasible (F : Set (Matrix m m ℂ)) (ρ : Matrix m m ℂ) (t : ℝ≥0∞)
    (W Z : Matrix m m ℂ) : Prop :=
  0 ≤ W ∧ W ≤ Z ∧ Z ≤ 1 ∧ Matrix.hermTraceInner W ρ = Matrix.hermTraceInner Z ρ ∧
    (t ≠ 0 → ∀ σ ∈ F, ENNReal.ofReal (Matrix.hermTraceInner W σ) =
      t⁻¹ * ENNReal.ofReal (Matrix.hermTraceInner Z σ))

/-- Definitional unfolding of `IsProbProgramAffFeasible`. -/
theorem isProbProgramAffFeasible_def (F : Set (Matrix m m ℂ)) (ρ : Matrix m m ℂ) (t : ℝ≥0∞)
    (W Z : Matrix m m ℂ) : IsProbProgramAffFeasible F ρ t W Z = (0 ≤ W ∧ W ≤ Z ∧ Z ≤ 1 ∧
      Matrix.hermTraceInner W ρ = Matrix.hermTraceInner Z ρ ∧
      (t ≠ 0 → ∀ σ ∈ F, ENNReal.ofReal (Matrix.hermTraceInner W σ) =
        t⁻¹ * ENNReal.ofReal (Matrix.hermTraceInner Z σ))) := rfl

/-- Characterization of `IsProbProgramAffFeasible`. -/
theorem isProbProgramAffFeasible_iff {F : Set (Matrix m m ℂ)} {ρ : Matrix m m ℂ} {t : ℝ≥0∞}
    {W Z : Matrix m m ℂ} : IsProbProgramAffFeasible F ρ t W Z ↔ 0 ≤ W ∧ W ≤ Z ∧ Z ≤ 1 ∧
      Matrix.hermTraceInner W ρ = Matrix.hermTraceInner Z ρ ∧
      (t ≠ 0 → ∀ σ ∈ F, ENNReal.ofReal (Matrix.hermTraceInner W σ) =
        t⁻¹ * ENNReal.ofReal (Matrix.hermTraceInner Z σ)) := Iff.rfl

/-- Probability optimization program `ℋ(ρ | t)`. -/
noncomputable def probProgram (F : Set (Matrix m m ℂ)) (ρ : Matrix m m ℂ) (t : ℝ≥0∞) : ℝ :=
  sSup {x : ℝ | ∃ W Z, IsProbProgramFeasible F ρ t W Z ∧ x = Matrix.hermTraceInner W ρ}

/-- Definitional unfolding of `probProgram`. -/
theorem probProgram_def (F : Set (Matrix m m ℂ)) (ρ : Matrix m m ℂ) (t : ℝ≥0∞) :
    probProgram F ρ t = sSup {x : ℝ | ∃ W Z, IsProbProgramFeasible F ρ t W Z ∧
      x = Matrix.hermTraceInner W ρ} := rfl

/-- Affine probability optimization program `ℋ^aff(ρ | t)`. -/
noncomputable def probProgramAff (F : Set (Matrix m m ℂ)) (ρ : Matrix m m ℂ) (t : ℝ≥0∞) : ℝ :=
  sSup {x : ℝ | ∃ W Z, IsProbProgramAffFeasible F ρ t W Z ∧ x = Matrix.hermTraceInner W ρ}

/-- Definitional unfolding of `probProgramAff`. -/
theorem probProgramAff_def (F : Set (Matrix m m ℂ)) (ρ : Matrix m m ℂ) (t : ℝ≥0∞) :
    probProgramAff F ρ t = sSup {x : ℝ | ∃ W Z, IsProbProgramAffFeasible F ρ t W Z ∧
      x = Matrix.hermTraceInner W ρ} := rfl

private lemma bddAbove_of_feasible_sub {P : Matrix m m ℂ → Matrix m m ℂ → Prop} (ρ : Matrix m m ℂ)
    (h : ∀ W Z, P W Z → 0 ≤ W ∧ W ≤ Z ∧ Z ≤ 1) :
    BddAbove {x : ℝ | ∃ W Z, P W Z ∧ x = Matrix.hermTraceInner W ρ} :=
  ((isCompact_Icc.image (continuous_hermTraceInner_left ρ)).bddAbove).mono (by
    rintro _ ⟨W, Z, hp, rfl⟩; obtain ⟨h1, h2, h3⟩ := h W Z hp; exact ⟨W, ⟨h1, h2.trans h3⟩, rfl⟩)

private lemma sSup_feasible_le_iff {P : Matrix m m ℂ → Matrix m m ℂ → Prop} (ρ : Matrix m m ℂ)
    (h0 : P 0 0) (hsub : ∀ W Z, P W Z → 0 ≤ W ∧ W ≤ Z ∧ Z ≤ 1) {a : ℝ} :
    sSup {x : ℝ | ∃ W Z, P W Z ∧ x = Matrix.hermTraceInner W ρ} ≤ a ↔
      ∀ W Z : Matrix m m ℂ, P W Z → Matrix.hermTraceInner W ρ ≤ a := by
  rw [csSup_le_iff (bddAbove_of_feasible_sub ρ hsub) ⟨0, 0, 0, h0, by simp⟩]
  exact ⟨fun h W Z hf ↦ h _ ⟨W, Z, hf, rfl⟩, fun h _ ⟨W, Z, hf, hx⟩ ↦ hx ▸ h W Z hf⟩

/-- Any feasible pair `(W, Z)` gives a lower bound on `probProgram F ρ t`. -/
theorem le_probProgram_of_feasible {F : Set (Matrix m m ℂ)} {ρ : Matrix m m ℂ} {t : ℝ≥0∞}
    {W Z : Matrix m m ℂ} (h : IsProbProgramFeasible F ρ t W Z) :
    Matrix.hermTraceInner W ρ ≤ probProgram F ρ t :=
  le_csSup (bddAbove_of_feasible_sub ρ fun _ _ hf ↦ ⟨hf.1, hf.2.1, hf.2.2.1⟩) ⟨W, Z, h, rfl⟩

/-- Upper-bound characterization of `probProgram F ρ t`. -/
theorem probProgram_le_iff {F : Set (Matrix m m ℂ)} {ρ : Matrix m m ℂ} {t : ℝ≥0∞} {a : ℝ} :
    probProgram F ρ t ≤ a ↔
      ∀ W Z : Matrix m m ℂ, IsProbProgramFeasible F ρ t W Z → Matrix.hermTraceInner W ρ ≤ a :=
  sSup_feasible_le_iff ρ ⟨le_rfl, le_rfl, Matrix.PosSemidef.one.nonneg, rfl, fun _ _ ↦ by simp⟩
    fun _ _ hf ↦ ⟨hf.1, hf.2.1, hf.2.2.1⟩

/-- Any feasible pair `(W, Z)` gives a lower bound on `probProgramAff F ρ t`. -/
theorem le_probProgramAff_of_feasible {F : Set (Matrix m m ℂ)} {ρ : Matrix m m ℂ} {t : ℝ≥0∞}
    {W Z : Matrix m m ℂ} (h : IsProbProgramAffFeasible F ρ t W Z) :
    Matrix.hermTraceInner W ρ ≤ probProgramAff F ρ t :=
  le_csSup (bddAbove_of_feasible_sub ρ fun _ _ hf ↦ ⟨hf.1, hf.2.1, hf.2.2.1⟩) ⟨W, Z, h, rfl⟩

/-- Upper-bound characterization of `probProgramAff F ρ t`. -/
theorem probProgramAff_le_iff {F : Set (Matrix m m ℂ)} {ρ : Matrix m m ℂ} {t : ℝ≥0∞} {a : ℝ} :
    probProgramAff F ρ t ≤ a ↔
      ∀ W Z : Matrix m m ℂ, IsProbProgramAffFeasible F ρ t W Z → Matrix.hermTraceInner W ρ ≤ a :=
  sSup_feasible_le_iff ρ ⟨le_rfl, le_rfl, Matrix.PosSemidef.one.nonneg, rfl, fun _ _ _ ↦ by simp⟩
    fun _ _ hf ↦ ⟨hf.1, hf.2.1, hf.2.2.1⟩

/-- `probProgram F ρ t` is always nonnegative. -/
theorem probProgram_nonneg (F : Set (Matrix m m ℂ)) (ρ : Matrix m m ℂ) (t : ℝ≥0∞) :
    0 ≤ probProgram F ρ t := by
  simpa using le_probProgram_of_feasible (F := F) (ρ := ρ) (t := t) (W := 0) (Z := 0)
    ⟨le_rfl, le_rfl, Matrix.PosSemidef.one.nonneg, rfl, fun _ _ ↦ by simp⟩

/-- `probProgramAff F ρ t` is always nonnegative. -/
theorem probProgramAff_nonneg (F : Set (Matrix m m ℂ)) (ρ : Matrix m m ℂ) (t : ℝ≥0∞) :
    0 ≤ probProgramAff F ρ t := by
  simpa using le_probProgramAff_of_feasible (F := F) (ρ := ρ) (t := t) (W := 0) (Z := 0)
    ⟨le_rfl, le_rfl, Matrix.PosSemidef.one.nonneg, rfl, fun _ _ _ ↦ by simp⟩

/-- For a density matrix `ρ`, `probProgram F ρ t ≤ 1`. -/
theorem probProgram_le_one (F : Set (Matrix m m ℂ)) {ρ : Matrix m m ℂ}
    (hρ : ρ.IsDensityMatrix) (t : ℝ≥0∞) : probProgram F ρ t ≤ 1 :=
  probProgram_le_iff.mpr fun _ _ hf ↦
    (hermTraceInner_le_of_le_left (hf.2.1.trans hf.2.2.1) hρ.posSemidef).trans_eq
      (by rw [hermTraceInner_one_left, trace_re_eq_one hρ])

/-- For a density matrix `ρ`, `probProgramAff F ρ t ≤ 1`. -/
theorem probProgramAff_le_one (F : Set (Matrix m m ℂ)) {ρ : Matrix m m ℂ}
    (hρ : ρ.IsDensityMatrix) (t : ℝ≥0∞) : probProgramAff F ρ t ≤ 1 :=
  probProgramAff_le_iff.mpr fun _ _ hf ↦
    (hermTraceInner_le_of_le_left (hf.2.1.trans hf.2.2.1) hρ.posSemidef).trans_eq
      (by rw [hermTraceInner_one_left, trace_re_eq_one hρ])

/-- At parameter `t = 0`, `probProgram F ρ 0 = 1` for every density matrix `ρ`. -/
theorem probProgram_zero_eq_one (F : Set (Matrix m m ℂ)) {ρ : Matrix m m ℂ}
    (hρ : ρ.IsDensityMatrix) : probProgram F ρ 0 = 1 :=
  le_antisymm (probProgram_le_one F hρ 0) (by
    simpa [hermTraceInner_one_left, trace_re_eq_one hρ] using
      le_probProgram_of_feasible (F := F) (ρ := ρ) (t := 0) (W := 1) (Z := 1)
        ⟨Matrix.PosSemidef.one.nonneg, le_rfl, le_rfl, rfl, fun σ _ ↦ by
          rw [ENNReal.inv_zero]
          rcases eq_or_ne (ENNReal.ofReal (Matrix.hermTraceInner 1 σ)) 0 with h0 | hne
          · simp [h0]
          · rw [ENNReal.top_mul hne]; exact le_top⟩)

/-- At parameter `t = 0`, `probProgramAff F ρ 0 = 1` for every density matrix `ρ`. -/
theorem probProgramAff_zero_eq_one (F : Set (Matrix m m ℂ)) {ρ : Matrix m m ℂ}
    (hρ : ρ.IsDensityMatrix) : probProgramAff F ρ 0 = 1 :=
  le_antisymm (probProgramAff_le_one F hρ 0) (by
    simpa [hermTraceInner_one_left, trace_re_eq_one hρ] using
      le_probProgramAff_of_feasible (F := F) (ρ := ρ) (t := 0) (W := 1) (Z := 1)
        ⟨Matrix.PosSemidef.one.nonneg, le_rfl, le_rfl, rfl, fun h0 ↦ (h0 rfl).elim⟩)

/-- `probProgram F ρ t` is antitone in the parameter `t`. -/
theorem probProgram_antitone (F : Set (Matrix m m ℂ)) (ρ : Matrix m m ℂ) {t₁ t₂ : ℝ≥0∞}
    (h : t₁ ≤ t₂) : probProgram F ρ t₂ ≤ probProgram F ρ t₁ :=
  probProgram_le_iff.mpr fun _ _ hf ↦ le_probProgram_of_feasible
    ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, fun σ hσ ↦
      (hf.2.2.2.2 σ hσ).trans (mul_le_mul' (ENNReal.inv_le_inv.mpr h) le_rfl)⟩

/-- For positive semidefinite `F`, the affine program is bounded above by `probProgram`. -/
theorem probProgramAff_le_probProgram {F : Set (Matrix m m ℂ)} (hF : ∀ σ ∈ F, σ.PosSemidef)
    (ρ : Matrix m m ℂ) (t : ℝ≥0∞) : probProgramAff F ρ t ≤ probProgram F ρ t :=
  probProgramAff_le_iff.mpr fun _ _ hf ↦ le_probProgram_of_feasible
    ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, fun σ hσ ↦ by
      rcases eq_or_ne t 0 with rfl | ht0
      · exact ofReal_le_top_mul_of_le hf.2.1 (hF σ hσ)
      · exact le_of_eq (hf.2.2.2.2 ht0 σ hσ)⟩

private lemma isClosed_baseFeasible (ρ : Matrix m m ℂ) :
    IsClosed {p : Matrix m m ℂ × Matrix m m ℂ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 ∧
      Matrix.hermTraceInner p.1 ρ = Matrix.hermTraceInner p.2 ρ} := by
  rw [show {p : Matrix m m ℂ × Matrix m m ℂ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 ∧
        Matrix.hermTraceInner p.1 ρ = Matrix.hermTraceInner p.2 ρ} =
      ({p | (0 : Matrix m m ℂ) ≤ p.1} ∩ {p | p.1 ≤ p.2}) ∩
        ({p | p.2 ≤ 1} ∩ {p | Matrix.hermTraceInner p.1 ρ = Matrix.hermTraceInner p.2 ρ}) by
    ext p; simp [and_assoc]]
  exact ((isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_fst continuous_snd)).inter
    ((isClosed_le continuous_snd continuous_const).inter
      (isClosed_eq ((continuous_hermTraceInner_left ρ).comp continuous_fst)
        ((continuous_hermTraceInner_left ρ).comp continuous_snd)))

private lemma inv_mul_ofReal_eq {t : ℝ≥0∞} (ht0 : t ≠ 0) (y : ℝ) :
    t⁻¹ * ENNReal.ofReal y = ENNReal.ofReal (t⁻¹.toReal * y) := by
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr ht0)]

private lemma isClosed_inter_ofReal_rel (F : Set (Matrix m m ℂ)) (ρ : Matrix m m ℂ) (c : ℝ)
    {R : ℝ≥0∞ → ℝ≥0∞ → Prop} (hR : ∀ {f g : (Matrix m m ℂ × Matrix m m ℂ) → ℝ≥0∞},
      Continuous f → Continuous g → IsClosed {p | R (f p) (g p)}) :
    IsClosed ({p : Matrix m m ℂ × Matrix m m ℂ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 ∧
        Matrix.hermTraceInner p.1 ρ = Matrix.hermTraceInner p.2 ρ} ∩
      ⋂ σ ∈ F, {p | R (ENNReal.ofReal (Matrix.hermTraceInner p.1 σ))
        (ENNReal.ofReal (c * Matrix.hermTraceInner p.2 σ))}) :=
  (isClosed_baseFeasible ρ).inter (isClosed_biInter fun σ _ ↦ hR
    (ENNReal.continuous_ofReal.comp ((continuous_hermTraceInner_left σ).comp continuous_fst))
    (ENNReal.continuous_ofReal.comp
      (continuous_const.mul ((continuous_hermTraceInner_left σ).comp continuous_snd))))

private lemma exists_max_on_feasible (ρ : Matrix m m ℂ) {P : Matrix m m ℂ → Matrix m m ℂ → Prop}
    (h0 : P 0 0) (hsub : ∀ W Z, P W Z → 0 ≤ W ∧ W ≤ Z ∧ Z ≤ 1)
    (hclosed : IsClosed {p : Matrix m m ℂ × Matrix m m ℂ | P p.1 p.2}) :
    ∃ W Z : Matrix m m ℂ, P W Z ∧ ∀ W' Z', P W' Z' →
      Matrix.hermTraceInner W' ρ ≤ Matrix.hermTraceInner W ρ := by
  obtain ⟨⟨W, Z⟩, hWZ, hmax⟩ := ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed
    fun p hp ↦ let ⟨h1, h2, h3⟩ := hsub p.1 p.2 hp
      ⟨⟨h1, h2.trans h3⟩, ⟨h1.trans h2, h3⟩⟩).exists_isMaxOn ⟨(0, 0), h0⟩
    ((continuous_hermTraceInner_left ρ).comp continuous_fst).continuousOn
  exact ⟨W, Z, hWZ, fun W' Z' h' ↦ hmax (a := (W', Z')) h'⟩

/-- Attainment of `probProgram F ρ t` by a feasible pair `(W, Z)` when `F` consists of positive
semidefinite matrices. -/
theorem exists_probProgram_eq {F : Set (Matrix m m ℂ)} (hF : ∀ σ ∈ F, σ.PosSemidef)
    (ρ : Matrix m m ℂ) (t : ℝ≥0∞) :
    ∃ W Z : Matrix m m ℂ, IsProbProgramFeasible F ρ t W Z ∧
      Matrix.hermTraceInner W ρ = probProgram F ρ t := by
  obtain ⟨W, Z, hWZ, hmax⟩ := exists_max_on_feasible (P := IsProbProgramFeasible F ρ t) ρ
    ⟨le_rfl, le_rfl, Matrix.PosSemidef.one.nonneg, rfl, fun _ _ ↦ by simp⟩
    (fun _ _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩) (by
      rcases eq_or_ne t 0 with rfl | ht0
      · convert isClosed_baseFeasible ρ using 1
        ext ⟨W, Z⟩
        exact ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, fun ⟨h1, h2, h3, h4⟩ ↦
          ⟨h1, h2, h3, h4, fun σ hσ ↦ ofReal_le_top_mul_of_le h2 (hF σ hσ)⟩⟩
      · convert isClosed_inter_ofReal_rel F ρ t⁻¹.toReal (R := (· ≤ ·)) isClosed_le using 1
        ext ⟨W, Z⟩; simp [isProbProgramFeasible_iff, inv_mul_ofReal_eq ht0, and_assoc])
  exact ⟨W, Z, hWZ, le_antisymm (le_probProgram_of_feasible hWZ) (probProgram_le_iff.mpr hmax)⟩

/-- Attainment of `probProgramAff F ρ t` by a feasible pair `(W, Z)`. -/
theorem exists_probProgramAff_eq (F : Set (Matrix m m ℂ)) (ρ : Matrix m m ℂ) (t : ℝ≥0∞) :
    ∃ W Z : Matrix m m ℂ, IsProbProgramAffFeasible F ρ t W Z ∧
      Matrix.hermTraceInner W ρ = probProgramAff F ρ t := by
  obtain ⟨W, Z, hWZ, hmax⟩ := exists_max_on_feasible (P := IsProbProgramAffFeasible F ρ t) ρ
    ⟨le_rfl, le_rfl, Matrix.PosSemidef.one.nonneg, rfl, fun _ _ _ ↦ by simp⟩
    (fun _ _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩) (by
      rcases eq_or_ne t 0 with rfl | ht0
      · convert isClosed_baseFeasible ρ using 1; ext ⟨W, Z⟩; simp [isProbProgramAffFeasible_iff]
      · convert isClosed_inter_ofReal_rel F ρ t⁻¹.toReal (R := (· = ·)) isClosed_eq using 1
        ext ⟨W, Z⟩; simp [isProbProgramAffFeasible_iff, ht0, inv_mul_ofReal_eq ht0, and_assoc])
  exact ⟨W, Z, hWZ,
    le_antisymm (le_probProgramAff_of_feasible hWZ) (probProgramAff_le_iff.mpr hmax)⟩

end ProbPrograms

/-! ### 3. Motivating Lower Bound -/

section MotivatingLowerBound

/-- Explicit measure-and-prepare lower bound on `maxProb F_in F_out ρ ρ'` in terms of the
standard robustness `stdRobustness F_out ρ'` and input state overlap `stateOverlap F_in ρ`. -/
theorem min_one_div_le_maxProb {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : IsResourceSet F_in) (hF_out : IsConvexResourceSet F_out) (hne_out : F_out.Nonempty)
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    (hnot : ρ' ∉ F_out) (hstd_lt : stdRobustness F_out ρ' < ⊤)
    (hV_pos : 0 < stateOverlap F_in ρ) :
    min 1 (((stdRobustness F_out ρ').toReal - 1)⁻¹ *
      ((1 - (stateOverlap F_in ρ).toReal) / (stateOverlap F_in ρ).toReal)) ≤
        maxProb F_in F_out ρ ρ' := by
  set V := (stateOverlap F_in ρ).toReal; set lam := (stdRobustness F_out ρ').toReal
  have hV_le1_enn := stateOverlap_le_one hF_in.1 ρ
  have hV_ne_top : stateOverlap F_in ρ ≠ ⊤ := (hV_le1_enn.trans_lt ENNReal.one_lt_top).ne
  have hV_pos_real : 0 < V := ENNReal.toReal_pos hV_pos.ne' hV_ne_top
  have hV_le1 : V ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hV_le1_enn)
  have hV_eq : ENNReal.ofReal V = stateOverlap F_in ρ := ENNReal.ofReal_toReal hV_ne_top
  obtain ⟨hlam_gt1, _, σ, hσ, hdiff_cone⟩ := exists_stdRobustness_witness hF_out.toIsResourceSet
    hne_out (lt_of_le_of_ne (one_le_stdRobustness hF_out.toIsResourceSet.1 hρ') fun h1 ↦ hnot <|
      mem_of_robustness_eq_one hF_out.toIsResourceSet hne_out hρ' <| le_antisymm
        ((robustness_le_stdRobustness hF_out.toIsResourceSet.1 ρ').trans_eq h1.symm)
        (one_le_robustness hF_out.toIsResourceSet.1 hρ')) hstd_lt
  have hlam1_pos : 0 < lam - 1 := sub_pos.mpr hlam_gt1
  set μ : ℝ := min 1 ((lam - 1)⁻¹ * ((1 - V) / V))
  have hμ_nn : 0 ≤ μ := le_min zero_le_one
    (mul_nonneg (inv_nonneg.mpr hlam1_pos.le) (div_nonneg (sub_nonneg.mpr hV_le1) hV_pos_real.le))
  refine (show Matrix.hermTraceInner (μ • suppProj ρ) ρ = μ by
    rw [Matrix.hermTraceInner_smul_left, hermTraceInner_suppProj_self hρ, mul_one]) ▸
    hermTraceInner_le_maxProb_of_twoTerm hF_in hF_out.toIsResourceSet hρ hρ'
      ((suppProj_posSemidef ρ).smul hμ_nn) (Matrix.le_iff.mp (suppProj_le_one ρ))
      (by rw [Matrix.le_iff, show (1 : Matrix m m ℂ) - (μ • suppProj ρ + (1 - suppProj ρ)) =
            (1 - μ) • suppProj ρ by rw [sub_smul, one_smul]; abel]
          exact (suppProj_posSemidef ρ).smul (sub_nonneg.mpr (min_le_left _ _)))
      (isDensityMatrix_scaled_diff hρ' (hF_out.toIsResourceSet.isDensityMatrix hσ) hlam_gt1
        (freeCone_posSemidef hF_out.toIsResourceSet.1 hdiff_cone))
      (by rw [Matrix.hermTraceInner_sub_left, hermTraceInner_one_left, trace_re_eq_one hρ,
        hermTraceInner_suppProj_self hρ, sub_self]) fun π hπ ↦ ?_
  have hπ_dm := hF_in.isDensityMatrix hπ
  rw [Matrix.hermTraceInner_smul_left, Matrix.hermTraceInner_sub_left, hermTraceInner_one_left,
    trace_re_eq_one hπ_dm]
  set q := Matrix.hermTraceInner (suppProj ρ) π
  have hq_nn : 0 ≤ q := (suppProj_posSemidef ρ).hermTraceInner_nonneg hπ_dm.posSemidef
  have hq_le_V : q ≤ V := (ENNReal.ofReal_le_ofReal_iff hV_pos_real.le).mp
    (hV_eq.symm ▸ hermTraceInner_suppProj_le_stateOverlap hπ)
  have hmul_le : μ * (lam - 1) * V ≤ 1 - V := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_right 1 ((lam - 1)⁻¹ * ((1 - V) / V))) hlam1_pos.le
    rw [mul_inv_cancel_left₀ hlam1_pos.ne', mul_comm] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 hV_pos_real.le
    rwa [div_mul_cancel₀ _ hV_pos_real.ne'] at h2
  set r := (1 - q) - (lam - 1) * (μ * q)
  have hr_nn : 0 ≤ r := by
    have h2 := mul_le_mul_of_nonneg_left hq_le_V (mul_nonneg hμ_nn hlam1_pos.le)
    have h3 : (lam - 1) * (μ * q) = μ * (lam - 1) * q := by ring
    linarith
  rw [show 1 - q = (lam - 1) * (μ * q) + r by simp [r], smul_add_scaled_diff hlam_gt1]
  exact add_mem_freeCone hF_out.convex
    (mem_freeCone_iff.mpr ⟨μ * q * lam,
      mul_nonneg (mul_nonneg hμ_nn hq_nn) (zero_le_one.trans hlam_gt1.le), σ, hσ, rfl⟩)
    (smul_mem_freeCone (mul_nonneg hr_nn (inv_nonneg.mpr hlam1_pos.le)) hdiff_cone)

end MotivatingLowerBound

/-! ### 4. Upper Bounds (Proposition 18) -/

section UpperBounds

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma hsAdjoint_base_feasible {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} (hρ' : ρ'.IsDensityMatrix)
    {p : ℝ} {Φ : Matrix m m ℂ →CP Matrix n n ℂ}
    (hΦ : IsFreeOp F_in F_out Φ) (hΦρ : Φ ρ = p • ρ') :
    0 ≤ hsAdjoint Φ.toLinearMap (suppProj ρ') ∧
      hsAdjoint Φ.toLinearMap (suppProj ρ') ≤ hsAdjoint Φ.toLinearMap 1 ∧
      hsAdjoint Φ.toLinearMap 1 ≤ 1 ∧
      Matrix.hermTraceInner (hsAdjoint Φ.toLinearMap (suppProj ρ')) ρ = p ∧
      Matrix.hermTraceInner (hsAdjoint Φ.toLinearMap (suppProj ρ')) ρ =
        Matrix.hermTraceInner (hsAdjoint Φ.toLinearMap 1) ρ := by
  have hW_ρ : Matrix.hermTraceInner (hsAdjoint Φ.toLinearMap (suppProj ρ')) ρ = p := by
    rw [hermTraceInner_hsAdjoint_cp, hΦρ, Matrix.hermTraceInner_smul_right,
      hermTraceInner_suppProj_self hρ', mul_one]
  have hZ_ρ : Matrix.hermTraceInner (hsAdjoint Φ.toLinearMap (1 : Matrix n n ℂ)) ρ = p := by
    rw [hermTraceInner_hsAdjoint_cp, hΦρ, Matrix.hermTraceInner_smul_right,
      hermTraceInner_one_left ρ', trace_re_eq_one hρ', mul_one]
  refine ⟨(hsAdjoint_posSemidef Φ (suppProj_posSemidef ρ')).nonneg, Matrix.le_iff.mpr ?_,
    hΦ.isCPTNI.hsAdjoint_one_le_one, hW_ρ, hW_ρ.trans hZ_ρ.symm⟩
  rw [← map_sub]; exact hsAdjoint_posSemidef Φ (Matrix.le_iff.mp (suppProj_le_one ρ'))

/-- General upper bound `maxProb F_in F_out ρ ρ' ≤ probProgram F_in ρ (stateOverlap F_out ρ')⁻¹`. -/
theorem maxProb_le_probProgram (F_in : Set (Matrix m m ℂ)) {F_out : Set (Matrix n n ℂ)}
    (hF_out : IsResourceSet F_out) {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix) :
    maxProb F_in F_out ρ ρ' ≤ probProgram F_in ρ (stateOverlap F_out ρ')⁻¹ := by
  rw [maxProb_le_iff hρ hρ' (probProgram_nonneg F_in ρ _)]
  rintro p _ ⟨Φ, hΦ, hΦρ⟩
  obtain ⟨h0, hWZ, hZ1, hWρ, hWZρ⟩ := hsAdjoint_base_feasible hρ' hΦ hΦρ
  refine hWρ ▸ le_probProgram_of_feasible ⟨h0, hWZ, hZ1, hWZρ, fun σ hσ ↦ ?_⟩
  obtain ⟨σ', hσ', q, hq_nn, _, hΦσ⟩ := hΦ.2 σ hσ
  rw [inv_inv, hermTraceInner_hsAdjoint_cp, hermTraceInner_hsAdjoint_cp, hΦσ,
    Matrix.hermTraceInner_smul_right, Matrix.hermTraceInner_smul_right,
    hermTraceInner_one_left σ', trace_re_eq_one (hF_out.isDensityMatrix hσ'), mul_one,
    ENNReal.ofReal_mul hq_nn, mul_comm (stateOverlap F_out ρ')]
  exact mul_le_mul' le_rfl (hermTraceInner_suppProj_le_stateOverlap hσ')

/-- Affine upper bound
`maxProb F_in F_out ρ ρ' ≤ probProgramAff F_in ρ (affineOverlap F_out ρ')⁻¹`. -/
theorem maxProb_le_probProgramAff (F_in : Set (Matrix m m ℂ)) {F_out : Set (Matrix n n ℂ)}
    (hF_out : IsResourceSet F_out) {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix) :
    maxProb F_in F_out ρ ρ' ≤ probProgramAff F_in ρ (affineOverlap F_out ρ')⁻¹ := by
  rcases eq_or_ne (affineOverlap F_out ρ') ⊤ with htop | hntop
  · rw [htop, ENNReal.inv_top, probProgramAff_zero_eq_one F_in hρ]; exact maxProb_le_one hρ hρ'
  · obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ σ' ∈ F_out, Matrix.hermTraceInner (suppProj ρ') σ' = c := by
      by_contra hnot; exact hntop (affineOverlap_eq_top_of_not_const F_out ρ' hnot)
    rw [maxProb_le_iff hρ hρ' (probProgramAff_nonneg F_in ρ _)]
    rintro p _ ⟨Φ, hΦ, hΦρ⟩
    obtain ⟨h0, hWZ, hZ1, hWρ, hWZρ⟩ := hsAdjoint_base_feasible hρ' hΦ hΦρ
    refine hWρ ▸ le_probProgramAff_of_feasible ⟨h0, hWZ, hZ1, hWZρ, fun _ σ hσ ↦ ?_⟩
    obtain ⟨σ', hσ', q, hq_nn, _, hΦσ⟩ := hΦ.2 σ hσ
    rw [inv_inv, affineOverlap_eq_of_forall_eq ⟨σ', hσ'⟩ ρ' c hc, hermTraceInner_hsAdjoint_cp,
      hermTraceInner_hsAdjoint_cp, hΦσ, Matrix.hermTraceInner_smul_right,
      Matrix.hermTraceInner_smul_right, hc σ' hσ', hermTraceInner_one_left σ',
      trace_re_eq_one (hF_out.isDensityMatrix hσ'), mul_one, ENNReal.ofReal_mul hq_nn, mul_comm]

end UpperBounds

/-! ### 5. Lower Bounds (Proposition 19) -/

section LowerBounds

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma hermTraceInner_le_maxProb_of_zero {F_in : Set (Matrix m m ℂ)}
    {F_out : Set (Matrix n n ℂ)} (hF_in : IsResourceSet F_in) (hF_out : IsResourceSet F_out)
    (hne_out : F_out.Nonempty) {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix) {W : Matrix m m ℂ}
    (hW : W.PosSemidef) (hW1 : W ≤ 1) (h0 : ∀ σ ∈ F_in, Matrix.hermTraceInner W σ = 0) :
    Matrix.hermTraceInner W ρ ≤ maxProb F_in F_out ρ ρ' :=
  hermTraceInner_le_maxProb_of_twoTerm hF_in hF_out hρ hρ' hW Matrix.PosSemidef.zero
    (by simpa using hW1) hρ' (Matrix.hermTraceInner_zero_left ρ) fun σ hσ ↦ by
      simpa [h0 σ hσ] using zero_mem_freeCone hne_out

private lemma one_le_maxProb_of_mem {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : IsResourceSet F_in) (hF_out : IsResourceSet F_out)
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    (hmem : ρ' ∈ F_out) : 1 ≤ maxProb F_in F_out ρ ρ' := by
  simpa [hermTraceInner_one_left, trace_re_eq_one hρ] using
    hermTraceInner_le_maxProb_of_twoTerm hF_in hF_out hρ hρ' Matrix.PosSemidef.one
      Matrix.PosSemidef.zero (by simp) hρ' (Matrix.hermTraceInner_zero_left ρ) fun σ hσ ↦ by
        simpa [hermTraceInner_one_left, trace_re_eq_one (hF_in.isDensityMatrix hσ)] using
          subset_freeCone F_out hmem

/-- General lower bound `probProgram F_in ρ (stdRobustness F_out ρ') ≤ maxProb F_in F_out ρ ρ'`. -/
theorem probProgram_le_maxProb {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : IsResourceSet F_in) (hF_out : IsConvexResourceSet F_out) (hne_out : F_out.Nonempty)
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix) :
    probProgram F_in ρ (stdRobustness F_out ρ') ≤ maxProb F_in F_out ρ ρ' := by
  obtain ⟨W, Z, hfeas, hW_eq⟩ := exists_probProgram_eq
    (fun σ hσ ↦ (hF_in.isDensityMatrix hσ).posSemidef) ρ (stdRobustness F_out ρ')
  have hW_psd : W.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hfeas.1
  rw [← hW_eq]
  rcases eq_or_ne (stdRobustness F_out ρ') ⊤ with htop | hntop
  · refine hermTraceInner_le_maxProb_of_zero hF_in hF_out.toIsResourceSet hne_out hρ hρ' hW_psd
      (hfeas.2.1.trans hfeas.2.2.1) fun σ hσ ↦ ?_
    have hle := hfeas.2.2.2.2 σ hσ; rw [htop, ENNReal.inv_top, zero_mul] at hle
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp hle))
      (hW_psd.hermTraceInner_nonneg (hF_in.isDensityMatrix hσ).posSemidef)
  · rcases eq_or_ne (stdRobustness F_out ρ') 1 with h1 | hne1
    · exact (hW_eq ▸ probProgram_le_one F_in hρ _).trans
        (one_le_maxProb_of_mem hF_in hF_out.toIsResourceSet hρ hρ' <|
          mem_of_robustness_eq_one hF_out.toIsResourceSet hne_out hρ' <| le_antisymm
            ((robustness_le_stdRobustness hF_out.toIsResourceSet.1 ρ').trans_eq h1)
            (one_le_robustness hF_out.toIsResourceSet.1 hρ'))
    · obtain ⟨hlam_gt1, hlam_eq, σ, hσ, hdiff_cone⟩ := exists_stdRobustness_witness
        hF_out.toIsResourceSet hne_out
        (lt_of_le_of_ne (one_le_stdRobustness hF_out.toIsResourceSet.1 hρ') hne1.symm)
        (lt_top_iff_ne_top.mpr hntop)
      set lam := (stdRobustness F_out ρ').toReal
      have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt1
      refine hermTraceInner_le_maxProb_of_twoTerm hF_in hF_out.toIsResourceSet hρ hρ' hW_psd
        (Matrix.le_iff.mp hfeas.2.1) (by simpa using hfeas.2.2.1)
        (isDensityMatrix_scaled_diff hρ' (hF_out.toIsResourceSet.isDensityMatrix hσ) hlam_gt1
          (freeCone_posSemidef hF_out.toIsResourceSet.1 hdiff_cone))
        (by rw [Matrix.hermTraceInner_sub_left, hfeas.2.2.2.1, sub_self]) fun σ_in hσ_in ↦ ?_
      have hσ_dm := hF_in.isDensityMatrix hσ_in; rw [Matrix.hermTraceInner_sub_left]
      set w := Matrix.hermTraceInner W σ_in; set z := Matrix.hermTraceInner Z σ_in
      have hw_nn : 0 ≤ w := hW_psd.hermTraceInner_nonneg hσ_dm.posSemidef
      have hz_nn : 0 ≤ z := (Matrix.nonneg_iff_posSemidef.mp
        (hfeas.1.trans hfeas.2.1)).hermTraceInner_nonneg hσ_dm.posSemidef
      have hle_enn := hfeas.2.2.2.2 σ_in hσ_in
      rw [← hlam_eq, ← ENNReal.ofReal_inv_of_pos hlam_pos,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hlam_pos.le)] at hle_enn
      have hlamw_le : lam * w ≤ z := by
        have h := mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_ofReal_iff
          (mul_nonneg (inv_nonneg.mpr hlam_pos.le) hz_nn)).mp hle_enn) hlam_pos.le
        rwa [mul_inv_cancel_left₀ hlam_pos.ne'] at h
      set r := (z - w) - (lam - 1) * w
      rw [show z - w = (lam - 1) * w + r by simp [r], smul_add_scaled_diff hlam_gt1]
      exact add_mem_freeCone hF_out.convex
        (mem_freeCone_iff.mpr ⟨w * lam, mul_nonneg hw_nn hlam_pos.le, σ, hσ, rfl⟩)
        (smul_mem_freeCone (mul_nonneg (by simp [r]; linarith)
          (inv_nonneg.mpr (sub_pos.mpr hlam_gt1).le)) hdiff_cone)

/-- Affine lower bound
`probProgramAff F_in ρ (robustness F_out ρ') ≤ maxProb F_in F_out ρ ρ'`. -/
theorem probProgramAff_le_maxProb {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : IsResourceSet F_in) (hF_out : IsResourceSet F_out) (hne_out : F_out.Nonempty)
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix) :
    probProgramAff F_in ρ (robustness F_out ρ') ≤ maxProb F_in F_out ρ ρ' := by
  obtain ⟨W, Z, hfeas, hW_eq⟩ := exists_probProgramAff_eq F_in ρ (robustness F_out ρ')
  have hW_psd : W.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hfeas.1
  rw [← hW_eq]
  rcases eq_or_ne (robustness F_out ρ') ⊤ with htop | hntop
  · refine hermTraceInner_le_maxProb_of_zero hF_in hF_out hne_out hρ hρ' hW_psd
      (hfeas.2.1.trans hfeas.2.2.1) fun σ hσ ↦ ?_
    have heq := hfeas.2.2.2.2 (htop ▸ ENNReal.top_ne_zero) σ hσ
    rw [htop, ENNReal.inv_top, zero_mul] at heq
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp heq)
      (hW_psd.hermTraceInner_nonneg (hF_in.isDensityMatrix hσ).posSemidef)
  · rcases eq_or_ne (robustness F_out ρ') 1 with h1 | hne1
    · exact (hW_eq ▸ probProgramAff_le_one F_in hρ _).trans
        (one_le_maxProb_of_mem hF_in hF_out hρ hρ' (mem_of_robustness_eq_one hF_out hne_out hρ' h1))
    · have hlt : robustness F_out ρ' < ⊤ := lt_top_iff_ne_top.mpr hntop
      have hgt1 : 1 < robustness F_out ρ' :=
        lt_of_le_of_ne (one_le_robustness hF_out.1 hρ') hne1.symm
      obtain ⟨hlam_gt1, hlam_eq⟩ := toReal_gt_one_of_gt_one hgt1 hlt
      set lam := (robustness F_out ρ').toReal
      have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt1
      obtain ⟨σ, hσ, hrob_eq⟩ := exists_robustness_eq hF_out.1 hF_out.2 hne_out ρ'
      obtain ⟨c, hc_nn, hc_eq, hle_σ⟩ := exists_le_of_rMax_lt_top (hrob_eq ▸ hlt)
      rw [(ENNReal.ofReal_eq_ofReal_iff hc_nn ENNReal.toReal_nonneg).mp
        (by rw [hc_eq, ← hrob_eq, hlam_eq])] at hle_σ
      refine hermTraceInner_le_maxProb_of_twoTerm hF_in hF_out hρ hρ' hW_psd
        (Matrix.le_iff.mp hfeas.2.1) (by simpa using hfeas.2.2.1)
        (isDensityMatrix_scaled_diff hρ' (hF_out.isDensityMatrix hσ) hlam_gt1
          (Matrix.le_iff.mp hle_σ))
        (by rw [Matrix.hermTraceInner_sub_left, hfeas.2.2.2.1, sub_self]) fun σ_in hσ_in ↦ ?_
      have hσ_dm := hF_in.isDensityMatrix hσ_in; rw [Matrix.hermTraceInner_sub_left]
      set w := Matrix.hermTraceInner W σ_in; set z := Matrix.hermTraceInner Z σ_in
      have hw_nn : 0 ≤ w := hW_psd.hermTraceInner_nonneg hσ_dm.posSemidef
      have hz_nn : 0 ≤ z := (Matrix.nonneg_iff_posSemidef.mp
        (hfeas.1.trans hfeas.2.1)).hermTraceInner_nonneg hσ_dm.posSemidef
      have heq_enn := hfeas.2.2.2.2 (zero_lt_one.trans hgt1).ne' σ_in hσ_in
      rw [← hlam_eq, ← ENNReal.ofReal_inv_of_pos hlam_pos,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hlam_pos.le)] at heq_enn
      have hw_eq_z : w = lam⁻¹ * z := (ENNReal.ofReal_eq_ofReal_iff hw_nn
        (mul_nonneg (inv_nonneg.mpr hlam_pos.le) hz_nn)).mp heq_enn
      have hzw : z - w = (lam - 1) * w + 0 := by
        have h1 : lam * w = z := by rw [hw_eq_z, mul_inv_cancel_left₀ hlam_pos.ne']
        linarith
      rw [hzw, smul_add_scaled_diff hlam_gt1, zero_mul, zero_smul, add_zero]
      exact mem_freeCone_iff.mpr ⟨w * lam, mul_nonneg hw_nn hlam_pos.le, σ, hσ, rfl⟩

end LowerBounds

/-! ### 6. Main Two-Sided Probability Bounds (Theorems 16 and 17) -/

section MainBounds

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Two-sided bounds on maximal exact conversion probability `maxProb F_in F_out ρ ρ'` in terms
of `probProgram` at the standard robustness `stdRobustness F_out ρ'` and inverse state overlap
`(stateOverlap F_out ρ')⁻¹`. -/
theorem maxProb_bounds {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : IsResourceSet F_in) (hF_out : IsConvexResourceSet F_out) (hne_out : F_out.Nonempty)
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix) :
    probProgram F_in ρ (stdRobustness F_out ρ') ≤ maxProb F_in F_out ρ ρ' ∧
      maxProb F_in F_out ρ ρ' ≤ probProgram F_in ρ (stateOverlap F_out ρ')⁻¹ :=
  ⟨probProgram_le_maxProb hF_in hF_out hne_out hρ hρ',
   maxProb_le_probProgram F_in hF_out.toIsResourceSet hρ hρ'⟩

/-- Two-sided affine bounds on maximal exact conversion probability `maxProb F_in F_out ρ ρ'` in
terms of `probProgramAff` at the generalised robustness `robustness F_out ρ'` and inverse affine
overlap `(affineOverlap F_out ρ')⁻¹`. -/
theorem maxProb_bounds_aff {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : IsResourceSet F_in) (hF_out : IsResourceSet F_out) (hne_out : F_out.Nonempty)
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix) :
    probProgramAff F_in ρ (robustness F_out ρ') ≤ maxProb F_in F_out ρ ρ' ∧
      maxProb F_in F_out ρ ρ' ≤ probProgramAff F_in ρ (affineOverlap F_out ρ')⁻¹ :=
  ⟨probProgramAff_le_maxProb hF_in hF_out hne_out hρ hρ',
   maxProb_le_probProgramAff F_in hF_out hρ hρ'⟩

end MainBounds

end Papers.arxiv_2112_11321
