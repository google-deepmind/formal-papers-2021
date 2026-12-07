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
public import TauCeti.Analysis.Matrix.Order

import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Papers.arxiv_2112_11321.ProjectiveDuality
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Projective Robustness in Channel Discrimination (`arXiv:2112.11321v4`)

Operational characterization of the projective robustness `Ω_F(ρ)` as the maximal advantage in
simultaneous quantum channel discrimination and channel exclusion from Appendix A of Bartosz
Regula, *"Tight constraints on probabilistic convertibility of quantum states"*
(`arXiv:2112.11321v4`, <https://arxiv.org/abs/2112.11321>), proved under standard Lean axioms.

## Main declarations (`namespace Papers.arxiv_2112_11321`)

- **Quantum channels, POVMs, and discrimination probability**:
  `IsCPTP`, `IsCPTP.id`, `IsCPTP.isCPTNI`, `IsCPTP.map_isDensityMatrix`,
  `IsPOVM`, `IsChannelEnsemble`, `channelDiscProb`, `channelDiscProb_nonneg`,
  `channelDiscProb_smul`, `channelDiscProb_add`, `channelDiscProb_mono`,
  `channelDiscProb_le_one`.
- **Operational advantage characterization (Theorem 23)**:
  `channelDiscAdvantage_le_projRobustness`,
  `sSup_channelDiscAdvantage_eq_projRobustness`,
  `sSup_channelDiscAdvantage_fin_eq_projRobustness`.

## Source correspondence

- `probabilistic_long_quantum.tex`, Appendix A
  (`\label{app:proj_chandisc}`, lines 1774–1817):
  - Eq. `\label{eq:disc_prob}` (line 1777): `channelDiscProb`.
  - Theorem 23, Eq. `\label{eq:channel_disc_statement}` (lines 1784–1815):
    `channelDiscAdvantage_le_projRobustness`, `sSup_channelDiscAdvantage_eq_projRobustness`,
    and `sSup_channelDiscAdvantage_fin_eq_projRobustness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ComplexOrder CStarAlgebra ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2112_11321

/-! ### 1. CPTP Channels, POVMs, Channel Ensembles, and Discrimination Probability -/

section ChannelsAndPOVMs

/-- A completely positive map `Φ : M_m(ℂ) →CP M_k(ℂ)` is completely positive and trace-preserving
(a quantum channel) if `Tr(Φ(X)) = Tr(X)` for all `X`. -/
def IsCPTP {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (Φ : Matrix m m ℂ →CP Matrix k k ℂ) : Prop :=
  ∀ X : Matrix m m ℂ, (Φ X).trace = X.trace

/-- Definitional expansion of `IsCPTP`. -/
theorem isCPTP_def {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (Φ : Matrix m m ℂ →CP Matrix k k ℂ) :
    IsCPTP Φ = (∀ X : Matrix m m ℂ, (Φ X).trace = X.trace) := rfl

/-- Characterization of `IsCPTP`. -/
theorem isCPTP_iff {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {Φ : Matrix m m ℂ →CP Matrix k k ℂ} :
    IsCPTP Φ ↔ ∀ X : Matrix m m ℂ, (Φ X).trace = X.trace := Iff.rfl

/-- Existence of the identity CPTP quantum channel on `M_m(ℂ)`. -/
theorem IsCPTP.id {m : Type*} [Fintype m] [DecidableEq m] :
    ∃ Φ : Matrix m m ℂ →CP Matrix m m ℂ, IsCPTP Φ ∧ ∀ X, Φ X = X := by
  obtain ⟨Φ, _, hΦ⟩ := IsCPTNI.id (m := m)
  exact ⟨Φ, fun X ↦ by rw [hΦ X], hΦ⟩

/-- Every CPTP quantum channel is CPTNI. -/
theorem IsCPTP.isCPTNI {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {Φ : Matrix m m ℂ →CP Matrix k k ℂ} (hΦ : IsCPTP Φ) : IsCPTNI Φ :=
  fun X _ ↦ by rw [hΦ X]

/-- Every CPTP quantum channel maps density matrices to density matrices. -/
theorem IsCPTP.map_isDensityMatrix {m k : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] {Φ : Matrix m m ℂ →CP Matrix k k ℂ} (hΦ : IsCPTP Φ)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) : (Φ ρ).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨?_, by rw [hΦ ρ, hρ.trace]⟩
  rw [← Matrix.nonneg_iff_posSemidef]
  exact map_nonneg Φ (Matrix.nonneg_iff_posSemidef.mpr hρ.posSemidef)

/-- A finite family `{A_i}_{i ∈ ι}` in `M_k(ℂ)` is a positive operator-valued measure (POVM) if
every effect `A_i` is positive semidefinite and `∑ i, A_i = 1`. -/
def IsPOVM {k ι : Type*} [Fintype ι] [DecidableEq k] (A : ι → Matrix k k ℂ) : Prop :=
  (∀ i, (A i).PosSemidef) ∧ (∑ i, A i) = 1

/-- Definitional expansion of `IsPOVM`. -/
theorem isPOVM_def {k ι : Type*} [Fintype ι] [DecidableEq k] (A : ι → Matrix k k ℂ) :
    IsPOVM A = ((∀ i, (A i).PosSemidef) ∧ (∑ i, A i) = 1) := rfl

/-- Characterization of `IsPOVM`. -/
theorem isPOVM_iff {k ι : Type*} [Fintype ι] [DecidableEq k] {A : ι → Matrix k k ℂ} :
    IsPOVM A ↔ (∀ i, (A i).PosSemidef) ∧ (∑ i, A i) = 1 := Iff.rfl

/-- A finite channel ensemble `{p_i, N_i}_{i ∈ ι}` consists of a probability distribution `p` and
a family `N` of CPTP quantum channels. -/
def IsChannelEnsemble {m k ι : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    [Fintype ι] (p : ι → ℝ) (N : ι → Matrix m m ℂ →CP Matrix k k ℂ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ ∀ i, IsCPTP (N i)

/-- Definitional expansion of `IsChannelEnsemble`. -/
theorem isChannelEnsemble_def {m k ι : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] [Fintype ι]
    (p : ι → ℝ) (N : ι → Matrix m m ℂ →CP Matrix k k ℂ) :
    IsChannelEnsemble p N = ((∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ ∀ i, IsCPTP (N i)) := rfl

/-- Characterization of `IsChannelEnsemble`. -/
theorem isChannelEnsemble_iff {m k ι : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] [Fintype ι]
    {p : ι → ℝ} {N : ι → Matrix m m ℂ →CP Matrix k k ℂ} :
    IsChannelEnsemble p N ↔ (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ ∀ i, IsCPTP (N i) := Iff.rfl

/-- Average success probability `∑ i, p_i Re Tr(N_i(ρ) A_i)` of discriminating the ensemble
`{p_i, N_i}` on input state `ρ` with measurement `{A_i}`. -/
def channelDiscProb {m k ι : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    [Fintype ι] (ρ : Matrix m m ℂ) (p : ι → ℝ) (N : ι → Matrix m m ℂ →CP Matrix k k ℂ)
    (A : ι → Matrix k k ℂ) : ℝ :=
  ∑ i, p i * Matrix.hermTraceInner (N i ρ) (A i)

/-- Definitional expansion of `channelDiscProb`. -/
theorem channelDiscProb_def {m k ι : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] [Fintype ι] (ρ : Matrix m m ℂ) (p : ι → ℝ)
    (N : ι → Matrix m m ℂ →CP Matrix k k ℂ) (A : ι → Matrix k k ℂ) :
    channelDiscProb ρ p N A = ∑ i, p i * Matrix.hermTraceInner (N i ρ) (A i) := rfl

/-- Additivity of `channelDiscProb` in the input matrix. -/
theorem channelDiscProb_add {m k ι : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] [Fintype ι] (ρ₁ ρ₂ : Matrix m m ℂ) (p : ι → ℝ)
    (N : ι → Matrix m m ℂ →CP Matrix k k ℂ) (A : ι → Matrix k k ℂ) :
    channelDiscProb (ρ₁ + ρ₂) p N A = channelDiscProb ρ₁ p N A + channelDiscProb ρ₂ p N A := by
  simp only [channelDiscProb_def, map_add, Matrix.hermTraceInner_add_left, mul_add,
    Finset.sum_add_distrib]

/-- Real homogeneity of `channelDiscProb` in the input matrix. -/
theorem channelDiscProb_smul {m k ι : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] [Fintype ι] (c : ℝ) (ρ : Matrix m m ℂ) (p : ι → ℝ)
    (N : ι → Matrix m m ℂ →CP Matrix k k ℂ) (A : ι → Matrix k k ℂ) :
    channelDiscProb (c • ρ) p N A = c * channelDiscProb ρ p N A := by
  simp only [channelDiscProb_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsmul : N i (c • ρ) = c • N i ρ := by
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
  rw [hsmul, Matrix.hermTraceInner_smul_left]
  ring

/-- Nonnegativity of `channelDiscProb` for positive semidefinite inputs, nonnegative weights,
and positive semidefinite measurement effects. -/
theorem channelDiscProb_nonneg {m k ι : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] [Fintype ι] {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef)
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (N : ι → Matrix m m ℂ →CP Matrix k k ℂ)
    {A : ι → Matrix k k ℂ} (hA : ∀ i, (A i).PosSemidef) :
    0 ≤ channelDiscProb ρ p N A := by
  rw [channelDiscProb_def]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) ?_
  have hNρ : (N i ρ).PosSemidef := by
    rw [← Matrix.nonneg_iff_posSemidef]
    exact map_nonneg (N i) (Matrix.nonneg_iff_posSemidef.mpr hρ)
  exact hNρ.hermTraceInner_nonneg (hA i)

/-- Monotonicity of `channelDiscProb` in the Loewner order for nonnegative weights and positive
semidefinite measurement effects. -/
theorem channelDiscProb_mono {m k ι : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] [Fintype ι] {ρ₁ ρ₂ : Matrix m m ℂ} (hle : ρ₁ ≤ ρ₂)
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (N : ι → Matrix m m ℂ →CP Matrix k k ℂ)
    {A : ι → Matrix k k ℂ} (hA : ∀ i, (A i).PosSemidef) :
    channelDiscProb ρ₁ p N A ≤ channelDiscProb ρ₂ p N A := by
  have hnn : 0 ≤ channelDiscProb (ρ₂ - ρ₁) p N A :=
    channelDiscProb_nonneg (Matrix.le_iff.mp hle) hp N hA
  have hadd : channelDiscProb ρ₂ p N A =
      channelDiscProb (ρ₂ - ρ₁) p N A + channelDiscProb ρ₁ p N A := by
    rw [← channelDiscProb_add, sub_add_cancel]
  linarith

/-- For a density matrix, channel ensemble, and POVM, the discrimination probability is at most
`1`. -/
theorem channelDiscProb_le_one {m k ι : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] [Fintype ι] {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix)
    {p : ι → ℝ} {N : ι → Matrix m m ℂ →CP Matrix k k ℂ} (hN : IsChannelEnsemble p N)
    {A : ι → Matrix k k ℂ} (hA : IsPOVM A) :
    channelDiscProb ρ p N A ≤ 1 := by
  classical
  rw [channelDiscProb_def, ← hN.2.1]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hA_le : A i ≤ 1 := by
    rw [← hA.2, Matrix.le_iff]
    have hsub : (∑ j : ι, A j) - A i = ∑ j ∈ Finset.univ.erase i, A j := by
      rw [← Finset.add_sum_erase Finset.univ A (Finset.mem_univ i), add_sub_cancel_left]
    rw [hsub]
    exact Matrix.posSemidef_sum _ fun j _ ↦ hA.1 j
  have hNρ : (N i ρ).IsDensityMatrix := (hN.2.2 i).map_isDensityMatrix hρ
  have hinner_le : Matrix.hermTraceInner (N i ρ) (A i) ≤ 1 := by
    have hnn := hNρ.posSemidef.hermTraceInner_nonneg (Matrix.le_iff.mp hA_le)
    rw [Matrix.hermTraceInner_sub_right, Matrix.hermTraceInner_def, Matrix.mul_one] at hnn
    have hre : (N i ρ).trace.re = 1 := hNρ.re_trace
    linarith
  exact (mul_le_mul_of_nonneg_left hinner_le (hN.1 i)).trans (mul_one _).le

end ChannelsAndPOVMs

/-! ### 2. Operational Advantage Characterization of Projective Robustness -/

section OperationalAdvantage

/-- Upper bound for simultaneous channel discrimination and channel exclusion: for any finite
index type `ι`, finite output space `k`, channel ensemble `{p_i, N_i}`, and POVMs `{A_i}`, `{B_i}`
with well-defined advantage ratio, the advantage of `ρ` over `F` is at most
`projRobustness F ρ`. -/
theorem channelDiscAdvantage_le_projRobustness {m k ι : Type*}
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [Fintype ι]
    {F : Set (Matrix m m ℂ)} (hF : IsResourceSet F) (hne : F.Nonempty)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix)
    {p : ι → ℝ} {N : ι → Matrix m m ℂ →CP Matrix k k ℂ} (hN : IsChannelEnsemble p N)
    {A B : ι → Matrix k k ℂ} (hA : IsPOVM A) (hB : IsPOVM B)
    (hBρ : 0 < channelDiscProb ρ p N B)
    (hBF : ∀ σ ∈ F, 0 < channelDiscProb σ p N B)
    (hsup_pos : 0 < ⨆ σ ∈ F,
      ENNReal.ofReal (channelDiscProb σ p N A / channelDiscProb σ p N B)) :
    ENNReal.ofReal (channelDiscProb ρ p N A / channelDiscProb ρ p N B) /
      (⨆ σ ∈ F, ENNReal.ofReal (channelDiscProb σ p N A / channelDiscProb σ p N B)) ≤
      projRobustness F ρ := by
  set M : ℝ≥0∞ := ⨆ σ ∈ F, ENNReal.ofReal (channelDiscProb σ p N A / channelDiscProb σ p N B)
  rcases eq_or_ne (projRobustness F ρ) ⊤ with htop | hntop
  · rw [htop]; exact le_top
  rcases eq_or_ne M ⊤ with hMtop | hMntop
  · rw [hMtop, ENNReal.div_top]; exact bot_le
  have hM0 : M ≠ 0 := hsup_pos.ne'
  obtain ⟨σ, hσ, lam, mu, hlam, hmu, hΩeq, hρle, hσle⟩ :=
    exists_projRobustness_witness_of_lt_top hF.1 hF.2 hne hρ (lt_top_iff_ne_top.mpr hntop)
  have hA_le : channelDiscProb ρ p N A ≤ lam * channelDiscProb σ p N A := by
    rw [← channelDiscProb_smul]
    exact channelDiscProb_mono hρle hN.1 N hA.1
  have hB_le : channelDiscProb σ p N B ≤ mu * channelDiscProb ρ p N B := by
    rw [← channelDiscProb_smul]
    exact channelDiscProb_mono hσle hN.1 N hB.1
  have hBσ : 0 < channelDiscProb σ p N B := hBF σ hσ
  have hreal_le : channelDiscProb ρ p N A / channelDiscProb ρ p N B ≤
      (lam * mu) * (channelDiscProb σ p N A / channelDiscProb σ p N B) := by
    rw [div_le_iff₀ hBρ, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hBσ]
    have hprod := mul_le_mul hA_le hB_le hBσ.le
      (mul_nonneg hlam (channelDiscProb_nonneg (hF.1 σ hσ).posSemidef hN.1 N hA.1))
    linarith
  rw [← hΩeq, ENNReal.div_le_iff hM0 hMntop]
  calc ENNReal.ofReal (channelDiscProb ρ p N A / channelDiscProb ρ p N B)
      ≤ ENNReal.ofReal ((lam * mu) * (channelDiscProb σ p N A / channelDiscProb σ p N B)) :=
        ENNReal.ofReal_le_ofReal hreal_le
    _ = ENNReal.ofReal (lam * mu) *
          ENNReal.ofReal (channelDiscProb σ p N A / channelDiscProb σ p N B) :=
        ENNReal.ofReal_mul (mul_nonneg hlam hmu)
    _ ≤ ENNReal.ofReal (lam * mu) * M :=
        mul_le_mul' le_rfl (le_iSup₂ (f := fun τ (_ : τ ∈ F) ↦
          ENNReal.ofReal (channelDiscProb τ p N A / channelDiscProb τ p N B)) σ hσ)

private def reindexCP {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (e : m ≃ k) : Matrix m m ℂ →CP Matrix k k ℂ where
  toFun X := Matrix.reindex e e X
  map_add' X₁ X₂ := by ext i j; simp [Matrix.reindex_apply]
  map_smul' c X := by ext i j; simp [Matrix.reindex_apply]
  map_cstarMatrix_nonneg' r M hM := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro y
    let x : Fin r → Matrix m m ℂ := fun p ↦ Matrix.reindex e.symm e.symm (y p)
    have hP : (∑ p : Fin r, ∑ q : Fin r, star (x p) * M p q * x q).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM x)
    have heq : (∑ p : Fin r, ∑ q : Fin r,
          star (y p) * (M.map (fun X ↦ Matrix.reindex e e X) p q) * y q) =
        (∑ p : Fin r, ∑ q : Fin r, star (x p) * M p q * x q).submatrix e.symm e.symm := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.mul_apply,
        CStarMatrix.map_apply, Matrix.star_apply, Matrix.reindex_apply, x]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Equiv.sum_comp e]
      simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, Equiv.symm_symm]
    change 0 ≤ ∑ p : Fin r, ∑ q : Fin r,
      star (y p) * (M.map (fun X ↦ Matrix.reindex e e X) p q) * y q
    rw [heq, Matrix.nonneg_iff_posSemidef]
    exact hP.submatrix e.symm

private lemma reindexCP_apply {m k : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] (e : m ≃ k) (X : Matrix m m ℂ) :
    reindexCP e X = Matrix.reindex e e X := rfl

private lemma reindexCP_isCPTP {m k : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] (e : m ≃ k) : IsCPTP (reindexCP e) := by
  intro X
  rw [reindexCP_apply]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun i ↦ X i i)

private lemma hermTraceInner_reindex {m k : Type*} [Fintype m] [Fintype k]
    (e : m ≃ k) (X Y : Matrix m m ℂ) :
    Matrix.hermTraceInner (Matrix.reindex e e X) (Matrix.reindex e e Y) =
      Matrix.hermTraceInner X Y := by
  rw [Matrix.hermTraceInner_def, Matrix.hermTraceInner_def]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Equiv.sum_comp e]
  simp only [Equiv.symm_apply_apply]

private lemma hermTraceInner_one_density {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    Matrix.hermTraceInner (1 : Matrix m m ℂ) ρ = 1 := by
  have hre : ρ.trace.re = 1 := hρ.re_trace
  rw [Matrix.hermTraceInner_def, Matrix.one_mul, hre]

private lemma isPOVM_binary_reindex {m k : Type*} [Fintype m] [DecidableEq k]
    (e : m ≃ k) {M : Matrix m m ℂ} (hM : M.PosSemidef) (hc : 0 < M.trace.re) :
    IsPOVM ![Matrix.reindex e e (M.trace.re⁻¹ • M),
      1 - Matrix.reindex e e (M.trace.re⁻¹ • M)] := by
  classical
  have hle : M.trace.re⁻¹ • M ≤ 1 := by
    have h := (Matrix.le_iff.mp (posSemidef_le_trace_smul_one hM)).smul (inv_nonneg.mpr hc.le)
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h
    exact Matrix.le_iff.mpr h
  refine ⟨fun i ↦ ?_, by simp [Fin.sum_univ_two]⟩
  fin_cases i
  · exact (hM.smul (inv_nonneg.mpr hc.le)).submatrix e.symm
  · have hsub : 1 - Matrix.reindex e e (M.trace.re⁻¹ • M) =
        Matrix.reindex e e (1 - M.trace.re⁻¹ • M) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply,
        EmbeddingLike.apply_eq_iff_eq]
    change (1 - Matrix.reindex e e (M.trace.re⁻¹ • M)).PosSemidef
    rw [hsub]
    exact (Matrix.le_iff.mp hle).submatrix e.symm

private lemma exists_binary_channelDisc_of_dual {m k : Type*}
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] (e : m ≃ k)
    {F : Set (Matrix m m ℂ)} (hF_dm : ∀ σ ∈ F, σ.IsDensityMatrix) (hne : F.Nonempty)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix)
    {A B : Matrix m m ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hBρ : Matrix.hermTraceInner B ρ = 1) (hBA : B - A ∈ freeDualCone F)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (p : Fin 2 → ℝ) (N : Fin 2 → Matrix m m ℂ →CP Matrix k k ℂ)
      (A_povm B_povm : Fin 2 → Matrix k k ℂ),
      IsChannelEnsemble p N ∧ IsPOVM A_povm ∧ IsPOVM B_povm ∧
      0 < channelDiscProb ρ p N B_povm ∧
      (∀ σ ∈ F, 0 < channelDiscProb σ p N B_povm) ∧
      0 < (⨆ σ ∈ F, ENNReal.ofReal
        (channelDiscProb σ p N A_povm / channelDiscProb σ p N B_povm)) ∧
      ENNReal.ofReal ((Matrix.hermTraceInner A ρ + δ) / (1 + δ)) ≤
        ENNReal.ofReal (channelDiscProb ρ p N A_povm / channelDiscProb ρ p N B_povm) /
          (⨆ σ ∈ F, ENNReal.ofReal
            (channelDiscProb σ p N A_povm / channelDiscProb σ p N B_povm)) := by
  let Aδ : Matrix m m ℂ := A + δ • 1
  let Bδ : Matrix m m ℂ := B + δ • 1
  have hAδ : Aδ.PosSemidef := hA.add (Matrix.PosSemidef.one.smul hδ.le)
  have hBδ : Bδ.PosSemidef := hB.add (Matrix.PosSemidef.one.smul hδ.le)
  have hAδ_inner : ∀ {ω : Matrix m m ℂ}, ω.IsDensityMatrix →
      Matrix.hermTraceInner Aδ ω = Matrix.hermTraceInner A ω + δ := fun hω ↦ by
    rw [Matrix.hermTraceInner_add_left, Matrix.hermTraceInner_smul_left,
      hermTraceInner_one_density hω, mul_one]
  have hBδ_inner : ∀ {ω : Matrix m m ℂ}, ω.IsDensityMatrix →
      Matrix.hermTraceInner Bδ ω = Matrix.hermTraceInner B ω + δ := fun hω ↦ by
    rw [Matrix.hermTraceInner_add_left, Matrix.hermTraceInner_smul_left,
      hermTraceInner_one_density hω, mul_one]
  have hAδ_pos : ∀ {ω : Matrix m m ℂ}, ω.IsDensityMatrix →
      0 < Matrix.hermTraceInner Aδ ω := fun hω ↦ by
    rw [hAδ_inner hω]; linarith [hA.hermTraceInner_nonneg hω.posSemidef]
  have hBδ_pos : ∀ {ω : Matrix m m ℂ}, ω.IsDensityMatrix →
      0 < Matrix.hermTraceInner Bδ ω := fun hω ↦ by
    rw [hBδ_inner hω]; linarith [hB.hermTraceInner_nonneg hω.posSemidef]
  let cA : ℝ := Aδ.trace.re
  let cB : ℝ := Bδ.trace.re
  have hcA : 0 < cA := by
    have hnn := hAδ.hermTraceInner_nonneg (Matrix.le_iff.mp (isDensityMatrix_le_one hρ))
    rw [Matrix.hermTraceInner_sub_right, Matrix.hermTraceInner_def, Matrix.mul_one] at hnn
    linarith [hAδ_pos hρ]
  have hcB : 0 < cB := by
    have hnn := hBδ.hermTraceInner_nonneg (Matrix.le_iff.mp (isDensityMatrix_le_one hρ))
    rw [Matrix.hermTraceInner_sub_right, Matrix.hermTraceInner_def, Matrix.mul_one] at hnn
    linarith [hBδ_pos hρ]
  let p : Fin 2 → ℝ := ![1, 0]
  let N : Fin 2 → Matrix m m ℂ →CP Matrix k k ℂ := fun _ ↦ reindexCP e
  let A_povm : Fin 2 → Matrix k k ℂ :=
    ![Matrix.reindex e e (cA⁻¹ • Aδ), 1 - Matrix.reindex e e (cA⁻¹ • Aδ)]
  let B_povm : Fin 2 → Matrix k k ℂ :=
    ![Matrix.reindex e e (cB⁻¹ • Bδ), 1 - Matrix.reindex e e (cB⁻¹ • Bδ)]
  have hN_ens : IsChannelEnsemble p N := by
    refine ⟨fun i ↦ ?_, by simp [p, Fin.sum_univ_two], fun _ ↦ reindexCP_isCPTP e⟩
    fin_cases i <;> simp [p]
  have hA_povm : IsPOVM A_povm := isPOVM_binary_reindex e hAδ hcA
  have hB_povm : IsPOVM B_povm := isPOVM_binary_reindex e hBδ hcB
  have hprobA : ∀ ω : Matrix m m ℂ,
      channelDiscProb ω p N A_povm = cA⁻¹ * Matrix.hermTraceInner Aδ ω := fun ω ↦ by
    simp only [channelDiscProb_def, Fin.sum_univ_two, p, N, A_povm, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, zero_mul, add_zero, reindexCP_apply, hermTraceInner_reindex,
      Matrix.hermTraceInner_smul_right, Matrix.hermTraceInner_comm ω Aδ]
  have hprobB : ∀ ω : Matrix m m ℂ,
      channelDiscProb ω p N B_povm = cB⁻¹ * Matrix.hermTraceInner Bδ ω := fun ω ↦ by
    simp only [channelDiscProb_def, Fin.sum_univ_two, p, N, B_povm, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, zero_mul, add_zero, reindexCP_apply, hermTraceInner_reindex,
      Matrix.hermTraceInner_smul_right, Matrix.hermTraceInner_comm ω Bδ]
  have hratio : ∀ ω : Matrix m m ℂ,
      channelDiscProb ω p N A_povm / channelDiscProb ω p N B_povm =
        (cB / cA) * (Matrix.hermTraceInner Aδ ω / Matrix.hermTraceInner Bδ ω) := fun ω ↦ by
    rw [hprobA ω, hprobB ω]; field_simp
  have hBρ_pos : 0 < channelDiscProb ρ p N B_povm := by
    rw [hprobB ρ]; exact mul_pos (inv_pos.mpr hcB) (hBδ_pos hρ)
  have hBF_pos : ∀ σ ∈ F, 0 < channelDiscProb σ p N B_povm := fun σ hσ ↦ by
    rw [hprobB σ]; exact mul_pos (inv_pos.mpr hcB) (hBδ_pos (hF_dm σ hσ))
  have hsup_pos : 0 < ⨆ σ ∈ F,
      ENNReal.ofReal (channelDiscProb σ p N A_povm / channelDiscProb σ p N B_povm) := by
    obtain ⟨σ₀, hσ₀⟩ := hne
    have hpos₀ : 0 < channelDiscProb σ₀ p N A_povm / channelDiscProb σ₀ p N B_povm := by
      rw [hratio σ₀]
      exact mul_pos (div_pos hcB hcA)
        (div_pos (hAδ_pos (hF_dm σ₀ hσ₀)) (hBδ_pos (hF_dm σ₀ hσ₀)))
    exact (ENNReal.ofReal_pos.mpr hpos₀).trans_le
      (le_iSup₂ (f := fun σ (_ : σ ∈ F) ↦
        ENNReal.ofReal (channelDiscProb σ p N A_povm / channelDiscProb σ p N B_povm)) σ₀ hσ₀)
  have hsup_le : (⨆ σ ∈ F,
      ENNReal.ofReal (channelDiscProb σ p N A_povm / channelDiscProb σ p N B_povm)) ≤
      ENNReal.ofReal (cB / cA) := by
    refine iSup₂_le fun σ hσ ↦ ENNReal.ofReal_le_ofReal ?_
    rw [hratio σ]
    have hsub : 0 ≤ Matrix.hermTraceInner (Bδ - Aδ) σ := by
      rw [show Bδ - Aδ = B - A by dsimp only [Aδ, Bδ]; abel]
      exact hBA.2 σ hσ
    rw [Matrix.hermTraceInner_sub_left] at hsub
    have hdiv_le : Matrix.hermTraceInner Aδ σ / Matrix.hermTraceInner Bδ σ ≤ 1 :=
      (div_le_one (hBδ_pos (hF_dm σ hσ))).mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left hdiv_le (div_pos hcB hcA).le).trans (mul_one _).le
  refine ⟨p, N, A_povm, B_povm, hN_ens, hA_povm, hB_povm, hBρ_pos, hBF_pos, hsup_pos, ?_⟩
  have hc_ne0 : ENNReal.ofReal (cB / cA) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (div_pos hcB hcA)
  calc ENNReal.ofReal ((Matrix.hermTraceInner A ρ + δ) / (1 + δ))
      = ENNReal.ofReal (Matrix.hermTraceInner Aδ ρ / Matrix.hermTraceInner Bδ ρ) := by
        rw [hAδ_inner hρ, hBδ_inner hρ, hBρ]
    _ = ENNReal.ofReal (cB / cA) *
          ENNReal.ofReal (Matrix.hermTraceInner Aδ ρ / Matrix.hermTraceInner Bδ ρ) /
          ENNReal.ofReal (cB / cA) := by
        rw [ENNReal.div_eq_inv_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel hc_ne0 ENNReal.ofReal_ne_top, one_mul]
    _ = ENNReal.ofReal (channelDiscProb ρ p N A_povm / channelDiscProb ρ p N B_povm) /
          ENNReal.ofReal (cB / cA) := by
        rw [← ENNReal.ofReal_mul (div_pos hcB hcA).le, ← hratio ρ]
    _ ≤ ENNReal.ofReal (channelDiscProb ρ p N A_povm / channelDiscProb ρ p N B_povm) /
          (⨆ σ ∈ F, ENNReal.ofReal
            (channelDiscProb σ p N A_povm / channelDiscProb σ p N B_povm)) :=
        ENNReal.div_le_div_left hsup_le _

private lemma projRobustness_le_sSup_of_binary {m : Type*} [Fintype m]
    {F : Set (Matrix m m ℂ)} (hF : IsConvexResourceSet F)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) {S : Set ℝ≥0∞}
    (hbin : ∀ A B : Matrix m m ℂ, A.PosSemidef → B.PosSemidef →
      Matrix.hermTraceInner B ρ = 1 → B - A ∈ freeDualCone F →
      ∀ δ : ℝ, 0 < δ → ENNReal.ofReal ((Matrix.hermTraceInner A ρ + δ) / (1 + δ)) ≤ sSup S) :
    projRobustness F ρ ≤ sSup S := by
  rw [projRobustness_eq_sSup_dual hF hρ]
  refine sSup_le ?_
  rintro _ ⟨A, B, hA, hB, hBρ, hBA, rfl⟩
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ (Matrix.hermTraceInner A ρ + 1 / (n + 1 : ℝ)) / (1 + 1 / (n + 1 : ℝ)))
      Filter.atTop (𝓝 (Matrix.hermTraceInner A ρ)) := by
    have h2 : Filter.Tendsto
        (fun n : ℕ ↦ (Matrix.hermTraceInner A ρ + 1 / (n + 1 : ℝ)) / (1 + 1 / (n + 1 : ℝ)))
        Filter.atTop (𝓝 ((Matrix.hermTraceInner A ρ + 0) / (1 + 0))) :=
      (((tendsto_const_nhds (x := Matrix.hermTraceInner A ρ)).add h0).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add h0) (by norm_num)).congr fun _ ↦ rfl
    simpa only [add_zero, div_one] using h2
  exact le_of_tendsto' (ENNReal.tendsto_ofReal hlim) fun n ↦
    hbin A B hA hB hBρ hBA (1 / (n + 1 : ℝ)) (by positivity)

/-- For any nonempty convex resource set `F` and density matrix `ρ`, the projective robustness
`projRobustness F ρ` equals the supremum of the simultaneous channel discrimination and exclusion
advantage over all finite channel ensembles on `M_m(ℂ)` and feasible POVMs `{A_i}`, `{B_i}`. -/
theorem sSup_channelDiscAdvantage_eq_projRobustness {m : Type*} [Fintype m] [DecidableEq m]
    {F : Set (Matrix m m ℂ)} (hF : IsConvexResourceSet F) (hne : F.Nonempty)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    sSup {r : ℝ≥0∞ | ∃ (n : ℕ) (p : Fin n → ℝ)
        (N : Fin n → Matrix m m ℂ →CP Matrix m m ℂ)
        (A B : Fin n → Matrix m m ℂ),
      IsChannelEnsemble p N ∧ IsPOVM A ∧ IsPOVM B ∧
      0 < channelDiscProb ρ p N B ∧
      (∀ σ ∈ F, 0 < channelDiscProb σ p N B) ∧
      0 < (⨆ σ ∈ F, ENNReal.ofReal (channelDiscProb σ p N A / channelDiscProb σ p N B)) ∧
      r = ENNReal.ofReal (channelDiscProb ρ p N A / channelDiscProb ρ p N B) /
        (⨆ σ ∈ F, ENNReal.ofReal (channelDiscProb σ p N A / channelDiscProb σ p N B))} =
      projRobustness F ρ := by
  refine le_antisymm (sSup_le ?_) (projRobustness_le_sSup_of_binary hF hρ ?_)
  · rintro _ ⟨n, p, N, A, B, hN, hA, hB, hBρ, hBF, hsup_pos, rfl⟩
    exact channelDiscAdvantage_le_projRobustness hF.toIsResourceSet hne hρ hN hA hB hBρ hBF
      hsup_pos
  · intro A B hA hB hBρ hBA δ hδ
    obtain ⟨p, N, A_povm, B_povm, hN, hAp, hBp, hBρp, hBFp, hsup, hle⟩ :=
      exists_binary_channelDisc_of_dual (Equiv.refl m)
        hF.toIsResourceSet.1 hne hρ hA hB hBρ hBA hδ
    exact hle.trans (le_sSup ⟨2, p, N, A_povm, B_povm, hN, hAp, hBp, hBρp, hBFp, hsup, rfl⟩)

/-- For any nonempty convex resource set `F` and density matrix `ρ`, the projective robustness
`projRobustness F ρ` equals the supremum of the simultaneous channel discrimination and exclusion
advantage over all finite channel ensembles with arbitrary finite output dimension `d` and all
feasible POVMs `{A_i}`, `{B_i}`. -/
theorem sSup_channelDiscAdvantage_fin_eq_projRobustness {m : Type*} [Fintype m] [DecidableEq m]
    {F : Set (Matrix m m ℂ)} (hF : IsConvexResourceSet F) (hne : F.Nonempty)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    sSup {r : ℝ≥0∞ | ∃ (n d : ℕ) (p : Fin n → ℝ)
        (N : Fin n → Matrix m m ℂ →CP Matrix (Fin d) (Fin d) ℂ)
        (A B : Fin n → Matrix (Fin d) (Fin d) ℂ),
      IsChannelEnsemble p N ∧ IsPOVM A ∧ IsPOVM B ∧
      0 < channelDiscProb ρ p N B ∧
      (∀ σ ∈ F, 0 < channelDiscProb σ p N B) ∧
      0 < (⨆ σ ∈ F, ENNReal.ofReal (channelDiscProb σ p N A / channelDiscProb σ p N B)) ∧
      r = ENNReal.ofReal (channelDiscProb ρ p N A / channelDiscProb ρ p N B) /
        (⨆ σ ∈ F, ENNReal.ofReal (channelDiscProb σ p N A / channelDiscProb σ p N B))} =
      projRobustness F ρ := by
  refine le_antisymm (sSup_le ?_) (projRobustness_le_sSup_of_binary hF hρ ?_)
  · rintro _ ⟨n, d, p, N, A, B, hN, hA, hB, hBρ, hBF, hsup_pos, rfl⟩
    exact channelDiscAdvantage_le_projRobustness hF.toIsResourceSet hne hρ hN hA hB hBρ hBF
      hsup_pos
  · intro A B hA hB hBρ hBA δ hδ
    let e : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
    obtain ⟨p, N, A_povm, B_povm, hN, hAp, hBp, hBρp, hBFp, hsup, hle⟩ :=
      exists_binary_channelDisc_of_dual e hF.toIsResourceSet.1 hne hρ hA hB hBρ hBA hδ
    exact hle.trans
      (le_sSup ⟨2, Fintype.card m, p, N, A_povm, B_povm, hN, hAp, hBp, hBρp, hBFp, hsup, rfl⟩)

end OperationalAdvantage

end Papers.arxiv_2112_11321
