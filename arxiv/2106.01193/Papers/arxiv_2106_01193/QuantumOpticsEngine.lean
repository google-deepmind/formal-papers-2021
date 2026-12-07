module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Lal Bera, Sergi Julià-Farré, Maciej
   Lewenstein, Manabendra Nath Bera, "Quantum Heat Engines with Carnot Efficiency at Maximum
   Power", arXiv:2106.01193 (v3), https://arxiv.org/abs/2106.01193, DOI:
   https://doi.org/10.1103/PhysRevResearch.4.013157. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Papers.arxiv_2106_01193.OneStepCycle
public import Papers.arxiv_2106_01193.QuantumOpticsEvolution

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Quantum-Optics Heat Engine Thermal Ensemble, Partial Trace, and Carnot-at-Maximum-Power

This module completes Section IV of `arXiv:2106.01193v3` on `CavityTwoLevelSpace`, proving
infinite-series bosonic Gibbs bath summability and partition-function divergence as `β₁ → 0⁺`,
well-definedness and density-matrix properties of the infinite-Fock reduced atomic state
`atomReducedMatrix`, intermediate atom–cavity entanglement (`purity < 1`), exact ensemble state
`ρ_S(τ) = (1 / Z_{B₁}) |1⟩⟨1|_S + (1 - 1 / Z_{B₁}) |2⟩⟨2|_S → |2⟩⟨2|_S`, First Law, Clausius
equality, Carnot efficiency, maximum power convergence, and a concrete non-vacuity witness under
standard Lean axioms.

## Main declarations

- **Bosonic Gibbs baths**: `bosonicPartitionFunction`, `summable_bosonicBoltzmann`,
  `bosonicPartitionFunction_eq`, `one_lt_bosonicPartitionFunction`,
  `tendsto_bosonicPartitionFunction_atTop`, `cavityBoltzmannProb`, `summable_cavityBoltzmannProb`,
  `tsum_cavityBoltzmannProb_eq_one`.
- **Infinite-Fock partial trace & entanglement**: `atomKetBra`, `isDensityMatrix_atomKetBra`,
  `atomReducedMatrix`, `trace_atomReducedMatrix`, `posSemidef_atomReducedMatrix`,
  `isDensityMatrix_atomReducedMatrix`, `atomReducedMatrix_cavityEvolutionUnitary_active`,
  `purity_atomReducedMatrix_cavityEvolutionUnitary_lt_one`.
- **Ensemble state, energetics & Carnot-at-maximum-power**: `cavityAtomState`,
  `cavityAtomState_eq`, `isDensityMatrix_cavityAtomState`, `cavityAtomState_at_pi_div_two_mul`,
  `tendsto_cavityAtomState_at_pi_div_two_mul`, `cavityAtomHamiltonian`, `cavityEnsembleWork`,
  `cavityEnsembleHotHeat`, `cavityEnsembleColdHeat`, `cavityEnsemble_energetics_eq`,
  `cavity_engine_carnot_at_max_power`, `exists_quantum_optics_carnot_engine`.

## Source correspondence

`QuantSup_PowerEff_PRR_V22.tex` (`arXiv:2106.01193v3`), Section IV
(`\label{sec:QObasedHE}`, lines 290–306).

## Formalization Notes

See `ErrataCounterexamples` for the consequences of the line 280 operator transposition on the
final ensemble atomic state and high-temperature limit.
-/

public section

namespace Papers.arxiv_2106_01193

noncomputable section

open Filter Topology
open scoped ENNReal InnerProductSpace ComplexOrder Matrix

/-! ### 1. Infinite-Series Bosonic Thermal Baths, Partial Trace, and Carnot-at-Maximum-Power -/

/-- Infinite-series bosonic mode partition function `Z(β, ħ, ω) = ∑' n, exp(-(β * ħ * ω * n))`. -/
def bosonicPartitionFunction (β ħ ω : ℝ) : ℝ :=
  ∑' n : ℕ, Real.exp (-(β * ħ * ω * (n : ℝ)))
theorem bosonicPartitionFunction_def (β ħ ω : ℝ) :
    bosonicPartitionFunction β ħ ω = ∑' n : ℕ, Real.exp (-(β * ħ * ω * (n : ℝ))) := by rfl

private lemma bosonicBoltzmann_eq_pow (β ħ ω : ℝ) (n : ℕ) :
    Real.exp (-(β * ħ * ω * (n : ℝ))) = (Real.exp (-(β * ħ * ω))) ^ n := by
  rw [← Real.exp_nat_mul]; congr 1; ring

/-- Summability of the bosonic Boltzmann series for `0 < β`, `0 < ħ`, `0 < ω`. -/
theorem summable_bosonicBoltzmann {β ħ ω : ℝ} (hβ : 0 < β) (hħ : 0 < ħ) (hω : 0 < ω) :
    Summable fun n : ℕ ↦ Real.exp (-(β * ħ * ω * (n : ℝ))) := by
  simp_rw [bosonicBoltzmann_eq_pow]
  exact summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (mul_pos hβ hħ) hω)))

/-- Closed-form geometric sum `bosonicPartitionFunction β ħ ω = (1 - exp(-(β * ħ * ω)))⁻¹`. -/
theorem bosonicPartitionFunction_eq {β ħ ω : ℝ} (hβ : 0 < β) (hħ : 0 < ħ) (hω : 0 < ω) :
    bosonicPartitionFunction β ħ ω = (1 - Real.exp (-(β * ħ * ω)))⁻¹ := by
  rw [bosonicPartitionFunction_def]; simp_rw [bosonicBoltzmann_eq_pow]
  exact tsum_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (mul_pos hβ hħ) hω)))

/-- For `0 < β`, `0 < ħ`, `0 < ω`, `1 < bosonicPartitionFunction β ħ ω`. -/
theorem one_lt_bosonicPartitionFunction {β ħ ω : ℝ} (hβ : 0 < β) (hħ : 0 < ħ) (hω : 0 < ω) :
    1 < bosonicPartitionFunction β ħ ω := by
  rw [bosonicPartitionFunction_eq hβ hħ hω]
  have hlt1 : Real.exp (-(β * ħ * ω)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (mul_pos hβ hħ) hω))
  exact one_lt_inv_iff₀.mpr ⟨by linarith, by linarith [Real.exp_pos (-(β * ħ * ω))]⟩

/-- Strict positivity `0 < bosonicPartitionFunction β ħ ω` for `0 < β`, `0 < ħ`, `0 < ω`. -/
theorem bosonicPartitionFunction_pos {β ħ ω : ℝ} (hβ : 0 < β) (hħ : 0 < ħ) (hω : 0 < ω) :
    0 < bosonicPartitionFunction β ħ ω :=
  zero_lt_one.trans (one_lt_bosonicPartitionFunction hβ hħ hω)

/-- High-temperature divergence `bosonicPartitionFunction β₁ ħ ω → +∞` as `β₁ → 0⁺`. -/
theorem tendsto_bosonicPartitionFunction_atTop {ħ ω : ℝ} (hħ : 0 < ħ) (hω : 0 < ω) :
    Tendsto (fun β₁ ↦ bosonicPartitionFunction β₁ ħ ω) (𝓝[>] 0) atTop := by
  have h0 : Tendsto (fun β₁ : ℝ ↦ 1 - Real.exp (-(β₁ * ħ * ω))) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc := (by fun_prop : Continuous fun β₁ : ℝ ↦ 1 - Real.exp (-(β₁ * ħ * ω))).tendsto 0
      simpa using hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with β₁ hβ₁
      simp only [Set.mem_Ioi] at hβ₁ ⊢
      linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (mul_pos hβ₁ hħ) hω))]
  refine (tendsto_inv_nhdsGT_zero.comp h0).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β₁ hβ₁
  exact (bosonicPartitionFunction_eq hβ₁ hħ hω).symm

/-- Two-mode Boltzmann joint photon-number probability
`p_{n,m} = exp(-β₁ ħ ω₁ n - β₂ ħ ω₂ m) / (Z_{B₁} Z_{B₂})`. -/
def cavityBoltzmannProb (β₁ β₂ ħ ω₁ ω₂ : ℝ) (nm : ℕ × ℕ) : ℝ :=
  Real.exp (-(β₁ * ħ * ω₁ * nm.1) - (β₂ * ħ * ω₂ * nm.2)) /
    (bosonicPartitionFunction β₁ ħ ω₁ * bosonicPartitionFunction β₂ ħ ω₂)
theorem cavityBoltzmannProb_def (β₁ β₂ ħ ω₁ ω₂ : ℝ) (nm : ℕ × ℕ) :
    cavityBoltzmannProb β₁ β₂ ħ ω₁ ω₂ nm =
      Real.exp (-(β₁ * ħ * ω₁ * nm.1) - (β₂ * ħ * ω₂ * nm.2)) /
        (bosonicPartitionFunction β₁ ħ ω₁ * bosonicPartitionFunction β₂ ħ ω₂) := by rfl
@[simp, grind =] theorem cavityBoltzmannProb_mk (β₁ β₂ ħ ω₁ ω₂ : ℝ) (n m : ℕ) :
    cavityBoltzmannProb β₁ β₂ ħ ω₁ ω₂ (n, m) =
      Real.exp (-(β₁ * ħ * ω₁ * n) - (β₂ * ħ * ω₂ * m)) /
        (bosonicPartitionFunction β₁ ħ ω₁ * bosonicPartitionFunction β₂ ħ ω₂) := by rfl

private lemma cavityBoltzmannProb_eq_mul (β₁ β₂ ħ ω₁ ω₂ : ℝ) (nm : ℕ × ℕ) :
    cavityBoltzmannProb β₁ β₂ ħ ω₁ ω₂ nm =
      (Real.exp (-(β₁ * ħ * ω₁ * nm.1)) / bosonicPartitionFunction β₁ ħ ω₁) *
        (Real.exp (-(β₂ * ħ * ω₂ * nm.2)) / bosonicPartitionFunction β₂ ħ ω₂) := by
  rw [cavityBoltzmannProb_def, sub_eq_add_neg, Real.exp_add, div_mul_div_comm]

/-- Nonnegativity of `cavityBoltzmannProb` for positive inverse temperatures and frequencies. -/
theorem cavityBoltzmannProb_nonneg {β₁ β₂ ħ ω₁ ω₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hħ : 0 < ħ) (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (nm : ℕ × ℕ) :
    0 ≤ cavityBoltzmannProb β₁ β₂ ħ ω₁ ω₂ nm := by
  rw [cavityBoltzmannProb_def]
  exact div_nonneg (Real.exp_pos _).le (mul_pos (bosonicPartitionFunction_pos hβ₁ hħ hω₁)
    (bosonicPartitionFunction_pos hβ₂ hħ hω₂)).le

/-- Joint summability of `cavityBoltzmannProb` over `ℕ × ℕ`. -/
theorem summable_cavityBoltzmannProb {β₁ β₂ ħ ω₁ ω₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hħ : 0 < ħ) (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) :
    Summable (cavityBoltzmannProb β₁ β₂ ħ ω₁ ω₂) := by
  rw [funext (cavityBoltzmannProb_eq_mul β₁ β₂ ħ ω₁ ω₂)]
  exact Summable.mul_of_nonneg ((summable_bosonicBoltzmann hβ₁ hħ hω₁).div_const _)
    ((summable_bosonicBoltzmann hβ₂ hħ hω₂).div_const _)
    (fun _ ↦ div_nonneg (Real.exp_pos _).le (bosonicPartitionFunction_pos hβ₁ hħ hω₁).le)
    (fun _ ↦ div_nonneg (Real.exp_pos _).le (bosonicPartitionFunction_pos hβ₂ hħ hω₂).le)

/-- Normalization `∑' nm : ℕ × ℕ, cavityBoltzmannProb β₁ β₂ ħ ω₁ ω₂ nm = 1`. -/
theorem tsum_cavityBoltzmannProb_eq_one {β₁ β₂ ħ ω₁ ω₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hħ : 0 < ħ) (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) :
    ∑' nm : ℕ × ℕ, cavityBoltzmannProb β₁ β₂ ħ ω₁ ω₂ nm = 1 := by
  have h1 := (summable_bosonicBoltzmann hβ₁ hħ hω₁).div_const (bosonicPartitionFunction β₁ ħ ω₁)
  have h2 := (summable_bosonicBoltzmann hβ₂ hħ hω₂).div_const (bosonicPartitionFunction β₂ ħ ω₂)
  have h12 := (summable_cavityBoltzmannProb hβ₁ hβ₂ hħ hω₁ hω₂).congr
    (cavityBoltzmannProb_eq_mul β₁ β₂ ħ ω₁ ω₂)
  simp_rw [cavityBoltzmannProb_eq_mul, ← h1.tsum_mul_tsum h2 h12, tsum_div_const,
    ← bosonicPartitionFunction_def, div_self (bosonicPartitionFunction_pos hβ₁ hħ hω₁).ne',
    div_self (bosonicPartitionFunction_pos hβ₂ hħ hω₂).ne', mul_one]

private lemma tsum_cavityBoltzmannProb_ite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {β₁ β₂ ħ ω₁ ω₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hħ : 0 < ħ)
    (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (v₀ v₁ : E) :
    (∑' nm : ℕ × ℕ, cavityBoltzmannProb β₁ β₂ ħ ω₁ ω₂ nm • (if nm.1 = 0 then v₀ else v₁)) =
      (bosonicPartitionFunction β₁ ħ ω₁)⁻¹ • v₀ +
        (1 - (bosonicPartitionFunction β₁ ħ ω₁)⁻¹) • v₁ := by
  let Z₁ := bosonicPartitionFunction β₁ ħ ω₁
  have hZ₁ : 0 < Z₁ := bosonicPartitionFunction_pos hβ₁ hħ hω₁
  let p := cavityBoltzmannProb β₁ β₂ ħ ω₁ ω₂
  have hp_sum : Summable p := summable_cavityBoltzmannProb hβ₁ hβ₂ hħ hω₁ hω₂
  let v : ℕ → E := fun n ↦ if n = 0 then v₀ else v₁
  let F : ℕ × ℕ → E := fun nm ↦ p nm • v nm.1
  have hF_sum : Summable F := by
    refine Summable.of_norm_bounded (g := fun nm ↦ p nm * (‖v₀‖ + ‖v₁‖))
      (hp_sum.mul_right _) fun nm ↦ ?_
    have hp_nn := cavityBoltzmannProb_nonneg hβ₁ hβ₂ hħ hω₁ hω₂ nm
    dsimp [F, v]; rw [norm_smul, Real.norm_of_nonneg hp_nn]
    refine mul_le_mul_of_nonneg_left ?_ hp_nn
    split_ifs <;> [exact le_add_of_nonneg_right (norm_nonneg _);
      exact le_add_of_nonneg_left (norm_nonneg _)]
  have hF_row : ∀ n : ℕ, Summable fun m : ℕ ↦ F (n, m) :=
    fun n ↦ hF_sum.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2
  let q : ℕ → ℝ := fun n ↦ Real.exp (-(β₁ * ħ * ω₁ * n)) / Z₁
  have hq_sum : Summable q := (summable_bosonicBoltzmann hβ₁ hħ hω₁).div_const Z₁
  have hrow_eq : ∀ n : ℕ, (∑' m : ℕ, F (n, m)) = q n • v n := fun n ↦ by
    have hpn : Summable fun m : ℕ ↦ p (n, m) :=
      hp_sum.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2
    change (∑' m : ℕ, p (n, m) • v n) = q n • v n
    rw [(hpn.hasSum.smul_const (v n)).tsum_eq]
    congr 1; simp_rw [p, cavityBoltzmannProb_eq_mul, tsum_mul_left, tsum_div_const,
      ← bosonicPartitionFunction_def, div_self (bosonicPartitionFunction_pos hβ₂ hħ hω₂).ne',
      mul_one]; rfl
  have hq_succ : ∑' k : ℕ, q (k + 1) = 1 - Z₁⁻¹ := by
    have htot : ∑' n : ℕ, q n = 1 := by
      dsimp [q]; rw [tsum_div_const, ← bosonicPartitionFunction_def, div_self hZ₁.ne']
    have hsplit := tsum_eq_zero_add' (hq_sum.comp_injective (add_left_injective 1))
    have hq0 : q 0 = Z₁⁻¹ := by simp [q, one_div]
    linarith
  change ∑' nm : ℕ × ℕ, F nm = Z₁⁻¹ • v₀ + (1 - Z₁⁻¹) • v₁
  have hrow_sum : Summable fun n : ℕ ↦ ∑' m : ℕ, F (n, m) :=
    (hF_sum.hasSum.prod_fiberwise fun n ↦ (hF_row n).hasSum).summable
  rw [hF_sum.tsum_prod' hF_row, tsum_eq_zero_add' (hrow_sum.comp_injective (add_left_injective 1)),
    hrow_eq 0]; simp_rw [hrow_eq]
  have hsucc_eq : (∑' k : ℕ, q (k + 1) • v (k + 1)) = (1 - Z₁⁻¹) • v₁ := by
    have hqs : Summable fun k : ℕ ↦ q (k + 1) := hq_sum.comp_injective (add_left_injective 1)
    change (∑' k : ℕ, q (k + 1) • v₁) = _
    rw [(hqs.hasSum.smul_const v₁).tsum_eq, hq_succ]
  rw [hsucc_eq]; simp [q, v, one_div]

/-- Rank-one projector `|s⟩⟨s|_S` (`s = 0` for `|1⟩⟨1|_S`, `s = 1` for `|2⟩⟨2|_S`) on `Fin 2`. -/
def atomKetBra (s : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single s s 1
theorem atomKetBra_def (s : Fin 2) : atomKetBra s = Matrix.single s s 1 := by rfl
@[simp, grind =] theorem atomKetBra_apply (s i j : Fin 2) :
    atomKetBra s i j = if s = i ∧ s = j then 1 else 0 := by rw [atomKetBra_def, Matrix.single_apply]
@[simp, grind =] theorem trace_atomKetBra (s : Fin 2) : (atomKetBra s).trace = 1 := by
  fin_cases s <;> simp [Matrix.trace, atomKetBra_apply]

/-- `atomKetBra s` is positive semidefinite. -/
theorem posSemidef_atomKetBra (s : Fin 2) : (atomKetBra s).PosSemidef := by
  have hsq : atomKetBra s = (atomKetBra s)ᴴ * atomKetBra s := by
    ext i j; fin_cases s <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, atomKetBra_apply]
  rw [hsq]; exact Matrix.posSemidef_conjTranspose_mul_self (atomKetBra s)

/-- `atomKetBra s` is a quantum density matrix. -/
theorem isDensityMatrix_atomKetBra (s : Fin 2) : (atomKetBra s).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_atomKetBra s, trace_atomKetBra s⟩

private def atomSliceLp (ψ : CavityTwoLevelSpace) (s : Fin 2) : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 :=
  ⟨fun nm ↦ ψ (nm.1, nm.2, s), by
    refine memℓp_gen' (C := ‖ψ‖ ^ (2 : ℝ≥0∞).toReal) fun S ↦ ?_
    have hinj : Set.InjOn (fun nm : ℕ × ℕ ↦ ((nm.1, nm.2, s) : CavityTwoLevelIdx)) ↑S := by
      rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1
    rw [← Finset.sum_image (f := fun idx : CavityTwoLevelIdx ↦ ‖ψ idx‖ ^ (2 : ℝ≥0∞).toReal) hinj]
    exact lp.sum_rpow_le_norm_rpow (by simp) ψ _⟩

/-- Infinite-Fock partial trace `Tr_{B₁ B₂}[|ψ⟩⟨ψ|]` onto the two-level working atom. -/
def atomReducedMatrix (ψ : CavityTwoLevelSpace) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ ∑' nm : ℕ × ℕ, ψ (nm.1, nm.2, i) * star (ψ (nm.1, nm.2, j))
theorem atomReducedMatrix_def (ψ : CavityTwoLevelSpace) :
    atomReducedMatrix ψ =
      Matrix.of fun i j ↦ ∑' nm : ℕ × ℕ, ψ (nm.1, nm.2, i) * star (ψ (nm.1, nm.2, j)) := by rfl
@[simp, grind =] theorem atomReducedMatrix_apply (ψ : CavityTwoLevelSpace) (i j : Fin 2) :
    atomReducedMatrix ψ i j =
      ∑' nm : ℕ × ℕ, ψ (nm.1, nm.2, i) * star (ψ (nm.1, nm.2, j)) := by rfl

/-- Summability of every matrix entry of `atomReducedMatrix ψ` via `ℓ²(ℕ × ℕ, ℂ)` inner product. -/
theorem summable_atomReducedMatrix_entry (ψ : CavityTwoLevelSpace) (i j : Fin 2) :
    Summable fun nm : ℕ × ℕ ↦ ψ (nm.1, nm.2, i) * star (ψ (nm.1, nm.2, j)) := by
  refine (lp.summable_inner (𝕜 := ℂ) (atomSliceLp ψ j) (atomSliceLp ψ i)).congr fun nm ↦ ?_
  rw [RCLike.inner_apply, Complex.star_def]; rfl

/-- Trace identity `(atomReducedMatrix ψ).trace = (‖ψ‖ ^ 2 : ℂ)`. -/
@[simp, grind =] theorem trace_atomReducedMatrix (ψ : CavityTwoLevelSpace) :
    (atomReducedMatrix ψ).trace = (‖ψ‖ ^ 2 : ℂ) := by
  let e : Fin 2 × (ℕ × ℕ) ≃ CavityTwoLevelIdx :=
    ⟨fun x ↦ (x.2.1, x.2.2, x.1), fun y ↦ (y.2.2, (y.1, y.2.1)),
      fun ⟨_, ⟨_, _⟩⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  let g : Fin 2 × (ℕ × ℕ) → ℂ := fun x ↦ ⟪ψ (e x), ψ (e x)⟫_ℂ
  have hg : Summable g := (lp.summable_inner (𝕜 := ℂ) ψ ψ).comp_injective e.injective
  have hrow : ∀ s : Fin 2, Summable fun nm : ℕ × ℕ ↦ g (s, nm) :=
    fun s ↦ hg.comp_injective (Prod.mk_right_injective s)
  have hslice : ∀ s : Fin 2, atomReducedMatrix ψ s s = ∑' nm : ℕ × ℕ, g (s, nm) := fun s ↦ by
    rw [atomReducedMatrix_apply]
    refine tsum_congr fun nm ↦ ?_
    change ψ (nm.1, nm.2, s) * star (ψ (nm.1, nm.2, s)) = ⟪ψ (nm.1, nm.2, s), ψ (nm.1, nm.2, s)⟫_ℂ
    rw [RCLike.inner_apply, Complex.star_def, mul_comm]
  have hnorm : (‖ψ‖ ^ 2 : ℂ) = ∑' i : CavityTwoLevelIdx, ⟪ψ i, ψ i⟫_ℂ := by
    rw [← lp.inner_eq_tsum (f := ψ) (g := ψ), inner_self_eq_norm_sq_to_K]
    rfl
  have hfin : (∑' s : Fin 2, ∑' nm : ℕ × ℕ, g (s, nm)) =
      (∑' nm : ℕ × ℕ, g (0, nm)) + (∑' nm : ℕ × ℕ, g (1, nm)) := by
    rw [tsum_eq_sum (s := Finset.univ) fun x hx ↦ (hx (Finset.mem_univ x)).elim,
      Fin.sum_univ_two]
  calc (atomReducedMatrix ψ).trace
      = (∑' nm : ℕ × ℕ, g (0, nm)) + (∑' nm : ℕ × ℕ, g (1, nm)) := by
        rw [Matrix.trace_fin_two, hslice 0, hslice 1]
    _ = ∑' s : Fin 2, ∑' nm : ℕ × ℕ, g (s, nm) := hfin.symm
    _ = ∑' x : Fin 2 × (ℕ × ℕ), g x := (hg.tsum_prod' hrow).symm
    _ = ∑' i : CavityTwoLevelIdx, ⟪ψ i, ψ i⟫_ℂ := e.tsum_eq fun i ↦ ⟪ψ i, ψ i⟫_ℂ
    _ = (‖ψ‖ ^ 2 : ℂ) := hnorm.symm

/-- `atomReducedMatrix ψ` is positive semidefinite for every `ψ : CavityTwoLevelSpace`. -/
theorem posSemidef_atomReducedMatrix (ψ : CavityTwoLevelSpace) :
    (atomReducedMatrix ψ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨?_, fun v ↦ ?_⟩
  · ext i j; rw [Matrix.conjTranspose_apply, atomReducedMatrix_apply, atomReducedMatrix_apply,
      Complex.star_def, Complex.conj_tsum]; exact tsum_congr fun nm ↦ by simp [mul_comm]
  · let g : ℕ × ℕ → ℂ := fun nm ↦ star (v 0) * ψ (nm.1, nm.2, 0) + star (v 1) * ψ (nm.1, nm.2, 1)
    have h00 := (summable_atomReducedMatrix_entry ψ 0 0).mul_left (star (v 0) * v 0)
    have h01 := (summable_atomReducedMatrix_entry ψ 0 1).mul_left (star (v 0) * v 1)
    have h10 := (summable_atomReducedMatrix_entry ψ 1 0).mul_left (star (v 1) * v 0)
    have h11 := (summable_atomReducedMatrix_entry ψ 1 1).mul_left (star (v 1) * v 1)
    have hrew : ∀ (c : ℂ) (f : ℕ × ℕ → ℂ) (d : ℂ),
        c * ((∑' nm, f nm) * d) = ∑' nm, (c * d) * f nm := fun c f d ↦ by
      rw [mul_comm _ d, ← mul_assoc, ← tsum_mul_left]
    have hquad : star v ⬝ᵥ (atomReducedMatrix ψ *ᵥ v) = ∑' nm : ℕ × ℕ, ((‖g nm‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
        atomReducedMatrix_apply, mul_add]
      rw [hrew, hrew, hrew, hrew, ← h00.tsum_add h01, ← h10.tsum_add h11,
        ← (h00.add h01).tsum_add (h10.add h11)]
      refine tsum_congr fun nm ↦ ?_
      rw [show ((‖g nm‖ ^ 2 : ℝ) : ℂ) = g nm * star (g nm) by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]]
      simp only [g, star_add, star_mul, star_star]; ring
    rw [hquad, ← Complex.ofReal_tsum, Complex.nonneg_iff]
    exact ⟨tsum_nonneg fun nm ↦ sq_nonneg _, rfl⟩

/-- When `‖ψ‖ = 1`, `atomReducedMatrix ψ` is a quantum density matrix on `Fin 2`. -/
theorem isDensityMatrix_atomReducedMatrix {ψ : CavityTwoLevelSpace} (hψ : ‖ψ‖ = 1) :
    (atomReducedMatrix ψ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_atomReducedMatrix ψ,
    by rw [trace_atomReducedMatrix, hψ]; simp⟩

@[simp, grind =] theorem atomReducedMatrix_fockAtomKet (n m : ℕ) (s : Fin 2) :
    atomReducedMatrix (fockAtomKet n m s) = atomKetBra s := by
  ext i j; rw [atomReducedMatrix_apply, tsum_eq_single (n, m)]
  · fin_cases s <;> fin_cases i <;> fin_cases j <;> simp [fockAtomKet_apply, atomKetBra_apply]
  · rintro ⟨r, c⟩ hne
    have hne' : ∀ t : Fin 2, (r, c, t) ≠ (n, m, s) := fun t h ↦ by simp_all
    simp [fockAtomKet_apply, hne' i, hne' j]

private lemma activeBlock_coeff (k m : ℕ) {ħ : ℝ} (hħ : ħ ≠ 0) (g t : ℝ) :
    let ψ := cavityEvolutionUnitary ħ g t (fockAtomKet (k + 1) m 0)
    (∀ nm : ℕ × ℕ, ψ (nm.1, nm.2, 0) = if nm = (k + 1, m) then (Real.cos (g * t) : ℂ) else 0) ∧
      (∀ nm : ℕ × ℕ, ψ (nm.1, nm.2, 1) =
        if nm = (k, m + 1) then -(Complex.I * (Real.sin (g * t) : ℂ)) else 0) := by
  intro ψ
  have hψ : ∀ idx : CavityTwoLevelIdx, ψ idx =
      (Real.cos (g * t) : ℂ) * fockAtomKet (k + 1) m 0 idx -
        (Complex.I * (Real.sin (g * t) : ℂ)) * fockAtomKet k (m + 1) 1 idx := fun idx ↦ by
    rw [show ψ = _ from cavityEvolutionUnitary_fockAtomKet_active (by omega) m hħ g t,
      QuantumInformation.rabiGeodesic_def]
    rfl
  constructor <;> intro ⟨r, c⟩ <;> rw [hψ, fockAtomKet_apply, fockAtomKet_apply]
  · have hne : ((r, c, (0 : Fin 2)) : CavityTwoLevelIdx) ≠ (k, m + 1, 1) := by
      intro h; exact absurd (Prod.mk.inj (Prod.mk.inj h).2).2 (by decide)
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne, mul_zero, sub_zero]
    by_cases h : (r, c) = (k + 1, m)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      rw [ite_eq_left_iff.mpr fun h0 ↦ (h0 rfl).elim,
        ite_eq_left_iff.mpr fun h0 ↦ (h0 rfl).elim, mul_one]
    · have hne0 : ((r, c, (0 : Fin 2)) : CavityTwoLevelIdx) ≠ (k + 1, m, 0) := by
        intro h0; exact h (Prod.ext (Prod.mk.inj h0).1 (Prod.mk.inj (Prod.mk.inj h0).2).1)
      rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne0,
        ite_eq_right_iff.mpr fun h0 ↦ (h h0).elim, mul_zero]
  · have hne : ((r, c, (1 : Fin 2)) : CavityTwoLevelIdx) ≠ (k + 1, m, 0) := by
      intro h; exact absurd (Prod.mk.inj (Prod.mk.inj h).2).2 (by decide)
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne, mul_zero, zero_sub]
    by_cases h : (r, c) = (k, m + 1)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      rw [ite_eq_left_iff.mpr fun h0 ↦ (h0 rfl).elim,
        ite_eq_left_iff.mpr fun h0 ↦ (h0 rfl).elim, mul_one]
    · have hne1 : ((r, c, (1 : Fin 2)) : CavityTwoLevelIdx) ≠ (k, m + 1, 1) := by
        intro h0; exact h (Prod.ext (Prod.mk.inj h0).1 (Prod.mk.inj (Prod.mk.inj h0).2).1)
      rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne1,
        ite_eq_right_iff.mpr fun h0 ↦ (h h0).elim, mul_zero, neg_zero]

/-- Reduced atomic state along an active Fock block `1 ≤ n` (`ħ ≠ 0`):
`atomReducedMatrix (U(t) |n, m, 0⟩) = cos²(g t) |1⟩⟨1|_S + sin²(g t) |2⟩⟨2|_S`. -/
theorem atomReducedMatrix_cavityEvolutionUnitary_active {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    {ħ : ℝ} (hħ : ħ ≠ 0) (g t : ℝ) :
    atomReducedMatrix (cavityEvolutionUnitary ħ g t (fockAtomKet n m 0)) =
      Real.cos (g * t) ^ 2 • atomKetBra 0 + Real.sin (g * t) ^ 2 • atomKetBra 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hn
  obtain ⟨hval0, hval1⟩ := activeBlock_coeff k m hħ g t
  set ψ := cavityEvolutionUnitary ħ g t (fockAtomKet (k + 1) m 0)
  have he00 : atomReducedMatrix ψ 0 0 = ((Real.cos (g * t) ^ 2 : ℝ) : ℂ) := by
    have h0 : (fun nm : ℕ × ℕ ↦ ψ (nm.1, nm.2, 0) * star (ψ (nm.1, nm.2, 0))) =
        fun nm ↦ if nm = (k + 1, m) then ((Real.cos (g * t) ^ 2 : ℝ) : ℂ) else 0 :=
      funext fun nm ↦ by
        rw [hval0 nm]; split_ifs
        · rw [Complex.star_def, Complex.conj_ofReal, ← sq, Complex.ofReal_pow]
        · rw [star_zero, mul_zero]
    rw [atomReducedMatrix_apply, h0, tsum_ite_eq]
  have he01 : atomReducedMatrix ψ 0 1 = 0 := by
    have h0 : (fun nm : ℕ × ℕ ↦ ψ (nm.1, nm.2, 0) * star (ψ (nm.1, nm.2, 1))) = fun _ ↦ 0 :=
      funext fun nm ↦ by
        rw [hval0 nm, hval1 nm]; split_ifs with h1 h2
        · exfalso; have := (Prod.mk.inj (h1.symm.trans h2)).1; omega
        · rw [star_zero, mul_zero]
        · rw [zero_mul]
        · rw [zero_mul]
    rw [atomReducedMatrix_apply, h0, tsum_zero]
  have he10 : atomReducedMatrix ψ 1 0 = 0 := by
    have h0 : (fun nm : ℕ × ℕ ↦ ψ (nm.1, nm.2, 1) * star (ψ (nm.1, nm.2, 0))) = fun _ ↦ 0 :=
      funext fun nm ↦ by
        rw [hval1 nm, hval0 nm]; split_ifs with h1 h2
        · exfalso; have := (Prod.mk.inj (h2.symm.trans h1)).1; omega
        · rw [star_zero, mul_zero]
        · rw [zero_mul]
        · rw [zero_mul]
    rw [atomReducedMatrix_apply, h0, tsum_zero]
  have he11 : atomReducedMatrix ψ 1 1 = ((Real.sin (g * t) ^ 2 : ℝ) : ℂ) := by
    have h0 : (fun nm : ℕ × ℕ ↦ ψ (nm.1, nm.2, 1) * star (ψ (nm.1, nm.2, 1))) =
        fun nm ↦ if nm = (k, m + 1) then ((Real.sin (g * t) ^ 2 : ℝ) : ℂ) else 0 :=
      funext fun nm ↦ by
        rw [hval1 nm]; split_ifs
        · simp only [star_neg, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
          calc (-(Complex.I * (Real.sin (g * t) : ℂ))) * (-(-(Complex.I) * (Real.sin (g * t) : ℂ)))
              = -(Complex.I * Complex.I) * (Real.sin (g * t) : ℂ) ^ 2 := by ring
            _ = ((Real.sin (g * t) ^ 2 : ℝ) : ℂ) := by rw [Complex.I_mul_I]; push_cast; ring
        · rw [star_zero, mul_zero]
    rw [atomReducedMatrix_apply, h0, tsum_ite_eq]
  ext i j
  fin_cases i <;> fin_cases j
  · change atomReducedMatrix ψ 0 0 =
      (Real.cos (g * t) ^ 2 • atomKetBra 0 + Real.sin (g * t) ^ 2 • atomKetBra 1) 0 0
    rw [he00, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      atomKetBra_apply, atomKetBra_apply, Complex.real_smul, Complex.real_smul]
    simp only [Fin.isValue, and_self, ↓reduceIte, mul_one, Fin.reduceEq, mul_zero, add_zero]
  · change atomReducedMatrix ψ 0 1 =
      (Real.cos (g * t) ^ 2 • atomKetBra 0 + Real.sin (g * t) ^ 2 • atomKetBra 1) 0 1
    rw [he01]; simp [atomKetBra_apply]
  · change atomReducedMatrix ψ 1 0 =
      (Real.cos (g * t) ^ 2 • atomKetBra 0 + Real.sin (g * t) ^ 2 • atomKetBra 1) 1 0
    rw [he10]; simp [atomKetBra_apply]
  · change atomReducedMatrix ψ 1 1 =
      (Real.cos (g * t) ^ 2 • atomKetBra 0 + Real.sin (g * t) ^ 2 • atomKetBra 1) 1 1
    rw [he11, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      atomKetBra_apply, atomKetBra_apply, Complex.real_smul, Complex.real_smul]
    simp only [Fin.isValue, Fin.reduceEq, and_self, ↓reduceIte, mul_zero, zero_add, mul_one]

/-- **Genuine atom–cavity entanglement at intermediate times**: for `1 ≤ n`, `ħ ≠ 0`, and
`∀ z : ℤ, g * t ≠ z * (π / 2)`, the reduced atomic density matrix of `U(t) |n, m, 0⟩` has purity
`cos⁴(g t) + sin⁴(g t) < 1`, hence `U(t) |n, m, 0⟩` is not a product state `φ_{B₁B₂} ⊗ χ_S`. -/
theorem purity_atomReducedMatrix_cavityEvolutionUnitary_lt_one {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    {ħ g t : ℝ} (hħ : ħ ≠ 0) (ht : ∀ z : ℤ, g * t ≠ z * (Real.pi / 2)) :
    let ρ := atomReducedMatrix (cavityEvolutionUnitary ħ g t (fockAtomKet n m 0))
    (ρ * ρ).trace = ((Real.cos (g * t) ^ 4 + Real.sin (g * t) ^ 4 : ℝ) : ℂ) ∧
      RCLike.re (ρ * ρ).trace < 1 ∧
      ¬∃ (φ : lp (fun _ : ℕ × ℕ ↦ ℂ) 2) (χ : Fin 2 → ℂ),
        ∀ idx : CavityTwoLevelIdx,
          cavityEvolutionUnitary ħ g t (fockAtomKet n m 0) idx =
            φ (idx.1, idx.2.1) * χ idx.2.2 := by
  intro ρ
  have hρ := atomReducedMatrix_cavityEvolutionUnitary_active hn m hħ g t
  have htr : (ρ * ρ).trace = ((Real.cos (g * t) ^ 4 + Real.sin (g * t) ^ 4 : ℝ) : ℂ) := by
    rw [show ρ = _ from hρ]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply, atomKetBra_apply,
      Complex.real_smul]; ring
  have hcos_ne : Real.cos (g * t) ≠ 0 := fun hc ↦ by
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp (by rw [Real.sin_add_pi_div_two, hc])
    exact ht (2 * k - 1) (by push_cast; linarith)
  have hsin_ne : Real.sin (g * t) ≠ 0 := fun hs ↦ by
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs; exact ht (2 * k) (by push_cast; linarith)
  have hlt1 : RCLike.re (ρ * ρ).trace < 1 := by
    rw [htr]; change (Real.cos (g * t) ^ 4 + Real.sin (g * t) ^ 4 : ℝ) < 1
    nlinarith [Real.cos_sq_add_sin_sq (g * t),
      mul_pos (sq_pos_of_ne_zero hcos_ne) (sq_pos_of_ne_zero hsin_ne)]
  refine ⟨htr, hlt1, ?_⟩
  rintro ⟨φ, χ, hprod⟩
  set ψ := cavityEvolutionUnitary ħ g t (fockAtomKet n m 0)
  have hρ_entry : ∀ i j : Fin 2, ρ i j = ((‖φ‖ ^ 2 : ℝ) : ℂ) * (χ i * star (χ j)) := fun i j ↦ by
    rw [show ρ = atomReducedMatrix ψ from rfl, atomReducedMatrix_apply]
    have hterm : (fun nm : ℕ × ℕ ↦ ψ (nm.1, nm.2, i) * star (ψ (nm.1, nm.2, j))) =
        fun nm : ℕ × ℕ ↦ (χ i * star (χ j)) * ⟪φ nm, φ nm⟫_ℂ := funext fun nm ↦ by
      have h1 := hprod (nm.1, nm.2, i); have h2 := hprod (nm.1, nm.2, j); simp only at h1 h2
      rw [h1, h2, RCLike.inner_apply, star_mul, Complex.star_def]; ring
    rw [hterm, tsum_mul_left, ← lp.inner_eq_tsum, inner_self_eq_norm_sq_to_K, mul_comm]
    simp [Complex.ofReal_pow]
  have htr1 : ρ.trace = 1 := by
    rw [show ρ = atomReducedMatrix ψ from rfl, trace_atomReducedMatrix,
      norm_cavityEvolutionUnitary_apply, norm_fockAtomKet]; simp
  have hρ_sq : ρ * ρ = ρ := by
    ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two, hρ_entry]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, hρ_entry] at htr1
    linear_combination (χ i * star (χ j) * ((‖φ‖ ^ 2 : ℝ) : ℂ)) * htr1
  rw [hρ_sq, htr1] at hlt1; norm_num at hlt1

/-- Thermal evolved reduced atomic state
`ρ_S(t) = ∑' (n, m), p_{n,m} Tr_{B₁ B₂}[U(t) |n, m, 0⟩⟨n, m, 0| U(t)†]`. -/
def cavityAtomState (β₁ β₂ ħ ω₁ ω₂ g t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ ∑' nm : ℕ × ℕ,
    (cavityBoltzmannProb β₁ β₂ ħ ω₁ ω₂ nm : ℂ) *
      atomReducedMatrix (cavityEvolutionUnitary ħ g t (fockAtomKet nm.1 nm.2 0)) i j
theorem cavityAtomState_def (β₁ β₂ ħ ω₁ ω₂ g t : ℝ) :
    cavityAtomState β₁ β₂ ħ ω₁ ω₂ g t =
      Matrix.of fun i j ↦ ∑' nm : ℕ × ℕ,
        (cavityBoltzmannProb β₁ β₂ ħ ω₁ ω₂ nm : ℂ) *
          atomReducedMatrix (cavityEvolutionUnitary ħ g t (fockAtomKet nm.1 nm.2 0)) i j := by rfl
@[simp, grind =] theorem cavityAtomState_apply (β₁ β₂ ħ ω₁ ω₂ g t : ℝ) (i j : Fin 2) :
    cavityAtomState β₁ β₂ ħ ω₁ ω₂ g t i j =
      ∑' nm : ℕ × ℕ, (cavityBoltzmannProb β₁ β₂ ħ ω₁ ω₂ nm : ℂ) *
        atomReducedMatrix (cavityEvolutionUnitary ħ g t (fockAtomKet nm.1 nm.2 0)) i j := by rfl

/-- Exact time-`t` formula for `cavityAtomState`:
`ρ_S(t) = (Z_{B₁}⁻¹ + (1 - Z_{B₁}⁻¹) cos²(g t)) |1⟩⟨1|_S + (1 - Z_{B₁}⁻¹) sin²(g t) |2⟩⟨2|_S`. -/
theorem cavityAtomState_eq {β₁ β₂ ħ ω₁ ω₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hħ : 0 < ħ) (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (g t : ℝ) :
    cavityAtomState β₁ β₂ ħ ω₁ ω₂ g t =
      ((bosonicPartitionFunction β₁ ħ ω₁)⁻¹ +
          (1 - (bosonicPartitionFunction β₁ ħ ω₁)⁻¹) * Real.cos (g * t) ^ 2) • atomKetBra 0 +
        ((1 - (bosonicPartitionFunction β₁ ħ ω₁)⁻¹) * Real.sin (g * t) ^ 2) • atomKetBra 1 := by
  let M_act : Matrix (Fin 2) (Fin 2) ℂ :=
    Real.cos (g * t) ^ 2 • atomKetBra 0 + Real.sin (g * t) ^ 2 • atomKetBra 1
  have hblock : ∀ nm : ℕ × ℕ,
      atomReducedMatrix (cavityEvolutionUnitary ħ g t (fockAtomKet nm.1 nm.2 0)) =
        if nm.1 = 0 then atomKetBra 0 else M_act := by
    rintro ⟨_ | k, m⟩
    · simp
    · simpa [M_act] using
        atomReducedMatrix_cavityEvolutionUnitary_active (Nat.succ_pos k) m hħ.ne' g t
  ext i j; rw [cavityAtomState_apply]
  have hterm : (fun nm : ℕ × ℕ ↦ (cavityBoltzmannProb β₁ β₂ ħ ω₁ ω₂ nm : ℂ) *
      atomReducedMatrix (cavityEvolutionUnitary ħ g t (fockAtomKet nm.1 nm.2 0)) i j) =
      fun nm : ℕ × ℕ ↦ cavityBoltzmannProb β₁ β₂ ħ ω₁ ω₂ nm •
        (if nm.1 = 0 then atomKetBra 0 i j else M_act i j) := by
    ext nm; rw [hblock nm, Complex.real_smul]; split_ifs <;> rfl
  rw [hterm, tsum_cavityBoltzmannProb_ite hβ₁ hβ₂ hħ hω₁ hω₂]
  simp only [M_act, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]; push_cast; ring

/-- `cavityAtomState β₁ β₂ ħ ω₁ ω₂ g t` is a quantum density matrix at every `t : ℝ`. -/
theorem isDensityMatrix_cavityAtomState {β₁ β₂ ħ ω₁ ω₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hħ : 0 < ħ) (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (g t : ℝ) :
    (cavityAtomState β₁ β₂ ħ ω₁ ω₂ g t).IsDensityMatrix := by
  rw [cavityAtomState_eq hβ₁ hβ₂ hħ hω₁ hω₂ g t, Matrix.isDensityMatrix_iff]
  have hZ1 : 1 < bosonicPartitionFunction β₁ ħ ω₁ := one_lt_bosonicPartitionFunction hβ₁ hħ hω₁
  have hinv_nn : 0 ≤ (bosonicPartitionFunction β₁ ħ ω₁)⁻¹ := inv_nonneg.mpr (by linarith)
  have hinv_le : (bosonicPartitionFunction β₁ ħ ω₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hZ1.le
  refine ⟨((posSemidef_atomKetBra 0).smul (add_nonneg hinv_nn
    (mul_nonneg (by linarith) (sq_nonneg _)))).add ((posSemidef_atomKetBra 1).smul
    (mul_nonneg (by linarith) (sq_nonneg _))), ?_⟩
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_atomKetBra, trace_atomKetBra,
    Complex.real_smul, Complex.real_smul, mul_one, mul_one, ← Complex.ofReal_add]
  congr 1
  linear_combination (1 - (bosonicPartitionFunction β₁ ħ ω₁)⁻¹) * Real.cos_sq_add_sin_sq (g * t)

/-- **Exact final reduced atomic state at `τ = π / (2 g)`**:
`ρ_S^f = Z_{B₁}⁻¹ |1⟩⟨1|_S + (1 - Z_{B₁}⁻¹) |2⟩⟨2|_S`. -/
theorem cavityAtomState_at_pi_div_two_mul {β₁ β₂ ħ ω₁ ω₂ g : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hħ : 0 < ħ) (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (hg : g ≠ 0) :
    cavityAtomState β₁ β₂ ħ ω₁ ω₂ g (Real.pi / (2 * g)) =
      (bosonicPartitionFunction β₁ ħ ω₁)⁻¹ • atomKetBra 0 +
        (1 - (bosonicPartitionFunction β₁ ħ ω₁)⁻¹) • atomKetBra 1 := by
  have harg : g * (Real.pi / (2 * g)) = Real.pi / 2 := by field_simp [hg]
  rw [cavityAtomState_eq hβ₁ hβ₂ hħ hω₁ hω₂ g (Real.pi / (2 * g)), harg, Real.cos_pi_div_two,
    Real.sin_pi_div_two]; simp

/-- **High-temperature / large-partition-function population inversion**: as `β₁ → 0⁺`,
`cavityAtomState β₁ β₂ ħ ω₁ ω₂ g (π / (2 g))` converges to the pure excited state `|2⟩⟨2|_S`. -/
theorem tendsto_cavityAtomState_at_pi_div_two_mul {β₂ ħ ω₁ ω₂ g : ℝ} (hβ₂ : 0 < β₂)
    (hħ : 0 < ħ) (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (hg : g ≠ 0) :
    Tendsto (fun β₁ ↦ cavityAtomState β₁ β₂ ħ ω₁ ω₂ g (Real.pi / (2 * g)))
      (𝓝[>] 0) (𝓝 (atomKetBra 1)) := by
  have hinv0 : Tendsto (fun β₁ ↦ (bosonicPartitionFunction β₁ ħ ω₁)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_bosonicPartitionFunction_atTop hħ hω₁)
  have hlim : Tendsto
      (fun β₁ : ℝ ↦ (bosonicPartitionFunction β₁ ħ ω₁)⁻¹ • atomKetBra 0 +
        (1 - (bosonicPartitionFunction β₁ ħ ω₁)⁻¹) • atomKetBra 1)
      (𝓝[>] 0) (𝓝 (atomKetBra 1)) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    let L : ℝ → ℂ := fun r ↦ (r : ℂ) * atomKetBra 0 i j + ((1 - r : ℝ) : ℂ) * atomKetBra 1 i j
    have hc : Tendsto (fun β₁ ↦ L (bosonicPartitionFunction β₁ ħ ω₁)⁻¹) (𝓝[>] 0) (𝓝 (L 0)) :=
      ((by fun_prop : Continuous L).tendsto 0).comp hinv0
    have hL0 : L 0 = atomKetBra 1 i j := by simp [L]
    rw [hL0] at hc; exact hc.congr fun β₁ ↦ by simp [L, Complex.real_smul]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β₁ hβ₁
  exact (cavityAtomState_at_pi_div_two_mul hβ₁ hβ₂ hħ hω₁ hω₂ hg).symm

/-- Effective two-level working-atom Hamiltonian `H'_S = (ħ ω₀ / 2) (|2⟩⟨2|_S - |1⟩⟨1|_S)`. -/
def cavityAtomHamiltonian (ħ ω₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun s : Fin 2 ↦ if s = 0 then (-(ħ * ω₀ / 2) : ℂ) else (ħ * ω₀ / 2 : ℂ)
theorem cavityAtomHamiltonian_def (ħ ω₀ : ℝ) :
    cavityAtomHamiltonian ħ ω₀ =
      Matrix.diagonal fun s : Fin 2 ↦
        if s = 0 then (-(ħ * ω₀ / 2) : ℂ) else (ħ * ω₀ / 2 : ℂ) := by rfl
@[simp, grind =] theorem cavityAtomHamiltonian_apply (ħ ω₀ : ℝ) (i j : Fin 2) :
    cavityAtomHamiltonian ħ ω₀ i j =
      if i = j then (if i = 0 then (-(ħ * ω₀ / 2) : ℂ) else (ħ * ω₀ / 2 : ℂ)) else 0 := by
  rw [cavityAtomHamiltonian_def, Matrix.diagonal_apply]

/-- Expected stimulated-emission work `⟨W_ext⟩(t) = re Tr[H'_S (ρ_S(t) - |1⟩⟨1|_S)]`. -/
def cavityEnsembleWork (β₁ β₂ ħ ω₁ ω₂ ω₀ g t : ℝ) : ℝ :=
  RCLike.re (cavityAtomHamiltonian ħ ω₀ *
    (cavityAtomState β₁ β₂ ħ ω₁ ω₂ g t - atomKetBra 0)).trace
theorem cavityEnsembleWork_def (β₁ β₂ ħ ω₁ ω₂ ω₀ g t : ℝ) :
    cavityEnsembleWork β₁ β₂ ħ ω₁ ω₂ ω₀ g t =
      RCLike.re (cavityAtomHamiltonian ħ ω₀ *
        (cavityAtomState β₁ β₂ ħ ω₁ ω₂ g t - atomKetBra 0)).trace := by rfl

/-- Expected heat `⟨Q₁⟩(t)` absorbed from hot bosonic cavity `B₁` across the thermal ensemble. -/
def cavityEnsembleHotHeat (β₁ β₂ ħ ω₁ ω₂ g t : ℝ) : ℝ :=
  ∑' nm : ℕ × ℕ, cavityBoltzmannProb β₁ β₂ ħ ω₁ ω₂ nm *
    (ħ * ω₁ * (nm.1 : ℝ) -
      ∑' idx : CavityTwoLevelIdx, (ħ * ω₁ * (idx.1 : ℝ)) *
        ‖cavityEvolutionUnitary ħ g t (fockAtomKet nm.1 nm.2 0) idx‖ ^ 2)
theorem cavityEnsembleHotHeat_def (β₁ β₂ ħ ω₁ ω₂ g t : ℝ) :
    cavityEnsembleHotHeat β₁ β₂ ħ ω₁ ω₂ g t =
      ∑' nm : ℕ × ℕ, cavityBoltzmannProb β₁ β₂ ħ ω₁ ω₂ nm *
        (ħ * ω₁ * (nm.1 : ℝ) -
          ∑' idx : CavityTwoLevelIdx, (ħ * ω₁ * (idx.1 : ℝ)) *
            ‖cavityEvolutionUnitary ħ g t (fockAtomKet nm.1 nm.2 0) idx‖ ^ 2) := by rfl

/-- Expected heat `⟨Q₂⟩(t)` absorbed from cold bosonic cavity `B₂` across the thermal ensemble. -/
def cavityEnsembleColdHeat (β₁ β₂ ħ ω₁ ω₂ g t : ℝ) : ℝ :=
  ∑' nm : ℕ × ℕ, cavityBoltzmannProb β₁ β₂ ħ ω₁ ω₂ nm *
    (ħ * ω₂ * (nm.2 : ℝ) -
      ∑' idx : CavityTwoLevelIdx, (ħ * ω₂ * (idx.2.1 : ℝ)) *
        ‖cavityEvolutionUnitary ħ g t (fockAtomKet nm.1 nm.2 0) idx‖ ^ 2)
theorem cavityEnsembleColdHeat_def (β₁ β₂ ħ ω₁ ω₂ g t : ℝ) :
    cavityEnsembleColdHeat β₁ β₂ ħ ω₁ ω₂ g t =
      ∑' nm : ℕ × ℕ, cavityBoltzmannProb β₁ β₂ ħ ω₁ ω₂ nm *
        (ħ * ω₂ * (nm.2 : ℝ) -
          ∑' idx : CavityTwoLevelIdx, (ħ * ω₂ * (idx.2.1 : ℝ)) *
            ‖cavityEvolutionUnitary ħ g t (fockAtomKet nm.1 nm.2 0) idx‖ ^ 2) := by rfl

private lemma block_mode_energy_change {ħ : ℝ} (hħ : ħ ≠ 0) (ω₁ ω₂ g t : ℝ) (nm : ℕ × ℕ) :
    (ħ * ω₁ * (nm.1 : ℝ) -
        ∑' idx : CavityTwoLevelIdx, (ħ * ω₁ * (idx.1 : ℝ)) *
          ‖cavityEvolutionUnitary ħ g t (fockAtomKet nm.1 nm.2 0) idx‖ ^ 2 =
      if nm.1 = 0 then 0 else ħ * ω₁ * Real.sin (g * t) ^ 2) ∧
    (ħ * ω₂ * (nm.2 : ℝ) -
        ∑' idx : CavityTwoLevelIdx, (ħ * ω₂ * (idx.2.1 : ℝ)) *
          ‖cavityEvolutionUnitary ħ g t (fockAtomKet nm.1 nm.2 0) idx‖ ^ 2 =
      if nm.1 = 0 then 0 else -(ħ * ω₂ * Real.sin (g * t) ^ 2)) := by
  rcases nm with ⟨_ | k, m⟩
  · refine ⟨?_, ?_⟩ <;>
      { rw [cavityEvolutionUnitary_fockAtomKet_zero, tsum_eq_single (0, m, 0)]
        · simp
        · intro idx hne; simp [fockAtomKet_apply, hne] }
  · obtain ⟨hval0, hval1⟩ := activeBlock_coeff k m hħ g t
    let ψ := cavityEvolutionUnitary ħ g t (fockAtomKet (k + 1) m 0)
    let S : Finset CavityTwoLevelIdx := {(k + 1, m, 0), (k, m + 1, 1)}
    have hne_pair : ((k + 1, m, (0 : Fin 2)) : CavityTwoLevelIdx) ≠ (k, m + 1, 1) := by simp
    have hsupp : ∀ idx ∉ S, ψ idx = 0 := fun ⟨r, c, s⟩ hmem ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or, Prod.mk.injEq] at hmem
      fin_cases s
      · change ψ (r, c, 0) = 0; rw [show ψ (r, c, 0) = _ from hval0 (r, c)]; simp_all
      · change ψ (r, c, 1) = 0; rw [show ψ (r, c, 1) = _ from hval1 (r, c)]; simp_all
    have hnorm0 : ‖ψ (k + 1, m, 0)‖ ^ 2 = Real.cos (g * t) ^ 2 := by
      rw [show ψ (k + 1, m, 0) = _ from hval0 (k + 1, m),
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hnorm1 : ‖ψ (k, m + 1, 1)‖ ^ 2 = Real.sin (g * t) ^ 2 := by
      rw [show ψ (k, m + 1, 1) = _ from hval1 (k, m + 1),
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
        norm_neg, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hcs := Real.cos_sq_add_sin_sq (g * t)
    constructor <;>
      { rw [tsum_eq_sum (s := S) fun idx hmem ↦ by
            change _ * ‖ψ idx‖ ^ 2 = 0; rw [hsupp idx hmem]; simp,
          Finset.sum_pair hne_pair]
        change _ = if k + 1 = 0 then _ else _
        rw [hnorm0, hnorm1]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        first
        | linear_combination -(ħ * ω₁ * ((k : ℝ) + 1)) * hcs
        | linear_combination -(ħ * ω₂ * (m : ℝ)) * hcs }

/-- Closed-form evaluation of `cavityEnsembleWork`, `cavityEnsembleHotHeat`, and
`cavityEnsembleColdHeat` at arbitrary time `t : ℝ`. -/
theorem cavityEnsemble_energetics_eq {β₁ β₂ ħ ω₁ ω₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hħ : 0 < ħ) (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (ω₀ g t : ℝ) :
    let p_act := (1 - (bosonicPartitionFunction β₁ ħ ω₁)⁻¹) * Real.sin (g * t) ^ 2
    cavityEnsembleWork β₁ β₂ ħ ω₁ ω₂ ω₀ g t = p_act * (ħ * ω₀) ∧
      cavityEnsembleHotHeat β₁ β₂ ħ ω₁ ω₂ g t = p_act * (ħ * ω₁) ∧
      cavityEnsembleColdHeat β₁ β₂ ħ ω₁ ω₂ g t = -(p_act * (ħ * ω₂)) := by
  intro p_act
  have hwork : cavityEnsembleWork β₁ β₂ ħ ω₁ ω₂ ω₀ g t = p_act * (ħ * ω₀) := by
    set w₀ : ℝ := (bosonicPartitionFunction β₁ ħ ω₁)⁻¹ +
      (1 - (bosonicPartitionFunction β₁ ħ ω₁)⁻¹) * Real.cos (g * t) ^ 2
    set w₁ : ℝ := (1 - (bosonicPartitionFunction β₁ ħ ω₁)⁻¹) * Real.sin (g * t) ^ 2
    have hprod : cavityAtomHamiltonian ħ ω₀ *
        (w₀ • atomKetBra 0 + w₁ • atomKetBra 1 - atomKetBra 0) =
        (-(ħ * ω₀ / 2) * (w₀ - 1)) • atomKetBra 0 + ((ħ * ω₀ / 2) * w₁) • atomKetBra 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, cavityAtomHamiltonian_apply, atomKetBra_apply,
          Complex.real_smul, sub_eq_add_neg, mul_comm]
    rw [cavityEnsembleWork_def, cavityAtomState_eq hβ₁ hβ₂ hħ hω₁ hω₂ g t, hprod,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_atomKetBra, trace_atomKetBra,
      Complex.real_smul, Complex.real_smul, mul_one, mul_one, ← Complex.ofReal_add]
    change (-(ħ * ω₀ / 2) * (w₀ - 1) + ħ * ω₀ / 2 * w₁) = p_act * (ħ * ω₀)
    dsimp [w₀, w₁, p_act]
    linear_combination (-(ħ * ω₀ / 2) * (1 - (bosonicPartitionFunction β₁ ħ ω₁)⁻¹)) *
      Real.cos_sq_add_sin_sq (g * t)
  refine ⟨hwork, ?_, ?_⟩
  · rw [cavityEnsembleHotHeat_def]
    simp_rw [(block_mode_energy_change hħ.ne' ω₁ ω₂ g t _).1, ← smul_eq_mul]
    rw [tsum_cavityBoltzmannProb_ite hβ₁ hβ₂ hħ hω₁ hω₂]; simp [p_act]; ring
  · rw [cavityEnsembleColdHeat_def]
    simp_rw [(block_mode_energy_change hħ.ne' ω₁ ω₂ g t _).2, ← smul_eq_mul]
    rw [tsum_cavityBoltzmannProb_ite hβ₁ hβ₂ hħ hω₁ hω₂]; simp [p_act]; ring

/-- **Optical Cavity Heat Engine Carnot Efficiency at Maximum Power**:
under `0 < β₁ < β₂`, `0 < ħ`, `0 < ω₁`, `0 < ω₂`, `0 < g`, `β₁ * ω₁ = β₂ * ω₂`, and
`ω₀ = ω₁ - ω₂`, at `τ = π / (2 g)` both active blocks and the full infinite-series bosonic thermal
ensemble satisfy the First Law, Clausius equality, and Carnot efficiency, with cycle power
converging to `2 * g * ħ * ω₀ / π` as `β₁ → 0⁺`. -/
theorem cavity_engine_carnot_at_max_power {β₁ β₂ ħ ω₁ ω₂ ω₀ g : ℝ}
    (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) (hħ : 0 < ħ) (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (hg : 0 < g)
    (hβω : β₁ * ω₁ = β₂ * ω₂) (hres : ω₀ = ω₁ - ω₂) :
    let τ := Real.pi / (2 * g)
    0 < ω₀ ∧
      (ħ * ω₀) / (ħ * ω₁) = carnotEfficiency β₁ β₂ ∧
      (ħ * ω₀) / τ = 2 * g * ħ * ω₀ / Real.pi ∧
      cavityEnsembleWork β₁ β₂ ħ ω₁ ω₂ ω₀ g τ =
        (1 - (bosonicPartitionFunction β₁ ħ ω₁)⁻¹) * (ħ * ω₀) ∧
      cavityEnsembleHotHeat β₁ β₂ ħ ω₁ ω₂ g τ =
        (1 - (bosonicPartitionFunction β₁ ħ ω₁)⁻¹) * (ħ * ω₁) ∧
      0 < cavityEnsembleWork β₁ β₂ ħ ω₁ ω₂ ω₀ g τ ∧
      0 < cavityEnsembleHotHeat β₁ β₂ ħ ω₁ ω₂ g τ ∧
      cavityEnsembleHotHeat β₁ β₂ ħ ω₁ ω₂ g τ +
          cavityEnsembleColdHeat β₁ β₂ ħ ω₁ ω₂ g τ =
        cavityEnsembleWork β₁ β₂ ħ ω₁ ω₂ ω₀ g τ ∧
      β₁ * cavityEnsembleHotHeat β₁ β₂ ħ ω₁ ω₂ g τ +
          β₂ * cavityEnsembleColdHeat β₁ β₂ ħ ω₁ ω₂ g τ = 0 ∧
      cavityEnsembleWork β₁ β₂ ħ ω₁ ω₂ ω₀ g τ /
          cavityEnsembleHotHeat β₁ β₂ ħ ω₁ ω₂ g τ =
        carnotEfficiency β₁ β₂ ∧
      Tendsto (fun β₁' ↦ cavityEnsembleWork β₁' β₂ ħ ω₁ ω₂ ω₀ g τ / τ)
        (𝓝[>] 0) (𝓝 (2 * g * ħ * ω₀ / Real.pi)) := by
  intro τ
  have hβ₂ : 0 < β₂ := hβ₁.trans hβ
  have hω₀_pos : 0 < ω₀ := by nlinarith
  have heta : (ħ * ω₀) / (ħ * ω₁) = carnotEfficiency β₁ β₂ := by
    rw [carnotEfficiency_def, hres]; field_simp [hħ.ne', hω₁.ne', hβ₂.ne']; linarith
  have hpow : (ħ * ω₀) / τ = 2 * g * ħ * ω₀ / Real.pi := by
    dsimp [τ]; field_simp [hg.ne', Real.pi_pos.ne']
  have harg : g * τ = Real.pi / 2 := by dsimp [τ]; field_simp [hg.ne']
  obtain ⟨hw, hq₁, hq₂⟩ := cavityEnsemble_energetics_eq hβ₁ hβ₂ hħ hω₁ hω₂ ω₀ g τ
  rw [harg, Real.sin_pi_div_two, one_pow, mul_one] at hw hq₁ hq₂
  have hfac_pos : 0 < 1 - (bosonicPartitionFunction β₁ ħ ω₁)⁻¹ := by
    linarith [inv_lt_one_of_one_lt₀ (one_lt_bosonicPartitionFunction hβ₁ hħ hω₁)]
  have htend : Tendsto (fun β₁' ↦ cavityEnsembleWork β₁' β₂ ħ ω₁ ω₂ ω₀ g τ / τ)
      (𝓝[>] 0) (𝓝 (2 * g * ħ * ω₀ / Real.pi)) := by
    have hinv0 : Tendsto (fun β₁' ↦ (bosonicPartitionFunction β₁' ħ ω₁)⁻¹) (𝓝[>] 0) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_bosonicPartitionFunction_atTop hħ hω₁)
    have hlim : Tendsto
        (fun β₁' ↦ ((1 - (bosonicPartitionFunction β₁' ħ ω₁)⁻¹) * (ħ * ω₀)) / τ)
        (𝓝[>] 0) (𝓝 (((1 - 0) * (ħ * ω₀)) / τ)) :=
      (((tendsto_const_nhds.sub hinv0).mul_const (ħ * ω₀)).div_const τ)
    rw [sub_zero, one_mul, hpow] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with β₁' hβ₁'
    obtain ⟨hw', _, _⟩ := cavityEnsemble_energetics_eq hβ₁' hβ₂ hħ hω₁ hω₂ ω₀ g τ
    rw [harg, Real.sin_pi_div_two, one_pow, mul_one] at hw'; rw [hw']
  refine ⟨hω₀_pos, heta, hpow, hw, hq₁,
    hw.symm ▸ mul_pos hfac_pos (mul_pos hħ hω₀_pos),
    hq₁.symm ▸ mul_pos hfac_pos (mul_pos hħ hω₁),
    by rw [hw, hq₁, hq₂, hres]; ring,
    by rw [hq₁, hq₂]; linear_combination ((1 - (bosonicPartitionFunction β₁ ħ ω₁)⁻¹) * ħ) * hβω,
    by rw [hw, hq₁, mul_div_mul_left _ _ hfac_pos.ne', heta], htend⟩

/-- Concrete non-vacuity witness on `CavityTwoLevelSpace` instantiating all physical hypotheses of
Section IV jointly (`β₁ = 1`, `β₂ = 2`, `ħ = 1`, `ω₁ = 2`, `ω₂ = 1`, `ω₀ = 1`, `g = 1`). -/
theorem exists_quantum_optics_carnot_engine :
    ∃ (β₁ β₂ ħ ω₁ ω₂ ω₀ g : ℝ),
      0 < β₁ ∧ β₁ < β₂ ∧ 0 < ħ ∧ 0 < ω₁ ∧ 0 < ω₂ ∧ 0 < g ∧
      β₁ * ω₁ = β₂ * ω₂ ∧ ω₀ = ω₁ - ω₂ ∧
      0 < cavityEnsembleWork β₁ β₂ ħ ω₁ ω₂ ω₀ g (Real.pi / (2 * g)) ∧
      cavityEnsembleWork β₁ β₂ ħ ω₁ ω₂ ω₀ g (Real.pi / (2 * g)) /
          cavityEnsembleHotHeat β₁ β₂ ħ ω₁ ω₂ g (Real.pi / (2 * g)) = 1 / 2 ∧
      RCLike.re (atomReducedMatrix
          (cavityEvolutionUnitary ħ g (Real.pi / 4) (fockAtomKet 1 0 0)) *
        atomReducedMatrix
          (cavityEvolutionUnitary ħ g (Real.pi / 4) (fockAtomKet 1 0 0))).trace < 1 := by
  refine ⟨1, 2, 1, 2, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact (cavity_engine_carnot_at_max_power (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.2.1
  · rw [(cavity_engine_carnot_at_max_power (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.2.2.2.2.2.1,
      carnotEfficiency_def]
    norm_num
  · refine (purity_atomReducedMatrix_cavityEvolutionUnitary_lt_one (le_refl 1) 0 one_ne_zero
      ?_).2.1
    intro z hz
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    rw [one_mul] at hz
    have h2 : (1 : ℝ) = (z : ℝ) * 2 := by field_simp [hpi] at hz; linarith
    have h3 : (1 : ℤ) = z * 2 := by exact_mod_cast h2
    omega

end

end Papers.arxiv_2106_01193
