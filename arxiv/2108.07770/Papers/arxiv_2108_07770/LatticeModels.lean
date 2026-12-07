module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Javad Latifi Jebelli, "Lattice
   models and super telescoping formula", arXiv:2108.07770 (v2),
   https://arxiv.org/abs/2108.07770. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07770.SuperTelescoping
public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Binary Lattice Models, Ising Equivalence, and Riemann Zeta Partition Functions

Formalizes Section 3 of `main.tex` (`arXiv:2108.07770v2`):
interaction rate $J_i(\beta)$, §3.1 Ising equivalence, §3.2 scalar model, §3.3 vectorial prime
model and Theorem 3 (`thm:main`), and §3.3 Remark on random integer-valued functions.

## Main declarations

* `interactionRate`, `tendsto_interactionRate_zero` (§3);
* `binaryDeriv`, `latticeFluidCoupling`, `latticeFluidHamiltonian`,
  `latticeFluidHamiltonian_eq_isingHamiltonian_add_const`,
  `latticeFluidGibbsMeasure_eq_isingGibbsMeasure` (§3.1);
* `FinSuppConfig`, `DirichletConfig`, `discreteDeriv`, `scalarHamiltonian`,
  `dirichletConfigEquiv`, `hasSum_scalarPartition_dirichlet`, `hasSum_scalarPartition_free` (§3.2);
* `VecConfig`, `VecDirichletConfig`, `primeMu`, `vecHamiltonian`, `hasSum_vecPartition_dirichlet`,
  `hasSum_vecPartition_free`, `vecPartition_free_ne_zeta_pow` (§3.3, `thm:main`);
* `configToNatFun`, `vecDirichletGibbsMeasure`, `vecGibbsMeasure` (§3.3 Remark).

## Source correspondence & errata

`main.tex:575-607, 619-685, 714-762`. Compiled text omits $\sigma(0) = 0$; since $J_0(\beta) = 0$,
$\sigma(0)$ decouples, multiplying partition sums by $1 + e^{\beta\mu}$
(`hasSum_scalarPartition_free`) and
$\prod_p (1 + p^{-\beta}) = \zeta(\beta)/\zeta(2\beta)$ (`vecPartition_free_ne_zeta_pow`).
-/

public section

namespace Papers.arxiv_2108_07770

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Inhomogeneous interaction rate -/

/-- Interaction rate $J_i(\beta) = -\ln(1 + i\beta)/\beta$ (`main.tex:591, 662`). -/
@[expose] noncomputable def interactionRate (β : ℝ) (i : ℕ) : ℝ :=
  -Real.log (1 + (i : ℝ) * β) / β
/-- Unfolding of `interactionRate`. -/
theorem interactionRate_def (β : ℝ) (i : ℕ) :
    interactionRate β i = -Real.log (1 + (i : ℝ) * β) / β := rfl
@[simp] theorem interactionRate_zero_right (β : ℝ) : interactionRate β 0 = 0 := by
  simp [interactionRate_def]

/-- Boltzmann edge factor $\exp(\beta J_i(\beta)) = (i\beta + 1)^{-1}$. -/
theorem exp_mul_interactionRate {β : ℝ} (hβ : β ≠ 0) (i : ℕ) (hi : 0 < 1 + (i : ℝ) * β) :
    Real.exp (β * interactionRate β i) = ((i : ℝ) * β + 1)⁻¹ := by
  rw [interactionRate_def, mul_div_cancel₀ _ hβ, Real.exp_neg, Real.exp_log hi, add_comm]

/-- As $\beta \to 0^+$, $J_i(\beta)$ converges to $-i$ (`main.tex:588`). -/
theorem tendsto_interactionRate_zero (i : ℕ) :
    Tendsto (fun β : ℝ ↦ interactionRate β i) (nhdsWithin 0 (Ioi 0)) (nhds (-(i : ℝ))) := by
  have hd : HasDerivAt (fun β : ℝ ↦ Real.log (1 + (i : ℝ) * β)) (i : ℝ) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (i : ℝ)).const_add 1).log (by simp)
  refine (hd.tendsto_slope_zero.neg.mono_left
    (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ
  rw [interactionRate_def]; simp only [zero_add, mul_zero, add_zero, Real.log_one, sub_zero,
    smul_eq_mul]; field_simp [ne_of_gt hβ]

/-! ### 2. Finite-volume binary lattice-fluid equivalence with the Ising model (§3.1) -/

/-- Nearest-neighbor discrete derivative on `Fin N → Bool` (`main.tex:624`). -/
@[expose] def binaryDeriv {N : ℕ} (σ : Fin N → Bool) (k : Fin (N - 1)) : ℝ :=
  (if σ ⟨k.1 + 1, by omega⟩ then (1 : ℝ) else 0) - (if σ ⟨k.1, by omega⟩ then (1 : ℝ) else 0)
/-- Unfolding of `binaryDeriv`. -/
theorem binaryDeriv_def {N : ℕ} (σ : Fin N → Bool) (k : Fin (N - 1)) :
    binaryDeriv σ k = (if σ ⟨k.1 + 1, by omega⟩ then (1 : ℝ) else 0) -
      (if σ ⟨k.1, by omega⟩ then (1 : ℝ) else 0) := rfl

/-- Nearest-neighbor Ising coupling matrix $J^{\mathrm{Ising}}_{ij} = -J/2$ for $|i - j| = 1$. -/
@[expose] noncomputable def latticeFluidCoupling (N : ℕ) (J : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -J / 2 else 0
/-- Unfolding of `latticeFluidCoupling`. -/
theorem latticeFluidCoupling_def (N : ℕ) (J : ℝ) : latticeFluidCoupling N J =
    Matrix.of fun i j ↦ if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -J / 2 else 0 := rfl
@[simp] theorem latticeFluidCoupling_apply (N : ℕ) (J : ℝ) (i j : Fin N) :
    latticeFluidCoupling N J i j = if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -J / 2 else 0 := rfl

/-- For $J \le 0$, `latticeFluidCoupling N J` is ferromagnetic. -/
theorem isFerromagnetic_latticeFluidCoupling (N : ℕ) {J : ℝ} (hJ : J ≤ 0) :
    ProbabilityTheory.IsFerromagnetic (latticeFluidCoupling N J) := by
  rw [ProbabilityTheory.isFerromagnetic_iff]
  intro i j _; rw [latticeFluidCoupling_apply]; split_ifs <;> linarith

/-- Finite-volume binary lattice-fluid Hamiltonian (`main.tex:629`). -/
@[expose] noncomputable def latticeFluidHamiltonian {N : ℕ} (J μ : ℝ) (σ : Fin N → Bool) : ℝ :=
  -J * ∑ k : Fin (N - 1), binaryDeriv σ k ^ 2 - μ * ∑ i : Fin N, (if σ i then (1 : ℝ) else 0)
/-- Unfolding of `latticeFluidHamiltonian`. -/
theorem latticeFluidHamiltonian_def {N : ℕ} (J μ : ℝ) (σ : Fin N → Bool) :
    latticeFluidHamiltonian J μ σ = -J * ∑ k : Fin (N - 1), binaryDeriv σ k ^ 2 -
      μ * ∑ i : Fin N, (if σ i then (1 : ℝ) else 0) := rfl

private lemma sum_adj_eq {N : ℕ} (f : Fin N → Fin N → ℝ) (hf : ∀ i j, f i j = f j i) :
    (∑ i : Fin N, ∑ j : Fin N, if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then f i j else 0) =
      2 * ∑ k : Fin (N - 1), f ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ := by
  cases N with
  | zero => simp
  | succ M =>
    have hsucc (g : Fin (M + 1) → Fin (M + 1) → ℝ) :
        (∑ i, ∑ j, if i.1 + 1 = j.1 then g i j else 0) = ∑ k : Fin M, g k.castSucc k.succ := by
      rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero (fun _ _ ↦ ite_eq_right (by simp; omega)),
        add_zero]
      exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_eq_single k.succ
        (fun _ _ hj ↦ ite_eq_right fun h ↦ hj (Fin.ext (by simp [← h]))) (by simp)).trans
        (ite_eq_left (by simp))
    have h1 (i j : Fin (M + 1)) : (if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then f i j else 0) =
        (if i.1 + 1 = j.1 then f i j else 0) + (if j.1 + 1 = i.1 then f i j else 0) := by
      by_cases h1 : i.1 + 1 = j.1 <;> by_cases h2 : j.1 + 1 = i.1 <;> simp [h1, h2]; omega
    simp_rw [h1, Finset.sum_add_distrib]
    rw [hsucc, Finset.sum_comm, show (∑ j : Fin (M + 1), ∑ i : Fin (M + 1),
        if j.1 + 1 = i.1 then f i j else 0) =
      ∑ k : Fin M, f k.castSucc k.succ by simp_rw [fun j i ↦ hf i j]; exact hsucc f, ← two_mul]
    rfl

/-- Energy equivalence between `latticeFluidHamiltonian` and
`ProbabilityTheory.isingHamiltonian` (`main.tex:641-647`). -/
theorem latticeFluidHamiltonian_eq_isingHamiltonian_add_const {N : ℕ} (J μ : ℝ)
    (σ : Fin N → Bool) : latticeFluidHamiltonian J μ σ =
      ProbabilityTheory.isingHamiltonian (latticeFluidCoupling N J) (fun _ ↦ μ / 2) σ +
        (-J * ((N - 1 : ℕ) : ℝ) / 2 - μ * (N : ℝ) / 2) := by
  rw [latticeFluidHamiltonian_def, ProbabilityTheory.isingHamiltonian_def]
  have hsq (k : Fin (N - 1)) : binaryDeriv σ k ^ 2 = (1 - ProbabilityTheory.isingSpin
      (σ ⟨k.1, by omega⟩) * ProbabilityTheory.isingSpin (σ ⟨k.1 + 1, by omega⟩)) / 2 := by
    rw [binaryDeriv_def]; cases σ ⟨k.1, by omega⟩ <;> cases σ ⟨k.1 + 1, by omega⟩ <;> norm_num
  have hbit (i : Fin N) : (if σ i then (1 : ℝ) else 0) =
      (1 + ProbabilityTheory.isingSpin (σ i)) / 2 := by cases σ i <;> norm_num
  have hquad : (∑ i : Fin N, ∑ j : Fin N, latticeFluidCoupling N J i j *
        ProbabilityTheory.isingSpin (σ i) * ProbabilityTheory.isingSpin (σ j)) =
      -J * ∑ k : Fin (N - 1), ProbabilityTheory.isingSpin (σ ⟨k.1, by omega⟩) *
        ProbabilityTheory.isingSpin (σ ⟨k.1 + 1, by omega⟩) := by
    simp_rw [fun i j : Fin N ↦ show latticeFluidCoupling N J i j *
        ProbabilityTheory.isingSpin (σ i) * ProbabilityTheory.isingSpin (σ j) =
        if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then
          (-J / 2) * (ProbabilityTheory.isingSpin (σ i) * ProbabilityTheory.isingSpin (σ j))
        else 0 from by rw [latticeFluidCoupling_apply]; split_ifs <;> ring]
    rw [sum_adj_eq _ fun i j ↦ by ring, ← Finset.mul_sum]; ring
  simp_rw [hsq, hbit, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hquad, show (∑ i : Fin N, (μ / 2) * ProbabilityTheory.isingSpin (σ i)) =
    (μ / 2) * ∑ i : Fin N, ProbabilityTheory.isingSpin (σ i) from (Finset.mul_sum ..).symm]; ring

/-- Normalized Gibbs probability measure of the finite-volume binary lattice-fluid model. -/
@[expose] noncomputable def latticeFluidGibbsMeasure (N : ℕ) (β J μ : ℝ) :
    Measure (Fin N → Bool) := ProbabilityTheory.latticeGibbsMeasure
  (fun σ : Fin N → Bool ↦ Real.exp (-β * latticeFluidHamiltonian J μ σ))
/-- Unfolding of `latticeFluidGibbsMeasure`. -/
theorem latticeFluidGibbsMeasure_def (N : ℕ) (β J μ : ℝ) :
    latticeFluidGibbsMeasure N β J μ = ProbabilityTheory.latticeGibbsMeasure
      (fun σ : Fin N → Bool ↦ Real.exp (-β * latticeFluidHamiltonian J μ σ)) := rfl

/-- Binary lattice-fluid Gibbs measure equals `ProbabilityTheory.isingGibbsMeasure`
(`main.tex:633-647`). -/
theorem latticeFluidGibbsMeasure_eq_isingGibbsMeasure (N : ℕ) (β J μ : ℝ) :
    latticeFluidGibbsMeasure N β J μ =
      ProbabilityTheory.isingGibbsMeasure β (latticeFluidCoupling N J) (fun _ ↦ μ / 2) := by
  have hw (σ : Fin N → Bool) : Real.exp (-β * latticeFluidHamiltonian J μ σ) =
      Real.exp (-β * (-J * ((N - 1 : ℕ) : ℝ) / 2 - μ * (N : ℝ) / 2)) *
        ProbabilityTheory.isingBoltzmannWeight β (latticeFluidCoupling N J) (fun _ ↦ μ / 2) σ := by
    rw [ProbabilityTheory.isingBoltzmannWeight_def,
      latticeFluidHamiltonian_eq_isingHamiltonian_add_const, mul_add, Real.exp_add, mul_comm]
  rw [latticeFluidGibbsMeasure_def, ProbabilityTheory.latticeGibbsMeasure_def,
    ProbabilityTheory.isingGibbsMeasure_def, show Fintype.ofFinite (Fin N → Bool) =
      (inferInstance : Fintype (Fin N → Bool)) from Subsingleton.elim _ _,
    ProbabilityTheory.latticeGibbsMeasure_def]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp_rw [hw]; rw [← Finset.mul_sum, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- `latticeFluidGibbsMeasure` is a probability measure for all parameters. -/
theorem isProbabilityMeasure_latticeFluidGibbsMeasure (N : ℕ) (β J μ : ℝ) :
    IsProbabilityMeasure (latticeFluidGibbsMeasure N β J μ) := by
  rw [latticeFluidGibbsMeasure_eq_isingGibbsMeasure]; infer_instance

/-! ### 3. Scalar lattice model on $\mathbb{Z}^+$ (§3.2) -/

/-- Finitely supported binary configurations $\sigma : \mathbb{N} \to \mathrm{Bool}$
(`main.tex:665`). -/
@[expose] def FinSuppConfig : Type := {σ : ℕ → Bool // {i : ℕ | σ i = true}.Finite}
/-- Unfolding of `FinSuppConfig`. -/
theorem finSuppConfig_def : FinSuppConfig = {σ : ℕ → Bool // {i : ℕ | σ i = true}.Finite} := rfl
/-- Finitely supported binary configurations satisfying $\sigma(0) = \mathrm{false}$. -/
@[expose] def DirichletConfig : Type := {σ : FinSuppConfig // σ.1 0 = false}
/-- Unfolding of `DirichletConfig`. -/
theorem dirichletConfig_def : DirichletConfig = {σ : FinSuppConfig // σ.1 0 = false} := rfl
private def finSuppZero : FinSuppConfig := ⟨fun _ ↦ false, by simp⟩
private def dirichletZero : DirichletConfig := ⟨finSuppZero, rfl⟩

/-- Discrete derivative $\partial\sigma(i) = \sigma(i + 1) - \sigma(i)$ on `ℕ → Bool`. -/
@[expose] def discreteDeriv (σ : ℕ → Bool) (i : ℕ) : ℝ :=
  (if σ (i + 1) then (1 : ℝ) else 0) - (if σ i then (1 : ℝ) else 0)
/-- Unfolding of `discreteDeriv`. -/
theorem discreteDeriv_def (σ : ℕ → Bool) (i : ℕ) : discreteDeriv σ i =
    (if σ (i + 1) then (1 : ℝ) else 0) - (if σ i then (1 : ℝ) else 0) := rfl
private lemma discreteDeriv_sq (σ : ℕ → Bool) (i : ℕ) :
    discreteDeriv σ i ^ 2 = if σ (i + 1) ≠ σ i then (1 : ℝ) else 0 := by
  rw [discreteDeriv_def]; cases σ (i + 1) <;> cases σ i <;> norm_num

/-- Scalar inhomogeneous lattice-fluid Hamiltonian (`main.tex:600, 658`). -/
@[expose] noncomputable def scalarHamiltonian (β μ : ℝ) (σ : ℕ → Bool) : ℝ :=
  -(∑' i : ℕ, interactionRate β i * discreteDeriv σ i ^ 2) -
    μ * (∑' i : ℕ, if σ i then (1 : ℝ) else 0)
/-- Unfolding of `scalarHamiltonian`. -/
theorem scalarHamiltonian_def (β μ : ℝ) (σ : ℕ → Bool) :
    scalarHamiltonian β μ σ = -(∑' i : ℕ, interactionRate β i * discreteDeriv σ i ^ 2) -
      μ * (∑' i : ℕ, if σ i then (1 : ℝ) else 0) := rfl
@[simp] theorem scalarHamiltonian_false (β μ : ℝ) : scalarHamiltonian β μ (fun _ ↦ false) = 0 := by
  simp [scalarHamiltonian_def, discreteDeriv_def]

private noncomputable def configBoundary (σ : DirichletConfig) : Finset ℕ :=
  symmDiff (σ.1.2.toFinset.image (· - 1)) σ.1.2.toFinset

private lemma mem_configBoundary_iff {σ : DirichletConfig} {j : ℕ} :
    j ∈ configBoundary σ ↔ σ.1.1 (j + 1) ≠ σ.1.1 j := by
  have hA : j ∈ σ.1.2.toFinset.image (· - 1) ↔ σ.1.1 (j + 1) = true := by
    simp only [Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun ⟨k, hk, heq⟩ ↦ by
      have : k ≠ 0 := fun h ↦ by subst h; simp [σ.2] at hk
      rwa [← heq, show k - 1 + 1 = k by omega], fun hj ↦ ⟨j + 1, hj, by omega⟩⟩
  have hF : j ∈ σ.1.2.toFinset ↔ σ.1.1 j = true := by simp [Set.Finite.mem_toFinset]
  rw [configBoundary, Finset.mem_symmDiff, hA, hF]
  cases σ.1.1 (j + 1) <;> cases σ.1.1 j <;> simp

private lemma even_card_configBoundary (σ : DirichletConfig) : Even (configBoundary σ).card := by
  have h0 : 0 ∉ σ.1.2.toFinset := by simp [Set.Finite.mem_toFinset, σ.2]
  let F := σ.1.2.toFinset; let A := F.image (· - 1)
  have hcard : A.card = F.card := Finset.card_image_of_injOn fun x hx y hy hxy ↦ by
    have : x ≠ 0 := fun h ↦ h0 (h ▸ hx); have : y ≠ 0 := fun h ↦ h0 (h ▸ hy)
    have : x - 1 = y - 1 := hxy; omega
  have hsymm : configBoundary σ = (A \ F) ∪ (F \ A) := by
    ext x; simp only [configBoundary, Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hs1 := Finset.card_sdiff_add_card_inter A F
  have hs2 := Finset.card_sdiff_add_card_inter F A; rw [Finset.inter_comm] at hs2
  rw [hsymm, Finset.card_union_of_disjoint disjoint_sdiff_sdiff,
    Nat.add_right_cancel (hs2.trans (hcard.symm.trans hs1.symm))]
  exact ⟨(A \ F).card, by omega⟩

private def parityConfig (B : Finset ℕ) : ℕ → Bool
  | 0 => false | k + 1 => decide (Odd (B.filter (· ≤ k)).card)

private lemma parityConfig_succ_ne_iff (B : Finset ℕ) (j : ℕ) :
    parityConfig B (j + 1) ≠ parityConfig B j ↔ j ∈ B := by
  cases j with
  | zero =>
    rw [parityConfig, parityConfig, show B.filter (· ≤ 0) = B.filter (· = 0) by ext; simp,
      Finset.filter_eq']; by_cases h0 : 0 ∈ B <;> simp [h0]
  | succ k =>
    have hu : B.filter (· ≤ k + 1) = B.filter (· ≤ k) ∪ B.filter (· = k + 1) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_union, Nat.le_succ_iff]; tauto
    rw [parityConfig, parityConfig, hu, Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega), Finset.filter_eq']
    by_cases hm : k + 1 ∈ B
    · rw [ite_eq_left hm, Finset.card_singleton]
      have : Odd ((B.filter (· ≤ k)).card + 1) ↔ ¬ Odd (B.filter (· ≤ k)).card := by
        rw [Nat.odd_iff, Nat.odd_iff]; omega
      cases hdec : decide (Odd (B.filter (· ≤ k)).card) <;> simp_all
    · simp [hm]

private def parityDirichletConfig (B : Finset ℕ) (hB : Even B.card) : DirichletConfig where
  val := ⟨parityConfig B, (Finset.range (B.sup id + 2)).finite_toSet.subset fun i hi ↦ by
    simp only [Finset.mem_coe, Finset.mem_range]; cases i with
    | zero => simp [parityConfig] at hi
    | succ k =>
      by_contra hlt
      have hfull : B.filter (· ≤ k) = B :=
        Finset.filter_true_of_mem fun x hx ↦ le_trans (Finset.le_sup (f := id) hx) (by omega)
      simp only [Set.mem_ofPred_eq, parityConfig, decide_eq_true_eq, hfull] at hi
      exact (Nat.not_odd_iff_even.mpr hB) hi⟩
  property := rfl

private lemma parity_list_union_and_length :
    ∀ l : List ℕ, l.SortedLT → Even l.length →
      (unionIntervalList l = ⋃ (i : ℕ) (_ : Odd (l.filter (fun x ↦ decide (x ≤ i))).length),
          Icc (i : ℝ) ((i + 1 : ℕ) : ℝ)) ∧
      (∀ M : ℕ, (∀ x ∈ l, x ≤ M) → intervalListLength l =
          ((Finset.range M).filter (fun i ↦ Odd (l.filter (fun x ↦ decide (x ≤ i))).length)).card)
  | [], _, _ => ⟨by simp, fun _ _ ↦ by simp⟩
  | [_], _, heven => by simp at heven
  | a :: b :: rest, hl, heven => by
    have hc1 := List.sortedLT_cons.mp hl; have hc2 := List.sortedLT_cons.mp hc1.2
    have hab : a < b := hc1.1 b (by simp)
    have heven_r : Even rest.length := by
      rcases heven with ⟨k, hk⟩; simp only [List.length_cons] at hk; exact ⟨k - 1, by omega⟩
    obtain ⟨ih_set, ih_len⟩ := parity_list_union_and_length rest hc2.2 heven_r
    have hfilt (i : ℕ) : Odd ((a :: b :: rest).filter (fun x ↦ decide (x ≤ i))).length ↔
        (a ≤ i ∧ i < b) ∨ Odd (rest.filter (fun x ↦ decide (x ≤ i))).length := by
      have hre (hib : i < b) : rest.filter (fun x ↦ decide (x ≤ i)) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx ↦ by
          have := hc2.1 x hx; simp only [decide_eq_true_eq]; omega
      by_cases hb : i < b
      · by_cases ha : a ≤ i <;> simp [show ¬(b ≤ i) by omega, hre hb, hb, ha]
      · have hpar : Odd (rest.filter (fun x ↦ decide (x ≤ i))).length.succ.succ ↔
            Odd (rest.filter (fun x ↦ decide (x ≤ i))).length := by
          rw [Nat.odd_iff, Nat.odd_iff]; omega
        simp [show a ≤ i by omega, show b ≤ i by omega, hpar, hb]
    have hIcc : Icc (a : ℝ) (b : ℝ) =
        ⋃ (i : ℕ) (_ : a ≤ i ∧ i < b), Icc (i : ℝ) ((i + 1 : ℕ) : ℝ) := by
      ext x; simp only [mem_Icc, mem_iUnion, exists_prop]
      refine ⟨fun ⟨hax, hxb⟩ ↦ ?_, fun ⟨i, ⟨hai, _⟩, hix, hxi⟩ ↦
        ⟨le_trans (Nat.cast_le.mpr hai) hix, le_trans hxi (Nat.cast_le.mpr (by omega))⟩⟩
      rcases eq_or_lt_of_le hxb with rfl | hlt
      · exact ⟨b - 1, ⟨by omega, by omega⟩, by norm_cast; omega, by norm_cast; omega⟩
      · have h0 : 0 ≤ x := le_trans (Nat.cast_nonneg a) hax
        exact ⟨Nat.floor x, ⟨Nat.le_floor hax, (Nat.floor_lt h0).mpr hlt⟩,
          Nat.floor_le h0, by push_cast; exact (Nat.lt_floor_add_one x).le⟩
    refine ⟨?_, fun M hM ↦ ?_⟩
    · rw [unionIntervalList_cons_cons, ih_set, hIcc]
      ext x; simp only [mem_union, mem_iUnion, exists_prop, hfilt]
      exact ⟨fun h ↦ h.elim (fun ⟨i, hi, hx⟩ ↦ ⟨i, Or.inl hi, hx⟩)
          (fun ⟨i, hi, hx⟩ ↦ ⟨i, Or.inr hi, hx⟩),
        fun ⟨i, h, hx⟩ ↦ h.elim (fun hi ↦ Or.inl ⟨i, hi, hx⟩) (fun hi ↦ Or.inr ⟨i, hi, hx⟩)⟩
    · have hbM : b ≤ M := hM b (by simp)
      rw [intervalListLength_cons_cons, ih_len M fun x hx ↦ hM x (by simp [hx])]
      have hset : (Finset.range M).filter
            (fun i ↦ Odd ((a :: b :: rest).filter (fun x ↦ decide (x ≤ i))).length) =
          Finset.Ico a b ∪ (Finset.range M).filter
            (fun i ↦ Odd (rest.filter (fun x ↦ decide (x ≤ i))).length) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico,
          hfilt]; exact ⟨fun ⟨hiM, h⟩ ↦ h.elim Or.inl (fun hi ↦ Or.inr ⟨hiM, hi⟩), fun h ↦
          h.elim (fun ⟨hai, hib⟩ ↦ ⟨by omega, Or.inl ⟨hai, hib⟩⟩) fun ⟨hiM, hi⟩ ↦ ⟨hiM, Or.inr hi⟩⟩
      rw [hset, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        rw [Finset.mem_Ico] at h1; rw [Finset.mem_filter] at h2
        obtain ⟨x, hx⟩ := List.length_pos_iff_exists_mem.mp h2.2.pos
        rw [List.mem_filter, decide_eq_true_eq] at hx; have := hc2.1 x hx.1; omega), Nat.card_Ico]

/-- Canonical bijection `DirichletConfig ≃ IntegerSubset` (`main.tex:671-674`). -/
noncomputable def dirichletConfigEquiv : DirichletConfig ≃ IntegerSubset where
  toFun σ := IntegerSubset.ofBoundary (configBoundary σ) (even_card_configBoundary σ)
  invFun S := parityDirichletConfig S.boundary S.even_card_boundary
  left_inv σ := by
    apply Subtype.ext; apply Subtype.ext; funext i; induction i with
    | zero => exact σ.2.symm
    | succ j ih =>
      have hiff := (parityConfig_succ_ne_iff (configBoundary σ) j).trans
        (mem_configBoundary_iff (σ := σ) (j := j))
      have ih' : parityConfig (configBoundary σ) j = σ.1.1 j := by
        dsimp only [parityDirichletConfig] at ih; rwa [IntegerSubset.boundary_ofBoundary] at ih
      dsimp only [parityDirichletConfig]; rw [IntegerSubset.boundary_ofBoundary]
      cases h1 : parityConfig (configBoundary σ) (j + 1) <;>
        cases h2 : σ.1.1 (j + 1) <;> cases h3 : σ.1.1 j <;> simp_all
  right_inv S := by
    have hb : configBoundary (parityDirichletConfig S.boundary S.even_card_boundary) =
        S.boundary := by
      ext j; rw [mem_configBoundary_iff]; exact parityConfig_succ_ne_iff S.boundary j
    change IntegerSubset.ofBoundary
      (configBoundary (parityDirichletConfig S.boundary S.even_card_boundary)) _ = S
    rw [IntegerSubset.ext_iff, IntegerSubset.toSet_ofBoundary, hb,
      ← S.toSet_eq_unionIntervalList_boundary]

/-- Boundary membership characterization for `dirichletConfigEquiv`. -/
theorem mem_boundary_dirichletConfigEquiv_iff {σ : DirichletConfig} {j : ℕ} :
    j ∈ (dirichletConfigEquiv σ).boundary ↔ σ.1.1 (j + 1) ≠ σ.1.1 j := by
  change j ∈ (IntegerSubset.ofBoundary (configBoundary σ)
    (even_card_configBoundary σ)).boundary ↔ _
  rw [IntegerSubset.boundary_ofBoundary, mem_configBoundary_iff]
@[simp] theorem dirichletConfigEquiv_symm_apply_zero (S : IntegerSubset) :
    (dirichletConfigEquiv.symm S).1.1 0 = false := by rfl
@[simp] theorem dirichletConfigEquiv_symm_apply_succ (S : IntegerSubset) (i : ℕ) :
    (dirichletConfigEquiv.symm S).1.1 (i + 1) =
      decide (Odd (S.boundary.filter (· ≤ i)).card) := by rfl

private lemma sort_filter_length (B : Finset ℕ) (i : ℕ) :
    ((B.sort (· ≤ ·)).filter (fun x ↦ decide (x ≤ i))).length = (B.filter (· ≤ i)).card := by
  rw [← List.toFinset_card_of_nodup ((Finset.sort_nodup B (· ≤ ·)).filter _)]; congr 1; ext; simp

private lemma odd_filter_boundary_iff {σ : DirichletConfig} {i : ℕ} :
    Odd ((configBoundary σ).filter (· ≤ i)).card ↔ σ.1.1 (i + 1) = true := by
  have hleft := congrArg (fun τ : DirichletConfig ↦ τ.1.1 (i + 1))
    (dirichletConfigEquiv.symm_apply_apply σ)
  have hsymm : (dirichletConfigEquiv.symm (dirichletConfigEquiv σ)).1.1 (i + 1) =
      decide (Odd ((configBoundary σ).filter (· ≤ i)).card) := by
    rw [dirichletConfigEquiv_symm_apply_succ]
    change decide (Odd ((IntegerSubset.ofBoundary
      (configBoundary σ) (even_card_configBoundary σ)).boundary.filter (· ≤ i)).card) = _
    rw [IntegerSubset.boundary_ofBoundary]
  exact iff_of_eq ((decide_eq_true_eq).symm.trans (congrArg (· = true) (hsymm.symm.trans hleft)))

/-- Geometric representation `(dirichletConfigEquiv σ).toSet`. -/
theorem toSet_dirichletConfigEquiv (σ : DirichletConfig) :
    (dirichletConfigEquiv σ).toSet =
      ⋃ (i : ℕ) (_ : σ.1.1 (i + 1) = true), Icc (i : ℝ) ((i + 1 : ℕ) : ℝ) := by
  change (IntegerSubset.ofBoundary (configBoundary σ) (even_card_configBoundary σ)).toSet = _
  rw [IntegerSubset.toSet_ofBoundary,
    (parity_list_union_and_length ((configBoundary σ).sort (· ≤ ·))
      (Finset.sortedLT_sort _) (by simpa using even_card_configBoundary σ)).1]
  ext x; simp only [mem_iUnion, exists_prop, sort_filter_length, odd_filter_boundary_iff]

/-- Total subset length $|S|$ matches $\sum_i \sigma(i)$ under `dirichletConfigEquiv`. -/
theorem length_dirichletConfigEquiv (σ : DirichletConfig) :
    (dirichletConfigEquiv σ).length = ∑' i : ℕ, if σ.1.1 i then 1 else 0 := by
  let M := (configBoundary σ).sup id + 1
  have hlen := (parity_list_union_and_length ((configBoundary σ).sort (· ≤ ·))
    (Finset.sortedLT_sort _) (by simpa using even_card_configBoundary σ)).2 M fun x hx ↦ by
      rw [Finset.mem_sort] at hx; exact le_trans (Finset.le_sup (f := id) hx) (Nat.le_succ _)
  have hsupp (i : ℕ) (hi : M ≤ i) : σ.1.1 (i + 1) = false := Bool.eq_false_iff.mpr fun ht ↦ by
    have hf : (configBoundary σ).filter (· ≤ i) = configBoundary σ :=
      Finset.filter_true_of_mem fun x hx ↦
        le_trans (Finset.le_sup (f := id) hx) (by change (configBoundary σ).sup id ≤ i; omega)
    exact (Nat.not_odd_iff_even.mpr (even_card_configBoundary σ))
      (hf ▸ odd_filter_boundary_iff.mpr ht)
  have hsum_eq : (∑' i : ℕ, if σ.1.1 i then (1 : ℕ) else 0) =
      ∑ i ∈ Finset.range M, if σ.1.1 (i + 1) then (1 : ℕ) else 0 := by
    rw [tsum_eq_sum (s := Finset.range (M + 1)) fun i hi ↦ by
      cases i with | zero => simp [σ.2] | succ k => simp [hsupp k (by simpa using hi)],
      Finset.sum_range_succ', σ.2]; simp
  change (IntegerSubset.ofBoundary (configBoundary σ) (even_card_configBoundary σ)).length = _
  rw [IntegerSubset.length_def, IntegerSubset.boundary_ofBoundary, hlen, hsum_eq,
    Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hiff : Odd (((configBoundary σ).sort (· ≤ ·)).filter (fun x ↦ decide (x ≤ i))).length ↔
      σ.1.1 (i + 1) = true := by rw [sort_filter_length]; exact odd_filter_boundary_iff
  cases h : σ.1.1 (i + 1) <;> simp [hiff, h]

private lemma exp_scalarHamiltonian_dirichlet {β μ : ℝ} (hβ : 0 < β) (σ : DirichletConfig) :
    Real.exp (-β * scalarHamiltonian β μ σ.1.1) = (dirichletConfigEquiv σ).realWeight β *
      (Real.exp (β * μ)) ^ (dirichletConfigEquiv σ).length := by
  let S := dirichletConfigEquiv σ
  have htsum_g : (∑' i : ℕ, interactionRate β i * discreteDeriv σ.1.1 i ^ 2) =
      ∑ i ∈ S.boundary, interactionRate β i := by
    rw [tsum_eq_sum (s := S.boundary) fun i hi ↦ by
      rw [discreteDeriv_sq, ite_eq_right fun h ↦ hi (mem_boundary_dirichletConfigEquiv_iff.mpr h),
        mul_zero]]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [discreteDeriv_sq, ite_eq_left (mem_boundary_dirichletConfigEquiv_iff.mp hi), mul_one]
  have hfin : ∀ i ∉ σ.1.2.toFinset, σ.1.1 i = false := fun i hi ↦ Bool.eq_false_iff.mpr fun ht ↦
    hi (by simpa [Set.Finite.mem_toFinset] using ht)
  have htsum_m : (∑' i : ℕ, if σ.1.1 i then (1 : ℝ) else 0) = (S.length : ℝ) := by
    rw [tsum_eq_sum (s := σ.1.2.toFinset) fun i hi ↦ by simp [hfin i hi],
      length_dirichletConfigEquiv σ,
      tsum_eq_sum (s := σ.1.2.toFinset) fun i hi ↦ by simp [hfin i hi], Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by cases σ.1.1 i <;> simp
  rw [scalarHamiltonian_def, htsum_g, htsum_m, show -β * (-(∑ i ∈ S.boundary,
      interactionRate β i) - μ * (S.length : ℝ)) =
      (∑ i ∈ S.boundary, β * interactionRate β i) + (S.length : ℝ) * (β * μ) by
    simp_rw [mul_sub, mul_neg, neg_mul, neg_neg, Finset.mul_sum]; ring,
    Real.exp_add, Real.exp_sum, Real.exp_nat_mul, IntegerSubset.realWeight_def]
  exact congrArg (· * Real.exp (β * μ) ^ S.length)
    (Finset.prod_congr rfl fun i _ ↦ exp_mul_interactionRate hβ.ne' i (by positivity))

/-- Partition function of the Dirichlet-boundary scalar lattice model on $\mathbb{Z}^+$
(`main.tex:605, 682`). -/
theorem hasSum_scalarPartition_dirichlet {β μ : ℝ} (hβ : 0 < β) (hμ : μ < 0) :
    HasSum (fun σ : DirichletConfig ↦ Real.exp (-β * scalarHamiltonian β μ σ.1.1))
      (1 / (1 - Real.exp (β * μ)) ^ β⁻¹) := by
  have hx_lt : Real.exp (β * μ) < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hβ hμ)
  have hst := hasSum_superTelescoping_real (β := β) (x := Real.exp (β * μ))
    hβ.ne' (fun i _ ↦ by positivity) (abs_lt.mpr ⟨by linarith [Real.exp_pos (β * μ)], hx_lt⟩)
  rw [show (fun σ : DirichletConfig ↦ Real.exp (-β * scalarHamiltonian β μ σ.1.1)) =
      (fun S : IntegerSubset ↦ S.realWeight β * (Real.exp (β * μ)) ^ S.length) ∘
        dirichletConfigEquiv from funext fun σ ↦ exp_scalarHamiltonian_dirichlet hβ σ]
  exact (dirichletConfigEquiv.hasSum_iff).mpr hst

private def finSuppSplitEquiv : DirichletConfig ⊕ DirichletConfig ≃ FinSuppConfig where
  toFun := Sum.elim (fun τ ↦ τ.1) fun τ ↦
    ⟨fun i ↦ if i = 0 then true else τ.1.1 i, (τ.1.2.insert 0).subset fun i hi ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff] at hi ⊢
      by_cases hi0 : i = 0 <;> [exact Or.inl hi0; exact Or.inr (by rwa [ite_eq_right hi0] at hi)]⟩
  invFun σ :=
    let τ : DirichletConfig := ⟨⟨fun i ↦ if i = 0 then false else σ.1 i,
      σ.2.subset fun i hi ↦ by
        simp only [Set.mem_ofPred_eq] at hi ⊢
        by_cases hi0 : i = 0 <;> [simp [hi0] at hi; rwa [ite_eq_right hi0] at hi]⟩, rfl⟩
    if σ.1 0 then Sum.inr τ else Sum.inl τ
  left_inv x := by
    rcases x with τ | τ
    · change (if τ.1.1 0 = true then _ else Sum.inl _) = Sum.inl τ
      simp only [τ.2, Bool.false_eq_true, ↓reduceIte]; congr 1
      apply Subtype.ext; apply Subtype.ext; funext i; dsimp only [Sum.elim]; cases i <;> simp [τ.2]
    · change (if true = true then Sum.inr _ else _) = Sum.inr τ
      simp only [↓reduceIte]; congr 1
      apply Subtype.ext; apply Subtype.ext; funext i; dsimp only [Sum.elim]; cases i <;> simp [τ.2]
  right_inv σ := by
    cases h0 : σ.1 0
    · change Sum.elim _ _ (if σ.1 0 = true then _ else _) = σ
      simp only [h0, Bool.false_eq_true, ↓reduceIte]; apply Subtype.ext; funext i
      dsimp only [Sum.elim]; cases i <;> simp [h0]
    · change Sum.elim _ _ (if σ.1 0 = true then _ else _) = σ
      simp only [h0, ↓reduceIte]; apply Subtype.ext; funext i
      dsimp only [Sum.elim]; cases i <;> simp [h0]

private lemma scalarHamiltonian_finSuppSplit_inr (β μ : ℝ) (τ : DirichletConfig) :
    Real.exp (-β * scalarHamiltonian β μ (finSuppSplitEquiv (Sum.inr τ)).1) =
      Real.exp (β * μ) * Real.exp (-β * scalarHamiltonian β μ τ.1.1) := by
  let σ : FinSuppConfig := finSuppSplitEquiv (Sum.inr τ)
  have hval0 : σ.1 0 = true := rfl
  have hval_succ (k : ℕ) : σ.1 (k + 1) = τ.1.1 (k + 1) := by
    change (if k + 1 = 0 then true else τ.1.1 (k + 1)) = τ.1.1 (k + 1)
    simp
  have hgrad : (∑' i : ℕ, interactionRate β i * discreteDeriv σ.1 i ^ 2) =
      ∑' i : ℕ, interactionRate β i * discreteDeriv τ.1.1 i ^ 2 := by
    congr 1; funext i; cases i with
    | zero => simp [interactionRate_zero_right]
    | succ k => simp [discreteDeriv_def, hval_succ]
  have hsum (s : FinSuppConfig) : Summable fun i : ℕ ↦ if s.1 i then (1 : ℝ) else 0 :=
    summable_of_ne_finset_zero (s := s.2.toFinset) fun i hi ↦ by
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hi; simp [Bool.eq_false_iff.mpr hi]
  have hpart : (∑' i : ℕ, if σ.1 i then (1 : ℝ) else 0) =
      1 + ∑' i : ℕ, if τ.1.1 i then (1 : ℝ) else 0 := by
    rw [(hsum σ).tsum_eq_zero_add, (hsum τ.1).tsum_eq_zero_add, hval0, τ.2]
    simp [hval_succ]
  rw [scalarHamiltonian_def, scalarHamiltonian_def, hgrad, hpart,
    show -β * (-(∑' i : ℕ, interactionRate β i * discreteDeriv τ.1.1 i ^ 2) -
        μ * (1 + ∑' i : ℕ, if τ.1.1 i = true then 1 else 0)) =
      β * μ + -β * (-(∑' i : ℕ, interactionRate β i * discreteDeriv τ.1.1 i ^ 2) -
        μ * ∑' i : ℕ, if τ.1.1 i = true then 1 else 0) by ring, Real.exp_add]

/-- Partition function of the literal unconstrained finite-support scalar lattice model on
$\mathbb{Z}^+$ (`main.tex:600, 658-682`). -/
theorem hasSum_scalarPartition_free {β μ : ℝ} (hβ : 0 < β) (hμ : μ < 0) :
    HasSum (fun σ : FinSuppConfig ↦ Real.exp (-β * scalarHamiltonian β μ σ.1))
      ((1 + Real.exp (β * μ)) / (1 - Real.exp (β * μ)) ^ β⁻¹) := by
  let f : DirichletConfig ⊕ DirichletConfig → ℝ := fun x ↦
    Real.exp (-β * scalarHamiltonian β μ (finSuppSplitEquiv x).1)
  have h1 : HasSum (f ∘ Sum.inl) (1 / (1 - Real.exp (β * μ)) ^ β⁻¹) :=
    hasSum_scalarPartition_dirichlet hβ hμ
  have h2 : HasSum (f ∘ Sum.inr) (Real.exp (β * μ) * (1 / (1 - Real.exp (β * μ)) ^ β⁻¹)) := by
    change HasSum (fun τ : DirichletConfig ↦
      Real.exp (-β * scalarHamiltonian β μ (finSuppSplitEquiv (Sum.inr τ)).1)) _
    simp_rw [scalarHamiltonian_finSuppSplit_inr]
    exact (hasSum_scalarPartition_dirichlet hβ hμ).mul_left (Real.exp (β * μ))
  have hsum : HasSum f ((1 + Real.exp (β * μ)) / (1 - Real.exp (β * μ)) ^ β⁻¹) := by
    convert h1.sum h2 using 1; ring
  exact (finSuppSplitEquiv.hasSum_iff).mp hsum

/-- Free-boundary scalar partition sum exceeds $(1 - e^{\beta\mu})^{-1/\beta}$. -/
theorem scalarPartition_free_ne_dirichlet {β μ : ℝ} (hβ : 0 < β) (hμ : μ < 0) :
    (∑' σ : FinSuppConfig, Real.exp (-β * scalarHamiltonian β μ σ.1)) ≠
      1 / (1 - Real.exp (β * μ)) ^ β⁻¹ := by
  rw [(hasSum_scalarPartition_free hβ hμ).tsum_eq]
  have h1 : 0 < 1 - Real.exp (β * μ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hβ hμ))
  have hpow : 0 < (1 - Real.exp (β * μ)) ^ β⁻¹ := Real.rpow_pos_of_pos h1 _
  have hexp : 0 < Real.exp (β * μ) := Real.exp_pos _
  intro h; have h2 := congrArg (· * (1 - Real.exp (β * μ)) ^ β⁻¹) h
  rw [div_mul_cancel₀ _ hpow.ne', div_mul_cancel₀ _ hpow.ne'] at h2; linarith

/-! ### 4. Vectorial prime lattice model and Riemann zeta function (§3.3, Theorem 3) -/

/-- Finitely supported vectorial binary configurations (`main.tex:575`). -/
@[expose] def VecConfig : Type :=
  {σ : ℕ → ℕ → Bool // {p : ℕ × ℕ | σ p.1 p.2 = true}.Finite}
/-- Unfolding of `VecConfig`. -/
theorem vecConfig_def :
    VecConfig = {σ : ℕ → ℕ → Bool // {p : ℕ × ℕ | σ p.1 p.2 = true}.Finite} := rfl
/-- Vectorial configurations satisfying $\sigma_k(0) = \mathrm{false}$ for all $k$. -/
@[expose] def VecDirichletConfig : Type := {σ : VecConfig // ∀ k : ℕ, σ.1 k 0 = false}
/-- Unfolding of `VecDirichletConfig`. -/
theorem vecDirichletConfig_def :
    VecDirichletConfig = {σ : VecConfig // ∀ k : ℕ, σ.1 k 0 = false} := rfl
instance : MeasurableSpace VecConfig := ⊤
instance : MeasurableSpace VecDirichletConfig := ⊤

/-- Prime chemical potential $\mu_k = -\ln(p_k)$ (`main.tex:591, 718`). -/
@[expose] noncomputable def primeMu (k : ℕ) : ℝ := -Real.log (Nat.nth Nat.Prime k : ℝ)
/-- Unfolding of `primeMu`. -/
theorem primeMu_def (k : ℕ) : primeMu k = -Real.log (Nat.nth Nat.Prime k : ℝ) := rfl

/-- Vectorial inhomogeneous lattice Hamiltonian (`main.tex:578, 751`). -/
@[expose] noncomputable def vecHamiltonian (β : ℝ) (μ : ℕ → ℝ) (σ : VecConfig) : ℝ :=
  -(∑' i : ℕ, interactionRate β i * (∑' k : ℕ, discreteDeriv (σ.1 k) i ^ 2)) -
    ∑' i : ℕ, ∑' k : ℕ, μ k * (if σ.1 k i then (1 : ℝ) else 0)
/-- Unfolding of `vecHamiltonian`. -/
theorem vecHamiltonian_def (β : ℝ) (μ : ℕ → ℝ) (σ : VecConfig) :
    vecHamiltonian β μ σ =
      -(∑' i : ℕ, interactionRate β i * (∑' k : ℕ, discreteDeriv (σ.1 k) i ^ 2)) -
        ∑' i : ℕ, ∑' k : ℕ, μ k * (if σ.1 k i then (1 : ℝ) else 0) := rfl

private lemma vecConfig_exists_bounds (σ : VecConfig) :
    ∃ K I : ℕ, ∀ k i : ℕ, K ≤ k ∨ I ≤ i → σ.1 k i = false := by
  let S := σ.2.toFinset; refine ⟨S.sup Prod.fst + 1, S.sup Prod.snd + 1, fun k i hki ↦ ?_⟩
  by_contra hne
  have hm : (k, i) ∈ S := by
    simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; cases h : σ.1 k i <;> simp_all
  have h1 := Finset.le_sup (f := Prod.fst) hm; have h2 := Finset.le_sup (f := Prod.snd) hm
  rcases hki with hk | hi <;> omega

private lemma finite_slice_fst (σ : VecConfig) (k : ℕ) : {i : ℕ | σ.1 k i = true}.Finite :=
  σ.2.preimage (f := fun i : ℕ ↦ (k, i)) fun _ _ _ _ h ↦ (Prod.mk.inj h).2
private lemma finite_slice_snd (σ : VecConfig) (i : ℕ) : {k : ℕ | σ.1 k i = true}.Finite :=
  σ.2.preimage (f := fun k : ℕ ↦ (k, i)) fun _ _ _ _ h ↦ (Prod.mk.inj h).1

private lemma tsum_tsum_eq_of_bounded {K I : ℕ} (f : ℕ → ℕ → ℝ)
    (hf : ∀ k i : ℕ, K ≤ k ∨ I ≤ i → f k i = 0) :
    (∑' i : ℕ, ∑' k : ℕ, f k i) = ∑ i ∈ Finset.range I, ∑ k ∈ Finset.range K, f k i := by
  rw [show (fun i ↦ ∑' k : ℕ, f k i) = fun i ↦ ∑ k ∈ Finset.range K, f k i from funext fun i ↦
    tsum_eq_sum (s := Finset.range K) fun k hk ↦ hf k i (Or.inl (by simpa using hk))]
  exact tsum_eq_sum (s := Finset.range I) fun i hi ↦
    Finset.sum_eq_zero fun k _ ↦ hf k i (Or.inr (by simpa using hi))

/-- Componentwise decomposition $H(\vec{\sigma}) = \sum_k H_k(\sigma_k)$ (`main.tex:744`). -/
theorem vecHamiltonian_eq_tsum_scalarHamiltonian (β : ℝ) (μ : ℕ → ℝ) (σ : VecConfig) :
    vecHamiltonian β μ σ = ∑' k : ℕ, scalarHamiltonian β (μ k) (σ.1 k) := by
  obtain ⟨K, I, hKI⟩ := vecConfig_exists_bounds σ
  have hdz (k i : ℕ) (h : K ≤ k ∨ I ≤ i) :
      interactionRate β i * discreteDeriv (σ.1 k) i ^ 2 = 0 := by
    rw [discreteDeriv_sq]; rcases h with hk | hi
    · rw [hKI k (i + 1) (Or.inl hk), hKI k i (Or.inl hk)]; simp
    · rw [hKI k (i + 1) (Or.inr (by omega)), hKI k i (Or.inr hi)]; simp
  have hbz (k i : ℕ) (h : K ≤ k ∨ I ≤ i) : μ k * (if σ.1 k i then (1 : ℝ) else 0) = 0 := by
    rw [hKI k i h]; simp
  have hgrad : (∑' i : ℕ, interactionRate β i * ∑' k : ℕ, discreteDeriv (σ.1 k) i ^ 2) =
      ∑ i ∈ Finset.range I, ∑ k ∈ Finset.range K,
        interactionRate β i * discreteDeriv (σ.1 k) i ^ 2 := by
    have hmul (i : ℕ) :
        (interactionRate β i * ∑' k : ℕ, discreteDeriv (σ.1 k) i ^ 2) =
          ∑' k : ℕ, interactionRate β i * discreteDeriv (σ.1 k) i ^ 2 := by
      have hs : Summable fun k : ℕ ↦ discreteDeriv (σ.1 k) i ^ 2 :=
        summable_of_ne_finset_zero (s := Finset.range K) fun k hk ↦ by
          have hkge : K ≤ k := by simpa using hk
          rw [discreteDeriv_sq, hKI k (i + 1) (Or.inl hkge), hKI k i (Or.inl hkge)]
          simp
      rw [← hs.tsum_mul_left]
    simp_rw [hmul]
    exact tsum_tsum_eq_of_bounded _ hdz
  have hsc (k : ℕ) : scalarHamiltonian β (μ k) (σ.1 k) =
      -(∑ i ∈ Finset.range I, interactionRate β i * discreteDeriv (σ.1 k) i ^ 2) -
        ∑ i ∈ Finset.range I, μ k * (if σ.1 k i then (1 : ℝ) else 0) := by
    rw [scalarHamiltonian_def, tsum_eq_sum (s := Finset.range I) fun i hi ↦
        hdz k i (Or.inr (by simpa using hi)),
      tsum_eq_sum (s := Finset.range I) fun i hi ↦ by
        rw [hKI k i (Or.inr (by simpa using hi))]; simp, Finset.mul_sum]
  have hrhs : (∑' k : ℕ, scalarHamiltonian β (μ k) (σ.1 k)) =
      ∑ k ∈ Finset.range K, scalarHamiltonian β (μ k) (σ.1 k) :=
    tsum_eq_sum (s := Finset.range K) fun k hk ↦ by
      rw [hsc k, Finset.sum_eq_zero fun i _ ↦ hdz k i (Or.inl (by simpa using hk)),
        Finset.sum_eq_zero fun i _ ↦ hbz k i (Or.inl (by simpa using hk)), neg_zero, sub_zero]
  rw [vecHamiltonian_def, hgrad, tsum_tsum_eq_of_bounded _ hbz, hrhs]
  simp_rw [hsc, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [Finset.sum_comm (s := Finset.range K), Finset.sum_comm (s := Finset.range K)]

/-- Boltzmann weight factorization $e^{-\beta H(\vec{\sigma})} =
\prod_k e^{-\beta H_k(\sigma_k)}$ (`main.tex:725-729`). -/
theorem exp_neg_mul_vecHamiltonian (β : ℝ) (μ : ℕ → ℝ) (σ : VecConfig) :
    Real.exp (-β * vecHamiltonian β μ σ) =
      ∏ᶠ k : ℕ, Real.exp (-β * scalarHamiltonian β (μ k) (σ.1 k)) := by
  obtain ⟨K, _, hKI⟩ := vecConfig_exists_bounds σ
  have hzero (k : ℕ) (hk : K ≤ k) : scalarHamiltonian β (μ k) (σ.1 k) = 0 := by
    rw [show σ.1 k = fun _ ↦ false from funext fun i ↦ hKI k i (Or.inl hk), scalarHamiltonian_false]
  rw [vecHamiltonian_eq_tsum_scalarHamiltonian, tsum_eq_sum (s := Finset.range K) fun k hk ↦
      hzero k (by simpa using hk), Finset.mul_sum, Real.exp_sum]
  have hsupp : Function.mulSupport
      (fun k : ℕ ↦ Real.exp (-β * scalarHamiltonian β (μ k) (σ.1 k))) ⊆
      ↑(Finset.range K) := fun k hk ↦ by
    by_contra hnot; simp only [Function.mem_mulSupport, ne_eq] at hk
    rw [Finset.mem_coe, Finset.mem_range, not_lt] at hnot
    exact hk (by rw [hzero k hnot, mul_zero, Real.exp_zero])
  exact (finprod_eq_prod_of_mulSupport_subset _ hsupp).symm

private lemma hasSum_finprod_finSuppFam {α : Type*} (zero : α)
    (w : ℕ → α → ℝ) (Z : ℕ → ℝ) (Z_tot : ℝ)
    (hw_nonneg : ∀ k a, 0 ≤ w k a) (hw_zero : ∀ k, w k zero = 1)
    (hw_sum : ∀ k, HasSum (w k) (Z k)) (hZ_prod : HasProd Z Z_tot) :
    HasSum (fun f : {f : ℕ → α // {k : ℕ | f k ≠ zero}.Finite} ↦ ∏ᶠ k : ℕ, w k (f.1 k))
      Z_tot := by
  classical
  let Fam := {f : ℕ → α // {k : ℕ | f k ≠ zero}.Finite}
  let term : Fam → ℝ := fun f ↦ ∏ᶠ k : ℕ, w k (f.1 k)
  have hZ_ge1 (k : ℕ) : 1 ≤ Z k := by
    simpa [hw_zero k, (hw_sum k).tsum_eq] using
      (hw_sum k).summable.sum_le_tsum ({zero} : Finset α) fun a _ ↦ hw_nonneg k a
  let P : ℕ → ℝ := fun M ↦ ∏ k ∈ Finset.range M, Z k
  have hP_mono : Monotone P := monotone_nat_of_le_succ fun n ↦ by
    dsimp only [P]; rw [Finset.prod_range_succ]
    exact le_mul_of_one_le_right
      (Finset.prod_nonneg fun k _ ↦ le_trans zero_le_one (hZ_ge1 k)) (hZ_ge1 n)
  have hterm_nn (f : Fam) : 0 ≤ term f := finprod_nonneg fun k ↦ hw_nonneg k (f.1 k)
  have hterm_prod (f : Fam) (K : ℕ) (hK : ∀ k, K ≤ k → f.1 k = zero) :
      term f = ∏ k ∈ Finset.range K, w k (f.1 k) :=
    finprod_eq_prod_of_mulSupport_subset _ fun k hk ↦ by
      by_contra hnot; simp only [Function.mem_mulSupport, ne_eq] at hk
      exact hk (by rw [hK k (by simpa using hnot), hw_zero k])
  have h_upper (F : Finset Fam) : ∑ f ∈ F, term f ≤ Z_tot := by
    let K := (F.biUnion fun f ↦ f.2.toFinset).sup id + 1
    have hK : ∀ f ∈ F, ∀ k : ℕ, K ≤ k → f.1 k = zero := fun f hf k hk ↦ by
      by_contra hne
      have hmem : k ∈ f.2.toFinset := (Set.Finite.mem_toFinset _).mpr hne
      have hmem_u : k ∈ F.biUnion fun f ↦ f.2.toFinset := Finset.mem_biUnion.mpr ⟨f, hf, hmem⟩
      have hle := Finset.le_sup (f := id) hmem_u
      change k ≤ (F.biUnion fun f ↦ f.2.toFinset).sup id at hle; omega
    let B : Fin K → Finset α := fun k ↦ F.image fun f ↦ f.1 k.1
    have hinj : Set.InjOn (fun (f : Fam) (k : Fin K) ↦ f.1 k.1) F := fun f₁ h₁ f₂ h₂ heq ↦
      Subtype.ext <| funext fun k ↦ if hk : k < K then congrFun heq ⟨k, hk⟩
        else by rw [hK f₁ h₁ k (by omega), hK f₂ h₂ k (by omega)]
    rw [Finset.sum_congr rfl fun f hf ↦ by
      rw [hterm_prod f K (hK f hf), ← Fin.prod_univ_eq_prod_range]]
    calc ∑ f ∈ F, ∏ k : Fin K, w k.1 (f.1 k.1)
        = ∑ g ∈ F.image (fun (f : Fam) (k : Fin K) ↦ f.1 k.1), ∏ k : Fin K, w k.1 (g k) := by
          symm; exact Finset.sum_image (f := fun g : Fin K → α ↦ ∏ k : Fin K, w k.1 (g k))
            fun _ ha _ hb h ↦ hinj ha hb h
      _ ≤ ∑ g ∈ Fintype.piFinset B, ∏ k : Fin K, w k.1 (g k) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun g hg ↦ by
            rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
            exact Fintype.mem_piFinset.mpr fun k ↦ Finset.mem_image_of_mem _ hf)
            fun _ _ _ ↦ Finset.prod_nonneg fun k _ ↦ hw_nonneg k.1 _
      _ = ∏ k : Fin K, ∑ a ∈ B k, w k.1 a := (Finset.prod_univ_sum B (fun k a ↦ w k.1 a)).symm
      _ ≤ P K := by
          rw [show P K = ∏ k : Fin K, Z k.1 from (Fin.prod_univ_eq_prod_range _ K).symm]
          exact Finset.prod_le_prod₀ (fun k _ ↦ Finset.sum_nonneg fun a _ ↦ hw_nonneg k.1 a)
            fun k _ ↦ by
              rw [← (hw_sum k.1).tsum_eq]
              exact (hw_sum k.1).summable.sum_le_tsum (B k) fun a _ ↦ hw_nonneg k.1 a
      _ ≤ Z_tot :=
          ge_of_tendsto hZ_prod.tendsto_prod_nat (eventually_atTop.mpr ⟨K, fun _ h ↦ hP_mono h⟩)
  have hs : Summable term := summable_of_sum_le hterm_nn h_upper
  have hrange_le (K : ℕ) : P K ≤ ∑' f : Fam, term f := by
    have hbox (B : Fin K → Finset α) : (∏ k : Fin K, ∑ a ∈ B k, w k.1 a) ≤ ∑' f : Fam, term f := by
      let lift : (Fin K → α) → Fam := fun g ↦ ⟨fun k ↦ if h : k < K then g ⟨k, h⟩ else zero,
        (Finset.range K).finite_toSet.subset fun k hk ↦ by
          by_contra hnot; simp [show ¬(k < K) by simpa using hnot] at hk⟩
      have hlift_inj : Function.Injective lift := fun g₁ g₂ h ↦ funext fun k ↦ by
        simpa [lift, k.isLt] using congrArg (fun f : Fam ↦ f.1 k.1) h
      rw [Finset.prod_univ_sum B (fun k a ↦ w k.1 a),
        show ∑ g ∈ Fintype.piFinset B, ∏ k : Fin K, w k.1 (g k) =
          ∑ f ∈ (Fintype.piFinset B).image lift, term f from by
            rw [Finset.sum_image fun _ _ _ _ h ↦ hlift_inj h]
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            rw [hterm_prod (lift g) K (fun k hk ↦ by simp [lift, show ¬(k < K) by omega]),
              ← Fin.prod_univ_eq_prod_range]
            exact (Finset.prod_congr rfl fun k _ ↦ by simp [lift, k.isLt]).symm]
      exact hs.sum_le_tsum _ fun f _ ↦ hterm_nn f
    have : (Filter.pi fun _ : Fin K ↦ (Filter.atTop : Filter (Finset α))).NeBot :=
      Filter.pi_neBot.mpr fun _ ↦ Filter.atTop_neBot
    dsimp only [P]; rw [← Fin.prod_univ_eq_prod_range]
    exact le_of_tendsto (tendsto_finsetProd Finset.univ fun k _ ↦
      (hw_sum k.1).comp (Filter.tendsto_pi.mp tendsto_id k)) (Eventually.of_forall hbox)
  rw [← le_antisymm (hs.tsum_le_of_sum_le h_upper)
    (le_of_tendsto hZ_prod.tendsto_prod_nat (Eventually.of_forall hrange_le))]
  exact hs.hasSum

private noncomputable def nthPrimeEquiv : ℕ ≃ Nat.Primes where
  toFun k := ⟨Nat.nth Nat.Prime k, Nat.prime_nth_prime k⟩
  invFun p := Nat.count Nat.Prime p.1
  left_inv k := Nat.primeCounting'_nth_eq k
  right_inv p := Subtype.ext (Nat.nth_count p.2)

private lemma finset_prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.mul_rpow (hf a (by simp))
      (Finset.prod_nonneg fun i hi ↦ hf i (by simp [hi])), ih fun i hi ↦ hf i (by simp [hi])]

private lemma prime_rpow_neg_lt_one {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    (Nat.nth Nat.Prime k : ℝ) ^ (-β) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast (Nat.prime_nth_prime k).one_lt) (neg_lt_zero.mpr hβ)

private lemma hasProd_real_zeta_and_im {β : ℝ} (hβ : 1 < β) :
    HasProd (fun k : ℕ ↦ (1 - (Nat.nth Nat.Prime k : ℝ) ^ (-β))⁻¹) (riemannZeta (β : ℂ)).re ∧
      (riemannZeta (β : ℂ)).im = 0 := by
  have hC := riemannZeta_eulerProduct_hasProd (s := (β : ℂ)) (by simpa using hβ)
  let f : Nat.Primes → ℝ := fun p ↦ (1 - (p.1 : ℝ) ^ (-β))⁻¹
  rw [show (fun p : Nat.Primes ↦ (1 - (p : ℂ) ^ (-(β : ℂ)))⁻¹) = fun p ↦ (f p : ℂ) from
    funext fun p ↦ by rw [show (-(β : ℂ) : ℂ) = ((-β : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg p.1), ← Complex.ofReal_one,
      ← Complex.ofReal_sub, ← Complex.ofReal_inv]] at hC
  have hre : HasProd f (riemannZeta (β : ℂ)).re :=
    ((Complex.continuous_re.tendsto _).comp hC).congr'
      (Eventually.of_forall fun _ ↦ by simp [← Complex.ofReal_prod])
  exact ⟨(nthPrimeEquiv.hasProd_iff).mpr hre, tendsto_nhds_unique
    ((Complex.continuous_im.tendsto _).comp hC)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun _ ↦ by simp [← Complex.ofReal_prod]))⟩

private lemma hasProd_primes_rpow_inv {β : ℝ} (hβ : 1 < β) :
    HasProd (fun k : ℕ ↦ 1 / (1 - (Nat.nth Nat.Prime k : ℝ) ^ (-β)) ^ β⁻¹)
      ((riemannZeta (β : ℂ)).re ^ β⁻¹) := by
  obtain ⟨hR, _⟩ := hasProd_real_zeta_and_im hβ
  have hf_ge1 (k : ℕ) : 1 ≤ (1 - (Nat.nth Nat.Prime k : ℝ) ^ (-β))⁻¹ :=
    (one_le_inv₀ (sub_pos.mpr (prime_rpow_neg_lt_one (by linarith) k))).mpr
      (sub_le_self _ (by positivity))
  have hzeta_ge : 1 ≤ (riemannZeta (β : ℂ)).re := ge_of_tendsto hR.tendsto_prod_nat
    (Eventually.of_forall fun M ↦ Finset.one_le_prod₀ (s := Finset.range M) fun k _ ↦ hf_ge1 k)
  refine ((Real.continuousAt_rpow_const _ β⁻¹ (Or.inl (by linarith))).tendsto.comp hR).congr'
    (Eventually.of_forall fun s ↦ ?_)
  change (∏ b ∈ s, (1 - (Nat.nth Nat.Prime b : ℝ) ^ (-β))⁻¹) ^ β⁻¹ = _
  rw [finset_prod_rpow_eq s _ fun k _ ↦ le_trans zero_le_one (hf_ge1 k)]
  exact Finset.prod_congr rfl fun k _ ↦ by
    rw [Real.inv_rpow (sub_pos.mpr (prime_rpow_neg_lt_one (by linarith) k)).le, ← one_div]

private lemma hasProd_one_add_prime_rpow_neg {β : ℝ} (hβ : 1 < β) :
    HasProd (fun k : ℕ ↦ 1 + (Nat.nth Nat.Prime k : ℝ) ^ (-β))
      ((riemannZeta (β : ℂ) / riemannZeta (2 * (β : ℂ))).re) := by
  obtain ⟨h1, _⟩ := hasProd_real_zeta_and_im hβ
  have h2β : 1 < 2 * β := by linarith
  obtain ⟨h2, him2⟩ := hasProd_real_zeta_and_im h2β
  rw [show ((2 * β : ℝ) : ℂ) = 2 * (β : ℂ) by push_cast; rfl] at h2 him2
  have hz2 : riemannZeta (2 * (β : ℂ)) = ((riemannZeta (2 * (β : ℂ))).re : ℂ) :=
    Complex.ext rfl (by simpa using him2)
  have hne2 : (riemannZeta (2 * (β : ℂ))).re ≠ 0 := fun h ↦
    riemannZeta_ne_zero_of_one_lt_re (s := 2 * (β : ℂ)) (by simpa using h2β) (by rw [hz2, h]; simp)
  have hdiv : (riemannZeta (β : ℂ) / riemannZeta (2 * (β : ℂ))).re =
      (riemannZeta (β : ℂ)).re / (riemannZeta (2 * (β : ℂ))).re := by
    nth_rw 1 [hz2]; rw [Complex.div_ofReal_re]
  rw [hdiv, show (fun k : ℕ ↦ 1 + (Nat.nth Nat.Prime k : ℝ) ^ (-β)) = fun k ↦
      (1 - (Nat.nth Nat.Prime k : ℝ) ^ (-β))⁻¹ /
        (1 - (Nat.nth Nat.Prime k : ℝ) ^ (-(2 * β)))⁻¹ from funext fun k ↦ by
    have hlt := prime_rpow_neg_lt_one (by linarith : 0 < β) k
    rw [show (Nat.nth Nat.Prime k : ℝ) ^ (-(2 * β)) = ((Nat.nth Nat.Prime k : ℝ) ^ (-β)) ^ 2 by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; norm_num; ring]
    field_simp [show 1 - (Nat.nth Nat.Prime k : ℝ) ^ (-β) ≠ 0 by linarith]; ring]
  exact h1.div₀ h2 hne2

/-- Euler product identity for $\prod_p (1 + p^{-\beta}) = \zeta(\beta)/\zeta(2\beta)$. -/
theorem tprod_one_add_prime_rpow_neg {β : ℝ} (hβ : 1 < β) :
    (∏' k : ℕ, (1 + (Nat.nth Nat.Prime k : ℝ) ^ (-β))) =
      (riemannZeta (β : ℂ) / riemannZeta (2 * (β : ℂ))).re :=
  (hasProd_one_add_prime_rpow_neg hβ).tprod_eq

private lemma primeMu_neg (k : ℕ) : primeMu k < 0 := by
  rw [primeMu_def]
  exact neg_lt_zero.mpr (Real.log_pos (by exact_mod_cast (Nat.prime_nth_prime k).one_lt))
private lemma exp_mul_primeMu (β : ℝ) (k : ℕ) :
    Real.exp (β * primeMu k) = (Nat.nth Nat.Prime k : ℝ) ^ (-β) := by
  rw [primeMu_def, Real.rpow_def_of_pos (by exact_mod_cast (Nat.prime_nth_prime k).pos)]
  congr 1; ring

private def vecFinSuppEquiv :
    VecConfig ≃ {f : ℕ → FinSuppConfig // {k : ℕ | f k ≠ finSuppZero}.Finite} where
  toFun σ := ⟨fun k ↦ ⟨σ.1 k, finite_slice_fst σ k⟩, (σ.2.image Prod.fst).subset fun k hk ↦ by
    by_contra hnot; apply hk; apply Subtype.ext; funext i
    exact Bool.eq_false_iff.mpr fun ht ↦ hnot ⟨(k, i), ht, rfl⟩⟩
  invFun f := ⟨fun k ↦ (f.1 k).1, (f.2.toFinset.biUnion fun k ↦
    (f.1 k).2.toFinset.image (fun i ↦ (k, i))).finite_toSet.subset fun p hp ↦ by
      simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image,
        Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨p.1, fun h ↦ Bool.false_ne_true
        (((congrArg (fun τ : FinSuppConfig ↦ τ.1 p.2) h).trans rfl).symm.trans hp), p.2, hp, rfl⟩⟩
  left_inv _ := rfl
  right_inv _ := by apply Subtype.ext; funext k; rfl

private def vecDirichletFinSuppEquiv :
    VecDirichletConfig ≃ {f : ℕ → DirichletConfig // {k : ℕ | f k ≠ dirichletZero}.Finite} where
  toFun σ := ⟨fun k ↦ ⟨(vecFinSuppEquiv σ.1).1 k, σ.2 k⟩,
    (vecFinSuppEquiv σ.1).2.subset fun _ hk h ↦ hk (Subtype.ext h)⟩
  invFun f := ⟨vecFinSuppEquiv.symm ⟨fun k ↦ (f.1 k).1,
    f.2.subset fun _ hk h ↦ hk (congrArg Subtype.val h)⟩, fun k ↦ (f.1 k).2⟩
  left_inv _ := rfl
  right_inv _ := by apply Subtype.ext; funext k; rfl

/-- **Theorem 3** (`main.tex`, Theorem `\ref{thm:main}` / `\ref{eq:prime_prod}`, repaired with
$\sigma_k(0) = \mathrm{false}$): $\sum_{\vec{\sigma}} e^{-\beta H(\vec{\sigma})} =
\zeta(\beta)^{1/\beta}$ for $1 < \beta$. -/
theorem hasSum_vecPartition_dirichlet {β : ℝ} (hβ : 1 < β) :
    HasSum (fun σ : VecDirichletConfig ↦ Real.exp (-β * vecHamiltonian β primeMu σ.1))
      ((riemannZeta (β : ℂ)).re ^ β⁻¹) := by
  let w : ℕ → DirichletConfig → ℝ := fun k τ ↦
    Real.exp (-β * scalarHamiltonian β (primeMu k) τ.1.1)
  let Z : ℕ → ℝ := fun k ↦ 1 / (1 - (Nat.nth Nat.Prime k : ℝ) ^ (-β)) ^ β⁻¹
  have hfam := hasSum_finprod_finSuppFam dirichletZero w Z ((riemannZeta (β : ℂ)).re ^ β⁻¹)
    (fun _ _ ↦ (Real.exp_pos _).le) (fun k ↦ by simp [w, dirichletZero, finSuppZero])
    (fun k ↦ by simpa [w, Z, exp_mul_primeMu] using
      hasSum_scalarPartition_dirichlet (by linarith) (primeMu_neg k))
    (hasProd_primes_rpow_inv hβ)
  rw [show (fun σ : VecDirichletConfig ↦ Real.exp (-β * vecHamiltonian β primeMu σ.1)) =
    (fun f ↦ ∏ᶠ k : ℕ, w k (f.1 k)) ∘ vecDirichletFinSuppEquiv from
      funext fun σ ↦ exp_neg_mul_vecHamiltonian _ _ _]
  exact (vecDirichletFinSuppEquiv.hasSum_iff).mpr hfam

/-- Partition function of the literal unconstrained finite-support vectorial lattice model
(`main.tex:575, 591-594`). -/
theorem hasSum_vecPartition_free {β : ℝ} (hβ : 1 < β) :
    HasSum (fun σ : VecConfig ↦ Real.exp (-β * vecHamiltonian β primeMu σ))
      ((riemannZeta (β : ℂ) / riemannZeta (2 * (β : ℂ))).re * (riemannZeta (β : ℂ)).re ^ β⁻¹) := by
  let w : ℕ → FinSuppConfig → ℝ := fun k τ ↦ Real.exp (-β * scalarHamiltonian β (primeMu k) τ.1)
  let Z : ℕ → ℝ := fun k ↦
    (1 + (Nat.nth Nat.Prime k : ℝ) ^ (-β)) * (1 / (1 - (Nat.nth Nat.Prime k : ℝ) ^ (-β)) ^ β⁻¹)
  have hfam := hasSum_finprod_finSuppFam finSuppZero w Z
    ((riemannZeta (β : ℂ) / riemannZeta (2 * (β : ℂ))).re * (riemannZeta (β : ℂ)).re ^ β⁻¹)
    (fun _ _ ↦ (Real.exp_pos _).le) (fun k ↦ by simp [w, finSuppZero])
    (fun k ↦ by simpa [w, Z, exp_mul_primeMu, div_eq_mul_inv, mul_one] using
      hasSum_scalarPartition_free (μ := primeMu k) (by linarith) (primeMu_neg k))
    ((hasProd_one_add_prime_rpow_neg hβ).mul (hasProd_primes_rpow_inv hβ))
  rw [show (fun σ : VecConfig ↦ Real.exp (-β * vecHamiltonian β primeMu σ)) =
    (fun f ↦ ∏ᶠ k : ℕ, w k (f.1 k)) ∘ vecFinSuppEquiv from
      funext fun σ ↦ exp_neg_mul_vecHamiltonian _ _ _]
  exact (vecFinSuppEquiv.hasSum_iff).mpr hfam

private lemma one_le_zeta_re_rpow {β : ℝ} (hβ : 1 < β) :
    1 ≤ (riemannZeta (β : ℂ)).re ^ β⁻¹ := by
  refine ge_of_tendsto (hasProd_primes_rpow_inv hβ).tendsto_prod_nat
    (Eventually.of_forall fun M ↦ Finset.one_le_prod₀ (s := Finset.range M) fun k _ ↦ ?_)
  have hpos : 0 < 1 - (Nat.nth Nat.Prime k : ℝ) ^ (-β) :=
    sub_pos.mpr (prime_rpow_neg_lt_one (by linarith) k)
  exact (one_le_div (Real.rpow_pos_of_pos hpos _)).mpr
    (Real.rpow_le_one hpos.le (sub_le_self _ (by positivity)) (by positivity))

/-- Without $\sigma_k(0) = 0$, the literal vectorial partition sum differs from
$\zeta(\beta)^{1/\beta}$ for every $1 < \beta$ (`main.tex:575, 591-594`). -/
theorem vecPartition_free_ne_zeta_pow {β : ℝ} (hβ : 1 < β) :
    (∑' σ : VecConfig, Real.exp (-β * vecHamiltonian β primeMu σ)) ≠
      (riemannZeta (β : ℂ)).re ^ β⁻¹ := by
  rw [(hasSum_vecPartition_free hβ).tsum_eq]
  have hge1 (k : ℕ) : 1 ≤ 1 + (Nat.nth Nat.Prime k : ℝ) ^ (-β) :=
    le_add_of_nonneg_right (by positivity)
  have hmono : Monotone (fun M : ℕ ↦ ∏ k ∈ Finset.range M,
      (1 + (Nat.nth Nat.Prime k : ℝ) ^ (-β))) := monotone_nat_of_le_succ fun n ↦ by
    rw [Finset.prod_range_succ]
    exact le_mul_of_one_le_right (Finset.prod_nonneg fun k _ ↦ by linarith [hge1 k]) (hge1 n)
  have hle : 1 + (2 : ℝ) ^ (-β) ≤ (riemannZeta (β : ℂ) / riemannZeta (2 * (β : ℂ))).re := by
    simpa [Finset.prod_range_one] using ge_of_tendsto
      (hasProd_one_add_prime_rpow_neg hβ).tendsto_prod_nat
      (eventually_atTop.mpr ⟨1, fun _ hM ↦ hmono hM⟩)
  have h2pos : 0 < (2 : ℝ) ^ (-β) := by positivity
  have hfac_gt : 1 < (riemannZeta (β : ℂ) / riemannZeta (2 * (β : ℂ))).re := by linarith
  nlinarith [one_le_zeta_re_rpow hβ]

/-! ### 5. Random integer-valued functions (§3.3, Remark) -/

/-- Prime-exponent encoding $f_{\vec{\sigma}}(i) = \prod_k p_k^{\sigma_k(i)}$
(`main.tex:756-762`). -/
@[expose] noncomputable def configToNatFun (σ : VecConfig) (i : ℕ) : ℕ :=
  ∏ᶠ k : ℕ, (Nat.nth Nat.Prime k) ^ (if σ.1 k i then 1 else 0)
/-- Unfolding of `configToNatFun`. -/
theorem configToNatFun_def (σ : VecConfig) (i : ℕ) :
    configToNatFun σ i = ∏ᶠ k : ℕ, (Nat.nth Nat.Prime k) ^ (if σ.1 k i then 1 else 0) := rfl

private lemma configToNatFun_eq_prod (σ : VecConfig) (i : ℕ) :
    configToNatFun σ i = ∏ k ∈ (finite_slice_snd σ i).toFinset, Nat.nth Nat.Prime k := by
  have hsupp : Function.mulSupport (fun k ↦ (Nat.nth Nat.Prime k) ^ (if σ.1 k i then 1 else 0)) ⊆
      (finite_slice_snd σ i).toFinset := fun k hk ↦ by
    simp only [Function.mem_mulSupport, ne_eq] at hk
    rw [Finset.mem_coe, Set.Finite.mem_toFinset (finite_slice_snd σ i)]
    by_contra hf; simp [Bool.eq_false_iff.mpr hf] at hk
  rw [configToNatFun_def, finprod_eq_prod_of_mulSupport_subset _ hsupp]
  exact Finset.prod_congr rfl fun k hk ↦ by
    simp [show σ.1 k i = true by simpa [Set.Finite.mem_toFinset] using hk]

private lemma prime_dvd_finset_prod_iff {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {p : ℕ} (hp : p.Prime) : p ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, hp.dvd_mul, ih]; simp [Finset.mem_insert]

/-- Every value $f_{\vec{\sigma}}(i)$ is strictly positive. -/
theorem configToNatFun_pos (σ : VecConfig) (i : ℕ) : 0 < configToNatFun σ i := by
  rw [configToNatFun_eq_prod]; exact Finset.prod_pos fun k _ ↦ (Nat.prime_nth_prime k).pos

/-- Every value $f_{\vec{\sigma}}(i)$ is squarefree. -/
theorem squarefree_configToNatFun (σ : VecConfig) (i : ℕ) : Squarefree (configToNatFun σ i) := by
  rw [configToNatFun_eq_prod, Nat.squarefree_iff_prime_squarefree]; intro q hq hdvd
  obtain ⟨k₀, hk₀, hqk⟩ :=
    (prime_dvd_finset_prod_iff _ _ hq).mp (dvd_trans (dvd_mul_right q q) hdvd)
  have hqeq := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_nth_prime k₀)).mp hqk
  rw [← Finset.mul_prod_erase _ _ hk₀, ← hqeq] at hdvd
  obtain ⟨k₁, hk₁, hqk₁⟩ :=
    (prime_dvd_finset_prod_iff _ _ hq).mp ((Nat.mul_dvd_mul_iff_left hq.pos).mp hdvd)
  exact (Finset.mem_erase.mp hk₁).1 (Nat.nth_injective Nat.infinite_setOfPred_prime
    (hqeq.symm.trans ((Nat.prime_dvd_prime_iff_eq hq (Nat.prime_nth_prime k₁)).mp hqk₁))).symm

/-- Each induced function $f_{\vec{\sigma}}$ equals $1$ outside a finite set of sites. -/
theorem finite_ne_one_configToNatFun (σ : VecConfig) : {i : ℕ | configToNatFun σ i ≠ 1}.Finite := by
  refine (σ.2.image Prod.snd).subset fun i hi ↦ ?_
  simp only [Set.mem_ofPred_eq, ne_eq, configToNatFun_eq_prod] at hi; by_contra hnot
  have hS : (finite_slice_snd σ i).toFinset = ∅ := by
    ext k; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.notMem_empty, iff_false]
    exact fun ht ↦ hnot ⟨(k, i), ht, rfl⟩
  simp [hS] at hi

/-- The encoding $\vec{\sigma} \mapsto f_{\vec{\sigma}}$ is injective on `VecConfig`. -/
theorem configToNatFun_injective : Function.Injective configToNatFun := by
  intro σ₁ σ₂ h; apply Subtype.ext; funext k i
  have hp : (Nat.nth Nat.Prime k).Prime := Nat.prime_nth_prime k
  have hdvd (σ : VecConfig) : Nat.nth Nat.Prime k ∣ configToNatFun σ i ↔ σ.1 k i = true := by
    rw [configToNatFun_eq_prod, prime_dvd_finset_prod_iff _ _ hp]
    exact ⟨fun ⟨k', hk', hd⟩ ↦ by
      have := Nat.nth_injective Nat.infinite_setOfPred_prime
        ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_nth_prime k')).mp hd)
      subst this; simpa [Set.Finite.mem_toFinset] using hk',
      fun ht ↦ ⟨k, by simpa [Set.Finite.mem_toFinset] using ht, dvd_rfl⟩⟩
  have hiff : σ₁.1 k i = true ↔ σ₂.1 k i = true := by rw [← hdvd σ₁, ← hdvd σ₂, congrFun h i]
  cases h1 : σ₁.1 k i <;> cases h2 : σ₂.1 k i <;> simp_all

@[simp] theorem configToNatFun_dirichlet_zero (σ : VecDirichletConfig) :
    configToNatFun σ.1 0 = 1 := by
  rw [configToNatFun_eq_prod, show (finite_slice_snd σ.1 0).toFinset = ∅ from by
    ext k; simp [Set.Finite.mem_toFinset, σ.2 k], Finset.prod_empty]

/-- Normalized Gibbs probability measure on `VecDirichletConfig` for $1 < \beta$. -/
@[expose] noncomputable def vecDirichletGibbsMeasure (β : ℝ) : Measure VecDirichletConfig :=
  Measure.sum (fun σ : VecDirichletConfig ↦ ENNReal.ofReal (Real.exp
    (-β * vecHamiltonian β primeMu σ.1) / (riemannZeta (β : ℂ)).re ^ β⁻¹) • Measure.dirac σ)
/-- Unfolding of `vecDirichletGibbsMeasure`. -/
theorem vecDirichletGibbsMeasure_def (β : ℝ) : vecDirichletGibbsMeasure β =
    Measure.sum (fun σ : VecDirichletConfig ↦ ENNReal.ofReal (Real.exp
      (-β * vecHamiltonian β primeMu σ.1) / (riemannZeta (β : ℂ)).re ^ β⁻¹) • Measure.dirac σ) :=
  rfl

/-- `vecDirichletGibbsMeasure β` is a probability measure for every $1 < \beta$. -/
theorem isProbabilityMeasure_vecDirichletGibbsMeasure {β : ℝ} (hβ : 1 < β) :
    IsProbabilityMeasure (vecDirichletGibbsMeasure β) := by
  refine ⟨?_⟩; rw [vecDirichletGibbsMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  have hz : 0 < (riemannZeta (β : ℂ)).re ^ β⁻¹ := by linarith [one_le_zeta_re_rpow hβ]
  have hnorm : HasSum (fun σ : VecDirichletConfig ↦
      Real.exp (-β * vecHamiltonian β primeMu σ.1) / (riemannZeta (β : ℂ)).re ^ β⁻¹) 1 := by
    simpa [div_self hz.ne'] using
      (hasSum_vecPartition_dirichlet hβ).div_const ((riemannZeta (β : ℂ)).re ^ β⁻¹)
  have htsum : (∑' σ : VecDirichletConfig, ENNReal.ofReal
      (Real.exp (-β * vecHamiltonian β primeMu σ.1) / (riemannZeta (β : ℂ)).re ^ β⁻¹)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ div_nonneg (Real.exp_pos _).le hz.le)
      hnorm.summable, hnorm.tsum_eq, ENNReal.ofReal_one]
  simpa [Measure.dirac_apply' _ MeasurableSet.univ, mul_one] using htsum

/-- Pushforward Gibbs probability measure on $\mathbb{Z}^+ \to \mathbb{N}$ (`main.tex:756-762`). -/
@[expose] noncomputable def vecGibbsMeasure (β : ℝ) : Measure (ℕ → ℕ) :=
  (vecDirichletGibbsMeasure β).map (fun σ : VecDirichletConfig ↦ configToNatFun σ.1)
/-- Unfolding of `vecGibbsMeasure`. -/
theorem vecGibbsMeasure_def (β : ℝ) : vecGibbsMeasure β =
    (vecDirichletGibbsMeasure β).map (fun σ : VecDirichletConfig ↦ configToNatFun σ.1) := rfl

/-- `vecGibbsMeasure β` is a probability measure on `ℕ → ℕ` for every $1 < \beta$. -/
theorem isProbabilityMeasure_vecGibbsMeasure {β : ℝ} (hβ : 1 < β) :
    IsProbabilityMeasure (vecGibbsMeasure β) := by
  have := isProbabilityMeasure_vecDirichletGibbsMeasure hβ
  have hm : Measurable (fun σ : VecDirichletConfig ↦ configToNatFun σ.1) := fun _ _ ↦ trivial
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr this

/-- Singleton probability mass of `vecGibbsMeasure β` at $f_{\vec{\sigma}}$. -/
theorem vecGibbsMeasure_singleton {β : ℝ} (σ : VecDirichletConfig) :
    vecGibbsMeasure β {configToNatFun σ.1} = ENNReal.ofReal
      (Real.exp (-β * vecHamiltonian β primeMu σ.1) / (riemannZeta (β : ℂ)).re ^ β⁻¹) := by
  have hm : Measurable (fun τ : VecDirichletConfig ↦ configToNatFun τ.1) := fun _ _ ↦ trivial
  have hpre : (fun τ : VecDirichletConfig ↦ configToNatFun τ.1) ⁻¹' {configToNatFun σ.1} =
      {σ} := by
    ext τ; simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun h ↦ Subtype.ext (configToNatFun_injective h), fun h ↦ by subst h; rfl⟩
  rw [vecGibbsMeasure_def, Measure.map_apply hm (measurableSet_singleton _), hpre,
    vecDirichletGibbsMeasure_def, Measure.sum_apply _ (measurableSet_singleton σ)]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton σ)]
  rw [tsum_eq_single σ] <;> simp_all

end Papers.arxiv_2108_07770
