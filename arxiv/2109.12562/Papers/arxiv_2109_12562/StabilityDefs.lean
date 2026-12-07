module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyang Pang, Kang Huang, Daniel E.
   Quevedo, Branka Vucetic, Yonghui Li, Wanchun Liu, "Deep Reinforcement Learning for Wireless
   Scheduling in Distributed Networked Control", arXiv:2109.12562 (v5),
   https://arxiv.org/abs/2109.12562. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Papers.arxiv_2109_12562.PlantDefs

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Spectral Radius, Stabilizability Index, and Lyapunov Trace Bounds

Formalizes the Section III stabilizability setup and Lyapunov covariance iteration with
exponential trace growth bounds for `arXiv:2109.12562v5`:

1. **Matrix and plant spectral radius**: `matSpectralRadius`, `plantSpectralRadius`, finiteness,
   nonnegativity, scaling, and equivalence with Schur stability.
2. **Unstable plant partitions and stabilizability index $\kappa$**: `unstablePlants`,
   `IsUnstablePartition`, `unstablePartitions`, `blockRhoMax`, `blockXiBarMax`, `partitionKappa`,
   `stabilityIndex`, attainment, and `stabilityIndex_lt_one_iff`.
3. **Lyapunov covariance iteration and trace bounds**: `lyapIter`, `lyapIter_add`,
   `posSemidef_lyapIter`, `lyapIter_eq_sum`, Loewner monotonicity
   (`posSemidef_lyapIter_sub_lyapIter`), `trace_lyapIter_lt_of_ge_one`, and open-loop boundedness
   (`trace_lyapIter_bdd_of_isSchurStable`).

All results are proved under standard Lean axioms.

## Source correspondence

- `Manuscript.tex` (`arXiv:2109.12562v5`):
  - Section III (Eq. (13), lines 383–406): `unstablePlants`, `IsUnstablePartition`,
    `blockRhoMax`, `blockXiBarMax`, `partitionKappa`, `stabilityIndex`,
    `stabilityIndex_lt_one_iff`.
  - Self-contained Lyapunov covariance iteration supporting Theorem 1(a) (detailed proof deferred
    to [28] in `Manuscript.tex:414`): `lyapIter`, `trace_lyapIter_lt_of_ge_one`,
    `trace_lyapIter_bdd_of_isSchurStable`.
-/

public section

open Filter Matrix
open scoped BigOperators MatrixOrder Topology

namespace Papers.arxiv_2109_12562

/-! ### Matrix and plant spectral radius -/

/-- Spectral radius $\rho(\mathbf{A})$ of a real square matrix `A`, extracted as a real number
from the complex spectrum of `A.map Complex.ofRealHom`. -/
noncomputable def matSpectralRadius {n : Type*} [Fintype n] (A : Matrix n n ℝ) : ℝ :=
  (spectralRadius ℂ (A.map Complex.ofRealHom)).toReal

/-- Definitional unfolding of `matSpectralRadius`. -/
lemma matSpectralRadius_def {n : Type*} [Fintype n] :
    (matSpectralRadius (n := n)) =
      fun A ↦ (spectralRadius ℂ (A.map Complex.ofRealHom)).toReal := by
  unfold matSpectralRadius; rfl

/-- Evaluation formula for `matSpectralRadius`. -/
@[simp, grind =]
lemma matSpectralRadius_apply {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    matSpectralRadius A = (spectralRadius ℂ (A.map Complex.ofRealHom)).toReal := by
  unfold matSpectralRadius; rfl

/-- The complex spectral radius of any real finite matrix is finite. -/
theorem spectralRadius_lt_top {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    spectralRadius ℂ (A.map Complex.ofRealHom) < ⊤ := by
  classical
  open scoped Matrix.Norms.Frobenius in
  rw [spectrum.spectralRadius_eq_gelfandRadius]
  exact ENNReal.ofReal_lt_top

/-- The matrix spectral radius is nonnegative. -/
theorem matSpectralRadius_nonneg {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    0 ≤ matSpectralRadius A := by
  rw [matSpectralRadius_apply]; exact ENNReal.toReal_nonneg

/-- Homogeneous scaling of `matSpectralRadius` by a real scalar. -/
theorem matSpectralRadius_smul {n : Type*} [Fintype n] (c : ℝ) (A : Matrix n n ℝ) :
    matSpectralRadius (c • A) = |c| * matSpectralRadius A := by
  classical
  open scoped Matrix.Norms.Frobenius in
  have hmap : (c • A).map Complex.ofRealHom = (c : ℂ) • A.map Complex.ofRealHom := by
    ext i j; simp
  rw [matSpectralRadius_apply, matSpectralRadius_apply, hmap,
    spectrum.spectralRadius_eq_gelfandRadius, spectrum.spectralRadius_eq_gelfandRadius,
    ENNReal.toReal_ofReal (gelfandRadius_nonneg _),
    ENNReal.toReal_ofReal (gelfandRadius_nonneg _),
    gelfandRadius_smul, Complex.norm_real, Real.norm_eq_abs]

/-- Scaling `matSpectralRadius` by a nonnegative real scalar. -/
theorem matSpectralRadius_smul_nonneg {n : Type*} [Fintype n]
    {c : ℝ} {A : Matrix n n ℝ} (hc : 0 ≤ c) :
    matSpectralRadius (c • A) = c * matSpectralRadius A := by
  rw [matSpectralRadius_smul, abs_of_nonneg hc]

/-- Transposition preserves `matSpectralRadius`. -/
theorem matSpectralRadius_transpose {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    matSpectralRadius Aᵀ = matSpectralRadius A := by
  rw [matSpectralRadius_apply, matSpectralRadius_apply]
  have htr : Aᵀ.map Complex.ofRealHom = (A.map Complex.ofRealHom)ᵀ := rfl
  rw [htr, Matrix.spectralRadius_transpose]

/-- For a nonempty index type, `matSpectralRadius A < 1` if and only if `A` is Schur stable. -/
theorem matSpectralRadius_lt_one_iff_isSchurStable {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (A : Matrix n n ℝ) :
    matSpectralRadius A < 1 ↔ A.IsSchurStable := by
  rw [matSpectralRadius_apply, Matrix.isSchurStable_iff_spectralRadius_lt_one]
  have hne : spectralRadius ℂ (A.map Complex.ofRealHom) ≠ ⊤ := (spectralRadius_lt_top A).ne
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← ENNReal.ofReal_toReal hne]; exact ENNReal.ofReal_lt_one.mpr h
  · rw [← ENNReal.ofReal_toReal hne] at h; exact ENNReal.ofReal_lt_one.mp h

/-- Spectral radius $\rho(\mathbf{A}_i)$ of a linear control plant `P`. -/
noncomputable def plantSpectralRadius (P : LinearPlant) : ℝ := matSpectralRadius P.A

/-- Definitional unfolding of `plantSpectralRadius`. -/
lemma plantSpectralRadius_def : plantSpectralRadius = fun P ↦ matSpectralRadius P.A := by
  unfold plantSpectralRadius; rfl

/-- Evaluation formula for `plantSpectralRadius`. -/
@[simp, grind =]
lemma plantSpectralRadius_apply (P : LinearPlant) :
    plantSpectralRadius P = matSpectralRadius P.A := by unfold plantSpectralRadius; rfl

/-- The spectral radius of any `LinearPlant` is nonnegative. -/
theorem plantSpectralRadius_nonneg (P : LinearPlant) : 0 ≤ plantSpectralRadius P := by
  rw [plantSpectralRadius_apply]; exact matSpectralRadius_nonneg P.A

/-- A `LinearPlant` has spectral radius strictly below `1` iff its state matrix is
Schur stable. -/
theorem plantSpectralRadius_lt_one_iff_isSchurStable (P : LinearPlant) :
    plantSpectralRadius P < 1 ↔ P.A.IsSchurStable := by
  have : Nonempty (Fin P.n) := Fin.pos_iff_nonempty.mp P.hn
  rw [plantSpectralRadius_apply]
  exact matSpectralRadius_lt_one_iff_isSchurStable P.A

/-! ### Unstable plant partitions and stabilizability index -/

section Partitions

/-- The set $\bar{\mathcal{F}} = \{i : \rho(\mathbf{A}_i) \ge 1\}$ of open-loop unstable
plants in a `WncsNetwork`. -/
noncomputable def unstablePlants (net : WncsNetwork) : Finset (Fin net.N) :=
  let _ := Classical.decPred fun i : Fin net.N ↦ 1 ≤ plantSpectralRadius (net.plants i)
  Finset.univ.filter fun i ↦ 1 ≤ plantSpectralRadius (net.plants i)

/-- Definitional unfolding of `unstablePlants`. -/
lemma unstablePlants_def : unstablePlants = fun net ↦
    let _ := Classical.decPred fun i : Fin net.N ↦ 1 ≤ plantSpectralRadius (net.plants i)
    Finset.univ.filter fun i ↦ 1 ≤ plantSpectralRadius (net.plants i) := by
  unfold unstablePlants; rfl

/-- Evaluation formula for `unstablePlants`. -/
@[simp, grind =]
lemma unstablePlants_apply (net : WncsNetwork) : unstablePlants net =
    let _ := Classical.decPred fun i : Fin net.N ↦ 1 ≤ plantSpectralRadius (net.plants i)
    Finset.univ.filter fun i ↦ 1 ≤ plantSpectralRadius (net.plants i) := by
  unfold unstablePlants; rfl

/-- Membership characterization for `unstablePlants`. -/
@[grind =]
lemma mem_unstablePlants (net : WncsNetwork) (i : Fin net.N) :
    i ∈ unstablePlants net ↔ 1 ≤ plantSpectralRadius (net.plants i) := by
  let _ := Classical.decPred fun j : Fin net.N ↦ 1 ≤ plantSpectralRadius (net.plants j)
  rw [unstablePlants_apply, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ i, h⟩⟩

/-- Predicate stating that `F : Fin net.M → Finset (Fin net.N)` partitions `unstablePlants net`
into $M$ pairwise disjoint frequency blocks. -/
def IsUnstablePartition (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N)) : Prop :=
  (∀ m₁ m₂, m₁ ≠ m₂ → Disjoint (F m₁) (F m₂)) ∧
    Finset.univ.biUnion F = unstablePlants net

/-- Definitional unfolding of `IsUnstablePartition`. -/
lemma isUnstablePartition_def (net : WncsNetwork) :
    IsUnstablePartition net = fun F ↦
      (∀ m₁ m₂, m₁ ≠ m₂ → Disjoint (F m₁) (F m₂)) ∧
        Finset.univ.biUnion F = unstablePlants net := by rfl

/-- Equivalence characterization for `IsUnstablePartition`. -/
@[simp, grind =]
lemma isUnstablePartition_iff (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N)) :
    IsUnstablePartition net F ↔
      (∀ m₁ m₂, m₁ ≠ m₂ → Disjoint (F m₁) (F m₂)) ∧
        Finset.univ.biUnion F = unstablePlants net := by rw [isUnstablePartition_def net]

/-- Every `WncsNetwork` admits at least one partition of its unstable plants across
frequencies. -/
theorem exists_isUnstablePartition (net : WncsNetwork) : ∃ F, IsUnstablePartition net F := by
  let m₀ : Fin net.M := ⟨0, net.hM⟩
  refine ⟨fun m ↦ if m = m₀ then unstablePlants net else ∅, ?_⟩
  rw [isUnstablePartition_iff]
  refine ⟨fun m₁ m₂ hne ↦ ?_, ?_⟩
  · by_cases h₁ : m₁ = m₀
    · have h₂ : m₂ ≠ m₀ := fun h ↦ hne (h₁.trans h.symm)
      simp [h₁, h₂]
    · simp [h₁]
  · ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨?_, fun hi ↦ ⟨m₀, by simpa using hi⟩⟩
    rintro ⟨m, hm⟩
    by_cases h : m = m₀ <;> simp_all

/-- Finite set of all partitions of `unstablePlants net` across the $M$ frequency channels. -/
noncomputable def unstablePartitions (net : WncsNetwork) :
    Finset (Fin net.M → Finset (Fin net.N)) :=
  let _ := Classical.decPred (IsUnstablePartition net)
  Finset.univ.filter (IsUnstablePartition net)

/-- Definitional unfolding of `unstablePartitions`. -/
lemma unstablePartitions_def : unstablePartitions = fun net ↦
    let _ := Classical.decPred (IsUnstablePartition net)
    Finset.univ.filter (IsUnstablePartition net) := by
  unfold unstablePartitions; rfl

/-- Evaluation formula for `unstablePartitions`. -/
@[simp, grind =]
lemma unstablePartitions_apply (net : WncsNetwork) : unstablePartitions net =
    let _ := Classical.decPred (IsUnstablePartition net)
    Finset.univ.filter (IsUnstablePartition net) := by
  unfold unstablePartitions; rfl

/-- Membership characterization for `unstablePartitions`. -/
@[grind =]
lemma mem_unstablePartitions (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N)) :
    F ∈ unstablePartitions net ↔ IsUnstablePartition net F := by
  let _ := Classical.decPred (IsUnstablePartition net)
  rw [unstablePartitions_apply, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ F, h⟩⟩

/-- The finset `unstablePartitions net` is always nonempty. -/
theorem unstablePartitions_nonempty (net : WncsNetwork) : (unstablePartitions net).Nonempty := by
  obtain ⟨F, hF⟩ := exists_isUnstablePartition net
  exact ⟨F, (mem_unstablePartitions net F).mpr hF⟩

end Partitions

/-- Maximum squared spectral radius $\rho^{\max}_m = \max_{i \in S} \rho^2(\mathbf{A}_i)$ over
a plant block `S` (or `0` when `S` is empty). -/
noncomputable def blockRhoMax (net : WncsNetwork) (S : Finset (Fin net.N)) : ℝ :=
  if hS : S.Nonempty then S.sup' hS fun i ↦ plantSpectralRadius (net.plants i) ^ 2 else 0

/-- Definitional unfolding of `blockRhoMax`. -/
lemma blockRhoMax_def (net : WncsNetwork) : blockRhoMax net = fun S ↦
    if hS : S.Nonempty then S.sup' hS fun i ↦ plantSpectralRadius (net.plants i) ^ 2
    else 0 := by unfold blockRhoMax; rfl

/-- Evaluation formula for `blockRhoMax`. -/
@[simp, grind =]
lemma blockRhoMax_apply (net : WncsNetwork) (S : Finset (Fin net.N)) : blockRhoMax net S =
    if hS : S.Nonempty then S.sup' hS fun i ↦ plantSpectralRadius (net.plants i) ^ 2
    else 0 := by unfold blockRhoMax; rfl

/-- `blockRhoMax net S` is nonnegative. -/
theorem blockRhoMax_nonneg (net : WncsNetwork) (S : Finset (Fin net.N)) :
    0 ≤ blockRhoMax net S := by
  rw [blockRhoMax_apply]
  split_ifs with hS
  · obtain ⟨i, hi⟩ := hS
    exact le_trans (sq_nonneg _)
      (Finset.le_sup' (fun j ↦ plantSpectralRadius (net.plants j) ^ 2) hi)
  · exact le_rfl

/-- Every plant `i ∈ S` satisfies $\rho^2(\mathbf{A}_i) \le \rho^{\max}(S)$. -/
theorem le_blockRhoMax {net : WncsNetwork} {S : Finset (Fin net.N)} {i : Fin net.N}
    (hi : i ∈ S) : plantSpectralRadius (net.plants i) ^ 2 ≤ blockRhoMax net S := by
  have hS : S.Nonempty := ⟨i, hi⟩
  rw [blockRhoMax_apply, dite_eq_left hS]
  exact Finset.le_sup' (fun j ↦ plantSpectralRadius (net.plants j) ^ 2) hi

/-- Strict upper bound characterization for `blockRhoMax` on a nonempty block. -/
theorem blockRhoMax_lt_iff {net : WncsNetwork} {S : Finset (Fin net.N)} (hS : S.Nonempty)
    {c : ℝ} : blockRhoMax net S < c ↔ ∀ i ∈ S, plantSpectralRadius (net.plants i) ^ 2 < c := by
  rw [blockRhoMax_apply, dite_eq_left hS, Finset.sup'_lt_iff]

/-- Worst-case channel failure probability
$\bar{\xi}^{\max}_m = \max_{i \in S} \max(\bar{\xi}^s_{m,i}, \bar{\xi}^c_{m,i})$ on frequency
`m` over a plant block `S` (or `0` when `S` is empty). -/
noncomputable def blockXiBarMax (net : WncsNetwork) (m : Fin net.M)
    (S : Finset (Fin net.N)) : ℝ :=
  if hS : S.Nonempty then S.sup' hS fun i ↦ max (net.xiSBar m i) (net.xiCBar m i) else 0

/-- Definitional unfolding of `blockXiBarMax`. -/
lemma blockXiBarMax_def (net : WncsNetwork) (m : Fin net.M) :
    blockXiBarMax net m = fun S ↦
      if hS : S.Nonempty then S.sup' hS fun i ↦ max (net.xiSBar m i) (net.xiCBar m i)
      else 0 := by unfold blockXiBarMax; rfl

/-- Evaluation formula for `blockXiBarMax`. -/
@[simp, grind =]
lemma blockXiBarMax_apply (net : WncsNetwork) (m : Fin net.M) (S : Finset (Fin net.N)) :
    blockXiBarMax net m S =
      if hS : S.Nonempty then S.sup' hS fun i ↦ max (net.xiSBar m i) (net.xiCBar m i)
      else 0 := by unfold blockXiBarMax; rfl

/-- `blockXiBarMax net m S` is nonnegative. -/
theorem blockXiBarMax_nonneg (net : WncsNetwork) (m : Fin net.M) (S : Finset (Fin net.N)) :
    0 ≤ blockXiBarMax net m S := by
  rw [blockXiBarMax_apply]
  split_ifs with hS
  · obtain ⟨i, hi⟩ := hS
    exact le_trans (le_max_of_le_left (net.xiSBar_mem_Icc m i).1)
      (Finset.le_sup' (fun j ↦ max (net.xiSBar m j) (net.xiCBar m j)) hi)
  · exact le_rfl

/-- Every plant `i ∈ S` satisfies $\bar{\xi}^s_{m,i} \le \bar{\xi}^{\max}_m(S)$. -/
theorem le_blockXiBarMax_left {net : WncsNetwork} {m : Fin net.M} {S : Finset (Fin net.N)}
    {i : Fin net.N} (hi : i ∈ S) : net.xiSBar m i ≤ blockXiBarMax net m S := by
  have hS : S.Nonempty := ⟨i, hi⟩
  rw [blockXiBarMax_apply, dite_eq_left hS]
  exact le_trans (le_max_left _ _)
    (Finset.le_sup' (fun j ↦ max (net.xiSBar m j) (net.xiCBar m j)) hi)

/-- Every plant `i ∈ S` satisfies $\bar{\xi}^c_{m,i} \le \bar{\xi}^{\max}_m(S)$. -/
theorem le_blockXiBarMax_right {net : WncsNetwork} {m : Fin net.M} {S : Finset (Fin net.N)}
    {i : Fin net.N} (hi : i ∈ S) : net.xiCBar m i ≤ blockXiBarMax net m S := by
  have hS : S.Nonempty := ⟨i, hi⟩
  rw [blockXiBarMax_apply, dite_eq_left hS]
  exact le_trans (le_max_right _ _)
    (Finset.le_sup' (fun j ↦ max (net.xiSBar m j) (net.xiCBar m j)) hi)

/-- Strict upper bound characterization for `blockXiBarMax` on a nonempty block. -/
theorem blockXiBarMax_lt_iff {net : WncsNetwork} {m : Fin net.M} {S : Finset (Fin net.N)}
    (hS : S.Nonempty) {c : ℝ} :
    blockXiBarMax net m S < c ↔ ∀ i ∈ S, max (net.xiSBar m i) (net.xiCBar m i) < c := by
  rw [blockXiBarMax_apply, dite_eq_left hS, Finset.sup'_lt_iff]

/-- Worst-case frequency-block stabilizability product
$\max_{m : \mathcal{F}_m \neq \emptyset} \rho^{\max}_m \bar{\xi}^{\max}_m$ for a frequency
allocation `F` (or `0` when all blocks are empty). -/
noncomputable def partitionKappa (net : WncsNetwork)
    (F : Fin net.M → Finset (Fin net.N)) : ℝ :=
  if h : (Finset.univ.filter fun m ↦ (F m).Nonempty).Nonempty then
    (Finset.univ.filter fun m ↦ (F m).Nonempty).sup' h fun m ↦
      blockRhoMax net (F m) * blockXiBarMax net m (F m)
  else 0

/-- Definitional unfolding of `partitionKappa`. -/
lemma partitionKappa_def (net : WncsNetwork) :
    partitionKappa net = fun F ↦
      if h : (Finset.univ.filter fun m ↦ (F m).Nonempty).Nonempty then
        (Finset.univ.filter fun m ↦ (F m).Nonempty).sup' h fun m ↦
          blockRhoMax net (F m) * blockXiBarMax net m (F m)
      else 0 := by rfl

/-- Evaluation formula for `partitionKappa`. -/
@[simp, grind =]
lemma partitionKappa_apply (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N)) :
    partitionKappa net F =
      if h : (Finset.univ.filter fun m ↦ (F m).Nonempty).Nonempty then
        (Finset.univ.filter fun m ↦ (F m).Nonempty).sup' h fun m ↦
          blockRhoMax net (F m) * blockXiBarMax net m (F m)
      else 0 := by rfl

/-- `partitionKappa net F` is nonnegative. -/
theorem partitionKappa_nonneg (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N)) :
    0 ≤ partitionKappa net F := by
  rw [partitionKappa_apply]
  split_ifs with h
  · obtain ⟨m, hm⟩ := h
    exact le_trans
      (mul_nonneg (blockRhoMax_nonneg net (F m)) (blockXiBarMax_nonneg net m (F m)))
      (Finset.le_sup' (fun m' ↦ blockRhoMax net (F m') * blockXiBarMax net m' (F m')) hm)
  · exact le_rfl

/-- Strict upper bound characterization for `partitionKappa` when `0 < c`. -/
theorem partitionKappa_lt_iff {net : WncsNetwork} {F : Fin net.M → Finset (Fin net.N)}
    {c : ℝ} (hc : 0 < c) :
    partitionKappa net F < c ↔
      ∀ m, (F m).Nonempty → blockRhoMax net (F m) * blockXiBarMax net m (F m) < c := by
  rw [partitionKappa_apply]
  split_ifs with h
  · rw [Finset.sup'_lt_iff]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · refine ⟨fun _ m hm ↦ (h ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩).elim, fun _ ↦ hc⟩

/-- Stabilizability index $\kappa$ defined as the minimum of `partitionKappa net F` over all
partitions `F` of `unstablePlants net` across the $M$ frequency channels. -/
noncomputable def stabilityIndex (net : WncsNetwork) : ℝ :=
  (unstablePartitions net).inf' (unstablePartitions_nonempty net) (partitionKappa net)

/-- Definitional unfolding of `stabilityIndex`. -/
lemma stabilityIndex_def : stabilityIndex = fun net ↦
    (unstablePartitions net).inf' (unstablePartitions_nonempty net) (partitionKappa net) := by
  unfold stabilityIndex; rfl

/-- Evaluation formula for `stabilityIndex`. -/
@[simp, grind =]
lemma stabilityIndex_apply (net : WncsNetwork) : stabilityIndex net =
    (unstablePartitions net).inf' (unstablePartitions_nonempty net) (partitionKappa net) := by rfl

/-- The stabilizability index `stabilityIndex net` is nonnegative. -/
theorem stabilityIndex_nonneg (net : WncsNetwork) : 0 ≤ stabilityIndex net := by
  rw [stabilityIndex_apply]
  exact Finset.le_inf' (unstablePartitions_nonempty net) _ fun F _ ↦ partitionKappa_nonneg net F

/-- Any valid partition `F` upper-bounds `stabilityIndex net`. -/
theorem stabilityIndex_le_partitionKappa {net : WncsNetwork}
    {F : Fin net.M → Finset (Fin net.N)} (hF : IsUnstablePartition net F) :
    stabilityIndex net ≤ partitionKappa net F := by
  rw [stabilityIndex_apply]
  exact Finset.inf'_le (partitionKappa net) ((mem_unstablePartitions net F).mpr hF)

/-- Attainment of the stabilizability index by an optimal unstable-plant partition. -/
theorem exists_isUnstablePartition_stabilityIndex_eq (net : WncsNetwork) :
    ∃ F, IsUnstablePartition net F ∧ stabilityIndex net = partitionKappa net F := by
  obtain ⟨F, hF_mem, hF_eq⟩ :=
    Finset.exists_mem_eq_inf' (unstablePartitions_nonempty net) (partitionKappa net)
  exact ⟨F, (mem_unstablePartitions net F).mp hF_mem, hF_eq⟩

/-- Equivalence characterizing `stabilityIndex net < 1` via existence of a good partition. -/
theorem stabilityIndex_lt_one_iff (net : WncsNetwork) :
    stabilityIndex net < 1 ↔
      ∃ F, IsUnstablePartition net F ∧
        ∀ m, (F m).Nonempty → blockRhoMax net (F m) * blockXiBarMax net m (F m) < 1 := by
  rw [stabilityIndex_apply net, Finset.inf'_lt_iff]
  refine exists_congr fun F ↦ ?_
  rw [mem_unstablePartitions]
  exact and_congr_right fun _ ↦ partitionKappa_lt_iff zero_lt_one

/-! ### Lyapunov covariance iteration and exponential trace bounds -/

/-- Discrete-time Lyapunov covariance recursion $g^k(\mathbf{X})$ defined by $g^0(\mathbf{X}) =
\mathbf{X}$ and $g^{k+1}(\mathbf{X}) = \mathbf{A} g^k(\mathbf{X}) \mathbf{A}^\top +
\mathbf{Q}$. -/
def lyapIter {n : Type*} [Fintype n] (A Q : Matrix n n ℝ) :
    ℕ → Matrix n n ℝ → Matrix n n ℝ
  | 0, X => X
  | k + 1, X => A * lyapIter A Q k X * Aᵀ + Q

/-- Definitional unfolding of `lyapIter`. -/
lemma lyapIter_def {n : Type*} [Fintype n] (A Q : Matrix n n ℝ) :
    lyapIter A Q =
      Nat.rec (fun X ↦ X) (fun _ f X ↦ A * f X * Aᵀ + Q) := by
  funext k X
  induction k with
  | zero => unfold lyapIter; rfl
  | succ k ih => conv_lhs => unfold lyapIter; rw [ih]

/-- Zero-step evaluation `lyapIter A Q 0 X = X`. -/
@[simp, grind =]
lemma lyapIter_zero {n : Type*} [Fintype n] (A Q X : Matrix n n ℝ) :
    lyapIter A Q 0 X = X := by unfold lyapIter; rfl

/-- Step recursion `lyapIter A Q (k + 1) X = A * lyapIter A Q k X * Aᵀ + Q`. -/
@[simp, grind =]
lemma lyapIter_succ {n : Type*} [Fintype n] (A Q : Matrix n n ℝ) (k : ℕ)
    (X : Matrix n n ℝ) :
    lyapIter A Q (k + 1) X = A * lyapIter A Q k X * Aᵀ + Q := by conv_lhs => unfold lyapIter

/-- Semigroup composition law `lyapIter A Q (j + k) X = lyapIter A Q j (lyapIter A Q k X)`. -/
theorem lyapIter_add {n : Type*} [Fintype n] (A Q : Matrix n n ℝ) (j k : ℕ)
    (X : Matrix n n ℝ) : lyapIter A Q (j + k) X = lyapIter A Q j (lyapIter A Q k X) := by
  induction j with
  | zero => simp only [Nat.zero_add, lyapIter_zero]
  | succ j ih => rw [Nat.succ_add, lyapIter_succ, lyapIter_succ, ih]

/-- `lyapIter` preserves positive semidefiniteness. -/
theorem posSemidef_lyapIter {n : Type*} [Fintype n] {A Q X : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hX : X.PosSemidef) (k : ℕ) : (lyapIter A Q k X).PosSemidef := by
  induction k with
  | zero => simpa only [lyapIter_zero] using hX
  | succ k ih =>
    rw [lyapIter_succ]
    have hconj : (A * lyapIter A Q k X * Aᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using ih.mul_mul_conjTranspose_same A
    exact hconj.add hQ

/-- Explicit sum expansion of `lyapIter A Q k X`. -/
theorem lyapIter_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    (A Q X : Matrix n n ℝ) (k : ℕ) :
    lyapIter A Q k X = A ^ k * X * Aᵀ ^ k + ∑ j ∈ Finset.range k, A ^ j * Q * Aᵀ ^ j := by
  induction k with
  | zero => simp only [lyapIter_zero, pow_zero, Matrix.one_mul, Matrix.mul_one,
      Finset.range_zero, Finset.sum_empty, add_zero]
  | succ k ih =>
    rw [lyapIter_succ, ih, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul]
    have hlead : A * (A ^ k * X * Aᵀ ^ k) * Aᵀ = A ^ (k + 1) * X * Aᵀ ^ (k + 1) := by
      rw [pow_succ' A k, pow_succ Aᵀ k]; simp only [Matrix.mul_assoc]
    have hsum : (∑ j ∈ Finset.range k, A * (A ^ j * Q * Aᵀ ^ j) * Aᵀ) + Q =
        ∑ j ∈ Finset.range (k + 1), A ^ j * Q * Aᵀ ^ j := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Matrix.one_mul, Matrix.mul_one]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ' A j, pow_succ Aᵀ j]; simp only [Matrix.mul_assoc]
    rw [hlead, add_assoc, hsum]

/-- Loewner monotonicity of `lyapIter` in both `Q` and `X`. -/
theorem posSemidef_lyapIter_sub_lyapIter_of_le {n : Type*} [Fintype n]
    {A Q₁ Q₂ X₁ X₂ : Matrix n n ℝ}
    (hQ : (Q₂ - Q₁).PosSemidef) (hX : (X₂ - X₁).PosSemidef) (k : ℕ) :
    (lyapIter A Q₂ k X₂ - lyapIter A Q₁ k X₁).PosSemidef := by
  induction k with
  | zero => simpa only [lyapIter_zero] using hX
  | succ k ih =>
    rw [lyapIter_succ, lyapIter_succ]
    have heq : A * lyapIter A Q₂ k X₂ * Aᵀ + Q₂ - (A * lyapIter A Q₁ k X₁ * Aᵀ + Q₁) =
        A * (lyapIter A Q₂ k X₂ - lyapIter A Q₁ k X₁) * Aᵀ + (Q₂ - Q₁) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [heq]
    have hconj : (A * (lyapIter A Q₂ k X₂ - lyapIter A Q₁ k X₁) * Aᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using ih.mul_mul_conjTranspose_same A
    exact hconj.add hQ

/-- Loewner monotonicity of `lyapIter A Q k` in the initial matrix `X`. -/
theorem posSemidef_lyapIter_sub_lyapIter {n : Type*} [Fintype n]
    {A Q X₁ X₂ : Matrix n n ℝ} (hX : (X₂ - X₁).PosSemidef) (k : ℕ) :
    (lyapIter A Q k X₂ - lyapIter A Q k X₁).PosSemidef :=
  posSemidef_lyapIter_sub_lyapIter_of_le (by simpa using Matrix.PosSemidef.zero) hX k

private lemma trace_mul_transpose_self {n : Type*} [Fintype n] (B : Matrix n n ℝ) :
    (B * Bᵀ).trace = ∑ j : n, ‖WithLp.toLp 2 (fun i ↦ B i j)‖ ^ 2 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsq : ‖WithLp.toLp 2 (fun i ↦ B i j)‖ ^ 2 = ∑ i : n, B i j * B i j := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (fun i ↦ B i j))
  exact hsq.symm

private lemma trace_mul_posSemidef_mul_transpose_le {n : Type*} [Fintype n]
    {P B : Matrix n n ℝ} (hP : P.PosSemidef) {α : ℝ}
    (hB : ∀ x : n → ℝ, ‖WithLp.toLp 2 (B *ᵥ x)‖ ≤ α * ‖WithLp.toLp 2 x‖) :
    (B * P * Bᵀ).trace ≤ α ^ 2 * P.trace := by
  classical
  let S : Matrix n n ℝ := CFC.sqrt P
  have hS : S * Sᵀ = P := hP.sqrt_mul_transpose_sqrt
  have hfac : B * P * Bᵀ = (B * S) * (B * S)ᵀ := by
    rw [← hS, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [hfac, trace_mul_transpose_self]
  calc
    (∑ j : n, ‖WithLp.toLp 2 (fun i ↦ (B * S) i j)‖ ^ 2)
        ≤ ∑ j : n, (α * ‖WithLp.toLp 2 (fun i ↦ S i j)‖) ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hcol : (fun i ↦ (B * S) i j) = B *ᵥ (fun i ↦ S i j) := by
        ext i; simp [Matrix.mul_apply, mulVec, dotProduct]
      rw [hcol]
      exact pow_le_pow_left₀ (norm_nonneg _) (hB (fun i ↦ S i j)) 2
    _ = α ^ 2 * ∑ j : n, ‖WithLp.toLp 2 (fun i ↦ S i j)‖ ^ 2 := by
      simp only [mul_pow, Finset.mul_sum]
    _ = α ^ 2 * P.trace := by rw [← trace_mul_transpose_self S, hS]

/-- Exponential trace growth bound (`eq:inequality`) for the Lyapunov iteration `lyapIter`
when `1 ≤ r` and `matSpectralRadius A < r`. -/
theorem trace_lyapIter_lt_of_ge_one {n : Type*} [Fintype n] [Nonempty n]
    (A Q P₀ : Matrix n n ℝ) (hP₀ : P₀.PosSemidef) (hQ : Q.PosSemidef) (r : ℝ)
    (hr1 : 1 ≤ r) (hrρ : matSpectralRadius A < r) :
    ∃ ζ > 0, ∀ k : ℕ, (lyapIter A Q k P₀).trace < ζ * (r ^ 2) ^ (k + 1) := by
  classical
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  let A' : Matrix n n ℝ := r⁻¹ • A
  have hρ' : matSpectralRadius A' < 1 := by
    rw [show A' = r⁻¹ • A from rfl, matSpectralRadius_smul_nonneg (inv_nonneg.mpr hr0.le)]
    exact (inv_mul_lt_one₀ hr0).mpr hrρ
  have hSchur : A'.IsSchurStable := (matSpectralRadius_lt_one_iff_isSchurStable A').mp hρ'
  obtain ⟨M, hM, γ, hγ, hbound⟩ := Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp hSchur
  have hγ2_pos : 0 < γ ^ 2 := pow_pos hγ.1 2
  have hγ2_lt : γ ^ 2 < 1 := by nlinarith [hγ.1, hγ.2]
  have h1γ2_pos : 0 < 1 - γ ^ 2 := sub_pos.mpr hγ2_lt
  have hr2_ge : 1 ≤ r ^ 2 := one_le_pow₀ hr1
  have hterm_le : ∀ (P : Matrix n n ℝ), P.PosSemidef → ∀ j : ℕ,
      (A ^ j * P * Aᵀ ^ j).trace ≤ M ^ 2 * P.trace * (r ^ 2) ^ j * (γ ^ 2) ^ j := by
    intro P hP j
    have hA_eq : A = r • A' := by simp [A', smul_smul, mul_inv_cancel₀ hr0.ne']
    have hpow : A ^ j = (r ^ j) • (A' ^ j) := by rw [hA_eq, smul_pow]
    have hpowT : Aᵀ ^ j = (r ^ j) • (A' ^ j)ᵀ := by
      rw [← Matrix.transpose_pow, hpow, Matrix.transpose_smul]
    have hmul : A ^ j * P * Aᵀ ^ j = (r ^ j * r ^ j) • (A' ^ j * P * (A' ^ j)ᵀ) := by
      rw [hpow, hpowT]; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hmul, Matrix.trace_smul, smul_eq_mul]
    have hcore := trace_mul_posSemidef_mul_transpose_le hP (hbound j)
    exact (mul_le_mul_of_nonneg_left hcore
      (mul_nonneg (pow_nonneg hr0.le j) (pow_nonneg hr0.le j))).trans_eq (by ring)
  let ζ₀ : ℝ := M ^ 2 * P₀.trace + M ^ 2 * Q.trace / (1 - γ ^ 2)
  have hζ₀_nn : 0 ≤ ζ₀ := add_nonneg (mul_nonneg (sq_nonneg M) hP₀.trace_nonneg)
    (div_nonneg (mul_nonneg (sq_nonneg M) hQ.trace_nonneg) h1γ2_pos.le)
  refine ⟨ζ₀ + 1, by linarith, fun k ↦ ?_⟩
  have hlead : (A ^ k * P₀ * Aᵀ ^ k).trace ≤ M ^ 2 * P₀.trace * (r ^ 2) ^ k := by
    calc
      (A ^ k * P₀ * Aᵀ ^ k).trace
          ≤ (M ^ 2 * P₀.trace * (r ^ 2) ^ k) * (γ ^ 2) ^ k := hterm_le P₀ hP₀ k
      _ ≤ (M ^ 2 * P₀.trace * (r ^ 2) ^ k) * 1 := mul_le_mul_of_nonneg_left
          (pow_le_one₀ hγ2_pos.le hγ2_lt.le)
          (mul_nonneg (mul_nonneg (sq_nonneg M) hP₀.trace_nonneg) (pow_nonneg (sq_nonneg r) k))
      _ = M ^ 2 * P₀.trace * (r ^ 2) ^ k := mul_one _
  have hsum_le : (∑ j ∈ Finset.range k, (A ^ j * Q * Aᵀ ^ j).trace) ≤
      (M ^ 2 * Q.trace / (1 - γ ^ 2)) * (r ^ 2) ^ k := by
    have h1 : (∑ j ∈ Finset.range k, (A ^ j * Q * Aᵀ ^ j).trace) ≤
        ∑ j ∈ Finset.range k, (M ^ 2 * Q.trace * (r ^ 2) ^ k) * (γ ^ 2) ^ j := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hrj : (r ^ 2) ^ j ≤ (r ^ 2) ^ k :=
        pow_le_pow_right₀ hr2_ge (Finset.mem_range.mp hj).le
      exact (hterm_le Q hQ j).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrj (mul_nonneg (sq_nonneg M) hQ.trace_nonneg))
        (pow_nonneg hγ2_pos.le j))
    have hgeom : (∑ j ∈ Finset.range k, (γ ^ 2) ^ j) ≤ (1 - γ ^ 2)⁻¹ := by
      rw [geom_sum_eq hγ2_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr h1γ2_pos.le)
        (by linarith [pow_nonneg hγ2_pos.le k])
    calc
      (∑ j ∈ Finset.range k, (A ^ j * Q * Aᵀ ^ j).trace)
          ≤ (M ^ 2 * Q.trace * (r ^ 2) ^ k) * ∑ j ∈ Finset.range k, (γ ^ 2) ^ j := by
        simpa only [Finset.mul_sum] using h1
      _ ≤ (M ^ 2 * Q.trace * (r ^ 2) ^ k) * (1 - γ ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hgeom
          (mul_nonneg (mul_nonneg (sq_nonneg M) hQ.trace_nonneg) (pow_nonneg (sq_nonneg r) k))
      _ = (M ^ 2 * Q.trace / (1 - γ ^ 2)) * (r ^ 2) ^ k := by rw [div_eq_mul_inv]; ring
  have htr : (lyapIter A Q k P₀).trace ≤ ζ₀ * (r ^ 2) ^ k := by
    rw [lyapIter_eq_sum, Matrix.trace_add, Matrix.trace_sum]
    exact (add_le_add hlead hsum_le).trans_eq (by dsimp [ζ₀]; ring)
  have hrk : (r ^ 2) ^ k ≤ (r ^ 2) ^ (k + 1) := pow_le_pow_right₀ hr2_ge (Nat.le_succ k)
  have hpow_pos : 0 < (r ^ 2) ^ (k + 1) := pow_pos (sq_pos_of_pos hr0) (k + 1)
  calc
    (lyapIter A Q k P₀).trace ≤ ζ₀ * (r ^ 2) ^ k := htr
    _ ≤ ζ₀ * (r ^ 2) ^ (k + 1) := mul_le_mul_of_nonneg_left hrk hζ₀_nn
    _ < (ζ₀ + 1) * (r ^ 2) ^ (k + 1) := by nlinarith

/-- Open-loop trace boundedness: when `matSpectralRadius A < 1`, the Lyapunov iterates
`(lyapIter A Q k P₀).trace` remain uniformly bounded for all `k`. -/
theorem trace_lyapIter_bdd_of_isSchurStable {n : Type*} [Fintype n]
    (A Q P₀ : Matrix n n ℝ) (hP₀ : P₀.PosSemidef) (hQ : Q.PosSemidef)
    (hρ : matSpectralRadius A < 1) :
    ∃ ζ > 0, ∀ k : ℕ, (lyapIter A Q k P₀).trace ≤ ζ := by
  by_cases hne : Nonempty n
  · obtain ⟨ζ, hζ, hk⟩ := trace_lyapIter_lt_of_ge_one A Q P₀ hP₀ hQ 1 le_rfl hρ
    exact ⟨ζ, hζ, fun k ↦ by simpa only [one_pow, mul_one] using (hk k).le⟩
  · have : IsEmpty n := not_nonempty_iff.mp hne
    exact ⟨1, zero_lt_one, fun k ↦ by simp [Matrix.trace]⟩

end Papers.arxiv_2109_12562
