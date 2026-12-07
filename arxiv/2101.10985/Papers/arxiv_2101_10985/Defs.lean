module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Péter E. Frenkel, "Classical simulations of
   communication channels", arXiv:2101.10985 (v4), https://arxiv.org/abs/2101.10985, DOI:
   https://doi.org/10.22331/q-2022-06-29-751. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Communication Channel Simulations

Defines transition matrices, communication channels, classical simulation via shared randomness,
signalling dimension, classical and quantum channels of level `n`, `δ`-noisy channels, and
`K`-noisy channels from Péter E. Frenkel, *Classical simulations of communication channels*
(`arXiv:2101.10985v4`, Introduction and Sections 2–3).

## Main declarations
- `Papers.arxiv_2101_10985.IsColStochastic`: column-stochastic transition matrices.
- `Papers.arxiv_2101_10985.Channel`: communication channel as a family of transition matrix sets.
- `Papers.arxiv_2101_10985.CanSimulate`, `Papers.arxiv_2101_10985.ChannelEquiv`: simulation via
  convex combinations (shared randomness) and channel equivalence.
- `Papers.arxiv_2101_10985.classicalChannel`, `Papers.arxiv_2101_10985.quantumChannel`,
  `Papers.arxiv_2101_10985.signDim`: noiseless channels and signalling dimension.
- `Papers.arxiv_2101_10985.deltaClassicalChannel`,
  `Papers.arxiv_2101_10985.deltaQuantumChannel`: `δ`-noisy classical and quantum channels.
- `Papers.arxiv_2101_10985.simplex`, `Papers.arxiv_2101_10985.IsPermInvariant`,
  `Papers.arxiv_2101_10985.IsKNoisyDensityMatrix`,
  `Papers.arxiv_2101_10985.multiNoisyClassicalChannel`,
  `Papers.arxiv_2101_10985.multiNoisyQuantumChannel`: general `K`-noisy channels.

## Source correspondence
- `IsColStochastic`, `Channel`, `CanSimulate`, `ChannelEquiv`:
  `main.tex`, Introduction (lines 100–103, 115–116).
- `classicalChannel`, `quantumChannel`, `deltaClassicalChannel`, `signDim`:
  `main.tex`, Introduction (lines 104–106, 126–134).
- `simplex`, `IsPermInvariant`, `IsKNoisyDensityMatrix`, `multiNoisyClassicalChannel`,
  `multiNoisyQuantumChannel`: `main.tex`, Section 2 (lines 290–298)
  and Section 3 (line 383).

## Formalization Notes
None.
-/

namespace Papers.arxiv_2101_10985

open scoped BigOperators Matrix ComplexOrder

public section

/-- A real `k × l` matrix `A` is column-stochastic if every entry is nonnegative and each column
sums to `1`. -/
@[expose] def IsColStochastic {k l : Type*} [Fintype k] (A : Matrix k l ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∀ j, ∑ i, A i j = 1

/-- Definitional expansion of `IsColStochastic`. -/
theorem isColStochastic_def {k l : Type*} [Fintype k] (A : Matrix k l ℝ) :
    IsColStochastic A = ((∀ i j, 0 ≤ A i j) ∧ ∀ j, ∑ i, A i j = 1) := rfl

/-- Characterization of `IsColStochastic`. -/
@[simp]
theorem isColStochastic_iff {k l : Type*} [Fintype k] {A : Matrix k l ℝ} :
    IsColStochastic A ↔ (∀ i j, 0 ≤ A i j) ∧ ∀ j, ∑ i, A i j = 1 := Iff.rfl

/-- Entries of a column-stochastic matrix lie in `[0, 1]`. -/
theorem IsColStochastic.nonneg {k l : Type*} [Fintype k] {A : Matrix k l ℝ}
    (hA : IsColStochastic A) (i : k) (j : l) : 0 ≤ A i j := hA.1 i j

/-- Each column of a column-stochastic matrix sums to `1`. -/
theorem IsColStochastic.col_sum {k l : Type*} [Fintype k] {A : Matrix k l ℝ}
    (hA : IsColStochastic A) (j : l) : ∑ i, A i j = 1 := hA.2 j

/-- Every entry of a column-stochastic matrix is at most `1`. -/
theorem IsColStochastic.le_one {k l : Type*} [Fintype k] {A : Matrix k l ℝ}
    (hA : IsColStochastic A) (i : k) (j : l) : A i j ≤ 1 := by
  calc A i j ≤ ∑ i', A i' j := Finset.single_le_sum (fun i' _ ↦ hA.1 i' j) (Finset.mem_univ i)
    _ = 1 := hA.2 j

/-- The product of two column-stochastic matrices is column-stochastic. -/
theorem IsColStochastic.mul {k m l : Type*} [Fintype k] [Fintype m]
    {A : Matrix k m ℝ} {B : Matrix m l ℝ}
    (hA : IsColStochastic A) (hB : IsColStochastic B) : IsColStochastic (A * B) := by
  refine ⟨fun i j ↦ Finset.sum_nonneg fun r _ ↦ mul_nonneg (hA.1 i r) (hB.1 r j), fun j ↦ ?_⟩
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hA.2, one_mul, hB.2]

/-- Convex combinations preserve `IsColStochastic`. -/
theorem convex_isColStochastic {k l : Type*} [Fintype k] :
    Convex ℝ {A : Matrix k l ℝ | IsColStochastic A} := by
  intro A hA B hB a b ha hb hab
  refine ⟨fun i j ↦ add_nonneg (mul_nonneg ha (hA.1 i j)) (mul_nonneg hb (hB.1 i j)), fun j ↦ ?_⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hA.2 j, hB.2 j]
  linarith

/-- A real `k × l` matrix is a stochastic `0`-`1` matrix if it is column-stochastic and all entries
are `0` or `1`. -/
@[expose] def IsZeroOneStochastic {k l : Type*} [Fintype k] (A : Matrix k l ℝ) : Prop :=
  IsColStochastic A ∧ ∀ i j, A i j = 0 ∨ A i j = 1

/-- Definitional expansion of `IsZeroOneStochastic`. -/
theorem isZeroOneStochastic_def {k l : Type*} [Fintype k] (A : Matrix k l ℝ) :
    IsZeroOneStochastic A = (IsColStochastic A ∧ ∀ i j, A i j = 0 ∨ A i j = 1) := rfl

/-- Characterization of `IsZeroOneStochastic`. -/
@[simp]
theorem isZeroOneStochastic_iff {k l : Type*} [Fintype k] {A : Matrix k l ℝ} :
    IsZeroOneStochastic A ↔ IsColStochastic A ∧ ∀ i j, A i j = 0 ∨ A i j = 1 := Iff.rfl

/-- Every stochastic `0`-`1` matrix is column-stochastic. -/
theorem IsZeroOneStochastic.isColStochastic {k l : Type*} [Fintype k] {A : Matrix k l ℝ}
    (hA : IsZeroOneStochastic A) : IsColStochastic A := hA.1

/-- Deterministic map matrix `δ_{f j, i}` is a stochastic `0`-`1` matrix. -/
theorem isZeroOneStochastic_of_map {k l : Type*} [Fintype k] [DecidableEq k] (f : l → k) :
    IsZeroOneStochastic (Matrix.of fun i j ↦ if f j = i then (1 : ℝ) else 0) := by
  refine ⟨⟨fun i j ↦ ?_, fun j ↦ ?_⟩, fun i j ↦ ?_⟩
  · simp only [Matrix.of_apply]; split_ifs <;> norm_num
  · simp [Matrix.of_apply]
  · simp only [Matrix.of_apply]; split_ifs <;> simp

/-- A communication channel specifies the set of `k × l` transition matrices it affords for each
number of outputs `k` and inputs `l`. -/
abbrev Channel : Type := ∀ (k l : ℕ), Set (Matrix (Fin k) (Fin l) ℝ)

/-- Channel `Q` can be simulated by channel `C` (with shared randomness) if every `k × l` transition
matrix (`0 < k`, `0 < l`) afforded by `Q` lies in the convex hull of transition matrices afforded
by `C`. -/
@[expose] def CanSimulate (Q C : Channel) : Prop :=
  ∀ (k l : ℕ), 0 < k → 0 < l → Q k l ⊆ convexHull ℝ (C k l)

/-- Definitional expansion of `CanSimulate`. -/
theorem canSimulate_def (Q C : Channel) :
    CanSimulate Q C = ∀ (k l : ℕ), 0 < k → 0 < l → Q k l ⊆ convexHull ℝ (C k l) := rfl

/-- Characterization of `CanSimulate`. -/
@[simp]
theorem canSimulate_iff {Q C : Channel} :
    CanSimulate Q C ↔ ∀ (k l : ℕ), 0 < k → 0 < l → Q k l ⊆ convexHull ℝ (C k l) := Iff.rfl

/-- Simulation is reflexive. -/
theorem CanSimulate.refl (C : Channel) : CanSimulate C C :=
  fun k l _ _ ↦ subset_convexHull ℝ (C k l)

/-- Simulation is transitive. -/
theorem CanSimulate.trans {Q M C : Channel}
    (hQM : CanSimulate Q M) (hMC : CanSimulate M C) : CanSimulate Q C := by
  intro k l hk hl A hA
  exact convexHull_min (hMC k l hk hl) (convex_convexHull ℝ (C k l)) (hQM k l hk hl hA)

/-- Simulation is monotonic in the simulating channel. -/
theorem CanSimulate.mono_right {Q C₁ C₂ : Channel}
    (hQC : CanSimulate Q C₁) (hsub : ∀ k l, 0 < k → 0 < l → C₁ k l ⊆ C₂ k l) :
    CanSimulate Q C₂ :=
  hQC.trans fun k l hk hl ↦ (hsub k l hk hl).trans (subset_convexHull ℝ (C₂ k l))

/-- Two channels are equivalent if each can be simulated by the other. -/
@[expose] def ChannelEquiv (Q C : Channel) : Prop :=
  CanSimulate Q C ∧ CanSimulate C Q

/-- Definitional expansion of `ChannelEquiv`. -/
theorem channelEquiv_def (Q C : Channel) :
    ChannelEquiv Q C = (CanSimulate Q C ∧ CanSimulate C Q) := rfl

/-- Characterization of `ChannelEquiv`. -/
@[simp]
theorem channelEquiv_iff {Q C : Channel} :
    ChannelEquiv Q C ↔ CanSimulate Q C ∧ CanSimulate C Q := Iff.rfl

/-- Channel equivalence is reflexive. -/
theorem ChannelEquiv.refl (C : Channel) : ChannelEquiv C C :=
  ⟨CanSimulate.refl C, CanSimulate.refl C⟩

/-- Channel equivalence is symmetric. -/
theorem ChannelEquiv.symm {Q C : Channel} (h : ChannelEquiv Q C) : ChannelEquiv C Q :=
  ⟨h.2, h.1⟩

/-- Channel equivalence is transitive. -/
theorem ChannelEquiv.trans {Q M C : Channel}
    (hQM : ChannelEquiv Q M) (hMC : ChannelEquiv M C) : ChannelEquiv Q C :=
  ⟨hQM.1.trans hMC.1, hMC.2.trans hQM.2⟩

/-- A matrix has at most `n` nonzero rows if there is a `Finset` of at most `n` rows outside which
every entry vanishes. -/
@[expose] def HasAtMostNonzeroRows {k l : Type*} (n : ℕ) (A : Matrix k l ℝ) : Prop :=
  ∃ S : Finset k, S.card ≤ n ∧ ∀ i ∉ S, ∀ j, A i j = 0

/-- Definitional expansion of `HasAtMostNonzeroRows`. -/
theorem hasAtMostNonzeroRows_def {k l : Type*} (n : ℕ) (A : Matrix k l ℝ) :
    HasAtMostNonzeroRows n A = ∃ S : Finset k, S.card ≤ n ∧ ∀ i ∉ S, ∀ j, A i j = 0 := rfl

/-- Characterization of `HasAtMostNonzeroRows`. -/
@[simp]
theorem hasAtMostNonzeroRows_iff {k l : Type*} {n : ℕ} {A : Matrix k l ℝ} :
    HasAtMostNonzeroRows n A ↔ ∃ S : Finset k, S.card ≤ n ∧ ∀ i ∉ S, ∀ j, A i j = 0 := Iff.rfl

/-- The classical channel with `n` states affords stochastic `0`-`1` matrices with at most `n`
nonzero rows. -/
@[expose] def classicalChannel (n : ℕ) : Channel :=
  fun _ _ ↦ {A | IsZeroOneStochastic A ∧ HasAtMostNonzeroRows n A}

/-- Definitional expansion of `classicalChannel`. -/
theorem classicalChannel_def (n k l : ℕ) :
    classicalChannel n k l = {A | IsZeroOneStochastic A ∧ HasAtMostNonzeroRows n A} := rfl

/-- Membership in `classicalChannel`. -/
@[simp]
theorem mem_classicalChannel_iff {n k l : ℕ} {A : Matrix (Fin k) (Fin l) ℝ} :
    A ∈ classicalChannel n k l ↔ IsZeroOneStochastic A ∧ HasAtMostNonzeroRows n A := Iff.rfl

/-- Monotonicity of `classicalChannel` in the number of states `n`. -/
theorem classicalChannel_mono {m n : ℕ} (hmn : m ≤ n) (k l : ℕ) :
    classicalChannel m k l ⊆ classicalChannel n k l := by
  rintro A ⟨h01, S, hS, hzero⟩
  exact ⟨h01, S, hS.trans hmn, hzero⟩

/-- Every matrix afforded by `classicalChannel n` is column-stochastic. -/
theorem isColStochastic_of_mem_classicalChannel {n k l : ℕ} {A : Matrix (Fin k) (Fin l) ℝ}
    (hA : A ∈ classicalChannel n k l) : IsColStochastic A := hA.1.1

/-- The signalling dimension `sign.dim Q` is the smallest positive integer `n` such that `Q` can
be simulated by the classical channel with `n` states. -/
@[expose] noncomputable def signDim (Q : Channel) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ CanSimulate Q (classicalChannel n)}

/-- Definitional expansion of `signDim`. -/
theorem signDim_def (Q : Channel) :
    signDim Q = sInf {n : ℕ | 0 < n ∧ CanSimulate Q (classicalChannel n)} := rfl

/-- Upper bound on `signDim Q` from an explicit simulation witness with `0 < n`. -/
theorem signDim_le {Q : Channel} {n : ℕ} (hn : 0 < n) (hsim : CanSimulate Q (classicalChannel n)) :
    signDim Q ≤ n :=
  Nat.sInf_le ⟨hn, hsim⟩

/-- If `Q` can be simulated by some `classicalChannel m` with `0 < m`, then `0 < signDim Q` and
`Q` can be simulated by `classicalChannel (signDim Q)`. -/
theorem signDim_spec {Q : Channel} (hex : ∃ m : ℕ, 0 < m ∧ CanSimulate Q (classicalChannel m)) :
    0 < signDim Q ∧ CanSimulate Q (classicalChannel (signDim Q)) :=
  Nat.sInf_mem (s := {n : ℕ | 0 < n ∧ CanSimulate Q (classicalChannel n)}) hex

/-- Lower bound on `signDim Q` when `Q` cannot be simulated by `classicalChannel m` for any
`0 < m < d`. -/
theorem le_signDim {Q : Channel} {d : ℕ}
    (hex : ∃ m : ℕ, 0 < m ∧ CanSimulate Q (classicalChannel m))
    (hno : ∀ m : ℕ, 0 < m → m < d → ¬ CanSimulate Q (classicalChannel m)) :
    d ≤ signDim Q := by
  by_contra hlt
  push Not at hlt
  have hspec := signDim_spec hex
  exact hno (signDim Q) hspec.1 hlt hspec.2

/-- The quantum channel of level `n` affords matrices `(Re tr (E i * ρ j))` where `E` is a POVM
and each `ρ j` is an `n × n` complex density matrix. -/
@[expose] def quantumChannel (n : ℕ) : Channel :=
  fun k l ↦ {A | ∃ (E : Fin k → Matrix (Fin n) (Fin n) ℂ)
      (ρ : Fin l → Matrix (Fin n) (Fin n) ℂ),
    Matrix.IsPOVM E ∧ (∀ j, (ρ j).IsDensityMatrix) ∧
    A = Matrix.of fun i j ↦ Complex.re (Matrix.trace (E i * ρ j))}

/-- Definitional expansion of `quantumChannel`. -/
theorem quantumChannel_def (n k l : ℕ) :
    quantumChannel n k l = {A | ∃ (E : Fin k → Matrix (Fin n) (Fin n) ℂ)
      (ρ : Fin l → Matrix (Fin n) (Fin n) ℂ),
    Matrix.IsPOVM E ∧ (∀ j, (ρ j).IsDensityMatrix) ∧
    A = Matrix.of fun i j ↦ Complex.re (Matrix.trace (E i * ρ j))} := rfl

/-- Membership in `quantumChannel`. -/
@[simp]
theorem mem_quantumChannel_iff {n k l : ℕ} {A : Matrix (Fin k) (Fin l) ℝ} :
    A ∈ quantumChannel n k l ↔ ∃ (E : Fin k → Matrix (Fin n) (Fin n) ℂ)
      (ρ : Fin l → Matrix (Fin n) (Fin n) ℂ),
    Matrix.IsPOVM E ∧ (∀ j, (ρ j).IsDensityMatrix) ∧
    A = Matrix.of fun i j ↦ Complex.re (Matrix.trace (E i * ρ j)) := Iff.rfl

/-- An `n × l` real matrix `X` is a `δ`-noisy extremal state matrix if it is column-stochastic and
each column is determined by a pure state `s j : Fin n` transmitted with probability
`1 - (n - 1) * (δ / n)` and flipped to each other state with probability `δ / n`. -/
@[expose] def IsDeltaNoisyStateMatrix {n l : ℕ} (δ : ℝ) (X : Matrix (Fin n) (Fin l) ℝ) : Prop :=
  IsColStochastic X ∧ ∃ s : Fin l → Fin n, ∀ i j,
    X i j = if i = s j then 1 - ((n : ℝ) - 1) * (δ / (n : ℝ)) else δ / (n : ℝ)

/-- Definitional expansion of `IsDeltaNoisyStateMatrix`. -/
theorem isDeltaNoisyStateMatrix_def {n l : ℕ} (δ : ℝ) (X : Matrix (Fin n) (Fin l) ℝ) :
    IsDeltaNoisyStateMatrix δ X = (IsColStochastic X ∧ ∃ s : Fin l → Fin n, ∀ i j,
      X i j = if i = s j then 1 - ((n : ℝ) - 1) * (δ / (n : ℝ)) else δ / (n : ℝ)) := rfl

/-- Characterization of `IsDeltaNoisyStateMatrix`. -/
@[simp]
theorem isDeltaNoisyStateMatrix_iff {n l : ℕ} {δ : ℝ} {X : Matrix (Fin n) (Fin l) ℝ} :
    IsDeltaNoisyStateMatrix δ X ↔ IsColStochastic X ∧ ∃ s : Fin l → Fin n, ∀ i j,
      X i j = if i = s j then 1 - ((n : ℝ) - 1) * (δ / (n : ℝ)) else δ / (n : ℝ) := Iff.rfl

/-- The `δ`-noisy classical channel with `n` states affords products `E * X` where `E` is a `k × n`
stochastic `0`-`1` matrix and `X` is an `n × l` `δ`-noisy extremal state matrix. -/
@[expose] def deltaClassicalChannel (n : ℕ) (δ : ℝ) : Channel :=
  fun k l ↦ {A | ∃ (E : Matrix (Fin k) (Fin n) ℝ) (X : Matrix (Fin n) (Fin l) ℝ),
    IsZeroOneStochastic E ∧ IsDeltaNoisyStateMatrix δ X ∧ A = E * X}

/-- Definitional expansion of `deltaClassicalChannel`. -/
theorem deltaClassicalChannel_def (n : ℕ) (δ : ℝ) (k l : ℕ) :
    deltaClassicalChannel n δ k l = {A | ∃ (E : Matrix (Fin k) (Fin n) ℝ)
      (X : Matrix (Fin n) (Fin l) ℝ),
    IsZeroOneStochastic E ∧ IsDeltaNoisyStateMatrix δ X ∧ A = E * X} := rfl

/-- Membership in `deltaClassicalChannel`. -/
@[simp]
theorem mem_deltaClassicalChannel_iff {n k l : ℕ} {δ : ℝ} {A : Matrix (Fin k) (Fin l) ℝ} :
    A ∈ deltaClassicalChannel n δ k l ↔ ∃ (E : Matrix (Fin k) (Fin n) ℝ)
      (X : Matrix (Fin n) (Fin l) ℝ),
    IsZeroOneStochastic E ∧ IsDeltaNoisyStateMatrix δ X ∧ A = E * X := Iff.rfl

/-- At `δ = 0`, `deltaClassicalChannel n 0` coincides with `classicalChannel n` when `0 < k`. -/
theorem deltaClassicalChannel_zero {n k l : ℕ} (hk : 0 < k) :
    deltaClassicalChannel n 0 k l = classicalChannel n k l := by
  ext A
  simp only [mem_deltaClassicalChannel_iff, isDeltaNoisyStateMatrix_iff, mem_classicalChannel_iff]
  constructor
  · rintro ⟨E, X, hE, ⟨hXcol, s, hX⟩, rfl⟩
    have hX01 : ∀ r j, X r j = if r = s j then 1 else 0 := by
      intro r j
      simpa using hX r j
    refine ⟨⟨hE.1.mul hXcol, fun i j ↦ ?_⟩, Finset.univ.image (fun r : Fin n ↦ Classical.choose
        (show ∃ i', E i' r = 1 from by
          by_contra hall
          push Not at hall
          have h0 : ∀ i', E i' r = 0 := fun i' ↦ (hE.2 i' r).resolve_right (hall i')
          have hsum := hE.1.2 r
          simp [h0] at hsum)), ?_, ?_⟩
    · simp only [Matrix.mul_apply, hX01, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      exact hE.2 i (s j)
    · exact Finset.card_image_le.trans (by simp)
    · intro i hi j
      simp only [Matrix.mul_apply, hX01, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      by_contra hne
      have h1 : E i (s j) = 1 := (hE.2 i (s j)).resolve_left hne
      have hch : E (Classical.choose (show ∃ i', E i' (s j) = 1 from ⟨i, h1⟩)) (s j) = 1 :=
        Classical.choose_spec (show ∃ i', E i' (s j) = 1 from ⟨i, h1⟩)
      have heq : Classical.choose (show ∃ i', E i' (s j) = 1 from ⟨i, h1⟩) = i := by
        by_contra hdiff
        have hsum := hE.1.2 (s j)
        have hge : E i (s j) + E (Classical.choose
            (show ∃ i', E i' (s j) = 1 from ⟨i, h1⟩)) (s j) ≤ ∑ i', E i' (s j) :=
          Finset.add_le_sum (fun i' _ ↦ hE.1.1 i' (s j))
            (Finset.mem_univ _) (Finset.mem_univ _) (Ne.symm hdiff)
        linarith
      exact hi (Finset.mem_image.mpr ⟨s j, Finset.mem_univ _, heq⟩)
  · rintro ⟨hA01, S, hScard, hSzero⟩
    let i₀ : Fin k := ⟨0, hk⟩
    let emb := S.orderIsoOfFin rfl
    let rowOf : Fin n → Fin k := fun r ↦
      if hr : r.val < S.card then (emb ⟨r.val, hr⟩).1 else i₀
    let E : Matrix (Fin k) (Fin n) ℝ := Matrix.of fun i r ↦ if rowOf r = i then 1 else 0
    have hrow_ex : ∀ j : Fin l, ∃ i ∈ S, A i j = 1 := by
      intro j
      by_contra hall
      push Not at hall
      have hsum := hA01.1.2 j
      have hzero : ∀ i ∈ Finset.univ, A i j = 0 := by
        intro i _
        by_cases hi : i ∈ S
        · exact (hA01.2 i j).resolve_right (hall i hi)
        · exact hSzero i hi j
      rw [Finset.sum_eq_zero hzero] at hsum
      norm_num at hsum
    let s : Fin l → Fin n := fun j ↦
      ⟨(emb.symm ⟨(hrow_ex j).choose, (hrow_ex j).choose_spec.1⟩).val,
        lt_of_lt_of_le (emb.symm _).isLt hScard⟩
    let X : Matrix (Fin n) (Fin l) ℝ := Matrix.of fun r j ↦ if r = s j then 1 else 0
    refine ⟨E, X, isZeroOneStochastic_of_map rowOf, ⟨⟨fun r j ↦ by simp [X]; split_ifs <;> norm_num,
      fun j ↦ by simp [X]⟩, s, fun r j ↦ by simp [X]⟩, ?_⟩
    ext i j
    simp only [Matrix.mul_apply, E, X, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hs_lt : (s j).val < S.card := (emb.symm _).isLt
    have hrow_sj : rowOf (s j) = (hrow_ex j).choose := by
      simp only [rowOf, hs_lt, ↓reduceDIte, s, Fin.eta, OrderIso.apply_symm_apply]
    rw [hrow_sj]
    by_cases hi : (hrow_ex j).choose = i
    · subst hi
      simp [(hrow_ex j).choose_spec.2]
    · simp only [hi, ↓reduceIte]
      by_contra hne
      have h1 : A i j = 1 := (hA01.2 i j).resolve_left hne
      have hiS : i ∈ S := by
        by_contra hiS
        exact hne (hSzero i hiS j)
      have hne_ch : i ≠ (hrow_ex j).choose := Ne.symm hi
      have hsum := hA01.1.2 j
      have hge : A i j + A (hrow_ex j).choose j ≤ ∑ i', A i' j :=
        Finset.add_le_sum (fun i' _ ↦ hA01.1.1 i' j)
          (Finset.mem_univ _) (Finset.mem_univ _) hne_ch
      linarith [(hrow_ex j).choose_spec.2]

/-- The probability simplex `Δ_n` of nonnegative vectors in `ℝ^n` summing to `1`. -/
@[expose] def simplex (n : ℕ) : Set (Fin n → ℝ) :=
  {ξ | (∀ i, 0 ≤ ξ i) ∧ ∑ i, ξ i = 1}

/-- Definitional expansion of `simplex`. -/
theorem simplex_def (n : ℕ) :
    simplex n = {ξ : Fin n → ℝ | (∀ i, 0 ≤ ξ i) ∧ ∑ i, ξ i = 1} := rfl

/-- Membership in `simplex`. -/
@[simp]
theorem mem_simplex_iff {n : ℕ} {ξ : Fin n → ℝ} :
    ξ ∈ simplex n ↔ (∀ i, 0 ≤ ξ i) ∧ ∑ i, ξ i = 1 := Iff.rfl

/-- `simplex n` is convex. -/
theorem convex_simplex (n : ℕ) : Convex ℝ (simplex n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hx.2, hy.2]
  linarith

/-- A subset `K ⊆ ℝ^n` is permutation-invariant if it is closed under precomposition by every
permutation of `Fin n`. -/
@[expose] def IsPermInvariant {n : ℕ} (K : Set (Fin n → ℝ)) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (ξ : Fin n → ℝ), ξ ∈ K → ξ ∘ σ ∈ K

/-- Definitional expansion of `IsPermInvariant`. -/
theorem isPermInvariant_def {n : ℕ} (K : Set (Fin n → ℝ)) :
    IsPermInvariant K = ∀ (σ : Equiv.Perm (Fin n)) (ξ : Fin n → ℝ), ξ ∈ K → ξ ∘ σ ∈ K := rfl

/-- Characterization of `IsPermInvariant`. -/
@[simp]
theorem isPermInvariant_iff {n : ℕ} {K : Set (Fin n → ℝ)} :
    IsPermInvariant K ↔ ∀ (σ : Equiv.Perm (Fin n)) (ξ : Fin n → ℝ), ξ ∈ K → ξ ∘ σ ∈ K := Iff.rfl

/-- `simplex n` is permutation-invariant. -/
theorem isPermInvariant_simplex (n : ℕ) : IsPermInvariant (simplex n) := by
  intro σ ξ hξ
  refine ⟨fun i ↦ hξ.1 (σ i), ?_⟩
  rw [← hξ.2]
  exact Equiv.sum_comp σ ξ

/-- A complex `n × n` matrix `ρ` is `K`-noisy if it is a density matrix and its sorted eigenvalues
(up to permutation) lie in `K`. -/
@[expose] def IsKNoisyDensityMatrix {n : ℕ} (K : Set (Fin n → ℝ))
    (ρ : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ hρ : ρ.IsDensityMatrix, ∃ σ : Equiv.Perm (Fin n),
    (hρ.isHermitian.eigenvaluesInc ∘ Fin.cast (Fintype.card_fin n).symm ∘ σ) ∈ K

/-- Definitional expansion of `IsKNoisyDensityMatrix`. -/
theorem isKNoisyDensityMatrix_def {n : ℕ} (K : Set (Fin n → ℝ)) (ρ : Matrix (Fin n) (Fin n) ℂ) :
    IsKNoisyDensityMatrix K ρ = (∃ hρ : ρ.IsDensityMatrix, ∃ σ : Equiv.Perm (Fin n),
      (hρ.isHermitian.eigenvaluesInc ∘ Fin.cast (Fintype.card_fin n).symm ∘ σ) ∈ K) := rfl

/-- Characterization of `IsKNoisyDensityMatrix`. -/
@[simp]
theorem isKNoisyDensityMatrix_iff {n : ℕ} {K : Set (Fin n → ℝ)} {ρ : Matrix (Fin n) (Fin n) ℂ} :
    IsKNoisyDensityMatrix K ρ ↔ ∃ hρ : ρ.IsDensityMatrix, ∃ σ : Equiv.Perm (Fin n),
      (hρ.isHermitian.eigenvaluesInc ∘ Fin.cast (Fintype.card_fin n).symm ∘ σ) ∈ K := Iff.rfl

/-- When `K` is permutation-invariant, `IsKNoisyDensityMatrix K ρ` holds iff `ρ` is a density
matrix whose sorted eigenvalues belong to `K`. -/
theorem isKNoisyDensityMatrix_iff_of_isPermInvariant {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK : IsPermInvariant K) {ρ : Matrix (Fin n) (Fin n) ℂ} :
    IsKNoisyDensityMatrix K ρ ↔ ∃ hρ : ρ.IsDensityMatrix,
      (hρ.isHermitian.eigenvaluesInc ∘ Fin.cast (Fintype.card_fin n).symm) ∈ K := by
  constructor
  · rintro ⟨hρ, σ, hmem⟩
    refine ⟨hρ, ?_⟩
    have hcomp := hK σ.symm _ hmem
    convert hcomp using 1
    ext i
    simp
  · rintro ⟨hρ, hmem⟩
    exact ⟨hρ, Equiv.refl _, by simpa using hmem⟩

/-- A fixed-input channel with `l` inputs affords sets of `k × l` transition matrices for every
number of outputs `k`. -/
abbrev FixedInputChannel (l : ℕ) : Type :=
  ∀ (k : ℕ), Set (Matrix (Fin k) (Fin l) ℝ)

/-- Fixed-input channel `Q` can be simulated by fixed-input channel `C` if for every `k > 0`, all
`k × l` matrices afforded by `Q` lie in the convex hull of those afforded by `C`. -/
@[expose] def FixedInputCanSimulate {l : ℕ} (Q C : FixedInputChannel l) : Prop :=
  ∀ k : ℕ, 0 < k → Q k ⊆ convexHull ℝ (C k)

/-- Definitional expansion of `FixedInputCanSimulate`. -/
theorem fixedInputCanSimulate_def {l : ℕ} (Q C : FixedInputChannel l) :
    FixedInputCanSimulate Q C = ∀ k : ℕ, 0 < k → Q k ⊆ convexHull ℝ (C k) := rfl

/-- Characterization of `FixedInputCanSimulate`. -/
@[simp]
theorem fixedInputCanSimulate_iff {l : ℕ} {Q C : FixedInputChannel l} :
    FixedInputCanSimulate Q C ↔ ∀ k : ℕ, 0 < k → Q k ⊆ convexHull ℝ (C k) := Iff.rfl

/-- The `(K_1, ..., K_l)`-noisy classical channel affords products `E * X` where `E` is a `k × n`
stochastic `0`-`1` matrix and each column `j` of `X` belongs to `K j`. -/
@[expose] def multiNoisyClassicalChannel {n l : ℕ}
    (K : Fin l → Set (Fin n → ℝ)) : FixedInputChannel l :=
  fun k ↦ {A | ∃ (E : Matrix (Fin k) (Fin n) ℝ) (X : Matrix (Fin n) (Fin l) ℝ),
    IsZeroOneStochastic E ∧ (∀ j, (fun i ↦ X i j) ∈ K j) ∧ A = E * X}

/-- Definitional expansion of `multiNoisyClassicalChannel`. -/
theorem multiNoisyClassicalChannel_def {n l : ℕ} (K : Fin l → Set (Fin n → ℝ)) (k : ℕ) :
    multiNoisyClassicalChannel K k = {A | ∃ (E : Matrix (Fin k) (Fin n) ℝ)
      (X : Matrix (Fin n) (Fin l) ℝ),
    IsZeroOneStochastic E ∧ (∀ j, (fun i ↦ X i j) ∈ K j) ∧ A = E * X} := rfl

/-- Membership in `multiNoisyClassicalChannel`. -/
@[simp]
theorem mem_multiNoisyClassicalChannel_iff {n l k : ℕ} {K : Fin l → Set (Fin n → ℝ)}
    {A : Matrix (Fin k) (Fin l) ℝ} :
    A ∈ multiNoisyClassicalChannel K k ↔ ∃ (E : Matrix (Fin k) (Fin n) ℝ)
      (X : Matrix (Fin n) (Fin l) ℝ),
    IsZeroOneStochastic E ∧ (∀ j, (fun i ↦ X i j) ∈ K j) ∧ A = E * X := Iff.rfl

/-- The `(K_1, ..., K_l)`-noisy quantum channel affords matrices `(Re tr (E i * ρ j))` where `E` is
a POVM and each `ρ j` is a `K j`-noisy density matrix. -/
@[expose] def multiNoisyQuantumChannel {n l : ℕ}
    (K : Fin l → Set (Fin n → ℝ)) : FixedInputChannel l :=
  fun k ↦ {A | ∃ (E : Fin k → Matrix (Fin n) (Fin n) ℂ)
      (ρ : Fin l → Matrix (Fin n) (Fin n) ℂ),
    Matrix.IsPOVM E ∧ (∀ j, IsKNoisyDensityMatrix (K j) (ρ j)) ∧
    A = Matrix.of fun i j ↦ Complex.re (Matrix.trace (E i * ρ j))}

/-- Definitional expansion of `multiNoisyQuantumChannel`. -/
theorem multiNoisyQuantumChannel_def {n l : ℕ} (K : Fin l → Set (Fin n → ℝ)) (k : ℕ) :
    multiNoisyQuantumChannel K k = {A | ∃ (E : Fin k → Matrix (Fin n) (Fin n) ℂ)
      (ρ : Fin l → Matrix (Fin n) (Fin n) ℂ),
    Matrix.IsPOVM E ∧ (∀ j, IsKNoisyDensityMatrix (K j) (ρ j)) ∧
    A = Matrix.of fun i j ↦ Complex.re (Matrix.trace (E i * ρ j))} := rfl

/-- Membership in `multiNoisyQuantumChannel`. -/
@[simp]
theorem mem_multiNoisyQuantumChannel_iff {n l k : ℕ} {K : Fin l → Set (Fin n → ℝ)}
    {A : Matrix (Fin k) (Fin l) ℝ} :
    A ∈ multiNoisyQuantumChannel K k ↔ ∃ (E : Fin k → Matrix (Fin n) (Fin n) ℂ)
      (ρ : Fin l → Matrix (Fin n) (Fin n) ℂ),
    Matrix.IsPOVM E ∧ (∀ j, IsKNoisyDensityMatrix (K j) (ρ j)) ∧
    A = Matrix.of fun i j ↦ Complex.re (Matrix.trace (E i * ρ j)) := Iff.rfl

/-- The `K`-noisy classical channel across all output/input dimensions `(k, l)`. -/
@[expose] def kNoisyClassicalChannel {n : ℕ} (K : Set (Fin n → ℝ)) : Channel :=
  fun k l ↦ multiNoisyClassicalChannel (fun _ : Fin l ↦ K) k

/-- Definitional expansion of `kNoisyClassicalChannel`. -/
theorem kNoisyClassicalChannel_def {n : ℕ} (K : Set (Fin n → ℝ)) (k l : ℕ) :
    kNoisyClassicalChannel K k l = multiNoisyClassicalChannel (fun _ : Fin l ↦ K) k := rfl

/-- Membership in `kNoisyClassicalChannel`. -/
@[simp]
theorem mem_kNoisyClassicalChannel_iff {n k l : ℕ} {K : Set (Fin n → ℝ)}
    {A : Matrix (Fin k) (Fin l) ℝ} :
    A ∈ kNoisyClassicalChannel K k l ↔ ∃ (E : Matrix (Fin k) (Fin n) ℝ)
      (X : Matrix (Fin n) (Fin l) ℝ),
    IsZeroOneStochastic E ∧ (∀ j, (fun i ↦ X i j) ∈ K) ∧ A = E * X := Iff.rfl

/-- The `K`-noisy quantum channel across all output/input dimensions `(k, l)`. -/
@[expose] def kNoisyQuantumChannel {n : ℕ} (K : Set (Fin n → ℝ)) : Channel :=
  fun k l ↦ multiNoisyQuantumChannel (fun _ : Fin l ↦ K) k

/-- Definitional expansion of `kNoisyQuantumChannel`. -/
theorem kNoisyQuantumChannel_def {n : ℕ} (K : Set (Fin n → ℝ)) (k l : ℕ) :
    kNoisyQuantumChannel K k l = multiNoisyQuantumChannel (fun _ : Fin l ↦ K) k := rfl

/-- Membership in `kNoisyQuantumChannel`. -/
@[simp]
theorem mem_kNoisyQuantumChannel_iff {n k l : ℕ} {K : Set (Fin n → ℝ)}
    {A : Matrix (Fin k) (Fin l) ℝ} :
    A ∈ kNoisyQuantumChannel K k l ↔ ∃ (E : Fin k → Matrix (Fin n) (Fin n) ℂ)
      (ρ : Fin l → Matrix (Fin n) (Fin n) ℂ),
    Matrix.IsPOVM E ∧ (∀ j, IsKNoisyDensityMatrix K (ρ j)) ∧
    A = Matrix.of fun i j ↦ Complex.re (Matrix.trace (E i * ρ j)) := Iff.rfl

/-- The `δ`-noisy simplex `Δ_n(δ) = {ξ ∈ Δ_n | ∀ i, δ / n ≤ ξ i}`. -/
@[expose] def deltaSimplex (n : ℕ) (δ : ℝ) : Set (Fin n → ℝ) :=
  {ξ ∈ simplex n | ∀ i, δ / (n : ℝ) ≤ ξ i}

/-- Definitional expansion of `deltaSimplex`. -/
theorem deltaSimplex_def (n : ℕ) (δ : ℝ) :
    deltaSimplex n δ = {ξ ∈ simplex n | ∀ i, δ / (n : ℝ) ≤ ξ i} := rfl

/-- Membership in `deltaSimplex`. -/
@[simp]
theorem mem_deltaSimplex_iff {n : ℕ} {δ : ℝ} {ξ : Fin n → ℝ} :
    ξ ∈ deltaSimplex n δ ↔ ξ ∈ simplex n ∧ ∀ i, δ / (n : ℝ) ≤ ξ i := Iff.rfl

/-- `deltaSimplex n δ` is convex. -/
theorem convex_deltaSimplex (n : ℕ) (δ : ℝ) : Convex ℝ (deltaSimplex n δ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_simplex n hx.1 hy.1 ha hb hab, fun i ↦ ?_⟩
  have h1 : a * (δ / (n : ℝ)) ≤ a * x i := mul_le_mul_of_nonneg_left (hx.2 i) ha
  have h2 : b * (δ / (n : ℝ)) ≤ b * y i := mul_le_mul_of_nonneg_left (hy.2 i) hb
  calc δ / (n : ℝ) = (a + b) * (δ / (n : ℝ)) := by rw [hab, one_mul]
    _ = a * (δ / (n : ℝ)) + b * (δ / (n : ℝ)) := by ring
    _ ≤ a * x i + b * y i := add_le_add h1 h2

/-- `deltaSimplex n δ` is permutation-invariant. -/
theorem isPermInvariant_deltaSimplex (n : ℕ) (δ : ℝ) : IsPermInvariant (deltaSimplex n δ) :=
  fun σ ξ hξ ↦ ⟨isPermInvariant_simplex n σ ξ hξ.1, fun i ↦ hξ.2 (σ i)⟩

/-- The `δ`-noisy quantum channel of level `n` is the `Δ_n(δ)`-noisy quantum channel. -/
@[expose] def deltaQuantumChannel (n : ℕ) (δ : ℝ) : Channel :=
  kNoisyQuantumChannel (deltaSimplex n δ)

/-- Definitional expansion of `deltaQuantumChannel`. -/
theorem deltaQuantumChannel_def (n : ℕ) (δ : ℝ) :
    deltaQuantumChannel n δ = kNoisyQuantumChannel (deltaSimplex n δ) := rfl

/-- Membership in `deltaQuantumChannel`. -/
@[simp]
theorem mem_deltaQuantumChannel_iff {n k l : ℕ} {δ : ℝ} {A : Matrix (Fin k) (Fin l) ℝ} :
    A ∈ deltaQuantumChannel n δ k l ↔ A ∈ kNoisyQuantumChannel (deltaSimplex n δ) k l := Iff.rfl

/-- Every matrix afforded by `multiNoisyClassicalChannel K` can be simulated by
`multiNoisyQuantumChannel K` when each `K j ⊆ simplex n`, via diagonal density matrices and
projective measurements. -/
theorem fixedInputCanSimulate_multiNoisyClassical_multiNoisyQuantum {n l : ℕ}
    {K : Fin l → Set (Fin n → ℝ)} (hK : ∀ j, K j ⊆ simplex n) :
    FixedInputCanSimulate (multiNoisyClassicalChannel K) (multiNoisyQuantumChannel K) := by
  intro k _ A hA
  apply subset_convexHull ℝ
  rcases hA with ⟨E, X, hE01, hXK, rfl⟩
  let P : Fin k → Matrix (Fin n) (Fin n) ℂ := fun i ↦
    Matrix.diagonal fun r : Fin n ↦ ((E i r : ℝ) : ℂ)
  let ρ : Fin l → Matrix (Fin n) (Fin n) ℂ := fun j ↦
    Matrix.diagonal fun r : Fin n ↦ ((X r j : ℝ) : ℂ)
  have hP : Matrix.IsPOVM P := by
    rw [Matrix.isPOVM_iff]
    refine ⟨fun i ↦ Matrix.PosSemidef.diagonal fun r ↦ ?_, ?_⟩
    · exact RCLike.ofReal_nonneg.mpr (hE01.1.1 i r)
    · ext r₁ r₂
      simp only [P, Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with hr
      · subst hr
        norm_cast
        exact hE01.1.2 r₁
      · simp
  have hρ : ∀ j, IsKNoisyDensityMatrix (K j) (ρ j) := by
    intro j
    have hXcol : (fun r ↦ X r j) ∈ simplex n := hK j (hXK j)
    have hρj : (ρ j).IsDensityMatrix := by
      rw [Matrix.isDensityMatrix_iff]
      refine ⟨Matrix.PosSemidef.diagonal fun r ↦ RCLike.ofReal_nonneg.mpr (hXcol.1 r), ?_⟩
      simp only [ρ, Matrix.trace_diagonal]
      norm_cast
      exact hXcol.2
    let x : Fin n → ℝ := fun r ↦ X r j
    let σ : Equiv.Perm (Fin n) := Tuple.sort x
    have hsort_mono : Monotone (x ∘ σ) := Tuple.monotone_sort x
    have hdiag_eq : ρ j = (Matrix.diagonal fun r : Fin n ↦ ((x (σ r) : ℝ) : ℂ)).reindex
        σ σ := by
      ext a b
      simp only [ρ, x, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.diagonal_apply, Equiv.apply_eq_iff_eq, Equiv.apply_symm_apply]
    have hD_herm : (Matrix.diagonal fun r : Fin n ↦ ((x (σ r) : ℝ) : ℂ)).IsHermitian := by
      rw [Matrix.isHermitian_diagonal_iff]
      intro r
      exact Complex.conj_ofReal _
    refine ⟨hρj, σ.symm, ?_⟩
    have heig :
        hρj.isHermitian.eigenvaluesInc ∘ Fin.cast (Fintype.card_fin n).symm ∘ σ.symm = x := by
      ext r
      simp only [Function.comp_apply]
      rw [Matrix.IsHermitian.eigenvaluesInc_congr hdiag_eq hρj.isHermitian (hD_herm.reindex σ)]
      rw [hD_herm.eigenvaluesInc_reindex σ (Fin.cast (Fintype.card_fin n).symm (σ.symm r))]
      rw [hD_herm.eigenvaluesInc_diagonal hsort_mono]
      simp [x]
    rw [heig]
    exact hXK j
  refine ⟨P, ρ, hP, hρ, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, P, ρ, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hmul : (((E i r : ℝ) : ℂ) * ((X r j : ℝ) : ℂ)) = (((E i r * X r j : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [hmul, Complex.ofReal_re]

/-- Every `K`-noisy classical channel can be simulated by the `K`-noisy quantum channel when
`K ⊆ simplex n`. -/
theorem canSimulate_kNoisyClassical_kNoisyQuantum {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK : K ⊆ simplex n) :
    CanSimulate (kNoisyClassicalChannel K) (kNoisyQuantumChannel K) :=
  fun k l hk _ ↦
    fixedInputCanSimulate_multiNoisyClassical_multiNoisyQuantum (fun _ : Fin l ↦ hK) k hk

/-- The classical channel with `n` states can be simulated by the quantum channel of level `n`. -/
theorem canSimulate_classical_quantum (n : ℕ) :
    CanSimulate (classicalChannel n) (quantumChannel n) := by
  intro k l hk hl A hA
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    rcases hA with ⟨hA01, S, hScard, hSzero⟩
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hScard)
    have hsum := hA01.1.2 ⟨0, hl⟩
    simp [hSzero, hS0] at hsum
  · have hA_delta : A ∈ deltaClassicalChannel n 0 k l := by
      rw [deltaClassicalChannel_zero hk]
      exact hA
    rcases hA_delta with ⟨E, X, hE01, ⟨hXcol, _⟩, rfl⟩
    have hmem : E * X ∈ kNoisyClassicalChannel (simplex n) k l :=
      ⟨E, X, hE01, fun j ↦ ⟨fun r ↦ hXcol.1 r j, hXcol.2 j⟩, rfl⟩
    have hsim := canSimulate_kNoisyClassical_kNoisyQuantum (subset_refl (simplex n)) k l hk hl hmem
    refine convexHull_min (fun B hB ↦ ?_)
      (convex_convexHull ℝ (quantumChannel n k l)) hsim
    apply subset_convexHull ℝ
    rcases hB with ⟨P, ρ, hP, hρ, rfl⟩
    exact ⟨P, ρ, hP, fun j ↦ (hρ j).1, rfl⟩

end

end Papers.arxiv_2101_10985
