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

public import Papers.arxiv_2101_10985.Defs
public import Papers.arxiv_2101_10985.NoiselessSimulation

import PaperLib.Analysis.Matrix.AscendingWeyl
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partial Replacer and Partial Depolarization Quantum Channels

Formalizes Subsection 3.1 (``) in Péter E. Frenkel,
*Classical simulations of communication channels* (`arXiv:2101.10985v4`), including the
communication channel induced by a CPTP map, the isometric upper-left embedding, the replacer and
partial replacer channels, the Doolittle–Chitambar signalling-dimension lower bound
(`\eqref{dcbounds}`), and Proposition 3.3(1)–(3) for partial replacer and partial depolarization
channels.

## Main declarations
- `Papers.arxiv_2101_10985.channelOfCPTP`:
  communication channel afforded by a quantum channel (CPTP map).
- `Papers.arxiv_2101_10985.embedUpperLeft`,
  `Papers.arxiv_2101_10985.replacerChannel`,
  `Papers.arxiv_2101_10985.partialReplacerChannel`,
  `Papers.arxiv_2101_10985.partialDepolChannel`:
  CPTP linear maps and quantum-channel proofs from Subsection 3.1.
- `Papers.arxiv_2101_10985.le_signDim_partialReplacerChannel`:
  signalling-dimension lower bound `⌈(1 - δ) m + δ⌉ ≤ signDim N_ρ(δ)` (`\eqref{dcbounds}`).
- `Papers.arxiv_2101_10985.signDim_partialReplacerChannel_eq`,
  `Papers.arxiv_2101_10985.channelEquiv_partialDepolChannel_deltaClassical`,
  `Papers.arxiv_2101_10985.signDim_partialDepolChannel`:
  Proposition 3.3(1)–(3) (``).

## Source correspondence
- `channelOfCPTP`, `embedUpperLeft`, `replacerChannel`, `partialReplacerChannel`,
  `partialDepolChannel`, `le_signDim_partialReplacerChannel`,
  `signDim_partialReplacerChannel_eq`, `channelEquiv_partialDepolChannel_deltaClassical`,
  `signDim_partialDepolChannel`:
  `main.tex`, Subsection 3.1 (``, lines 393–420).

## Formalization Notes
None.
-/

namespace Papers.arxiv_2101_10985

open scoped BigOperators Matrix ComplexOrder

public section

/-- The communication channel afforded by a quantum channel (CPTP map) `Φ : M_m(ℂ) → M_n(ℂ)`,
consisting of all matrices `(Re tr (E_i Φ(σ_j)))` for POVMs `E` and density matrices `σ_j`. -/
@[expose] def channelOfCPTP {m n : ℕ}
    (Φ : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) : Channel :=
  fun k l ↦ {A | ∃ (E : Fin k → Matrix (Fin n) (Fin n) ℂ)
      (σ : Fin l → Matrix (Fin m) (Fin m) ℂ),
    Matrix.IsPOVM E ∧ (∀ j, (σ j).IsDensityMatrix) ∧
    A = Matrix.of fun i j ↦ Complex.re (Matrix.trace (E i * Φ (σ j)))}

/-- Definitional expansion of `channelOfCPTP`. -/
theorem channelOfCPTP_def {m n : ℕ}
    (Φ : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) (k l : ℕ) :
    channelOfCPTP Φ k l = {A | ∃ (E : Fin k → Matrix (Fin n) (Fin n) ℂ)
      (σ : Fin l → Matrix (Fin m) (Fin m) ℂ),
    Matrix.IsPOVM E ∧ (∀ j, (σ j).IsDensityMatrix) ∧
    A = Matrix.of fun i j ↦ Complex.re (Matrix.trace (E i * Φ (σ j)))} := rfl

/-- Membership in `channelOfCPTP`. -/
@[simp]
theorem mem_channelOfCPTP_iff {m n k l : ℕ}
    {Φ : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ}
    {A : Matrix (Fin k) (Fin l) ℝ} :
    A ∈ channelOfCPTP Φ k l ↔ ∃ (E : Fin k → Matrix (Fin n) (Fin n) ℂ)
      (σ : Fin l → Matrix (Fin m) (Fin m) ℂ),
    Matrix.IsPOVM E ∧ (∀ j, (σ j).IsDensityMatrix) ∧
    A = Matrix.of fun i j ↦ Complex.re (Matrix.trace (E i * Φ (σ j))) := Iff.rfl

/-- Isometric upper-left embedding `M_m(ℂ) → M_n(ℂ)` for `m ≤ n`. -/
@[expose] noncomputable def embedUpperLeft {m n : ℕ} (_hmn : m ≤ n) :
    Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  Matrix.unitaryChannel
    (Matrix.of fun (i : Fin n) (j : Fin m) ↦ if i.1 = j.1 then (1 : ℂ) else 0)

/-- Entrywise evaluation of `embedUpperLeft`. -/
theorem embedUpperLeft_apply {m n : ℕ} (hmn : m ≤ n) (X : Matrix (Fin m) (Fin m) ℂ)
    (i j : Fin n) :
    embedUpperLeft hmn X i j =
      if hi : i.1 < m then if hj : j.1 < m then X ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0 := by
  let W : Matrix (Fin n) (Fin m) ℂ := Matrix.of fun i j ↦ if i.1 = j.1 then (1 : ℂ) else 0
  change (W * X * Wᴴ) i j = _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.of_apply]
  by_cases hi : i.1 < m
  · simp only [hi, ↓reduceDIte]
    by_cases hj : j.1 < m
    · simp only [hj, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j.1, hj⟩]
      · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
        · simp
        · intro k _ hk
          have hne : i.1 ≠ k.1 := fun h ↦ hk (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx
        have hne : j.1 ≠ x.1 := fun h ↦ hx (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hj, ↓reduceDIte]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hne : j.1 ≠ x.1 := fun h ↦ hj (h ▸ x.isLt)
      simp [hne]
  · simp only [hi, ↓reduceDIte]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hsum : (∑ k : Fin m, (if i.1 = k.1 then (1 : ℂ) else 0) * X k x) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have hne : i.1 ≠ k.1 := fun h ↦ hi (h ▸ k.isLt)
        simp [hne]
    rw [hsum, zero_mul]

/-- At `m = n`, `embedUpperLeft le_rfl` is the identity map. -/
theorem embedUpperLeft_self {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    embedUpperLeft (le_refl n) X = X := by
  ext i j
  rw [embedUpperLeft_apply]
  simp [i.isLt, j.isLt]

/-- `embedUpperLeft hmn` is a quantum channel (CPTP map). -/
theorem isQuantumChannel_embedUpperLeft {m n : ℕ} (hmn : m ≤ n) :
    Matrix.IsQuantumChannel (embedUpperLeft hmn) := by
  refine Matrix.isQuantumChannel_unitaryChannel ?_
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Fin.castLE hmn i)]
  · by_cases hij : i = j
    · subst hij; simp
    · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      simp [hij, hne]
  · intro r _ hr
    have hne : r.1 ≠ i.1 := fun h ↦ hr (Fin.ext h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The replacer channel `N_ρ(X) = (tr X) • ρ`. -/
@[expose] def replacerChannel {m n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun X := X.trace • ρ
  map_add' X Y := by simp [Matrix.trace_add, add_smul]
  map_smul' c X := by simp [Matrix.trace_smul, smul_smul]

/-- Evaluation of `replacerChannel`. -/
@[simp]
theorem replacerChannel_apply {m n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ)
    (X : Matrix (Fin m) (Fin m) ℂ) :
    replacerChannel (m := m) ρ X = X.trace • ρ := rfl

/-- When `ρ` is a density matrix, `replacerChannel ρ` is a quantum channel (CPTP map). -/
theorem isQuantumChannel_replacerChannel {m n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ.IsDensityMatrix) :
    Matrix.IsQuantumChannel (replacerChannel (m := m) ρ) := by
  classical
  refine ⟨fun k X hX ↦ ?_, fun A ↦ ?_⟩
  · have hkr : Matrix.idTensorMap (Fin k) (replacerChannel (m := m) ρ) X =
        Matrix.kronecker (Matrix.partialTraceRight X) ρ := by
      ext ⟨a, i⟩ ⟨b, j⟩
      simp [Matrix.idTensorMap_apply, Matrix.partialTraceRight_apply, Matrix.trace,
        Matrix.diag_apply, Finset.sum_mul]
    rw [hkr]
    exact hX.partialTraceRight.kronecker hρ.posSemidef
  · rw [replacerChannel_apply, Matrix.trace_smul, hρ.trace, smul_eq_mul, mul_one]

/-- The partial replacer channel `N_ρ(δ)(X) = (1 - δ) embed(X) + δ (tr X) ρ`. -/
@[expose] noncomputable def partialReplacerChannel {m n : ℕ} (hmn : m ≤ n)
    (ρ : Matrix (Fin n) (Fin n) ℂ) (δ : ℝ) :
    Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  ((1 - δ : ℝ) : ℂ) • embedUpperLeft hmn + (δ : ℂ) • replacerChannel ρ

/-- Evaluation of `partialReplacerChannel`. -/
@[simp]
theorem partialReplacerChannel_apply {m n : ℕ} (hmn : m ≤ n)
    (ρ : Matrix (Fin n) (Fin n) ℂ) (δ : ℝ) (X : Matrix (Fin m) (Fin m) ℂ) :
    partialReplacerChannel hmn ρ δ X =
      ((1 - δ : ℝ) : ℂ) • embedUpperLeft hmn X + (δ : ℂ) • (X.trace • ρ) := rfl

/-- When `0 ≤ δ ≤ 1` and `ρ` is a density matrix, `partialReplacerChannel hmn ρ δ` is a quantum
channel (CPTP map). -/
theorem isQuantumChannel_partialReplacerChannel {m n : ℕ} (hmn : m ≤ n)
    {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.IsDensityMatrix)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Matrix.IsQuantumChannel (partialReplacerChannel hmn ρ δ) := by
  have h1 := isQuantumChannel_embedUpperLeft hmn
  have h2 := isQuantumChannel_replacerChannel (m := m) hρ
  refine ⟨fun k X hX ↦ ?_, fun A ↦ ?_⟩
  · have hdecomp : Matrix.idTensorMap (Fin k) (partialReplacerChannel hmn ρ δ) X =
        ((1 - δ : ℝ) • Matrix.idTensorMap (Fin k) (embedUpperLeft hmn) X) +
          (δ • Matrix.idTensorMap (Fin k) (replacerChannel ρ) X) := by
      ext p q
      simp [partialReplacerChannel, Matrix.idTensorMap_apply, RCLike.real_smul_eq_coe_mul]
    rw [hdecomp]
    exact ((h1.1 k hX).smul (sub_nonneg.mpr hδ1)).add ((h2.1 k hX).smul hδ0)
  · simp only [partialReplacerChannel_apply, Matrix.trace_add, Matrix.trace_smul,
      h1.2 A, smul_eq_mul, hρ.trace]
    push_cast
    ring

/-- The partial depolarization channel `N(δ)(X) = (1 - δ) X + (δ / n) (tr X) 1`. -/
@[expose] noncomputable def partialDepolChannel (n : ℕ) (δ : ℝ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  partialReplacerChannel (le_refl n) ((n : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)) δ

/-- Evaluation of `partialDepolChannel`. -/
@[simp]
theorem partialDepolChannel_apply (n : ℕ) (δ : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) :
    partialDepolChannel n δ X =
      ((1 - δ : ℝ) : ℂ) • X +
        (δ : ℂ) • (X.trace • ((n : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ))) := by
  simp only [partialDepolChannel, partialReplacerChannel_apply, embedUpperLeft_self]

/-- For `0 < n` and `0 ≤ δ ≤ 1`, `partialDepolChannel n δ` is a quantum channel (CPTP map). -/
theorem isQuantumChannel_partialDepolChannel {n : ℕ} (hn : 0 < n) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Matrix.IsQuantumChannel (partialDepolChannel n δ) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact isQuantumChannel_partialReplacerChannel (le_refl n)
    (by simpa [Fintype.card_fin] using
      Matrix.isDensityMatrix_inv_card_smul_one (m := Fin n) (𝕜 := ℂ))
    hδ0 hδ1

private lemma sum_rowMax_le_of_mem_convexHull_classical {d k l : ℕ} (hl : 0 < l)
    {A : Matrix (Fin k) (Fin l) ℝ} (hA : A ∈ convexHull ℝ (classicalChannel d k l)) :
    ∑ i : Fin k, Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hl))
      (fun j ↦ A i j) ≤ (d : ℝ) := by
  classical
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  let f : Matrix (Fin k) (Fin l) ℝ → ℝ := fun M ↦
    ∑ i : Fin k, Finset.univ.sup' Finset.univ_nonempty (fun j ↦ M i j)
  let Q : Set (Matrix (Fin k) (Fin l) ℝ) := {M | f M ≤ (d : ℝ)}
  have hQ_conv : Convex ℝ Q := by
    intro M₁ hM₁ M₂ hM₂ a b ha hb hab
    change f (a • M₁ + b • M₂) ≤ (d : ℝ)
    have hf_conv : f (a • M₁ + b • M₂) ≤ a * f M₁ + b * f M₂ := by
      calc f (a • M₁ + b • M₂)
          ≤ ∑ i : Fin k,
              (a * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ M₁ i j) +
                b * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ M₂ i j)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [Finset.sup'_le_iff]
            intro j _
            have h1 := Finset.le_sup' (fun j' ↦ M₁ i j') (Finset.mem_univ j)
            have h2 := Finset.le_sup' (fun j' ↦ M₂ i j') (Finset.mem_univ j)
            simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
        _ = a * f M₁ + b * f M₂ := by
            simp only [f, Finset.sum_add_distrib, Finset.mul_sum]
    calc f (a • M₁ + b • M₂)
        ≤ a * f M₁ + b * f M₂ := hf_conv
      _ ≤ a * (d : ℝ) + b * (d : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hM₁ ha) (mul_le_mul_of_nonneg_left hM₂ hb)
      _ = (d : ℝ) := by rw [← add_mul, hab, one_mul]
  have hsub : classicalChannel d k l ⊆ Q := by
    rintro B ⟨hB01, R, hR_card, hR_zero⟩
    change ∑ i : Fin k, Finset.univ.sup' Finset.univ_nonempty (fun j ↦ B i j) ≤ (d : ℝ)
    have hzero : ∀ i ∉ R, Finset.univ.sup' Finset.univ_nonempty (fun j ↦ B i j) = 0 :=
      fun i hi ↦ by
        apply le_antisymm
        · rw [Finset.sup'_le_iff]
          intro j _
          exact le_of_eq (hR_zero i hi j)
        · exact (hR_zero i hi ⟨0, hl⟩) ▸
            Finset.le_sup' (fun j ↦ B i j) (Finset.mem_univ ⟨0, hl⟩)
    rw [← Finset.sum_subset (Finset.subset_univ R) fun i _ hi ↦ hzero i hi]
    calc ∑ i ∈ R, Finset.univ.sup' Finset.univ_nonempty (fun j ↦ B i j)
        ≤ ∑ _ ∈ R, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Finset.sup'_le_iff]
          exact fun j _ ↦ hB01.1.le_one i j
      _ = (R.card : ℝ) := by simp
      _ ≤ (d : ℝ) := by exact_mod_cast hR_card
  exact convexHull_min hsub hQ_conv hA

/-- **Doolittle–Chitambar signalling-dimension lower bound** (`\eqref{dcbounds}`): for `0 < m ≤ n`,
`0 ≤ δ ≤ 1`, and any density matrix `ρ : M_n(ℂ)`,
`⌈(1 - δ) m + δ⌉ ≤ signDim (channelOfCPTP N_ρ(δ))`. -/
theorem le_signDim_partialReplacerChannel {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.IsDensityMatrix)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Nat.ceil ((1 - δ) * (m : ℝ) + δ) ≤
      signDim (channelOfCPTP (partialReplacerChannel hmn ρ δ)) := by
  classical
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  let Q₀ : Fin m → Matrix (Fin n) (Fin n) ℂ := fun r ↦
    Matrix.single (Fin.castLE hmn r) (Fin.castLE hmn r) (1 : ℂ)
  let Q : Fin (m + 1) → Matrix (Fin n) (Fin n) ℂ := fun i ↦
    if hi : i.1 < m then Q₀ ⟨i.1, hi⟩ else 1 - ∑ r : Fin m, Q₀ r
  have hsumQ₀ : (∑ r : Fin m, Q₀ r) =
      Matrix.diagonal fun a : Fin n ↦ if a.1 < m then (1 : ℂ) else 0 := by
    ext a b
    simp only [Matrix.sum_apply, Q₀, Matrix.single_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      by_cases ha : a.1 < m
      · simp only [ha, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨a.1, ha⟩]
        · simp
        · intro r _ hr
          have hne : (Fin.castLE hmn r : Fin n) ≠ a := fun h ↦ hr (Fin.ext (Fin.mk.inj h))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [ha, ↓reduceIte]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hne : (Fin.castLE hmn r : Fin n) ≠ a := fun h ↦ ha (h ▸ r.isLt)
        simp [hne]
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases har : Fin.castLE hmn r = a
      · simp [har, hab]
      · simp [har]
  have hQ_povm : Matrix.IsPOVM Q := by
    rw [Matrix.isPOVM_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases hi : i.1 < m
      · simp only [Q, hi, ↓reduceDIte, Q₀]
        have hdiag : Matrix.single (Fin.castLE hmn (⟨i.1, hi⟩ : Fin m))
            (Fin.castLE hmn (⟨i.1, hi⟩ : Fin m)) (1 : ℂ) =
            Matrix.diagonal fun a : Fin n ↦
              if a = Fin.castLE hmn ⟨i.1, hi⟩ then (1 : ℂ) else 0 := by
          ext a b
          simp only [Matrix.single_apply, Matrix.diagonal_apply]
          by_cases hab : a = b <;> by_cases ha : a = Fin.castLE hmn ⟨i.1, hi⟩ <;>
            simp_all [eq_comm]
        rw [hdiag]
        exact Matrix.PosSemidef.diagonal fun a ↦ by split_ifs <;> norm_num
      · simp only [Q, hi, ↓reduceDIte, hsumQ₀]
        have hdiag : (1 : Matrix (Fin n) (Fin n) ℂ) -
            Matrix.diagonal (fun a : Fin n ↦ if a.1 < m then (1 : ℂ) else 0) =
            Matrix.diagonal fun a : Fin n ↦ if a.1 < m then (0 : ℂ) else 1 := by
          ext a b
          simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
          by_cases hab : a = b <;> split_ifs <;> simp_all
        rw [hdiag]
        exact Matrix.PosSemidef.diagonal fun a ↦ by split_ifs <;> norm_num
    · rw [Fin.sum_univ_castSucc]
      have hsub : (∑ r : Fin m, Q r.castSucc) = ∑ r : Fin m, Q₀ r :=
        Finset.sum_congr rfl fun r _ ↦ by simp [Q, r.isLt]
      have hlast : Q (Fin.last m) = 1 - ∑ r : Fin m, Q₀ r := by simp [Q]
      rw [hsub, hlast, add_sub_cancel]
  let σ : Fin m → Matrix (Fin m) (Fin m) ℂ := fun j ↦ Matrix.single j j (1 : ℂ)
  have hσ_dm : ∀ j : Fin m, (σ j).IsDensityMatrix := fun j ↦ by
    rw [Matrix.isDensityMatrix_iff]
    have hdiag : σ j = Matrix.diagonal fun r : Fin m ↦ if r = j then (1 : ℂ) else 0 := by
      ext a b
      simp only [σ, Matrix.single_apply, Matrix.diagonal_apply]
      by_cases hab : a = b <;> by_cases ha : a = j <;> simp_all [eq_comm]
    refine ⟨hdiag ▸ Matrix.PosSemidef.diagonal fun r ↦ by split_ifs <;> norm_num, ?_⟩
    rw [hdiag, Matrix.trace_diagonal]
    simp
  have hembed_σ : ∀ j : Fin m, embedUpperLeft hmn (σ j) = Q₀ j := fun j ↦ by
    ext a b
    rw [embedUpperLeft_apply]
    simp only [Q₀, σ, Matrix.single_apply]
    by_cases ha : a.1 < m
    · by_cases hb : b.1 < m
      · simp only [ha, hb, ↓reduceDIte]
        by_cases hja : Fin.castLE hmn j = a <;> by_cases hjb : Fin.castLE hmn j = b <;>
          simp_all [Fin.ext_iff]
      · simp only [ha, hb, ↓reduceDIte]
        have hne : Fin.castLE hmn j ≠ b := fun h ↦ hb (h ▸ j.isLt)
        simp [hne]
    · simp only [ha, ↓reduceDIte]
      have hne : Fin.castLE hmn j ≠ a := fun h ↦ ha (h ▸ j.isLt)
      simp [hne]
  obtain ⟨A, hA_mem, hsum_A⟩ :
      ∃ A ∈ channelOfCPTP (partialReplacerChannel hmn ρ δ) (m + 1) m,
        (1 - δ) * (m : ℝ) + δ ≤
          ∑ i : Fin (m + 1), Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A i j) := by
    let A : Matrix (Fin (m + 1)) (Fin m) ℝ :=
      Matrix.of fun i j ↦ Complex.re (Matrix.trace (Q i * partialReplacerChannel hmn ρ δ (σ j)))
    refine ⟨A, ⟨Q, σ, hQ_povm, hσ_dm, rfl⟩, ?_⟩
    have htr_Q₀ : ∀ r j : Fin m,
        Complex.re (Matrix.trace (Q₀ r * partialReplacerChannel hmn ρ δ (σ j))) =
          (if r = j then 1 - δ else 0) +
            δ * Complex.re (ρ (Fin.castLE hmn r) (Fin.castLE hmn r)) := by
      intro r j
      rw [partialReplacerChannel_apply, hembed_σ j, (hσ_dm j).trace, one_smul,
        Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul]
      have htr1 : Matrix.trace (Q₀ r * Q₀ j) = if r = j then (1 : ℂ) else 0 := by
        simp only [Q₀, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
        by_cases hrj : r = j
        · subst hrj
          rw [Finset.sum_eq_single (Fin.castLE hmn r)]
          · simp
          · intro x _ hx
            simp [hx.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hne : (Fin.castLE hmn r : Fin n) ≠ Fin.castLE hmn j :=
            fun h ↦ hrj (Fin.ext (Fin.mk.inj h))
          rw [Finset.sum_eq_zero fun x _ ↦ ?_, ite_eq_right_iff.mpr fun h ↦ absurd h hrj]
          by_cases hxr : Fin.castLE hmn r = x
          · subst hxr
            simp [hne.symm]
          · simp [hxr]
      have htr2 : Matrix.trace (Q₀ r * ρ) = ρ (Fin.castLE hmn r) (Fin.castLE hmn r) := by
        simp only [Q₀, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single (Fin.castLE hmn r)]
        · simp
        · intro x _ hx
          simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [htr1, htr2]
      split_ifs <;> simp
    have htr_last :
        Complex.re (Matrix.trace (Q (Fin.last m) *
            partialReplacerChannel hmn ρ δ (σ ⟨0, hm⟩))) =
          δ * (1 - ∑ r : Fin m, Complex.re (ρ (Fin.castLE hmn r) (Fin.castLE hmn r))) := by
      have hQlast : Q (Fin.last m) = 1 - ∑ r : Fin m, Q₀ r := by simp [Q]
      rw [hQlast, sub_mul, one_mul, Finset.sum_mul, Matrix.trace_sub, Matrix.trace_sum,
        Complex.sub_re, Complex.re_sum]
      have htr_tot :
          Complex.re (Matrix.trace (partialReplacerChannel hmn ρ δ (σ ⟨0, hm⟩))) = 1 := by
        rw [(isQuantumChannel_partialReplacerChannel hmn hρ hδ0 hδ1).2 (σ ⟨0, hm⟩),
          (hσ_dm ⟨0, hm⟩).trace, Complex.one_re]
      have hsum_r :
          (∑ r : Fin m,
              Complex.re (Matrix.trace (Q₀ r * partialReplacerChannel hmn ρ δ (σ ⟨0, hm⟩)))) =
            (1 - δ) + δ * ∑ r : Fin m, Complex.re (ρ (Fin.castLE hmn r) (Fin.castLE hmn r)) := by
        simp only [htr_Q₀, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
      linarith
    rw [Fin.sum_univ_castSucc]
    have hhead : ∑ r : Fin m, A r.castSucc r ≤
        ∑ r : Fin m, Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A r.castSucc j) := by
      refine Finset.sum_le_sum fun r _ ↦ ?_
      apply Finset.le_sup' (fun j ↦ A r.castSucc j)
      exact Finset.mem_univ r
    have htail : A (Fin.last m) ⟨0, hm⟩ ≤
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A (Fin.last m) j) := by
      apply Finset.le_sup' (fun j ↦ A (Fin.last m) j)
      exact Finset.mem_univ (⟨0, hm⟩ : Fin m)
    have hhead_eq : (∑ r : Fin m, A r.castSucc r) =
        (m : ℝ) * (1 - δ) +
          δ * ∑ r : Fin m, Complex.re (ρ (Fin.castLE hmn r) (Fin.castLE hmn r)) := by
      have hterm : ∀ r : Fin m, A r.castSucc r =
          (1 - δ) + δ * Complex.re (ρ (Fin.castLE hmn r) (Fin.castLE hmn r)) := fun r ↦ by
        simp only [A, Matrix.of_apply, Q, r.isLt, ↓reduceDIte, Fin.val_castSucc]
        simpa using htr_Q₀ r r
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have htail_eq : A (Fin.last m) ⟨0, hm⟩ =
        δ * (1 - ∑ r : Fin m, Complex.re (ρ (Fin.castLE hmn r) (Fin.castLE hmn r))) := htr_last
    linarith
  have hnot_sim : ∀ d' : ℕ, 0 < d' → d' < Nat.ceil ((1 - δ) * (m : ℝ) + δ) →
      ¬ CanSimulate (channelOfCPTP (partialReplacerChannel hmn ρ δ)) (classicalChannel d') := by
    intro d' _ hd' hsim
    have hA_hull := hsim (m + 1) m (Nat.succ_pos m) hm hA_mem
    have hrow := sum_rowMax_le_of_mem_convexHull_classical hm hA_hull
    have hlt_real : (d' : ℝ) < (1 - δ) * (m : ℝ) + δ := Nat.lt_ceil.mp hd'
    linarith
  have hex : ∃ d₀ : ℕ, 0 < d₀ ∧
      CanSimulate (channelOfCPTP (partialReplacerChannel hmn ρ δ)) (classicalChannel d₀) := by
    refine ⟨n, hm.trans_le hmn, fun k l hk hl B hB ↦ ?_⟩
    rcases hB with ⟨E, σ', hE, hσ', rfl⟩
    have hqc :
        (Matrix.of fun i j ↦
          Complex.re (Matrix.trace (E i * partialReplacerChannel hmn ρ δ (σ' j)))) ∈
            quantumChannel n k l :=
      ⟨E, fun j ↦ partialReplacerChannel hmn ρ δ (σ' j), hE,
        fun j ↦ (isQuantumChannel_partialReplacerChannel hmn hρ hδ0 hδ1).isDensityMatrix (hσ' j),
        rfl⟩
    exact (channelEquiv_quantum_classical n).1 k l hk hl hqc
  exact le_signDim hex hnot_sim

/-- **Proposition 3.3(1)** (``): for `m = n`, `0 < n`, `0 ≤ δ ≤ 1`, and a density
matrix `ρ : M_n(ℂ)` with ascending eigenvalues `μ₁ ≤ ... ≤ μₙ`, if
`δ (μ₁ + ... + μᵣ) ≥ C(r, d) / C(n, d)` holds for all `d ≤ r ≤ n - 1` where
`d = ⌈(1 - δ) n + δ⌉`, then `signDim (channelOfCPTP (partialReplacerChannel le_rfl ρ δ)) = d`. -/
theorem signDim_partialReplacerChannel_eq {n : ℕ} (hn : 0 < n)
    {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.IsDensityMatrix)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hcond : ∀ r : ℕ, Nat.ceil ((1 - δ) * (n : ℝ) + δ) ≤ r → r ≤ n - 1 →
      ((r.choose (Nat.ceil ((1 - δ) * (n : ℝ) + δ)) : ℝ) /
        (n.choose (Nat.ceil ((1 - δ) * (n : ℝ) + δ)) : ℝ)) ≤
        δ * ∑ m : Fin n with m.1 < r,
          hρ.isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm m)) :
    signDim (channelOfCPTP (partialReplacerChannel (le_refl n) ρ δ)) =
      Nat.ceil ((1 - δ) * (n : ℝ) + δ) := by
  classical
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let d := Nat.ceil ((1 - δ) * (n : ℝ) + δ)
  have hd_pos : 0 < d := by
    rw [Nat.lt_ceil, Nat.cast_zero]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hd_le_n : d ≤ n := by
    rw [Nat.ceil_le]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  let K : Set (Fin n → ℝ) := {ξ ∈ simplex n |
    ∀ S : Finset (Fin n), ((S.card.choose d : ℝ) / (n.choose d : ℝ)) ≤ ∑ m ∈ S, ξ m}
  have hK_conv : Convex ℝ K := by
    intro ξ hξ η hη a b ha hb hab
    refine ⟨convex_simplex n hξ.1 hη.1 ha hb hab, fun S ↦ ?_⟩
    have hξS := hξ.2 S
    have hηS := hη.2 S
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc ((S.card.choose d : ℝ) / (n.choose d : ℝ))
        = (a + b) * ((S.card.choose d : ℝ) / (n.choose d : ℝ)) := by rw [hab, one_mul]
      _ = a * ((S.card.choose d : ℝ) / (n.choose d : ℝ)) +
            b * ((S.card.choose d : ℝ) / (n.choose d : ℝ)) := by ring
      _ ≤ a * ∑ m ∈ S, ξ m + b * ∑ m ∈ S, η m :=
          add_le_add (mul_le_mul_of_nonneg_left hξS ha) (mul_le_mul_of_nonneg_left hηS hb)
  have hK_perm : IsPermInvariant K := by
    intro π ξ hξ
    refine ⟨isPermInvariant_simplex n π ξ hξ.1, fun S ↦ ?_⟩
    have hcard : (S.image π).card = S.card := Finset.card_image_of_injective S π.injective
    have hS := hξ.2 (S.image π)
    rw [hcard, Finset.sum_image (fun a _ b _ h ↦ π.injective h)] at hS
    exact hS
  have hK_sub : K ⊆ simplex n := fun _ h ↦ h.1
  have hsub_K : ∀ k l, 0 < k → 0 < l →
      channelOfCPTP (partialReplacerChannel (le_refl n) ρ δ) k l ⊆
        kNoisyQuantumChannel K k l := by
    intro k l _ _ A hA
    rcases hA with ⟨E, σ, hE, hσ, rfl⟩
    refine ⟨E, fun j ↦ partialReplacerChannel (le_refl n) ρ δ (σ j), hE, fun j ↦ ?_, rfl⟩
    have hdm : (partialReplacerChannel (le_refl n) ρ δ (σ j)).IsDensityMatrix :=
      (isQuantumChannel_partialReplacerChannel (le_refl n) hρ hδ0 hδ1).isDensityMatrix (hσ j)
    rw [isKNoisyDensityMatrix_iff_of_isPermInvariant hK_perm]
    let μ' : Fin n → ℝ := fun m ↦
      hdm.isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm m)
    have hμ'_mono : Monotone μ' := fun a b hab ↦
      hdm.isHermitian.eigenvaluesInc_mono (Fin.le_def.mpr (by simpa using hab))
    have hμ'_simp : μ' ∈ simplex n := by
      refine ⟨fun m ↦ hdm.posSemidef.eigenvaluesInc_nonneg _, ?_⟩
      have htr : Complex.re (partialReplacerChannel (le_refl n) ρ δ (σ j)).trace = 1 := hdm.re_trace
      rw [← htr, hdm.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
      let e : Fin n ≃ Fin (Fintype.card (Fin n)) :=
        (finCongr (Fintype.card_fin n).symm).trans Fin.revPerm
      refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans
        (Equiv.sum_comp (e.trans (Fintype.equivOfCardEq (by simp)))
          fun r ↦ hdm.isHermitian.eigenvalues r)
      simp only [μ', Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues, e,
        Equiv.trans_apply, Equiv.symm_apply_apply, Fin.revPerm_apply, finCongr_apply]
    have hWeyl : ∀ m : Fin n,
        δ * hρ.isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm m) ≤ μ' m := by
      intro m
      let A₁ : Matrix (Fin n) (Fin n) ℂ := ((1 - δ : ℝ) : ℂ) • σ j
      let B₁ : Matrix (Fin n) (Fin n) ℂ := (δ : ℂ) • ρ
      have hA₁ : A₁.PosSemidef :=
        (hσ j).posSemidef.smul (RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr hδ1))
      have hB₁_herm : B₁.IsHermitian := hρ.isHermitian.real_smul δ
      have hsum_eq : B₁ + A₁ = partialReplacerChannel (le_refl n) ρ δ (σ j) := by
        simp only [A₁, B₁, partialReplacerChannel_apply, embedUpperLeft_self, (hσ j).trace,
          one_smul, add_comm]
      have hBA_herm : (B₁ + A₁).IsHermitian := by rw [hsum_eq]; exact hdm.isHermitian
      have hle := hB₁_herm.le_eigenvaluesInc_add hA₁.isHermitian hBA_herm
        (Fin.cast (Fintype.card_fin n).symm m) ⟨0, Fintype.card_pos⟩ (Fin.zero_le _)
      have hA₁_0 : 0 ≤ hA₁.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩ :=
        hA₁.eigenvaluesInc_nonneg _
      have hB₁_eq : hB₁_herm.eigenvaluesInc ⟨(Fin.cast (Fintype.card_fin n).symm m).1 -
          (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin n))).1, by
            have := (Fin.cast (Fintype.card_fin n).symm m).2; omega⟩ =
          δ * hρ.isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm m) := by
        have hidx : (⟨(Fin.cast (Fintype.card_fin n).symm m).1 -
            (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin n))).1, by
              have := (Fin.cast (Fintype.card_fin n).symm m).2; omega⟩ :
            Fin (Fintype.card (Fin n))) = Fin.cast (Fintype.card_fin n).symm m := by
          ext; simp
        rw [hidx]
        exact hρ.isHermitian.eigenvaluesInc_real_smul_of_nonneg hδ0 hB₁_herm _
      have hBA_eq : hBA_herm.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm m) = μ' m := by
        rw [Matrix.IsHermitian.eigenvaluesInc_congr hsum_eq hBA_herm hdm.isHermitian]
      linarith
    refine ⟨hdm, hμ'_simp, fun S ↦ ?_⟩
    refine le_trans ?_ (monotone_prefixSum_le_sum hμ'_mono S)
    by_cases hdr : d ≤ S.card
    · by_cases hrn : S.card ≤ n - 1
      · refine (hcond S.card hdr hrn).trans ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun m _ ↦ hWeyl m
      · have hSn : S.card = n := by
          have := S.card_le_univ
          simp only [Fintype.card_fin] at this
          omega
        rw [hSn, div_self (by exact_mod_cast (Nat.choose_pos hd_le_n).ne')]
        have hfilt : (Finset.univ.filter fun m : Fin n ↦ m.1 < n) = Finset.univ := by
          ext m; simp
        rw [hfilt, hμ'_simp.2]
    · have hlt : S.card < d := lt_of_not_ge hdr
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_div]
      exact Finset.sum_nonneg fun m _ ↦ hμ'_simp.1 m
  have hsim_d : CanSimulate (channelOfCPTP (partialReplacerChannel (le_refl n) ρ δ))
      (classicalChannel d) := by
    have hK_sim : CanSimulate (kNoisyQuantumChannel K) (classicalChannel d) := by
      rw [canSimulate_kNoisyQuantum_classical_iff hn hd_pos hK_conv hK_perm hK_sub]
      intro μ hμ_mem _hμ_mono r hdr hrn
      let R : Finset (Fin n) := Finset.univ.filter fun m : Fin n ↦ m.1 < r
      have hR_card : R.card = r := by
        have hbij := Finset.card_bij (s := R) (t := Finset.range r) (fun m _ ↦ m.1)
          (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hm).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hrn⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
        simpa using hbij
      have hR := hμ_mem.2 R
      rwa [hR_card] at hR
    intro k l hk hl A hA
    exact hK_sim k l hk hl (hsub_K k l hk hl hA)
  exact le_antisymm (signDim_le hd_pos hsim_d)
    (le_signDim_partialReplacerChannel hn (le_refl n) hρ hδ0 hδ1)

/-- **Proposition 3.3(2)** (``): for `0 < n` and `0 ≤ δ ≤ 1`, the partial
depolarization channel `partialDepolChannel n δ` is equivalent to `deltaClassicalChannel n δ`. -/
theorem channelEquiv_partialDepolChannel_deltaClassical {n : ℕ} (hn : 0 < n)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ChannelEquiv (channelOfCPTP (partialDepolChannel n δ)) (deltaClassicalChannel n δ) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hfwd :
      CanSimulate (channelOfCPTP (partialDepolChannel n δ)) (deltaClassicalChannel n δ) := by
    have hsub : ∀ k l, 0 < k → 0 < l →
        channelOfCPTP (partialDepolChannel n δ) k l ⊆ deltaQuantumChannel n δ k l := by
      intro k l _ _ A hA
      rcases hA with ⟨E, σ, hE, hσ, rfl⟩
      refine ⟨E, fun j ↦ partialDepolChannel n δ (σ j), hE, fun j ↦ ?_, rfl⟩
      have hdm : (partialDepolChannel n δ (σ j)).IsDensityMatrix :=
        (isQuantumChannel_partialDepolChannel hn hδ0 hδ1).isDensityMatrix (hσ j)
      rw [isKNoisyDensityMatrix_iff_of_isPermInvariant (isPermInvariant_deltaSimplex n δ)]
      refine ⟨hdm, ⟨fun m ↦ hdm.posSemidef.eigenvaluesInc_nonneg _, ?_⟩, fun m ↦ ?_⟩
      · have htr : Complex.re (partialDepolChannel n δ (σ j)).trace = 1 := hdm.re_trace
        rw [← htr, hdm.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
        let e : Fin n ≃ Fin (Fintype.card (Fin n)) :=
          (finCongr (Fintype.card_fin n).symm).trans Fin.revPerm
        refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans
          (Equiv.sum_comp (e.trans (Fintype.equivOfCardEq (by simp)))
            fun r ↦ hdm.isHermitian.eigenvalues r)
        simp only [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues, e,
          Equiv.trans_apply, Equiv.symm_apply_apply, Fin.revPerm_apply, finCongr_apply,
          Function.comp_apply]
      · have haff_eq : (((δ / (n : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
            ((1 - δ : ℝ) : ℂ) • σ j) = partialDepolChannel n δ (σ j) := by
          ext a b
          simp [partialDepolChannel_apply, (hσ j).trace, RCLike.real_smul_eq_coe_mul,
            div_eq_mul_inv, add_comm]; ring
        have haff_herm : (((δ / (n : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
            ((1 - δ : ℝ) : ℂ) • σ j).IsHermitian := by
          rw [haff_eq]; exact hdm.isHermitian
        have heig2 := (hσ j).isHermitian.eigenvaluesInc_smul_one_add_of_nonneg (δ / (n : ℝ))
          (sub_nonneg.mpr hδ1) haff_herm (Fin.cast (Fintype.card_fin n).symm m)
        rw [Matrix.IsHermitian.eigenvaluesInc_congr haff_eq haff_herm hdm.isHermitian] at heig2
        simp only [Function.comp_apply]
        rw [heig2]
        have hnn : 0 ≤ (1 - δ) * (hσ j).isHermitian.eigenvaluesInc
            (Fin.cast (Fintype.card_fin n).symm m) :=
          mul_nonneg (sub_nonneg.mpr hδ1) ((hσ j).posSemidef.eigenvaluesInc_nonneg _)
        linarith
    exact fun k l hk hl A hA ↦
      (channelEquiv_deltaQuantum_deltaClassical hn hδ0 hδ1).1 k l hk hl (hsub k l hk hl hA)
  have hbwd :
      CanSimulate (deltaClassicalChannel n δ) (channelOfCPTP (partialDepolChannel n δ)) := by
    intro k l hk hl A hA
    apply subset_convexHull ℝ
    rcases hA with ⟨E, X, hE01, ⟨hXcol, s, hX⟩, rfl⟩
    let P : Fin k → Matrix (Fin n) (Fin n) ℂ := fun i ↦
      Matrix.diagonal fun r : Fin n ↦ ((E i r : ℝ) : ℂ)
    have hP : Matrix.IsPOVM P := by
      rw [Matrix.isPOVM_iff]
      refine ⟨fun i ↦ Matrix.PosSemidef.diagonal fun r ↦
          RCLike.ofReal_nonneg.mpr (hE01.1.1 i r), ?_⟩
      ext r₁ r₂
      simp only [P, Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with hr
      · subst hr; norm_cast; exact hE01.1.2 r₁
      · simp
    let σ : Fin l → Matrix (Fin n) (Fin n) ℂ := fun j ↦
      Matrix.diagonal fun r : Fin n ↦ if r = s j then (1 : ℂ) else 0
    have hσ : ∀ j, (σ j).IsDensityMatrix := fun j ↦ by
      rw [Matrix.isDensityMatrix_iff]
      refine ⟨Matrix.PosSemidef.diagonal fun r ↦ by split_ifs <;> norm_num, ?_⟩
      simp [σ, Matrix.trace_diagonal]
    refine ⟨P, σ, hP, hσ, ?_⟩
    ext i j
    have hdepol_σ : partialDepolChannel n δ (σ j) =
        Matrix.diagonal fun r : Fin n ↦ ((X r j : ℝ) : ℂ) := by
      rw [partialDepolChannel_apply, (hσ j).trace, one_smul]
      ext a b
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply,
        σ, RCLike.real_smul_eq_coe_mul, smul_eq_mul]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, hX a j]
        by_cases ha : a = s j
        · simp only [ha, ↓reduceIte]
          push_cast
          field_simp [hn0]
          ring
        · simp only [ha, ↓reduceIte, mul_zero, zero_add]
          push_cast
          field_simp [hn0]
      · simp [hab]
    simp only [Matrix.of_apply, Matrix.mul_apply, hdepol_σ, P, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hmul : (((E i r : ℝ) : ℂ) * ((X r j : ℝ) : ℂ)) = (((E i r * X r j : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hmul, Complex.ofReal_re]
  exact ⟨hfwd, hbwd⟩

/-- **Proposition 3.3(3)** (``): for `0 < n` and `0 ≤ δ ≤ 1`,
`signDim (channelOfCPTP (partialDepolChannel n δ)) = ⌈(1 - δ) n + δ⌉`. -/
theorem signDim_partialDepolChannel {n : ℕ} (hn : 0 < n)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    signDim (channelOfCPTP (partialDepolChannel n δ)) = Nat.ceil ((1 - δ) * (n : ℝ) + δ) := by
  rw [signDim_eq_of_channelEquiv (channelEquiv_partialDepolChannel_deltaClassical hn hδ0 hδ1)]
  exact signDim_deltaClassicalChannel hn hδ0 hδ1

end

end Papers.arxiv_2101_10985
