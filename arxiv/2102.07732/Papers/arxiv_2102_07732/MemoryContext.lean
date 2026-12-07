module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Mitra, Gautam Sharma, Sibasish
   Ghosh, "Information leak and incompatibility of physical context: A modified approach",
   arXiv:2102.07732 (v3), https://arxiv.org/abs/2102.07732, DOI:
   https://doi.org/10.1103/PhysRevA.104.032225. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07732.ModifiedIPC

/-!
# Incompatibility of Physical Context in the Presence of Memory

This module formalizes the memory-assisted sequential measurement analysis in Section IV
(Equations (29)–(32) and unnumbered displays) of Mitra, Sharma, and Ghosh (`arXiv:2102.07732v3`)
under standard Lean axioms.

## Main declarations

- **Sequential setup**: `memPostState₁`, `memPostState₂`, `memInstrument`, `memCondProb`,
  `memCondState₁`, `memCondState₂`, and `memMarginalState₁`.
- **Original IPC with memory (Eqs. (29)–(30))**: `angeloMemoryInfoContent`, `oldIPCMemory`,
  `oldIPC_sub_oldIPCMemory_eq`, `oldIPC_le_oldIPCMemory`, and `oldIPCMemory_nonneg`.
- **Product-state factorization and modified memory IPC (Eq. (31))**:
  `tensorIdRight_luedersInstrument_eq_kronecker`, `memCondState₁_eq_kronecker_of_pos`,
  `memCondState₂_eq_kronecker_of_pos`, `modifiedIPCMemory`, `modifiedIPCMemory_eq_holevo_sub`,
  `modifiedIPCMemory_nonneg`, the weighted repair `modifiedIPCMemory_eq`, and unweighted
  counterexamples `exists_unweighted_memory_incompatibility_ne` and
  `exists_unweighted_memory_condState_ne`.
- **Memory monotonicity and duality (Eq. (32))**: `sharpModifiedIPC_sub_modifiedIPCMemory_eq`,
  `modifiedIPCMemory_le_sharpModifiedIPC`, `modifiedIPCMemory_eq_zero_of_commute`, and
  `oldIPC_sub_oldIPCMemory_eq_neg_modified`.
-/

public section

noncomputable section

open QuantumInformation Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Papers.arxiv_2102_07732

/-! ### Section IV.A: Memory-Assisted Sequential Measurements -/

section MemorySetup

/-- Tracing out the left subsystem of a bipartite density matrix yields a density matrix on the
right subsystem. -/
theorem isDensityMatrix_partialTraceLeft {m n : Type*} [Fintype m] [Fintype n]
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.IsDensityMatrix) :
    ρ.partialTraceLeft.IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨hρ.posSemidef.partialTraceLeft, ?_⟩
  rw [Matrix.trace_partialTraceLeft, hρ.trace]

/-- Tracing out the right subsystem of a bipartite density matrix yields a density matrix on the
left subsystem. -/
theorem isDensityMatrix_partialTraceRight {m n : Type*} [Fintype m] [Fintype n]
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.IsDensityMatrix) :
    ρ.partialTraceRight.IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨hρ.posSemidef.partialTraceRight, ?_⟩
  rw [Matrix.trace_partialTraceRight, hρ.trace]

/-- Bipartite post-measurement state `ρ_{AM} = (N_X ⊗ id_M)(σ_{in,M})` after Alice measures `X` on
the left subsystem. -/
def memPostState₁ {Ω n n_M : Type*} [Fintype Ω] [Fintype n] [DecidableEq n]
    (X : Ω → Matrix n n ℂ) (σ_in_M : Matrix (n × n_M) (n × n_M) ℂ) :
    Matrix (n × n_M) (n × n_M) ℂ :=
  tensorIdRight n_M (luedersChannel X) σ_in_M

theorem memPostState₁_def {Ω n n_M : Type*} [Fintype Ω] [Fintype n] [DecidableEq n]
    (X : Ω → Matrix n n ℂ) (σ_in_M : Matrix (n × n_M) (n × n_M) ℂ) :
    memPostState₁ X σ_in_M = tensorIdRight n_M (luedersChannel X) σ_in_M := by rfl

@[simp, grind =]
theorem memPostState₁_apply {Ω n n_M : Type*} [Fintype Ω] [Fintype n] [DecidableEq n]
    (X : Ω → Matrix n n ℂ) (σ_in_M : Matrix (n × n_M) (n × n_M) ℂ) (p q : n × n_M) :
    memPostState₁ X σ_in_M p q =
      luedersChannel X (Matrix.of fun i j ↦ σ_in_M (i, p.2) (j, q.2)) p.1 q.1 := by
  rw [memPostState₁_def, tensorIdRight_apply]

/-- Tracing out the memory `n_M` from `memPostState₁ X σ_in_M` yields Alice's marginal
post-measurement state `oldContextPostState₁ X σ_in_M.partialTraceRight`. -/
theorem partialTraceRight_memPostState₁ {Ω n n_M : Type*} [Fintype Ω] [Fintype n] [DecidableEq n]
    [Fintype n_M] (X : Ω → Matrix n n ℂ) (σ_in_M : Matrix (n × n_M) (n × n_M) ℂ) :
    (memPostState₁ X σ_in_M).partialTraceRight =
      luedersChannel X σ_in_M.partialTraceRight := by
  rw [memPostState₁_def, partialTraceRight_tensorIdRight]

/-- For a sharp observable `X`, Alice's measurement leaves the memory marginal unchanged. -/
theorem partialTraceLeft_memPostState₁ {Ω n n_M : Type*} [Fintype Ω] [Fintype n] [DecidableEq n]
    {X : Ω → Matrix n n ℂ} (hX : IsSharpObservable X)
    (σ_in_M : Matrix (n × n_M) (n × n_M) ℂ) :
    (memPostState₁ X σ_in_M).partialTraceLeft = σ_in_M.partialTraceLeft := by
  rw [memPostState₁_def]
  exact hX.isQuantumChannel_luedersChannel.partialTraceLeft_tensorIdRight n_M σ_in_M

theorem isDensityMatrix_memPostState₁ {Ω n n_M : Type*} [Fintype Ω] [Fintype n] [DecidableEq n]
    [Fintype n_M] {X : Ω → Matrix n n ℂ} (hX : IsSharpObservable X)
    {σ_in_M : Matrix (n × n_M) (n × n_M) ℂ} (hσ : σ_in_M.IsDensityMatrix) :
    (memPostState₁ X σ_in_M).IsDensityMatrix := by
  rw [memPostState₁_def]
  exact (hX.isQuantumChannel_luedersChannel.tensorIdRight n_M).isDensityMatrix hσ

/-- Bipartite post-measurement state `ρ_{A'M} = (N_Y ⊗ id_M)(ρ_{AM})` after Eve subsequently
measures `Y` on the left subsystem. -/
def memPostState₂ {Ω₁ Ω₂ n n_M : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype n] [DecidableEq n]
    (X : Ω₁ → Matrix n n ℂ) (Y : Ω₂ → Matrix n n ℂ)
    (σ_in_M : Matrix (n × n_M) (n × n_M) ℂ) : Matrix (n × n_M) (n × n_M) ℂ :=
  tensorIdRight n_M (luedersChannel Y) (memPostState₁ X σ_in_M)

theorem memPostState₂_def {Ω₁ Ω₂ n n_M : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype n]
    [DecidableEq n] (X : Ω₁ → Matrix n n ℂ) (Y : Ω₂ → Matrix n n ℂ)
    (σ_in_M : Matrix (n × n_M) (n × n_M) ℂ) :
    memPostState₂ X Y σ_in_M =
      tensorIdRight n_M (luedersChannel Y) (memPostState₁ X σ_in_M) := by rfl

@[simp, grind =]
theorem memPostState₂_apply {Ω₁ Ω₂ n n_M : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype n]
    [DecidableEq n] (X : Ω₁ → Matrix n n ℂ) (Y : Ω₂ → Matrix n n ℂ)
    (σ_in_M : Matrix (n × n_M) (n × n_M) ℂ) (p q : n × n_M) :
    memPostState₂ X Y σ_in_M p q =
      luedersChannel Y
        (Matrix.of fun i j ↦ memPostState₁ X σ_in_M (i, p.2) (j, q.2)) p.1 q.1 := by
  rw [memPostState₂_def, tensorIdRight_apply]

/-- Tracing out the memory `n_M` from `memPostState₂ X Y σ_in_M` yields Eve's marginal
post-measurement state `luedersChannel Y (luedersChannel X σ_in_M.partialTraceRight)`. -/
theorem partialTraceRight_memPostState₂ {Ω₁ Ω₂ n n_M : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [Fintype n] [DecidableEq n] [Fintype n_M] (X : Ω₁ → Matrix n n ℂ)
    (Y : Ω₂ → Matrix n n ℂ) (σ_in_M : Matrix (n × n_M) (n × n_M) ℂ) :
    (memPostState₂ X Y σ_in_M).partialTraceRight =
      luedersChannel Y (luedersChannel X σ_in_M.partialTraceRight) := by
  rw [memPostState₂_def, partialTraceRight_tensorIdRight, partialTraceRight_memPostState₁]

/-- For a sharp observable `Y`, Eve's measurement on the left subsystem preserves the memory
marginal of `memPostState₁ X σ_in_M`. -/
theorem partialTraceLeft_memPostState₂ {Ω₁ Ω₂ n n_M : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [Fintype n] [DecidableEq n] (X : Ω₁ → Matrix n n ℂ)
    {Y : Ω₂ → Matrix n n ℂ} (hY : IsSharpObservable Y)
    (σ_in_M : Matrix (n × n_M) (n × n_M) ℂ) :
    (memPostState₂ X Y σ_in_M).partialTraceLeft = (memPostState₁ X σ_in_M).partialTraceLeft := by
  rw [memPostState₂_def]
  exact hY.isQuantumChannel_luedersChannel.partialTraceLeft_tensorIdRight n_M
    (memPostState₁ X σ_in_M)

theorem isDensityMatrix_memPostState₂ {Ω₁ Ω₂ n n_M : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [Fintype n] [DecidableEq n] [Fintype n_M] {X : Ω₁ → Matrix n n ℂ} (hX : IsSharpObservable X)
    {Y : Ω₂ → Matrix n n ℂ} (hY : IsSharpObservable Y)
    {σ_in_M : Matrix (n × n_M) (n × n_M) ℂ} (hσ : σ_in_M.IsDensityMatrix) :
    (memPostState₂ X Y σ_in_M).IsDensityMatrix := by
  rw [memPostState₂_def]
  exact (hY.isQuantumChannel_luedersChannel.tensorIdRight n_M).isDensityMatrix
    (isDensityMatrix_memPostState₁ hX hσ)

/-- Memory-coupled Lüders instrument `x ↦ (luedersInstrument X x) ⊗ id_{n_M}` acting on the left
subsystem while leaving memory `n_M` invariant. -/
def memInstrument {Ω n : Type*} [Fintype n] [DecidableEq n]
    (X : Ω → Matrix n n ℂ) (n_M : Type*) :
    Ω → (Matrix (n × n_M) (n × n_M) ℂ →ₗ[ℂ] Matrix (n × n_M) (n × n_M) ℂ) :=
  fun x ↦ tensorIdRight n_M (luedersInstrument X x)

theorem memInstrument_def {Ω n : Type*} [Fintype n] [DecidableEq n]
    (X : Ω → Matrix n n ℂ) (n_M : Type*) :
    memInstrument X n_M = fun x ↦ tensorIdRight n_M (luedersInstrument X x) := by rfl

@[simp, grind =]
theorem memInstrument_apply {Ω n : Type*} [Fintype n] [DecidableEq n]
    (X : Ω → Matrix n n ℂ) (n_M : Type*) (x : Ω) :
    memInstrument X n_M x = tensorIdRight n_M (luedersInstrument X x) := by rfl

/-- The average channel of `memInstrument X n_M` equals `tensorIdRight n_M (luedersChannel X)`. -/
theorem instrumentChannel_memInstrument {Ω n n_M : Type*} [Fintype Ω] [Fintype n] [DecidableEq n]
    (X : Ω → Matrix n n ℂ) :
    instrumentChannel (memInstrument X n_M) = tensorIdRight n_M (luedersChannel X) := by
  have hlc : instrumentChannel (luedersInstrument X) = luedersChannel X := by
    rw [luedersChannel_def, naimarkParentChannel_def, luedersInstrument_def]
  ext M p q
  simp only [instrumentChannel_apply, Matrix.sum_apply, memInstrument_apply, tensorIdRight_apply,
    ← hlc]

theorem instrumentChannel_memInstrument_apply {Ω n n_M : Type*} [Fintype Ω] [Fintype n]
    [DecidableEq n] (X : Ω → Matrix n n ℂ) (σ_in_M : Matrix (n × n_M) (n × n_M) ℂ) :
    instrumentChannel (memInstrument X n_M) σ_in_M = memPostState₁ X σ_in_M := by
  rw [instrumentChannel_memInstrument, memPostState₁_def]

/-- For any sharp observable `X`, `memInstrument X n_M` is a quantum instrument on `n × n_M`. -/
theorem isQuantumInstrument_memInstrument {Ω n n_M : Type*} [Fintype Ω] [Fintype n]
    [DecidableEq n] [Fintype n_M] {X : Ω → Matrix n n ℂ} (hX : IsSharpObservable X) :
    IsQuantumInstrument (memInstrument X n_M) := by
  rw [isQuantumInstrument_iff]
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [memInstrument_apply]
    exact (hX.isCompatibleInstrument_luedersInstrument.isQuantumInstrument.isCPMap
      x).tensorIdRight n_M
  · rw [instrumentChannel_memInstrument]
    exact hX.isQuantumChannel_luedersChannel.tensorIdRight n_M

/-- Outcome probability `p_x` of measuring `X` on the left subsystem of `σ_{in,M}`. -/
def memCondProb {Ω n n_M : Type*} [Fintype n] [DecidableEq n] [Fintype n_M]
    (X : Ω → Matrix n n ℂ) (σ_in_M : Matrix (n × n_M) (n × n_M) ℂ) (x : Ω) : ℝ :=
  instrumentProb (memInstrument X n_M) σ_in_M x

theorem memCondProb_def {Ω n n_M : Type*} [Fintype n] [DecidableEq n] [Fintype n_M]
    (X : Ω → Matrix n n ℂ) (σ_in_M : Matrix (n × n_M) (n × n_M) ℂ) :
    memCondProb X σ_in_M = fun x ↦ instrumentProb (memInstrument X n_M) σ_in_M x := by rfl

@[simp, grind =]
theorem memCondProb_apply {Ω n n_M : Type*} [Fintype n] [DecidableEq n] [Fintype n_M]
    (X : Ω → Matrix n n ℂ) (σ_in_M : Matrix (n × n_M) (n × n_M) ℂ) (x : Ω) :
    memCondProb X σ_in_M x = instrumentProb (memInstrument X n_M) σ_in_M x := by rfl

/-- The memory-coupled outcome probability equals the outcome probability on the left marginal
`σ_{in,M}.partialTraceRight`. -/
theorem memCondProb_eq_instrumentProb {Ω n n_M : Type*} [Fintype n] [DecidableEq n] [Fintype n_M]
    (X : Ω → Matrix n n ℂ) (σ_in_M : Matrix (n × n_M) (n × n_M) ℂ) (x : Ω) :
    memCondProb X σ_in_M x =
      instrumentProb (luedersInstrument X) σ_in_M.partialTraceRight x := by
  rw [memCondProb_apply, instrumentProb_apply, memInstrument_apply,
    ← Matrix.trace_partialTraceRight, partialTraceRight_tensorIdRight, instrumentProb_apply]

/-- For a sharp observable `X`, `memCondProb X σ_in_M x = Re Tr(σ_{in,A} X_x)`. -/
theorem memCondProb_eq {Ω n n_M : Type*} [Fintype Ω] [Fintype n] [DecidableEq n] [Fintype n_M]
    {X : Ω → Matrix n n ℂ} (hX : IsSharpObservable X)
    (σ_in_M : Matrix (n × n_M) (n × n_M) ℂ) (x : Ω) :
    memCondProb X σ_in_M x = (σ_in_M.partialTraceRight * X x).trace.re := by
  rw [memCondProb_eq_instrumentProb, instrumentProb_luedersInstrument_eq_re_trace_mul hX]

theorem memCondProb_nonneg {Ω n n_M : Type*} [Fintype Ω] [Fintype n] [DecidableEq n] [Fintype n_M]
    {X : Ω → Matrix n n ℂ} (hX : IsSharpObservable X)
    {σ_in_M : Matrix (n × n_M) (n × n_M) ℂ} (hσ : σ_in_M.PosSemidef) (x : Ω) :
    0 ≤ memCondProb X σ_in_M x :=
  instrumentProb_nonneg ((isQuantumInstrument_memInstrument hX).isCPMap x) hσ

theorem memCondProb_sum_eq_one {Ω n n_M : Type*} [Fintype Ω] [Fintype n] [DecidableEq n]
    [Fintype n_M] {X : Ω → Matrix n n ℂ} (hX : IsSharpObservable X)
    {σ_in_M : Matrix (n × n_M) (n × n_M) ℂ} (hσ : σ_in_M.IsDensityMatrix) :
    ∑ x, memCondProb X σ_in_M x = 1 :=
  instrumentProb_sum_eq_one (isQuantumInstrument_memInstrument hX) hσ

/-- Conditional bipartite state `ρ^x_{AM}` after Alice obtains outcome `x` on the left subsystem
(totalized to the maximally mixed state when `p_x = 0`). -/
def memCondState₁ {Ω n n_M : Type*} [Fintype n] [DecidableEq n] [Fintype n_M] [DecidableEq n_M]
    (X : Ω → Matrix n n ℂ) (σ_in_M : Matrix (n × n_M) (n × n_M) ℂ) (x : Ω) :
    Matrix (n × n_M) (n × n_M) ℂ :=
  instrumentCondState (memInstrument X n_M) σ_in_M x

theorem memCondState₁_def {Ω n n_M : Type*} [Fintype n] [DecidableEq n] [Fintype n_M]
    [DecidableEq n_M] (X : Ω → Matrix n n ℂ) (σ_in_M : Matrix (n × n_M) (n × n_M) ℂ) :
    memCondState₁ X σ_in_M = fun x ↦ instrumentCondState (memInstrument X n_M) σ_in_M x := by rfl

@[simp, grind =]
theorem memCondState₁_apply {Ω n n_M : Type*} [Fintype n] [DecidableEq n] [Fintype n_M]
    [DecidableEq n_M] (X : Ω → Matrix n n ℂ) (σ_in_M : Matrix (n × n_M) (n × n_M) ℂ) (x : Ω) :
    memCondState₁ X σ_in_M x = instrumentCondState (memInstrument X n_M) σ_in_M x := by rfl

theorem memCondState₁_pos_apply {Ω n n_M : Type*} [Fintype n] [DecidableEq n] [Fintype n_M]
    [DecidableEq n_M] {X : Ω → Matrix n n ℂ} {σ_in_M : Matrix (n × n_M) (n × n_M) ℂ} {x : Ω}
    (hpos : 0 < memCondProb X σ_in_M x) :
    memCondState₁ X σ_in_M x =
      (memCondProb X σ_in_M x)⁻¹ • tensorIdRight n_M (luedersInstrument X x) σ_in_M := by
  rw [memCondProb_apply, instrumentProb_apply] at hpos
  rw [memCondState₁_apply, instrumentCondState_pos_apply hpos, memCondProb_apply,
    instrumentProb_apply, memInstrument_apply]

theorem memCondState₁_zero_apply {Ω n n_M : Type*} [Fintype n] [DecidableEq n] [Fintype n_M]
    [DecidableEq n_M] {X : Ω → Matrix n n ℂ} {σ_in_M : Matrix (n × n_M) (n × n_M) ℂ} {x : Ω}
    (hzero : memCondProb X σ_in_M x = 0) :
    memCondState₁ X σ_in_M x =
      (Fintype.card (n × n_M) : ℝ)⁻¹ • (1 : Matrix (n × n_M) (n × n_M) ℂ) := by
  rw [memCondProb_apply, instrumentProb_apply] at hzero
  rw [memCondState₁_apply, instrumentCondState_zero_apply hzero]

theorem isDensityMatrix_memCondState₁ {Ω n n_M : Type*} [Fintype Ω] [Fintype n] [DecidableEq n]
    [Fintype n_M] [DecidableEq n_M] {X : Ω → Matrix n n ℂ} (hX : IsSharpObservable X)
    {σ_in_M : Matrix (n × n_M) (n × n_M) ℂ} (hσ : σ_in_M.IsDensityMatrix) (x : Ω) :
    (memCondState₁ X σ_in_M x).IsDensityMatrix := by
  have : Nonempty (n × n_M) := hσ.nonempty
  rw [memCondState₁_apply]
  exact isDensityMatrix_instrumentCondState
    ((isQuantumInstrument_memInstrument hX).isCPMap x) hσ.posSemidef

theorem sum_memCondProb_smul_memCondState₁ {Ω n n_M : Type*} [Fintype Ω] [Fintype n]
    [DecidableEq n] [Fintype n_M] [DecidableEq n_M] {X : Ω → Matrix n n ℂ}
    (hX : IsSharpObservable X) {σ_in_M : Matrix (n × n_M) (n × n_M) ℂ}
    (hσ : σ_in_M.IsDensityMatrix) :
    ∑ x, memCondProb X σ_in_M x • memCondState₁ X σ_in_M x = memPostState₁ X σ_in_M := by
  simp_rw [memCondProb_apply, memCondState₁_apply]
  rw [sum_instrumentProb_smul_instrumentCondState (isQuantumInstrument_memInstrument hX) hσ,
    instrumentChannel_memInstrument_apply]

/-- Conditional bipartite state `ρ^x_{A'M} = (N_Y ⊗ id_M)(ρ^x_{AM})` after Eve measures `Y`. -/
def memCondState₂ {Ω₁ Ω₂ n n_M : Type*} [Fintype Ω₂] [Fintype n] [DecidableEq n]
    [Fintype n_M] [DecidableEq n_M] (X : Ω₁ → Matrix n n ℂ) (Y : Ω₂ → Matrix n n ℂ)
    (σ_in_M : Matrix (n × n_M) (n × n_M) ℂ) (x : Ω₁) : Matrix (n × n_M) (n × n_M) ℂ :=
  tensorIdRight n_M (luedersChannel Y) (memCondState₁ X σ_in_M x)

theorem memCondState₂_def {Ω₁ Ω₂ n n_M : Type*} [Fintype Ω₂] [Fintype n] [DecidableEq n]
    [Fintype n_M] [DecidableEq n_M] (X : Ω₁ → Matrix n n ℂ) (Y : Ω₂ → Matrix n n ℂ)
    (σ_in_M : Matrix (n × n_M) (n × n_M) ℂ) :
    memCondState₂ X Y σ_in_M =
      fun x ↦ tensorIdRight n_M (luedersChannel Y) (memCondState₁ X σ_in_M x) := by rfl

@[simp, grind =]
theorem memCondState₂_apply {Ω₁ Ω₂ n n_M : Type*} [Fintype Ω₂] [Fintype n] [DecidableEq n]
    [Fintype n_M] [DecidableEq n_M] (X : Ω₁ → Matrix n n ℂ) (Y : Ω₂ → Matrix n n ℂ)
    (σ_in_M : Matrix (n × n_M) (n × n_M) ℂ) (x : Ω₁) :
    memCondState₂ X Y σ_in_M x =
      tensorIdRight n_M (luedersChannel Y) (memCondState₁ X σ_in_M x) := by rfl

theorem isDensityMatrix_memCondState₂ {Ω₁ Ω₂ n n_M : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [Fintype n] [DecidableEq n] [Fintype n_M] [DecidableEq n_M]
    {X : Ω₁ → Matrix n n ℂ} (hX : IsSharpObservable X)
    {Y : Ω₂ → Matrix n n ℂ} (hY : IsSharpObservable Y)
    {σ_in_M : Matrix (n × n_M) (n × n_M) ℂ} (hσ : σ_in_M.IsDensityMatrix) (x : Ω₁) :
    (memCondState₂ X Y σ_in_M x).IsDensityMatrix := by
  rw [memCondState₂_apply]
  exact (hY.isQuantumChannel_luedersChannel.tensorIdRight n_M).isDensityMatrix
    (isDensityMatrix_memCondState₁ hX hσ x)

theorem sum_memCondProb_smul_memCondState₂ {Ω₁ Ω₂ n n_M : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [Fintype n] [DecidableEq n] [Fintype n_M] [DecidableEq n_M]
    {X : Ω₁ → Matrix n n ℂ} (hX : IsSharpObservable X) (Y : Ω₂ → Matrix n n ℂ)
    {σ_in_M : Matrix (n × n_M) (n × n_M) ℂ} (hσ : σ_in_M.IsDensityMatrix) :
    ∑ x, memCondProb X σ_in_M x • memCondState₂ X Y σ_in_M x = memPostState₂ X Y σ_in_M := by
  simp_rw [memCondState₂_apply,
    ← (tensorIdRight n_M (luedersChannel Y)).map_smul_of_tower]
  rw [← map_sum, sum_memCondProb_smul_memCondState₁ hX hσ, memPostState₂_def]

/-- Conditional memory marginal `ρ^x_M = Tr_A[ρ^x_{AM}]` conditioned on Alice's outcome `x`. -/
def memMarginalState₁ {Ω n n_M : Type*} [Fintype n] [DecidableEq n] [Fintype n_M]
    [DecidableEq n_M] (X : Ω → Matrix n n ℂ) (σ_in_M : Matrix (n × n_M) (n × n_M) ℂ)
    (x : Ω) : Matrix n_M n_M ℂ :=
  (memCondState₁ X σ_in_M x).partialTraceLeft

theorem memMarginalState₁_def {Ω n n_M : Type*} [Fintype n] [DecidableEq n] [Fintype n_M]
    [DecidableEq n_M] (X : Ω → Matrix n n ℂ) (σ_in_M : Matrix (n × n_M) (n × n_M) ℂ) :
    memMarginalState₁ X σ_in_M = fun x ↦ (memCondState₁ X σ_in_M x).partialTraceLeft := by rfl

@[simp, grind =]
theorem memMarginalState₁_apply {Ω n n_M : Type*} [Fintype n] [DecidableEq n] [Fintype n_M]
    [DecidableEq n_M] (X : Ω → Matrix n n ℂ) (σ_in_M : Matrix (n × n_M) (n × n_M) ℂ)
    (x : Ω) :
    memMarginalState₁ X σ_in_M x = (memCondState₁ X σ_in_M x).partialTraceLeft := by rfl

theorem memMarginalState₁_pos_apply {Ω n n_M : Type*} [Fintype n] [DecidableEq n] [Fintype n_M]
    [DecidableEq n_M] {X : Ω → Matrix n n ℂ} {σ_in_M : Matrix (n × n_M) (n × n_M) ℂ} {x : Ω}
    (hpos : 0 < memCondProb X σ_in_M x) :
    memMarginalState₁ X σ_in_M x =
      (memCondProb X σ_in_M x)⁻¹ •
        (tensorIdRight n_M (luedersInstrument X x) σ_in_M).partialTraceLeft := by
  rw [memMarginalState₁_apply, memCondState₁_pos_apply hpos, Matrix.partialTraceLeft_smul]

theorem isDensityMatrix_memMarginalState₁ {Ω n n_M : Type*} [Fintype Ω] [Fintype n]
    [DecidableEq n] [Fintype n_M] [DecidableEq n_M] {X : Ω → Matrix n n ℂ}
    (hX : IsSharpObservable X) {σ_in_M : Matrix (n × n_M) (n × n_M) ℂ}
    (hσ : σ_in_M.IsDensityMatrix) (x : Ω) :
    (memMarginalState₁ X σ_in_M x).IsDensityMatrix := by
  rw [memMarginalState₁_apply]
  exact isDensityMatrix_partialTraceLeft (isDensityMatrix_memCondState₁ hX hσ x)

theorem sum_memCondProb_smul_memMarginalState₁ {Ω n n_M : Type*} [Fintype Ω] [Fintype n]
    [DecidableEq n] [Fintype n_M] [DecidableEq n_M] {X : Ω → Matrix n n ℂ}
    (hX : IsSharpObservable X) {σ_in_M : Matrix (n × n_M) (n × n_M) ℂ}
    (hσ : σ_in_M.IsDensityMatrix) :
    ∑ x, memCondProb X σ_in_M x • memMarginalState₁ X σ_in_M x = σ_in_M.partialTraceLeft := by
  have hsum := congrArg Matrix.partialTraceLeft (sum_memCondProb_smul_memCondState₁ hX hσ)
  rw [partialTraceLeft_memPostState₁ hX] at hsum
  rw [← hsum]
  ext m₁ m₂
  simp only [memMarginalState₁_apply, Matrix.partialTraceLeft_apply, Matrix.sum_apply,
    Matrix.smul_apply, Complex.real_smul, Finset.mul_sum]
  exact Finset.sum_comm

end MemorySetup

/-! ### Section IV.B: Angelo's Original IPC with Memory (Eqs. (29)–(30)) -/

section OldIPCMemory

/-- Memory-assisted Angelo information content `I^{mem}(ρ_{AM}) = ln d - S(A|M)_ρ`
(Sec. IV unnumbered displays). -/
def angeloMemoryInfoContent {n n_M : Type*} [Fintype n] [DecidableEq n]
    [Fintype n_M] [DecidableEq n_M] (ρ_AM : Matrix (n × n_M) (n × n_M) ℂ) : ℝ :=
  Real.log (Fintype.card n) - quantumConditionalEntropy ρ_AM

theorem angeloMemoryInfoContent_def {n n_M : Type*} [Fintype n] [DecidableEq n]
    [Fintype n_M] [DecidableEq n_M] (ρ_AM : Matrix (n × n_M) (n × n_M) ℂ) :
    angeloMemoryInfoContent ρ_AM = Real.log (Fintype.card n) - quantumConditionalEntropy ρ_AM :=
  by rfl

theorem angeloMemoryInfoContent_eq {n n_M : Type*} [Fintype n] [DecidableEq n]
    [Fintype n_M] [DecidableEq n_M] (ρ_AM : Matrix (n × n_M) (n × n_M) ℂ) :
    angeloMemoryInfoContent ρ_AM =
      Real.log (Fintype.card n) - ρ_AM.vonNeumannEntropy +
        ρ_AM.partialTraceLeft.vonNeumannEntropy := by
  rw [angeloMemoryInfoContent_def, quantumConditionalEntropy_def]
  ring

/-- Memory-assisted Angelo information content is nonnegative on every bipartite density matrix,
because `S(ρ_{AM}) ≤ S(ρ_A) + S(ρ_M)` and `S(ρ_A) ≤ ln d`. -/
theorem angeloMemoryInfoContent_nonneg_of_isDensityMatrix {n n_M : Type*} [Fintype n]
    [DecidableEq n] [Fintype n_M] [DecidableEq n_M]
    {ρ_AM : Matrix (n × n_M) (n × n_M) ℂ} (hρ : ρ_AM.IsDensityMatrix) :
    0 ≤ angeloMemoryInfoContent ρ_AM := by
  have hsub := hρ.posSemidef.vonNeumannEntropy_le_partialTraceRight_add_partialTraceLeft hρ.trace
  have hcard := (isDensityMatrix_partialTraceRight hρ).vonNeumannEntropy_le_log_card
  rw [angeloMemoryInfoContent_eq]
  linarith

/-- Original IPC in the presence of memory:
`oldIPCMemory σ_in_M X Y = S(ρ_{A'M}) - S(ρ_{AM})` (Eq. (29)). -/
def oldIPCMemory {Ω₁ Ω₂ n n_M : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype n] [DecidableEq n]
    [Fintype n_M] [DecidableEq n_M] (σ_in_M : Matrix (n × n_M) (n × n_M) ℂ)
    (X : Ω₁ → Matrix n n ℂ) (Y : Ω₂ → Matrix n n ℂ) : ℝ :=
  (memPostState₂ X Y σ_in_M).vonNeumannEntropy - (memPostState₁ X σ_in_M).vonNeumannEntropy

theorem oldIPCMemory_def {Ω₁ Ω₂ n n_M : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype n]
    [DecidableEq n] [Fintype n_M] [DecidableEq n_M]
    (σ_in_M : Matrix (n × n_M) (n × n_M) ℂ)
    (X : Ω₁ → Matrix n n ℂ) (Y : Ω₂ → Matrix n n ℂ) :
    oldIPCMemory σ_in_M X Y =
      (memPostState₂ X Y σ_in_M).vonNeumannEntropy -
        (memPostState₁ X σ_in_M).vonNeumannEntropy := by rfl

/-- When `Y` is sharp, the memory marginal `S(ρ_M)` cancels in `I_1^{mem} - I_2^{mem}`, yielding
`oldIPCMemory σ_in_M X Y = I^{mem}(ρ_{AM}) - I^{mem}(ρ_{A'M})` (Eq. (29)). -/
theorem oldIPCMemory_eq_sub_angeloMemoryInfoContent {Ω₁ Ω₂ n n_M : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n] [DecidableEq n] [Fintype n_M] [DecidableEq n_M]
    (σ_in_M : Matrix (n × n_M) (n × n_M) ℂ) (X : Ω₁ → Matrix n n ℂ)
    {Y : Ω₂ → Matrix n n ℂ} (hY : IsSharpObservable Y) :
    oldIPCMemory σ_in_M X Y =
      angeloMemoryInfoContent (memPostState₁ X σ_in_M) -
        angeloMemoryInfoContent (memPostState₂ X Y σ_in_M) := by
  rw [angeloMemoryInfoContent_eq, angeloMemoryInfoContent_eq,
    partialTraceLeft_memPostState₂ X hY σ_in_M, oldIPCMemory_def]
  ring

/-- **Equation (30)**: comparison between the memoryless and memory-assisted original IPC,
`oldIPC (σ_{in,M}.partialTraceRight) X Y - oldIPCMemory σ_{in,M} X Y =`
`I^{coh}(M ⟩ A') - I^{coh}(M ⟩ A)`. -/
theorem oldIPC_sub_oldIPCMemory_eq {Ω₁ Ω₂ n n_M : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [Fintype n] [DecidableEq n] [Fintype n_M] [DecidableEq n_M]
    (σ_in_M : Matrix (n × n_M) (n × n_M) ℂ)
    (X : Ω₁ → Matrix n n ℂ) (Y : Ω₂ → Matrix n n ℂ) :
    oldIPC σ_in_M.partialTraceRight X Y - oldIPCMemory σ_in_M X Y =
      coherentInformation (memPostState₂ X Y σ_in_M) -
        coherentInformation (memPostState₁ X σ_in_M) := by
  rw [oldIPC_eq_sub_vonNeumannEntropy, oldIPCMemory_def, coherentInformation_def,
    coherentInformation_def, partialTraceRight_memPostState₁, partialTraceRight_memPostState₂]
  ring

/-- **Equation (30) inequality**: by the coherent-information data processing inequality, Angelo's
original IPC cannot decrease in the presence of memory. -/
theorem oldIPC_le_oldIPCMemory {Ω₁ Ω₂ n n_M : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [Fintype n] [DecidableEq n] [Fintype n_M] [DecidableEq n_M]
    {σ_in_M : Matrix (n × n_M) (n × n_M) ℂ} (hσ : σ_in_M.IsDensityMatrix)
    {X : Ω₁ → Matrix n n ℂ} (hX : IsSharpObservable X)
    {Y : Ω₂ → Matrix n n ℂ} (hY : IsSharpObservable Y) :
    oldIPC σ_in_M.partialTraceRight X Y ≤ oldIPCMemory σ_in_M X Y := by
  rw [← sub_nonpos, oldIPC_sub_oldIPCMemory_eq, sub_nonpos, memPostState₂_def]
  exact hY.isQuantumChannel_luedersChannel.coherentInformation_tensorIdRight_le
    (isDensityMatrix_memPostState₁ hX hσ)

theorem oldIPCMemory_nonneg {Ω₁ Ω₂ n n_M : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [Fintype n] [DecidableEq n] [Fintype n_M] [DecidableEq n_M]
    {σ_in_M : Matrix (n × n_M) (n × n_M) ℂ} (hσ : σ_in_M.IsDensityMatrix)
    {X : Ω₁ → Matrix n n ℂ} (hX : IsSharpObservable X)
    {Y : Ω₂ → Matrix n n ℂ} (hY : IsSharpObservable Y) :
    0 ≤ oldIPCMemory σ_in_M X Y :=
  (oldIPC_nonneg_of_isSharpObservable (isDensityMatrix_partialTraceRight hσ) hX hY).trans
    (oldIPC_le_oldIPCMemory hσ hX hY)

end OldIPCMemory

/-! ### Section IV.C: Product-State Lemma and Repaired Modified Memory IPC (Eq. (31)) -/

section ModifiedIPCMemory

/-- **Product-state factorization**: for a rank-one sharp observable `X`, applying
`(luedersInstrument X x) ⊗ id_M` to any bipartite matrix `σ_{in,M}` produces the Kronecker product
`X x ⊗ₖ ((luedersInstrument X x ⊗ id_M)(σ_{in,M})).partialTraceLeft`. -/
theorem tensorIdRight_luedersInstrument_eq_kronecker {Ω n n_M : Type*} [Fintype Ω] [Fintype n]
    [DecidableEq n] {X : Ω → Matrix n n ℂ} (hX : IsRankOneSharpObservable X)
    (σ_in_M : Matrix (n × n_M) (n × n_M) ℂ) (x : Ω) :
    tensorIdRight n_M (luedersInstrument X x) σ_in_M =
      X x ⊗ₖ (tensorIdRight n_M (luedersInstrument X x) σ_in_M).partialTraceLeft := by
  have hblk (m₁ m₂ : n_M) (a₁ a₂ : n) :
      tensorIdRight n_M (luedersInstrument X x) σ_in_M (a₁, m₁) (a₂, m₂) =
        ((Matrix.of fun i j ↦ σ_in_M (i, m₁) (j, m₂)) * X x).trace * X x a₁ a₂ := by
    rw [tensorIdRight_apply, hX.isSharpObservable.luedersInstrument_apply, hX.mul_mul_self,
      Matrix.smul_apply, smul_eq_mul]
  have htrL (m₁ m₂ : n_M) :
      (tensorIdRight n_M (luedersInstrument X x) σ_in_M).partialTraceLeft m₁ m₂ =
        ((Matrix.of fun i j ↦ σ_in_M (i, m₁) (j, m₂)) * X x).trace := by
    rw [Matrix.partialTraceLeft_apply]
    simp_rw [hblk m₁ m₂, ← Finset.mul_sum]
    have htrX : ∑ i : n, X x i i = 1 := hX.trace_eq_one x
    rw [htrX, mul_one]
  ext ⟨a₁, m₁⟩ ⟨a₂, m₂⟩
  rw [kroneckerMap_apply, hblk m₁ m₂, htrL m₁ m₂, mul_comm]

/-- When `X` is rank-one sharp and outcome `x` has strictly positive probability, the conditional
bipartite state `memCondState₁ X σ_in_M x` factors as `X x ⊗ₖ memMarginalState₁ X σ_in_M x`. -/
theorem memCondState₁_eq_kronecker_of_pos {Ω n n_M : Type*} [Fintype Ω] [Fintype n]
    [DecidableEq n] [Fintype n_M] [DecidableEq n_M]
    {X : Ω → Matrix n n ℂ} (hX : IsRankOneSharpObservable X)
    {σ_in_M : Matrix (n × n_M) (n × n_M) ℂ} {x : Ω} (hpos : 0 < memCondProb X σ_in_M x) :
    memCondState₁ X σ_in_M x = X x ⊗ₖ memMarginalState₁ X σ_in_M x := by
  rw [memCondState₁_pos_apply hpos, tensorIdRight_luedersInstrument_eq_kronecker hX σ_in_M x,
    ← Matrix.kronecker_smul, ← Matrix.partialTraceLeft_smul, ← memCondState₁_pos_apply hpos,
    memMarginalState₁_apply]

/-- When `X` is rank-one sharp and `x` has positive probability, Eve's conditional state
`memCondState₂ X Y σ_in_M x` factors as `luedersChannel Y (X x) ⊗ₖ memMarginalState₁ X σ_in_M x`.
-/
theorem memCondState₂_eq_kronecker_of_pos {Ω₁ Ω₂ n n_M : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [Fintype n] [DecidableEq n] [Fintype n_M] [DecidableEq n_M]
    {X : Ω₁ → Matrix n n ℂ} (hX : IsRankOneSharpObservable X) (Y : Ω₂ → Matrix n n ℂ)
    {σ_in_M : Matrix (n × n_M) (n × n_M) ℂ} {x : Ω₁} (hpos : 0 < memCondProb X σ_in_M x) :
    memCondState₂ X Y σ_in_M x =
      luedersChannel Y (X x) ⊗ₖ memMarginalState₁ X σ_in_M x := by
  rw [memCondState₂_apply, memCondState₁_eq_kronecker_of_pos hX hpos, tensorIdRight_kronecker]

theorem vonNeumannEntropy_memCondState₁_of_pos {Ω n n_M : Type*} [Fintype Ω] [Fintype n]
    [DecidableEq n] [Fintype n_M] [DecidableEq n_M]
    {X : Ω → Matrix n n ℂ} (hX : IsRankOneSharpObservable X)
    {σ_in_M : Matrix (n × n_M) (n × n_M) ℂ} (hσ : σ_in_M.IsDensityMatrix) {x : Ω}
    (hpos : 0 < memCondProb X σ_in_M x) :
    (memCondState₁ X σ_in_M x).vonNeumannEntropy =
      (memMarginalState₁ X σ_in_M x).vonNeumannEntropy := by
  rw [memCondState₁_eq_kronecker_of_pos hX hpos,
    vonNeumannEntropy_kronecker_of_isDensityMatrix (hX.isDensityMatrix x)
      (isDensityMatrix_memMarginalState₁ hX.isSharpObservable hσ x),
    hX.vonNeumannEntropy_eq_zero x, zero_add]

theorem vonNeumannEntropy_memCondState₂_of_pos {Ω₁ Ω₂ n n_M : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [Fintype n] [DecidableEq n] [Fintype n_M] [DecidableEq n_M]
    {X : Ω₁ → Matrix n n ℂ} (hX : IsRankOneSharpObservable X)
    {Y : Ω₂ → Matrix n n ℂ} (hY : IsSharpObservable Y)
    {σ_in_M : Matrix (n × n_M) (n × n_M) ℂ} (hσ : σ_in_M.IsDensityMatrix) {x : Ω₁}
    (hpos : 0 < memCondProb X σ_in_M x) :
    (memCondState₂ X Y σ_in_M x).vonNeumannEntropy =
      (luedersChannel Y (X x)).vonNeumannEntropy +
        (memMarginalState₁ X σ_in_M x).vonNeumannEntropy := by
  rw [memCondState₂_eq_kronecker_of_pos hX Y hpos,
    vonNeumannEntropy_kronecker_of_isDensityMatrix
      (hY.isQuantumChannel_luedersChannel.isDensityMatrix (hX.isDensityMatrix x))
      (isDensityMatrix_memMarginalState₁ hX.isSharpObservable hσ x)]

theorem vonNeumannEntropy_memCondState₂_sub_memCondState₁_of_pos {Ω₁ Ω₂ n n_M : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n] [DecidableEq n] [Fintype n_M] [DecidableEq n_M]
    {X : Ω₁ → Matrix n n ℂ} (hX : IsRankOneSharpObservable X)
    {Y : Ω₂ → Matrix n n ℂ} (hY : IsSharpObservable Y)
    {σ_in_M : Matrix (n × n_M) (n × n_M) ℂ} (hσ : σ_in_M.IsDensityMatrix) {x : Ω₁}
    (hpos : 0 < memCondProb X σ_in_M x) :
    (memCondState₂ X Y σ_in_M x).vonNeumannEntropy -
        (memCondState₁ X σ_in_M x).vonNeumannEntropy =
      (luedersChannel Y (X x)).vonNeumannEntropy := by
  rw [vonNeumannEntropy_memCondState₂_of_pos hX hY hσ hpos,
    vonNeumannEntropy_memCondState₁_of_pos hX hσ hpos, add_sub_cancel_right]

/-- Outcome-wise conditional entropy difference identity, valid for every outcome `x` including
probability-zero outcomes. -/
theorem memCondProb_mul_vonNeumannEntropy_memCondState {Ω₁ Ω₂ n n_M : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n] [DecidableEq n] [Fintype n_M] [DecidableEq n_M]
    {X : Ω₁ → Matrix n n ℂ} (hX : IsRankOneSharpObservable X)
    {Y : Ω₂ → Matrix n n ℂ} (hY : IsSharpObservable Y)
    {σ_in_M : Matrix (n × n_M) (n × n_M) ℂ} (hσ : σ_in_M.IsDensityMatrix) (x : Ω₁) :
    memCondProb X σ_in_M x * (memCondState₂ X Y σ_in_M x).vonNeumannEntropy -
        memCondProb X σ_in_M x * (memCondState₁ X σ_in_M x).vonNeumannEntropy =
      memCondProb X σ_in_M x * (luedersChannel Y (X x)).vonNeumannEntropy := by
  by_cases h0 : memCondProb X σ_in_M x = 0
  · rw [h0]; ring
  · have hpos : 0 < memCondProb X σ_in_M x :=
      lt_of_le_of_ne (memCondProb_nonneg hX.isSharpObservable hσ.posSemidef x) (Ne.symm h0)
    rw [← mul_sub, vonNeumannEntropy_memCondState₂_sub_memCondState₁_of_pos hX hY hσ hpos]

/-- Modified IPC in the presence of memory, defined as the difference of tripartite conditional
mutual informations `I(C : A | M) - I(C : A' | M)` (Sec. IV unnumbered displays). -/
def modifiedIPCMemory {Ω₁ Ω₂ n n_M : Type*} [Fintype Ω₁] [DecidableEq Ω₁] [Fintype Ω₂]
    [Fintype n] [DecidableEq n] [Fintype n_M] [DecidableEq n_M]
    (σ_in_M : Matrix (n × n_M) (n × n_M) ℂ)
    (X : Ω₁ → Matrix n n ℂ) (Y : Ω₂ → Matrix n n ℂ) : ℝ :=
  quantumConditionalMutualInformation (cqState (memCondProb X σ_in_M) (memCondState₁ X σ_in_M)) -
    quantumConditionalMutualInformation
      (cqState (memCondProb X σ_in_M) (memCondState₂ X Y σ_in_M))

theorem modifiedIPCMemory_def {Ω₁ Ω₂ n n_M : Type*} [Fintype Ω₁] [DecidableEq Ω₁] [Fintype Ω₂]
    [Fintype n] [DecidableEq n] [Fintype n_M] [DecidableEq n_M]
    (σ_in_M : Matrix (n × n_M) (n × n_M) ℂ)
    (X : Ω₁ → Matrix n n ℂ) (Y : Ω₂ → Matrix n n ℂ) :
    modifiedIPCMemory σ_in_M X Y =
      quantumConditionalMutualInformation
          (cqState (memCondProb X σ_in_M) (memCondState₁ X σ_in_M)) -
        quantumConditionalMutualInformation
          (cqState (memCondProb X σ_in_M) (memCondState₂ X Y σ_in_M)) := by rfl

/-- Reduction of `modifiedIPCMemory` to the difference of bipartite Holevo quantities before and
after Eve's channel `luedersChannel Y ⊗ id_M`. -/
theorem modifiedIPCMemory_eq_holevo_sub {Ω₁ Ω₂ n n_M : Type*} [Fintype Ω₁] [DecidableEq Ω₁]
    [Fintype Ω₂] [Fintype n] [DecidableEq n] [Fintype n_M] [DecidableEq n_M]
    {σ_in_M : Matrix (n × n_M) (n × n_M) ℂ} (hσ : σ_in_M.IsDensityMatrix)
    {X : Ω₁ → Matrix n n ℂ} (hX : IsSharpObservable X)
    {Y : Ω₂ → Matrix n n ℂ} (hY : IsSharpObservable Y) :
    modifiedIPCMemory σ_in_M X Y =
      holevoQuantity (memCondProb X σ_in_M) (memCondState₁ X σ_in_M) -
        holevoQuantity (memCondProb X σ_in_M) (memCondState₂ X Y σ_in_M) := by
  have hHerm : ∀ x, (memCondState₁ X σ_in_M x).IsHermitian :=
    fun x ↦ (isDensityMatrix_memCondState₁ hX hσ x).isHermitian
  have hsub := quantumConditionalMutualInformation_cqState_sub_tensorIdRight
    hY.isQuantumChannel_luedersChannel (memCondProb X σ_in_M) hHerm
  have h2 (x : Ω₁) :
      tensorIdRight n_M (luedersChannel Y) (memCondState₁ X σ_in_M x) =
        memCondState₂ X Y σ_in_M x := by
    rw [memCondState₂_apply]
  have h2f :
      (fun x ↦ tensorIdRight n_M (luedersChannel Y) (memCondState₁ X σ_in_M x)) =
        memCondState₂ X Y σ_in_M :=
    funext h2
  rw [h2f] at hsub
  simp_rw [h2] at hsub
  rw [modifiedIPCMemory_def, hsub, holevoQuantity_def, holevoQuantity_def]
  ring

/-- Nonnegativity of `modifiedIPCMemory` for all sharp observables `X`, `Y` and bipartite density
matrices `σ_{in,M}`, by the Holevo data processing inequality for `(luedersChannel Y) ⊗ id_M`. -/
theorem modifiedIPCMemory_nonneg {Ω₁ Ω₂ n n_M : Type*} [Fintype Ω₁] [DecidableEq Ω₁]
    [Fintype Ω₂] [Fintype n] [DecidableEq n] [Fintype n_M] [DecidableEq n_M]
    {σ_in_M : Matrix (n × n_M) (n × n_M) ℂ} (hσ : σ_in_M.IsDensityMatrix)
    {X : Ω₁ → Matrix n n ℂ} (hX : IsSharpObservable X)
    {Y : Ω₂ → Matrix n n ℂ} (hY : IsSharpObservable Y) :
    0 ≤ modifiedIPCMemory σ_in_M X Y := by
  rw [modifiedIPCMemory_eq_holevo_sub hσ hX hY, sub_nonneg]
  have hchan := hY.isQuantumChannel_luedersChannel.tensorIdRight n_M
  have hdpi := hchan.holevoQuantity_le
    (fun x ↦ memCondProb_nonneg hX hσ.posSemidef x)
    (memCondProb_sum_eq_one hX hσ)
    (fun x ↦ isDensityMatrix_memCondState₁ hX hσ x)
  have h2 (x : Ω₁) :
      tensorIdRight n_M (luedersChannel Y) (memCondState₁ X σ_in_M x) =
        memCondState₂ X Y σ_in_M x := by
    rw [memCondState₂_apply]
  simp_rw [h2] at hdpi
  exact hdpi

/-- **Weighted repair of Equation (31)**: for a rank-one sharp observable `X` and sharp
observable `Y`,
`modifiedIPCMemory σ_{in,M} X Y = S(ρ_{AM}) - S(ρ_{A'M}) + ∑ x, p_x * S(N_Y(X_x))`. -/
theorem modifiedIPCMemory_eq {Ω₁ Ω₂ n n_M : Type*} [Fintype Ω₁] [DecidableEq Ω₁] [Fintype Ω₂]
    [Fintype n] [DecidableEq n] [Fintype n_M] [DecidableEq n_M]
    {σ_in_M : Matrix (n × n_M) (n × n_M) ℂ} (hσ : σ_in_M.IsDensityMatrix)
    {X : Ω₁ → Matrix n n ℂ} (hX : IsRankOneSharpObservable X)
    {Y : Ω₂ → Matrix n n ℂ} (hY : IsSharpObservable Y) :
    modifiedIPCMemory σ_in_M X Y =
      (memPostState₁ X σ_in_M).vonNeumannEntropy -
        (memPostState₂ X Y σ_in_M).vonNeumannEntropy +
        ∑ x, memCondProb X σ_in_M x * (luedersChannel Y (X x)).vonNeumannEntropy := by
  rw [modifiedIPCMemory_eq_holevo_sub hσ hX.isSharpObservable hY, holevoQuantity_def,
    holevoQuantity_def, sum_memCondProb_smul_memCondState₁ hX.isSharpObservable hσ,
    sum_memCondProb_smul_memCondState₂ hX.isSharpObservable Y hσ]
  have hsum :
      (∑ x, memCondProb X σ_in_M x * (memCondState₂ X Y σ_in_M x).vonNeumannEntropy) -
          ∑ x, memCondProb X σ_in_M x * (memCondState₁ X σ_in_M x).vonNeumannEntropy =
        ∑ x, memCondProb X σ_in_M x * (luedersChannel Y (X x)).vonNeumannEntropy := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦
      memCondProb_mul_vonNeumannEntropy_memCondState hX hY hσ x
  linarith

private lemma maxMixedProduct_mem_summary :
    let τ : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let σ_in_M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := τ ⊗ₖ τ
    σ_in_M.IsDensityMatrix ∧
      ((memPostState₁ pauliZPOVM σ_in_M).vonNeumannEntropy -
          (memPostState₂ pauliZPOVM pauliXPOVM σ_in_M).vonNeumannEntropy +
          ∑ x, (luedersChannel pauliXPOVM (pauliZPOVM x)).vonNeumannEntropy = 2 * Real.log 2) ∧
      ((memPostState₁ pauliZPOVM σ_in_M).vonNeumannEntropy -
          (memPostState₂ pauliZPOVM pauliXPOVM σ_in_M).vonNeumannEntropy -
          ∑ x, (memCondState₁ pauliZPOVM σ_in_M x).vonNeumannEntropy +
          ∑ x, (memCondState₂ pauliZPOVM pauliXPOVM σ_in_M x).vonNeumannEntropy =
        2 * Real.log 2) ∧
      modifiedIPCMemory σ_in_M pauliZPOVM pauliXPOVM = Real.log 2 := by
  let τ : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hτ_eq : τ = (Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by simp [τ]
  have hτ : τ.IsDensityMatrix := by
    rw [hτ_eq]; exact Matrix.isDensityMatrix_inv_card_smul_one
  have hSτ : τ.vonNeumannEntropy = Real.log 2 := by
    rw [hτ_eq, Matrix.vonNeumannEntropy_inv_card_smul_one, Fintype.card_fin]
    norm_num
  let σ_in_M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := τ ⊗ₖ τ
  have hσ : σ_in_M.IsDensityMatrix :=
    Matrix.isDensityMatrix_iff.mpr
      ⟨hτ.posSemidef.kronecker hτ.posSemidef, by rw [Matrix.trace_kronecker, hτ.trace, mul_one]⟩
  have hZ := isRankOneSharpObservable_pauliZPOVM
  have hX := isRankOneSharpObservable_pauliXPOVM
  have hLZ : luedersChannel pauliZPOVM τ = τ := by
    dsimp only [τ]
    rw [← Complex.coe_smul, map_smul, hZ.isSharpObservable.luedersChannel_one]
  have hLX : luedersChannel pauliXPOVM τ = τ := by
    dsimp only [τ]
    rw [← Complex.coe_smul, map_smul, hX.isSharpObservable.luedersChannel_one]
  have hpost₁ : memPostState₁ pauliZPOVM σ_in_M = σ_in_M := by
    rw [memPostState₁_def]
    dsimp only [σ_in_M]
    rw [tensorIdRight_kronecker, hLZ]
  have hpost₂ : memPostState₂ pauliZPOVM pauliXPOVM σ_in_M = σ_in_M := by
    rw [memPostState₂_def, hpost₁]
    dsimp only [σ_in_M]
    rw [tensorIdRight_kronecker, hLX]
  have hprob (x : Fin 2) : memCondProb pauliZPOVM σ_in_M x = 2⁻¹ := by
    rw [memCondProb_eq hZ.isSharpObservable]
    have hptr : σ_in_M.partialTraceRight = τ := by
      dsimp only [σ_in_M]
      rw [Matrix.partialTraceRight_kronecker, hτ.trace, one_smul]
    rw [hptr]
    dsimp only [τ]
    rw [← Complex.coe_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
      hZ.trace_eq_one x]
    simp
  have hS_cond (x : Fin 2) : (luedersChannel pauliXPOVM (pauliZPOVM x)).vonNeumannEntropy =
      Real.log 2 := by
    rw [luedersChannel_pauliXPOVM_pauliZPOVM x]
    exact hSτ
  have hunw51 :
      (memPostState₁ pauliZPOVM σ_in_M).vonNeumannEntropy -
          (memPostState₂ pauliZPOVM pauliXPOVM σ_in_M).vonNeumannEntropy +
          ∑ x, (luedersChannel pauliXPOVM (pauliZPOVM x)).vonNeumannEntropy = 2 * Real.log 2 := by
    rw [hpost₁, hpost₂, sub_self, zero_add]
    simp_rw [hS_cond, Fin.sum_univ_two]
    ring
  have hsum_eq :
      (∑ x, (memCondState₂ pauliZPOVM pauliXPOVM σ_in_M x).vonNeumannEntropy) -
          ∑ x, (memCondState₁ pauliZPOVM σ_in_M x).vonNeumannEntropy =
        ∑ x, (luedersChannel pauliXPOVM (pauliZPOVM x)).vonNeumannEntropy := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact vonNeumannEntropy_memCondState₂_sub_memCondState₁_of_pos hZ hX.isSharpObservable hσ
      (by rw [hprob x]; norm_num)
  have hsplit (a b c d : ℝ) : a - b - c + d = (a - b) + (d - c) := by ring
  have hunw50 :
      (memPostState₁ pauliZPOVM σ_in_M).vonNeumannEntropy -
          (memPostState₂ pauliZPOVM pauliXPOVM σ_in_M).vonNeumannEntropy -
          ∑ x, (memCondState₁ pauliZPOVM σ_in_M x).vonNeumannEntropy +
          ∑ x, (memCondState₂ pauliZPOVM pauliXPOVM σ_in_M x).vonNeumannEntropy =
        2 * Real.log 2 := by
    rw [hsplit, hpost₁, hpost₂, sub_self, zero_add, hsum_eq]
    simp_rw [hS_cond, Fin.sum_univ_two]
    ring
  have hmod : modifiedIPCMemory σ_in_M pauliZPOVM pauliXPOVM = Real.log 2 := by
    rw [modifiedIPCMemory_eq hσ hZ hX.isSharpObservable, hpost₁, hpost₂, sub_self, zero_add]
    simp_rw [hprob, hS_cond, Fin.sum_univ_two]
    ring
  exact ⟨hσ, hunw51, hunw50, hmod⟩

/-- Counterexample to the literal unweighted Eq. (31) (line 4) in `arXiv:2102.07732v3`: on the
maximally mixed two-qubit state `((2⁻¹) • 1) ⊗ₖ ((2⁻¹) • 1)` with `X = pauliZPOVM` and
`Y = pauliXPOVM`, the unweighted formula gives `2 * log 2` whereas `modifiedIPCMemory` equals
`log 2`. -/
theorem exists_unweighted_memory_incompatibility_ne :
    ∃ (σ_in_M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (X Y : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      σ_in_M.IsDensityMatrix ∧ IsRankOneSharpObservable X ∧ IsRankOneSharpObservable Y ∧
      (memPostState₁ X σ_in_M).vonNeumannEntropy -
          (memPostState₂ X Y σ_in_M).vonNeumannEntropy +
          ∑ x, (luedersChannel Y (X x)).vonNeumannEntropy = 2 * Real.log 2 ∧
      modifiedIPCMemory σ_in_M X Y = Real.log 2 ∧
      (memPostState₁ X σ_in_M).vonNeumannEntropy -
          (memPostState₂ X Y σ_in_M).vonNeumannEntropy +
          ∑ x, (luedersChannel Y (X x)).vonNeumannEntropy ≠
        modifiedIPCMemory σ_in_M X Y := by
  let τ : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let σ_in_M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := τ ⊗ₖ τ
  obtain ⟨hσ, hunw, _, hmod⟩ := maxMixedProduct_mem_summary
  refine ⟨σ_in_M, pauliZPOVM, pauliXPOVM, hσ, isRankOneSharpObservable_pauliZPOVM,
    isRankOneSharpObservable_pauliXPOVM, hunw, hmod, ?_⟩
  rw [hunw, hmod]
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-- Counterexample to the literal unweighted Eq. (31) (line 3) in `arXiv:2102.07732v3` on the same
two-qubit state `((2⁻¹) • 1) ⊗ₖ ((2⁻¹) • 1)` with `X = pauliZPOVM` and `Y = pauliXPOVM`. -/
theorem exists_unweighted_memory_condState_ne :
    ∃ (σ_in_M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (X Y : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      σ_in_M.IsDensityMatrix ∧ IsRankOneSharpObservable X ∧ IsRankOneSharpObservable Y ∧
      (memPostState₁ X σ_in_M).vonNeumannEntropy -
          (memPostState₂ X Y σ_in_M).vonNeumannEntropy -
          ∑ x, (memCondState₁ X σ_in_M x).vonNeumannEntropy +
          ∑ x, (memCondState₂ X Y σ_in_M x).vonNeumannEntropy = 2 * Real.log 2 ∧
      modifiedIPCMemory σ_in_M X Y = Real.log 2 ∧
      (memPostState₁ X σ_in_M).vonNeumannEntropy -
          (memPostState₂ X Y σ_in_M).vonNeumannEntropy -
          ∑ x, (memCondState₁ X σ_in_M x).vonNeumannEntropy +
          ∑ x, (memCondState₂ X Y σ_in_M x).vonNeumannEntropy ≠
        modifiedIPCMemory σ_in_M X Y := by
  let τ : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let σ_in_M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := τ ⊗ₖ τ
  obtain ⟨hσ, _, hunw, hmod⟩ := maxMixedProduct_mem_summary
  refine ⟨σ_in_M, pauliZPOVM, pauliXPOVM, hσ, isRankOneSharpObservable_pauliZPOVM,
    isRankOneSharpObservable_pauliXPOVM, hunw, hmod, ?_⟩
  rw [hunw, hmod]
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  linarith

end ModifiedIPCMemory

/-! ### Section IV.D: Memory Monotonicity and Duality (Eq. (32)) -/

section MemoryMonotonicityAndDuality

/-- **Equation (32)**: comparison between the memoryless and memory-assisted modified IPC for
rank-one sharp `X` and sharp `Y`:
`sharpModifiedIPC σ_{in,A} X Y - modifiedIPCMemory σ_{in,M} X Y =`
`I^{coh}(M ⟩ A) - I^{coh}(M ⟩ A')`. -/
theorem sharpModifiedIPC_sub_modifiedIPCMemory_eq {Ω₁ Ω₂ n n_M : Type*} [Fintype Ω₁]
    [DecidableEq Ω₁] [Fintype Ω₂] [Fintype n] [DecidableEq n] [Fintype n_M] [DecidableEq n_M]
    {σ_in_M : Matrix (n × n_M) (n × n_M) ℂ} (hσ : σ_in_M.IsDensityMatrix)
    {X : Ω₁ → Matrix n n ℂ} (hX : IsRankOneSharpObservable X)
    {Y : Ω₂ → Matrix n n ℂ} (hY : IsSharpObservable Y) :
    sharpModifiedIPC σ_in_M.partialTraceRight X Y - modifiedIPCMemory σ_in_M X Y =
      coherentInformation (memPostState₁ X σ_in_M) -
        coherentInformation (memPostState₂ X Y σ_in_M) := by
  rw [sharpModifiedIPC_eq_sub_oldIPC hX Y (isDensityMatrix_partialTraceRight hσ),
    oldIPC_eq_sub_vonNeumannEntropy, modifiedIPCMemory_eq hσ hX hY, coherentInformation_def,
    coherentInformation_def, partialTraceRight_memPostState₁, partialTraceRight_memPostState₂]
  have hprob (x : Ω₁) :
      instrumentProb (luedersInstrument X) σ_in_M.partialTraceRight x = memCondProb X σ_in_M x :=
    (memCondProb_eq_instrumentProb X σ_in_M x).symm
  simp_rw [hprob]
  ring

/-- **Equation (32) inequality**: by the coherent-information data processing inequality, the
modified IPC is non-increasing in the presence of memory. -/
theorem modifiedIPCMemory_le_sharpModifiedIPC {Ω₁ Ω₂ n n_M : Type*} [Fintype Ω₁]
    [DecidableEq Ω₁] [Fintype Ω₂] [Fintype n] [DecidableEq n] [Fintype n_M] [DecidableEq n_M]
    {σ_in_M : Matrix (n × n_M) (n × n_M) ℂ} (hσ : σ_in_M.IsDensityMatrix)
    {X : Ω₁ → Matrix n n ℂ} (hX : IsRankOneSharpObservable X)
    {Y : Ω₂ → Matrix n n ℂ} (hY : IsSharpObservable Y) :
    modifiedIPCMemory σ_in_M X Y ≤ sharpModifiedIPC σ_in_M.partialTraceRight X Y := by
  rw [← sub_nonneg, sharpModifiedIPC_sub_modifiedIPCMemory_eq hσ hX hY, sub_nonneg,
    memPostState₂_def]
  exact hY.isQuantumChannel_luedersChannel.coherentInformation_tensorIdRight_le
    (isDensityMatrix_memPostState₁ hX.isSharpObservable hσ)

/-- The memory-assisted modified IPC vanishes for commuting rank-one sharp observables `X` and
`Y`. -/
theorem modifiedIPCMemory_eq_zero_of_commute {Ω₁ Ω₂ n n_M : Type*} [Fintype Ω₁]
    [DecidableEq Ω₁] [Fintype Ω₂] [Fintype n] [DecidableEq n] [Fintype n_M] [DecidableEq n_M]
    {σ_in_M : Matrix (n × n_M) (n × n_M) ℂ} (hσ : σ_in_M.IsDensityMatrix)
    {X : Ω₁ → Matrix n n ℂ} (hX : IsRankOneSharpObservable X)
    {Y : Ω₂ → Matrix n n ℂ} (hY : IsRankOneSharpObservable Y)
    (hcomm : ∀ i j, Commute (X i) (Y j)) :
    modifiedIPCMemory σ_in_M X Y = 0 := by
  refine le_antisymm ?_ (modifiedIPCMemory_nonneg hσ hX.isSharpObservable hY.isSharpObservable)
  calc modifiedIPCMemory σ_in_M X Y
      ≤ sharpModifiedIPC σ_in_M.partialTraceRight X Y :=
        modifiedIPCMemory_le_sharpModifiedIPC hσ hX hY.isSharpObservable
    _ = 0 :=
        sharpModifiedIPC_eq_zero_of_commute hX hY hcomm (isDensityMatrix_partialTraceRight hσ)

/-- Measuring the same rank-one sharp observable `X` twice yields zero memory-assisted modified
IPC. -/
theorem modifiedIPCMemory_self_eq_zero {Ω n n_M : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype n]
    [DecidableEq n] [Fintype n_M] [DecidableEq n_M]
    {σ_in_M : Matrix (n × n_M) (n × n_M) ℂ} (hσ : σ_in_M.IsDensityMatrix)
    {X : Ω → Matrix n n ℂ} (hX : IsRankOneSharpObservable X) :
    modifiedIPCMemory σ_in_M X X = 0 := by
  refine modifiedIPCMemory_eq_zero_of_commute hσ hX hX fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; exact Commute.refl (X i)
  · rw [Commute, SemiconjBy, hX.isSharpObservable.mul_eq_zero_of_ne hij,
      hX.isSharpObservable.mul_eq_zero_of_ne (Ne.symm hij)]

/-- **Section IV duality relation**: the change under memory in Angelo's original IPC equals the
negation of the change under memory in the modified IPC. -/
theorem oldIPC_sub_oldIPCMemory_eq_neg_modified {Ω₁ Ω₂ n n_M : Type*} [Fintype Ω₁]
    [DecidableEq Ω₁] [Fintype Ω₂] [Fintype n] [DecidableEq n] [Fintype n_M] [DecidableEq n_M]
    {σ_in_M : Matrix (n × n_M) (n × n_M) ℂ} (hσ : σ_in_M.IsDensityMatrix)
    {X : Ω₁ → Matrix n n ℂ} (hX : IsRankOneSharpObservable X)
    {Y : Ω₂ → Matrix n n ℂ} (hY : IsSharpObservable Y) :
    oldIPC σ_in_M.partialTraceRight X Y - oldIPCMemory σ_in_M X Y =
      -(sharpModifiedIPC σ_in_M.partialTraceRight X Y - modifiedIPCMemory σ_in_M X Y) := by
  rw [oldIPC_sub_oldIPCMemory_eq, sharpModifiedIPC_sub_modifiedIPCMemory_eq hσ hX hY]
  ring

end MemoryMonotonicityAndDuality

end Papers.arxiv_2102_07732
