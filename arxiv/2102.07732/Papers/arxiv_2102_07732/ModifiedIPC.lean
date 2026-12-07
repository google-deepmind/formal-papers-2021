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

public import Papers.arxiv_2102_07732.OldContext
public import Papers.arxiv_2102_07732.InformationLeak

/-!
# Modified Incompatibility of Physical Context

This module formalizes Sections III.C and III.D (Equations (22)–(28) and Example 1) of Mitra,
Sharma, and Ghosh (`arXiv:2102.07732v3`), defining the constrained maximum Holevo quantity over
compatible instruments with fixed output space and proving attainment by compactness in Choi
space, defining the modified incompatibility of physical context (IPC) and its sharp
specializations, deriving the rank-one sharp simplification relating modified IPC to Angelo's
original IPC, proving vanishing for commuting rank-one sharp observables, establishing
non-uniqueness of the Holevo-maximizing instrument for Eqs. (22)–(24), and analyzing Example 1 on
qubit Pauli observables. All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open QuantumInformation Matrix
open scoped ComplexOrder MatrixOrder

namespace Papers.arxiv_2102_07732

/-! ### Section III.C: Constrained Maximum Holevo Quantity and Attainment -/

section ConstrainedMaxHolevo

/-- Constrained maximum accessible Holevo quantity `max_{Φ ∈ compatibleInstruments n₂ X} χ(ρ, Φ)`
over all `X`-compatible instruments with output matrix dimension `n₂`. -/
def constrainedMaxHolevo (n₂ : Type*) {Ω n₁ : Type*} [Fintype Ω] [Fintype n₁]
    [Fintype n₂] [DecidableEq n₂]
    (ρ : Matrix n₁ n₁ ℂ) (X : Ω → Matrix n₁ n₁ ℂ) : ℝ :=
  sSup ((fun Φ ↦ instrumentHolevo Φ ρ) '' compatibleInstruments n₂ X)

theorem constrainedMaxHolevo_def (n₂ : Type*) {Ω n₁ : Type*} [Fintype Ω] [Fintype n₁]
    [Fintype n₂] [DecidableEq n₂]
    (ρ : Matrix n₁ n₁ ℂ) (X : Ω → Matrix n₁ n₁ ℂ) :
    constrainedMaxHolevo n₂ ρ X =
      sSup ((fun Φ ↦ instrumentHolevo Φ ρ) '' compatibleInstruments n₂ X) := by rfl

private lemma continuous_sum_finset {ι α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_sum_finset {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} {T : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) T) :
    ContinuousOn (fun a ↦ ∑ i ∈ s, f i a) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_ofChoiMatrix_apply {Ω n₁ n₂ : Type*} [Fintype n₁]
    (ρ : Matrix n₁ n₁ ℂ) (x : Ω) :
    Continuous fun C : Ω → Matrix (n₁ × n₂) (n₁ × n₂) ℂ ↦ ofChoiMatrix (C x) ρ := by
  refine continuous_matrix fun i₂ j₂ ↦ ?_
  simp only [ofChoiMatrix_apply]
  refine continuous_sum_finset Finset.univ fun a _ ↦
    continuous_sum_finset Finset.univ fun b _ ↦ continuous_const.mul ?_
  exact ((continuous_apply x).matrix_elem (a, i₂) (b, j₂))

/-- Attainment of the constrained maximum Holevo quantity: for any POVM `X`, nonempty output
index type `n₂`, and density matrix `ρ`, there exists an `X`-compatible instrument in
`compatibleInstruments n₂ X` maximizing `Φ ↦ instrumentHolevo Φ ρ`. -/
theorem exists_max_compatibleInstruments {Ω n₁ n₂ : Type*} [Fintype Ω] [Fintype n₁]
    [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Nonempty n₂]
    {X : Ω → Matrix n₁ n₁ ℂ} (hX : IsPOVM X)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    ∃ Φ_max ∈ compatibleInstruments n₂ X,
      ∀ Φ ∈ compatibleInstruments n₂ X, instrumentHolevo Φ ρ ≤ instrumentHolevo Φ_max ρ := by
  let K : Set (Ω → Matrix (n₁ × n₂) (n₁ × n₂) ℂ) :=
    (fun Φ x ↦ choiMatrix (Φ x)) '' compatibleInstruments n₂ X
  have hK_compact : IsCompact K := hX.isCompact_choiMatrix_image_compatibleInstruments
  obtain ⟨Φ₀, hΦ₀⟩ := hX.nonempty_compatibleInstruments (n₂ := n₂)
  have hK_nonempty : K.Nonempty := ⟨fun x ↦ choiMatrix (Φ₀ x), Φ₀, hΦ₀, rfl⟩
  let eval : (Ω → Matrix (n₁ × n₂) (n₁ × n₂) ℂ) → Ω → Matrix n₂ n₂ ℂ :=
    fun C x ↦ ofChoiMatrix (C x) ρ
  let f : (Ω → Matrix (n₁ × n₂) (n₁ × n₂) ℂ) → ℝ :=
    fun C ↦ (∑ x : Ω, eval C x).vonNeumannEntropy -
      ∑ x : Ω, ((eval C x).vonNeumannEntropy - Real.negMulLog (eval C x).trace.re)
  have hf_eq : ∀ Φ ∈ compatibleInstruments n₂ X,
      f (fun x ↦ choiMatrix (Φ x)) = instrumentHolevo Φ ρ := by
    intro Φ hΦ
    have hΦ_inst : IsQuantumInstrument Φ :=
      (mem_compatibleInstruments_iff.mp hΦ).isQuantumInstrument
    have heval : ∀ x, eval (fun y ↦ choiMatrix (Φ y)) x = Φ x ρ := fun x ↦ by
      dsimp only [eval]
      rw [ofChoiMatrix_choiMatrix]
    have hsum : ∑ x : Ω, eval (fun y ↦ choiMatrix (Φ y)) x = instrumentChannel Φ ρ := by
      rw [instrumentChannel_apply]
      exact Finset.sum_congr rfl fun x _ ↦ heval x
    rw [instrumentHolevo_eq_vonNeumannEntropy_sub_negMulLog hΦ_inst hρ]
    dsimp only [f]
    rw [hsum]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [heval x, instrumentProb_apply]
  have hcont_eval : ∀ x : Ω, Continuous fun C ↦ eval C x :=
    fun x ↦ continuous_ofChoiMatrix_apply ρ x
  have hcont_sum : Continuous fun C ↦ ∑ x : Ω, eval C x :=
    continuous_sum_finset Finset.univ fun x _ ↦ hcont_eval x
  have hpsd_eval : ∀ C ∈ K, ∀ x : Ω, (eval C x).PosSemidef := by
    rintro C ⟨Φ, hΦ, rfl⟩ x
    dsimp only [eval]
    rw [ofChoiMatrix_choiMatrix]
    exact (mem_compatibleInstruments_iff.mp hΦ).isQuantumInstrument.posSemidef hρ.posSemidef x
  have hpsd_sum : ∀ C ∈ K, (∑ x : Ω, eval C x).PosSemidef := by
    rintro C ⟨Φ, hΦ, rfl⟩
    have hsum : ∑ x : Ω, eval (fun y ↦ choiMatrix (Φ y)) x = instrumentChannel Φ ρ := by
      rw [instrumentChannel_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [eval]
      rw [ofChoiMatrix_choiMatrix]
    rw [hsum]
    have hdm : (instrumentChannel Φ ρ).IsDensityMatrix :=
      (mem_compatibleInstruments_iff.mp
        hΦ).isQuantumInstrument.isQuantumChannel.isDensityMatrix hρ
    exact hdm.posSemidef
  have hcont_f : ContinuousOn f K := by
    have h1 : ContinuousOn (fun C ↦ (∑ x : Ω, eval C x).vonNeumannEntropy) K :=
      continuousOn_vonNeumannEntropy_posSemidef.comp hcont_sum.continuousOn hpsd_sum
    have h2 : ContinuousOn
        (fun C ↦ ∑ x : Ω, ((eval C x).vonNeumannEntropy - Real.negMulLog (eval C x).trace.re))
        K := by
      refine continuousOn_sum_finset Finset.univ fun x _ ↦ ?_
      have hx1 : ContinuousOn (fun C ↦ (eval C x).vonNeumannEntropy) K :=
        continuousOn_vonNeumannEntropy_posSemidef.comp (hcont_eval x).continuousOn
          fun C hC ↦ hpsd_eval C hC x
      have hx2 : Continuous fun C ↦ Real.negMulLog (eval C x).trace.re :=
        Real.continuous_negMulLog.comp (Complex.continuous_re.comp (hcont_eval x).matrix_trace)
      exact hx1.sub hx2.continuousOn
    exact h1.sub h2
  obtain ⟨C_max, hC_max_mem, hC_max⟩ := hK_compact.exists_isMaxOn hK_nonempty hcont_f
  obtain ⟨Φ_max, hΦ_max, rfl⟩ := hC_max_mem
  refine ⟨Φ_max, hΦ_max, fun Φ hΦ ↦ ?_⟩
  rw [← hf_eq Φ hΦ, ← hf_eq Φ_max hΦ_max]
  exact hC_max ⟨Φ, hΦ, rfl⟩

/-- Any compatible instrument maximizing `instrumentHolevo` over `compatibleInstruments n₂ X`
equals `constrainedMaxHolevo n₂ ρ X`. -/
theorem constrainedMaxHolevo_eq_of_isMax {Ω n₁ n₂ : Type*} [Fintype Ω] [Fintype n₁]
    [Fintype n₂] [DecidableEq n₂]
    {X : Ω → Matrix n₁ n₁ ℂ} {ρ : Matrix n₁ n₁ ℂ}
    {Φ_max : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)}
    (hΦ_max : Φ_max ∈ compatibleInstruments n₂ X)
    (hmax : ∀ Φ ∈ compatibleInstruments n₂ X, instrumentHolevo Φ ρ ≤ instrumentHolevo Φ_max ρ) :
    constrainedMaxHolevo n₂ ρ X = instrumentHolevo Φ_max ρ := by
  have hmem : instrumentHolevo Φ_max ρ ∈
      (fun Φ ↦ instrumentHolevo Φ ρ) '' compatibleInstruments n₂ X :=
    ⟨Φ_max, hΦ_max, rfl⟩
  have hle : ∀ y ∈ (fun Φ ↦ instrumentHolevo Φ ρ) '' compatibleInstruments n₂ X,
      y ≤ instrumentHolevo Φ_max ρ := by
    rintro _ ⟨Φ, hΦ, rfl⟩
    exact hmax Φ hΦ
  rw [constrainedMaxHolevo_def]
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hle) (le_csSup ⟨_, hle⟩ hmem)

/-- Every `X`-compatible instrument's Holevo quantity is bounded above by
`constrainedMaxHolevo n₂ ρ X`. -/
theorem le_constrainedMaxHolevo {Ω n₁ n₂ : Type*} [Fintype Ω] [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] {X : Ω → Matrix n₁ n₁ ℂ} (hX : IsPOVM X)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix)
    {Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} (hΦ : Φ ∈ compatibleInstruments n₂ X) :
    instrumentHolevo Φ ρ ≤ constrainedMaxHolevo n₂ ρ X := by
  have : Nonempty n₁ := hρ.nonempty
  have : Nonempty n₂ :=
    (mem_compatibleInstruments_iff.mp hΦ).isQuantumInstrument.isQuantumChannel.nonempty
  obtain ⟨Φ_max, hΦ_max, hmax⟩ := exists_max_compatibleInstruments (n₂ := n₂) hX hρ
  rw [constrainedMaxHolevo_eq_of_isMax hΦ_max hmax]
  exact hmax Φ hΦ

/-- For any POVM `X`, nonempty output space `n₂`, and density matrix `ρ`, some `X`-compatible
instrument attains `constrainedMaxHolevo n₂ ρ X`. -/
theorem exists_constrainedMaxHolevo_eq {Ω n₁ n₂ : Type*} [Fintype Ω] [Fintype n₁]
    [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Nonempty n₂]
    {X : Ω → Matrix n₁ n₁ ℂ} (hX : IsPOVM X) {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    ∃ Φ_max ∈ compatibleInstruments n₂ X,
      constrainedMaxHolevo n₂ ρ X = instrumentHolevo Φ_max ρ := by
  obtain ⟨Φ_max, hΦ_max, hmax⟩ := exists_max_compatibleInstruments (n₂ := n₂) hX hρ
  exact ⟨Φ_max, hΦ_max, constrainedMaxHolevo_eq_of_isMax hΦ_max hmax⟩

/-- `constrainedMaxHolevo n₂ ρ X` is nonnegative for every POVM `X`, nonempty output space `n₂`,
and density matrix `ρ`. -/
theorem constrainedMaxHolevo_nonneg (n₂ : Type*) {Ω n₁ : Type*} [Fintype Ω] [Fintype n₁]
    [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Nonempty n₂]
    {X : Ω → Matrix n₁ n₁ ℂ} (hX : IsPOVM X) {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    0 ≤ constrainedMaxHolevo n₂ ρ X := by
  obtain ⟨Φ_max, hΦ_max, heq⟩ := exists_constrainedMaxHolevo_eq (n₂ := n₂) hX hρ
  rw [heq]
  exact instrumentHolevo_nonneg (mem_compatibleInstruments_iff.mp hΦ_max).isQuantumInstrument hρ

end ConstrainedMaxHolevo

/-! ### Section III.C: Modified IPC and Sharp Specializations -/

section ModifiedIPC

/-- Modified incompatibility of physical context (Eqs. (23)–(24)): given Alice's instrument `Φ_X`
(typically a constrained Holevo maximizer) and Eve's Naimark parent instrument `(V_Y, Y_hat)`,
`modifiedIPC Φ_X V_Y Y_hat ρ` is the modified information leak
`modifiedInfoLeak Φ_X (naimarkParentInstrument V_Y Y_hat) ρ`. -/
def modifiedIPC {Ω₁ Ω₂ n₁ n₂ k_B : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n₂] [DecidableEq n₂] [Fintype k_B] [DecidableEq k_B]
    (Φ_X : Ω₁ → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ))
    (V_Y : Matrix k_B n₂ ℂ) (Y_hat : Ω₂ → Matrix k_B k_B ℂ)
    (ρ : Matrix n₁ n₁ ℂ) : ℝ :=
  modifiedInfoLeak Φ_X (naimarkParentInstrument V_Y Y_hat) ρ

theorem modifiedIPC_def {Ω₁ Ω₂ n₁ n₂ k_B : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n₂] [DecidableEq n₂] [Fintype k_B] [DecidableEq k_B]
    (Φ_X : Ω₁ → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ))
    (V_Y : Matrix k_B n₂ ℂ) (Y_hat : Ω₂ → Matrix k_B k_B ℂ)
    (ρ : Matrix n₁ n₁ ℂ) :
    modifiedIPC Φ_X V_Y Y_hat ρ =
      modifiedInfoLeak Φ_X (naimarkParentInstrument V_Y Y_hat) ρ := by rfl

/-- The modified IPC is nonnegative whenever `Φ_X` is a quantum instrument, `(V_Y, Y_hat)` is a
Naimark extension of `Y`, and `ρ` is a density matrix. -/
theorem modifiedIPC_nonneg {Ω₁ Ω₂ n₁ n₂ k_B : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype k_B] [DecidableEq k_B]
    {Φ_X : Ω₁ → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} (hΦ_X : IsQuantumInstrument Φ_X)
    {Y : Ω₂ → Matrix n₂ n₂ ℂ} {V_Y : Matrix k_B n₂ ℂ} {Y_hat : Ω₂ → Matrix k_B k_B ℂ}
    (hNY : IsNaimarkExtension Y V_Y Y_hat)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    0 ≤ modifiedIPC Φ_X V_Y Y_hat ρ :=
  modifiedInfoLeak_nonneg hΦ_X
    hNY.isCompatibleInstrument_naimarkParentInstrument.isQuantumInstrument hρ

/-- Eve's lower bound for modified IPC: any `Y`-compatible instrument `Φ'_Y` produces at least as
much information leak as Eve's Naimark parent instrument `(V_Y, Y_hat)`. -/
theorem modifiedIPC_le {Ω₁ Ω₂ n₁ n₂ k_B n₃ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype k_B] [DecidableEq k_B] [Fintype n₃] [DecidableEq n₃]
    {Y : Ω₂ → Matrix n₂ n₂ ℂ} {V_Y : Matrix k_B n₂ ℂ} {Y_hat : Ω₂ → Matrix k_B k_B ℂ}
    (hNY : IsNaimarkExtension Y V_Y Y_hat)
    {Φ_X : Ω₁ → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} (hΦ_X : IsQuantumInstrument Φ_X)
    {Φ'_Y : Ω₂ → (Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ)} (hΦ'_Y : IsCompatibleInstrument Y Φ'_Y)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    modifiedIPC Φ_X V_Y Y_hat ρ ≤ modifiedInfoLeak Φ_X Φ'_Y ρ :=
  modifiedInfoLeak_naimarkParentInstrument_le hNY hΦ_X hΦ'_Y hρ

/-- Membership form of `modifiedIPC_le` over `compatibleInstruments n₃ Y`. -/
theorem modifiedIPC_le_of_mem {Ω₁ Ω₂ n₁ n₂ k_B n₃ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype k_B] [DecidableEq k_B] [Fintype n₃] [DecidableEq n₃]
    {Y : Ω₂ → Matrix n₂ n₂ ℂ} {V_Y : Matrix k_B n₂ ℂ} {Y_hat : Ω₂ → Matrix k_B k_B ℂ}
    (hNY : IsNaimarkExtension Y V_Y Y_hat)
    {Φ_X : Ω₁ → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} (hΦ_X : IsQuantumInstrument Φ_X)
    {Φ'_Y : Ω₂ → (Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ)}
    (hΦ'_Y : Φ'_Y ∈ compatibleInstruments n₃ Y)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    modifiedIPC Φ_X V_Y Y_hat ρ ≤ modifiedInfoLeak Φ_X Φ'_Y ρ :=
  modifiedInfoLeak_naimarkParentInstrument_le_of_mem hNY hΦ_X hΦ'_Y hρ

/-- `modifiedIPC` is independent of Eve's choice of Naimark extension `(V_Y, Y_hat)` of `Y`. -/
theorem modifiedIPC_eq_of_isNaimarkExtension {Ω₁ Ω₂ n₁ n₂ k₁ k₂ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype k₁] [DecidableEq k₁] [Fintype k₂] [DecidableEq k₂]
    {Y : Ω₂ → Matrix n₂ n₂ ℂ}
    {V₁ : Matrix k₁ n₂ ℂ} {Y₁ : Ω₂ → Matrix k₁ k₁ ℂ} (hN₁ : IsNaimarkExtension Y V₁ Y₁)
    {V₂ : Matrix k₂ n₂ ℂ} {Y₂ : Ω₂ → Matrix k₂ k₂ ℂ} (hN₂ : IsNaimarkExtension Y V₂ Y₂)
    {Φ_X : Ω₁ → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} (hΦ_X : IsQuantumInstrument Φ_X)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    modifiedIPC Φ_X V₁ Y₁ ρ = modifiedIPC Φ_X V₂ Y₂ ρ :=
  modifiedInfoLeak_naimarkParentInstrument_eq_of_isNaimarkExtension hN₁ hN₂ hΦ_X hρ

/-- For a sharp observable `X`, the Lüders instrument `luedersInstrument X` maximizes
`instrumentHolevo Φ ρ` over all `X`-compatible instruments `Φ`. -/
theorem instrumentHolevo_le_luedersInstrument {Ω n n₂ : Type*} [Fintype Ω] [Fintype n]
    [DecidableEq n] [Fintype n₂] [DecidableEq n₂]
    {X : Ω → Matrix n n ℂ} (hX : IsSharpObservable X)
    {Φ : Ω → (Matrix n n ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} (hΦ : Φ ∈ compatibleInstruments n₂ X)
    {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    instrumentHolevo Φ ρ ≤ instrumentHolevo (luedersInstrument X) ρ := by
  rw [luedersInstrument_def]
  exact instrumentHolevo_le_naimarkParentInstrument hX.isNaimarkExtension_one
    (mem_compatibleInstruments_iff.mp hΦ) hρ

/-- For a sharp observable `X`, the constrained maximum Holevo quantity on the same Hilbert space
`n` is attained by `luedersInstrument X`. -/
theorem constrainedMaxHolevo_of_isSharpObservable {Ω n : Type*} [Fintype Ω] [Fintype n]
    [DecidableEq n] {X : Ω → Matrix n n ℂ} (hX : IsSharpObservable X)
    {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    constrainedMaxHolevo n ρ X = instrumentHolevo (luedersInstrument X) ρ :=
  constrainedMaxHolevo_eq_of_isMax
    (mem_compatibleInstruments_iff.mpr hX.isCompatibleInstrument_luedersInstrument)
    fun _ hΦ ↦ instrumentHolevo_le_luedersInstrument hX hΦ hρ

/-- Modified IPC when Alice measures a sharp observable `X` via `luedersInstrument X` and Eve
measures a general POVM `Y` via a Naimark parent instrument `(V_Y, Y_hat)` (Eq. (25)). -/
def sharpPOVMModifiedIPC {Ω₁ Ω₂ n k_B : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n] [DecidableEq n] [Fintype k_B] [DecidableEq k_B]
    (ρ : Matrix n n ℂ) (X : Ω₁ → Matrix n n ℂ)
    (V_Y : Matrix k_B n ℂ) (Y_hat : Ω₂ → Matrix k_B k_B ℂ) : ℝ :=
  modifiedInfoLeak (luedersInstrument X) (naimarkParentInstrument V_Y Y_hat) ρ

theorem sharpPOVMModifiedIPC_def {Ω₁ Ω₂ n k_B : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n] [DecidableEq n] [Fintype k_B] [DecidableEq k_B]
    (ρ : Matrix n n ℂ) (X : Ω₁ → Matrix n n ℂ)
    (V_Y : Matrix k_B n ℂ) (Y_hat : Ω₂ → Matrix k_B k_B ℂ) :
    sharpPOVMModifiedIPC ρ X V_Y Y_hat =
      modifiedInfoLeak (luedersInstrument X) (naimarkParentInstrument V_Y Y_hat) ρ := by rfl

theorem sharpPOVMModifiedIPC_eq_modifiedIPC {Ω₁ Ω₂ n k_B : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n] [DecidableEq n] [Fintype k_B] [DecidableEq k_B]
    (ρ : Matrix n n ℂ) (X : Ω₁ → Matrix n n ℂ)
    (V_Y : Matrix k_B n ℂ) (Y_hat : Ω₂ → Matrix k_B k_B ℂ) :
    sharpPOVMModifiedIPC ρ X V_Y Y_hat =
      modifiedIPC (luedersInstrument X) V_Y Y_hat ρ := by rfl

/-- Four-term entropy expansion of `sharpPOVMModifiedIPC` (Eq. (25)). -/
theorem sharpPOVMModifiedIPC_eq {Ω₁ Ω₂ n k_B : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n] [DecidableEq n] [Fintype k_B] [DecidableEq k_B]
    {X : Ω₁ → Matrix n n ℂ} (hX : IsSharpObservable X)
    (V_Y : Matrix k_B n ℂ) (Y_hat : Ω₂ → Matrix k_B k_B ℂ)
    {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    sharpPOVMModifiedIPC ρ X V_Y Y_hat =
      (luedersChannel X ρ).vonNeumannEntropy -
        ((naimarkParentChannel V_Y Y_hat) (luedersChannel X ρ)).vonNeumannEntropy +
        ∑ x, instrumentProb (luedersInstrument X) ρ x *
          ((naimarkParentChannel V_Y Y_hat)
            (instrumentCondState (luedersInstrument X) ρ x)).vonNeumannEntropy -
        ∑ x, instrumentProb (luedersInstrument X) ρ x *
          (instrumentCondState (luedersInstrument X) ρ x).vonNeumannEntropy := by
  have hlc : instrumentChannel (luedersInstrument X) = luedersChannel X := by
    rw [luedersChannel_def, naimarkParentChannel_def, luedersInstrument_def]
  rw [sharpPOVMModifiedIPC_def,
    modifiedInfoLeak_eq hX.isCompatibleInstrument_luedersInstrument.isQuantumInstrument _ hρ,
    LinearMap.comp_apply, hlc, ← naimarkParentChannel_def]

theorem sharpPOVMModifiedIPC_nonneg {Ω₁ Ω₂ n k_B : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n] [DecidableEq n] [Fintype k_B] [DecidableEq k_B]
    {X : Ω₁ → Matrix n n ℂ} (hX : IsSharpObservable X)
    {Y : Ω₂ → Matrix n n ℂ} {V_Y : Matrix k_B n ℂ} {Y_hat : Ω₂ → Matrix k_B k_B ℂ}
    (hNY : IsNaimarkExtension Y V_Y Y_hat) {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    0 ≤ sharpPOVMModifiedIPC ρ X V_Y Y_hat :=
  modifiedIPC_nonneg hX.isCompatibleInstrument_luedersInstrument.isQuantumInstrument hNY hρ

theorem sharpPOVMModifiedIPC_le {Ω₁ Ω₂ n k_B n₃ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n] [DecidableEq n] [Fintype k_B] [DecidableEq k_B]
    [Fintype n₃] [DecidableEq n₃]
    {X : Ω₁ → Matrix n n ℂ} (hX : IsSharpObservable X)
    {Y : Ω₂ → Matrix n n ℂ} {V_Y : Matrix k_B n ℂ} {Y_hat : Ω₂ → Matrix k_B k_B ℂ}
    (hNY : IsNaimarkExtension Y V_Y Y_hat)
    {Φ'_Y : Ω₂ → (Matrix n n ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ)} (hΦ'_Y : IsCompatibleInstrument Y Φ'_Y)
    {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    sharpPOVMModifiedIPC ρ X V_Y Y_hat ≤ modifiedInfoLeak (luedersInstrument X) Φ'_Y ρ :=
  modifiedIPC_le hNY hX.isCompatibleInstrument_luedersInstrument.isQuantumInstrument hΦ'_Y hρ

theorem sharpPOVMModifiedIPC_eq_of_isNaimarkExtension {Ω₁ Ω₂ n k₁ k₂ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n] [DecidableEq n]
    [Fintype k₁] [DecidableEq k₁] [Fintype k₂] [DecidableEq k₂]
    {X : Ω₁ → Matrix n n ℂ} (hX : IsSharpObservable X) {Y : Ω₂ → Matrix n n ℂ}
    {V₁ : Matrix k₁ n ℂ} {Y₁ : Ω₂ → Matrix k₁ k₁ ℂ} (hN₁ : IsNaimarkExtension Y V₁ Y₁)
    {V₂ : Matrix k₂ n ℂ} {Y₂ : Ω₂ → Matrix k₂ k₂ ℂ} (hN₂ : IsNaimarkExtension Y V₂ Y₂)
    {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    sharpPOVMModifiedIPC ρ X V₁ Y₁ = sharpPOVMModifiedIPC ρ X V₂ Y₂ :=
  modifiedIPC_eq_of_isNaimarkExtension hN₁ hN₂
    hX.isCompatibleInstrument_luedersInstrument.isQuantumInstrument hρ

/-- Modified IPC for a context `(ρ, X, Y)` when both Alice and Eve measure sharp observables via
their Lüders instruments. -/
def sharpModifiedIPC {Ω₁ Ω₂ n : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (X : Ω₁ → Matrix n n ℂ) (Y : Ω₂ → Matrix n n ℂ) : ℝ :=
  modifiedInfoLeak (luedersInstrument X) (luedersInstrument Y) ρ

theorem sharpModifiedIPC_def {Ω₁ Ω₂ n : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype n]
    [DecidableEq n] (ρ : Matrix n n ℂ) (X : Ω₁ → Matrix n n ℂ) (Y : Ω₂ → Matrix n n ℂ) :
    sharpModifiedIPC ρ X Y =
      modifiedInfoLeak (luedersInstrument X) (luedersInstrument Y) ρ := by rfl

theorem sharpPOVMModifiedIPC_one_eq_sharpModifiedIPC {Ω₁ Ω₂ n : Type*} [Fintype Ω₁]
    [Fintype Ω₂] [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (X : Ω₁ → Matrix n n ℂ) (Y : Ω₂ → Matrix n n ℂ) :
    sharpPOVMModifiedIPC ρ X (1 : Matrix n n ℂ) Y = sharpModifiedIPC ρ X Y := by
  rw [sharpPOVMModifiedIPC_def, sharpModifiedIPC_def, ← luedersInstrument_def (A := Y)]

theorem sharpModifiedIPC_eq_optimalInfoLeak {Ω₁ Ω₂ n : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (X : Ω₁ → Matrix n n ℂ) (Y : Ω₂ → Matrix n n ℂ) :
    sharpModifiedIPC ρ X Y =
      optimalInfoLeak (1 : Matrix n n ℂ) X (1 : Matrix n n ℂ) Y ρ := by
  rw [sharpModifiedIPC_def, optimalInfoLeak_one_eq_luedersInstrument]

/-- `sharpModifiedIPC` is nonnegative whenever `X` and `Y` are sharp observables and `ρ` is a
density matrix. -/
theorem sharpModifiedIPC_nonneg {Ω₁ Ω₂ n : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype n]
    [DecidableEq n] {X : Ω₁ → Matrix n n ℂ} (hX : IsSharpObservable X)
    {Y : Ω₂ → Matrix n n ℂ} (hY : IsSharpObservable Y)
    {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    0 ≤ sharpModifiedIPC ρ X Y :=
  modifiedInfoLeak_nonneg
    hX.isCompatibleInstrument_luedersInstrument.isQuantumInstrument
    hY.isCompatibleInstrument_luedersInstrument.isQuantumInstrument hρ

/-- Eve's lower bound for `sharpModifiedIPC`: any `Y`-compatible instrument `Φ'_Y` produces at
least as much modified information leak as Eve's Lüders instrument `luedersInstrument Y`. -/
theorem sharpModifiedIPC_le {Ω₁ Ω₂ n n₃ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype n]
    [DecidableEq n] [Fintype n₃] [DecidableEq n₃]
    {X : Ω₁ → Matrix n n ℂ} (hX : IsSharpObservable X)
    {Y : Ω₂ → Matrix n n ℂ} (hY : IsSharpObservable Y)
    {Φ'_Y : Ω₂ → (Matrix n n ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ)} (hΦ'_Y : IsCompatibleInstrument Y Φ'_Y)
    {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    sharpModifiedIPC ρ X Y ≤ modifiedInfoLeak (luedersInstrument X) Φ'_Y ρ := by
  rw [← sharpPOVMModifiedIPC_one_eq_sharpModifiedIPC]
  exact sharpPOVMModifiedIPC_le hX hY.isNaimarkExtension_one hΦ'_Y hρ

/-- Membership form of `sharpModifiedIPC_le` over `compatibleInstruments n₃ Y`. -/
theorem sharpModifiedIPC_le_of_mem {Ω₁ Ω₂ n n₃ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype n]
    [DecidableEq n] [Fintype n₃] [DecidableEq n₃]
    {X : Ω₁ → Matrix n n ℂ} (hX : IsSharpObservable X)
    {Y : Ω₂ → Matrix n n ℂ} (hY : IsSharpObservable Y)
    {Φ'_Y : Ω₂ → (Matrix n n ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ)}
    (hΦ'_Y : Φ'_Y ∈ compatibleInstruments n₃ Y)
    {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    sharpModifiedIPC ρ X Y ≤ modifiedInfoLeak (luedersInstrument X) Φ'_Y ρ :=
  sharpModifiedIPC_le hX hY (mem_compatibleInstruments_iff.mp hΦ'_Y) hρ

/-- `sharpModifiedIPC ρ X Y` equals the infimum of `modifiedInfoLeak (luedersInstrument X) Φ_Y ρ`
over `compatibleInstruments n Y`. -/
theorem sharpModifiedIPC_eq_sInf {Ω₁ Ω₂ n : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype n]
    [DecidableEq n] {X : Ω₁ → Matrix n n ℂ} (hX : IsSharpObservable X)
    {Y : Ω₂ → Matrix n n ℂ} (hY : IsSharpObservable Y)
    {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    sInf ((fun Φ_Y ↦ modifiedInfoLeak (luedersInstrument X) Φ_Y ρ) '' compatibleInstruments n Y) =
      sharpModifiedIPC ρ X Y :=
  sInf_modifiedInfoLeak_eq_luedersInstrument hY
    hX.isCompatibleInstrument_luedersInstrument.isQuantumInstrument hρ

end ModifiedIPC

/-! ### Section III.D: Rank-One Sharp Simplification and Commuting Vanishing -/

section RankOneSimplification

/-- For a sharp observable `X` and Hermitian matrix `ρ`, the outcome probability of
`luedersInstrument X` at `x` equals `(ρ * X x).trace.re`. -/
theorem instrumentProb_luedersInstrument_eq_re_trace_mul {Ω n : Type*}
    [Fintype Ω] [Fintype n] [DecidableEq n]
    {X : Ω → Matrix n n ℂ} (hX : IsSharpObservable X) (ρ : Matrix n n ℂ) (x : Ω) :
    instrumentProb (luedersInstrument X) ρ x = (ρ * X x).trace.re := by
  rw [instrumentProb_apply, hX.luedersInstrument_apply x ρ, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, hX.mul_self x, Matrix.trace_mul_comm]

/-- For a rank-one sharp observable `X`, Hermitian matrix `ρ`, and outcome `x` of positive
probability, the conditional state `instrumentCondState (luedersInstrument X) ρ x` equals
`X x`. -/
theorem instrumentCondState_luedersInstrument_eq_of_pos {Ω n : Type*}
    [Fintype Ω] [Fintype n] [DecidableEq n]
    {X : Ω → Matrix n n ℂ} (hX : IsRankOneSharpObservable X)
    {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) {x : Ω}
    (hpos : 0 < (X x * ρ * X x).trace.re) :
    instrumentCondState (luedersInstrument X) ρ x = X x := by
  have hlued : luedersInstrument X x ρ = X x * ρ * X x :=
    hX.isSharpObservable.luedersInstrument_apply x ρ
  have hre : (luedersInstrument X x ρ).trace.re = (ρ * X x).trace.re := by
    rw [← instrumentProb_apply,
      instrumentProb_luedersInstrument_eq_re_trace_mul hX.isSharpObservable ρ x]
  have htr_real : (ρ * X x).trace = (((ρ * X x).trace.re : ℝ) : ℂ) :=
    hX.isSharpObservable.isPOVM.trace_mul_eq_ofReal_re hρ x
  have hpos_lued : 0 < (luedersInstrument X x ρ).trace.re := by rwa [hlued]
  have hne : (ρ * X x).trace.re ≠ 0 := by rw [← hre]; exact hpos_lued.ne'
  have htr_eq : ((ρ * X x).trace • X x).trace.re = (ρ * X x).trace.re := by
    rw [← hX.mul_mul_self ρ x, ← hlued, hre]
  have hsmul : (ρ * X x).trace • X x = (ρ * X x).trace.re • X x := by
    rw [← Complex.coe_smul, ← htr_real]
  rw [instrumentCondState_pos_apply hpos_lued, hlued, hX.mul_mul_self ρ x, htr_eq, hsmul,
    smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- For a rank-one sharp observable `X` and density matrix `ρ`, every outcome `x` satisfies
`p_x * S(ρ_x) = 0`. -/
theorem instrumentProb_mul_vonNeumannEntropy_luedersInstrument_eq_zero {Ω n : Type*}
    [Fintype Ω] [Fintype n] [DecidableEq n]
    {X : Ω → Matrix n n ℂ} (hX : IsRankOneSharpObservable X)
    {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (x : Ω) :
    instrumentProb (luedersInstrument X) ρ x *
      (instrumentCondState (luedersInstrument X) ρ x).vonNeumannEntropy = 0 := by
  by_cases h0 : (luedersInstrument X x ρ).trace.re = 0
  · rw [instrumentProb_apply, h0, zero_mul]
  · have hM : (luedersInstrument X x ρ).PosSemidef :=
      hX.isSharpObservable.isCompatibleInstrument_luedersInstrument.isQuantumInstrument.posSemidef
        hρ.posSemidef x
    have hpos : 0 < (luedersInstrument X x ρ).trace.re :=
      hM.re_trace_pos_of_ne_zero fun hM0 ↦ h0 (by simp [hM0])
    rw [hX.isSharpObservable.luedersInstrument_apply x ρ] at hpos
    rw [instrumentCondState_luedersInstrument_eq_of_pos hX hρ.isHermitian hpos,
      hX.vonNeumannEntropy_eq_zero x, mul_zero]

/-- Replacing conditional states `instrumentCondState (luedersInstrument X) ρ x` by `X x` inside
`p_x * S(Λ(ρ_x))` holds identically for all outcomes, including zero-probability outcomes. -/
theorem instrumentProb_mul_vonNeumannEntropy_map_luedersInstrument {Ω n n₂ : Type*}
    [Fintype Ω] [Fintype n] [DecidableEq n] [Fintype n₂] [DecidableEq n₂]
    {X : Ω → Matrix n n ℂ} (hX : IsRankOneSharpObservable X)
    {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix)
    (Λ : Matrix n n ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) (x : Ω) :
    instrumentProb (luedersInstrument X) ρ x *
        (Λ (instrumentCondState (luedersInstrument X) ρ x)).vonNeumannEntropy =
      instrumentProb (luedersInstrument X) ρ x * (Λ (X x)).vonNeumannEntropy := by
  by_cases h0 : (luedersInstrument X x ρ).trace.re = 0
  · simp only [instrumentProb_apply, h0, zero_mul]
  · have hM : (luedersInstrument X x ρ).PosSemidef :=
      hX.isSharpObservable.isCompatibleInstrument_luedersInstrument.isQuantumInstrument.posSemidef
        hρ.posSemidef x
    have hpos : 0 < (luedersInstrument X x ρ).trace.re :=
      hM.re_trace_pos_of_ne_zero fun hM0 ↦ h0 (by simp [hM0])
    rw [hX.isSharpObservable.luedersInstrument_apply x ρ] at hpos
    rw [instrumentCondState_luedersInstrument_eq_of_pos hX hρ.isHermitian hpos]

/-- For a rank-one sharp observable `X`, the instrument Holevo quantity of `luedersInstrument X`
equals the entropy of the Lüders post-measurement state `S(N_X(ρ))`. -/
theorem instrumentHolevo_luedersInstrument_eq_of_isRankOneSharpObservable {Ω n : Type*}
    [Fintype Ω] [Fintype n] [DecidableEq n]
    {X : Ω → Matrix n n ℂ} (hX : IsRankOneSharpObservable X)
    {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    instrumentHolevo (luedersInstrument X) ρ = (luedersChannel X ρ).vonNeumannEntropy := by
  have hlc : instrumentChannel (luedersInstrument X) = luedersChannel X := by
    rw [luedersChannel_def, naimarkParentChannel_def, luedersInstrument_def]
  rw [instrumentHolevo_eq_vonNeumannEntropy
      hX.isSharpObservable.isCompatibleInstrument_luedersInstrument.isQuantumInstrument hρ, hlc]
  simp_rw [instrumentProb_mul_vonNeumannEntropy_luedersInstrument_eq_zero hX hρ]
  simp

/-- Conditional-state form of Eq. (26): for rank-one sharp `X`,
`sharpModifiedIPC ρ X Y = ∑ x, p_x * S(N_Y(ρ_x)) - oldIPC ρ X Y`. -/
theorem sharpModifiedIPC_eq_sub_oldIPC_condState {Ω₁ Ω₂ n : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n] [DecidableEq n]
    {X : Ω₁ → Matrix n n ℂ} (hX : IsRankOneSharpObservable X) (Y : Ω₂ → Matrix n n ℂ)
    {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    sharpModifiedIPC ρ X Y =
      ∑ x, instrumentProb (luedersInstrument X) ρ x *
          (luedersChannel Y (instrumentCondState (luedersInstrument X) ρ x)).vonNeumannEntropy -
        oldIPC ρ X Y := by
  rw [← sharpPOVMModifiedIPC_one_eq_sharpModifiedIPC,
    sharpPOVMModifiedIPC_eq hX.isSharpObservable (1 : Matrix n n ℂ) Y hρ,
    ← luedersChannel_def, oldIPC_eq_sub_vonNeumannEntropy]
  simp_rw [instrumentProb_mul_vonNeumannEntropy_luedersInstrument_eq_zero hX hρ]
  simp only [Finset.sum_const_zero, sub_zero]
  ring

/-- **Equation (26)**: for a rank-one sharp observable `X`,
`sharpModifiedIPC ρ X Y = ∑ x, p_x * S(N_Y(X x)) - oldIPC ρ X Y`. -/
theorem sharpModifiedIPC_eq_sub_oldIPC {Ω₁ Ω₂ n : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n] [DecidableEq n]
    {X : Ω₁ → Matrix n n ℂ} (hX : IsRankOneSharpObservable X) (Y : Ω₂ → Matrix n n ℂ)
    {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    sharpModifiedIPC ρ X Y =
      ∑ x, instrumentProb (luedersInstrument X) ρ x * (luedersChannel Y (X x)).vonNeumannEntropy -
        oldIPC ρ X Y := by
  rw [sharpModifiedIPC_eq_sub_oldIPC_condState hX Y hρ]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦
    instrumentProb_mul_vonNeumannEntropy_map_luedersInstrument hX hρ (luedersChannel Y) x

/-- Any operator `A` commuting with all effects of a sharp observable `Y` is a fixed point of the
Lüders channel `luedersChannel Y`. -/
theorem luedersChannel_eq_self_of_isSharpObservable_commute {Ω n : Type*}
    [Fintype Ω] [Fintype n] [DecidableEq n]
    {Y : Ω → Matrix n n ℂ} (hY : IsSharpObservable Y)
    {A : Matrix n n ℂ} (hcomm : ∀ j, Commute A (Y j)) :
    luedersChannel Y A = A := by
  rw [hY.luedersChannel_apply]
  have hterm (j : Ω) : Y j * A * Y j = A * Y j := by
    rw [(hcomm j).symm.eq, Matrix.mul_assoc, hY.mul_self j]
  simp_rw [hterm, ← Matrix.mul_sum, hY.isPOVM.sum_eq_one, Matrix.mul_one]

/-- The modified IPC vanishes for every pair of commuting rank-one sharp observables `X` and `Y`
on every density matrix `ρ`. -/
theorem sharpModifiedIPC_eq_zero_of_commute {Ω₁ Ω₂ n : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n] [DecidableEq n]
    {X : Ω₁ → Matrix n n ℂ} (hX : IsRankOneSharpObservable X)
    {Y : Ω₂ → Matrix n n ℂ} (hY : IsRankOneSharpObservable Y)
    (hcomm : ∀ i j, Commute (X i) (Y j))
    {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    sharpModifiedIPC ρ X Y = 0 := by
  rw [sharpModifiedIPC_eq_sub_oldIPC hX Y hρ,
    oldIPC_eq_zero_of_isRankOneSharpObservable_commute hX hY hcomm ρ, sub_zero]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [luedersChannel_eq_self_of_isSharpObservable_commute hY.isSharpObservable (hcomm x),
    hX.vonNeumannEntropy_eq_zero x, mul_zero]

/-- Measuring the same rank-one sharp observable `X` twice yields zero modified IPC. -/
theorem sharpModifiedIPC_self_eq_zero {Ω n : Type*} [Fintype Ω] [Fintype n] [DecidableEq n]
    {X : Ω → Matrix n n ℂ} (hX : IsRankOneSharpObservable X)
    {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    sharpModifiedIPC ρ X X = 0 := by
  refine sharpModifiedIPC_eq_zero_of_commute hX hX (fun i j ↦ ?_) hρ
  by_cases hij : i = j
  · subst hij; exact Commute.refl (X i)
  · rw [Commute, SemiconjBy, hX.isSharpObservable.mul_eq_zero_of_ne hij,
      hX.isSharpObservable.mul_eq_zero_of_ne (Ne.symm hij)]

end RankOneSimplification

/-! ### Section III.D & Example 1: Qubit Pauli POVMs, Non-Uniqueness, and QKD Detection -/

section QubitPauliAndExample1

/-- Computational-basis (`σ_z`) rank-one sharp observable on a qubit:
`0 ↦ |0⟩⟨0|`, `1 ↦ |1⟩⟨1|`. -/
def pauliZPOVM (x : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.single x x 1

theorem pauliZPOVM_def : pauliZPOVM = fun x : Fin 2 ↦ Matrix.single x x 1 := by rfl

@[simp, grind =]
theorem pauliZPOVM_apply (x : Fin 2) : pauliZPOVM x = Matrix.single x x 1 := by rfl

/-- Hadamard-basis (`σ_x`) rank-one sharp observable on a qubit: `0 ↦ |+⟩⟨+|`, `1 ↦ |-⟩⟨-|`. -/
def pauliXPOVM (x : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if x = 0 then Matrix.of fun _ _ ↦ (2⁻¹ : ℂ) else (2⁻¹ : ℂ) • !![1, -1; -1, 1]

theorem pauliXPOVM_def :
    pauliXPOVM = fun x : Fin 2 ↦
      if x = 0 then Matrix.of fun _ _ ↦ (2⁻¹ : ℂ) else (2⁻¹ : ℂ) • !![1, -1; -1, 1] := by rfl

@[simp, grind =]
theorem pauliXPOVM_apply (x : Fin 2) :
    pauliXPOVM x =
      if x = 0 then Matrix.of fun _ _ ↦ (2⁻¹ : ℂ) else (2⁻¹ : ℂ) • !![1, -1; -1, 1] := by rfl

theorem pauliXPOVM_zero : pauliXPOVM 0 = Matrix.of fun _ _ ↦ (2⁻¹ : ℂ) := by
  simp [pauliXPOVM_apply]

theorem pauliXPOVM_one : pauliXPOVM 1 = (2⁻¹ : ℂ) • !![1, -1; -1, 1] := by
  simp [pauliXPOVM_apply]

/-- `pauliZPOVM` is a rank-one sharp observable on `Fin 2`. -/
theorem isRankOneSharpObservable_pauliZPOVM : IsRankOneSharpObservable pauliZPOVM := by
  have hvec (x : Fin 2) :
      star (Pi.single x (1 : ℂ)) ⬝ᵥ (Pi.single x (1 : ℂ)) = 1 ∧
        pauliZPOVM x = vecMulVec (Pi.single x (1 : ℂ)) (star (Pi.single x (1 : ℂ))) := by
    refine ⟨?_, ?_⟩
    · simp only [dotProduct, Pi.star_apply, Pi.single_apply]
      rw [Finset.sum_eq_single x (fun y _ hy ↦ by simp [hy]) (by simp)]
      simp
    · ext a b
      fin_cases x <;> fin_cases a <;> fin_cases b <;> simp [pauliZPOVM_apply, vecMulVec_apply]
  refine isRankOneSharpObservable_iff.mpr ⟨isSharpObservable_iff.mpr ⟨isPOVM_iff.mpr ⟨?_, ?_⟩,
    ?_⟩, fun x ↦ ⟨Pi.single x (1 : ℂ), hvec x⟩⟩
  · intro x
    rw [(hvec x).2]
    exact posSemidef_vecMulVec_self_star _
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [pauliZPOVM_apply, Fin.sum_univ_two]
  · intro x
    fin_cases x <;> ext a b <;>
      fin_cases a <;> fin_cases b <;> simp [pauliZPOVM_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- `pauliXPOVM` is a rank-one sharp observable on `Fin 2`. -/
theorem isRankOneSharpObservable_pauliXPOVM : IsRankOneSharpObservable pauliXPOVM := by
  let c : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  have hc_star : star c = c := by simp [c]
  have hcc : c * c = (2⁻¹ : ℂ) := by
    dsimp only [c]
    rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  let v₀ : Fin 2 → ℂ := ![c, c]
  let v₁ : Fin 2 → ℂ := ![c, -c]
  have hv₀_norm : star v₀ ⬝ᵥ v₀ = 1 := by
    simp only [v₀, dotProduct, Pi.star_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, hc_star, hcc]
    norm_num
  have hv₁_norm : star v₁ ⬝ᵥ v₁ = 1 := by
    simp only [v₁, dotProduct, Pi.star_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_neg, hc_star, neg_mul_neg, hcc]
    norm_num
  have hv₀_mat : pauliXPOVM 0 = vecMulVec v₀ (star v₀) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [v₀, vecMulVec_apply, hc_star, hcc]
  have hv₁_mat : pauliXPOVM 1 = vecMulVec v₁ (star v₁) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [v₁, vecMulVec_apply, hc_star, hcc]
  refine isRankOneSharpObservable_iff.mpr ⟨isSharpObservable_iff.mpr ⟨isPOVM_iff.mpr ⟨?_, ?_⟩,
    ?_⟩, ?_⟩
  · intro x
    fin_cases x
    · change (pauliXPOVM 0).PosSemidef
      rw [hv₀_mat]; exact posSemidef_vecMulVec_self_star v₀
    · change (pauliXPOVM 1).PosSemidef
      rw [hv₁_mat]; exact posSemidef_vecMulVec_self_star v₁
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Fin.sum_univ_two] <;> norm_num
  · intro x
    fin_cases x <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · intro x
    fin_cases x
    · exact ⟨v₀, hv₀_norm, hv₀_mat⟩
    · exact ⟨v₁, hv₁_norm, hv₁_mat⟩

private lemma isQuantumChannel_krausConjLinearMap_of_isometry {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] {U : Matrix n₂ n₁ ℂ} (hU : Uᴴ * U = 1) :
    IsQuantumChannel (krausConjLinearMap U) := by
  refine isQuantumChannel_iff.mpr ⟨isCPMap_conj U, fun X ↦ ?_⟩
  rw [krausConjLinearMap_apply, Matrix.trace_mul_cycle, hU, Matrix.one_mul]

/-- **Non-uniqueness of Holevo-maximizing instruments in Eqs. (22)–(24)**:
On `ρ = (2⁻¹) • 1` with `X = Y = pauliZPOVM`, both the Lüders instrument
`Φ₁ = luedersInstrument X` and its Hadamard-rotated post-processing
`Φ₂ = composeInstrument (krausConjLinearMap H) Φ₁` belong to `compatibleInstruments (Fin 2) X` and
attain `constrainedMaxHolevo (Fin 2) ρ X = log 2`, yet
`modifiedInfoLeak Φ₁ (luedersInstrument Y) ρ = 0` while
`modifiedInfoLeak Φ₂ (luedersInstrument Y) ρ = log 2`. -/
theorem exists_nonunique_maximizer_modifiedInfoLeak :
    ∃ (ρ : Matrix (Fin 2) (Fin 2) ℂ) (X Y : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (Φ₁ Φ₂ : Fin 2 → (Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)),
      ρ.IsDensityMatrix ∧ IsRankOneSharpObservable X ∧ IsRankOneSharpObservable Y ∧
      Φ₁ ∈ compatibleInstruments (Fin 2) X ∧ Φ₂ ∈ compatibleInstruments (Fin 2) X ∧
      instrumentHolevo Φ₁ ρ = constrainedMaxHolevo (Fin 2) ρ X ∧
      instrumentHolevo Φ₂ ρ = constrainedMaxHolevo (Fin 2) ρ X ∧
      modifiedInfoLeak Φ₁ (luedersInstrument Y) ρ = 0 ∧
      modifiedInfoLeak Φ₂ (luedersInstrument Y) ρ = Real.log 2 ∧
      modifiedInfoLeak Φ₁ (luedersInstrument Y) ρ ≠
        modifiedInfoLeak Φ₂ (luedersInstrument Y) ρ := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hρ_eq : ρ = (Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp [ρ]
  have hρ : ρ.IsDensityMatrix := by
    rw [hρ_eq]; exact Matrix.isDensityMatrix_inv_card_smul_one
  let c : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  have hc_star : starRingEnd ℂ c = c := by simp [c]
  have hcc : c * c = (2⁻¹ : ℂ) := by
    dsimp only [c]
    rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hc_mul_star : c * starRingEnd ℂ c = (2⁻¹ : ℂ) := by rw [hc_star, hcc]
  have hstar_mul_c : starRingEnd ℂ c * c = (2⁻¹ : ℂ) := by rw [hc_star, hcc]
  let H : Matrix (Fin 2) (Fin 2) ℂ := !![c, c; c, -c]
  have hHH : Hᴴ * H = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, Matrix.mul_apply, Fin.sum_univ_two, hstar_mul_c] <;> norm_num
  have hH_chan : IsQuantumChannel (krausConjLinearMap H) :=
    isQuantumChannel_krausConjLinearMap_of_isometry hHH
  let Φ₁ : Fin 2 → (Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :=
    luedersInstrument pauliZPOVM
  let Φ₂ : Fin 2 → (Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :=
    composeInstrument (krausConjLinearMap H) Φ₁
  have hZ : IsRankOneSharpObservable pauliZPOVM := isRankOneSharpObservable_pauliZPOVM
  have hΦ₁_mem : Φ₁ ∈ compatibleInstruments (Fin 2) pauliZPOVM :=
    mem_compatibleInstruments_iff.mpr
      hZ.isSharpObservable.isCompatibleInstrument_luedersInstrument
  have hΦ₂_mem : Φ₂ ∈ compatibleInstruments (Fin 2) pauliZPOVM :=
    mem_compatibleInstruments_iff.mpr
      (hZ.isSharpObservable.isCompatibleInstrument_luedersInstrument.composeInstrument hH_chan)
  have hmax_eq : constrainedMaxHolevo (Fin 2) ρ pauliZPOVM = instrumentHolevo Φ₁ ρ :=
    constrainedMaxHolevo_of_isSharpObservable hZ.isSharpObservable hρ
  have hL_rho : luedersChannel pauliZPOVM ρ = ρ := by
    dsimp only [ρ]
    rw [← Complex.coe_smul, map_smul, hZ.isSharpObservable.luedersChannel_one]
  have hS_rho : ρ.vonNeumannEntropy = Real.log 2 := by
    rw [hρ_eq, Matrix.vonNeumannEntropy_inv_card_smul_one, Fintype.card_fin]
    norm_num
  have hHolevo₁ : instrumentHolevo Φ₁ ρ = constrainedMaxHolevo (Fin 2) ρ pauliZPOVM :=
    hmax_eq.symm
  have hH_rho : krausConjLinearMap H ρ = ρ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [krausConjLinearMap_apply, H, ρ, Complex.real_smul, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two, hc_mul_star] <;> norm_num
  have hlc : instrumentChannel Φ₁ = luedersChannel pauliZPOVM := by
    dsimp only [Φ₁]
    rw [luedersChannel_def, naimarkParentChannel_def, luedersInstrument_def]
  have hΦ₂_chan : instrumentChannel Φ₂ ρ = ρ := by
    rw [instrumentChannel_composeInstrument, LinearMap.comp_apply, hlc, hL_rho, hH_rho]
  have hΦ₂_ent (x : Fin 2) :
      instrumentProb Φ₂ ρ x * (instrumentCondState Φ₂ ρ x).vonNeumannEntropy = 0 := by
    rw [instrumentProb_mul_vonNeumannEntropy_instrumentCondState
      ((mem_compatibleInstruments_iff.mp hΦ₂_mem).isQuantumInstrument.isCPMap x)
      hρ.posSemidef]
    have hΦ₂_apply : Φ₂ x ρ = (2⁻¹ : ℝ) • (H * pauliZPOVM x * Hᴴ) := by
      rw [composeInstrument_apply, krausConjLinearMap_apply]
      have hΦ₁x : Φ₁ x ρ = (2⁻¹ : ℝ) • pauliZPOVM x := by
        rw [hZ.isSharpObservable.luedersInstrument_apply]
        fin_cases x <;> ext i j <;>
          fin_cases i <;> fin_cases j <;>
          simp [ρ, pauliZPOVM_apply, Complex.real_smul, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hΦ₁x, ← Complex.coe_smul, Matrix.mul_smul, Matrix.smul_mul, Complex.coe_smul]
    have hprob : instrumentProb Φ₂ ρ x = 2⁻¹ := by
      rw [instrumentProb_apply, hΦ₂_apply, Matrix.trace_smul,
        Matrix.trace_conj_of_conjTranspose_mul_self hHH, hZ.trace_eq_one x]
      simp [Complex.real_smul]
    have hH_herm : (H * pauliZPOVM x * Hᴴ).IsHermitian :=
      (isHermitian_conj_iff_of_conjTranspose_mul_self hHH).mpr
        (hZ.isSharpObservable.isPOVM.isHermitian x)
    have hsmul_ent := hH_herm.vonNeumannEntropy_smul (2⁻¹ : ℝ)
    rw [Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hHH,
      hZ.vonNeumannEntropy_eq_zero x, mul_zero, zero_add,
      Matrix.trace_conj_of_conjTranspose_mul_self hHH, hZ.trace_eq_one x,
      RCLike.one_re, mul_one] at hsmul_ent
    rw [hΦ₂_apply, hsmul_ent, hprob, sub_self]
  have hHolevo₂ : instrumentHolevo Φ₂ ρ = constrainedMaxHolevo (Fin 2) ρ pauliZPOVM := by
    rw [instrumentHolevo_eq_vonNeumannEntropy
      (mem_compatibleInstruments_iff.mp hΦ₂_mem).isQuantumInstrument hρ, hΦ₂_chan]
    simp_rw [hΦ₂_ent]
    rw [Finset.sum_const_zero, sub_zero, hmax_eq,
      instrumentHolevo_luedersInstrument_eq_of_isRankOneSharpObservable hZ hρ, hL_rho]
  have hleak₁ : modifiedInfoLeak Φ₁ (luedersInstrument pauliZPOVM) ρ = 0 := by
    change sharpModifiedIPC ρ pauliZPOVM pauliZPOVM = 0
    exact sharpModifiedIPC_self_eq_zero hZ hρ
  have hH_pauliZ (x : Fin 2) : H * pauliZPOVM x * Hᴴ = pauliXPOVM x := by
    fin_cases x <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [H, pauliZPOVM_apply, pauliXPOVM_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two, hc_mul_star]
  have hdephase (x : Fin 2) :
      luedersChannel pauliZPOVM (pauliXPOVM x) = ρ := by
    rw [hZ.isSharpObservable.luedersChannel_apply]
    fin_cases x <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [ρ, pauliZPOVM_apply, pauliXPOVM_apply, Complex.real_smul, Fin.sum_univ_two]
  have hpost_ent₂ :
      postInstrumentHolevo Φ₂ (luedersChannel pauliZPOVM) ρ = 0 := by
    have hchan_eq : luedersChannel pauliZPOVM (instrumentChannel Φ₂ ρ) = ρ := by
      rw [hΦ₂_chan, hL_rho]
    rw [postInstrumentHolevo_eq_vonNeumannEntropy
      (mem_compatibleInstruments_iff.mp hΦ₂_mem).isQuantumInstrument
      (luedersChannel pauliZPOVM) hρ, hchan_eq]
    have hprob2 (x : Fin 2) : instrumentProb Φ₂ ρ x = 2⁻¹ := by
      rw [instrumentProb_composeInstrument hH_chan.trace_eq,
        instrumentProb_luedersInstrument_eq_re_trace_mul hZ.isSharpObservable ρ x]
      simp [ρ, pauliZPOVM_apply, Complex.real_smul]
    have hcond_dephase (x : Fin 2) :
        luedersChannel pauliZPOVM (instrumentCondState Φ₂ ρ x) = ρ := by
      have hΦ₂_pos : 0 < (Φ₂ x ρ).trace.re := by
        rw [← instrumentProb_apply, hprob2 x]; norm_num
      have hΦ₁_pos : 0 < (pauliZPOVM x * ρ * pauliZPOVM x).trace.re := by
        rw [← hZ.isSharpObservable.luedersInstrument_apply x ρ, ← instrumentProb_apply]
        have heq := instrumentProb_composeInstrument hH_chan.trace_eq Φ₁ ρ x
        have hprob2x := hprob2 x
        dsimp only [Φ₂] at hprob2x
        rw [heq] at hprob2x
        rw [hprob2x]; norm_num
      have hcond1 : instrumentCondState Φ₁ ρ x = pauliZPOVM x :=
        instrumentCondState_luedersInstrument_eq_of_pos hZ hρ.isHermitian hΦ₁_pos
      have hcond2 :
          instrumentCondState Φ₂ ρ x = krausConjLinearMap H (instrumentCondState Φ₁ ρ x) := by
        rw [instrumentCondState_pos_apply hΦ₂_pos, composeInstrument_apply, hH_chan.trace_eq,
          ← LinearMap.map_smul_of_tower, ← instrumentCondState_pos_apply (by
            rw [hZ.isSharpObservable.luedersInstrument_apply x ρ]; exact hΦ₁_pos)]
      rw [hcond2, hcond1, krausConjLinearMap_apply, hH_pauliZ x, hdephase x]
    simp_rw [hcond_dephase, hprob2, Fin.sum_univ_two]
    ring
  have hleak₂ : modifiedInfoLeak Φ₂ (luedersInstrument pauliZPOVM) ρ = Real.log 2 := by
    rw [modifiedInfoLeak_def, hlc, hpost_ent₂, sub_zero, hHolevo₂, hmax_eq,
      instrumentHolevo_luedersInstrument_eq_of_isRankOneSharpObservable hZ hρ, hL_rho, hS_rho]
  refine ⟨ρ, pauliZPOVM, pauliZPOVM, Φ₁, Φ₂, hρ, hZ, hZ, hΦ₁_mem, hΦ₂_mem,
    hHolevo₁, hHolevo₂, hleak₁, hleak₂, ?_⟩
  rw [hleak₁, hleak₂]
  exact ne_of_lt (Real.log_pos (by norm_num))

/-- Measuring `pauliXPOVM` via its Lüders channel on any `pauliZPOVM x` projector produces the
maximally mixed qubit state `(2⁻¹) • 1`. -/
theorem luedersChannel_pauliXPOVM_pauliZPOVM (x : Fin 2) :
    luedersChannel pauliXPOVM (pauliZPOVM x) =
      (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [isRankOneSharpObservable_pauliXPOVM.isSharpObservable.luedersChannel_apply]
  fin_cases x <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliZPOVM_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Complex.real_smul] <;> norm_num

/-- Measuring `pauliZPOVM` via its Lüders channel on any `pauliXPOVM x` projector produces the
maximally mixed qubit state `(2⁻¹) • 1`. -/
theorem luedersChannel_pauliZPOVM_pauliXPOVM (x : Fin 2) :
    luedersChannel pauliZPOVM (pauliXPOVM x) =
      (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [isRankOneSharpObservable_pauliZPOVM.isSharpObservable.luedersChannel_apply]
  fin_cases x <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliZPOVM_apply, Fin.sum_univ_two, Complex.real_smul]

private lemma sharpModifiedIPC_inv_card_smul_one_cross {Ω₁ Ω₂ n : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n] [DecidableEq n] [Nonempty n]
    {X : Ω₁ → Matrix n n ℂ} (hX : IsRankOneSharpObservable X)
    {Y : Ω₂ → Matrix n n ℂ} (hY : IsSharpObservable Y)
    (hcross : ∀ x : Ω₁, luedersChannel Y (X x) = (Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)) :
    sharpModifiedIPC ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)) X Y =
      Real.log (Fintype.card n) := by
  let ρ : Matrix n n ℂ := (Fintype.card n : ℝ)⁻¹ • 1
  have hρ : ρ.IsDensityMatrix := Matrix.isDensityMatrix_inv_card_smul_one
  rw [sharpModifiedIPC_eq_sub_oldIPC hX Y hρ,
    oldIPC_inv_card_smul_one hX.isSharpObservable hY, sub_zero]
  simp_rw [hcross, Matrix.vonNeumannEntropy_inv_card_smul_one]
  rw [← Finset.sum_mul,
    instrumentProb_sum_eq_one
      hX.isSharpObservable.isCompatibleInstrument_luedersInstrument.isQuantumInstrument hρ,
    one_mul]

/-- In Example 1, `sharpModifiedIPC ((2⁻¹) • 1) pauliZPOVM pauliXPOVM = log 2`. -/
theorem sharpModifiedIPC_inv_card_smul_one_pauliZ_pauliX :
    sharpModifiedIPC ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) pauliZPOVM pauliXPOVM =
      Real.log 2 := by
  have hρ_eq : ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by simp
  rw [hρ_eq, sharpModifiedIPC_inv_card_smul_one_cross isRankOneSharpObservable_pauliZPOVM
    isRankOneSharpObservable_pauliXPOVM.isSharpObservable (fun x ↦ by
      simpa using luedersChannel_pauliXPOVM_pauliZPOVM x)]
  norm_num

/-- In Example 1, `sharpModifiedIPC ((2⁻¹) • 1) pauliXPOVM pauliZPOVM = log 2`. -/
theorem sharpModifiedIPC_inv_card_smul_one_pauliX_pauliZ :
    sharpModifiedIPC ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) pauliXPOVM pauliZPOVM =
      Real.log 2 := by
  have hρ_eq : ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by simp
  rw [hρ_eq, sharpModifiedIPC_inv_card_smul_one_cross isRankOneSharpObservable_pauliXPOVM
    isRankOneSharpObservable_pauliZPOVM.isSharpObservable (fun x ↦ by
      simpa using luedersChannel_pauliZPOVM_pauliXPOVM x)]
  norm_num

/-- In Example 1, `sharpModifiedIPC ((2⁻¹) • 1) pauliZPOVM pauliZPOVM = 0`. -/
theorem sharpModifiedIPC_inv_card_smul_one_pauliZ_pauliZ :
    sharpModifiedIPC ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) pauliZPOVM pauliZPOVM = 0 := by
  have hρ_eq : ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by simp
  rw [hρ_eq]
  exact sharpModifiedIPC_self_eq_zero isRankOneSharpObservable_pauliZPOVM
    Matrix.isDensityMatrix_inv_card_smul_one

/-- In Example 1, `sharpModifiedIPC ((2⁻¹) • 1) pauliXPOVM pauliXPOVM = 0`. -/
theorem sharpModifiedIPC_inv_card_smul_one_pauliX_pauliX :
    sharpModifiedIPC ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) pauliXPOVM pauliXPOVM = 0 := by
  have hρ_eq : ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by simp
  rw [hρ_eq]
  exact sharpModifiedIPC_self_eq_zero isRankOneSharpObservable_pauliXPOVM
    Matrix.isDensityMatrix_inv_card_smul_one

/-- Average original IPC in Example 1 (Eq. (27)): uniform average over Alice and Eve independently
choosing `σ_z` or `σ_x` on the maximally mixed qubit state `(2⁻¹) • 1`. -/
def example1OldAvg : ℝ :=
  (4⁻¹ : ℝ) * oldIPC ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) pauliZPOVM pauliZPOVM +
  (4⁻¹ : ℝ) * oldIPC ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) pauliZPOVM pauliXPOVM +
  (4⁻¹ : ℝ) * oldIPC ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) pauliXPOVM pauliZPOVM +
  (4⁻¹ : ℝ) * oldIPC ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) pauliXPOVM pauliXPOVM

theorem example1OldAvg_def :
    example1OldAvg =
      (4⁻¹ : ℝ) * oldIPC ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) pauliZPOVM pauliZPOVM +
      (4⁻¹ : ℝ) * oldIPC ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) pauliZPOVM pauliXPOVM +
      (4⁻¹ : ℝ) * oldIPC ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) pauliXPOVM pauliZPOVM +
      (4⁻¹ : ℝ) * oldIPC ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) pauliXPOVM pauliXPOVM := by
  rfl

/-- **Equation (27)**: the average original IPC in Example 1 vanishes identically (`= 0`), failing
to detect Eve's eavesdropping on the maximally mixed state. -/
theorem example1OldAvg_eq_zero : example1OldAvg = 0 := by
  have hρ_eq : ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by simp
  have hZ := isRankOneSharpObservable_pauliZPOVM.isSharpObservable
  have hX := isRankOneSharpObservable_pauliXPOVM.isSharpObservable
  rw [example1OldAvg_def, hρ_eq,
    oldIPC_inv_card_smul_one hZ hZ, oldIPC_inv_card_smul_one hZ hX,
    oldIPC_inv_card_smul_one hX hZ, oldIPC_inv_card_smul_one hX hX]
  ring

/-- Average modified IPC in Example 1 (Eq. (28)): uniform average over Alice and Eve independently
choosing `σ_z` or `σ_x` on the maximally mixed qubit state `(2⁻¹) • 1`. -/
def example1ModifiedAvg : ℝ :=
  (4⁻¹ : ℝ) *
    sharpModifiedIPC ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) pauliZPOVM pauliZPOVM +
  (4⁻¹ : ℝ) *
    sharpModifiedIPC ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) pauliZPOVM pauliXPOVM +
  (4⁻¹ : ℝ) *
    sharpModifiedIPC ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) pauliXPOVM pauliZPOVM +
  (4⁻¹ : ℝ) *
    sharpModifiedIPC ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) pauliXPOVM pauliXPOVM

theorem example1ModifiedAvg_def :
    example1ModifiedAvg =
      (4⁻¹ : ℝ) *
        sharpModifiedIPC ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) pauliZPOVM pauliZPOVM +
      (4⁻¹ : ℝ) *
        sharpModifiedIPC ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) pauliZPOVM pauliXPOVM +
      (4⁻¹ : ℝ) *
        sharpModifiedIPC ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) pauliXPOVM pauliZPOVM +
      (4⁻¹ : ℝ) *
        sharpModifiedIPC ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) pauliXPOVM pauliXPOVM := by
  rfl

/-- **Equation (28)**: the average modified IPC in Example 1 equals `(1/2) * log 2`. -/
theorem example1ModifiedAvg_eq : example1ModifiedAvg = (2⁻¹ : ℝ) * Real.log 2 := by
  rw [example1ModifiedAvg_def,
    sharpModifiedIPC_inv_card_smul_one_pauliZ_pauliZ,
    sharpModifiedIPC_inv_card_smul_one_pauliZ_pauliX,
    sharpModifiedIPC_inv_card_smul_one_pauliX_pauliZ,
    sharpModifiedIPC_inv_card_smul_one_pauliX_pauliX]
  ring

theorem example1ModifiedAvg_pos : 0 < example1ModifiedAvg := by
  rw [example1ModifiedAvg_eq]
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

theorem example1ModifiedAvg_ne_zero : example1ModifiedAvg ≠ 0 :=
  example1ModifiedAvg_pos.ne'

/-- Optimality of `example1ModifiedAvg`: if Eve uses any `pauliZPOVM`-compatible instrument `Φ_Z`
and `pauliXPOVM`-compatible instrument `Φ_X` instead of the Lüders parent instruments, her average
modified information leak is at least `example1ModifiedAvg`. -/
theorem example1ModifiedAvg_le {n₃ n₄ : Type*}
    [Fintype n₃] [DecidableEq n₃] [Fintype n₄] [DecidableEq n₄]
    {Φ_Z : Fin 2 → (Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ)}
    (hΦ_Z : Φ_Z ∈ compatibleInstruments n₃ pauliZPOVM)
    {Φ_X : Fin 2 → (Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix n₄ n₄ ℂ)}
    (hΦ_X : Φ_X ∈ compatibleInstruments n₄ pauliXPOVM) :
    example1ModifiedAvg ≤
      (4⁻¹ : ℝ) *
        (modifiedInfoLeak (luedersInstrument pauliZPOVM) Φ_Z
            ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
          modifiedInfoLeak (luedersInstrument pauliZPOVM) Φ_X
            ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
          modifiedInfoLeak (luedersInstrument pauliXPOVM) Φ_Z
            ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
          modifiedInfoLeak (luedersInstrument pauliXPOVM) Φ_X
            ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
  have hρ : ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsDensityMatrix := by
    have hρ_eq : ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        (Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by simp
    rw [hρ_eq]; exact Matrix.isDensityMatrix_inv_card_smul_one
  have hZ := isRankOneSharpObservable_pauliZPOVM.isSharpObservable
  have hX := isRankOneSharpObservable_pauliXPOVM.isSharpObservable
  have h1 := sharpModifiedIPC_le_of_mem hZ hZ hΦ_Z hρ
  have h2 := sharpModifiedIPC_le_of_mem hZ hX hΦ_X hρ
  have h3 := sharpModifiedIPC_le_of_mem hX hZ hΦ_Z hρ
  have h4 := sharpModifiedIPC_le_of_mem hX hX hΦ_X hρ
  rw [example1ModifiedAvg_def]
  linarith

end QubitPauliAndExample1

end Papers.arxiv_2102_07732
