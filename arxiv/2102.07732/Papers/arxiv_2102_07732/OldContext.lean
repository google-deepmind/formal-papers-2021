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

public import PaperLib.InformationTheory.QuantumEntropy.Holevo
public import PaperLib.InformationTheory.QuantumEntropy.ParentChannel

/-!
# Parent-Channel Characterization, Angelo Information Content, and Old IPC

This module formalizes the finite-dimensional preliminary parent-channel characterization
(Section II.C, Theorem 1), Angelo's information content and original incompatibility of physical
context (IPC) measure (Section II.E), and the generalized old-IPC negativity limitation under
completely depolarizing compatible instruments (Section III.A) from arXiv:2102.07732v3, under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2102.07732».parentChannel_characterization`: characterization of the set of
  channels compatible with an observable `A` as the downward-closed cone beneath any Naimark
  parent channel `naimarkParentChannel V A_hat` (`\label{th:parent_channel}`).
- `Papers.«arxiv-2102.07732».angeloInfoContent`: Angelo information content
  `I(ρ) = log d - S(ρ)` (Eq. (12) / `\label{eq:infAngelo}`), with nonnegativity and vanishing on
  the maximally mixed state.
- `Papers.«arxiv-2102.07732».oldContextPostState₁`,
  `Papers.«arxiv-2102.07732».oldContextPostState₂`, `Papers.«arxiv-2102.07732».oldIPC`:
  Lüders sequential post-measurement states and the original IPC measure
  `oldIPC ρ X Y = S(N_Y(N_X(ρ))) - S(N_X(ρ))` (`\label{eq:old_incomp_phys_cont}`), with
  nonnegativity for sharp observables, vanishing on commuting rank-one sharp observables and
  on the maximally mixed state, plus a non-rank-one commuting counterexample showing why rank-one
  is essential.
- `Papers.«arxiv-2102.07732».generalizedOldIPC`: instrument-generalized old IPC
  `I(Λ_A(ρ)) - I((Λ_B ∘ Λ_A)(ρ))`, together with `generalizedOldIPC_depolarizingChannel_nonpos`,
  `exists_generalizedOldIPC_lt_zero`, and `exists_compatibleInstrument_generalizedOldIPC_lt_zero`
  establishing negativity when Eve uses a compatible completely depolarizing instrument
  (Eq. (16)).
-/

public section

noncomputable section

open QuantumInformation Matrix
open scoped ComplexOrder MatrixOrder

namespace Papers.arxiv_2102_07732

/-! ### Section II.C: Parent-Channel Characterization (Theorem 1) -/

section ParentChannel

/-- **Parent-channel characterization**: the set of quantum channels with nonempty output space
`Matrix m m ℂ` compatible with an observable `A` equals the downward closure
`{Λ | IsQuantumChannel Λ ∧ Λ ≼ Λ_A}` of the Naimark parent channel `Λ_A = naimarkParentChannel V
A_hat` for any Naimark extension `(V, A_hat)` of `A`. -/
theorem parentChannel_characterization {Ω n k m : Type*} [Fintype Ω]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [Fintype m] [Nonempty m]
    {A : Ω → Matrix n n ℂ} {V : Matrix k n ℂ} {A_hat : Ω → Matrix k k ℂ}
    (hN : IsNaimarkExtension A V A_hat) :
    compatibleChannelsOfObservable m A =
      {Λ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ |
        IsQuantumChannel Λ ∧ ChannelPreorder Λ (naimarkParentChannel V A_hat)} :=
  hN.compatibleChannelsOfObservable_eq

/-- Pointwise parent-channel compatibility characterization: a linear map `Λ` into a nonempty
matrix algebra is compatible with `A` if and only if `Λ` lies below `naimarkParentChannel V A_hat`
in the channel concatenation preorder. -/
theorem isChannelObservableCompatible_iff_parentChannelPreorder {Ω n k m : Type*} [Fintype Ω]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [Fintype m] [Nonempty m]
    {A : Ω → Matrix n n ℂ} {V : Matrix k n ℂ} {A_hat : Ω → Matrix k k ℂ}
    (hN : IsNaimarkExtension A V A_hat) {Λ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} :
    IsChannelObservableCompatible Λ A ↔ ChannelPreorder Λ (naimarkParentChannel V A_hat) :=
  hN.isChannelObservableCompatible_iff_channelPreorder

/-- Pointwise membership characterization of `compatibleChannelsOfObservable m A` in terms of the
parent-channel preorder. -/
theorem mem_compatibleChannelsOfObservable_iff_parentChannelPreorder {Ω n k m : Type*} [Fintype Ω]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [Fintype m] [Nonempty m]
    {A : Ω → Matrix n n ℂ} {V : Matrix k n ℂ} {A_hat : Ω → Matrix k k ℂ}
    (hN : IsNaimarkExtension A V A_hat) {Λ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} :
    Λ ∈ compatibleChannelsOfObservable m A ↔
      IsQuantumChannel Λ ∧ ChannelPreorder Λ (naimarkParentChannel V A_hat) := by
  rw [parentChannel_characterization hN]
  rfl

/-- Any two Naimark extensions of an observable `A` on nonempty dilation spaces have
concatenation-equivalent parent channels. -/
theorem parentChannel_channelEquiv {Ω n k₁ k₂ : Type*} [Fintype Ω] [Fintype n] [DecidableEq n]
    [Fintype k₁] [DecidableEq k₁] [Nonempty k₁] [Fintype k₂] [DecidableEq k₂] [Nonempty k₂]
    {A : Ω → Matrix n n ℂ} {V₁ : Matrix k₁ n ℂ} {A_hat₁ : Ω → Matrix k₁ k₁ ℂ}
    (hN₁ : IsNaimarkExtension A V₁ A_hat₁)
    {V₂ : Matrix k₂ n ℂ} {A_hat₂ : Ω → Matrix k₂ k₂ ℂ}
    (hN₂ : IsNaimarkExtension A V₂ A_hat₂) :
    ChannelEquiv (naimarkParentChannel V₁ A_hat₁) (naimarkParentChannel V₂ A_hat₂) :=
  channelEquiv_naimarkParentChannel hN₁ hN₂

end ParentChannel

/-! ### Section II.E: Angelo Information Content and Original IPC -/

section OldIPC

/-- Angelo's information content `I(ρ) = log d - S(ρ)` of a state `ρ` on a `d`-dimensional
Hilbert space. -/
def angeloInfoContent {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) : ℝ :=
  Real.log (Fintype.card n) - ρ.vonNeumannEntropy

theorem angeloInfoContent_def {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) :
    angeloInfoContent ρ = Real.log (Fintype.card n) - ρ.vonNeumannEntropy := by rfl

/-- Angelo's information content is nonnegative for every density matrix `ρ`, because
`S(ρ) ≤ log d`. -/
theorem angeloInfoContent_nonneg_of_isDensityMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    0 ≤ angeloInfoContent ρ := by
  rw [angeloInfoContent_def, sub_nonneg]
  exact hρ.vonNeumannEntropy_le_log_card

/-- Angelo's information content vanishes on the maximally mixed state `(d⁻¹) • 1`. -/
theorem angeloInfoContent_inv_card_smul_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    angeloInfoContent ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)) = 0 := by
  rw [angeloInfoContent_def, Matrix.vonNeumannEntropy_inv_card_smul_one, sub_self]

/-- A diagonal rank-one projector `Matrix.single j j (1 : ℂ)` is a density matrix. -/
theorem isDensityMatrix_single {n : Type*} [Fintype n] [DecidableEq n] (j : n) :
    (Matrix.single j j (1 : ℂ)).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩
  · have hvec :
        Matrix.single j j (1 : ℂ) = vecMulVec (Pi.single j 1) (star (Pi.single j 1)) := by
      ext a b
      simp only [Matrix.single_apply, vecMulVec_apply, Pi.star_apply, Pi.single_apply]
      split_ifs <;> simp_all
    rw [hvec]
    exact posSemidef_vecMulVec_self_star _
  · change ∑ i : n, Matrix.single j j (1 : ℂ) i i = 1
    rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi.symm])
      (fun h ↦ absurd (Finset.mem_univ j) h)]
    simp

/-- A diagonal rank-one projector `Matrix.single j j (1 : ℂ)` is pure: its von Neumann entropy
is `0`. -/
theorem vonNeumannEntropy_single_eq_zero {n : Type*} [Fintype n] [DecidableEq n] (j : n) :
    (Matrix.single j j (1 : ℂ)).vonNeumannEntropy = 0 := by
  have hdiag : Matrix.single j j (1 : ℂ) =
      Matrix.diagonal fun i ↦ ((if i = j then (1 : ℝ) else 0 : ℝ) : ℂ) := by
    ext a b
    by_cases ha : a = j <;> by_cases hb : b = j
    · rw [ha, hb]; simp
    · simp [ha, Ne.symm hb]
    · simp [ha, hb, Ne.symm ha]
    · by_cases hab : a = b
      · rw [hab]; simp [hb, Ne.symm hb]
      · simp [hab, Ne.symm ha]
  rw [hdiag, QuantumInformation.vonNeumannEntropy_diagonal_ofReal]
  rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi, Real.negMulLog_zero])
    (fun h ↦ absurd (Finset.mem_univ j) h)]
  simp [Real.negMulLog_one]

/-- Post-measurement state after Alice's sharp Lüders measurement of `X` on `ρ`. -/
def oldContextPostState₁ {Ω n : Type*} [Fintype Ω] [Fintype n] [DecidableEq n]
    (X : Ω → Matrix n n ℂ) (ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  luedersChannel X ρ

theorem oldContextPostState₁_def {Ω n : Type*} [Fintype Ω] [Fintype n] [DecidableEq n]
    (X : Ω → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    oldContextPostState₁ X ρ = luedersChannel X ρ := by rfl

@[simp, grind =]
theorem oldContextPostState₁_apply {Ω n : Type*} [Fintype Ω] [Fintype n] [DecidableEq n]
    (X : Ω → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    oldContextPostState₁ X ρ = ∑ x, X x * ρ * (X x)ᴴ := by
  rw [oldContextPostState₁_def, luedersChannel_apply]

theorem oldContextPostState₁_apply_of_isSharpObservable {Ω n : Type*} [Fintype Ω] [Fintype n]
    [DecidableEq n] {X : Ω → Matrix n n ℂ} (hX : IsSharpObservable X) (ρ : Matrix n n ℂ) :
    oldContextPostState₁ X ρ = ∑ x, X x * ρ * X x := by
  rw [oldContextPostState₁_def, hX.luedersChannel_apply]

/-- Post-measurement state after Alice's sharp measurement `X` followed by Eve's sharp Lüders
measurement `Y`. -/
def oldContextPostState₂ {Ω₁ Ω₂ n : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype n] [DecidableEq n]
    (X : Ω₁ → Matrix n n ℂ) (Y : Ω₂ → Matrix n n ℂ) (ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  luedersChannel Y (luedersChannel X ρ)

theorem oldContextPostState₂_def {Ω₁ Ω₂ n : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype n]
    [DecidableEq n] (X : Ω₁ → Matrix n n ℂ) (Y : Ω₂ → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    oldContextPostState₂ X Y ρ = luedersChannel Y (luedersChannel X ρ) := by rfl

@[simp, grind =]
theorem oldContextPostState₂_apply {Ω₁ Ω₂ n : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype n]
    [DecidableEq n] (X : Ω₁ → Matrix n n ℂ) (Y : Ω₂ → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    oldContextPostState₂ X Y ρ = ∑ y, Y y * (∑ x, X x * ρ * (X x)ᴴ) * (Y y)ᴴ := by
  rw [oldContextPostState₂_def, luedersChannel_apply, luedersChannel_apply]

theorem oldContextPostState₂_apply_of_isSharpObservable {Ω₁ Ω₂ n : Type*} [Fintype Ω₁]
    [Fintype Ω₂] [Fintype n] [DecidableEq n] {X : Ω₁ → Matrix n n ℂ} (hX : IsSharpObservable X)
    {Y : Ω₂ → Matrix n n ℂ} (hY : IsSharpObservable Y) (ρ : Matrix n n ℂ) :
    oldContextPostState₂ X Y ρ = ∑ y, Y y * (∑ x, X x * ρ * X x) * Y y := by
  rw [oldContextPostState₂_def, hY.luedersChannel_apply, hX.luedersChannel_apply]

/-- Original incompatibility of physical context (IPC) for the context `(ρ, X, Y)`, defined as
`I(N_X(ρ)) - I((N_Y ∘ N_X)(ρ))`. -/
def oldIPC {Ω₁ Ω₂ n : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (X : Ω₁ → Matrix n n ℂ) (Y : Ω₂ → Matrix n n ℂ) : ℝ :=
  angeloInfoContent (oldContextPostState₁ X ρ) - angeloInfoContent (oldContextPostState₂ X Y ρ)

theorem oldIPC_def {Ω₁ Ω₂ n : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (X : Ω₁ → Matrix n n ℂ) (Y : Ω₂ → Matrix n n ℂ) :
    oldIPC ρ X Y =
      angeloInfoContent (oldContextPostState₁ X ρ) -
        angeloInfoContent (oldContextPostState₂ X Y ρ) := by rfl

/-- Closed-form von Neumann entropy difference representation of the original IPC:
`oldIPC ρ X Y = S(N_Y(N_X(ρ))) - S(N_X(ρ))`. -/
theorem oldIPC_eq_sub_vonNeumannEntropy {Ω₁ Ω₂ n : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (X : Ω₁ → Matrix n n ℂ) (Y : Ω₂ → Matrix n n ℂ) :
    oldIPC ρ X Y =
      (luedersChannel Y (luedersChannel X ρ)).vonNeumannEntropy -
        (luedersChannel X ρ).vonNeumannEntropy := by
  rw [oldIPC_def, oldContextPostState₁_def, oldContextPostState₂_def, angeloInfoContent_def,
    angeloInfoContent_def]
  ring

/-- The original IPC is nonnegative whenever `ρ` is a density matrix and `X`, `Y` are sharp
observables. -/
theorem oldIPC_nonneg_of_isSharpObservable {Ω₁ Ω₂ n : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix)
    {X : Ω₁ → Matrix n n ℂ} (hX : IsSharpObservable X)
    {Y : Ω₂ → Matrix n n ℂ} (hY : IsSharpObservable Y) :
    0 ≤ oldIPC ρ X Y := by
  rw [oldIPC_eq_sub_vonNeumannEntropy, sub_nonneg]
  exact hY.vonNeumannEntropy_le_luedersChannel
    (hX.isQuantumChannel_luedersChannel.isDensityMatrix hρ)

private lemma rankOne_mul_sharp_eq_zero_or_self {Ω₁ Ω₂ n : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [Fintype n] [DecidableEq n] {X : Ω₁ → Matrix n n ℂ} (hX : IsRankOneSharpObservable X)
    {Y : Ω₂ → Matrix n n ℂ} (hY : IsSharpObservable Y)
    (hcomm : ∀ i j, Commute (X i) (Y j)) (i : Ω₁) (j : Ω₂) :
    X i * Y j = 0 ∨ X i * Y j = X i := by
  let c : ℂ := (Y j * X i).trace
  have hXY : X i * Y j = c • X i := by
    calc X i * Y j = (X i * X i) * Y j := by rw [hX.isSharpObservable.mul_self i]
      _ = X i * (X i * Y j) := Matrix.mul_assoc _ _ _
      _ = X i * (Y j * X i) := by rw [(hcomm i j).eq]
      _ = X i * Y j * X i := (Matrix.mul_assoc _ _ _).symm
      _ = c • X i := hX.mul_mul_self (Y j) i
  have hsq : (X i * Y j) * (X i * Y j) = X i * Y j := by
    calc (X i * Y j) * (X i * Y j) = X i * (Y j * X i) * Y j := by simp only [Matrix.mul_assoc]
      _ = (X i * X i) * (Y j * Y j) := by rw [← (hcomm i j).eq]; simp only [Matrix.mul_assoc]
      _ = X i * Y j := by rw [hX.isSharpObservable.mul_self i, hY.mul_self j]
  have hc_sq : c * c = c := by
    have htr := congrArg Matrix.trace hsq
    simpa [hXY, hX.isSharpObservable.mul_self i, hX.trace_eq_one i] using htr
  have hc01 : c = 0 ∨ c = 1 := by
    have hfac : c * (c - 1) = 0 := by linear_combination hc_sq
    simpa [sub_eq_zero] using mul_eq_zero.mp hfac
  rcases hc01 with hc0 | hc1
  · exact Or.inl (by rw [hXY, hc0, zero_smul])
  · exact Or.inr (by rw [hXY, hc1, one_smul])

/-- For commuting rank-one sharp observables `X` and `Y`, Eve's subsequent Lüders measurement `Y`
leaves Alice's post-measurement state `luedersChannel X ρ` unchanged. -/
theorem luedersChannel_luedersChannel_eq_of_isRankOneSharpObservable_commute
    {Ω₁ Ω₂ n : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype n] [DecidableEq n]
    {X : Ω₁ → Matrix n n ℂ} (hX : IsRankOneSharpObservable X)
    {Y : Ω₂ → Matrix n n ℂ} (hY : IsRankOneSharpObservable Y)
    (hcomm : ∀ i j, Commute (X i) (Y j)) (ρ : Matrix n n ℂ) :
    luedersChannel Y (luedersChannel X ρ) = luedersChannel X ρ := by
  classical
  rw [hX.isSharpObservable.luedersChannel_apply, hY.isSharpObservable.luedersChannel_apply]
  simp_rw [Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hex : ∃ j₀ : Ω₂, X i * Y j₀ = X i := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ j : Ω₂, X i * Y j = 0 := fun j ↦
      (rankOne_mul_sharp_eq_zero_or_self hX hY.isSharpObservable hcomm i j).resolve_right
        (hnone j)
    have hXi0 : X i = 0 := by
      rw [← Matrix.mul_one (X i), ← hY.isSharpObservable.isPOVM.sum_eq_one, Matrix.mul_sum]
      exact Finset.sum_eq_zero fun j _ ↦ hzero j
    have htr := congrArg Matrix.trace hXi0
    rw [hX.trace_eq_one i, Matrix.trace_zero] at htr
    exact one_ne_zero htr
  obtain ⟨j₀, hj₀⟩ := hex
  have hother : ∀ j ∈ Finset.univ, j ≠ j₀ → Y j * (X i * ρ * X i) * Y j = 0 := by
    intro j _ hne
    have hXY0 : X i * Y j = 0 := by
      rw [← hj₀, Matrix.mul_assoc, hY.isSharpObservable.mul_eq_zero_of_ne hne.symm,
        Matrix.mul_zero]
    simp only [Matrix.mul_assoc, hXY0, Matrix.mul_zero]
  rw [Finset.sum_eq_single j₀ hother (fun h ↦ absurd (Finset.mem_univ j₀) h)]
  have hj₀' : Y j₀ * X i = X i := by rw [← (hcomm i j₀).eq, hj₀]
  calc Y j₀ * (X i * ρ * X i) * Y j₀
      = ((Y j₀ * X i) * ρ) * (X i * Y j₀) := by simp only [Matrix.mul_assoc]
    _ = X i * ρ * X i := by rw [hj₀', hj₀, Matrix.mul_assoc]

/-- The original IPC vanishes for every pair of commuting rank-one sharp observables. -/
theorem oldIPC_eq_zero_of_isRankOneSharpObservable_commute
    {Ω₁ Ω₂ n : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype n] [DecidableEq n]
    {X : Ω₁ → Matrix n n ℂ} (hX : IsRankOneSharpObservable X)
    {Y : Ω₂ → Matrix n n ℂ} (hY : IsRankOneSharpObservable Y)
    (hcomm : ∀ i j, Commute (X i) (Y j)) (ρ : Matrix n n ℂ) :
    oldIPC ρ X Y = 0 := by
  rw [oldIPC_eq_sub_vonNeumannEntropy,
    luedersChannel_luedersChannel_eq_of_isRankOneSharpObservable_commute hX hY hcomm ρ, sub_self]

/-- Sanity check explaining why rank-one is essential in
`oldIPC_eq_zero_of_isRankOneSharpObservable_commute`: for non-rank-one commuting sharp observables
(such as the trivial PVM `X = {1}` and computational-basis PVM `Y` on a qubit in `|+⟩`), `oldIPC`
can be strictly positive (`log 2 > 0`). -/
theorem exists_oldIPC_pos_of_isSharpObservable_commute :
    ∃ (ρ : Matrix (Fin 2) (Fin 2) ℂ) (X : Unit → Matrix (Fin 2) (Fin 2) ℂ)
      (Y : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      ρ.IsDensityMatrix ∧ IsSharpObservable X ∧ IsSharpObservable Y ∧
      (∀ i j, Commute (X i) (Y j)) ∧ oldIPC ρ X Y = Real.log 2 ∧ 0 < oldIPC ρ X Y := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ (2⁻¹ : ℂ)
  let X : Unit → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  let Y : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
    | 0 => Matrix.single 0 0 1
    | 1 => Matrix.single 1 1 1
  have hρ : ρ.IsDensityMatrix := by
    refine Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩
    · have hvec : ρ = (2⁻¹ : ℝ) • vecMulVec (fun _ : Fin 2 ↦ 1) (star fun _ ↦ 1) := by
        ext a b; simp [ρ, vecMulVec_apply, Complex.real_smul]
      rw [hvec]; exact (posSemidef_vecMulVec_self_star _).smul (by norm_num)
    · simp only [ρ, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Fin.sum_univ_two]; norm_num
  have hX : IsSharpObservable X :=
    isSharpObservable_iff.mpr
      ⟨isPOVM_iff.mpr ⟨fun _ ↦ PosSemidef.one, by simp [X]⟩, fun _ ↦ Matrix.mul_one 1⟩
  have hY : IsSharpObservable Y := by
    refine isSharpObservable_iff.mpr ⟨isPOVM_iff.mpr ⟨fun j ↦ ?_, ?_⟩, fun j ↦ ?_⟩
    · fin_cases j
      · simpa [Y] using (isDensityMatrix_single (0 : Fin 2)).posSemidef
      · simpa [Y] using (isDensityMatrix_single (1 : Fin 2)).posSemidef
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Y, Fin.sum_univ_two]
    · fin_cases j <;> ext a b <;>
        fin_cases a <;> fin_cases b <;> simp [Y, Matrix.mul_apply, Fin.sum_univ_two]
  have hSρ : ρ.vonNeumannEntropy = 0 := by
    let c : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    let W : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ c
    have hstar : star c = c := by simp [c]
    have hcc : c * c = (2⁻¹ : ℂ) := by
      dsimp only [c]
      rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hW1 : Wᴴ * W = 1 := by
      ext a b; fin_cases a; fin_cases b
      simp only [W, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two,
        Matrix.one_apply_eq, hstar, hcc]
      norm_num
    have hWρ : W * (1 : Matrix (Fin 1) (Fin 1) ℂ) * Wᴴ = ρ := by
      ext a b; simp [W, ρ, Matrix.mul_apply, hstar, hcc]
    rw [← hWρ, Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hW1,
      Matrix.vonNeumannEntropy_one]
  have hLX : luedersChannel X ρ = ρ := by rw [hX.luedersChannel_apply]; simp [X]
  have hLYX : luedersChannel Y (luedersChannel X ρ) =
      (Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hLX, hY.luedersChannel_apply]; ext a b
    fin_cases a <;> fin_cases b <;> simp [Y, ρ, Fin.sum_univ_two, Complex.real_smul]
  have hIPC : oldIPC ρ X Y = Real.log 2 := by
    rw [oldIPC_eq_sub_vonNeumannEntropy, hLYX, hLX, hSρ, sub_zero,
      Matrix.vonNeumannEntropy_inv_card_smul_one, Fintype.card_fin]
    norm_num
  exact ⟨ρ, X, Y, hρ, hX, hY, fun _ j ↦ Commute.one_left (Y j), hIPC,
    hIPC.symm ▸ Real.log_pos (by norm_num)⟩

private lemma luedersChannel_inv_card_smul_one {Ω n : Type*} [Fintype Ω] [Fintype n]
    [DecidableEq n] {X : Ω → Matrix n n ℂ} (hX : IsSharpObservable X) :
    luedersChannel X ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)) =
      (Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ) := by
  rw [← Complex.coe_smul, map_smul, hX.luedersChannel_one]

/-- For any sharp observable `X`, Angelo's information content after measuring `X` on the
maximally mixed state vanishes (`I₁ = 0`). -/
theorem angeloInfoContent_oldContextPostState₁_inv_card_smul_one {Ω n : Type*} [Fintype Ω]
    [Fintype n] [DecidableEq n] [Nonempty n] {X : Ω → Matrix n n ℂ} (hX : IsSharpObservable X) :
    angeloInfoContent (oldContextPostState₁ X ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ))) =
      0 := by
  rw [oldContextPostState₁_def, luedersChannel_inv_card_smul_one hX,
    angeloInfoContent_inv_card_smul_one]

/-- On the maximally mixed state `(d⁻¹) • 1`, `oldIPC` vanishes for any sharp observables `X` and
`Y`. -/
theorem oldIPC_inv_card_smul_one {Ω₁ Ω₂ n : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype n]
    [DecidableEq n] {X : Ω₁ → Matrix n n ℂ} (hX : IsSharpObservable X)
    {Y : Ω₂ → Matrix n n ℂ} (hY : IsSharpObservable Y) :
    oldIPC ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)) X Y = 0 := by
  rw [oldIPC_def, oldContextPostState₁_def, oldContextPostState₂_def,
    luedersChannel_inv_card_smul_one hX, luedersChannel_inv_card_smul_one hY, sub_self]

end OldIPC

/-! ### Section III.A: Generalized Old IPC and Depolarizing-Channel Negativity -/

section GeneralizedOldIPC

/-- Instrument-generalized version of the old IPC measure for arbitrary channels `Λ_A` and `Λ_B`:
`I(Λ_A(ρ)) - I((Λ_B ∘ Λ_A)(ρ))`. -/
def generalizedOldIPC {n₁ n₂ n₃ : Type*} [Fintype n₂] [DecidableEq n₂]
    [Fintype n₃] [DecidableEq n₃] (ρ : Matrix n₁ n₁ ℂ)
    (Λ_A : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)
    (Λ_B : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ) : ℝ :=
  angeloInfoContent (Λ_A ρ) - angeloInfoContent (Λ_B (Λ_A ρ))

theorem generalizedOldIPC_def {n₁ n₂ n₃ : Type*} [Fintype n₂] [DecidableEq n₂]
    [Fintype n₃] [DecidableEq n₃] (ρ : Matrix n₁ n₁ ℂ)
    (Λ_A : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) (Λ_B : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ) :
    generalizedOldIPC ρ Λ_A Λ_B =
      angeloInfoContent (Λ_A ρ) - angeloInfoContent (Λ_B (Λ_A ρ)) := by rfl

/-- `generalizedOldIPC` specializes to `oldIPC` when Alice and Eve use Lüders channels. -/
theorem generalizedOldIPC_luedersChannel {Ω₁ Ω₂ n : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (X : Ω₁ → Matrix n n ℂ) (Y : Ω₂ → Matrix n n ℂ) :
    generalizedOldIPC ρ (luedersChannel X) (luedersChannel Y) = oldIPC ρ X Y := by rfl

/-- When Eve implements a completely depolarizing channel with pure target state `η` (`S(η) = 0`)
and equal output dimension `card n₂ = card n₃`, the generalized old IPC reduces to
`-S(Λ_A(ρ))`. -/
theorem generalizedOldIPC_depolarizingChannel_eq_of_card_eq {n₁ n₂ n₃ : Type*}
    [Fintype n₁] [Fintype n₂] [DecidableEq n₂] [Fintype n₃] [DecidableEq n₃]
    (hcard : Fintype.card n₂ = Fintype.card n₃) {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix)
    {Λ_A : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ} (hΛ_A : IsQuantumChannel Λ_A)
    {η : Matrix n₃ n₃ ℂ} (hη0 : η.vonNeumannEntropy = 0) :
    generalizedOldIPC ρ Λ_A (depolarizingChannel n₂ η) = -(Λ_A ρ).vonNeumannEntropy := by
  rw [generalizedOldIPC_def,
    depolarizingChannel_apply_of_isDensityMatrix (hΛ_A.isDensityMatrix hρ),
    angeloInfoContent_def, angeloInfoContent_def, hcard, hη0]
  ring

/-- Same-space specialization of `generalizedOldIPC_depolarizingChannel_eq_of_card_eq`. -/
theorem generalizedOldIPC_depolarizingChannel_eq {n₁ n₂ : Type*}
    [Fintype n₁] [Fintype n₂] [DecidableEq n₂] {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix)
    {Λ_A : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ} (hΛ_A : IsQuantumChannel Λ_A)
    {η : Matrix n₂ n₂ ℂ} (hη0 : η.vonNeumannEntropy = 0) :
    generalizedOldIPC ρ Λ_A (depolarizingChannel n₂ η) = -(Λ_A ρ).vonNeumannEntropy :=
  generalizedOldIPC_depolarizingChannel_eq_of_card_eq rfl hρ hΛ_A hη0

/-- Equal-dimension form of depolarizing-channel nonpositivity for `generalizedOldIPC`. -/
theorem generalizedOldIPC_depolarizingChannel_nonpos_of_card_eq {n₁ n₂ n₃ : Type*}
    [Fintype n₁] [Fintype n₂] [DecidableEq n₂] [Fintype n₃] [DecidableEq n₃]
    (hcard : Fintype.card n₂ = Fintype.card n₃) {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix)
    {Λ_A : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ} (hΛ_A : IsQuantumChannel Λ_A)
    {η : Matrix n₃ n₃ ℂ} (hη0 : η.vonNeumannEntropy = 0) :
    generalizedOldIPC ρ Λ_A (depolarizingChannel n₂ η) ≤ 0 := by
  rw [generalizedOldIPC_depolarizingChannel_eq_of_card_eq hcard hρ hΛ_A hη0, neg_nonpos]
  exact (hΛ_A.isDensityMatrix hρ).vonNeumannEntropy_nonneg

/-- When Eve uses a completely depolarizing channel into a pure state `η`, the generalized old IPC
is always nonpositive (`≤ 0`). -/
theorem generalizedOldIPC_depolarizingChannel_nonpos {n₁ n₂ : Type*}
    [Fintype n₁] [Fintype n₂] [DecidableEq n₂] {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix)
    {Λ_A : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ} (hΛ_A : IsQuantumChannel Λ_A)
    {η : Matrix n₂ n₂ ℂ} (hη0 : η.vonNeumannEntropy = 0) :
    generalizedOldIPC ρ Λ_A (depolarizingChannel n₂ η) ≤ 0 :=
  generalizedOldIPC_depolarizingChannel_nonpos_of_card_eq rfl hρ hΛ_A hη0

/-- Concrete qubit witness showing that `generalizedOldIPC` can be strictly negative: taking
`ρ = (1/2) • 1`, `Λ_A = id`, and `Λ_B = depolarizingChannel (Fin 2) |0⟩⟨0|` gives
`generalizedOldIPC ρ Λ_A Λ_B = -log 2 < 0`. -/
theorem exists_generalizedOldIPC_lt_zero :
    ∃ (ρ : Matrix (Fin 2) (Fin 2) ℂ)
      (Λ_A Λ_B : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ),
      ρ.IsDensityMatrix ∧ IsQuantumChannel Λ_A ∧ IsQuantumChannel Λ_B ∧
      generalizedOldIPC ρ Λ_A Λ_B = -Real.log 2 ∧ generalizedOldIPC ρ Λ_A Λ_B < 0 := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := (Fintype.card (Fin 2) : ℝ)⁻¹ • 1
  let η : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
  let Λ_B := depolarizingChannel (Fin 2) η
  have hρ : ρ.IsDensityMatrix := Matrix.isDensityMatrix_inv_card_smul_one
  have heq : generalizedOldIPC ρ LinearMap.id Λ_B = -Real.log 2 := by
    rw [generalizedOldIPC_depolarizingChannel_eq hρ isQuantumChannel_id
      (vonNeumannEntropy_single_eq_zero 0), LinearMap.id_apply]
    dsimp only [ρ]
    rw [Matrix.vonNeumannEntropy_inv_card_smul_one, Fintype.card_fin]
    norm_num
  exact ⟨ρ, LinearMap.id, Λ_B, hρ, isQuantumChannel_id,
    isQuantumChannel_depolarizingChannel (isDensityMatrix_single 0), heq,
    heq.symm ▸ neg_lt_zero.mpr (Real.log_pos (by norm_num))⟩

/-- Every POVM `Y` admits a `Y`-compatible quantum instrument whose channel is the completely
depolarizing channel `depolarizingChannel n₁ η` for any target density matrix `η`. -/
theorem exists_compatibleInstrument_depolarizingChannel {Ω n₁ n₂ : Type*}
    [Fintype Ω] [Fintype n₁] [DecidableEq n₁] [Fintype n₂]
    {Y : Ω → Matrix n₁ n₁ ℂ} (hY : IsPOVM Y) {η : Matrix n₂ n₂ ℂ} (hη : η.IsDensityMatrix) :
    ∃ Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ),
      IsCompatibleInstrument Y Φ ∧ instrumentChannel Φ = depolarizingChannel n₁ η :=
  isChannelObservableCompatible_iff.mp (isChannelObservableCompatible_depolarizingChannel hY hη)

/-- **Instrument-level limitation of the old IPC**: for any sharp observable `X` on a qubit and
any POVM `Y` on a qubit, there exists a `Y`-compatible instrument `Φ_Y` whose average channel
turns `generalizedOldIPC` on `(1/2) • 1` strictly negative (`-log 2 < 0`). -/
theorem exists_compatibleInstrument_generalizedOldIPC_lt_zero {Ω₁ Ω₂ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] {X : Ω₁ → Matrix (Fin 2) (Fin 2) ℂ} (hX : IsSharpObservable X)
    {Y : Ω₂ → Matrix (Fin 2) (Fin 2) ℂ} (hY : IsPOVM Y) :
    ∃ Φ_Y : Ω₂ → (Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ),
      IsCompatibleInstrument Y Φ_Y ∧
      generalizedOldIPC ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
        (luedersChannel X) (instrumentChannel Φ_Y) = -Real.log 2 ∧
      generalizedOldIPC ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
        (luedersChannel X) (instrumentChannel Φ_Y) < 0 := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := (Fintype.card (Fin 2) : ℝ)⁻¹ • 1
  have hρ_eq : ρ = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by simp [ρ]
  have hρ : ρ.IsDensityMatrix := Matrix.isDensityMatrix_inv_card_smul_one
  obtain ⟨Φ_Y, hΦ_Y, hchan⟩ :=
    exists_compatibleInstrument_depolarizingChannel hY (isDensityMatrix_single (0 : Fin 2))
  have heq : generalizedOldIPC ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (luedersChannel X) (instrumentChannel Φ_Y) = -Real.log 2 := by
    rw [← hρ_eq, hchan, generalizedOldIPC_depolarizingChannel_eq hρ
      hX.isQuantumChannel_luedersChannel (vonNeumannEntropy_single_eq_zero 0),
      luedersChannel_inv_card_smul_one hX]
    rw [Matrix.vonNeumannEntropy_inv_card_smul_one, Fintype.card_fin]; norm_num
  exact ⟨Φ_Y, hΦ_Y, heq, heq.symm ▸ neg_lt_zero.mpr (Real.log_pos (by norm_num))⟩

/-- For any `X`-compatible instrument `Φ_X` producing a non-pure output state (`S(Λ_A(ρ)) > 0`)
and any POVM `Y`, there exists a `Y`-compatible instrument `Φ_Y` making `generalizedOldIPC`
strictly negative. -/
theorem exists_compatibleInstrument_generalizedOldIPC_lt_zero_of_pos_entropy
    {Ω₁ Ω₂ n₁ n₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype n₁]
    [Fintype n₂] [DecidableEq n₂] [Nonempty n₂]
    {X : Ω₁ → Matrix n₁ n₁ ℂ} {Φ_X : Ω₁ → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)}
    (hΦ_X : IsCompatibleInstrument X Φ_X) {Y : Ω₂ → Matrix n₂ n₂ ℂ} (hY : IsPOVM Y)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix)
    (hpos : 0 < (instrumentChannel Φ_X ρ).vonNeumannEntropy) :
    ∃ Φ_Y : Ω₂ → (Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ),
      IsCompatibleInstrument Y Φ_Y ∧
      generalizedOldIPC ρ (instrumentChannel Φ_X) (instrumentChannel Φ_Y) < 0 := by
  let j : n₂ := Classical.arbitrary n₂
  obtain ⟨Φ_Y, hΦ_Y, hchan⟩ :=
    exists_compatibleInstrument_depolarizingChannel hY (isDensityMatrix_single j)
  refine ⟨Φ_Y, hΦ_Y, ?_⟩
  rw [hchan, generalizedOldIPC_depolarizingChannel_eq hρ hΦ_X.isQuantumInstrument.isQuantumChannel
    (vonNeumannEntropy_single_eq_zero j)]
  exact neg_lt_zero.mpr hpos

end GeneralizedOldIPC

end Papers.arxiv_2102_07732
