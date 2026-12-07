module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahil Gopalkrishna Naik, Edwin Peter Lobo,
   Samrat Sen, Ramkrishna Patra, Mir Alimuddin, Tamal Guha, Some Sankar Bhattacharya, Manik
   Banik, "Composition of multipartite quantum systems: perspective from time-like paradigm",
   arXiv:2107.08675 (v2), https://arxiv.org/abs/2107.08675. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2107_08675.TwoSepBits

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multipartite $SEP$-Bits and Scalable Advantage in $\mathcal{P}_D^{[12^k]}$

This module formalizes the scalable $2k$-qubit $SEP$ communication advantage over quantum
composition for the pairwise distinguishability game $\mathcal{P}_D^{[12^k]}$ under standard
Lean axioms:

1. **Full multipartite $SEP$ composition of $2k$ qubits** (`multiQubitSepTheory`):
   - Exact operational (measurement) dimension $2^{2k}$ (`multiQubitSepTheory_hasOperationalDim`,
     `multiQubitSepTheory_operationalDim_eq`).
2. **Blockwise $\Omega[12]^{\otimes k}$ encoding and two-site $SEP$ decoding**:
   - Single-site assignment `multiOmega12Site` and $2k$-party product states `multiOmega12State`
     indexed by `Fin k → Omega12Idx`, proved normalized (`multiOmega12State_isNormalizedState`)
     and pairwise perfectly distinguishable via lifted two-body $SEP$ effects
     (`multiOmega12State_isPairwiseDistinguishable`),
   - Under multipartite $SEP$ composition, $2k$ $SEP$-bits win $\mathcal{P}_D^{[12^k]}$
     perfectly (`theo2_multiSepBits_win_twelve_pow`).
3. **Quantum qubit threshold and linear scaling gap**:
   - Under quantum composition, $m$ qubits win $\mathcal{P}_D^{[12^k]}$ if and only if
     $2k + \lceil k \log_2 3 \rceil \le m$ (`theo2_qubits_win_twelve_pow_iff`),
   - Strict impossibility with $2k$ quantum qubits for $k > 0$
     (`theo2_two_mul_qubits_cannot_win_twelve_pow`), linear lower bound
     $k \le \lceil k \log_2 3 \rceil$ on the qubit overhead (`theo2_qubit_overhead_ge`), and the
     combined advantage statement (`theo2_scalable_sep_advantage`).

## Main declarations

- `multiQubitSepTheory`, `multiQubitSepTheory_hasOperationalDim`,
  `multiQubitSepTheory_operationalDim_eq`.
- `multiOmega12Site`, `multiOmega12State`, `multiOmega12State_isNormalizedState`,
  `multiOmega12State_isPairwiseDistinguishable`, `theo2_multiSepBits_win_twelve_pow`.
- `theo2_qubits_win_twelve_pow_iff`, `theo2_two_mul_qubits_cannot_win_twelve_pow`,
  `theo2_qubit_overhead_ge`, `theo2_scalable_sep_advantage`.

## Source correspondence

- `Manuscript.tex` (`arXiv:2107.08675v2`):
  - Theorem 2 (``, lines 241–244) and Supplemental Proof (lines 618–632):
    `multiOmega12Site`, `multiOmega12State`, `multiOmega12State_isPairwiseDistinguishable`,
    `theo2_multiSepBits_win_twelve_pow`, `theo2_qubits_win_twelve_pow_iff`,
    `theo2_two_mul_qubits_cannot_win_twelve_pow`, `theo2_qubit_overhead_ge`,
    `theo2_scalable_sep_advantage`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08675

open Complex Matrix QuantumInformation
open scoped ComplexOrder InnerProductSpace Kronecker

/-! ### 1. Multipartite $2k$-qubit $SEP$ system and operational dimension $2^{2k}$ -/

/-- Full multipartite $SEP$ state-effect space of `2 * k` qubits
$(\mathbb{C}^2)^{\otimes_{\min} 2k}$, modeled on `Matrix.HermFrobenius (Fin (2 * k) → Fin 2)`. -/
abbrev multiQubitSepTheory (k : ℕ) :
    StateEffectSpace (Matrix.HermFrobenius (Fin (2 * k) → Fin 2)) :=
  multiSepTheory (Fin (2 * k)) (fun _ => Fin 2)

private lemma multiSepProperCone_le_hermPsdCone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → Type*) [∀ j, Fintype (α j)] :
    multiSepProperCone ι α ≤ ProperCone.hermPsdCone (∀ j, α j) := by
  classical
  have hconv : (multiSepConvexCone ι α : Set (Matrix.HermFrobenius (∀ j, α j))) ⊆
      (ProperCone.hermPsdCone (∀ j, α j) : Set (Matrix.HermFrobenius (∀ j, α j))) := by
    rw [multiSepConvexCone_def]
    refine ConvexCone.hull_min
      (C := (ProperCone.hermPsdCone (∀ j, α j)).toPointedCone.toConvexCone) ?_
    rintro _ ⟨A, hA, rfl⟩
    exact hermPiKronecker_mem_hermPsdCone hA
  have hdual : ProperCone.innerDual
      (ProperCone.hermPsdCone (∀ j, α j) : Set (Matrix.HermFrobenius (∀ j, α j))) ≤
      ProperCone.innerDual (multiSepConvexCone ι α : Set (Matrix.HermFrobenius (∀ j, α j))) :=
    ProperCone.innerDual_le_innerDual hconv
  rw [ProperCone.innerDual_hermPsdCone] at hdual
  have hdual2 := ProperCone.innerDual_le_innerDual hdual
  rwa [ProperCone.innerDual_hermPsdCone, ← multiSepProperCone_def] at hdual2

private lemma hermPsdCone_subset_multiSepEffectCone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → Type*) [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    {E : Matrix.HermFrobenius (∀ j, α j)} (hE : E ∈ ProperCone.hermPsdCone (∀ j, α j)) :
    E ∈ (multiSepTheory ι α).effectCone := by
  have hle : ProperCone.innerDual
      (ProperCone.hermPsdCone (∀ j, α j) : Set (Matrix.HermFrobenius (∀ j, α j))) ≤
      ProperCone.innerDual (multiSepProperCone ι α : Set (Matrix.HermFrobenius (∀ j, α j))) :=
    ProperCone.innerDual_le_innerDual (multiSepProperCone_le_hermPsdCone α)
  have hE_dual : E ∈ ProperCone.innerDual
      (multiSepProperCone ι α : Set (Matrix.HermFrobenius (∀ j, α j))) := by
    apply hle
    rwa [ProperCone.innerDual_hermPsdCone]
  have hu_dual : hermUnit (∀ j, α j) ∈ ProperCone.innerDual
      (multiSepProperCone ι α : Set (Matrix.HermFrobenius (∀ j, α j))) := by
    apply hle
    rw [ProperCone.innerDual_hermPsdCone]
    exact hermUnit_mem_hermPsdCone (∀ j, α j)
  rw [multiSepTheory_def ι α hu_dual, StateEffectSpace.mem_ofProperCone_effectCone_iff]
  exact hE_dual

private lemma sum_hermPiKronecker_basis_eq_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → Type*) [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)] :
    (∑ f : ∀ j, α j, hermPiKronecker (fun j => hermBasisProj (f j))) =
      hermUnit (∀ j, α j) := by
  apply Matrix.HermFrobenius.toMatrix_injective
  rw [← hermPiKronecker_unit]
  ext σ τ
  simp only [map_sum, toMatrix_hermPiKronecker, Matrix.sum_apply, Matrix.piKronecker_apply]
  rw [(Fintype.prod_sum fun j b => (hermBasisProj b).toMatrix (σ j) (τ j)).symm]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hsum := congrArg (fun M : Matrix.HermFrobenius (α j) => M.toMatrix (σ j) (τ j))
    (sum_hermBasisProj_eq_hermUnit (α j))
  simpa only [map_sum, Matrix.sum_apply] using hsum

private lemma inner_unit_smul_sub_mem_multiSepProperCone_of_convex
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    {X : Matrix.HermFrobenius (∀ j, α j)} (hX : X ∈ multiSepConvexCone ι α) :
    ⟪hermUnit (∀ j, α j), X⟫_ℝ • hermUnit (∀ j, α j) - X ∈ multiSepProperCone ι α := by
  rw [multiSepConvexCone_def] at hX
  let K : ConvexCone ℝ (Matrix.HermFrobenius (∀ j, α j)) := {
    carrier := {Z | ⟪hermUnit (∀ j, α j), Z⟫_ℝ • hermUnit (∀ j, α j) - Z ∈
      multiSepProperCone ι α}
    smul_mem' := fun c hc Z hZ => by
      dsimp only [Set.mem_ofPred_eq] at hZ ⊢
      have heq : ⟪hermUnit (∀ j, α j), c • Z⟫_ℝ • hermUnit (∀ j, α j) - c • Z =
          c • (⟪hermUnit (∀ j, α j), Z⟫_ℝ • hermUnit (∀ j, α j) - Z) := by
        rw [inner_smul_right, mul_smul, smul_sub]
      rw [heq]
      exact (multiSepProperCone ι α).smul_mem hZ hc.le
    add_mem' := fun Z₁ hZ₁ Z₂ hZ₂ => by
      dsimp only [Set.mem_ofPred_eq] at hZ₁ hZ₂ ⊢
      have heq : ⟪hermUnit (∀ j, α j), Z₁ + Z₂⟫_ℝ • hermUnit (∀ j, α j) - (Z₁ + Z₂) =
          (⟪hermUnit (∀ j, α j), Z₁⟫_ℝ • hermUnit (∀ j, α j) - Z₁) +
            (⟪hermUnit (∀ j, α j), Z₂⟫_ℝ • hermUnit (∀ j, α j) - Z₂) := by
        rw [inner_add_right, add_smul]
        abel
      rw [heq]
      exact (multiSepProperCone ι α).add_mem hZ₁ hZ₂
  }
  refine ConvexCone.hull_min (C := K) ?_ hX
  rintro _ ⟨A, hA, rfl⟩
  change ⟪hermUnit (∀ j, α j), hermPiKronecker A⟫_ℝ • hermUnit (∀ j, α j) -
    hermPiKronecker A ∈ multiSepProperCone ι α
  let t : ∀ j, ℝ := fun j => ⟪hermUnit (α j), A j⟫_ℝ
  let B : ∀ j, Matrix.HermFrobenius (α j) := fun j => t j • hermUnit (α j) - A j
  have hB : ∀ j, B j ∈ ProperCone.hermPsdCone (α j) := fun j =>
    inner_hermUnit_smul_sub_mem_hermPsdCone (hA j)
  let term : (ι → Bool) → Matrix.HermFrobenius (∀ j, α j) := fun c =>
    hermPiKronecker (fun j => if c j then A j else B j)
  have hterm_mem : ∀ c : ι → Bool, term c ∈ multiSepProperCone ι α := fun c =>
    subset_multiSepProperCone (hermPiKronecker_mem_multiSepConvexCone fun j => by
      by_cases hcj : c j <;> simp [hcj, hA j, hB j])
  let c₀ : ι → Bool := fun _ => true
  have hc₀ : term c₀ = hermPiKronecker A := by rfl
  have hsum_eq : (∑ c : ι → Bool, term c) =
      ⟪hermUnit (∀ j, α j), hermPiKronecker A⟫_ℝ • hermUnit (∀ j, α j) := by
    apply Matrix.HermFrobenius.toMatrix_injective
    rw [← hermPiKronecker_unit, inner_hermPiKronecker]
    ext σ τ
    simp only [term, map_sum, map_smul, toMatrix_hermPiKronecker, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.piKronecker_apply, Complex.real_smul]
    rw [(Fintype.prod_sum fun j (b : Bool) =>
      (if b then A j else B j).toMatrix (σ j) (τ j)).symm]
    have hfactor : ∀ j, (∑ b : Bool, (if b then A j else B j).toMatrix (σ j) (τ j)) =
        (t j : ℂ) * (hermUnit (α j)).toMatrix (σ j) (τ j) := by
      intro j
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      have hab : A j + B j = t j • hermUnit (α j) := add_sub_cancel (A j) (t j • hermUnit (α j))
      have hmat := congrArg (fun M : Matrix.HermFrobenius (α j) => M.toMatrix (σ j) (τ j)) hab
      simpa only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply,
        Complex.real_smul] using hmat
    simp only [hfactor, Finset.prod_mul_distrib, Complex.ofReal_prod, t]
  have hsub_eq : ⟪hermUnit (∀ j, α j), hermPiKronecker A⟫_ℝ • hermUnit (∀ j, α j) -
      hermPiKronecker A = ∑ c ∈ Finset.univ.erase c₀, term c := by
    rw [← hsum_eq, ← hc₀, ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀), add_sub_cancel_left]
  rw [hsub_eq]
  exact Submodule.sum_mem (multiSepProperCone ι α).toPointedCone fun c _ => hterm_mem c

private lemma inner_le_inner_unit_of_multiSepEffect
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    {E ρ : Matrix.HermFrobenius (∀ j, α j)}
    (hE : (multiSepTheory ι α).IsEffect E)
    (hρ : (multiSepTheory ι α).IsNormalizedState ρ) :
    ⟪E, ρ⟫_ℝ ≤ ⟪E, hermUnit (∀ j, α j)⟫_ℝ := by
  have hu_dual : hermUnit (∀ j, α j) ∈ ProperCone.innerDual
      (multiSepProperCone ι α : Set (Matrix.HermFrobenius (∀ j, α j))) := by
    refine ProperCone.innerDual_le_innerDual (multiSepProperCone_le_hermPsdCone α) ?_
    rw [ProperCone.innerDual_hermPsdCone]
    exact hermUnit_mem_hermPsdCone (∀ j, α j)
  have hE_cone : E ∈ ProperCone.innerDual
      (multiSepConvexCone ι α : Set (Matrix.HermFrobenius (∀ j, α j))) := by
    have h1 := ((StateEffectSpace.isEffect_iff _ _).mp hE).1
    rw [multiSepTheory_def ι α hu_dual, StateEffectSpace.mem_ofProperCone_effectCone_iff,
      innerDual_multiSepProperCone] at h1
    exact h1
  have hdom_dual : ⟪hermUnit (∀ j, α j), E⟫_ℝ • hermUnit (∀ j, α j) - E ∈
      ProperCone.innerDual (multiSepConvexCone ι α : Set (Matrix.HermFrobenius (∀ j, α j))) := by
    rw [ProperCone.mem_innerDual]
    intro X hX
    have hX_dom := inner_unit_smul_sub_mem_multiSepProperCone_of_convex hX
    rw [multiSepProperCone_def, ProperCone.mem_innerDual] at hX_dom
    have hnonneg := hX_dom hE_cone
    rw [inner_sub_right, inner_smul_right] at hnonneg ⊢
    have hc1 := real_inner_comm E (hermUnit (∀ j, α j))
    have hc2 := real_inner_comm X (hermUnit (∀ j, α j))
    have hc3 := real_inner_comm X E
    rw [hc1, ← hc2, ← hc3, mul_comm]
    exact hnonneg
  have hρ_norm := ((StateEffectSpace.isNormalizedState_iff _ _).mp hρ)
  rw [multiSepTheory_stateCone, multiSepTheory_unit] at hρ_norm
  have hρ_cone : ρ ∈ multiSepProperCone ι α := hρ_norm.1
  rw [multiSepProperCone_def, ProperCone.mem_innerDual] at hρ_cone
  have hpair := hρ_cone hdom_dual
  rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hρ_norm.2, mul_one] at hpair
  linarith [real_inner_comm E (hermUnit (∀ j, α j))]

/-- The operational (measurement) dimension of `2 * k` qubits under full multipartite $SEP$
composition equals `2 ^ (2 * k)`. -/
theorem multiQubitSepTheory_hasOperationalDim (k : ℕ) :
    (multiQubitSepTheory k).HasOperationalDim (2 ^ (2 * k)) := by
  classical
  rw [StateEffectSpace.hasOperationalDim_iff]
  have hcard : Fintype.card (Fin (2 * k) → Fin 2) = 2 ^ (2 * k) := by simp
  let e : Fin (2 ^ (2 * k)) ≃ (Fin (2 * k) → Fin 2) :=
    (Fintype.equivFinOfCardEq hcard).symm
  let ω : Fin (2 ^ (2 * k)) → Matrix.HermFrobenius (Fin (2 * k) → Fin 2) :=
    fun r => hermPiKronecker (fun j => hermBasisProj (e r j))
  refine ⟨⟨ω, ?_⟩, fun N ρ hρ => ?_⟩
  · rw [StateEffectSpace.isDistinguishable_iff]
    refine ⟨fun r => ?_, ω, ?_, fun r s => ?_⟩
    · rw [StateEffectSpace.isNormalizedState_iff, multiSepTheory_stateCone, multiSepTheory_unit]
      refine ⟨subset_multiSepProperCone (hermPiKronecker_mem_multiSepConvexCone fun j =>
        hermBasisProj_mem_hermPsdCone (e r j)), ?_⟩
      rw [← hermPiKronecker_unit, inner_hermPiKronecker]
      simp [inner_hermUnit_hermBasisProj]
    · refine (multiQubitSepTheory k).isMeasurement_of_mem_effectCone_sum_eq (fun r => ?_) ?_
      · exact hermPsdCone_subset_multiSepEffectCone _
          (hermPiKronecker_mem_hermPsdCone fun j => hermBasisProj_mem_hermPsdCone (e r j))
      · rw [multiSepTheory_unit]
        exact (e.sum_comp (fun f : Fin (2 * k) → Fin 2 =>
          hermPiKronecker (fun j => hermBasisProj (f j)))).trans
          (sum_hermPiKronecker_basis_eq_unit (fun _ : Fin (2 * k) => Fin 2))
    · by_cases hrs : r = s
      · subst hrs
        simp only [ω, ↓reduceIte, inner_hermPiKronecker, inner_hermBasisProj_self,
          Finset.prod_const_one]
      · have hne : e r ≠ e s := e.injective.ne hrs
        obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne
        simp only [ω, hrs, ↓reduceIte, inner_hermPiKronecker]
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        rw [inner_hermBasisProj_self, ite_eq_right_iff.mpr fun h => absurd h hj₀]
  · rw [StateEffectSpace.isDistinguishable_iff] at hρ
    obtain ⟨hρ_norm, E, hE_meas, hE_inner⟩ := hρ
    rw [StateEffectSpace.isMeasurement_iff] at hE_meas
    have hle : ∀ r : Fin N, (1 : ℝ) ≤ ⟪E r, hermUnit (Fin (2 * k) → Fin 2)⟫_ℝ := by
      intro r
      have hrr : ⟪E r, ρ r⟫_ℝ = 1 := by simpa using hE_inner r r
      linarith [inner_le_inner_unit_of_multiSepEffect (hE_meas.1 r) (hρ_norm r)]
    have hsum_le : (N : ℝ) ≤ 2 ^ (2 * k) := by
      calc
        (N : ℝ) = ∑ _r : Fin N, (1 : ℝ) := by simp
        _ ≤ ∑ r : Fin N, ⟪E r, hermUnit (Fin (2 * k) → Fin 2)⟫_ℝ :=
          Finset.sum_le_sum fun r _ => hle r
        _ = ⟪∑ r : Fin N, E r, hermUnit (Fin (2 * k) → Fin 2)⟫_ℝ :=
          (sum_inner Finset.univ E (hermUnit (Fin (2 * k) → Fin 2))).symm
        _ = ⟪hermUnit (Fin (2 * k) → Fin 2), hermUnit (Fin (2 * k) → Fin 2)⟫_ℝ := by
          rw [hE_meas.2, multiSepTheory_unit]
        _ = 2 ^ (2 * k) := by
          rw [inner_hermUnit_self]
          simp
    have hcast : (N : ℝ) ≤ ((2 ^ (2 * k) : ℕ) : ℝ) := by simpa using hsum_le
    exact Nat.cast_le.mp hcast

/-- Operational dimension `(multiQubitSepTheory k).operationalDim` equals `2 ^ (2 * k)`. -/
theorem multiQubitSepTheory_operationalDim_eq (k : ℕ) :
    (multiQubitSepTheory k).operationalDim = 2 ^ (2 * k) :=
  (multiQubitSepTheory_hasOperationalDim k).operationalDim_eq

/-! ### 2. Blockwise $\Omega[12]^{\otimes k}$ encoding and $SEP$ sufficiency -/

/-- Single-qubit factor at site `j : Fin (2 * k)` of the $k$-block $\Omega[12]^{\otimes k}$
product state associated with `f : Fin k → Omega12Idx`, pairing sites `2 * t` and `2 * t + 1`
into block `t : Fin k`. -/
def multiOmega12Site {k : ℕ} (f : Fin k → Omega12Idx) (j : Fin (2 * k)) :
    Matrix.HermFrobenius (Fin 2) :=
  let t : Fin k := ⟨j.1 / 2, by omega⟩
  pauliSingleState (f t).1 (if j.1 % 2 = 0 then (f t).2.1 else (f t).2.2)

/-- Definitional formula for `multiOmega12Site`. -/
theorem multiOmega12Site_def {k : ℕ} (f : Fin k → Omega12Idx) (j : Fin (2 * k)) :
    multiOmega12Site f j =
      let t : Fin k := ⟨j.1 / 2, by omega⟩
      pauliSingleState (f t).1 (if j.1 % 2 = 0 then (f t).2.1 else (f t).2.2) := by
  rfl

/-- Full $2k$-qubit product state $X = i_1 \otimes \cdots \otimes i_k$ in `multiQubitSepTheory k`
encoding a $k$-tuple `f : Fin k → Omega12Idx` of $\Omega[12]$ states. -/
def multiOmega12State {k : ℕ} (f : Fin k → Omega12Idx) :
    Matrix.HermFrobenius (Fin (2 * k) → Fin 2) :=
  hermPiKronecker (multiOmega12Site f)

/-- Definitional formula for `multiOmega12State`. -/
theorem multiOmega12State_def {k : ℕ} (f : Fin k → Omega12Idx) :
    multiOmega12State f = hermPiKronecker (multiOmega12Site f) := by
  rfl

private lemma multiOmega12Site_mem_hermPsdCone {k : ℕ} (f : Fin k → Omega12Idx)
    (j : Fin (2 * k)) :
    multiOmega12Site f j ∈ ProperCone.hermPsdCone (Fin 2) :=
  pauliSingleState_mem_hermPsdCone _ _

private lemma inner_hermUnit_multiOmega12Site {k : ℕ} (f : Fin k → Omega12Idx)
    (j : Fin (2 * k)) :
    ⟪hermUnit (Fin 2), multiOmega12Site f j⟫_ℝ = 1 := by
  dsimp only [multiOmega12Site]
  rw [pauliSingleState_def, inner_hermUnit_hermBlochState]

private lemma hermKronecker_multiOmega12Site_pair {k : ℕ} (f : Fin k → Omega12Idx) (t : Fin k) :
    hermKronecker
        (multiOmega12Site f ⟨2 * t.1, by omega⟩)
        (multiOmega12Site f ⟨2 * t.1 + 1, by omega⟩) =
      omega12State (f t) := by
  have ht0 : (⟨(2 * t.1) / 2, by omega⟩ : Fin k) = t := by
    ext
    dsimp only
    omega
  have ht1 : (⟨(2 * t.1 + 1) / 2, by omega⟩ : Fin k) = t := by
    ext
    dsimp only
    omega
  have hm0 : (2 * t.1) % 2 = 0 := by omega
  have hm1 : (2 * t.1 + 1) % 2 ≠ 0 := by omega
  dsimp only [multiOmega12Site]
  rw [ht0, ht1, ite_eq_left_iff.mpr fun h => absurd hm0 h,
    ite_eq_right_iff.mpr fun h => absurd h hm1, ← omega12State_def]

/-- Every $2k$-qubit product state `multiOmega12State f` is a normalized state of
`multiQubitSepTheory k`. -/
theorem multiOmega12State_isNormalizedState {k : ℕ} (f : Fin k → Omega12Idx) :
    (multiQubitSepTheory k).IsNormalizedState (multiOmega12State f) := by
  rw [StateEffectSpace.isNormalizedState_iff, multiSepTheory_stateCone, multiSepTheory_unit,
    multiOmega12State]
  refine ⟨subset_multiSepProperCone (hermPiKronecker_mem_multiSepConvexCone
    (multiOmega12Site_mem_hermPsdCone f)), ?_⟩
  rw [← hermPiKronecker_unit, inner_hermPiKronecker]
  simp [inner_hermUnit_multiOmega12Site]

/-- The $12^k$-element product family `multiOmega12State` is pairwise perfectly distinguishable
in `multiQubitSepTheory k`, using lifted two-site $SEP$ effects addressing a single differing
block $(2t, 2t + 1)$. -/
theorem multiOmega12State_isPairwiseDistinguishable (k : ℕ) :
    (multiQubitSepTheory k).IsPairwiseDistinguishable (multiOmega12State (k := k)) := by
  rw [StateEffectSpace.isPairwiseDistinguishable_iff]
  refine ⟨multiOmega12State_isNormalizedState, fun f g hne => ?_⟩
  obtain ⟨t, hft⟩ := Function.ne_iff.mp hne
  let i₀ : Fin (2 * k) := ⟨2 * t.1, by omega⟩
  let i₁ : Fin (2 * k) := ⟨2 * t.1 + 1, by omega⟩
  have hij : i₀ ≠ i₁ := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp only [i₀, i₁] at hval
    omega
  have hpair := ((StateEffectSpace.isPairwiseDistinguishable_iff _ _).mp
    omega12State_isPairwiseDistinguishable).2 hft
  obtain ⟨E, hE, hEf, hEg⟩ := hpair
  let Elift := hermPairSubsystemLift (α := fun _ : Fin (2 * k) => Fin 2) hij E
  refine ⟨Elift, liftPairSepEffect_isEffect hij hE, ?_, ?_⟩
  · rw [real_inner_comm, multiOmega12State, inner_hermPiKronecker_hermPairSubsystemLift]
    simp only [inner_hermUnit_multiOmega12Site, Finset.prod_const_one, one_mul]
    rw [hermKronecker_multiOmega12Site_pair, real_inner_comm]
    exact hEf
  · rw [real_inner_comm, multiOmega12State, inner_hermPiKronecker_hermPairSubsystemLift]
    simp only [inner_hermUnit_multiOmega12Site, Finset.prod_const_one, one_mul]
    rw [hermKronecker_multiOmega12Site_pair, real_inner_comm]
    exact hEg

/-- Under full multipartite $SEP$ composition, `2 * k` $SEP$-bits (`multiQubitSepTheory k`)
suffice to win the game $\mathcal{P}_D^{[12^k]}$ perfectly. -/
theorem theo2_multiSepBits_win_twelve_pow (k : ℕ) :
    CanWinPairwiseGameN (multiQubitSepTheory k) (12 ^ k) := by
  have hc12 : Fintype.card Omega12Idx = 12 := Fintype.card_congr omega12Equiv.symm |>.trans
    (Fintype.card_fin 12)
  have hcard : Fintype.card (Fin k → Omega12Idx) = 12 ^ k := by
    rw [Fintype.card_fun, hc12, Fintype.card_fin]
  let e : Fin (12 ^ k) ≃ (Fin k → Omega12Idx) := (Fintype.equivFinOfCardEq hcard).symm
  rw [prop1_canWinPairwiseGameN_iff_exists_pairwiseDistinguishable]
  exact ⟨multiOmega12State ∘ e,
    (multiOmega12State_isPairwiseDistinguishable k).comp_injective e.injective⟩

/-! ### 3. Quantum qubit threshold $2k + \lceil k \log_2 3 \rceil$ and linear scaling gap -/

/-- Exact quantum threshold for $\mathcal{P}_D^{[12^k]}$: `m` qubits under quantum composition win
$\mathcal{P}_D^{[12^k]}$ perfectly if and only if $2k + \lceil k \log_2 3 \rceil \le m$. -/
theorem theo2_qubits_win_twelve_pow_iff (k m : ℕ) :
    CanWinPairwiseGameN (nQubitQuantumTheory m) (12 ^ k) ↔
      2 * k + Nat.ceil ((k : ℝ) * Real.logb 2 3) ≤ m := by
  rw [prop2_quantum_canWin_iff]
  have h12_pos : (0 : ℝ) < (12 : ℝ) ^ k := by positivity
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hb : (1 : ℝ) < 2 := by norm_num
  have hlog12 : Real.logb 2 ((12 : ℝ) ^ k) =
      ((2 * k : ℕ) : ℝ) + (k : ℝ) * Real.logb 2 3 := by
    have h12_split : (12 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * 3 := by norm_num
    rw [Real.logb_pow, h12_split, Real.logb_mul (by positivity) (by norm_num),
      Real.logb_pow, Real.logb_self_eq_one hb]
    push_cast
    ring
  have hlog2 : Real.logb 2 ((2 : ℝ) ^ m) = (m : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one hb, mul_one]
  have hx_nonneg : 0 ≤ (k : ℝ) * Real.logb 2 3 :=
    mul_nonneg (Nat.cast_nonneg k) (Real.logb_nonneg hb (by norm_num))
  constructor
  · intro hle
    have hcast : ((12 : ℝ) ^ k) ≤ (2 : ℝ) ^ m := by exact_mod_cast hle
    have hlog_le : Real.logb 2 ((12 : ℝ) ^ k) ≤ Real.logb 2 ((2 : ℝ) ^ m) :=
      (Real.logb_le_logb hb h12_pos h2_pos).mpr hcast
    rw [hlog12, hlog2] at hlog_le
    have h2k_le_r : ((2 * k : ℕ) : ℝ) ≤ (m : ℝ) := by linarith
    have h2k_le : 2 * k ≤ m := Nat.cast_le.mp h2k_le_r
    have hsub : (k : ℝ) * Real.logb 2 3 ≤ ((m - 2 * k : ℕ) : ℝ) := by
      rw [Nat.cast_sub h2k_le]
      linarith
    have hceil : Nat.ceil ((k : ℝ) * Real.logb 2 3) ≤ m - 2 * k := Nat.ceil_le.mpr hsub
    omega
  · intro hceil
    have hceil_r : ((2 * k : ℕ) : ℝ) + (Nat.ceil ((k : ℝ) * Real.logb 2 3) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast hceil
    have hle_ceil : (k : ℝ) * Real.logb 2 3 ≤ (Nat.ceil ((k : ℝ) * Real.logb 2 3) : ℝ) :=
      Nat.le_ceil _
    have hlog_le : Real.logb 2 ((12 : ℝ) ^ k) ≤ Real.logb 2 ((2 : ℝ) ^ m) := by
      rw [hlog12, hlog2]
      linarith
    have hcast : (12 : ℝ) ^ k ≤ (2 : ℝ) ^ m :=
      (Real.logb_le_logb hb h12_pos h2_pos).mp hlog_le
    exact_mod_cast hcast

/-- For every $k > 0$, `2 * k` qubits under quantum composition cannot win
$\mathcal{P}_D^{[12^k]}$ perfectly ($2^{2k} = 4^k < 12^k$). -/
theorem theo2_two_mul_qubits_cannot_win_twelve_pow {k : ℕ} (hk : 0 < k) :
    ¬ CanWinPairwiseGameN (nQubitQuantumTheory (2 * k)) (12 ^ k) := by
  rw [prop2_quantum_canWin_iff, not_le]
  have hpow : 2 ^ (2 * k) = 4 ^ k := by
    rw [pow_mul]
    norm_num
  rw [hpow]
  exact Nat.pow_lt_pow_left (by norm_num : 4 < 12) hk.ne'

/-- Linear lower bound on the extra quantum qubit overhead: $k \le \lceil k \log_2 3 \rceil$ for
every $k \in \mathbb{N}$ (since $\log_2 3 \ge 1$). -/
theorem theo2_qubit_overhead_ge (k : ℕ) :
    k ≤ Nat.ceil ((k : ℝ) * Real.logb 2 3) := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have hlog3_ge_one : (1 : ℝ) ≤ Real.logb 2 3 := by
    rw [← Real.logb_self_eq_one hb]
    exact (Real.logb_le_logb hb (by norm_num) (by norm_num)).mpr (by norm_num)
  have hmul : (k : ℝ) ≤ (k : ℝ) * Real.logb 2 3 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hle_ceil : (k : ℝ) ≤ (Nat.ceil ((k : ℝ) * Real.logb 2 3) : ℝ) :=
    hmul.trans (Nat.le_ceil _)
  exact Nat.cast_le.mp hle_ceil

/-- Combined scalable $SEP$ communication advantage for $k > 0$: `2 * k` $SEP$-bits
(`multiQubitSepTheory k`) win $\mathcal{P}_D^{[12^k]}$ perfectly, whereas quantum composition wins
$\mathcal{P}_D^{[12^k]}$ if and only if $2k + \lceil k \log_2 3 \rceil \le m$, `2 * k` quantum
qubits cannot win, and the extra qubit overhead satisfies $k \le \lceil k \log_2 3 \rceil$. -/
theorem theo2_scalable_sep_advantage (k : ℕ) (hk : 0 < k) :
    CanWinPairwiseGameN (multiQubitSepTheory k) (12 ^ k) ∧
      (∀ m : ℕ, CanWinPairwiseGameN (nQubitQuantumTheory m) (12 ^ k) ↔
        2 * k + Nat.ceil ((k : ℝ) * Real.logb 2 3) ≤ m) ∧
      ¬ CanWinPairwiseGameN (nQubitQuantumTheory (2 * k)) (12 ^ k) ∧
      k ≤ Nat.ceil ((k : ℝ) * Real.logb 2 3) :=
  ⟨theo2_multiSepBits_win_twelve_pow k, theo2_qubits_win_twelve_pow_iff k,
    theo2_two_mul_qubits_cannot_win_twelve_pow hk, theo2_qubit_overhead_ge k⟩

end Papers.arxiv_2107_08675
