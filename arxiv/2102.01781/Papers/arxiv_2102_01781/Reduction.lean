module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. J. P. T. de Keijzer, V. E. Colussi, B.
   Škorić, S. J. J. M. F. Kokkelmans, "Optimization of the Variational Quantum Eigensolver for
   Quantum Chemistry Applications", arXiv:2102.01781, https://arxiv.org/abs/2102.01781, DOI:
   https://doi.org/10.1116/5.0076435. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01781.Symmetry

import Mathlib.GroupTheory.Index
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Generator Transform, Predicate `Π`, Lemma 4 (`lagrangelemma`), and Theorem 5 (`the:5`)

This module formalizes the core constructive induction of Section 4
(`main.tex`, lines 378–451) of de Keijzer, Colussi, Škorić, and
Kokkelmans (`arXiv:2102.01781v3`).

## Main definitions

* `Papers.arxiv_2102_01781.XZAxis`, `singleAxisOp`, `singleAxisElem`: single-qubit `X`/`Z`
  Pauli axes used in `B_n` (`main.tex:390`).
* `Papers.arxiv_2102_01781.generatorTransform`: Definition 6 (`main.tex:378-388`,
  `\label{def:gentransform}`).
* `Papers.arxiv_2102_01781.ReductionTriple`, `SatisfiesPi`: triple `{A_n, B_n, V_n}` and
  predicate `Π({A_n, B_n, V_n})` (`main.tex:390-398`, `\label{eq:predicament}`).
* `Papers.arxiv_2102_01781.lagrangeSubgroup`: the subgroup chain `S_l^n` from Eq. (28)
  (`main.tex:408-412`).

## Main results

* `Papers.arxiv_2102_01781.generatorTransform_closure`, `generatorTransform_linearIndependent`,
  `generatorTransform_anticommute_self`, `generatorTransform_commute_ne`, and
  `generatorTransform_preserves_symplecticProd`: properties of Definition 6 (`main.tex:387`).
* `Papers.arxiv_2102_01781.card_lagrangeSubgroup_zero`, `lagrangeSubgroup_step_card`,
  `lagrangeSubgroup_top_eq_bot`, and `lemma_four_lagrange`: Lemma 4 (`main.tex:400-419`,
  `\label{lagrangelemma}`), following the paper's exact Lagrange-index proof.
* `Papers.arxiv_2102_01781.theorem_five`: Theorem 5 (`main.tex:422-451`, `\label{the:5}`),
  existence and construction of `{A_n, B_n, V_n}` satisfying `Π` for every `n ≤ r`.
-/

public section

namespace Papers.arxiv_2102_01781

open Matrix Finset

/-! ### Single-qubit `X`/`Z` axes (`main.tex:390`) -/

/-- The two single-qubit Pauli axis labels `X` and `Z` appearing in `B_n` (`main.tex:390`). -/
inductive XZAxis
  | X
  | Z
  deriving DecidableEq, Repr, Inhabited

/-- Embed `XZAxis` into `PauliLabel`. -/
def XZAxis.toPauliLabel : XZAxis → PauliLabel
  | .X => .X
  | .Z => .Z

@[simp]
theorem XZAxis.toPauliLabel_X : XZAxis.X.toPauliLabel = PauliLabel.X := by rfl

@[simp]
theorem XZAxis.toPauliLabel_Z : XZAxis.Z.toPauliLabel = PauliLabel.Z := by rfl

/-- The single-qubit operator `σ^{ρ}_j` for `ρ : XZAxis`. -/
noncomputable def singleAxisOp {m : ℕ} (j : Fin m) (ρ : XZAxis) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  sigmaOp j ρ.toPauliLabel

/-- `singleAxisOp j .X = sigmaX j`. -/
@[simp]
theorem singleAxisOp_X {m : ℕ} (j : Fin m) : singleAxisOp j .X = sigmaX j := by
  rw [singleAxisOp, XZAxis.toPauliLabel_X, sigmaOp_X]

/-- `singleAxisOp j .Z = sigmaZ j`. -/
@[simp]
theorem singleAxisOp_Z {m : ℕ} (j : Fin m) : singleAxisOp j .Z = sigmaZ j := by
  rw [singleAxisOp, XZAxis.toPauliLabel_Z, sigmaOp_Z]

/-- `singleAxisOp j ρ` as a `singleQubitOp`. -/
theorem singleAxisOp_eq_singleQubitOp {m : ℕ} (j : Fin m) (ρ : XZAxis) :
    singleAxisOp j ρ = singleQubitOp j ρ.toPauliLabel.toMatrix := by
  cases ρ
  · rw [singleAxisOp_X, XZAxis.toPauliLabel_X, PauliLabel.toMatrix_X, singleQubitOp_pauliX]
  · rw [singleAxisOp_Z, XZAxis.toPauliLabel_Z, PauliLabel.toMatrix_Z, singleQubitOp_pauliZ]

/-- The single-qubit operator `σ^{ρ}_j` as an element of `pauliGroupSubgroup m`. -/
noncomputable def singleAxisElem {m : ℕ} (j : Fin m) (ρ : XZAxis) :
    pauliGroupSubgroup m :=
  sigmaElem j ρ.toPauliLabel

/-- Matrix coercion of `singleAxisElem j ρ` is `singleAxisOp j ρ`. -/
theorem singleAxisElem_coe {m : ℕ} (j : Fin m) (ρ : XZAxis) :
    pauliMat (singleAxisElem j ρ) = singleAxisOp j ρ :=
  sigmaElem_coe j ρ.toPauliLabel

/-- `singleAxisOp j ρ` is Hermitian. -/
theorem singleAxisOp_isHermitian {m : ℕ} (j : Fin m) (ρ : XZAxis) :
    (singleAxisOp j ρ).IsHermitian :=
  sigmaOp_isHermitian j ρ.toPauliLabel

/-- `singleAxisOp j ρ` squares to `1`. -/
theorem singleAxisOp_mul_self {m : ℕ} (j : Fin m) (ρ : XZAxis) :
    singleAxisOp j ρ * singleAxisOp j ρ = 1 :=
  sigmaOp_mul_self j ρ.toPauliLabel

/-- Symplectic inner product of a vector `v` with `singleAxisElem j ρ`. -/
theorem symplecticProd_singleAxisElem {m : ℕ} (v : SymplecticVec m) (j : Fin m) (ρ : XZAxis) :
    symplecticProd v (pauliToVec (singleAxisElem j ρ)) =
      match ρ with
      | .X => v.2 j
      | .Z => v.1 j := by
  cases ρ
  · change symplecticProd v (pauliToVec (sigmaElem j .X)) = v.2 j
    rw [pauliToVec_sigmaElem_X, symplecticProd_apply, dotProduct_zero, zero_add,
      dotProduct, Finset.sum_eq_single j]
    · simp [Pi.single_eq_same]
    · intro k _ hkj; dsimp only; rw [Pi.single_eq_of_ne hkj, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · change symplecticProd v (pauliToVec (sigmaElem j .Z)) = v.1 j
    rw [pauliToVec_sigmaElem_Z, symplecticProd_apply, dotProduct_zero, add_zero,
      dotProduct, Finset.sum_eq_single j]
    · simp [Pi.single_eq_same]
    · intro k _ hkj; dsimp only; rw [Pi.single_eq_of_ne hkj, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Symplectic inner product of `singleAxisElem j ρ` with `v`. -/
theorem symplecticProd_singleAxisElem_left {m : ℕ} (j : Fin m) (ρ : XZAxis)
    (v : SymplecticVec m) :
    symplecticProd (pauliToVec (singleAxisElem j ρ)) v =
      match ρ with
      | .X => v.2 j
      | .Z => v.1 j := by
  rw [symplecticProd_comm, symplecticProd_singleAxisElem]

/-- Choosing `ρ = X` when `P_j ∈ {Y, Z}` and `ρ = Z` when `P_j = X` (`main.tex:432-435, 444-447`)
guarantees anticommutation with `σ^ρ_j`. -/
theorem anticommute_choose_axis {m : ℕ} (g : pauliGroupSubgroup m) (j : Fin m)
    (hne : pauliWordOf g j ≠ PauliLabel.I) :
    let ρ : XZAxis := if pauliWordOf g j = .X then .Z else .X
    symplecticProd (pauliToVec (singleAxisElem j ρ)) (pauliToVec g) = 1 := by
  intro ρ
  rw [symplecticProd_singleAxisElem_left]
  cases hp : pauliWordOf g j
  · exact absurd hp hne
  · simp only [ρ, hp, ↓reduceIte, pauliToVec_fst, PauliLabel.equivBits_X]
  · simp only [ρ, hp, reduceCtorEq, ↓reduceIte, pauliToVec_snd, PauliLabel.equivBits_Y]
  · simp only [ρ, hp, reduceCtorEq, ↓reduceIte, pauliToVec_snd, PauliLabel.equivBits_Z]

/-! ### Definition 6: Generator transform (`main.tex:378-388`, `\label{def:gentransform}`) -/

/-- Definition 6 (`main.tex:378-388`, `\label{def:gentransform}`): given generators
`τ : Fin r → P_m`, index `i : Fin r`, and single-qubit operator `σ^ρ_j`, replaces every `τ k`
(`k ≠ i`) that anticommutes with `σ^ρ_j` by `τ i * τ k`. -/
noncomputable def generatorTransform {m r : ℕ} (τ : Fin r → pauliGroupSubgroup m)
    (i : Fin r) (j : Fin m) (ρ : PauliLabel) : Fin r → pauliGroupSubgroup m :=
  fun k ↦
    if k = i ∨ symplecticProd (pauliToVec (τ k)) (pauliToVec (sigmaElem j ρ)) = 0
    then τ k else τ i * τ k

/-- `generatorTransform` fixes index `i`. -/
theorem generatorTransform_self {m r : ℕ} (τ : Fin r → pauliGroupSubgroup m)
    (i : Fin r) (j : Fin m) (ρ : PauliLabel) :
    generatorTransform τ i j ρ i = τ i := by
  simp [generatorTransform]

/-- Every transformed generator stays in `S`. -/
theorem generatorTransform_mem {m r : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    {τ : Fin r → pauliGroupSubgroup m} (hmem : ∀ k, τ k ∈ S)
    (i : Fin r) (j : Fin m) (ρ : PauliLabel) (k : Fin r) :
    generatorTransform τ i j ρ k ∈ S := by
  unfold generatorTransform
  split_ifs
  · exact hmem k
  · exact S.mul_mem (hmem i) (hmem k)

/-- The transformed generators generate the exact same subgroup `S` (`main.tex:387`, Lemma 2). -/
theorem generatorTransform_closure {m r : ℕ} (τ : Fin r → pauliGroupSubgroup m)
    (i : Fin r) (j : Fin m) (ρ : PauliLabel) :
    Subgroup.closure (Set.range (generatorTransform τ i j ρ)) =
      Subgroup.closure (Set.range τ) := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨k, rfl⟩
    exact generatorTransform_mem (S := Subgroup.closure (Set.range τ))
      (fun l ↦ Subgroup.subset_closure ⟨l, rfl⟩) i j ρ k
  · rw [Subgroup.closure_le]
    rintro _ ⟨k, rfl⟩
    by_cases hcond : k = i ∨ symplecticProd (pauliToVec (τ k)) (pauliToVec (sigmaElem j ρ)) = 0
    · apply Subgroup.subset_closure
      exact ⟨k, by simp [generatorTransform, hcond]⟩
    · have hi : τ i ∈ Subgroup.closure (Set.range (generatorTransform τ i j ρ)) := by
        apply Subgroup.subset_closure
        exact ⟨i, generatorTransform_self τ i j ρ⟩
      have hmul : τ i * τ k ∈ Subgroup.closure (Set.range (generatorTransform τ i j ρ)) := by
        apply Subgroup.subset_closure
        exact ⟨k, by simp [generatorTransform, hcond]⟩
      have hrec := Subgroup.mul_mem _ (Subgroup.inv_mem _ hi) hmul
      simpa using hrec

/-- The transformed generators remain `𝔽₂`-linearly independent (`main.tex:387`). -/
theorem generatorTransform_linearIndependent {m r : ℕ} {τ : Fin r → pauliGroupSubgroup m}
    (hind : LinearIndependent (ZMod 2) (fun k ↦ pauliToVec (τ k)))
    (i : Fin r) (j : Fin m) (ρ : PauliLabel) :
    LinearIndependent (ZMod 2) (fun k ↦ pauliToVec (generatorTransform τ i j ρ k)) := by
  rw [Fintype.linearIndependent_iff] at hind ⊢
  intro c hc
  let flip : Fin r → Prop := fun k ↦
    ¬ (k = i ∨ symplecticProd (pauliToVec (τ k)) (pauliToVec (sigmaElem j ρ)) = 0)
  have hvec : ∀ k : Fin r,
      pauliToVec (generatorTransform τ i j ρ k) =
        pauliToVec (τ k) + (if flip k then pauliToVec (τ i) else 0) := by
    intro k
    by_cases hcond : k = i ∨ symplecticProd (pauliToVec (τ k)) (pauliToVec (sigmaElem j ρ)) = 0
    · have hnf : ¬ flip k := not_not.mpr hcond
      simp [generatorTransform, hcond, hnf]
    · have hf : flip k := hcond
      simp [generatorTransform, hcond, hf, pauliToVec_mul, add_comm]
  let d : Fin r → ZMod 2 := fun k ↦
    if k = i then c i + ∑ l : Fin r, if flip l then c l else 0 else c k
  have hd_sum : ∑ k : Fin r, d k • pauliToVec (τ k) = 0 := by
    rw [← hc]
    have hexpand :
        (∑ k : Fin r, c k • pauliToVec (generatorTransform τ i j ρ k)) =
          (∑ k : Fin r, c k • pauliToVec (τ k)) +
          (∑ k : Fin r, (if flip k then c k else 0) • pauliToVec (τ i)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hvec k, smul_add]
      by_cases hf : flip k <;> simp [hf]
    rw [hexpand, ← Finset.sum_smul]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun k ↦ c k • pauliToVec (τ k)) (Finset.mem_univ i)]
    have herase :
        (∑ k ∈ Finset.univ.erase i, d k • pauliToVec (τ k)) =
          ∑ k ∈ Finset.univ.erase i, c k • pauliToVec (τ k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [d, Finset.ne_of_mem_erase hk]
    rw [herase]
    simp only [d, ↓reduceIte, add_smul]
    abel
  have hd0 := hind d hd_sum
  have hne : ∀ k : Fin r, k ≠ i → c k = 0 := by
    intro k hki
    have hdk := hd0 k
    simpa [d, hki] using hdk
  intro k
  by_cases hki : k = i
  · subst hki
    have hdi := hd0 k
    simp only [d, ↓reduceIte] at hdi
    have hsum0 : (∑ l : Fin r, if flip l then c l else 0) = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hfl : flip l
      · have hli : l ≠ k := fun h ↦ hfl (Or.inl h)
        simp [hfl, hne l hli]
      · simp [hfl]
    rw [hsum0, add_zero] at hdi
    exact hdi
  · exact hne k hki

/-- Under `generatorTransform`, `τ̃ i` still anticommutes with `σ^ρ_j` (`main.tex:387`). -/
theorem generatorTransform_anticommute_self {m r : ℕ} (τ : Fin r → pauliGroupSubgroup m)
    {i : Fin r} {j : Fin m} {ρ : PauliLabel}
    (hanti : symplecticProd (pauliToVec (τ i)) (pauliToVec (sigmaElem j ρ)) = 1) :
    symplecticProd (pauliToVec (generatorTransform τ i j ρ i))
      (pauliToVec (sigmaElem j ρ)) = 1 := by
  rw [generatorTransform_self]
  exact hanti

/-- Under `generatorTransform`, every `τ̃ k` (`k ≠ i`) commutes with `σ^ρ_j` (`main.tex:387`,
Lemma 3). -/
theorem generatorTransform_commute_ne {m r : ℕ} (τ : Fin r → pauliGroupSubgroup m)
    {i k : Fin r} (hki : k ≠ i) {j : Fin m} {ρ : PauliLabel}
    (hanti : symplecticProd (pauliToVec (τ i)) (pauliToVec (sigmaElem j ρ)) = 1) :
    symplecticProd (pauliToVec (generatorTransform τ i j ρ k))
      (pauliToVec (sigmaElem j ρ)) = 0 := by
  unfold generatorTransform
  by_cases hcomm : symplecticProd (pauliToVec (τ k)) (pauliToVec (sigmaElem j ρ)) = 0
  · simp [hcomm]
  · have hcond : ¬ (k = i ∨ symplecticProd (pauliToVec (τ k)) (pauliToVec (sigmaElem j ρ)) = 0) :=
      not_or.mpr ⟨hki, hcomm⟩
    rw [ite_eq_right hcond, pauliToVec_mul, symplecticProd_add_left, hanti]
    rcases zmod2_cases (symplecticProd (pauliToVec (τ k)) (pauliToVec (sigmaElem j ρ))) with h0 | h1
    · exact absurd h0 hcomm
    · rw [h1]; decide

/-- If `v` is symplectically orthogonal to `τ i`, then `generatorTransform` preserves the
symplectic inner product of every `τ k` with `v`. -/
theorem generatorTransform_preserves_symplecticProd {m r : ℕ} (τ : Fin r → pauliGroupSubgroup m)
    {i : Fin r} {j : Fin m} {ρ : PauliLabel} {v : SymplecticVec m}
    (hv : symplecticProd (pauliToVec (τ i)) v = 0) (k : Fin r) :
    symplecticProd (pauliToVec (generatorTransform τ i j ρ k)) v =
      symplecticProd (pauliToVec (τ k)) v := by
  unfold generatorTransform
  split_ifs
  · rfl
  · rw [pauliToVec_mul, symplecticProd_add_left, hv, zero_add]

/-! ### Predicate `Π({A_n, B_n, V_n})` (`main.tex:390-398`, `\label{eq:predicament}`) -/

/-- A reduction triple `{A_n, B_n, V_n}` (`main.tex:390`) for a symmetry group `S ≤ P_m` with `r`
independent generators and `n` distinct qubit indices `q(1), …, q(n)` paired with axes
`ρ(1), …, ρ(n) ∈ {X, Z}`. -/
@[ext]
structure ReductionTriple (m r n : ℕ) (S : Subgroup (pauliGroupSubgroup m)) where
  /-- Distinct qubit indices `q(1), …, q(n)` forming `A_n`. -/
  qubit : Fin n → Fin m
  /-- Distinctness of the chosen qubit indices (`i ≠ j → q(i) ≠ q(j)`). -/
  qubit_injective : Function.Injective qubit
  /-- Single-qubit axes `ρ(1), …, ρ(n) ∈ {X, Z}` forming `B_n`. -/
  axis : Fin n → XZAxis
  /-- Independent generating family `ν₁, …, ν_r` of `S` forming `V_n`. -/
  gen : Fin r → pauliGroupSubgroup m
  /-- The generators `V_n` generate `S`. -/
  gen_closure : Subgroup.closure (Set.range gen) = S
  /-- The generators `V_n` have `𝔽₂`-linearly independent symplectic vectors. -/
  gen_linearIndependent : LinearIndependent (ZMod 2) (fun k ↦ pauliToVec (gen k))

/-- Every generator `T.gen k` of a `ReductionTriple` belongs to `S`. -/
theorem ReductionTriple.gen_mem {m r n : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (T : ReductionTriple m r n S) (k : Fin r) : T.gen k ∈ S := by
  have h : T.gen k ∈ Subgroup.closure (Set.range T.gen) := Subgroup.subset_closure ⟨k, rfl⟩
  rwa [T.gen_closure] at h

/-- Predicate `Π({A_n, B_n, V_n})` (`main.tex:392-397`, `\label{eq:predicament}`):
`σ^{ρ(i)}_{q(i)} ν_j = (-1)^{δ_{i,j}} ν_j σ^{ρ(i)}_{q(i)}` for all `i : Fin n` and `j : Fin r`. -/
def SatisfiesPi {m r n : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (T : ReductionTriple m r n S) : Prop :=
  ∀ (i : Fin n) (j : Fin r),
    singleAxisOp (T.qubit i) (T.axis i) * pauliMat (T.gen j) =
      (if (i : ℕ) = (j : ℕ) then (-1 : ℂ) else 1) •
        (pauliMat (T.gen j) * singleAxisOp (T.qubit i) (T.axis i))

/-- Pointwise commutation/anticommutation law from `SatisfiesPi T`. -/
theorem SatisfiesPi.apply {m r n : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    {T : ReductionTriple m r n S} (hPi : SatisfiesPi T) (i : Fin n) (j : Fin r) :
    singleAxisOp (T.qubit i) (T.axis i) * pauliMat (T.gen j) =
      (if (i : ℕ) = (j : ℕ) then (-1 : ℂ) else 1) •
        (pauliMat (T.gen j) * singleAxisOp (T.qubit i) (T.axis i)) :=
  hPi i j

/-- Symplectic-form characterization of `SatisfiesPi T`. -/
theorem satisfiesPi_iff_symplecticProd {m r n : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (T : ReductionTriple m r n S) :
    SatisfiesPi T ↔
      ∀ (i : Fin n) (j : Fin r),
        symplecticProd (pauliToVec (singleAxisElem (T.qubit i) (T.axis i)))
          (pauliToVec (T.gen j)) = if (i : ℕ) = (j : ℕ) then 1 else 0 := by
  constructor
  · intro hPi i j
    have h := hPi i j
    rw [← singleAxisElem_coe] at h
    by_cases hij : (i : ℕ) = (j : ℕ)
    · rw [ite_eq_left hij] at h ⊢
      rw [neg_one_smul] at h
      exact (anticommute_pauliElem_iff _ _).mp h
    · rw [ite_eq_right hij] at h ⊢
      rw [one_smul] at h
      exact (commute_pauliElem_iff _ _).mp (pauliMat_injective h)
  · intro hsymp i j
    have h := hsymp i j
    rw [← singleAxisElem_coe]
    by_cases hij : (i : ℕ) = (j : ℕ)
    · rw [ite_eq_left hij] at h ⊢
      rw [neg_one_smul]
      exact (anticommute_pauliElem_iff _ _).mpr h
    · rw [ite_eq_right hij] at h ⊢
      rw [one_smul]
      exact congrArg pauliMat ((commute_pauliElem_iff _ _).mpr h)

/-! ### Lemma 4 (`main.tex:400-419`, `\label{lagrangelemma}`) -/

/-- The subgroup `S_l^n({A_n, B_n, V_n})` (`main.tex:408-412`, Eq. (28)) in the phase-free Pauli
group `SymplecticVec m`: Pauli words trivial outside `A_n`, commuting with `ν₁, …, ν_l`, and
commuting with all `σ^{ρ(w)}_{q(w)}` for `w ∈ {1, …, n}`. -/
def lagrangeSubgroup {m r n : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (T : ReductionTriple m r n S) (l : ℕ) : AddSubgroup (SymplecticVec m) where
  carrier := { v |
    (∀ j : Fin m, j ∉ Set.range T.qubit → v.1 j = 0 ∧ v.2 j = 0) ∧
    (∀ i : Fin r, (i : ℕ) < l → symplecticProd v (pauliToVec (T.gen i)) = 0) ∧
    (∀ w : Fin n, symplecticProd v (pauliToVec (singleAxisElem (T.qubit w) (T.axis w))) = 0) }
  zero_mem' := ⟨fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ symplecticProd_zero_left _,
    fun _ ↦ symplecticProd_zero_left _⟩
  add_mem' := by
    rintro u v ⟨hu1, hu2, hu3⟩ ⟨hv1, hv2, hv3⟩
    refine ⟨fun j hj ↦ ?_, fun i hi ↦ ?_, fun w ↦ ?_⟩
    · exact ⟨by simp [(hu1 j hj).1, (hv1 j hj).1], by simp [(hu1 j hj).2, (hv1 j hj).2]⟩
    · rw [symplecticProd_add_left, hu2 i hi, hv2 i hi, add_zero]
    · rw [symplecticProd_add_left, hu3 w, hv3 w, add_zero]
  neg_mem' := by
    rintro v ⟨h1, h2, h3⟩
    have hneg : -v = v := by
      ext k <;> simp [CharTwo.neg_eq]
    rw [hneg]
    exact ⟨h1, h2, h3⟩

/-- Monotonicity of the subgroup chain `S_{l+1}^n ≤ S_l^n` (`main.tex:413`). -/
theorem lagrangeSubgroup_antitone {m r n : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (T : ReductionTriple m r n S) (l : ℕ) :
    lagrangeSubgroup T (l + 1) ≤ lagrangeSubgroup T l := by
  rintro v ⟨h1, h2, h3⟩
  exact ⟨h1, fun i hi ↦ h2 i (Nat.lt_succ_of_lt hi), h3⟩

/-- Base cardinality `|S_0^n| = 2^n` (`main.tex:413`). -/
theorem card_lagrangeSubgroup_zero {m r n : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (T : ReductionTriple m r n S) :
    Nat.card (lagrangeSubgroup T 0) = 2 ^ n := by
  let f : (Fin n → ZMod 2) → SymplecticVec m := fun c ↦
    ∑ w : Fin n, c w • pauliToVec (singleAxisElem (T.qubit w) (T.axis w))
  have hf_fst : ∀ (c : Fin n → ZMod 2) (j : Fin m),
      (f c).1 j = ∑ w : Fin n,
        if T.qubit w = j ∧ T.axis w = .X then c w else 0 := by
    intro c j
    change (∑ w : Fin n, c w • pauliToVec (singleAxisElem (T.qubit w) (T.axis w))).1 j = _
    rw [Prod.fst_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    cases hax : T.axis w
    · change c w * (pauliToVec (sigmaElem (T.qubit w) .X)).1 j = _
      rw [pauliToVec_sigmaElem_X]
      by_cases hqj : T.qubit w = j
      · subst hqj; simp [Pi.single_eq_same]
      · simp [hqj]
    · change c w * (pauliToVec (sigmaElem (T.qubit w) .Z)).1 j = _
      rw [pauliToVec_sigmaElem_Z]
      simp
  have hf_snd : ∀ (c : Fin n → ZMod 2) (j : Fin m),
      (f c).2 j = ∑ w : Fin n,
        if T.qubit w = j ∧ T.axis w = .Z then c w else 0 := by
    intro c j
    change (∑ w : Fin n, c w • pauliToVec (singleAxisElem (T.qubit w) (T.axis w))).2 j = _
    rw [Prod.snd_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    cases hax : T.axis w
    · change c w * (pauliToVec (sigmaElem (T.qubit w) .X)).2 j = _
      rw [pauliToVec_sigmaElem_X]
      simp
    · change c w * (pauliToVec (sigmaElem (T.qubit w) .Z)).2 j = _
      rw [pauliToVec_sigmaElem_Z]
      by_cases hqj : T.qubit w = j
      · subst hqj; simp [Pi.single_eq_same]
      · simp [hqj]
  have hf_mem : ∀ c : Fin n → ZMod 2, f c ∈ lagrangeSubgroup T 0 := by
    intro c
    refine ⟨fun j hj ↦ ⟨?_, ?_⟩, fun _ hi ↦ absurd hi (Nat.not_lt_zero _), fun w₀ ↦ ?_⟩
    · rw [hf_fst]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      have hne : T.qubit w ≠ j := fun h ↦ hj ⟨w, h⟩
      simp [hne]
    · rw [hf_snd]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      have hne : T.qubit w ≠ j := fun h ↦ hj ⟨w, h⟩
      simp [hne]
    · rw [symplecticProd_singleAxisElem]
      cases hax : T.axis w₀
      · rw [hf_snd]
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        by_cases hww : w = w₀
        · subst hww; simp [hax]
        · have hne : T.qubit w ≠ T.qubit w₀ := fun h ↦ hww (T.qubit_injective h)
          simp [hne]
      · rw [hf_fst]
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        by_cases hww : w = w₀
        · subst hww; simp [hax]
        · have hne : T.qubit w ≠ T.qubit w₀ := fun h ↦ hww (T.qubit_injective h)
          simp [hne]
  have hf_coord : ∀ (c : Fin n → ZMod 2) (w₀ : Fin n),
      (match T.axis w₀ with
        | .X => (f c).1 (T.qubit w₀)
        | .Z => (f c).2 (T.qubit w₀)) = c w₀ := by
    intro c w₀
    cases hax : T.axis w₀
    · rw [hf_fst, Finset.sum_eq_single w₀]
      · simp [hax]
      · intro w _ hne
        have hq : T.qubit w ≠ T.qubit w₀ := fun h ↦ hne (T.qubit_injective h)
        simp [hq]
      · intro h; exact absurd (Finset.mem_univ w₀) h
    · rw [hf_snd, Finset.sum_eq_single w₀]
      · simp [hax]
      · intro w _ hne
        have hq : T.qubit w ≠ T.qubit w₀ := fun h ↦ hne (T.qubit_injective h)
        simp [hq]
      · intro h; exact absurd (Finset.mem_univ w₀) h
  let e : (Fin n → ZMod 2) ≃ lagrangeSubgroup T 0 :=
    Equiv.ofBijective (fun c ↦ ⟨f c, hf_mem c⟩)
      ⟨by
        intro c₁ c₂ h
        have hv : f c₁ = f c₂ := congrArg Subtype.val h
        funext w₀
        rw [← hf_coord c₁ w₀, ← hf_coord c₂ w₀, hv],
       by
        rintro ⟨v, hv1, _, hv3⟩
        let c : Fin n → ZMod 2 := fun w ↦
          match T.axis w with
          | .X => v.1 (T.qubit w)
          | .Z => v.2 (T.qubit w)
        refine ⟨c, Subtype.ext ?_⟩
        ext j
        · rw [hf_fst]
          by_cases hj : j ∈ Set.range T.qubit
          · rcases hj with ⟨w₀, rfl⟩
            rw [Finset.sum_eq_single w₀]
            · have h3 := hv3 w₀
              rw [symplecticProd_singleAxisElem] at h3
              cases hax : T.axis w₀
              · simp [c, hax]
              · simp only [hax] at h3
                simp only [reduceCtorEq, and_false, ↓reduceIte]
                exact h3.symm
            · intro w _ hne
              have hq : T.qubit w ≠ T.qubit w₀ := fun h ↦ hne (T.qubit_injective h)
              simp [hq]
            · intro h; exact absurd (Finset.mem_univ w₀) h
          · rw [(hv1 j hj).1]
            refine Finset.sum_eq_zero fun w _ ↦ ?_
            have hq : T.qubit w ≠ j := fun h ↦ hj ⟨w, h⟩
            simp [hq]
        · rw [hf_snd]
          by_cases hj : j ∈ Set.range T.qubit
          · rcases hj with ⟨w₀, rfl⟩
            rw [Finset.sum_eq_single w₀]
            · have h3 := hv3 w₀
              rw [symplecticProd_singleAxisElem] at h3
              cases hax : T.axis w₀
              · simp only [hax] at h3
                simp only [reduceCtorEq, and_false, ↓reduceIte]
                exact h3.symm
              · simp [c, hax]
            · intro w _ hne
              have hq : T.qubit w ≠ T.qubit w₀ := fun h ↦ hne (T.qubit_injective h)
              simp [hq]
            · intro h; exact absurd (Finset.mem_univ w₀) h
          · rw [(hv1 j hj).2]
            refine Finset.sum_eq_zero fun w _ ↦ ?_
            have hq : T.qubit w ≠ j := fun h ↦ hj ⟨w, h⟩
            simp [hq]⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-- Step-index bound via Lagrange's theorem (`main.tex:414-418`):
for `l < n ≤ r`, `σ^{ρ(l+1)}_{q(l+1)} ∈ S_l^n \ S_{l+1}^n`, so `2 * |S_{l+1}^n| ≤ |S_l^n|`. -/
theorem lagrangeSubgroup_step_card {m r n : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (T : ReductionTriple m r n S) (hPi : SatisfiesPi T) {l : ℕ} (hl : l < n) (hlr : l < r) :
    2 * Nat.card (lagrangeSubgroup T (l + 1)) ≤ Nat.card (lagrangeSubgroup T l) := by
  let H : AddSubgroup (lagrangeSubgroup T l) :=
    (lagrangeSubgroup T (l + 1)).addSubgroupOf (lagrangeSubgroup T l)
  have hlag := AddSubgroup.index_mul_card H
  have hcardH : Nat.card H = Nat.card (lagrangeSubgroup T (l + 1)) := by
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, lagrangeSubgroup_antitone T l y.2⟩, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hPi' := (satisfiesPi_iff_symplecticProd T).mp hPi
  let v := pauliToVec (singleAxisElem (T.qubit ⟨l, hl⟩) (T.axis ⟨l, hl⟩))
  have hv_mem : v ∈ lagrangeSubgroup T l := by
    refine ⟨fun j hj ↦ ?_, fun i hi ↦ ?_, fun w ↦ ?_⟩
    · have hne : j ≠ T.qubit ⟨l, hl⟩ := fun h ↦ hj ⟨⟨l, hl⟩, h.symm⟩
      dsimp only [v]
      cases hax : T.axis ⟨l, hl⟩
      · change (pauliToVec (sigmaElem (T.qubit ⟨l, hl⟩) .X)).1 j = 0 ∧
          (pauliToVec (sigmaElem (T.qubit ⟨l, hl⟩) .X)).2 j = 0
        rw [pauliToVec_sigmaElem_X]
        exact ⟨Pi.single_eq_of_ne hne _, rfl⟩
      · change (pauliToVec (sigmaElem (T.qubit ⟨l, hl⟩) .Z)).1 j = 0 ∧
          (pauliToVec (sigmaElem (T.qubit ⟨l, hl⟩) .Z)).2 j = 0
        rw [pauliToVec_sigmaElem_Z]
        exact ⟨rfl, Pi.single_eq_of_ne hne _⟩
    · have h := hPi' ⟨l, hl⟩ i
      have hne : l ≠ (i : ℕ) := Nat.ne_of_gt hi
      simpa [v, hne] using h
    · rw [symplecticProd_singleAxisElem]
      by_cases hw : w = ⟨l, hl⟩
      · subst hw
        simpa [v, symplecticProd_singleAxisElem] using symplecticProd_self v
      · have hq : T.qubit w ≠ T.qubit ⟨l, hl⟩ := fun h ↦ hw (T.qubit_injective h)
        dsimp only [v]
        cases hax1 : T.axis ⟨l, hl⟩ <;> cases hax2 : T.axis w
        · change (pauliToVec (sigmaElem (T.qubit ⟨l, hl⟩) .X)).2 (T.qubit w) = 0
          rw [pauliToVec_sigmaElem_X]; rfl
        · change (pauliToVec (sigmaElem (T.qubit ⟨l, hl⟩) .X)).1 (T.qubit w) = 0
          rw [pauliToVec_sigmaElem_X]; exact Pi.single_eq_of_ne hq _
        · change (pauliToVec (sigmaElem (T.qubit ⟨l, hl⟩) .Z)).2 (T.qubit w) = 0
          rw [pauliToVec_sigmaElem_Z]; exact Pi.single_eq_of_ne hq _
        · change (pauliToVec (sigmaElem (T.qubit ⟨l, hl⟩) .Z)).1 (T.qubit w) = 0
          rw [pauliToVec_sigmaElem_Z]; rfl
  have hv_not_mem : v ∉ lagrangeSubgroup T (l + 1) := by
    intro hmem
    have h0 := hmem.2.1 ⟨l, hlr⟩ (Nat.lt_succ_self l)
    have h1 := hPi' ⟨l, hl⟩ ⟨l, hlr⟩
    simp only [↓reduceIte] at h1
    rw [h0] at h1
    exact absurd h1 (by decide)
  have hHneTop : H ≠ ⊤ := by
    intro htop
    have hmem : (⟨v, hv_mem⟩ : lagrangeSubgroup T l) ∈ H := by rw [htop]; trivial
    exact hv_not_mem hmem
  have hindex_ne_one : H.index ≠ 1 := by
    intro h1
    exact hHneTop (AddSubgroup.index_eq_one.mp h1)
  have hpos_l : 0 < Nat.card (lagrangeSubgroup T l) := Nat.card_pos
  have hindex_ne_zero : H.index ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hlag
    omega
  have hindex_ge_two : 2 ≤ H.index := by omega
  rw [hcardH] at hlag
  calc 2 * Nat.card (lagrangeSubgroup T (l + 1))
      ≤ H.index * Nat.card (lagrangeSubgroup T (l + 1)) :=
        Nat.mul_le_mul_right _ hindex_ge_two
    _ = Nat.card (lagrangeSubgroup T l) := hlag

/-- Therefore `|S_n^n| = 1`, so `S_n^n = {0}` (`main.tex:418`). -/
theorem lagrangeSubgroup_top_eq_bot {m r n : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (T : ReductionTriple m r n S) (hPi : SatisfiesPi T) (hnr : n ≤ r) :
    lagrangeSubgroup T n = ⊥ := by
  have hbound : ∀ l : ℕ, l ≤ n →
      2 ^ l * Nat.card (lagrangeSubgroup T l) ≤ Nat.card (lagrangeSubgroup T 0) := by
    intro l
    induction l with
    | zero => intro _; simp
    | succ l ih =>
      intro hln
      have hl : l < n := Nat.lt_of_succ_le hln
      have hlr : l < r := lt_of_lt_of_le hl hnr
      have hstep := lagrangeSubgroup_step_card T hPi hl hlr
      calc 2 ^ (l + 1) * Nat.card (lagrangeSubgroup T (l + 1))
          = 2 ^ l * (2 * Nat.card (lagrangeSubgroup T (l + 1))) := by ring
        _ ≤ 2 ^ l * Nat.card (lagrangeSubgroup T l) := Nat.mul_le_mul_left _ hstep
        _ ≤ Nat.card (lagrangeSubgroup T 0) := ih (Nat.le_of_lt hl)
  have htop := hbound n le_rfl
  rw [card_lagrangeSubgroup_zero T] at htop
  have hpos : 0 < Nat.card (lagrangeSubgroup T n) := Nat.card_pos
  have hpow_pos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hcard1 : Nat.card (lagrangeSubgroup T n) = 1 := by
    have hle1 : Nat.card (lagrangeSubgroup T n) ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have h2 : 2 ^ n * 2 ≤ 2 ^ n * Nat.card (lagrangeSubgroup T n) :=
        Nat.mul_le_mul_left _ hgt
      omega
    omega
  have hsub : Subsingleton (lagrangeSubgroup T n) :=
    (Nat.card_eq_one_iff_exists.mp hcard1).elim fun x hx ↦
      ⟨fun a b ↦ (hx a).trans (hx b).symm⟩
  ext v
  constructor
  · intro hv
    have heq : (⟨v, hv⟩ : lagrangeSubgroup T n) = ⟨0, (lagrangeSubgroup T n).zero_mem⟩ :=
      Subsingleton.elim _ _
    exact congrArg Subtype.val heq
  · intro hv
    rw [AddSubgroup.mem_bot] at hv
    rw [hv]
    exact (lagrangeSubgroup T n).zero_mem

/-- Lemma 4 (`main.tex:400-419`, `\label{lagrangelemma}`): assuming `Π({A_n, B_n, V_n})` holds
for a symmetry group `S` and `n < r`, the `(n + 1)`-th generator `τ_{n+1}` has at least one
non-identity Pauli factor `P_j ≠ I` at a qubit `j ∉ A_n`. -/
theorem lemma_four_lagrange {m r n : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (hS : IsSymmetryGroup S) (T : ReductionTriple m r n S)
    (hPi : SatisfiesPi T) (hn : n < r) :
    ∃ j : Fin m, j ∉ Set.range T.qubit ∧ pauliWordOf (T.gen ⟨n, hn⟩) j ≠ PauliLabel.I := by
  by_contra hall
  push Not at hall
  have hPi' := (satisfiesPi_iff_symplecticProd T).mp hPi
  have hmem : pauliToVec (T.gen ⟨n, hn⟩) ∈ lagrangeSubgroup T n := by
    refine ⟨fun j hj ↦ ?_, fun i _ ↦ ?_, fun w ↦ ?_⟩
    · have hI := hall j hj
      rw [pauliToVec_fst, pauliToVec_snd, hI, PauliLabel.equivBits_I]
      exact ⟨rfl, rfl⟩
    · exact (commute_pauliElem_iff _ _).mp (hS.commute (T.gen_mem ⟨n, hn⟩) (T.gen_mem i))
    · rw [symplecticProd_comm]
      have h := hPi' w ⟨n, hn⟩
      have hne : (w : ℕ) ≠ n := Nat.ne_of_lt w.isLt
      simpa [hne] using h
  rw [lagrangeSubgroup_top_eq_bot T hPi (Nat.le_of_lt hn), AddSubgroup.mem_bot] at hmem
  exact T.gen_linearIndependent.ne_zero ⟨n, hn⟩ hmem

/-! ### Theorem 5 (`main.tex:422-451`, `\label{the:5}`) -/

/-- Theorem 5 (`main.tex:422-451`, `\label{the:5}`): for any symmetry group
`S = ⟨τ₁, …, τ_r⟩ ≤ P_m` given by an independent generating set `τ : Fin r → P_m`, and for every
`n ≤ r`, there exists a triple `{A_n, B_n, V_n}` satisfying `Π({A_n, B_n, V_n})`. -/
theorem theorem_five {m r : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (hS : IsSymmetryGroup S) (τ : Fin r → pauliGroupSubgroup m)
    (hcl : Subgroup.closure (Set.range τ) = S)
    (hind : LinearIndependent (ZMod 2) (fun k ↦ pauliToVec (τ k))) :
    ∀ n : ℕ, n ≤ r → ∃ T : ReductionTriple m r n S, SatisfiesPi T := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨{
      qubit := Fin.elim0
      qubit_injective := fun i ↦ i.elim0
      axis := Fin.elim0
      gen := τ
      gen_closure := hcl
      gen_linearIndependent := hind
    }, fun i ↦ i.elim0⟩
  | succ n ih =>
    intro hnr
    have hn_lt : n < r := Nat.lt_of_succ_le hnr
    rcases ih (Nat.le_of_lt hn_lt) with ⟨T, hPi⟩
    rcases lemma_four_lagrange hS T hPi hn_lt with ⟨j, hj_not_mem, hj_ne_I⟩
    let ρ : XZAxis := if pauliWordOf (T.gen ⟨n, hn_lt⟩) j = .X then .Z else .X
    have hanti_left :
        symplecticProd (pauliToVec (singleAxisElem j ρ)) (pauliToVec (T.gen ⟨n, hn_lt⟩)) = 1 :=
      anticommute_choose_axis (T.gen ⟨n, hn_lt⟩) j hj_ne_I
    have hanti_right :
        symplecticProd (pauliToVec (T.gen ⟨n, hn_lt⟩))
          (pauliToVec (sigmaElem j ρ.toPauliLabel)) = 1 := by
      rw [symplecticProd_comm]; exact hanti_left
    let gen' := generatorTransform T.gen ⟨n, hn_lt⟩ j ρ.toPauliLabel
    have hq_inj : Function.Injective (Fin.snoc T.qubit j) := by
      intro a b
      refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b' ↦ ?_) b <;>
        intro hab
      · rfl
      · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact absurd ⟨b', hab.symm⟩ hj_not_mem
      · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact absurd ⟨a', hab⟩ hj_not_mem
      · simp only [Fin.snoc_castSucc] at hab
        exact congrArg Fin.castSucc (T.qubit_injective hab)
    let T' : ReductionTriple m r (n + 1) S :=
      { qubit := Fin.snoc T.qubit j
        qubit_injective := hq_inj
        axis := Fin.snoc T.axis ρ
        gen := gen'
        gen_closure := (generatorTransform_closure T.gen ⟨n, hn_lt⟩ j ρ.toPauliLabel).trans
          T.gen_closure
        gen_linearIndependent :=
          generatorTransform_linearIndependent T.gen_linearIndependent
            ⟨n, hn_lt⟩ j ρ.toPauliLabel }
    refine ⟨T', (satisfiesPi_iff_symplecticProd T').mpr ?_⟩
    have hPi' := (satisfiesPi_iff_symplecticProd T).mp hPi
    intro i k
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · simp only [T', Fin.snoc_last, Fin.val_last]
      by_cases hkn : k = ⟨n, hn_lt⟩
      · subst hkn
        simp only [↓reduceIte]
        rw [symplecticProd_comm]
        exact generatorTransform_anticommute_self T.gen hanti_right
      · have hne : n ≠ (k : ℕ) := fun h ↦ hkn (Fin.ext h.symm)
        simp only [hne, ↓reduceIte]
        rw [symplecticProd_comm]
        exact generatorTransform_commute_ne T.gen hkn hanti_right
    · simp only [T', Fin.snoc_castSucc, Fin.val_castSucc]
      have hcomm_n :
          symplecticProd (pauliToVec (T.gen ⟨n, hn_lt⟩))
            (pauliToVec (singleAxisElem (T.qubit i') (T.axis i'))) = 0 := by
        rw [symplecticProd_comm]
        have h := hPi' i' ⟨n, hn_lt⟩
        have hne : (i' : ℕ) ≠ n := Nat.ne_of_lt i'.isLt
        simpa [hne] using h
      rw [symplecticProd_comm,
        generatorTransform_preserves_symplecticProd T.gen hcomm_n k,
        symplecticProd_comm]
      exact hPi' i' k

end Papers.arxiv_2102_01781
