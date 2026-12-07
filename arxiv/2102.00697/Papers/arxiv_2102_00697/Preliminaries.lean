module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran and Aslan Tchamkerten,
   "Zero-Error Sum Modulo Two with a Common Observation", arXiv:2102.00697 (v2),
   https://arxiv.org/abs/2102.00697. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2102_00697.EntropyCalculus

/-!
# Preliminaries, Zero-Error Sum Modulo Two Coding Schemes, Lemma 1, and Cut-Set Bound

Formalizes Section II (``), Lemma 1
(``), ``, and the cut-set bound
(``) of Milad Sefidgaran and Aslan Tchamkerten,
*"Zero-Error Sum Modulo Two with a Common Observation"* (`arXiv:2102.00697v2`):

- **Markov sources $X - Z - Y$ and block realizations (`MarkovSources`)**:
  `sourceX`, `sourceZ`, `sourceY`, `sourceXor`, `blockSourcePMF` ($\mu^{\otimes n}$),
  `blockX`, `blockZ`, `blockY`, `vecXor`, `blockXor`, `IsMarkovChainSource`, `mkMarkovSource`,
  and product additivity of joint and conditional entropies across $n$ i.i.d. realizations.
- **Distributed zero-error variable-length coding schemes (`CodingSchemes`)**:
  `XorCodingScheme`, `IsZeroErrorXorScheme`, `expectedSchemeLength`,
  `add_entropyRVBits_msg_le_expectedSchemeLength`, `IsAchievableXorSumRate`, and non-vacuity
  witnesses `exists_isZeroErrorXorScheme` and `isAchievableXorSumRate_two`.
- **Lemma 1, common IT bounds, and Cut-Set lower bound (`Lemma1AndCutSet`)**:
  `condEntropy_messages_given_blockZ_eq` (``),
  `entropyRVBits_msgPair_blockZ_eq`, `common_it_bounds` (``),
  `entropyRVBits_blockXor_le_msgPair`, `cutSet_lower_bound_block`, and `cutSet_lower_bound`
  (``).

## Main declarations

- `Papers.arxiv_2102_00697.sourceX`
- `Papers.arxiv_2102_00697.sourceZ`
- `Papers.arxiv_2102_00697.sourceY`
- `Papers.arxiv_2102_00697.sourceXor`
- `Papers.arxiv_2102_00697.blockSourcePMF`
- `Papers.arxiv_2102_00697.blockX`
- `Papers.arxiv_2102_00697.blockZ`
- `Papers.arxiv_2102_00697.blockY`
- `Papers.arxiv_2102_00697.vecXor`
- `Papers.arxiv_2102_00697.blockXor`
- `Papers.arxiv_2102_00697.IsMarkovChainSource`
- `Papers.arxiv_2102_00697.mkMarkovSource`
- `Papers.arxiv_2102_00697.XorCodingScheme`
- `Papers.arxiv_2102_00697.IsZeroErrorXorScheme`
- `Papers.arxiv_2102_00697.expectedSchemeLength`
- `Papers.arxiv_2102_00697.IsAchievableXorSumRate`
- `Papers.arxiv_2102_00697.exists_isZeroErrorXorScheme`
- `Papers.arxiv_2102_00697.isAchievableXorSumRate_two`
- `Papers.arxiv_2102_00697.condEntropy_messages_given_blockZ_eq`
- `Papers.arxiv_2102_00697.common_it_bounds`
- `Papers.arxiv_2102_00697.cutSet_lower_bound_block`
- `Papers.arxiv_2102_00697.cutSet_lower_bound`

## Source correspondence

- `` (lines 76–95): `IsMarkovChainSource`, `XorCodingScheme`,
  `IsZeroErrorXorScheme`, `expectedSchemeLength`, `IsAchievableXorSumRate`
- `` (line 95): `cutSet_lower_bound_block`, `cutSet_lower_bound`
- `` (lines 134–143): `common_it_bounds`
- `` (Lemma 1, lines 146–150, 240–245):
  `condEntropy_messages_given_blockZ_eq`

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_00697

open scoped BigOperators ENNReal NNReal
open InformationTheory

/-! ### Binary Markov source triples $X - Z - Y$ and block realizations -/

section MarkovSources

variable {Z : Type*}

/-- Coordinate projection $X : \mathrm{Bool} \times Z \times \mathrm{Bool} \to \mathrm{Bool}$. -/
@[expose] def sourceX (ω : Bool × Z × Bool) : Bool := ω.1

/-- Coordinate projection $Z : \mathrm{Bool} \times Z \times \mathrm{Bool} \to Z$. -/
@[expose] def sourceZ (ω : Bool × Z × Bool) : Z := ω.2.1

/-- Coordinate projection $Y : \mathrm{Bool} \times Z \times \mathrm{Bool} \to \mathrm{Bool}$. -/
@[expose] def sourceY (ω : Bool × Z × Bool) : Bool := ω.2.2

/-- Single-letter modulo-two sum $X \oplus Y : \mathrm{Bool} \times Z \times \mathrm{Bool} \to
\mathrm{Bool}$ (represented by Boolean XOR `bne`). -/
@[expose] def sourceXor (ω : Bool × Z × Bool) : Bool := bne ω.1 ω.2.2

@[simp, grind =] lemma sourceX_apply (ω : Bool × Z × Bool) : sourceX ω = ω.1 := rfl
@[simp, grind =] lemma sourceZ_apply (ω : Bool × Z × Bool) : sourceZ ω = ω.2.1 := rfl
@[simp, grind =] lemma sourceY_apply (ω : Bool × Z × Bool) : sourceY ω = ω.2.2 := rfl
@[simp, grind =] lemma sourceXor_apply (ω : Bool × Z × Bool) : sourceXor ω = bne ω.1 ω.2.2 := rfl

/-- Blocklength-$n$ i.i.d. product distribution $\mu^{\otimes n}$ on
$\mathrm{Fin}\,n \to (\mathrm{Bool} \times Z \times \mathrm{Bool})$. -/
def blockSourcePMF (μ : PMF (Bool × Z × Bool)) (n : ℕ) :
    PMF (Fin n → (Bool × Z × Bool)) :=
  PMF.pi (fun _ : Fin n ↦ μ)

@[simp, grind =] lemma blockSourcePMF_apply (μ : PMF (Bool × Z × Bool)) (n : ℕ)
    (ω : Fin n → (Bool × Z × Bool)) :
    blockSourcePMF μ n ω = ∏ i : Fin n, μ (ω i) := by rfl

@[simp] lemma support_blockSourcePMF (μ : PMF (Bool × Z × Bool)) (n : ℕ) :
    (blockSourcePMF μ n).support = Set.pi Set.univ fun _ : Fin n ↦ μ.support := by
  dsimp [blockSourcePMF]; rw [PMF.support_pi]

/-- Block observation $\mathbf{X} : (\mathrm{Fin}\,n \to \mathrm{Bool} \times Z \times
\mathrm{Bool}) \to (\mathrm{Fin}\,n \to \mathrm{Bool})$. -/
@[expose] def blockX {n : ℕ} (ω : Fin n → (Bool × Z × Bool)) : Fin n → Bool :=
  fun i ↦ (ω i).1

/-- Block common observation $\mathbf{Z} : (\mathrm{Fin}\,n \to \mathrm{Bool} \times Z \times
\mathrm{Bool}) \to (\mathrm{Fin}\,n \to Z)$. -/
@[expose] def blockZ {n : ℕ} (ω : Fin n → (Bool × Z × Bool)) : Fin n → Z :=
  fun i ↦ (ω i).2.1

/-- Block observation $\mathbf{Y} : (\mathrm{Fin}\,n \to \mathrm{Bool} \times Z \times
\mathrm{Bool}) \to (\mathrm{Fin}\,n \to \mathrm{Bool})$. -/
@[expose] def blockY {n : ℕ} (ω : Fin n → (Bool × Z × Bool)) : Fin n → Bool :=
  fun i ↦ (ω i).2.2

/-- Component-wise modulo-two sum $\mathbf{x} \oplus \mathbf{y}$ of binary vectors of length $n$. -/
@[expose] def vecXor {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ bne (x i) (y i)

/-- Block target function $\mathbf{X} \oplus \mathbf{Y}$. -/
@[expose] def blockXor {n : ℕ} (ω : Fin n → (Bool × Z × Bool)) : Fin n → Bool :=
  vecXor (blockX ω) (blockY ω)

lemma blockXor_def {n : ℕ} (ω : Fin n → (Bool × Z × Bool)) :
    blockXor ω = vecXor (blockX ω) (blockY ω) := rfl

@[simp, grind =] lemma blockX_apply {n : ℕ} (ω : Fin n → (Bool × Z × Bool)) (i : Fin n) :
    blockX ω i = (ω i).1 := rfl
@[simp, grind =] lemma blockZ_apply {n : ℕ} (ω : Fin n → (Bool × Z × Bool)) (i : Fin n) :
    blockZ ω i = (ω i).2.1 := rfl
@[simp, grind =] lemma blockY_apply {n : ℕ} (ω : Fin n → (Bool × Z × Bool)) (i : Fin n) :
    blockY ω i = (ω i).2.2 := rfl
@[simp, grind =] lemma vecXor_apply {n : ℕ} (x y : Fin n → Bool) (i : Fin n) :
    vecXor x y i = bne (x i) (y i) := rfl
@[simp, grind =] lemma blockXor_apply {n : ℕ} (ω : Fin n → (Bool × Z × Bool)) (i : Fin n) :
    blockXor ω i = bne (ω i).1 (ω i).2.2 := rfl

@[simp] lemma vecXor_self {n : ℕ} (x : Fin n → Bool) :
    vecXor x x = fun _ ↦ false := by
  ext i; simp [vecXor]

lemma vecXor_comm {n : ℕ} (x y : Fin n → Bool) :
    vecXor x y = vecXor y x := by
  ext i; simp only [vecXor]; cases x i <;> cases y i <;> rfl

lemma vecXor_assoc {n : ℕ} (x y z : Fin n → Bool) :
    vecXor (vecXor x y) z = vecXor x (vecXor y z) := by
  ext i; simp only [vecXor]; cases x i <;> cases y i <;> cases z i <;> rfl

@[simp] lemma vecXor_cancel_right {n : ℕ} (x y : Fin n → Bool) :
    vecXor (vecXor x y) y = x := by
  ext i; simp only [vecXor]; cases x i <;> cases y i <;> rfl

@[simp] lemma vecXor_cancel_left {n : ℕ} (x y : Fin n → Bool) :
    vecXor x (vecXor x y) = y := by
  ext i; simp only [vecXor]; cases x i <;> cases y i <;> rfl

lemma vecXor_eq_iff {n : ℕ} {x y z : Fin n → Bool} :
    vecXor x y = z ↔ x = vecXor z y :=
  ⟨fun h ↦ by rw [← h, vecXor_cancel_right], fun h ↦ by rw [h, vecXor_cancel_right]⟩

lemma vecXor_left_inj {n : ℕ} {x₁ x₂ y : Fin n → Bool} :
    vecXor x₁ y = vecXor x₂ y ↔ x₁ = x₂ :=
  ⟨fun h ↦ by
    have h' := congrArg (fun w ↦ vecXor w y) h
    rwa [vecXor_cancel_right, vecXor_cancel_right] at h',
   fun h ↦ h ▸ rfl⟩

lemma vecXor_right_inj {n : ℕ} {x y₁ y₂ : Fin n → Bool} :
    vecXor x y₁ = vecXor x y₂ ↔ y₁ = y₂ :=
  ⟨fun h ↦ by
    have h' := congrArg (fun w ↦ vecXor x w) h
    rwa [vecXor_cancel_left, vecXor_cancel_left] at h',
   fun h ↦ h ▸ rfl⟩

private lemma map_sourceXY_sourceZ_apply {Z : Type*} (μ : PMF (Bool × Z × Bool))
    (x y : Bool) (z : Z) :
    μ.map (fun ω ↦ (sourceX ω, sourceY ω, sourceZ ω)) (x, y, z) = μ (x, z, y) := by
  let e : (Bool × Z × Bool) ≃ (Bool × Bool × Z) :=
    { toFun := fun ⟨x', z', y'⟩ ↦ (x', y', z')
      invFun := fun ⟨x', y', z'⟩ ↦ (x', z', y')
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  change (μ.map e) (x, y, z) = μ (e.symm (x, y, z))
  rw [PMF.map_apply, tsum_eq_single (e.symm (x, y, z))]
  · simp
  · intro w hne
    have hne' : (x, y, z) ≠ e w := fun h ↦ by
      apply hne
      calc
        w = e.symm (e w) := (e.symm_apply_apply w).symm
        _ = e.symm (x, y, z) := congrArg e.symm h.symm
    simp [hne']

section WithFintypeZ

variable [Fintype Z]

/-- A joint distribution $\mu : \mathrm{PMF}\,(\mathrm{Bool} \times Z \times \mathrm{Bool})$
satisfies the Markov chain $X - Z - Y$ if $I_2(X; Y \mid Z) = 0$. -/
def IsMarkovChainSource (μ : PMF (Bool × Z × Bool)) : Prop :=
  condMutualInfoRVBits μ sourceX sourceY sourceZ = 0

/-- Definitional unfolding of `IsMarkovChainSource`. -/
lemma isMarkovChainSource_def (μ : PMF (Bool × Z × Bool)) :
    IsMarkovChainSource μ = (condMutualInfoRVBits μ sourceX sourceY sourceZ = 0) := by rfl

/-- Equivalence characterization of `IsMarkovChainSource`. -/
@[simp, grind =] lemma isMarkovChainSource_iff (μ : PMF (Bool × Z × Bool)) :
    IsMarkovChainSource μ ↔ condMutualInfoRVBits μ sourceX sourceY sourceZ = 0 := Iff.rfl

/-- Under `IsMarkovChainSource μ`, $H_2(X, Y \mid Z) = H_2(X \mid Z) + H_2(Y \mid Z)$. -/
theorem IsMarkovChainSource.condEntropy_prod_eq_add {μ : PMF (Bool × Z × Bool)}
    (hμ : IsMarkovChainSource μ) :
    condEntropyRVBits μ (fun ω ↦ (sourceX ω, sourceY ω)) sourceZ =
      condEntropyRVBits μ sourceX sourceZ + condEntropyRVBits μ sourceY sourceZ := by
  have h := hμ
  rw [isMarkovChainSource_iff, condMutualInfoRVBits_def, sub_eq_zero] at h
  exact h.symm

/-- Under `IsMarkovChainSource μ`,
$H_2(X, Z, Y) = H_2(X \mid Z) + H_2(Y \mid Z) + H_2(Z)$. -/
theorem IsMarkovChainSource.entropy_triple_eq {μ : PMF (Bool × Z × Bool)}
    (hμ : IsMarkovChainSource μ) :
    pmfEntropyBase 2 μ =
      condEntropyRVBits μ sourceX sourceZ + condEntropyRVBits μ sourceY sourceZ +
        entropyRVBits μ sourceZ := by
  have hid : pmfEntropyBase 2 μ = entropyRVBits μ id := by
    rw [entropyRVBits_eq_pmfEntropyBase_two, PMF.map_id]
  let e : (Bool × Z × Bool) ≃ ((Bool × Bool) × Z) :=
    { toFun := fun ⟨x, z, y⟩ ↦ ((x, y), z)
      invFun := fun ⟨⟨x, y⟩, z⟩ ↦ (x, z, y)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have heq : entropyRVBits μ id =
      entropyRVBits μ (fun ω ↦ ((sourceX ω, sourceY ω), sourceZ ω)) :=
    (entropyRVBits_comp_of_injective μ id e.injective).symm
  rw [hid, heq, entropyRVBits_prod_eq_right, hμ.condEntropy_prod_eq_add]
  ring

/-- Pointwise conditional-independence product equation for `IsMarkovChainSource μ`:
$\mu(x, z, y) \cdot \mu_Z(z) = \mu_{X,Z}(x, z) \cdot \mu_{Y,Z}(y, z)$. -/
theorem IsMarkovChainSource.mul_marginal_eq {μ : PMF (Bool × Z × Bool)}
    (hμ : IsMarkovChainSource μ) (x : Bool) (z : Z) (y : Bool) :
    (μ (x, z, y)).toReal * (μ.map sourceZ z).toReal =
      (μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (x, z)).toReal *
        (μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (y, z)).toReal := by
  have h := (condMutualInfoRVBits_eq_zero_iff μ sourceX sourceY sourceZ).1 hμ x y z
  rw [map_sourceXY_sourceZ_apply] at h
  have h' := congrArg ENNReal.toReal h
  simpa only [ENNReal.toReal_mul] using h'

/-- **Support rectangle property of a Markov chain source**: if
$(x_1, z, y_1) \in \mathrm{supp}(\mu)$ and $(x_2, z, y_2) \in \mathrm{supp}(\mu)$, then
$(x_1, z, y_2) \in \mathrm{supp}(\mu)$. -/
theorem IsMarkovChainSource.mem_support_mix {μ : PMF (Bool × Z × Bool)}
    (hμ : IsMarkovChainSource μ) {x₁ x₂ y₁ y₂ : Bool} {z : Z}
    (h₁ : (x₁, z, y₁) ∈ μ.support) (h₂ : (x₂, z, y₂) ∈ μ.support) :
    (x₁, z, y₂) ∈ μ.support := by
  have hXZ_pos : 0 < (μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (x₁, z)).toReal := by
    have hmem : (x₁, z) ∈ (μ.map fun ω ↦ (sourceX ω, sourceZ ω)).support :=
      (PMF.mem_support_map_iff _ μ _).2 ⟨(x₁, z, y₁), h₁, rfl⟩
    exact ENNReal.toReal_pos (((μ.map _).mem_support_iff _).1 hmem) ((μ.map _).apply_ne_top _)
  have hYZ_pos : 0 < (μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (y₂, z)).toReal := by
    have hmem : (y₂, z) ∈ (μ.map fun ω ↦ (sourceY ω, sourceZ ω)).support :=
      (PMF.mem_support_map_iff _ μ _).2 ⟨(x₂, z, y₂), h₂, rfl⟩
    exact ENNReal.toReal_pos (((μ.map _).mem_support_iff _).1 hmem) ((μ.map _).apply_ne_top _)
  have hprod := hμ.mul_marginal_eq x₁ z y₂
  have hpos : 0 < (μ (x₁, z, y₂)).toReal * (μ.map sourceZ z).toReal := by
    rw [hprod]; exact mul_pos hXZ_pos hYZ_pos
  have hne : μ (x₁, z, y₂) ≠ 0 := fun h0 ↦ by simp [h0] at hpos
  exact (μ.mem_support_iff _).2 hne

/-- Construct a Markov source $P_{X,Z,Y}(x, z, y) = P_Z(z) P_{X \mid Z}(x \mid z)
P_{Y \mid Z}(y \mid z)$ from a marginal distribution `pZ : PMF Z` and conditional kernels
`pX pY : Z → PMF Bool`. -/
def mkMarkovSource (pZ : PMF Z) (pX pY : Z → PMF Bool) : PMF (Bool × Z × Bool) :=
  PMF.ofFintype (fun ⟨x, z, y⟩ ↦ pZ z * pX z x * pY z y) (by
    have hY : ∀ z : Z, ∑ y : Bool, pY z y = 1 :=
      fun z ↦ (tsum_fintype _).symm.trans (pY z).tsum_coe
    have hX : ∀ z : Z, ∑ x : Bool, pX z x = 1 :=
      fun z ↦ (tsum_fintype _).symm.trans (pX z).tsum_coe
    have hZ : ∑ z : Z, pZ z = 1 :=
      (tsum_fintype _).symm.trans pZ.tsum_coe
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x : Bool, ∑ zy : Z × Bool, pZ zy.1 * pX zy.1 x * pY zy.1 zy.2 =
        ∑ z : Z, pZ z * pX z x := fun x ↦ by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      change ∑ y : Bool, (pZ z * pX z x) * pY z y = pZ z * pX z x
      rw [← Finset.mul_sum, hY z, mul_one]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ z : Z, ∑ x : Bool, pZ z * pX z x = pZ z := fun z ↦ by
      rw [← Finset.mul_sum, hX z, mul_one]
    simp_rw [h2, hZ])

@[simp, grind =] lemma mkMarkovSource_apply (pZ : PMF Z) (pX pY : Z → PMF Bool)
    (x : Bool) (z : Z) (y : Bool) :
    mkMarkovSource pZ pX pY (x, z, y) = pZ z * pX z x * pY z y := by rfl

@[simp] lemma mkMarkovSource_map_sourceZ (pZ : PMF Z) (pX pY : Z → PMF Bool) :
    (mkMarkovSource pZ pX pY).map sourceZ = pZ := by
  classical
  have hY : ∀ z : Z, ∑ y : Bool, pY z y = 1 :=
    fun z ↦ (tsum_fintype _).symm.trans (pY z).tsum_coe
  have hX : ∀ z : Z, ∑ x : Bool, pX z x = 1 :=
    fun z ↦ (tsum_fintype _).symm.trans (pX z).tsum_coe
  ext z
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  have h1 : ∀ x : Bool, ∑ zy : Z × Bool,
      (if z = sourceZ (x, zy) then mkMarkovSource pZ pX pY (x, zy) else 0) =
        pZ z * pX z x := fun x ↦ by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single z]
    · simp only [sourceZ, ↓reduceIte, mkMarkovSource_apply, ← Finset.mul_sum, hY z, mul_one]
    · intro z' _ hz'
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      simp [sourceZ, hz'.symm]
    · intro hz; exact False.elim (hz (Finset.mem_univ z))
  simp_rw [h1, ← Finset.mul_sum, hX z, mul_one]

lemma mkMarkovSource_map_sourceX_sourceZ (pZ : PMF Z) (pX pY : Z → PMF Bool)
    (x : Bool) (z : Z) :
    (mkMarkovSource pZ pX pY).map (fun ω ↦ (sourceX ω, sourceZ ω)) (x, z) =
      pZ z * pX z x := by
  classical
  have hY : ∀ z : Z, ∑ y : Bool, pY z y = 1 :=
    fun z ↦ (tsum_fintype _).symm.trans (pY z).tsum_coe
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single z]
    · simp only [sourceX, sourceZ, ↓reduceIte, mkMarkovSource_apply, ← Finset.mul_sum, hY z,
        mul_one]
    · intro z' _ hz'
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      simp [sourceX, sourceZ, hz'.symm]
    · intro hz; exact False.elim (hz (Finset.mem_univ z))
  · intro x' _ hx'
    refine Finset.sum_eq_zero fun zy _ ↦ ?_
    simp [sourceX, sourceZ, hx'.symm]
  · intro hx; exact False.elim (hx (Finset.mem_univ x))

lemma mkMarkovSource_map_sourceY_sourceZ (pZ : PMF Z) (pX pY : Z → PMF Bool)
    (y : Bool) (z : Z) :
    (mkMarkovSource pZ pX pY).map (fun ω ↦ (sourceY ω, sourceZ ω)) (y, z) =
      pZ z * pY z y := by
  classical
  have hX : ∀ z : Z, ∑ x : Bool, pX z x = 1 :=
    fun z ↦ (tsum_fintype _).symm.trans (pX z).tsum_coe
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  have h1 : ∀ x : Bool, ∑ zy : Z × Bool,
      (if (y, z) = (sourceY (x, zy), sourceZ (x, zy)) then
        mkMarkovSource pZ pX pY (x, zy) else 0) =
        pX z x * (pZ z * pY z y) := fun x ↦ by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single z]
    · rw [Finset.sum_eq_single y]
      · simp only [sourceY, sourceZ, ↓reduceIte, mkMarkovSource_apply]; ring
      · intro y' _ hy'
        simp [sourceY, sourceZ, hy'.symm]
      · intro hy; exact False.elim (hy (Finset.mem_univ y))
    · intro z' _ hz'
      refine Finset.sum_eq_zero fun y' _ ↦ ?_
      simp [sourceY, sourceZ, hz'.symm]
    · intro hz; exact False.elim (hz (Finset.mem_univ z))
  trans ∑ x : Bool, pX z x * (pZ z * pY z y)
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    convert h1 x
  · rw [← Finset.sum_mul, hX z, one_mul]

/-- Every source constructed by `mkMarkovSource pZ pX pY` satisfies `IsMarkovChainSource`. -/
theorem isMarkovChainSource_mkMarkovSource (pZ : PMF Z) (pX pY : Z → PMF Bool) :
    IsMarkovChainSource (mkMarkovSource pZ pX pY) := by
  rw [isMarkovChainSource_iff, condMutualInfoRVBits_eq_zero_iff]
  intro x y z
  rw [map_sourceXY_sourceZ_apply, mkMarkovSource_apply, mkMarkovSource_map_sourceZ,
    mkMarkovSource_map_sourceX_sourceZ, mkMarkovSource_map_sourceY_sourceZ]
  ring

end WithFintypeZ

/-- Pushing an $n$-fold product `(PMF.pi fun _ : Fin n ↦ μ)` forward coordinatewise by `f`
yields `PMF.pi (fun _ : Fin n ↦ μ.map f)`. -/
theorem blockSourcePMF_map_pi {α : Type*} (μ : PMF (Bool × Z × Bool)) (n : ℕ)
    (f : (Bool × Z × Bool) → α) :
    (blockSourcePMF μ n).map (fun ω (i : Fin n) ↦ f (ω i)) =
      PMF.pi (fun _ : Fin n ↦ μ.map f) := by
  classical
  induction n with
  | zero =>
    ext u; rw [Unique.eq_default u]
    have h1 := ((blockSourcePMF μ 0).map (fun ω (i : Fin 0) ↦ f (ω i))).tsum_coe
    have h2 := (PMF.pi (fun _ : Fin 0 ↦ μ.map f)).tsum_coe
    rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton] at h1 h2
    exact h1.trans h2.symm
  | succ m ih =>
    ext u
    let eΩ : (Bool × Z × Bool) × (Fin m → (Bool × Z × Bool)) ≃
        (Fin (m + 1) → (Bool × Z × Bool)) :=
      Fin.consEquiv (fun _ : Fin (m + 1) ↦ Bool × Z × Bool)
    have he0 : ∀ (ω₀ : Bool × Z × Bool) (ω_tl : Fin m → (Bool × Z × Bool)),
        eΩ (ω₀, ω_tl) 0 = ω₀ := fun _ _ ↦ rfl
    have he_succ : ∀ (ω₀ : Bool × Z × Bool) (ω_tl : Fin m → (Bool × Z × Bool))
        (j : Fin m), eΩ (ω₀, ω_tl) j.succ = ω_tl j := fun _ _ _ ↦ rfl
    rw [PMF.map_apply, ← eΩ.tsum_eq, _root_.tsum_prod']
    have hsplit : ∀ (ω₀ : Bool × Z × Bool) (ω_tl : Fin m → (Bool × Z × Bool)),
        (if u = (fun i : Fin (m + 1) ↦ f (eΩ (ω₀, ω_tl) i)) then
          blockSourcePMF μ (m + 1) (eΩ (ω₀, ω_tl)) else 0) =
        (if u 0 = f ω₀ then μ ω₀ else 0) *
          (if (fun j : Fin m ↦ u j.succ) = (fun j : Fin m ↦ f (ω_tl j)) then
            blockSourcePMF μ m ω_tl else 0) := fun ω₀ ω_tl ↦ by
      have hcond : (u = (fun i : Fin (m + 1) ↦ f (eΩ (ω₀, ω_tl) i))) ↔
          (u 0 = f ω₀ ∧ (fun j : Fin m ↦ u j.succ) = (fun j : Fin m ↦ f (ω_tl j))) := by
        rw [funext_iff, Fin.forall_fin_succ, funext_iff]
        simp_rw [he0, he_succ]
      have hprod : blockSourcePMF μ (m + 1) (eΩ (ω₀, ω_tl)) =
          μ ω₀ * blockSourcePMF μ m ω_tl := by
        rw [blockSourcePMF_apply, blockSourcePMF_apply, Fin.prod_univ_succ]
        rfl
      by_cases h0 : u 0 = f ω₀ <;>
        by_cases htl : (fun j : Fin m ↦ u j.succ) = (fun j : Fin m ↦ f (ω_tl j)) <;>
        simp [hcond, h0, htl, hprod]
    trans ∑' ω₀ : Bool × Z × Bool, (if u 0 = f ω₀ then μ ω₀ else 0) *
        ∑' ω_tl : Fin m → (Bool × Z × Bool),
          (if (fun j : Fin m ↦ u j.succ) = (fun j : Fin m ↦ f (ω_tl j)) then
            blockSourcePMF μ m ω_tl else 0)
    · refine tsum_congr fun ω₀ ↦ ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun ω_tl ↦ ?_
      convert hsplit ω₀ ω_tl
    · have htl_sum : (∑' ω_tl : Fin m → (Bool × Z × Bool),
          if (fun j : Fin m ↦ u j.succ) = (fun j : Fin m ↦ f (ω_tl j)) then
            blockSourcePMF μ m ω_tl else 0) =
          (PMF.pi (fun _ : Fin m ↦ μ.map f)) (fun j : Fin m ↦ u j.succ) := by
        rw [← ih, PMF.map_apply]
        refine tsum_congr fun ω_tl ↦ by congr 1
      rw [tsum_congr fun ω₀ ↦ by rw [htl_sum], ENNReal.tsum_mul_right]
      have h0_sum : (∑' ω₀ : Bool × Z × Bool, if u 0 = f ω₀ then μ ω₀ else 0) =
          (μ.map f) (u 0) := by
        rw [PMF.map_apply]
      rw [h0_sum, PMF.pi_apply, PMF.pi_apply, Fin.prod_univ_succ]

/-- Coordinatewise projection of `blockSourcePMF μ n` has entropy $n \cdot H_2(f_\# \mu)$. -/
theorem entropyRVBits_block_pi {α : Type*} [Fintype α] (μ : PMF (Bool × Z × Bool)) (n : ℕ)
    (f : (Bool × Z × Bool) → α) :
    entropyRVBits (blockSourcePMF μ n) (fun ω (i : Fin n) ↦ f (ω i)) =
      (n : ℝ) * entropyRVBits μ f := by
  rw [entropyRVBits_eq_pmfEntropyBase_two, blockSourcePMF_map_pi,
    entropyRVBits_eq_pmfEntropyBase_two]
  exact pmfEntropyBase_pi_const 2 n (μ.map f)

/-- Coordinatewise conditional entropy of `blockSourcePMF μ n` equals
$n \cdot H_2(f \mid g)$. -/
theorem condEntropyRVBits_block_pi {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF (Bool × Z × Bool)) (n : ℕ)
    (f : (Bool × Z × Bool) → α) (g : (Bool × Z × Bool) → β) :
    condEntropyRVBits (blockSourcePMF μ n)
      (fun ω (i : Fin n) ↦ f (ω i)) (fun ω (i : Fin n) ↦ g (ω i)) =
      (n : ℝ) * condEntropyRVBits μ f g := by
  let e : ((Fin n → α) × (Fin n → β)) ≃ (Fin n → α × β) :=
    { toFun := fun ⟨u, v⟩ i ↦ (u i, v i)
      invFun := fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hjoint : entropyRVBits (blockSourcePMF μ n)
      (fun ω ↦ (fun i : Fin n ↦ f (ω i), fun i : Fin n ↦ g (ω i))) =
      (n : ℝ) * entropyRVBits μ (fun ω ↦ (f ω, g ω)) := by
    rw [← entropyRVBits_comp_of_injective (blockSourcePMF μ n) _ e.injective]
    exact entropyRVBits_block_pi μ n (fun ω ↦ (f ω, g ω))
  rw [condEntropyRVBits_eq_sub, hjoint, entropyRVBits_block_pi, condEntropyRVBits_eq_sub]
  ring

theorem entropyRVBits_block_id [Fintype Z] (μ : PMF (Bool × Z × Bool)) (n : ℕ) :
    entropyRVBits (blockSourcePMF μ n) id = (n : ℝ) * pmfEntropyBase 2 μ := by
  change entropyRVBits (blockSourcePMF μ n) (fun ω (i : Fin n) ↦ id (ω i)) = _
  rw [entropyRVBits_block_pi μ n id, entropyRVBits_eq_pmfEntropyBase_two, PMF.map_id]

theorem entropyRVBits_blockZ [Fintype Z] (μ : PMF (Bool × Z × Bool)) (n : ℕ) :
    entropyRVBits (blockSourcePMF μ n) blockZ = (n : ℝ) * entropyRVBits μ sourceZ :=
  entropyRVBits_block_pi μ n sourceZ

theorem entropyRVBits_blockXor (μ : PMF (Bool × Z × Bool)) (n : ℕ) :
    entropyRVBits (blockSourcePMF μ n) blockXor = (n : ℝ) * entropyRVBits μ sourceXor :=
  entropyRVBits_block_pi μ n sourceXor

theorem condEntropyRVBits_blockX_blockZ [Fintype Z] (μ : PMF (Bool × Z × Bool))
    (n : ℕ) :
    condEntropyRVBits (blockSourcePMF μ n) blockX blockZ =
      (n : ℝ) * condEntropyRVBits μ sourceX sourceZ :=
  condEntropyRVBits_block_pi μ n sourceX sourceZ

theorem condEntropyRVBits_blockY_blockZ [Fintype Z] (μ : PMF (Bool × Z × Bool))
    (n : ℕ) :
    condEntropyRVBits (blockSourcePMF μ n) blockY blockZ =
      (n : ℝ) * condEntropyRVBits μ sourceY sourceZ :=
  condEntropyRVBits_block_pi μ n sourceY sourceZ

/-- Under `IsMarkovChainSource μ`,
$H_2(\mathbf{X}, \mathbf{Y} \mid \mathbf{Z}) = n H_2(X \mid Z) + n H_2(Y \mid Z)$. -/
theorem IsMarkovChainSource.condEntropy_blockXY_given_blockZ [Fintype Z]
    {μ : PMF (Bool × Z × Bool)} (hμ : IsMarkovChainSource μ) (n : ℕ) :
    condEntropyRVBits (blockSourcePMF μ n) (fun ω ↦ (blockX ω, blockY ω)) blockZ =
      (n : ℝ) * condEntropyRVBits μ sourceX sourceZ +
        (n : ℝ) * condEntropyRVBits μ sourceY sourceZ := by
  let e : ((Fin n → Bool) × (Fin n → Bool)) ≃ (Fin n → Bool × Bool) :=
    { toFun := fun ⟨u, v⟩ i ↦ (u i, v i)
      invFun := fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have heq : condEntropyRVBits (blockSourcePMF μ n) (fun ω ↦ (blockX ω, blockY ω)) blockZ =
      condEntropyRVBits (blockSourcePMF μ n)
        (fun ω (i : Fin n) ↦ (sourceX (ω i), sourceY (ω i)))
        (fun ω (i : Fin n) ↦ sourceZ (ω i)) := by
    simp only [condEntropyRVBits_eq_sub]
    have h1 := entropyRVBits_comp_of_injective (blockSourcePMF μ n)
      (fun ω ↦ ((blockX ω, blockY ω), blockZ ω))
      (e.prodCongr (Equiv.refl (Fin n → Z))).injective
    exact congrArg (· - entropyRVBits (blockSourcePMF μ n) blockZ) h1.symm
  rw [heq, condEntropyRVBits_block_pi μ n (fun ω ↦ (sourceX ω, sourceY ω)) sourceZ,
    hμ.condEntropy_prod_eq_add, mul_add]

end MarkovSources

/-! ### Distributed variable-length zero-error coding schemes -/

section CodingSchemes

/-- Distributed variable-length zero-error coding scheme of blocklength `n` for observations
$(\mathbf{X}, \mathbf{Z})$ and $(\mathbf{Y}, \mathbf{Z})$ with finite message sets
`Fin L₁`, `Fin L₂`, uniquely decodable binary codes `code1`, `code2`, and decoder `dec`. -/
@[ext] structure XorCodingScheme (Z : Type*) (n : ℕ) where
  /-- Cardinality $L_1 \ge 1$ of Transmitter 1's message alphabet $\{1, \dots, L_1\}$. -/
  L₁ : ℕ
  /-- Positivity $0 < L_1$. -/
  hL₁ : 0 < L₁
  /-- Cardinality $L_2 \ge 1$ of Transmitter 2's message alphabet $\{1, \dots, L_2\}$. -/
  L₂ : ℕ
  /-- Positivity $0 < L_2$. -/
  hL₂ : 0 < L₂
  /-- Index assignment $m_1(\mathbf{x}, \mathbf{z})$ of Transmitter 1. -/
  msg₁ : (Fin n → Bool) → (Fin n → Z) → Fin L₁
  /-- Index assignment $m_2(\mathbf{y}, \mathbf{z})$ of Transmitter 2. -/
  msg₂ : (Fin n → Bool) → (Fin n → Z) → Fin L₂
  /-- Binary variable-length codebook $c_1 : \mathrm{Fin}\,L_1 \to \{0, 1\}^*$. -/
  code₁ : Fin L₁ → List Bool
  /-- Unique decodability of `code₁` on `Fin L₁`. -/
  hcode₁ : IsUniquelyDecodableCode code₁
  /-- Binary variable-length codebook $c_2 : \mathrm{Fin}\,L_2 \to \{0, 1\}^*$. -/
  code₂ : Fin L₂ → List Bool
  /-- Unique decodability of `code₂` on `Fin L₂`. -/
  hcode₂ : IsUniquelyDecodableCode code₂
  /-- Decoder $\mathcal{D}(m_1, m_2) \in \{0, 1\}^n$. -/
  dec : Fin L₁ → Fin L₂ → (Fin n → Bool)

/-- Message random variable $M_1(\omega) = m_1(\mathbf{X}(\omega), \mathbf{Z}(\omega))$. -/
@[expose] def XorCodingScheme.rv₁ {Z : Type*} {n : ℕ} (S : XorCodingScheme Z n)
    (ω : Fin n → (Bool × Z × Bool)) : Fin S.L₁ :=
  S.msg₁ (blockX ω) (blockZ ω)

/-- Message random variable $M_2(\omega) = m_2(\mathbf{Y}(\omega), \mathbf{Z}(\omega))$. -/
@[expose] def XorCodingScheme.rv₂ {Z : Type*} {n : ℕ} (S : XorCodingScheme Z n)
    (ω : Fin n → (Bool × Z × Bool)) : Fin S.L₂ :=
  S.msg₂ (blockY ω) (blockZ ω)

/-- Joint message random variable $(M_1, M_2)$. -/
@[expose] def XorCodingScheme.rvPair {Z : Type*} {n : ℕ} (S : XorCodingScheme Z n)
    (ω : Fin n → (Bool × Z × Bool)) : Fin S.L₁ × Fin S.L₂ :=
  (S.rv₁ ω, S.rv₂ ω)

@[simp, grind =] lemma XorCodingScheme.rv₁_apply {Z : Type*} {n : ℕ} (S : XorCodingScheme Z n)
    (ω : Fin n → (Bool × Z × Bool)) :
    S.rv₁ ω = S.msg₁ (blockX ω) (blockZ ω) := rfl

@[simp, grind =] lemma XorCodingScheme.rv₂_apply {Z : Type*} {n : ℕ} (S : XorCodingScheme Z n)
    (ω : Fin n → (Bool × Z × Bool)) :
    S.rv₂ ω = S.msg₂ (blockY ω) (blockZ ω) := rfl

@[simp, grind =] lemma XorCodingScheme.rvPair_apply {Z : Type*} {n : ℕ} (S : XorCodingScheme Z n)
    (ω : Fin n → (Bool × Z × Bool)) :
    S.rvPair ω = (S.rv₁ ω, S.rv₂ ω) := rfl

/-- Zero-error condition $P(\mathcal{D}(M_1, M_2) \ne \mathbf{X} \oplus \mathbf{Y}) = 0$,
equivalently $\mathcal{D}(M_1(\omega), M_2(\omega)) = \mathbf{X}(\omega) \oplus \mathbf{Y}(\omega)$
for all $\omega \in \mathrm{supp}(\mu^{\otimes n})$. -/
def IsZeroErrorXorScheme {Z : Type*} {n : ℕ} (μ : PMF (Bool × Z × Bool))
    (S : XorCodingScheme Z n) : Prop :=
  ∀ ω ∈ (blockSourcePMF μ n).support, S.dec (S.rv₁ ω) (S.rv₂ ω) = blockXor ω

/-- Definitional unfolding of `IsZeroErrorXorScheme`. -/
lemma isZeroErrorXorScheme_def {Z : Type*} {n : ℕ} (μ : PMF (Bool × Z × Bool))
    (S : XorCodingScheme Z n) :
    IsZeroErrorXorScheme μ S =
      (∀ ω ∈ (blockSourcePMF μ n).support, S.dec (S.rv₁ ω) (S.rv₂ ω) = blockXor ω) := by rfl

@[simp, grind =] lemma isZeroErrorXorScheme_iff {Z : Type*} {n : ℕ} (μ : PMF (Bool × Z × Bool))
    (S : XorCodingScheme Z n) :
    IsZeroErrorXorScheme μ S ↔
      ∀ ω ∈ (blockSourcePMF μ n).support, S.dec (S.rv₁ ω) (S.rv₂ ω) = blockXor ω := Iff.rfl

/-- Total expected encoded bit length $\mathbb{E}[l(c_1(M_1)) + l(c_2(M_2))]$. -/
def expectedSchemeLength {Z : Type*} {n : ℕ} (μ : PMF (Bool × Z × Bool))
    (S : XorCodingScheme Z n) : ℝ :=
  expectedCodeLength ((blockSourcePMF μ n).map S.rv₁) (fun m ↦ (S.code₁ m).length) +
    expectedCodeLength ((blockSourcePMF μ n).map S.rv₂) (fun m ↦ (S.code₂ m).length)

/-- Definitional unfolding of `expectedSchemeLength`. -/
lemma expectedSchemeLength_def {Z : Type*} {n : ℕ} (μ : PMF (Bool × Z × Bool))
    (S : XorCodingScheme Z n) :
    expectedSchemeLength μ S =
      expectedCodeLength ((blockSourcePMF μ n).map S.rv₁) (fun m ↦ (S.code₁ m).length) +
        expectedCodeLength ((blockSourcePMF μ n).map S.rv₂) (fun m ↦ (S.code₂ m).length) := by rfl

/-- Unique decodability lower bound on expected codeword lengths:
$H_2(M_1) + H_2(M_2) \le \mathbb{E}[l(c_1(M_1)) + l(c_2(M_2))]$. -/
theorem add_entropyRVBits_msg_le_expectedSchemeLength {Z : Type*} {n : ℕ}
    (μ : PMF (Bool × Z × Bool)) (S : XorCodingScheme Z n) :
    entropyRVBits (blockSourcePMF μ n) S.rv₁ + entropyRVBits (blockSourcePMF μ n) S.rv₂ ≤
      expectedSchemeLength μ S := by
  rw [entropyRVBits_eq_pmfEntropyBase_two, entropyRVBits_eq_pmfEntropyBase_two,
    expectedSchemeLength_def]
  have h1 := S.hcode₁.pmfEntropyBase_le_expectedCodeLength
    (by simp [Fintype.card_bool]) ((blockSourcePMF μ n).map S.rv₁)
  have h2 := S.hcode₂.pmfEntropyBase_le_expectedCodeLength
    (by simp [Fintype.card_bool]) ((blockSourcePMF μ n).map S.rv₂)
  simp only [Fintype.card_bool] at h1 h2
  exact add_le_add h1 h2

/-- Achievability of sum-rate $R_{\mathrm{sum}} = R_1 + R_2$ for zero-error modulo-two sum
coding on source `μ` (``, lines 83–91). -/
def IsAchievableXorSumRate {Z : Type*} (μ : PMF (Bool × Z × Bool)) (Rsum : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∃ S : XorCodingScheme Z n,
    IsZeroErrorXorScheme μ S ∧ expectedSchemeLength μ S ≤ (n : ℝ) * (Rsum + ε)

/-- Definitional unfolding of `IsAchievableXorSumRate`. -/
lemma isAchievableXorSumRate_def {Z : Type*} (μ : PMF (Bool × Z × Bool)) (Rsum : ℝ) :
    IsAchievableXorSumRate μ Rsum =
      (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∃ S : XorCodingScheme Z n,
        IsZeroErrorXorScheme μ S ∧ expectedSchemeLength μ S ≤ (n : ℝ) * (Rsum + ε)) := by rfl

@[simp, grind =] lemma isAchievableXorSumRate_iff {Z : Type*} (μ : PMF (Bool × Z × Bool))
    (Rsum : ℝ) :
    IsAchievableXorSumRate μ Rsum ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∃ S : XorCodingScheme Z n,
        IsZeroErrorXorScheme μ S ∧ expectedSchemeLength μ S ≤ (n : ℝ) * (Rsum + ε) := Iff.rfl

/-- **Non-vacuity witness**: for any alphabet $Z$, blocklength $n \ge 1$, and distribution $\mu$,
there exists a zero-error coding scheme achieving expected bit length $2n$. -/
theorem exists_isZeroErrorXorScheme {Z : Type*} (μ : PMF (Bool × Z × Bool))
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ S : XorCodingScheme Z n,
      IsZeroErrorXorScheme μ S ∧ expectedSchemeLength μ S = 2 * (n : ℝ) := by
  let e : (Fin n → Bool) ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq (by simp)
  have h2 : 2 ≤ 2 ^ n :=
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have : Nontrivial (Fin (2 ^ n)) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  have hKraft : ∑ _ : Fin (2 ^ n), (1 / (Fintype.card Bool : ℝ)) ^ n ≤ 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.card_bool]
    push_cast
    rw [one_div, inv_pow, mul_inv_cancel₀ (pow_ne_zero n (by norm_num))]
  obtain ⟨c, _, hc, _, hclen⟩ :=
    exists_isPrefixFreeCode_and_isUniquelyDecodableCode_of_sum_le_one
      (X := Fin (2 ^ n)) (A := Bool) (fun _ ↦ n) hKraft
  let S : XorCodingScheme Z n :=
    { L₁ := 2 ^ n
      hL₁ := pow_pos (by norm_num) n
      L₂ := 2 ^ n
      hL₂ := pow_pos (by norm_num) n
      msg₁ := fun x _ ↦ e x
      msg₂ := fun y _ ↦ e y
      code₁ := c
      hcode₁ := hc
      code₂ := c
      hcode₂ := hc
      dec := fun m₁ m₂ ↦ vecXor (e.symm m₁) (e.symm m₂) }
  refine ⟨S, fun ω _ ↦ ?_, ?_⟩
  · simp [S, blockXor]
  · have hlen1 : expectedCodeLength ((blockSourcePMF μ n).map S.rv₁)
        (fun m ↦ (S.code₁ m).length) = (n : ℝ) := by
      have hconst : (fun m : Fin S.L₁ ↦ (S.code₁ m).length) = fun _ ↦ n := funext hclen
      rw [hconst, expectedCodeLength_const]
    have hlen2 : expectedCodeLength ((blockSourcePMF μ n).map S.rv₂)
        (fun m ↦ (S.code₂ m).length) = (n : ℝ) := by
      have hconst : (fun m : Fin S.L₂ ↦ (S.code₂ m).length) = fun _ ↦ n := funext hclen
      rw [hconst, expectedCodeLength_const]
    rw [expectedSchemeLength_def, hlen1, hlen2]; ring

/-- Trivial uncoded sum-rate $2$ bits per source symbol is always achievable. -/
theorem isAchievableXorSumRate_two {Z : Type*} (μ : PMF (Bool × Z × Bool)) :
    IsAchievableXorSumRate μ 2 := by
  intro ε hε
  refine ⟨1, fun n hn ↦ ?_⟩
  obtain ⟨S, hzero, hlen⟩ := exists_isZeroErrorXorScheme μ hn
  refine ⟨S, hzero, ?_⟩
  rw [hlen, mul_add]
  nlinarith [show (0 : ℝ) ≤ n * ε from mul_nonneg (Nat.cast_nonneg n) hε.le]

end CodingSchemes

/-! ### Lemma 1, common IT bounds, and the Cut-Set lower bound -/

section Lemma1AndCutSet

/-- **Lemma 1 (``)**: for any zero-error coding scheme `S` and
any Markov chain source $\mu$ ($X - Z - Y$),
$H_2(M_1, M_2 \mid \mathbf{Z}) = n H_2(X \mid Z) + n H_2(Y \mid Z)$. -/
theorem condEntropy_messages_given_blockZ_eq {Z : Type*} [Fintype Z]
    {μ : PMF (Bool × Z × Bool)} (hμ : IsMarkovChainSource μ) {n : ℕ}
    (S : XorCodingScheme Z n) (hS : IsZeroErrorXorScheme μ S) :
    condEntropyRVBits (blockSourcePMF μ n) S.rvPair blockZ =
      (n : ℝ) * condEntropyRVBits μ sourceX sourceZ +
        (n : ℝ) * condEntropyRVBits μ sourceY sourceZ := by
  let p := blockSourcePMF μ n
  have hdet_msg : ∀ ω₁ ∈ p.support, ∀ ω₂ ∈ p.support,
      (blockX ω₁, blockY ω₁, blockZ ω₁) = (blockX ω₂, blockY ω₂, blockZ ω₂) →
        S.rvPair ω₁ = S.rvPair ω₂ := fun ω₁ _ ω₂ _ h ↦ by
    have hx : blockX ω₁ = blockX ω₂ := congrArg Prod.fst h
    have hy : blockY ω₁ = blockY ω₂ := congrArg (fun t ↦ t.2.1) h
    have hz : blockZ ω₁ = blockZ ω₂ := congrArg (fun t ↦ t.2.2) h
    simp [XorCodingScheme.rvPair, XorCodingScheme.rv₁, XorCodingScheme.rv₂, hx, hy, hz]
  have hdet_X : ∀ ω₁ ∈ p.support, ∀ ω₂ ∈ p.support,
      (S.rvPair ω₁, blockZ ω₁) = (S.rvPair ω₂, blockZ ω₂) → blockX ω₁ = blockX ω₂ := by
    intro ω₁ hω₁ ω₂ hω₂ hMZ
    have hM : S.rvPair ω₁ = S.rvPair ω₂ := congrArg Prod.fst hMZ
    have hZ : blockZ ω₁ = blockZ ω₂ := congrArg Prod.snd hMZ
    by_contra hxne
    have hmem : (fun i : Fin n ↦ ((ω₁ i).1, (ω₁ i).2.1, (ω₂ i).2.2)) ∈ p.support := by
      rw [support_blockSourcePMF] at hω₁ hω₂ ⊢
      intro i _
      have h1i : ((ω₁ i).1, (ω₁ i).2.1, (ω₁ i).2.2) ∈ μ.support := hω₁ i (Set.mem_univ i)
      have h2i : ((ω₂ i).1, (ω₂ i).2.1, (ω₂ i).2.2) ∈ μ.support := hω₂ i (Set.mem_univ i)
      have hz_eq : (ω₁ i).2.1 = (ω₂ i).2.1 := congrFun hZ i
      rw [← hz_eq] at h2i
      exact hμ.mem_support_mix h1i h2i
    let ω' : Fin n → (Bool × Z × Bool) := fun i ↦ ((ω₁ i).1, (ω₁ i).2.1, (ω₂ i).2.2)
    have hX' : blockX ω' = blockX ω₁ := rfl
    have hZ' : blockZ ω' = blockZ ω₁ := rfl
    have hY' : blockY ω' = blockY ω₂ := rfl
    have hm1' : S.rv₁ ω' = S.rv₁ ω₁ := by
      simp [XorCodingScheme.rv₁, hX', hZ']
    have hm2' : S.rv₂ ω' = S.rv₂ ω₂ := by
      simp [XorCodingScheme.rv₂, hY', hZ', hZ]
    have hm1_eq : S.rv₁ ω₁ = S.rv₁ ω₂ := congrArg Prod.fst hM
    have hdec2 := hS ω₂ hω₂
    have hdec' := hS ω' hmem
    have hxor : blockXor ω' = blockXor ω₂ := by
      rw [← hdec', ← hdec2, hm1', hm2', hm1_eq]
    have hxor' : vecXor (blockX ω₁) (blockY ω₂) = vecXor (blockX ω₂) (blockY ω₂) := by
      simpa [blockXor, hX', hY'] using hxor
    exact hxne (vecXor_left_inj.1 hxor')
  have hdet_Y : ∀ ω₁ ∈ p.support, ∀ ω₂ ∈ p.support,
      (S.rvPair ω₁, blockZ ω₁) = (S.rvPair ω₂, blockZ ω₂) → blockY ω₁ = blockY ω₂ := by
    intro ω₁ hω₁ ω₂ hω₂ hMZ
    have hM : S.rvPair ω₁ = S.rvPair ω₂ := congrArg Prod.fst hMZ
    have hZ : blockZ ω₁ = blockZ ω₂ := congrArg Prod.snd hMZ
    by_contra hyne
    have hmem : (fun i : Fin n ↦ ((ω₁ i).1, (ω₁ i).2.1, (ω₂ i).2.2)) ∈ p.support := by
      rw [support_blockSourcePMF] at hω₁ hω₂ ⊢
      intro i _
      have h1i : ((ω₁ i).1, (ω₁ i).2.1, (ω₁ i).2.2) ∈ μ.support := hω₁ i (Set.mem_univ i)
      have h2i : ((ω₂ i).1, (ω₂ i).2.1, (ω₂ i).2.2) ∈ μ.support := hω₂ i (Set.mem_univ i)
      have hz_eq : (ω₁ i).2.1 = (ω₂ i).2.1 := congrFun hZ i
      rw [← hz_eq] at h2i
      exact hμ.mem_support_mix h1i h2i
    let ω' : Fin n → (Bool × Z × Bool) := fun i ↦ ((ω₁ i).1, (ω₁ i).2.1, (ω₂ i).2.2)
    have hX' : blockX ω' = blockX ω₁ := rfl
    have hZ' : blockZ ω' = blockZ ω₁ := rfl
    have hY' : blockY ω' = blockY ω₂ := rfl
    have hm1' : S.rv₁ ω' = S.rv₁ ω₁ := by
      simp [XorCodingScheme.rv₁, hX', hZ']
    have hm2' : S.rv₂ ω' = S.rv₂ ω₂ := by
      simp [XorCodingScheme.rv₂, hY', hZ', hZ]
    have hm2_eq : S.rv₂ ω₁ = S.rv₂ ω₂ := congrArg Prod.snd hM
    have hdec1 := hS ω₁ hω₁
    have hdec' := hS ω' hmem
    have hxor : blockXor ω' = blockXor ω₁ := by
      rw [← hdec', ← hdec1, hm1', hm2', hm2_eq]
    have hxor' : vecXor (blockX ω₁) (blockY ω₂) = vecXor (blockX ω₁) (blockY ω₁) := by
      simpa [blockXor, hX', hY'] using hxor
    exact hyne (vecXor_right_inj.1 hxor').symm
  have hjoint_eq : condEntropyRVBits p (fun ω ↦ (S.rvPair ω, (blockX ω, blockY ω))) blockZ =
      condEntropyRVBits p S.rvPair blockZ := by
    rw [condEntropyRVBits_prod_right]
    have h0 : condEntropyRVBits p (fun ω ↦ (blockX ω, blockY ω))
        (fun ω ↦ (S.rvPair ω, blockZ ω)) = 0 :=
      (condEntropyRVBits_eq_zero_iff p _ _).2 fun ω₁ h₁ ω₂ h₂ hMZ ↦
        Prod.ext (hdet_X ω₁ h₁ ω₂ h₂ hMZ) (hdet_Y ω₁ h₁ ω₂ h₂ hMZ)
    linarith
  have hjoint_eq2 : condEntropyRVBits p (fun ω ↦ (S.rvPair ω, (blockX ω, blockY ω))) blockZ =
      condEntropyRVBits p (fun ω ↦ (blockX ω, blockY ω)) blockZ := by
    have hcomm : condEntropyRVBits p (fun ω ↦ (S.rvPair ω, (blockX ω, blockY ω))) blockZ =
        condEntropyRVBits p (fun ω ↦ ((blockX ω, blockY ω), S.rvPair ω)) blockZ := by
      simp only [condEntropyRVBits_eq_sub]
      have h1 := entropyRVBits_comp_of_injective p
        (fun ω ↦ ((S.rvPair ω, (blockX ω, blockY ω)), blockZ ω))
        ((Equiv.prodComm _ _).prodCongr (Equiv.refl (Fin n → Z))).injective
      exact congrArg (· - entropyRVBits p blockZ) h1.symm
    rw [hcomm]
    refine condEntropyRVBits_prod_det_left p _ blockZ fun ω₁ h₁ ω₂ h₂ hXY hZ ↦ ?_
    exact hdet_msg ω₁ h₁ ω₂ h₂ (by
      rw [Prod.ext_iff] at hXY ⊢
      exact ⟨hXY.1, Prod.ext hXY.2 hZ⟩)
  rw [← hjoint_eq, hjoint_eq2, hμ.condEntropy_blockXY_given_blockZ n]

/-- **Entropy identity**: $H_2(M_1, M_2, \mathbf{Z}) = n H_2(X, Z, Y)$. -/
theorem entropyRVBits_msgPair_blockZ_eq {Z : Type*} [Fintype Z]
    {μ : PMF (Bool × Z × Bool)} (hμ : IsMarkovChainSource μ) {n : ℕ}
    (S : XorCodingScheme Z n) (hS : IsZeroErrorXorScheme μ S) :
    entropyRVBits (blockSourcePMF μ n) (fun ω ↦ (S.rvPair ω, blockZ ω)) =
      (n : ℝ) * pmfEntropyBase 2 μ := by
  rw [entropyRVBits_prod_eq_right, entropyRVBits_blockZ,
    condEntropy_messages_given_blockZ_eq hμ S hS, hμ.entropy_triple_eq]
  ring

/-- **Inequality \eqref{eq:commonITBounds}** (lines 134–143):
$n H_2(X, Z, Y) - H_2(\mathbf{Z} \mid M_1, M_2) \le
\mathbb{E}[l(c_1(M_1)) + l(c_2(M_2))]$. -/
theorem common_it_bounds {Z : Type*} [Fintype Z] {μ : PMF (Bool × Z × Bool)}
    (hμ : IsMarkovChainSource μ) {n : ℕ} (S : XorCodingScheme Z n)
    (hS : IsZeroErrorXorScheme μ S) :
    (n : ℝ) * pmfEntropyBase 2 μ - condEntropyRVBits (blockSourcePMF μ n) blockZ S.rvPair ≤
      expectedSchemeLength μ S := by
  have hsub := entropyRVBits_prod_le_add (blockSourcePMF μ n) S.rv₁ S.rv₂
  have hlen := add_entropyRVBits_msg_le_expectedSchemeLength μ S
  have hid : entropyRVBits (blockSourcePMF μ n) S.rvPair =
      entropyRVBits (blockSourcePMF μ n) (fun ω ↦ (S.rvPair ω, blockZ ω)) -
        condEntropyRVBits (blockSourcePMF μ n) blockZ S.rvPair := by
    have h := entropyRVBits_prod_eq_left (blockSourcePMF μ n) S.rvPair blockZ
    linarith
  rw [entropyRVBits_msgPair_blockZ_eq hμ S hS] at hid
  change entropyRVBits (blockSourcePMF μ n) S.rvPair ≤
    entropyRVBits (blockSourcePMF μ n) S.rv₁ + entropyRVBits (blockSourcePMF μ n) S.rv₂ at hsub
  linarith

/-- Decoding recovers $\mathbf{X} \oplus \mathbf{Y}$ from $(M_1, M_2)$, hence
$n H_2(X \oplus Y) \le H_2(M_1, M_2)$. -/
theorem entropyRVBits_blockXor_le_msgPair {Z : Type*} (μ : PMF (Bool × Z × Bool)) {n : ℕ}
    (S : XorCodingScheme Z n) (hS : IsZeroErrorXorScheme μ S) :
    (n : ℝ) * entropyRVBits μ sourceXor ≤ entropyRVBits (blockSourcePMF μ n) S.rvPair := by
  let p := blockSourcePMF μ n
  have h0 : condEntropyRVBits p blockXor S.rvPair = 0 :=
    (condEntropyRVBits_eq_zero_iff p blockXor S.rvPair).2 fun ω₁ h₁ ω₂ h₂ hM ↦ by
      rw [← hS ω₁ h₁, ← hS ω₂ h₂]
      have h1 : S.rv₁ ω₁ = S.rv₁ ω₂ := congrArg Prod.fst hM
      have h2 : S.rv₂ ω₁ = S.rv₂ ω₂ := congrArg Prod.snd hM
      rw [h1, h2]
  have hcomp : entropyRVBits p blockXor ≤ entropyRVBits p (fun ω ↦ (blockXor ω, S.rvPair ω)) :=
    entropyRVBits_comp_le p Prod.fst (fun ω ↦ (blockXor ω, S.rvPair ω))
  rw [entropyRVBits_prod_eq_right, h0, add_zero, entropyRVBits_blockXor] at hcomp
  exact hcomp

/-- **Non-asymptotic Cut-Set Bound (``, line 95)**:
for every blocklength $n$ and zero-error scheme `S`,
$\max\bigl(n(H_2(X \mid Z) + H_2(Y \mid Z)),\, n H_2(X \oplus Y)\bigr) \le
\mathbb{E}[l(c_1(M_1)) + l(c_2(M_2))]$. -/
theorem cutSet_lower_bound_block {Z : Type*} [Fintype Z] {μ : PMF (Bool × Z × Bool)}
    (hμ : IsMarkovChainSource μ) {n : ℕ} (S : XorCodingScheme Z n)
    (hS : IsZeroErrorXorScheme μ S) :
    max ((n : ℝ) * (condEntropyRVBits μ sourceX sourceZ + condEntropyRVBits μ sourceY sourceZ))
        ((n : ℝ) * entropyRVBits μ sourceXor) ≤
      expectedSchemeLength μ S := by
  have hlen := add_entropyRVBits_msg_le_expectedSchemeLength μ S
  have hsub : entropyRVBits (blockSourcePMF μ n) S.rvPair ≤
      entropyRVBits (blockSourcePMF μ n) S.rv₁ + entropyRVBits (blockSourcePMF μ n) S.rv₂ :=
    entropyRVBits_prod_le_add (blockSourcePMF μ n) S.rv₁ S.rv₂
  have hcut1 : (n : ℝ) * (condEntropyRVBits μ sourceX sourceZ +
        condEntropyRVBits μ sourceY sourceZ) ≤
      entropyRVBits (blockSourcePMF μ n) S.rvPair := by
    have hcond : condEntropyRVBits (blockSourcePMF μ n) S.rvPair blockZ ≤
        entropyRVBits (blockSourcePMF μ n) S.rvPair :=
      condEntropyRVBits_le_entropyRVBits _ _ _
    rw [condEntropy_messages_given_blockZ_eq hμ S hS] at hcond
    linarith
  have hcut2 := entropyRVBits_blockXor_le_msgPair μ S hS
  exact max_le (by linarith) (by linarith)

/-- **Asymptotic Cut-Set Bound (``, line 95)**:
every achievable zero-error sum-rate $R_{\mathrm{sum}}$ satisfies
$\max(H_2(X \mid Z) + H_2(Y \mid Z), H_2(X \oplus Y)) \le R_{\mathrm{sum}}$. -/
theorem cutSet_lower_bound {Z : Type*} [Fintype Z] {μ : PMF (Bool × Z × Bool)}
    (hμ : IsMarkovChainSource μ) {Rsum : ℝ} (hR : IsAchievableXorSumRate μ Rsum) :
    max (condEntropyRVBits μ sourceX sourceZ + condEntropyRVBits μ sourceY sourceZ)
        (entropyRVBits μ sourceXor) ≤ Rsum := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := hR ε hε
  let n := max N 1
  have hn_ge : n ≥ N := le_max_left _ _
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (le_max_right N 1 : 1 ≤ n)
  obtain ⟨S, hzero, hlen⟩ := hN n hn_ge
  have hblock := (cutSet_lower_bound_block hμ S hzero).trans hlen
  rw [← mul_max_of_nonneg _ _ hn_pos.le] at hblock
  exact le_of_mul_le_mul_left hblock hn_pos

end Lemma1AndCutSet

end Papers.arxiv_2102_00697

end
