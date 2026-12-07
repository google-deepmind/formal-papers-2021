module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran and Aslan Tchamkerten,
   "Zero-Error Sum Modulo Two with a Common Observation", arXiv:2102.00697 (v2),
   https://arxiv.org/abs/2102.00697. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2102_00697.Preliminaries

/-!
# Proposition 1: Extension of the Nair–Wang Lower Bound

Formalizes Proposition 1 (``) of Milad Sefidgaran and Aslan Tchamkerten,
*"Zero-Error Sum Modulo Two with a Common Observation"* (`arXiv:2102.00697v2`):

- **Auxiliary Markov couplings and conditional infima (`NairWangDef`)**:
  `AuxiliaryChannelXZ`, `IsMarkovAuxiliaryXZ`, `AuxiliaryChannelYZ`, `IsMarkovAuxiliaryYZ`,
  `swapSourceTriple`, `nairExtensionTermU`, `nairExtensionTermV`, and `nairExtensionBound`.
- **Csiszár hybrid sum identity and zero-error proof (`NairWangProof`)**:
  `condEntropyRVBits_sub_eq_sum_hybrid`, `condEntropy_msg₁_given_blockY_blockZ_eq`,
  `nairExtensionTermU_lower_bound_block`, `nairExtension_lower_bound_block`, and
  `nairExtension_lower_bound` (``).

## Main declarations

- `Papers.arxiv_2102_00697.AuxiliaryChannelXZ`
- `Papers.arxiv_2102_00697.IsMarkovAuxiliaryXZ`
- `Papers.arxiv_2102_00697.AuxiliaryChannelYZ`
- `Papers.arxiv_2102_00697.IsMarkovAuxiliaryYZ`
- `Papers.arxiv_2102_00697.swapSourceTriple`
- `Papers.arxiv_2102_00697.nairExtensionTermU`
- `Papers.arxiv_2102_00697.nairExtensionTermV`
- `Papers.arxiv_2102_00697.nairExtensionBound`
- `Papers.arxiv_2102_00697.condEntropyRVBits_sub_eq_sum_hybrid`
- `Papers.arxiv_2102_00697.nairExtension_lower_bound_block`
- `Papers.arxiv_2102_00697.nairExtension_lower_bound`

## Source correspondence

- `` (Proposition 1, lines 98–104):
  `nairExtensionTermU`, `nairExtensionTermV`, `nairExtensionBound`,
  `nairExtension_lower_bound_block`, `nairExtension_lower_bound`

## Formalization notes

None for `` itself (see `CouplingAndMainResult.lean` and `README.md`
`## Formalization Notes` for a comparison with Theorem 1 near $p = 0, 1$).
-/

public section

noncomputable section

namespace Papers.arxiv_2102_00697

open scoped BigOperators ENNReal NNReal
open InformationTheory

/-! ### Single-letter Markov auxiliary variables $U - (X, Z) - Y$ and $V - (Y, Z) - X$ -/

section NairWangDef

/-- Joint probability distribution of $(X, Z, Y, U)$ over a finite auxiliary alphabet `ι`
induced by a Markov kernel $P_{U \mid X, Z}$ satisfying $U - (X, Z) - Y$. -/
def AuxiliaryChannelXZ {Z ι : Type*} (μ : PMF (Bool × Z × Bool))
    (κ : Bool × Z → PMF ι) : PMF ((Bool × Z × Bool) × ι) :=
  μ.bind fun ω ↦ (κ (ω.1, ω.2.1)).map fun u ↦ (ω, u)

@[simp, grind =] lemma AuxiliaryChannelXZ_apply {Z ι : Type*}
    (μ : PMF (Bool × Z × Bool)) (κ : Bool × Z → PMF ι) (ω : Bool × Z × Bool) (u : ι) :
    AuxiliaryChannelXZ μ κ (ω, u) = μ ω * κ (ω.1, ω.2.1) u := by
  classical
  rw [AuxiliaryChannelXZ, PMF.bind_apply, tsum_eq_single ω]
  · simp [PMF.map_apply]
  · intro ω' hne
    have h0 : ((κ (ω'.1, ω'.2.1)).map fun u' ↦ (ω', u')) (ω, u) = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff.2]
      intro u'; simp [hne.symm]
    simp [h0]

/-- Joint distribution $q$ on $(\mathrm{Bool} \times Z \times \mathrm{Bool}) \times \iota$ satisfies
the Markov chain $U - (X, Z) - Y$, i.e. $I_2(U; Y \mid X, Z) = 0$. -/
def IsMarkovAuxiliaryXZ {Z ι : Type*} [Fintype Z] [Fintype ι]
    (q : PMF ((Bool × Z × Bool) × ι)) : Prop :=
  condMutualInfoRVBits q (fun p ↦ p.2) (fun p ↦ sourceY p.1)
    (fun p ↦ (sourceX p.1, sourceZ p.1)) = 0

lemma isMarkovAuxiliaryXZ_def {Z ι : Type*} [Fintype Z] [Fintype ι]
    (q : PMF ((Bool × Z × Bool) × ι)) :
    IsMarkovAuxiliaryXZ q =
      (condMutualInfoRVBits q (fun p ↦ p.2) (fun p ↦ sourceY p.1)
        (fun p ↦ (sourceX p.1, sourceZ p.1)) = 0) := by rfl

@[simp, grind =] lemma isMarkovAuxiliaryXZ_iff {Z ι : Type*} [Fintype Z] [Fintype ι]
    (q : PMF ((Bool × Z × Bool) × ι)) :
    IsMarkovAuxiliaryXZ q ↔
      condMutualInfoRVBits q (fun p ↦ p.2) (fun p ↦ sourceY p.1)
        (fun p ↦ (sourceX p.1, sourceZ p.1)) = 0 := Iff.rfl

/-- Every channel `AuxiliaryChannelXZ μ κ` preserves the marginal `μ`. -/
theorem auxiliaryChannelXZ_map_fst {Z ι : Type*}
    (μ : PMF (Bool × Z × Bool)) (κ : Bool × Z → PMF ι) :
    (AuxiliaryChannelXZ μ κ).map Prod.fst = μ := by
  classical
  ext ω
  simp only [AuxiliaryChannelXZ, PMF.map_bind, PMF.map_comp, PMF.bind_apply]
  have h1 : ∀ ω', ((κ (ω'.1, ω'.2.1)).map (Prod.fst ∘ fun u ↦ (ω', u))) ω =
      (if ω = ω' then 1 else 0) := fun ω' ↦ by
    rw [PMF.map_apply]
    by_cases h : ω = ω'
    · subst h
      simp only [↓reduceIte, Function.comp_apply]
      exact (κ (ω.1, ω.2.1)).tsum_coe
    · simp [h]
  simp_rw [h1]
  rw [tsum_eq_single ω]
  · simp
  · intro ω' hne; simp [Ne.symm hne]

/-- Every channel `AuxiliaryChannelXZ μ κ` satisfies `IsMarkovAuxiliaryXZ`. -/
theorem isMarkovAuxiliaryXZ_auxiliaryChannelXZ {Z ι : Type*} [Fintype Z] [Fintype ι]
    (μ : PMF (Bool × Z × Bool)) (κ : Bool × Z → PMF ι) :
    IsMarkovAuxiliaryXZ (AuxiliaryChannelXZ μ κ) := by
  rw [isMarkovAuxiliaryXZ_iff, condMutualInfoRVBits_eq_zero_iff]
  rintro u y ⟨x, z⟩
  classical
  let q := AuxiliaryChannelXZ μ κ
  let P : PMF (ι × Bool × (Bool × Z)) :=
    q.map (fun p ↦ (p.2, sourceY p.1, (sourceX p.1, sourceZ p.1)))
  have hP : ∀ u' y' x' z', P (u', y', (x', z')) = μ (x', z', y') * κ (x', z') u' := by
    intro u' y' x' z'
    rw [PMF.map_apply, tsum_eq_single ((x', z', y'), u')]
    · simp [q, sourceX_apply, sourceY_apply, sourceZ_apply]
    · rintro ⟨⟨x'', z'', y''⟩, u''⟩ hne
      have hne' : (u', y', (x', z')) ≠ (u'', y'', (x'', z'')) := fun h ↦ by
        apply hne
        cases h; rfl
      simp [hne']
  have hfull : P (u, y, (x, z)) = μ (x, z, y) * κ (x, z) u := hP u y x z
  have hxz : q.map (fun p ↦ (sourceX p.1, sourceZ p.1)) (x, z) =
      μ (x, z, false) + μ (x, z, true) := by
    have hmap : q.map (fun p ↦ (sourceX p.1, sourceZ p.1)) = P.map (fun t ↦ t.2.2) := by
      rw [PMF.map_comp]; rfl
    rw [hmap, PMF.map_apply, _root_.tsum_prod']
    have hinner : ∀ u' : ι, (∑' yz : Bool × (Bool × Z),
        if (x, z) = yz.2 then P (u', yz) else 0) =
        (μ (x, z, false) + μ (x, z, true)) * κ (x, z) u' := fun u' ↦ by
      rw [_root_.tsum_prod', tsum_fintype, Fintype.sum_bool]
      have hf : ∀ y' : Bool, (∑' xz' : Bool × Z, if (x, z) = xz' then P (u', y', xz') else 0) =
          μ (x, z, y') * κ (x, z) u' := fun y' ↦ by
        rw [tsum_eq_single (x, z)]
        · simp [hP u' y' x z]
        · intro xz' hne; simp [hne.symm]
      dsimp only
      rw [hf true, hf false]; ring
    trans ∑' u' : ι, ∑' yz : Bool × (Bool × Z),
        if (x, z) = yz.2 then P (u', yz) else 0
    · exact tsum_congr fun u' ↦ tsum_congr fun yz ↦ by congr 1
    · simp_rw [hinner, ENNReal.tsum_mul_left, (κ (x, z)).tsum_coe, mul_one]
  have huxz : q.map (fun p ↦ (p.2, (sourceX p.1, sourceZ p.1))) (u, (x, z)) =
      (μ (x, z, false) + μ (x, z, true)) * κ (x, z) u := by
    have hmap : q.map (fun p ↦ (p.2, (sourceX p.1, sourceZ p.1))) =
        P.map (fun t ↦ (t.1, t.2.2)) := by
      rw [PMF.map_comp]; rfl
    rw [hmap, PMF.map_apply, _root_.tsum_prod', tsum_eq_single u]
    · rw [_root_.tsum_prod', tsum_fintype, Fintype.sum_bool]
      have hf : ∀ y' : Bool, (∑' xz' : Bool × Z,
          if (u, (x, z)) = (u, xz') then P (u, y', xz') else 0) =
          μ (x, z, y') * κ (x, z) u := fun y' ↦ by
        rw [tsum_eq_single (x, z)]
        · simp [hP u y' x z]
        · intro xz' hne; simp [hne.symm]
      dsimp only
      trans μ (x, z, true) * κ (x, z) u + μ (x, z, false) * κ (x, z) u
      · congr 1
        · exact (tsum_congr fun b ↦ by congr 1).trans (hf true)
        · exact (tsum_congr fun b ↦ by congr 1).trans (hf false)
      · ring
    · intro u' hne
      rw [_root_.tsum_prod']
      refine tsum_eq_zero_iff.2 fun y' ↦ tsum_eq_zero_iff.2 fun xz' ↦ ?_
      simp [hne.symm]
  have hyxz : q.map (fun p ↦ (sourceY p.1, (sourceX p.1, sourceZ p.1))) (y, (x, z)) =
      μ (x, z, y) := by
    have hmap : q.map (fun p ↦ (sourceY p.1, (sourceX p.1, sourceZ p.1))) =
        P.map (fun t ↦ (t.2.1, t.2.2)) := by
      rw [PMF.map_comp]; rfl
    rw [hmap, PMF.map_apply, _root_.tsum_prod']
    have hinner : ∀ u' : ι, (∑' yz : Bool × (Bool × Z),
        if (y, (x, z)) = (yz.1, yz.2) then P (u', yz) else 0) =
        μ (x, z, y) * κ (x, z) u' := fun u' ↦ by
      rw [tsum_eq_single (y, (x, z))]
      · simp [hP u' y x z]
      · intro yz hne; simp [hne.symm]
    trans ∑' u' : ι, ∑' yz : Bool × (Bool × Z),
        if (y, (x, z)) = (yz.1, yz.2) then P (u', yz) else 0
    · exact tsum_congr fun u' ↦ tsum_congr fun yz ↦ by congr 1
    · simp_rw [hinner, ENNReal.tsum_mul_left, (κ (x, z)).tsum_coe, mul_one]
  change P (u, y, (x, z)) * q.map (fun p ↦ (sourceX p.1, sourceZ p.1)) (x, z) =
    q.map (fun p ↦ (p.2, (sourceX p.1, sourceZ p.1))) (u, (x, z)) *
      q.map (fun p ↦ (sourceY p.1, (sourceX p.1, sourceZ p.1))) (y, (x, z))
  rw [hfull, hxz, huxz, hyxz]
  ring

/-- Joint probability distribution of $(X, Z, Y, V)$ over a finite auxiliary alphabet `ι`
induced by a Markov kernel $P_{V \mid Y, Z}$ satisfying $V - (Y, Z) - X$. -/
def AuxiliaryChannelYZ {Z ι : Type*} (μ : PMF (Bool × Z × Bool))
    (κ : Bool × Z → PMF ι) : PMF ((Bool × Z × Bool) × ι) :=
  μ.bind fun ω ↦ (κ (ω.2.2, ω.2.1)).map fun v ↦ (ω, v)

@[simp, grind =] lemma AuxiliaryChannelYZ_apply {Z ι : Type*}
    (μ : PMF (Bool × Z × Bool)) (κ : Bool × Z → PMF ι) (ω : Bool × Z × Bool) (v : ι) :
    AuxiliaryChannelYZ μ κ (ω, v) = μ ω * κ (ω.2.2, ω.2.1) v := by
  classical
  rw [AuxiliaryChannelYZ, PMF.bind_apply, tsum_eq_single ω]
  · simp [PMF.map_apply]
  · intro ω' hne
    have h0 : ((κ (ω'.2.2, ω'.2.1)).map fun v' ↦ (ω', v')) (ω, v) = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff.2]
      intro v'; simp [hne.symm]
    simp [h0]

/-- Joint distribution $q$ on $(\mathrm{Bool} \times Z \times \mathrm{Bool}) \times \iota$ satisfies
the Markov chain $V - (Y, Z) - X$, i.e. $I_2(V; X \mid Y, Z) = 0$. -/
def IsMarkovAuxiliaryYZ {Z ι : Type*} [Fintype Z] [Fintype ι]
    (q : PMF ((Bool × Z × Bool) × ι)) : Prop :=
  condMutualInfoRVBits q (fun p ↦ p.2) (fun p ↦ sourceX p.1)
    (fun p ↦ (sourceY p.1, sourceZ p.1)) = 0

lemma isMarkovAuxiliaryYZ_def {Z ι : Type*} [Fintype Z] [Fintype ι]
    (q : PMF ((Bool × Z × Bool) × ι)) :
    IsMarkovAuxiliaryYZ q =
      (condMutualInfoRVBits q (fun p ↦ p.2) (fun p ↦ sourceX p.1)
        (fun p ↦ (sourceY p.1, sourceZ p.1)) = 0) := by rfl

@[simp, grind =] lemma isMarkovAuxiliaryYZ_iff {Z ι : Type*} [Fintype Z] [Fintype ι]
    (q : PMF ((Bool × Z × Bool) × ι)) :
    IsMarkovAuxiliaryYZ q ↔
      condMutualInfoRVBits q (fun p ↦ p.2) (fun p ↦ sourceX p.1)
        (fun p ↦ (sourceY p.1, sourceZ p.1)) = 0 := Iff.rfl

/-- Source swap involution $(x, z, y) \mapsto (y, z, x)$ exchanging $(X, Z)$ and $(Y, Z)$. -/
@[expose] def swapSourceTriple {Z : Type*} (ω : Bool × Z × Bool) : Bool × Z × Bool :=
  (ω.2.2, ω.2.1, ω.1)

@[simp] lemma swapSourceTriple_swap {Z : Type*} (ω : Bool × Z × Bool) :
    swapSourceTriple (swapSourceTriple ω) = ω := by
  cases ω with | mk x zy => cases zy with | mk z y => rfl

lemma swapSourceTriple_involutive {Z : Type*} :
    Function.Involutive (swapSourceTriple : Bool × Z × Bool → Bool × Z × Bool) :=
  swapSourceTriple_swap

/-- Swapping $X$ and $Y$ preserves `IsMarkovChainSource`. -/
theorem isMarkovChainSource_map_swap {Z : Type*} [Fintype Z] (μ : PMF (Bool × Z × Bool)) :
    IsMarkovChainSource (μ.map swapSourceTriple) ↔ IsMarkovChainSource μ := by
  rw [isMarkovChainSource_iff, isMarkovChainSource_iff]
  have h1 : entropyRVBits (μ.map swapSourceTriple) (fun ω ↦ (sourceX ω, sourceZ ω)) =
      entropyRVBits μ (fun ω ↦ (sourceY ω, sourceZ ω)) := by
    rw [entropyRVBits_def, entropyRVBits_def, PMF.map_comp]; rfl
  have h2 : entropyRVBits (μ.map swapSourceTriple) sourceZ = entropyRVBits μ sourceZ := by
    rw [entropyRVBits_def, entropyRVBits_def, PMF.map_comp]; rfl
  have h3 : entropyRVBits (μ.map swapSourceTriple) (fun ω ↦ (sourceY ω, sourceZ ω)) =
      entropyRVBits μ (fun ω ↦ (sourceX ω, sourceZ ω)) := by
    rw [entropyRVBits_def, entropyRVBits_def, PMF.map_comp]; rfl
  have h4 : entropyRVBits (μ.map swapSourceTriple)
      (fun ω ↦ ((sourceX ω, sourceY ω), sourceZ ω)) =
      entropyRVBits μ (fun ω ↦ ((sourceX ω, sourceY ω), sourceZ ω)) := by
    rw [entropyRVBits_def, PMF.map_comp]
    have hfun : ((fun ω : Bool × Z × Bool ↦ ((sourceX ω, sourceY ω), sourceZ ω)) ∘
          swapSourceTriple) =
        ((Equiv.prodComm Bool Bool).prodCongr (Equiv.refl Z)) ∘
          (fun ω : Bool × Z × Bool ↦ ((sourceX ω, sourceY ω), sourceZ ω)) := rfl
    rw [← entropyRVBits_def, hfun]
    exact entropyRVBits_comp_of_injective μ _
      ((Equiv.prodComm Bool Bool).prodCongr (Equiv.refl Z)).injective
  have heq : condMutualInfoRVBits (μ.map swapSourceTriple) sourceX sourceY sourceZ =
      condMutualInfoRVBits μ sourceX sourceY sourceZ := by
    rw [condMutualInfoRVBits_def, condMutualInfoRVBits_def,
      condEntropyRVBits_eq_sub, condEntropyRVBits_eq_sub, condEntropyRVBits_eq_sub,
      condEntropyRVBits_eq_sub, condEntropyRVBits_eq_sub, condEntropyRVBits_eq_sub,
      h1, h2, h3, h4]
    ring
  rw [heq]

/-- Swapping $X$ and $Y$ in a joint $(X, Z, Y, U)$ distribution maps `IsMarkovAuxiliaryXZ` to
`IsMarkovAuxiliaryYZ`. -/
theorem isMarkovAuxiliaryYZ_map_swap {Z ι : Type*} [Fintype Z] [Fintype ι]
    (q : PMF ((Bool × Z × Bool) × ι)) :
    IsMarkovAuxiliaryYZ (q.map fun p ↦ (swapSourceTriple p.1, p.2)) ↔ IsMarkovAuxiliaryXZ q := by
  rw [isMarkovAuxiliaryYZ_iff, isMarkovAuxiliaryXZ_iff]
  have hent_eq : condMutualInfoRVBits (q.map fun p ↦ (swapSourceTriple p.1, p.2))
      (fun p ↦ p.2) (fun p ↦ sourceX p.1) (fun p ↦ (sourceY p.1, sourceZ p.1)) =
      condMutualInfoRVBits q (fun p ↦ p.2) (fun p ↦ sourceY p.1)
        (fun p ↦ (sourceX p.1, sourceZ p.1)) := by
    simp only [condMutualInfoRVBits_def, condEntropyRVBits_eq_sub, entropyRVBits_def, PMF.map_comp]
    rfl
  rw [hent_eq]

/-- Auxiliary random variable optimization term for $U - (X, Z) - Y$ in Proposition 1:
$\inf_{U - (X, Z) - Y} \bigl(H_2(X \oplus Y \mid U) - H_2(Y, Z \mid U)\bigr)$, where the
finite alphabet size ranges over all positive sizes `k : ℕ` (`0 < k`, taking `ι = Fin k`). -/
def nairExtensionTermU {Z : Type*} [Fintype Z] (μ : PMF (Bool × Z × Bool)) : ℝ :=
  sInf { r : ℝ | ∃ (k : ℕ) (_ : 0 < k) (q : PMF ((Bool × Z × Bool) × Fin k)),
    q.map Prod.fst = μ ∧ IsMarkovAuxiliaryXZ q ∧
      r = condEntropyRVBits q (fun p ↦ sourceXor p.1) Prod.snd -
            condEntropyRVBits q (fun p ↦ (sourceY p.1, sourceZ p.1)) Prod.snd }

/-- Symmetric auxiliary random variable optimization term for $V - (Y, Z) - X$ in Proposition 1:
$\inf_{V - (Y, Z) - X} \bigl(H_2(X \oplus Y \mid V) - H_2(X, Z \mid V)\bigr)$. -/
def nairExtensionTermV {Z : Type*} [Fintype Z] (μ : PMF (Bool × Z × Bool)) : ℝ :=
  sInf { r : ℝ | ∃ (k : ℕ) (_ : 0 < k) (q : PMF ((Bool × Z × Bool) × Fin k)),
    q.map Prod.fst = μ ∧ IsMarkovAuxiliaryYZ q ∧
      r = condEntropyRVBits q (fun p ↦ sourceXor p.1) Prod.snd -
            condEntropyRVBits q (fun p ↦ (sourceX p.1, sourceZ p.1)) Prod.snd }

/-- **Proposition 1 sum-rate lower bound (``, lines 98–104)**:
$H_2(X \mid Z) + H_2(Y \mid Z) + H_2(Z) +
\max(\mathrm{nairExtensionTermU}\,\mu,\, \mathrm{nairExtensionTermV}\,\mu)$. -/
def nairExtensionBound {Z : Type*} [Fintype Z] (μ : PMF (Bool × Z × Bool)) : ℝ :=
  condEntropyRVBits μ sourceX sourceZ + condEntropyRVBits μ sourceY sourceZ +
    entropyRVBits μ sourceZ + max (nairExtensionTermU μ) (nairExtensionTermV μ)

lemma nairExtensionTermU_def {Z : Type*} [Fintype Z] (μ : PMF (Bool × Z × Bool)) :
    nairExtensionTermU μ =
      sInf { r : ℝ | ∃ (k : ℕ) (_ : 0 < k) (q : PMF ((Bool × Z × Bool) × Fin k)),
        q.map Prod.fst = μ ∧ IsMarkovAuxiliaryXZ q ∧
          r = condEntropyRVBits q (fun p ↦ sourceXor p.1) Prod.snd -
                condEntropyRVBits q (fun p ↦ (sourceY p.1, sourceZ p.1)) Prod.snd } := by rfl

lemma nairExtensionTermV_def {Z : Type*} [Fintype Z] (μ : PMF (Bool × Z × Bool)) :
    nairExtensionTermV μ =
      sInf { r : ℝ | ∃ (k : ℕ) (_ : 0 < k) (q : PMF ((Bool × Z × Bool) × Fin k)),
        q.map Prod.fst = μ ∧ IsMarkovAuxiliaryYZ q ∧
          r = condEntropyRVBits q (fun p ↦ sourceXor p.1) Prod.snd -
                condEntropyRVBits q (fun p ↦ (sourceX p.1, sourceZ p.1)) Prod.snd } := by rfl

lemma nairExtensionBound_def {Z : Type*} [Fintype Z] (μ : PMF (Bool × Z × Bool)) :
    nairExtensionBound μ =
      condEntropyRVBits μ sourceX sourceZ + condEntropyRVBits μ sourceY sourceZ +
        entropyRVBits μ sourceZ + max (nairExtensionTermU μ) (nairExtensionTermV μ) := by rfl

private lemma entropyRVBits_eq_of_eq_iff {Ω X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF Ω) (f : Ω → X) (g : Ω → Y)
    (hiff : ∀ ω₁ ∈ p.support, ∀ ω₂ ∈ p.support, f ω₁ = f ω₂ ↔ g ω₁ = g ω₂) :
    entropyRVBits p f = entropyRVBits p g := by
  have h1 : condEntropyRVBits p f g = 0 :=
    (condEntropyRVBits_eq_zero_iff p f g).2 fun ω₁ h₁ ω₂ h₂ hg ↦
      (hiff ω₁ h₁ ω₂ h₂).2 hg
  have h2 : condEntropyRVBits p g f = 0 :=
    (condEntropyRVBits_eq_zero_iff p g f).2 fun ω₁ h₁ ω₂ h₂ hf ↦
      (hiff ω₁ h₁ ω₂ h₂).1 hf
  rw [condEntropyRVBits_eq_sub] at h1 h2
  have hcomm := entropyRVBits_prod_comm p f g
  linarith

private lemma entropyRVBits_map_snd_equiv {α ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : PMF (α × ι)) (e : ι ≃ κ) {β : Type*} [Fintype β] (f : α → β) :
    entropyRVBits (q.map fun p ↦ (p.1, e p.2)) (fun p ↦ (f p.1, p.2)) =
      entropyRVBits q (fun p ↦ (f p.1, p.2)) := by
  rw [entropyRVBits_def, PMF.map_comp, ← entropyRVBits_def]
  exact entropyRVBits_eq_of_eq_iff q _ _ fun p₁ _ p₂ _ ↦ by
    simp [Prod.ext_iff, e.apply_eq_iff_eq]

private lemma entropyRVBits_map_snd_equiv_triple {α ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : PMF (α × ι)) (e : ι ≃ κ) {β γ : Type*} [Fintype β] [Fintype γ]
    (f : α → β) (g : α → γ) :
    entropyRVBits (q.map fun p ↦ (p.1, e p.2)) (fun p ↦ ((p.2, f p.1), g p.1)) =
      entropyRVBits q (fun p ↦ ((p.2, f p.1), g p.1)) := by
  rw [entropyRVBits_def, PMF.map_comp, ← entropyRVBits_def]
  exact entropyRVBits_eq_of_eq_iff q _ _ fun p₁ _ p₂ _ ↦ by
    simp [Prod.ext_iff, e.apply_eq_iff_eq]

/-- Any finite type `ι` with `[Fintype ι]` and `[Nonempty ι]` satisfies
`nairExtensionTermU μ ≤ H_2(X ⊕ Y | U) - H_2(Y, Z | U)` whenever `q` satisfies
`q.map Prod.fst = μ` and `IsMarkovAuxiliaryXZ q`. -/
theorem nairExtensionTermU_le {Z ι : Type*} [Fintype Z] [Fintype ι] [Nonempty ι]
    (μ : PMF (Bool × Z × Bool)) (q : PMF ((Bool × Z × Bool) × ι))
    (hmarg : q.map Prod.fst = μ) (hmarkov : IsMarkovAuxiliaryXZ q) :
    nairExtensionTermU μ ≤
      condEntropyRVBits q (fun p ↦ sourceXor p.1) Prod.snd -
        condEntropyRVBits q (fun p ↦ (sourceY p.1, sourceZ p.1)) Prod.snd := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let k := Fintype.card ι
  have hk : 0 < k := Fintype.card_pos
  let q' : PMF ((Bool × Z × Bool) × Fin k) := q.map fun p ↦ (p.1, e p.2)
  have hmarg' : q'.map Prod.fst = μ := by
    rw [PMF.map_comp]; exact hmarg
  have hmarkov' : IsMarkovAuxiliaryXZ q' := by
    rw [isMarkovAuxiliaryXZ_iff] at hmarkov ⊢
    have h1 := entropyRVBits_map_snd_equiv q e (fun ω ↦ (sourceX ω, sourceZ ω))
    have h1' : entropyRVBits q' (fun p ↦ (p.2, (sourceX p.1, sourceZ p.1))) =
        entropyRVBits q (fun x ↦ (x.2, (sourceX x.1, sourceZ x.1))) := by
      rw [entropyRVBits_prod_comm q', h1, entropyRVBits_prod_comm q]
    have h2 : entropyRVBits q' (fun p ↦ (sourceX p.1, sourceZ p.1)) =
        entropyRVBits q (fun x ↦ (sourceX x.1, sourceZ x.1)) := by
      rw [entropyRVBits_def, entropyRVBits_def, PMF.map_comp]; rfl
    have h3 : entropyRVBits q' (fun p ↦ (sourceY p.1, (sourceX p.1, sourceZ p.1))) =
        entropyRVBits q (fun x ↦ (sourceY x.1, (sourceX x.1, sourceZ x.1))) := by
      rw [entropyRVBits_def, entropyRVBits_def, PMF.map_comp]; rfl
    have h4 := entropyRVBits_map_snd_equiv_triple q e sourceY (fun ω ↦ (sourceX ω, sourceZ ω))
    rw [condMutualInfoRVBits_def, condEntropyRVBits_eq_sub, condEntropyRVBits_eq_sub,
      condEntropyRVBits_eq_sub] at hmarkov ⊢
    rw [h1', h2, h3, h4]
    exact hmarkov
  have hr_eq : condEntropyRVBits q' (fun p ↦ sourceXor p.1) Prod.snd -
        condEntropyRVBits q' (fun p ↦ (sourceY p.1, sourceZ p.1)) Prod.snd =
      condEntropyRVBits q (fun p ↦ sourceXor p.1) Prod.snd -
        condEntropyRVBits q (fun p ↦ (sourceY p.1, sourceZ p.1)) Prod.snd := by
    have h1 := entropyRVBits_map_snd_equiv q e sourceXor
    have h2 : entropyRVBits q' Prod.snd = entropyRVBits q Prod.snd := by
      rw [entropyRVBits_def, PMF.map_comp, ← entropyRVBits_def]
      exact entropyRVBits_eq_of_eq_iff q _ _ fun _ _ _ _ ↦ e.apply_eq_iff_eq
    have h3 := entropyRVBits_map_snd_equiv q e (fun ω ↦ (sourceY ω, sourceZ ω))
    rw [condEntropyRVBits_eq_sub, condEntropyRVBits_eq_sub, condEntropyRVBits_eq_sub,
      condEntropyRVBits_eq_sub, h1, h2, h3]
  have hbdd : BddBelow { r : ℝ | ∃ (k : ℕ) (_ : 0 < k) (q : PMF ((Bool × Z × Bool) × Fin k)),
      q.map Prod.fst = μ ∧ IsMarkovAuxiliaryXZ q ∧
        r = condEntropyRVBits q (fun p ↦ sourceXor p.1) Prod.snd -
              condEntropyRVBits q (fun p ↦ (sourceY p.1, sourceZ p.1)) Prod.snd } := by
    refine ⟨-(pmfEntropyBase 2 μ), ?_⟩
    rintro r ⟨k₀, _, q₀, hm₀, _, rfl⟩
    have hnonneg : 0 ≤ condEntropyRVBits q₀ (fun p ↦ sourceXor p.1) Prod.snd :=
      condEntropyRVBits_nonneg _ _ _
    have hupper : condEntropyRVBits q₀ (fun p ↦ (sourceY p.1, sourceZ p.1)) Prod.snd ≤
        pmfEntropyBase 2 μ := by
      have h1 := condEntropyRVBits_le_entropyRVBits q₀
        (fun p ↦ (sourceY p.1, sourceZ p.1)) Prod.snd
      have h2 : entropyRVBits q₀ (fun p ↦ (sourceY p.1, sourceZ p.1)) ≤
          entropyRVBits q₀ Prod.fst :=
        entropyRVBits_comp_le q₀ (fun ω ↦ (sourceY ω, sourceZ ω)) Prod.fst
      have h3 : entropyRVBits q₀ Prod.fst = pmfEntropyBase 2 μ := by
        rw [entropyRVBits_eq_pmfEntropyBase_two, hm₀]
      linarith
    linarith
  rw [← hr_eq]
  exact csInf_le hbdd ⟨k, hk, q', hmarg', hmarkov', rfl⟩

/-- Symmetric `sInf` bound for `nairExtensionTermV`: any `[Fintype ι]` `[Nonempty ι]` Markov
distribution `q` satisfying `q.map Prod.fst = μ` and `IsMarkovAuxiliaryYZ q` satisfies
`nairExtensionTermV μ ≤ H_2(X ⊕ Y | V) - H_2(X, Z | V)`. -/
theorem nairExtensionTermV_le {Z ι : Type*} [Fintype Z] [Fintype ι] [Nonempty ι]
    (μ : PMF (Bool × Z × Bool)) (q : PMF ((Bool × Z × Bool) × ι))
    (hmarg : q.map Prod.fst = μ) (hmarkov : IsMarkovAuxiliaryYZ q) :
    nairExtensionTermV μ ≤
      condEntropyRVBits q (fun p ↦ sourceXor p.1) Prod.snd -
        condEntropyRVBits q (fun p ↦ (sourceX p.1, sourceZ p.1)) Prod.snd := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let k := Fintype.card ι
  have hk : 0 < k := Fintype.card_pos
  let q' : PMF ((Bool × Z × Bool) × Fin k) := q.map fun p ↦ (p.1, e p.2)
  have hmarg' : q'.map Prod.fst = μ := by
    rw [PMF.map_comp]; exact hmarg
  have hmarkov' : IsMarkovAuxiliaryYZ q' := by
    rw [isMarkovAuxiliaryYZ_iff] at hmarkov ⊢
    have h1 := entropyRVBits_map_snd_equiv q e (fun ω ↦ (sourceY ω, sourceZ ω))
    have h1' : entropyRVBits q' (fun p ↦ (p.2, (sourceY p.1, sourceZ p.1))) =
        entropyRVBits q (fun x ↦ (x.2, (sourceY x.1, sourceZ x.1))) := by
      rw [entropyRVBits_prod_comm q', h1, entropyRVBits_prod_comm q]
    have h2 : entropyRVBits q' (fun p ↦ (sourceY p.1, sourceZ p.1)) =
        entropyRVBits q (fun x ↦ (sourceY x.1, sourceZ x.1)) := by
      rw [entropyRVBits_def, entropyRVBits_def, PMF.map_comp]; rfl
    have h3 : entropyRVBits q' (fun p ↦ (sourceX p.1, (sourceY p.1, sourceZ p.1))) =
        entropyRVBits q (fun x ↦ (sourceX x.1, (sourceY x.1, sourceZ x.1))) := by
      rw [entropyRVBits_def, entropyRVBits_def, PMF.map_comp]; rfl
    have h4 := entropyRVBits_map_snd_equiv_triple q e sourceX (fun ω ↦ (sourceY ω, sourceZ ω))
    rw [condMutualInfoRVBits_def, condEntropyRVBits_eq_sub, condEntropyRVBits_eq_sub,
      condEntropyRVBits_eq_sub] at hmarkov ⊢
    rw [h1', h2, h3, h4]
    exact hmarkov
  have hr_eq : condEntropyRVBits q' (fun p ↦ sourceXor p.1) Prod.snd -
        condEntropyRVBits q' (fun p ↦ (sourceX p.1, sourceZ p.1)) Prod.snd =
      condEntropyRVBits q (fun p ↦ sourceXor p.1) Prod.snd -
        condEntropyRVBits q (fun p ↦ (sourceX p.1, sourceZ p.1)) Prod.snd := by
    have h1 := entropyRVBits_map_snd_equiv q e sourceXor
    have h2 : entropyRVBits q' Prod.snd = entropyRVBits q Prod.snd := by
      rw [entropyRVBits_def, PMF.map_comp, ← entropyRVBits_def]
      exact entropyRVBits_eq_of_eq_iff q _ _ fun _ _ _ _ ↦ e.apply_eq_iff_eq
    have h3 := entropyRVBits_map_snd_equiv q e (fun ω ↦ (sourceX ω, sourceZ ω))
    rw [condEntropyRVBits_eq_sub, condEntropyRVBits_eq_sub, condEntropyRVBits_eq_sub,
      condEntropyRVBits_eq_sub, h1, h2, h3]
  have hbdd : BddBelow { r : ℝ | ∃ (k : ℕ) (_ : 0 < k) (q : PMF ((Bool × Z × Bool) × Fin k)),
      q.map Prod.fst = μ ∧ IsMarkovAuxiliaryYZ q ∧
        r = condEntropyRVBits q (fun p ↦ sourceXor p.1) Prod.snd -
              condEntropyRVBits q (fun p ↦ (sourceX p.1, sourceZ p.1)) Prod.snd } := by
    refine ⟨-(pmfEntropyBase 2 μ), ?_⟩
    rintro r ⟨k₀, _, q₀, hm₀, _, rfl⟩
    have hnonneg : 0 ≤ condEntropyRVBits q₀ (fun p ↦ sourceXor p.1) Prod.snd :=
      condEntropyRVBits_nonneg _ _ _
    have hupper : condEntropyRVBits q₀ (fun p ↦ (sourceX p.1, sourceZ p.1)) Prod.snd ≤
        pmfEntropyBase 2 μ := by
      have h1 := condEntropyRVBits_le_entropyRVBits q₀
        (fun p ↦ (sourceX p.1, sourceZ p.1)) Prod.snd
      have h2 : entropyRVBits q₀ (fun p ↦ (sourceX p.1, sourceZ p.1)) ≤
          entropyRVBits q₀ Prod.fst :=
        entropyRVBits_comp_le q₀ (fun ω ↦ (sourceX ω, sourceZ ω)) Prod.fst
      have h3 : entropyRVBits q₀ Prod.fst = pmfEntropyBase 2 μ := by
        rw [entropyRVBits_eq_pmfEntropyBase_two, hm₀]
      linarith
    linarith
  rw [← hr_eq]
  exact csInf_le hbdd ⟨k, hk, q', hmarg', hmarkov', rfl⟩

/-- Symmetry between `nairExtensionTermU` and `nairExtensionTermV` under swapping $X$ and $Y$. -/
theorem nairExtensionTermV_eq_swap {Z : Type*} [Fintype Z] (μ : PMF (Bool × Z × Bool)) :
    nairExtensionTermV μ = nairExtensionTermU (μ.map swapSourceTriple) := by
  have hset : { r : ℝ | ∃ (k : ℕ) (_ : 0 < k) (q : PMF ((Bool × Z × Bool) × Fin k)),
        q.map Prod.fst = μ ∧ IsMarkovAuxiliaryYZ q ∧
          r = condEntropyRVBits q (fun p ↦ sourceXor p.1) Prod.snd -
                condEntropyRVBits q (fun p ↦ (sourceX p.1, sourceZ p.1)) Prod.snd } =
      { r : ℝ | ∃ (k : ℕ) (_ : 0 < k) (q : PMF ((Bool × Z × Bool) × Fin k)),
        q.map Prod.fst = μ.map swapSourceTriple ∧ IsMarkovAuxiliaryXZ q ∧
          r = condEntropyRVBits q (fun p ↦ sourceXor p.1) Prod.snd -
                condEntropyRVBits q (fun p ↦ (sourceY p.1, sourceZ p.1)) Prod.snd } := by
    ext r
    constructor
    · rintro ⟨k, hk, q, hm, hmk, rfl⟩
      let q' : PMF ((Bool × Z × Bool) × Fin k) := q.map fun p ↦ (swapSourceTriple p.1, p.2)
      refine ⟨k, hk, q', ?_, ?_, ?_⟩
      · rw [PMF.map_comp, ← hm, PMF.map_comp]; rfl
      · have hswap : q'.map (fun p ↦ (swapSourceTriple p.1, p.2)) = q := by
          rw [PMF.map_comp]
          have hid : ((fun p : (Bool × Z × Bool) × Fin k ↦ (swapSourceTriple p.1, p.2)) ∘
              fun p ↦ (swapSourceTriple p.1, p.2)) = id := by
            ext ⟨ω, i⟩ <;> simp
          rw [hid, PMF.map_id]
        rw [← isMarkovAuxiliaryYZ_map_swap q']
        simpa [hswap] using hmk
      · have hx1 : condEntropyRVBits q' (fun p ↦ sourceXor p.1) Prod.snd =
            condEntropyRVBits q (fun p ↦ sourceXor p.1) Prod.snd := by
          rw [condEntropyRVBits_eq_sub, condEntropyRVBits_eq_sub, entropyRVBits_def,
            entropyRVBits_def, entropyRVBits_def, entropyRVBits_def, PMF.map_comp,
            PMF.map_comp]
          have hf1 : (fun p : (Bool × Z × Bool) × Fin k ↦ (sourceXor p.1, p.2)) ∘
              (fun p : (Bool × Z × Bool) × Fin k ↦ (swapSourceTriple p.1, p.2)) =
              fun p ↦ (sourceXor p.1, p.2) := by
            ext ⟨⟨x, z, y⟩, i⟩
            · simp [sourceXor_apply, swapSourceTriple, Bool.bne_eq_xor, Bool.xor_comm]
            · rfl
          rw [hf1]; rfl
        have hx2 : condEntropyRVBits q' (fun p ↦ (sourceY p.1, sourceZ p.1)) Prod.snd =
            condEntropyRVBits q (fun p ↦ (sourceX p.1, sourceZ p.1)) Prod.snd := by
          simp only [condEntropyRVBits_eq_sub, entropyRVBits_def, q', PMF.map_comp]; rfl
        rw [hx1, hx2]
    · rintro ⟨k, hk, q, hm, hmk, rfl⟩
      let q' : PMF ((Bool × Z × Bool) × Fin k) := q.map fun p ↦ (swapSourceTriple p.1, p.2)
      refine ⟨k, hk, q', ?_, ?_, ?_⟩
      · have hm' : q'.map Prod.fst = (q.map Prod.fst).map swapSourceTriple := by
          rw [PMF.map_comp, PMF.map_comp]; rfl
        rw [hm', hm, PMF.map_comp, swapSourceTriple_involutive.comp_self, PMF.map_id]
      · exact (isMarkovAuxiliaryYZ_map_swap q).2 hmk
      · have hx1 : condEntropyRVBits q' (fun p ↦ sourceXor p.1) Prod.snd =
            condEntropyRVBits q (fun p ↦ sourceXor p.1) Prod.snd := by
          rw [condEntropyRVBits_eq_sub, condEntropyRVBits_eq_sub, entropyRVBits_def,
            entropyRVBits_def, entropyRVBits_def, entropyRVBits_def, PMF.map_comp,
            PMF.map_comp]
          have hf1 : (fun p : (Bool × Z × Bool) × Fin k ↦ (sourceXor p.1, p.2)) ∘
              (fun p : (Bool × Z × Bool) × Fin k ↦ (swapSourceTriple p.1, p.2)) =
              fun p ↦ (sourceXor p.1, p.2) := by
            ext ⟨⟨x, z, y⟩, i⟩
            · simp [sourceXor_apply, swapSourceTriple, Bool.bne_eq_xor, Bool.xor_comm]
            · rfl
          rw [hf1]; rfl
        have hx2 : condEntropyRVBits q' (fun p ↦ (sourceX p.1, sourceZ p.1)) Prod.snd =
            condEntropyRVBits q (fun p ↦ (sourceY p.1, sourceZ p.1)) Prod.snd := by
          simp only [condEntropyRVBits_eq_sub, entropyRVBits_def, q', PMF.map_comp]; rfl
        rw [hx1, hx2]
  rw [nairExtensionTermV_def, nairExtensionTermU_def, hset]

/-- Swapping $X$ and $Y$ preserves `nairExtensionBound`. -/
theorem nairExtensionBound_map_swap {Z : Type*} [Fintype Z] (μ : PMF (Bool × Z × Bool)) :
    nairExtensionBound (μ.map swapSourceTriple) = nairExtensionBound μ := by
  have hx : condEntropyRVBits (μ.map swapSourceTriple) sourceX sourceZ =
      condEntropyRVBits μ sourceY sourceZ := by
    simp only [condEntropyRVBits_eq_sub, entropyRVBits_def, PMF.map_comp]; rfl
  have hy : condEntropyRVBits (μ.map swapSourceTriple) sourceY sourceZ =
      condEntropyRVBits μ sourceX sourceZ := by
    simp only [condEntropyRVBits_eq_sub, entropyRVBits_def, PMF.map_comp]; rfl
  have hz : entropyRVBits (μ.map swapSourceTriple) sourceZ = entropyRVBits μ sourceZ := by
    simp only [entropyRVBits_def, PMF.map_comp]; rfl
  have hU : nairExtensionTermU (μ.map swapSourceTriple) = nairExtensionTermV μ :=
    (nairExtensionTermV_eq_swap μ).symm
  have hV : nairExtensionTermV (μ.map swapSourceTriple) = nairExtensionTermU μ := by
    rw [nairExtensionTermV_eq_swap, PMF.map_comp, swapSourceTriple_involutive.comp_self,
      PMF.map_id]
  rw [nairExtensionBound_def, nairExtensionBound_def, hx, hy, hz, hU, hV, max_comm]
  ring

end NairWangDef

/-! ### Csiszár hybrid sum identity and proof of Proposition 1 (``) -/

section NairWangProof

/-- Prefix slice $u_{<k}$ of a length-$n$ vector, padded with `none` at indices $\ge k$. -/
def prefixSlice {α : Type*} {n : ℕ} (u : Fin n → α) (k : ℕ) : Fin n → Option α :=
  fun j ↦ if j.val < k then some (u j) else none

/-- Suffix slice $v_{\ge k}$ of a length-$n$ vector, padded with `none` at indices $< k$. -/
def suffixSlice {α : Type*} {n : ℕ} (v : Fin n → α) (k : ℕ) : Fin n → Option α :=
  fun j ↦ if k ≤ j.val then some (v j) else none

private lemma prefixSlice_zero {α : Type*} {n : ℕ} (u : Fin n → α) :
    prefixSlice u 0 = fun _ ↦ none := by
  ext j; simp [prefixSlice]

private lemma prefixSlice_full {α : Type*} {n : ℕ} (u : Fin n → α) :
    prefixSlice u n = fun j ↦ some (u j) := by
  ext j; simp [prefixSlice, j.isLt]

private lemma suffixSlice_zero {α : Type*} {n : ℕ} (v : Fin n → α) :
    suffixSlice v 0 = fun j ↦ some (v j) := by
  ext j; simp [suffixSlice]

private lemma suffixSlice_full {α : Type*} {n : ℕ} (v : Fin n → α) :
    suffixSlice v n = fun _ ↦ none := by
  ext j
  have h : ¬ n ≤ j.val := Nat.not_le_of_lt j.isLt
  simp [suffixSlice, h]

private lemma prefixSlice_succ_eq_iff {α : Type*} {n : ℕ} (i : Fin n)
    (u₁ u₂ : Fin n → α) :
    prefixSlice u₁ (i.val + 1) = prefixSlice u₂ (i.val + 1) ↔
      prefixSlice u₁ i.val = prefixSlice u₂ i.val ∧ u₁ i = u₂ i := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · funext j
      have hj := congrFun h j
      by_cases hlt : j.val < i.val
      · simpa [prefixSlice, hlt, Nat.lt_succ_of_lt hlt] using hj
      · simp [prefixSlice, hlt]
    · simpa [prefixSlice, Nat.lt_succ_self i.val] using congrFun h i
  · rintro ⟨hp, hi⟩
    funext j
    rcases lt_trichotomy j.val i.val with hlt | heq | hgt
    · simpa [prefixSlice, hlt, Nat.lt_succ_of_lt hlt] using congrFun hp j
    · obtain rfl : j = i := Fin.ext heq
      simp [prefixSlice, Nat.lt_succ_self j.val, hi]
    · have h1 : ¬ j.val < i.val + 1 := by omega
      simp [prefixSlice, h1]

private lemma suffixSlice_eq_iff {α : Type*} {n : ℕ} (i : Fin n)
    (v₁ v₂ : Fin n → α) :
    suffixSlice v₁ i.val = suffixSlice v₂ i.val ↔
      v₁ i = v₂ i ∧ suffixSlice v₁ (i.val + 1) = suffixSlice v₂ (i.val + 1) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa [suffixSlice] using congrFun h i
    · funext j
      have hj := congrFun h j
      by_cases hle : i.val + 1 ≤ j.val
      · simpa [suffixSlice, hle, Nat.le_of_succ_le hle] using hj
      · simp [suffixSlice, hle]
  · rintro ⟨hi, hs⟩
    funext j
    rcases lt_trichotomy j.val i.val with hlt | heq | hgt
    · have h1 : ¬ i.val ≤ j.val := by omega
      simp [suffixSlice, h1]
    · obtain rfl : j = i := Fin.ext heq
      simp [suffixSlice, hi]
    · simpa [suffixSlice, hgt.le, hgt] using congrFun hs j

/-- **Csiszár hybrid sum identity (base $2$)**: for any finite `PMF` $p$, side information
$M : \Omega \to \Gamma$, and vector sequences $A : \Omega \to (\mathrm{Fin}\,n \to \alpha)$ and
$B : \Omega \to (\mathrm{Fin}\,n \to \beta)$,
$$H_2(A \mid M) - H_2(B \mid M) = \sum_{i : \mathrm{Fin}\,n}
  \Bigl(H_2\bigl(A_i \bigm| M, A_{<i}, B_{>i}\bigr) -
        H_2\bigl(B_i \bigm| M, A_{<i}, B_{>i}\bigr)\Bigr).$$ -/
theorem condEntropyRVBits_sub_eq_sum_hybrid {Ω Γ α β : Type*}
    [Fintype Γ] [Fintype α] [Fintype β] {n : ℕ} (p : PMF Ω)
    (M : Ω → Γ) (A : Ω → (Fin n → α)) (B : Ω → (Fin n → β)) :
    condEntropyRVBits p A M - condEntropyRVBits p B M =
      ∑ i : Fin n,
        (condEntropyRVBits p (fun ω ↦ A ω i)
            (fun ω ↦ (M ω, prefixSlice (A ω) i.val, suffixSlice (B ω) (i.val + 1))) -
         condEntropyRVBits p (fun ω ↦ B ω i)
            (fun ω ↦ (M ω, prefixSlice (A ω) i.val, suffixSlice (B ω) (i.val + 1)))) := by
  have htelescope : ∀ i : Fin n,
      condEntropyRVBits p (fun ω ↦ A ω i)
          (fun ω ↦ (M ω, prefixSlice (A ω) i.val, suffixSlice (B ω) (i.val + 1))) -
        condEntropyRVBits p (fun ω ↦ B ω i)
          (fun ω ↦ (M ω, prefixSlice (A ω) i.val, suffixSlice (B ω) (i.val + 1))) =
      entropyRVBits p
          (fun ω ↦ (M ω, prefixSlice (A ω) (i.val + 1), suffixSlice (B ω) (i.val + 1))) -
        entropyRVBits p (fun ω ↦ (M ω, prefixSlice (A ω) i.val, suffixSlice (B ω) i.val)) := by
    intro i
    simp only [condEntropyRVBits_eq_sub]
    have hA_ent : entropyRVBits p
        (fun ω ↦ (A ω i, (M ω, prefixSlice (A ω) i.val, suffixSlice (B ω) (i.val + 1)))) =
        entropyRVBits p
          (fun ω ↦ (M ω, prefixSlice (A ω) (i.val + 1), suffixSlice (B ω) (i.val + 1))) := by
      refine entropyRVBits_eq_of_eq_iff p _ _ fun ω₁ _ ω₂ _ ↦ ?_
      simp only [Prod.ext_iff, prefixSlice_succ_eq_iff]; tauto
    have hB_ent : entropyRVBits p
        (fun ω ↦ (B ω i, (M ω, prefixSlice (A ω) i.val, suffixSlice (B ω) (i.val + 1)))) =
        entropyRVBits p
          (fun ω ↦ (M ω, prefixSlice (A ω) i.val, suffixSlice (B ω) i.val)) := by
      refine entropyRVBits_eq_of_eq_iff p _ _ fun ω₁ _ ω₂ _ ↦ ?_
      simp only [Prod.ext_iff, suffixSlice_eq_iff]; tauto
    rw [hA_ent, hB_ent]; ring
  simp_rw [htelescope]
  let f : ℕ → ℝ := fun k ↦
    entropyRVBits p (fun ω ↦ (M ω, prefixSlice (A ω) k, suffixSlice (B ω) k))
  have hsum : ∑ i : Fin n, (f (i.val + 1) - f i.val) = f n - f 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ f (k + 1) - f k) n, Finset.sum_range_sub]
  change _ = ∑ i : Fin n, (f (i.val + 1) - f i.val)
  rw [hsum]
  have hf_n : f n = entropyRVBits p (fun ω ↦ (A ω, M ω)) := by
    refine entropyRVBits_eq_of_eq_iff p _ _ fun ω₁ _ ω₂ _ ↦ ?_
    simp only [prefixSlice_full, suffixSlice_full, Prod.ext_iff, funext_iff, Option.some.injEq]
    tauto
  have hf_0 : f 0 = entropyRVBits p (fun ω ↦ (B ω, M ω)) := by
    refine entropyRVBits_eq_of_eq_iff p _ _ fun ω₁ _ ω₂ _ ↦ ?_
    simp only [prefixSlice_zero, suffixSlice_zero, Prod.ext_iff, funext_iff, Option.some.injEq]
    tauto
  rw [condEntropyRVBits_eq_sub, condEntropyRVBits_eq_sub, hf_n, hf_0]
  ring

/-- For any zero-error coding scheme `S` and Markov source `μ`, conditioned on
$(\mathbf{Y}, \mathbf{Z})$, the message $M_1$ uniquely determines $\mathbf{X}$ on the support of
$\mu^{\otimes n}$, hence $H_2(M_1 \mid \mathbf{Y}, \mathbf{Z}) = n H_2(X \mid Z)$. -/
theorem condEntropy_msg₁_given_blockY_blockZ_eq {Z : Type*} [Fintype Z]
    {μ : PMF (Bool × Z × Bool)} (hμ : IsMarkovChainSource μ) {n : ℕ}
    (S : XorCodingScheme Z n) (hS : IsZeroErrorXorScheme μ S) :
    condEntropyRVBits (blockSourcePMF μ n) S.rv₁ (fun ω ↦ (blockY ω, blockZ ω)) =
      (n : ℝ) * condEntropyRVBits μ sourceX sourceZ := by
  let p := blockSourcePMF μ n
  have hdet_M1 : ∀ ω₁ ∈ p.support, ∀ ω₂ ∈ p.support,
      (blockX ω₁, blockY ω₁, blockZ ω₁) = (blockX ω₂, blockY ω₂, blockZ ω₂) →
        S.rv₁ ω₁ = S.rv₁ ω₂ := fun ω₁ _ ω₂ _ h ↦ by
    have hx : blockX ω₁ = blockX ω₂ := congrArg Prod.fst h
    have hz : blockZ ω₁ = blockZ ω₂ := congrArg (fun t ↦ t.2.2) h
    simp [XorCodingScheme.rv₁_apply, hx, hz]
  have hdet_X : ∀ ω₁ ∈ p.support, ∀ ω₂ ∈ p.support,
      (S.rv₁ ω₁, (blockY ω₁, blockZ ω₁)) = (S.rv₁ ω₂, (blockY ω₂, blockZ ω₂)) →
        blockX ω₁ = blockX ω₂ := by
    intro ω₁ hω₁ ω₂ hω₂ hMYZ
    have hM1 : S.rv₁ ω₁ = S.rv₁ ω₂ := congrArg Prod.fst hMYZ
    have hY : blockY ω₁ = blockY ω₂ := congrArg (fun t ↦ t.2.1) hMYZ
    have hZ : blockZ ω₁ = blockZ ω₂ := congrArg (fun t ↦ t.2.2) hMYZ
    have hM2 : S.rv₂ ω₁ = S.rv₂ ω₂ := by simp [XorCodingScheme.rv₂_apply, hY, hZ]
    have hxor : blockXor ω₁ = blockXor ω₂ := by
      have hS' := (isZeroErrorXorScheme_iff μ S).1 hS
      rw [← hS' ω₁ hω₁, ← hS' ω₂ hω₂, hM1, hM2]
    have hxor' : vecXor (blockX ω₁) (blockY ω₂) = vecXor (blockX ω₂) (blockY ω₂) := by
      ext i
      have hi := congrFun hxor i
      have hyi := congrFun hY i
      simp only [blockXor_apply, blockY_apply] at hi hyi
      simp only [vecXor_apply, blockX_apply, blockY_apply]
      simpa [hyi] using hi
    exact vecXor_left_inj.1 hxor'
  have h1 : condEntropyRVBits p (fun ω ↦ (S.rv₁ ω, blockX ω)) (fun ω ↦ (blockY ω, blockZ ω)) =
      condEntropyRVBits p S.rv₁ (fun ω ↦ (blockY ω, blockZ ω)) := by
    rw [condEntropyRVBits_prod_right]
    have h0 : condEntropyRVBits p blockX (fun ω ↦ (S.rv₁ ω, (blockY ω, blockZ ω))) = 0 :=
      (condEntropyRVBits_eq_zero_iff p _ _).2 hdet_X
    linarith
  have h2 : condEntropyRVBits p (fun ω ↦ (S.rv₁ ω, blockX ω)) (fun ω ↦ (blockY ω, blockZ ω)) =
      condEntropyRVBits p blockX (fun ω ↦ (blockY ω, blockZ ω)) := by
    have hcomm : condEntropyRVBits p (fun ω ↦ (S.rv₁ ω, blockX ω))
        (fun ω ↦ (blockY ω, blockZ ω)) =
        condEntropyRVBits p (fun ω ↦ (blockX ω, S.rv₁ ω)) (fun ω ↦ (blockY ω, blockZ ω)) := by
      simp only [condEntropyRVBits_eq_sub]
      congr 1
      exact entropyRVBits_eq_of_eq_iff p _ _ fun _ _ _ _ ↦ by
        simp only [Prod.ext_iff]; tauto
    rw [hcomm]
    refine condEntropyRVBits_prod_det_left p blockX (fun ω ↦ (blockY ω, blockZ ω))
      fun ω₁ h₁ ω₂ h₂ hx hyz ↦ hdet_M1 ω₁ h₁ ω₂ h₂ (Prod.ext hx hyz)
  have h3 : condEntropyRVBits p blockX (fun ω ↦ (blockY ω, blockZ ω)) =
      (n : ℝ) * condEntropyRVBits μ sourceX sourceZ := by
    have hxy := hμ.condEntropy_blockXY_given_blockZ n
    have hchain := condEntropyRVBits_prod_left p blockX blockY blockZ
    rw [hxy, condEntropyRVBits_blockY_blockZ] at hchain
    linarith
  linarith

private def sliceAuxU {Z : Type*} {n : ℕ} (S : XorCodingScheme Z n)
    (i : Fin n) (ω : Fin n → (Bool × Z × Bool)) :
    (Fin S.L₁ × (Fin n → Option Bool) × (Fin n → Option (Bool × Z))) :=
  (S.rv₁ ω,
    prefixSlice (blockXor ω) i.val,
    suffixSlice (fun j ↦ (sourceY (ω j), sourceZ (ω j))) (i.val + 1))

private def sliceChannelXZ {Z : Type*} {n : ℕ} (S : XorCodingScheme Z n)
    (i : Fin n) (μ : PMF (Bool × Z × Bool)) :
    PMF ((Bool × Z × Bool) ×
      (Fin S.L₁ × (Fin n → Option Bool) × (Fin n → Option (Bool × Z)))) :=
  (blockSourcePMF μ n).map fun ω ↦ (ω i, sliceAuxU S i ω)

private lemma sliceAuxU_indep_yi {Z : Type*} {n : ℕ} (S : XorCodingScheme Z n)
    (i : Fin n) (ω : Fin n → (Bool × Z × Bool)) (y' : Bool) :
    sliceAuxU S i (Function.update ω i ((ω i).1, (ω i).2.1, y')) = sliceAuxU S i ω := by
  let ω' := Function.update ω i ((ω i).1, (ω i).2.1, y')
  have hXZ : blockX ω' = blockX ω ∧ blockZ ω' = blockZ ω := by
    constructor <;> ext j <;> by_cases hj : j = i <;> simp [ω', hj]
  have hm1 : S.rv₁ ω' = S.rv₁ ω := by
    simp [XorCodingScheme.rv₁_apply, hXZ.1, hXZ.2]
  have hpre : prefixSlice (blockXor ω') i.val = prefixSlice (blockXor ω) i.val := by
    ext j
    by_cases hlt : j.val < i.val
    · have hne : j ≠ i := fun h ↦ by subst h; exact Nat.lt_irrefl _ hlt
      simp [prefixSlice, hlt, blockXor_apply, ω', hne]
    · simp [prefixSlice, hlt]
  have hsuf : suffixSlice (fun j ↦ (sourceY (ω' j), sourceZ (ω' j))) (i.val + 1) =
      suffixSlice (fun j ↦ (sourceY (ω j), sourceZ (ω j))) (i.val + 1) := by
    ext j
    by_cases hle : i.val + 1 ≤ j.val
    · have hne : j ≠ i := fun h ↦ by subst h; omega
      simp [suffixSlice, hle, ω', hne]
    · simp [suffixSlice, hle]
  exact Prod.ext hm1 (Prod.ext hpre hsuf)

private def splitCoordEquiv {α : Type*} {n : ℕ} (i : Fin n) :
    (Fin n → α) ≃ α × ({ j : Fin n // j ≠ i } → α) where
  toFun ω := (ω i, fun j ↦ ω j.1)
  invFun x j := if h : j = i then x.1 else x.2 ⟨j, h⟩
  left_inv ω := by
    funext j; by_cases h : j = i
    · subst h; simp
    · simp [h]
  right_inv x := by
    refine Prod.ext (by simp) ?_
    funext j; simp [j.2]

private lemma blockSourcePMF_split_apply {Z : Type*} {n : ℕ} (i : Fin n)
    (μ : PMF (Bool × Z × Bool)) (x₀ : Bool × Z × Bool)
    (g : { j : Fin n // j ≠ i } → (Bool × Z × Bool)) :
    blockSourcePMF μ n ((splitCoordEquiv i).symm (x₀, g)) =
      μ x₀ * (PMF.pi fun _ : { j : Fin n // j ≠ i } ↦ μ) g := by
  rw [blockSourcePMF_apply]
  have hs : (Finset.univ : Finset (Fin n)) =
      insert i (Finset.image Subtype.val (Finset.univ : Finset { j : Fin n // j ≠ i })) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and,
      Subtype.exists, ne_eq]
    constructor
    · intro _; rcases eq_or_ne j i with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr ⟨j, hne, rfl⟩
    · intro _; trivial
  have hni : i ∉ Finset.image Subtype.val (Finset.univ : Finset { j : Fin n // j ≠ i }) := by simp
  conv_lhs => rw [hs, Finset.prod_insert hni]
  rw [Finset.prod_image (fun a _ b _ h ↦ Subtype.ext h)]
  congr 1
  · simp [splitCoordEquiv]
  · rw [PMF.pi_apply]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [splitCoordEquiv, j.2]

private def sliceKernelXZ {Z : Type*} {n : ℕ} (S : XorCodingScheme Z n)
    (i : Fin n) (μ : PMF (Bool × Z × Bool)) :
    Bool × Z → PMF (Fin S.L₁ × (Fin n → Option Bool) × (Fin n → Option (Bool × Z))) :=
  fun xz ↦ (PMF.pi fun _ : { j : Fin n // j ≠ i } ↦ μ).map fun g ↦
    sliceAuxU S i ((splitCoordEquiv i).symm ((xz.1, xz.2, false), g))

private lemma sliceChannelXZ_eq_auxiliaryChannelXZ {Z : Type*} {n : ℕ}
    (S : XorCodingScheme Z n) (i : Fin n) (μ : PMF (Bool × Z × Bool)) :
    sliceChannelXZ S i μ = AuxiliaryChannelXZ μ (sliceKernelXZ S i μ) := by
  classical
  ext ⟨⟨x, z, y⟩, u⟩
  let e := (splitCoordEquiv (α := Bool × Z × Bool) i)
  let q_rest : PMF ({ j : Fin n // j ≠ i } → (Bool × Z × Bool)) := PMF.pi fun _ ↦ μ
  have hg_const : ∀ g,
      sliceAuxU S i (e.symm ((x, z, y), g)) = sliceAuxU S i (e.symm ((x, z, false), g)) := by
    intro g
    have hupd : e.symm ((x, z, y), g) =
        Function.update (e.symm ((x, z, false), g)) i (x, z, y) := by
      funext j; by_cases hj : j = i
      · subst hj; simp [e, splitCoordEquiv]
      · simp [e, splitCoordEquiv, hj]
    have h0 : (e.symm ((x, z, false), g) i).1 = x := by simp [e, splitCoordEquiv]
    have h1 : (e.symm ((x, z, false), g) i).2.1 = z := by simp [e, splitCoordEquiv]
    have hindep := sliceAuxU_indep_yi S i (e.symm ((x, z, false), g)) y
    rwa [h0, h1, ← hupd] at hindep
  rw [sliceChannelXZ, PMF.map_apply, ← e.symm.tsum_eq, _root_.tsum_prod', tsum_eq_single (x, z, y)]
  · have hsum : (∑' g, if ((x, z, y), u) = (e.symm ((x, z, y), g) i,
          sliceAuxU S i (e.symm ((x, z, y), g))) then
          blockSourcePMF μ n (e.symm ((x, z, y), g)) else 0) =
        ∑' g, μ (x, z, y) *
          (if u = sliceAuxU S i (e.symm ((x, z, false), g)) then q_rest g else 0) := by
      refine tsum_congr fun g ↦ ?_
      have hi : e.symm ((x, z, y), g) i = (x, z, y) := by simp [e, splitCoordEquiv]
      rw [hi, blockSourcePMF_split_apply i μ (x, z, y) g, hg_const g]
      change (if ((x, z, y), u) = ((x, z, y), sliceAuxU S i (e.symm ((x, z, false), g))) then
          μ (x, z, y) * q_rest g else 0) = _
      by_cases hu : u = sliceAuxU S i (e.symm ((x, z, false), g))
      · simp only [hu, ↓reduceIte]
      · simp only [hu, ↓reduceIte, Prod.mk.injEq, true_and, mul_zero]
    trans ∑' g, μ (x, z, y) *
        (if u = sliceAuxU S i (e.symm ((x, z, false), g)) then q_rest g else 0)
    · refine (tsum_congr fun g ↦ ?_).trans hsum
      congr 1
    · rw [ENNReal.tsum_mul_left, AuxiliaryChannelXZ_apply, sliceKernelXZ, PMF.map_apply]
      congr 1
      refine tsum_congr fun g ↦ by congr 1
  · intro x₀ hne
    refine tsum_eq_zero_iff.2 fun g ↦ ?_
    have hi : e.symm (x₀, g) i = x₀ := by simp [e, splitCoordEquiv]
    have hne' : ((x, z, y), u) ≠ (e.symm (x₀, g) i, sliceAuxU S i (e.symm (x₀, g))) := by
      rw [hi]; intro hp; exact hne (congrArg Prod.fst hp).symm
    simp [hne']

private lemma sliceChannelXZ_map_fst {Z : Type*} {n : ℕ} (S : XorCodingScheme Z n)
    (i : Fin n) (μ : PMF (Bool × Z × Bool)) :
    (sliceChannelXZ S i μ).map Prod.fst = μ := by
  rw [sliceChannelXZ_eq_auxiliaryChannelXZ]
  exact auxiliaryChannelXZ_map_fst μ (sliceKernelXZ S i μ)

private lemma isMarkovAuxiliaryXZ_sliceChannelXZ {Z : Type*} [Fintype Z] {n : ℕ}
    (S : XorCodingScheme Z n) (i : Fin n) (μ : PMF (Bool × Z × Bool)) :
    IsMarkovAuxiliaryXZ (sliceChannelXZ S i μ) := by
  rw [sliceChannelXZ_eq_auxiliaryChannelXZ]
  exact isMarkovAuxiliaryXZ_auxiliaryChannelXZ μ (sliceKernelXZ S i μ)

/-- Swapping $X$ and $Y$ in a coding scheme `S` gives a zero-error scheme for
`μ.map swapSourceTriple`. -/
def swapXorCodingScheme {Z : Type*} {n : ℕ} (S : XorCodingScheme Z n) : XorCodingScheme Z n where
  L₁ := S.L₂
  hL₁ := S.hL₂
  L₂ := S.L₁
  hL₂ := S.hL₁
  msg₁ := S.msg₂
  msg₂ := S.msg₁
  code₁ := S.code₂
  hcode₁ := S.hcode₂
  code₂ := S.code₁
  hcode₂ := S.hcode₁
  dec := fun m₂ m₁ ↦ S.dec m₁ m₂

lemma isZeroErrorXorScheme_swap {Z : Type*} {n : ℕ} {μ : PMF (Bool × Z × Bool)}
    {S : XorCodingScheme Z n} (hS : IsZeroErrorXorScheme μ S) :
    IsZeroErrorXorScheme (μ.map swapSourceTriple) (swapXorCodingScheme S) := by
  rw [isZeroErrorXorScheme_iff] at hS ⊢
  intro ω hω
  rw [support_blockSourcePMF] at hω
  have hω_swap : (fun i : Fin n ↦ swapSourceTriple (ω i)) ∈ (blockSourcePMF μ n).support := by
    rw [support_blockSourcePMF]
    intro i _
    have hi := hω i (Set.mem_univ i)
    rw [PMF.mem_support_map_iff] at hi
    rcases hi with ⟨a, ha, ha_eq⟩
    change swapSourceTriple (ω i) ∈ μ.support
    rwa [← ha_eq, swapSourceTriple_swap]
  have hdec := hS (fun i ↦ swapSourceTriple (ω i)) hω_swap
  have hxor : blockXor (fun i ↦ swapSourceTriple (ω i)) = blockXor ω := by
    ext i
    simp only [blockXor_apply, swapSourceTriple]
    cases (ω i).1 <;> cases (ω i).2.2 <;> rfl
  have hr1 : (swapXorCodingScheme S).rv₁ ω = S.rv₂ (fun i ↦ swapSourceTriple (ω i)) := rfl
  have hr2 : (swapXorCodingScheme S).rv₂ ω = S.rv₁ (fun i ↦ swapSourceTriple (ω i)) := rfl
  rw [hr1, hr2]
  exact hdec.trans hxor

lemma expectedSchemeLength_swap {Z : Type*} {n : ℕ} (μ : PMF (Bool × Z × Bool))
    (S : XorCodingScheme Z n) :
    expectedSchemeLength (μ.map swapSourceTriple) (swapXorCodingScheme S) =
      expectedSchemeLength μ S := by
  have hcomp : blockSourcePMF (μ.map swapSourceTriple) n =
      (blockSourcePMF μ n).map (fun ω (i : Fin n) ↦ swapSourceTriple (ω i)) := by
    rw [blockSourcePMF_map_pi]
    ext ω
    simp [blockSourcePMF_apply, PMF.pi_apply]
  have hmap1 : (blockSourcePMF (μ.map swapSourceTriple) n).map (swapXorCodingScheme S).rv₁ =
      (blockSourcePMF μ n).map S.rv₂ := by
    rw [hcomp, PMF.map_comp]; rfl
  have hmap2 : (blockSourcePMF (μ.map swapSourceTriple) n).map (swapXorCodingScheme S).rv₂ =
      (blockSourcePMF μ n).map S.rv₁ := by
    rw [hcomp, PMF.map_comp]; rfl
  rw [expectedSchemeLength_def, expectedSchemeLength_def, hmap1, hmap2]
  exact add_comm _ _

/-- Half of Proposition 1 (``) with auxiliary variable $U - (X, Z) - Y$:
$n (H_2(X \mid Z) + H_2(Y \mid Z) + H_2(Z) + \mathrm{nairExtensionTermU}\,\mu) \le
\mathbb{E}[l(c_1(M_1)) + l(c_2(M_2))]$. -/
theorem nairExtensionTermU_lower_bound_block {Z : Type*} [Fintype Z]
    {μ : PMF (Bool × Z × Bool)} (hμ : IsMarkovChainSource μ) {n : ℕ}
    (S : XorCodingScheme Z n) (hS : IsZeroErrorXorScheme μ S) :
    (n : ℝ) * (condEntropyRVBits μ sourceX sourceZ + condEntropyRVBits μ sourceY sourceZ +
        entropyRVBits μ sourceZ + nairExtensionTermU μ) ≤
      expectedSchemeLength μ S := by
  let p := blockSourcePMF μ n
  have hlen := add_entropyRVBits_msg_le_expectedSchemeLength μ S
  have hsub : entropyRVBits p S.rvPair ≤ entropyRVBits p S.rv₁ + entropyRVBits p S.rv₂ :=
    entropyRVBits_prod_le_add p S.rv₁ S.rv₂
  have hW_le : entropyRVBits p (fun ω ↦ (S.rv₁ ω, blockXor ω)) ≤ entropyRVBits p S.rvPair := by
    have h0 : condEntropyRVBits p blockXor S.rvPair = 0 :=
      (condEntropyRVBits_eq_zero_iff p blockXor S.rvPair).2 fun ω₁ h₁ ω₂ h₂ hM ↦ by
        have hS' := (isZeroErrorXorScheme_iff μ S).1 hS
        rw [← hS' ω₁ h₁, ← hS' ω₂ h₂]
        exact congrArg (fun q ↦ S.dec q.1 q.2) hM
    have h1 := entropyRVBits_comp_le p Prod.fst (fun ω ↦ ((S.rv₁ ω, blockXor ω), S.rv₂ ω))
    have h2 : entropyRVBits p (fun ω ↦ ((S.rv₁ ω, blockXor ω), S.rv₂ ω)) =
        entropyRVBits p (fun ω ↦ (S.rvPair ω, blockXor ω)) :=
      entropyRVBits_eq_of_eq_iff p _ _ fun _ _ _ _ ↦ by
        simp only [Prod.ext_iff, XorCodingScheme.rvPair_apply]; tauto
    have h3 : entropyRVBits p (fun ω ↦ (S.rvPair ω, blockXor ω)) = entropyRVBits p S.rvPair := by
      rw [entropyRVBits_prod_eq_left, h0, add_zero]
    have hcomp_fst : (Prod.fst ∘ fun ω ↦ ((S.rv₁ ω, blockXor ω), S.rv₂ ω)) =
        fun ω ↦ (S.rv₁ ω, blockXor ω) := rfl
    rw [hcomp_fst] at h1
    linarith
  have hM1W_expand : entropyRVBits p (fun ω ↦ (S.rv₁ ω, blockXor ω)) =
      (n : ℝ) * (condEntropyRVBits μ sourceX sourceZ + condEntropyRVBits μ sourceY sourceZ +
          entropyRVBits μ sourceZ) +
        (condEntropyRVBits p blockXor S.rv₁ -
          condEntropyRVBits p (fun ω ↦ (blockY ω, blockZ ω)) S.rv₁) := by
    have hA := entropyRVBits_prod_eq_left p S.rv₁ blockXor
    have hB := entropyRVBits_prod_eq_left p S.rv₁ (fun ω ↦ (blockY ω, blockZ ω))
    have hC := entropyRVBits_prod_eq_right p S.rv₁ (fun ω ↦ (blockY ω, blockZ ω))
    have hM1YZ := condEntropy_msg₁_given_blockY_blockZ_eq hμ S hS
    have hYZ : entropyRVBits p (fun ω ↦ (blockY ω, blockZ ω)) =
        (n : ℝ) * (condEntropyRVBits μ sourceY sourceZ + entropyRVBits μ sourceZ) := by
      let e : ((Fin n → Bool) × (Fin n → Z)) ≃ (Fin n → Bool × Z) :=
        { toFun := fun ⟨u, v⟩ i ↦ (u i, v i)
          invFun := fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2)
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have he_eq : entropyRVBits p (fun ω ↦ (blockY ω, blockZ ω)) =
          entropyRVBits p (fun ω (i : Fin n) ↦ (sourceY (ω i), sourceZ (ω i))) :=
        (entropyRVBits_comp_of_injective p (fun ω ↦ (blockY ω, blockZ ω)) e.injective).symm
      rw [he_eq, entropyRVBits_block_pi μ n (fun ω ↦ (sourceY ω, sourceZ ω)),
        entropyRVBits_prod_eq_right]
      ring
    linarith
  have h_hyb := condEntropyRVBits_sub_eq_sum_hybrid p S.rv₁ blockXor
    (fun ω (j : Fin n) ↦ (sourceY (ω j), sourceZ (ω j)))
  have h_coord : ∀ i : Fin n,
      nairExtensionTermU μ ≤
        condEntropyRVBits p (fun ω ↦ blockXor ω i)
          (fun ω ↦ (S.rv₁ ω, prefixSlice (blockXor ω) i.val,
            suffixSlice (fun j ↦ (sourceY (ω j), sourceZ (ω j))) (i.val + 1))) -
        condEntropyRVBits p (fun ω ↦ (sourceY (ω i), sourceZ (ω i)))
          (fun ω ↦ (S.rv₁ ω, prefixSlice (blockXor ω) i.val,
            suffixSlice (fun j ↦ (sourceY (ω j), sourceZ (ω j))) (i.val + 1))) := by
    intro i
    have : Nonempty (Fin S.L₁) := ⟨⟨0, S.hL₁⟩⟩
    have hle := nairExtensionTermU_le μ (sliceChannelXZ S i μ)
      (sliceChannelXZ_map_fst S i μ) (isMarkovAuxiliaryXZ_sliceChannelXZ S i μ)
    have hr1 : condEntropyRVBits (sliceChannelXZ S i μ) (fun q ↦ sourceXor q.1) Prod.snd =
        condEntropyRVBits p (fun ω ↦ blockXor ω i)
          (fun ω ↦ (S.rv₁ ω, prefixSlice (blockXor ω) i.val,
            suffixSlice (fun j ↦ (sourceY (ω j), sourceZ (ω j))) (i.val + 1))) := by
      simp only [condEntropyRVBits_eq_sub, entropyRVBits_def, sliceChannelXZ, PMF.map_comp,
        sliceAuxU, p]
      rfl
    have hr2 : condEntropyRVBits (sliceChannelXZ S i μ)
          (fun q ↦ (sourceY q.1, sourceZ q.1)) Prod.snd =
        condEntropyRVBits p (fun ω ↦ (sourceY (ω i), sourceZ (ω i)))
          (fun ω ↦ (S.rv₁ ω, prefixSlice (blockXor ω) i.val,
            suffixSlice (fun j ↦ (sourceY (ω j), sourceZ (ω j))) (i.val + 1))) := by
      simp only [condEntropyRVBits_eq_sub, entropyRVBits_def, sliceChannelXZ, PMF.map_comp,
        sliceAuxU, p]
      rfl
    rwa [← hr1, ← hr2]
  have hYZ_eq : condEntropyRVBits p (fun ω ↦ (blockY ω, blockZ ω)) S.rv₁ =
      condEntropyRVBits p (fun ω (j : Fin n) ↦ (sourceY (ω j), sourceZ (ω j))) S.rv₁ := by
    simp only [condEntropyRVBits_eq_sub]
    congr 1
    exact entropyRVBits_eq_of_eq_iff p _ _ fun _ _ _ _ ↦ by
      simp only [Prod.ext_iff, funext_iff, forall_and]; rfl
  have hsum_le : (n : ℝ) * nairExtensionTermU μ ≤
      condEntropyRVBits p blockXor S.rv₁ -
        condEntropyRVBits p (fun ω ↦ (blockY ω, blockZ ω)) S.rv₁ := by
    have hsum_const : (n : ℝ) * nairExtensionTermU μ = ∑ _ : Fin n, nairExtensionTermU μ := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hsum_const, hYZ_eq, h_hyb]
    exact Finset.sum_le_sum fun i _ ↦ h_coord i
  change entropyRVBits p S.rv₁ + entropyRVBits p S.rv₂ ≤ expectedSchemeLength μ S at hlen
  change entropyRVBits p S.rvPair ≤ entropyRVBits p S.rv₁ + entropyRVBits p S.rv₂ at hsub
  linarith

/-- **Non-asymptotic Proposition 1 (``, lines 98–104)**:
for every zero-error coding scheme `S` on a Markov chain source `μ`,
$n \cdot \mathrm{nairExtensionBound}\,\mu \le \mathbb{E}[l(c_1(M_1)) + l(c_2(M_2))]$. -/
theorem nairExtension_lower_bound_block {Z : Type*} [Fintype Z]
    {μ : PMF (Bool × Z × Bool)} (hμ : IsMarkovChainSource μ) {n : ℕ}
    (S : XorCodingScheme Z n) (hS : IsZeroErrorXorScheme μ S) :
    (n : ℝ) * nairExtensionBound μ ≤ expectedSchemeLength μ S := by
  have hU := nairExtensionTermU_lower_bound_block hμ S hS
  have hV := nairExtensionTermU_lower_bound_block ((isMarkovChainSource_map_swap μ).2 hμ)
    (swapXorCodingScheme S) (isZeroErrorXorScheme_swap hS)
  rw [expectedSchemeLength_swap] at hV
  have hV_eq : condEntropyRVBits (μ.map swapSourceTriple) sourceX sourceZ +
      condEntropyRVBits (μ.map swapSourceTriple) sourceY sourceZ +
      entropyRVBits (μ.map swapSourceTriple) sourceZ +
      nairExtensionTermU (μ.map swapSourceTriple) =
      condEntropyRVBits μ sourceX sourceZ + condEntropyRVBits μ sourceY sourceZ +
        entropyRVBits μ sourceZ + nairExtensionTermV μ := by
    have hx : condEntropyRVBits (μ.map swapSourceTriple) sourceX sourceZ =
        condEntropyRVBits μ sourceY sourceZ := by
      simp only [condEntropyRVBits_eq_sub, entropyRVBits_def, PMF.map_comp]; rfl
    have hy : condEntropyRVBits (μ.map swapSourceTriple) sourceY sourceZ =
        condEntropyRVBits μ sourceX sourceZ := by
      simp only [condEntropyRVBits_eq_sub, entropyRVBits_def, PMF.map_comp]; rfl
    have hz : entropyRVBits (μ.map swapSourceTriple) sourceZ = entropyRVBits μ sourceZ := by
      simp only [entropyRVBits_def, PMF.map_comp]; rfl
    rw [hx, hy, hz, ← nairExtensionTermV_eq_swap]
    ring
  rw [hV_eq] at hV
  rw [nairExtensionBound_def]
  have hmax : (n : ℝ) * (condEntropyRVBits μ sourceX sourceZ +
        condEntropyRVBits μ sourceY sourceZ +
        entropyRVBits μ sourceZ + max (nairExtensionTermU μ) (nairExtensionTermV μ)) =
      max ((n : ℝ) * (condEntropyRVBits μ sourceX sourceZ + condEntropyRVBits μ sourceY sourceZ +
          entropyRVBits μ sourceZ + nairExtensionTermU μ))
        ((n : ℝ) * (condEntropyRVBits μ sourceX sourceZ + condEntropyRVBits μ sourceY sourceZ +
          entropyRVBits μ sourceZ + nairExtensionTermV μ)) := by
    rw [← mul_max_of_nonneg _ _ (Nat.cast_nonneg n), add_max]
  rw [hmax]
  exact max_le hU hV

/-- **Proposition 1 (``, lines 98–104)**:
any achievable zero-error sum-rate $R_1 + R_2$ for a Markov chain source $\mu$ ($X - Z - Y$)
satisfies
$$R_1 + R_2 \ge H_2(X \mid Z) + H_2(Y \mid Z) + H_2(Z) +
  \max\Bigl(\inf_{U - (X, Z) - Y}\bigl(H_2(X \oplus Y \mid U) - H_2(Y, Z \mid U)\bigr),\,
             \inf_{V - (Y, Z) - X}\bigl(H_2(X \oplus Y \mid V) - H_2(X, Z \mid V)\bigr)\Bigr).$$ -/
theorem nairExtension_lower_bound {Z : Type*} [Fintype Z]
    {μ : PMF (Bool × Z × Bool)} (hμ : IsMarkovChainSource μ) {Rsum : ℝ}
    (hR : IsAchievableXorSumRate μ Rsum) :
    nairExtensionBound μ ≤ Rsum := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := (isAchievableXorSumRate_iff μ Rsum).1 hR ε hε
  let n := max N 1
  have hn_ge : n ≥ N := le_max_left _ _
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (le_max_right N 1 : 1 ≤ n)
  obtain ⟨S, hzero, hlen⟩ := hN n hn_ge
  have hblock := (nairExtension_lower_bound_block hμ S hzero).trans hlen
  exact le_of_mul_le_mul_left hblock hn_pos

end NairWangProof

end Papers.arxiv_2102_00697

end
