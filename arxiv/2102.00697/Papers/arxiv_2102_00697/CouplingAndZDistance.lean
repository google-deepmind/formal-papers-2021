module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran and Aslan Tchamkerten,
   "Zero-Error Sum Modulo Two with a Common Observation", arXiv:2102.00697 (v2),
   https://arxiv.org/abs/2102.00697. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2102_00697.NairWangExtension

/-!
# Markov Coupling `\eqref{eq:MarkovChain}`, Lemma 2, and $\mathbf{Z}$-Distance Bounds (Lemma 3)

Formalizes the coupling construction and structural lemmas of Section IV of Milad Sefidgaran and
Aslan Tchamkerten, *"Zero-Error Sum Modulo Two with a Common Observation"* (`arXiv:2102.00697v2`):

- **Coupling `\eqref{eq:MarkovChain}` and Lemma 2 (`CouplingAndLemma2`)**:
  `coupledBlockPMF` constructing $(\tilde{\mathbf{X}}, \tilde{\mathbf{Y}}, \tilde{\mathbf{Z}}) -
  (M_1, M_2) - (\mathbf{X}, \mathbf{Y}, \mathbf{Z})$, `coupledBlockPMF_isMarkovChain`
  (`\eqref{eq:MarkovChain}`), `coupledBlockPMF_blockXor_eq` (`\eqref{eq:equalF}`),
  `exists_sameFZeroError_fn` (``),
  `condEntropy_blockZ_given_msgPair_eq` (`\eqref{eq:zeroErrorEq1}`), and
  `condEntropy_msgPair_given_blockZ_pair_le` (`\eqref{eq:zeroErrorEq2}`).
- **Normalized Hamming distance, `avgZDist`, Lemma 3, and conditional `Z` bound (`ZDistance`)**:
  `normHammingDist`, `avgZDist`, `coordZDist`, `avgZDist_le` (``), and
  `condEntropy_blockZ_snd_given_fst_le` (`\eqref{eq:zeroErrorEq4}`).

## Main declarations

- `Papers.arxiv_2102_00697.coupledBlockPMF`
- `Papers.arxiv_2102_00697.coupledBlockPMF_isMarkovChain`
- `Papers.arxiv_2102_00697.exists_sameFZeroError_fn`
- `Papers.arxiv_2102_00697.condEntropy_blockZ_given_msgPair_eq`
- `Papers.arxiv_2102_00697.condEntropy_msgPair_given_blockZ_pair_le`
- `Papers.arxiv_2102_00697.normHammingDist`
- `Papers.arxiv_2102_00697.avgZDist`
- `Papers.arxiv_2102_00697.coordZDist`
- `Papers.arxiv_2102_00697.avgZDist_le`
- `Papers.arxiv_2102_00697.condEntropy_blockZ_snd_given_fst_le`

## Source correspondence

- `` (lines 152–156): `coupledBlockPMF`, `coupledBlockPMF_isMarkovChain`
- `` (line 250): `coupledBlockPMF_blockXor_eq`
- `` (Lemma 2, lines 183–187, 247–280): `exists_sameFZeroError_fn`
- `` (lines 164–168): `condEntropy_blockZ_given_msgPair_eq`
- `` (lines 174–181): `condEntropy_msgPair_given_blockZ_pair_le`
- `` (lines 204–220): `condEntropy_blockZ_snd_given_fst_le`
- `` (Lemma 3, lines 236–237, 282–301): `avgZDist`, `avgZDist_le`

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_00697

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

/-! ### Canonical Markov coupling `\eqref{eq:MarkovChain}` and Lemma 2 -/

section CouplingAndLemma2

/-- Canonical Markov coupling $(\mathbf{X}, \mathbf{Y}, \mathbf{Z}) - (M_1, M_2) -
(\tilde{\mathbf{X}}, \tilde{\mathbf{Y}}, \tilde{\mathbf{Z}})$ (``,
lines 152–156): draws $\omega_1 \sim \mu^{\otimes n}$ and conditionally independently draws
$\omega_2$ from the fiber of $(M_1, M_2)(\omega_1)$. -/
def coupledBlockPMF {Z : Type*} (μ : PMF (Bool × Z × Bool)) {n : ℕ}
    (S : XorCodingScheme Z n) :
    PMF ((Fin n → (Bool × Z × Bool)) × (Fin n → (Bool × Z × Bool))) :=
  (blockSourcePMF μ n).bind fun ω₁ ↦
    if h : (blockSourcePMF μ n).map S.rvPair (S.rvPair ω₁) = 0 then PMF.pure (ω₁, ω₁)
    else ((blockSourcePMF μ n).fiberCond S.rvPair (S.rvPair ω₁) h).map fun ω₂ ↦ (ω₁, ω₂)

/-- Explicit formula for `coupledBlockPMF μ S (ω₁, ω₂)`. -/
theorem coupledBlockPMF_apply {Z : Type*} (μ : PMF (Bool × Z × Bool)) {n : ℕ}
    (S : XorCodingScheme Z n) (ω₁ ω₂ : Fin n → (Bool × Z × Bool)) :
    coupledBlockPMF μ S (ω₁, ω₂) =
      if S.rvPair ω₁ = S.rvPair ω₂ then
        blockSourcePMF μ n ω₁ * blockSourcePMF μ n ω₂ /
          ((blockSourcePMF μ n).map S.rvPair (S.rvPair ω₁))
      else 0 := by
  classical
  rw [coupledBlockPMF, PMF.bind_apply, tsum_eq_single ω₁]
  · by_cases h0 : (blockSourcePMF μ n).map S.rvPair (S.rvPair ω₁) = 0
    · have hp1 : blockSourcePMF μ n ω₁ = 0 := by
        by_contra hne
        have hmem : S.rvPair ω₁ ∈ ((blockSourcePMF μ n).map S.rvPair).support :=
          (PMF.mem_support_map_iff _ (blockSourcePMF μ n) _).2
            ⟨ω₁, ((blockSourcePMF μ n).mem_support_iff _).2 hne, rfl⟩
        exact (((blockSourcePMF μ n).map S.rvPair).mem_support_iff _).1 hmem h0
      simp only [h0, ↓reduceDIte, PMF.pure_apply, hp1, zero_mul]
      split_ifs <;> simp
    · simp only [h0, ↓reduceDIte]
      rw [PMF.map_apply, tsum_eq_single ω₂]
      · simp only [↓reduceIte, PMF.fiberCond_apply]
        by_cases heq : S.rvPair ω₁ = S.rvPair ω₂
        · simp only [heq, ↓reduceIte, Set.mem_preimage, Set.mem_singleton_iff,
            Set.indicator_of_mem, div_eq_mul_inv, mul_assoc]
        · simp only [heq, ↓reduceIte, Set.mem_preimage, Set.mem_singleton_iff,
            Set.indicator_of_notMem, Ne.symm heq, not_false_eq_true, zero_mul, mul_zero]
      · intro a hne
        have hne' : (ω₁, ω₂) ≠ (ω₁, a) := fun h ↦ hne (congrArg Prod.snd h).symm
        simp only [hne', ↓reduceIte]
  · intro ω' hne
    have hzero : (if h : (blockSourcePMF μ n).map S.rvPair (S.rvPair ω') = 0 then PMF.pure (ω', ω')
        else ((blockSourcePMF μ n).fiberCond S.rvPair (S.rvPair ω') h).map fun ω₂ ↦
          (ω', ω₂)) (ω₁, ω₂) = 0 := by
      split_ifs with h0
      · rw [PMF.pure_apply]
        have hne' : (ω₁, ω₂) ≠ (ω', ω') := fun h ↦ hne (congrArg Prod.fst h).symm
        simp only [hne', ↓reduceIte]
      · rw [PMF.map_apply, tsum_eq_zero_iff.2]
        intro a
        have hne' : (ω₁, ω₂) ≠ (ω', a) := fun h ↦ hne (congrArg Prod.fst h).symm
        simp only [hne', ↓reduceIte]
    change blockSourcePMF μ n ω' * _ = 0
    rw [hzero, mul_zero]

/-- Symmetry of the canonical coupling under swapping the two copies. -/
theorem coupledBlockPMF_symm {Z : Type*} (μ : PMF (Bool × Z × Bool)) {n : ℕ}
    (S : XorCodingScheme Z n) :
    (coupledBlockPMF μ S).map Prod.swap = coupledBlockPMF μ S := by
  classical
  ext ⟨ω₁, ω₂⟩
  rw [PMF.map_apply, tsum_eq_single (ω₂, ω₁)]
  · simp only [Prod.swap_prod_mk, ↓reduceIte, coupledBlockPMF_apply]
    by_cases h : S.rvPair ω₁ = S.rvPair ω₂
    · simp only [h, ↓reduceIte, mul_comm]
    · have h' : S.rvPair ω₂ ≠ S.rvPair ω₁ := Ne.symm h
      simp only [h, h', ↓reduceIte]
  · rintro ⟨a, b⟩ hne
    have hne' : (ω₁, ω₂) ≠ (a, b).swap := fun h ↦ hne (Prod.ext (congrArg Prod.snd h).symm
      (congrArg Prod.fst h).symm)
    simp only [hne', ↓reduceIte]

/-- First marginal of `coupledBlockPMF μ S` is `blockSourcePMF μ n`. -/
@[simp] theorem coupledBlockPMF_map_fst {Z : Type*} (μ : PMF (Bool × Z × Bool)) {n : ℕ}
    (S : XorCodingScheme Z n) :
    (coupledBlockPMF μ S).map Prod.fst = blockSourcePMF μ n := by
  classical
  ext ω₁
  rw [coupledBlockPMF, PMF.map_bind]
  have h1 : ∀ ω', ((if h : (blockSourcePMF μ n).map S.rvPair (S.rvPair ω') = 0 then
        PMF.pure (ω', ω') else ((blockSourcePMF μ n).fiberCond S.rvPair
          (S.rvPair ω') h).map fun ω₂ ↦ (ω', ω₂)).map Prod.fst) = PMF.pure ω' := fun ω' ↦ by
    split_ifs with h0
    · rw [PMF.pure_map]
    · rw [PMF.map_comp]
      ext x
      rw [PMF.map_apply, PMF.pure_apply]
      by_cases hx : x = ω'
      · subst hx
        simp only [↓reduceIte]
        have hconst : ∀ a, (if x = (Prod.fst ∘ fun ω₂ ↦ (x, ω₂)) a then
            ((blockSourcePMF μ n).fiberCond S.rvPair (S.rvPair x) h0) a else 0) =
            ((blockSourcePMF μ n).fiberCond S.rvPair (S.rvPair x) h0) a := by
          intro a; simp only [Function.comp_apply, ↓reduceIte]
        convert (tsum_congr hconst).trans
          ((blockSourcePMF μ n).fiberCond S.rvPair (S.rvPair x) h0).tsum_coe
      · simp only [Function.comp_apply, hx, ↓reduceIte, tsum_zero]
  simp_rw [h1]
  rw [PMF.bind_pure]

/-- Second marginal of `coupledBlockPMF μ S` is `blockSourcePMF μ n`. -/
@[simp] theorem coupledBlockPMF_map_snd {Z : Type*} (μ : PMF (Bool × Z × Bool)) {n : ℕ}
    (S : XorCodingScheme Z n) :
    (coupledBlockPMF μ S).map Prod.snd = blockSourcePMF μ n := by
  have hcomp : (coupledBlockPMF μ S).map Prod.snd =
      ((coupledBlockPMF μ S).map Prod.swap).map Prod.fst := by
    rw [PMF.map_comp]; rfl
  rw [hcomp, coupledBlockPMF_symm, coupledBlockPMF_map_fst]

/-- Support characterization of `coupledBlockPMF μ S`. -/
theorem mem_support_coupledBlockPMF {Z : Type*} (μ : PMF (Bool × Z × Bool)) {n : ℕ}
    (S : XorCodingScheme Z n) (ω₁ ω₂ : Fin n → (Bool × Z × Bool)) :
    (ω₁, ω₂) ∈ (coupledBlockPMF μ S).support ↔
      ω₁ ∈ (blockSourcePMF μ n).support ∧ ω₂ ∈ (blockSourcePMF μ n).support ∧
        S.rvPair ω₁ = S.rvPair ω₂ := by
  classical
  rw [PMF.mem_support_iff, coupledBlockPMF_apply]
  split_ifs with heq
  · have hc_ne_top : (blockSourcePMF μ n).map S.rvPair (S.rvPair ω₁) ≠ ⊤ :=
      ((blockSourcePMF μ n).map S.rvPair).apply_ne_top _
    constructor
    · intro hnz
      rw [div_eq_mul_inv, mul_ne_zero_iff, mul_ne_zero_iff] at hnz
      exact ⟨(PMF.mem_support_iff _ _).2 hnz.1.1,
        (PMF.mem_support_iff _ _).2 hnz.1.2, heq⟩
    · rintro ⟨h1, h2, _⟩
      rw [div_eq_mul_inv, mul_ne_zero_iff, mul_ne_zero_iff, ENNReal.inv_ne_zero]
      exact ⟨⟨(PMF.mem_support_iff _ _).1 h1, (PMF.mem_support_iff _ _).1 h2⟩, hc_ne_top⟩
  · exact ⟨fun h ↦ absurd rfl h, fun ⟨_, _, h⟩ ↦ absurd h heq⟩

/-- Both copies share the same message pair on the support of `coupledBlockPMF`. -/
lemma coupledBlockPMF_rvPair_eq {Z : Type*} (μ : PMF (Bool × Z × Bool)) {n : ℕ}
    (S : XorCodingScheme Z n) {q : (Fin n → (Bool × Z × Bool)) × (Fin n → (Bool × Z × Bool))}
    (hq : q ∈ (coupledBlockPMF μ S).support) :
    S.rvPair q.1 = S.rvPair q.2 :=
  ((mem_support_coupledBlockPMF μ S q.1 q.2).1 hq).2.2

/-- **Markov chain property `\eqref{eq:MarkovChain}`** (lines 152–156): under
`coupledBlockPMF μ S`, $(\mathbf{X}, \mathbf{Y}, \mathbf{Z})$ and
$(\tilde{\mathbf{X}}, \tilde{\mathbf{Y}}, \tilde{\mathbf{Z}})$ are conditionally independent
given $(M_1, M_2)$, i.e. $I_2(\mathbf{X}, \mathbf{Y}, \mathbf{Z};
\tilde{\mathbf{X}}, \tilde{\mathbf{Y}}, \tilde{\mathbf{Z}} \mid M_1, M_2) = 0$. -/
theorem coupledBlockPMF_isMarkovChain {Z : Type*} [Fintype Z]
    (μ : PMF (Bool × Z × Bool)) {n : ℕ} (S : XorCodingScheme Z n) :
    condMutualInfoRVBits (coupledBlockPMF μ S) Prod.fst Prod.snd
      (fun q ↦ S.rvPair q.1) = 0 := by
  classical
  rw [condMutualInfoRVBits_eq_zero_iff]
  intro ω₁ ω₂ m
  let c := coupledBlockPMF μ S
  let p := blockSourcePMF μ n
  have h12 : c.map (fun q ↦ (q.1, q.2, S.rvPair q.1)) (ω₁, ω₂, m) =
      if S.rvPair ω₁ = m ∧ S.rvPair ω₂ = m then
        p ω₁ * p ω₂ / (p.map S.rvPair m)
      else 0 := by
    rw [PMF.map_apply, tsum_eq_single (ω₁, ω₂)]
    · by_cases h1 : S.rvPair ω₁ = m <;> by_cases h2 : S.rvPair ω₂ = m
      · have hL : (ω₁, ω₂, m) = (ω₁, ω₂, S.rvPair ω₁) := Prod.ext rfl (Prod.ext rfl h1.symm)
        have hpair : S.rvPair ω₁ = S.rvPair ω₂ := h1.trans h2.symm
        rw [ite_eq_left_of_eq_true _ _ (eq_true hL),
          ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩)]
        dsimp only [c, p]
        rw [coupledBlockPMF_apply, ite_eq_left_of_eq_true _ _ (eq_true hpair), h1]
      · have hL : (ω₁, ω₂, m) = (ω₁, ω₂, S.rvPair ω₁) := Prod.ext rfl (Prod.ext rfl h1.symm)
        have hpair : S.rvPair ω₁ ≠ S.rvPair ω₂ := fun hp ↦ h2 (hp.symm.trans h1)
        simp only [hL, ↓reduceIte, h2, and_false]
        dsimp only [c]
        rw [coupledBlockPMF_apply]
        simp only [hpair, ↓reduceIte]
      · have hL : (ω₁, ω₂, m) ≠ (ω₁, ω₂, S.rvPair ω₁) :=
          fun hp ↦ h1 (congrArg (fun t ↦ t.2.2) hp).symm
        simp only [hL, ↓reduceIte, h1, false_and]
      · have hL : (ω₁, ω₂, m) ≠ (ω₁, ω₂, S.rvPair ω₁) :=
          fun hp ↦ h1 (congrArg (fun t ↦ t.2.2) hp).symm
        simp only [hL, ↓reduceIte, h1, false_and]
    · rintro ⟨a, b⟩ hne
      have hne' : (ω₁, ω₂, m) ≠ (a, b, S.rvPair a) := fun hp ↦ hne
        (Prod.ext (congrArg Prod.fst hp).symm (congrArg (fun t ↦ t.2.1) hp).symm)
      simp only [hne', ↓reduceIte]
  have hm : c.map (fun q ↦ S.rvPair q.1) m = p.map S.rvPair m := by
    have hcomp : c.map (fun q ↦ S.rvPair q.1) = (c.map Prod.fst).map S.rvPair := by
      rw [PMF.map_comp]; rfl
    rw [hcomp, coupledBlockPMF_map_fst]
  have hfst : ∀ ω : Fin n → (Bool × Z × Bool),
      c.map (fun q ↦ (q.1, S.rvPair q.1)) (ω, m) =
        if S.rvPair ω = m then p ω else 0 := fun ω ↦ by
    have hcomp : c.map (fun q ↦ (q.1, S.rvPair q.1)) =
        (c.map Prod.fst).map (fun ω' ↦ (ω', S.rvPair ω')) := by
      rw [PMF.map_comp]; rfl
    rw [hcomp, coupledBlockPMF_map_fst, PMF.map_apply, tsum_eq_single ω]
    · by_cases h : S.rvPair ω = m
      · have hL : (ω, m) = (ω, S.rvPair ω) := Prod.ext rfl h.symm
        simp only [hL, ↓reduceIte, h]
        rfl
      · have hL : (ω, m) ≠ (ω, S.rvPair ω) := fun hp ↦ h (congrArg Prod.snd hp).symm
        simp only [hL, ↓reduceIte, h]
    · intro ω' hne
      have hne' : (ω, m) ≠ (ω', S.rvPair ω') := fun hp ↦ hne (congrArg Prod.fst hp).symm
      simp only [hne', ↓reduceIte]
  have hsnd : c.map (fun q ↦ (q.2, S.rvPair q.1)) (ω₂, m) =
      if S.rvPair ω₂ = m then p ω₂ else 0 := by
    have hswap_eq : c.map (fun q ↦ (q.2, S.rvPair q.1)) =
        c.map (fun q ↦ (q.2, S.rvPair q.2)) := by
      ext ⟨ω, m'⟩
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun q ↦ ?_
      by_cases hp : S.rvPair q.1 = S.rvPair q.2
      · rw [hp]
      · have hc0 : c q = 0 := by
          rcases q with ⟨a, b⟩
          dsimp only [c]
          rw [coupledBlockPMF_apply]
          simp only [hp, ↓reduceIte]
        simp only [hc0, ite_self]
    have hcomp : c.map (fun q ↦ (q.2, S.rvPair q.2)) =
        (c.map Prod.swap).map (fun q ↦ (q.1, S.rvPair q.1)) := by
      rw [PMF.map_comp]; rfl
    rw [hswap_eq, hcomp, coupledBlockPMF_symm, hfst ω₂]
  change c.map (fun q ↦ (q.1, q.2, S.rvPair q.1)) (ω₁, ω₂, m) *
      c.map (fun q ↦ S.rvPair q.1) m =
    c.map (fun q ↦ (q.1, S.rvPair q.1)) (ω₁, m) *
      c.map (fun q ↦ (q.2, S.rvPair q.1)) (ω₂, m)
  rw [h12, hm, hfst ω₁, hsnd]
  by_cases h1 : S.rvPair ω₁ = m <;> by_cases h2 : S.rvPair ω₂ = m
  · simp only [h1, h2, and_self, ↓reduceIte]
    by_cases hm0 : p.map S.rvPair m = 0
    · have hp1 : p ω₁ = 0 := by
        by_contra hne
        have hmem := (PMF.mem_support_map_iff S.rvPair p m).2
          ⟨ω₁, (p.mem_support_iff _).2 hne, h1⟩
        exact ((p.map S.rvPair).mem_support_iff m).1 hmem hm0
      rw [hm0, hp1, zero_mul, ENNReal.zero_div, zero_mul]
    · exact ENNReal.div_mul_cancel hm0 ((p.map S.rvPair).apply_ne_top m)
  · simp only [h1, h2, and_false, ↓reduceIte, zero_mul, mul_zero]
  · simp only [h1, h2, false_and, ↓reduceIte, zero_mul]
  · simp only [h1, h2, false_and, ↓reduceIte, zero_mul]

/-- **Equation `\eqref{eq:equalF}`** (line 250): for any zero-error scheme `S`,
$\mathbf{X} \oplus \mathbf{Y} = \tilde{\mathbf{X}} \oplus \tilde{\mathbf{Y}}$ with probability
$1$. -/
theorem coupledBlockPMF_blockXor_eq {Z : Type*} (μ : PMF (Bool × Z × Bool)) {n : ℕ}
    (S : XorCodingScheme Z n) (hS : IsZeroErrorXorScheme μ S)
    {q : (Fin n → (Bool × Z × Bool)) × (Fin n → (Bool × Z × Bool))}
    (hq : q ∈ (coupledBlockPMF μ S).support) :
    blockXor q.1 = blockXor q.2 := by
  have hS' := (isZeroErrorXorScheme_iff μ S).1 hS
  have hmem := (mem_support_coupledBlockPMF μ S q.1 q.2).1 hq
  rw [← hS' q.1 hmem.1, ← hS' q.2 hmem.2.1]
  have h1 : S.rv₁ q.1 = S.rv₁ q.2 := congrArg Prod.fst hmem.2.2
  have h2 : S.rv₂ q.1 = S.rv₂ q.2 := congrArg Prod.snd hmem.2.2
  rw [h1, h2]

/-- **Lemma 2 (``, lines 183–187, 247–280)**: for any zero-error scheme
`S` on a Markov chain source `μ`, there exists a function
$g : Z^n \times Z^n \to \{0, 1\}^n$ such that
$\mathbf{X} \oplus \tilde{\mathbf{X}} = g(\mathbf{Z}, \tilde{\mathbf{Z}}) =
\mathbf{Y} \oplus \tilde{\mathbf{Y}}$ on the support of `coupledBlockPMF μ S`. -/
theorem exists_sameFZeroError_fn {Z : Type*} [Fintype Z] {μ : PMF (Bool × Z × Bool)}
    (hμ : IsMarkovChainSource μ) {n : ℕ} (S : XorCodingScheme Z n)
    (hS : IsZeroErrorXorScheme μ S) :
    ∃ g : (Fin n → Z) → (Fin n → Z) → (Fin n → Bool),
      ∀ q ∈ (coupledBlockPMF μ S).support,
        vecXor (blockX q.1) (blockX q.2) = g (blockZ q.1) (blockZ q.2) ∧
          vecXor (blockY q.1) (blockY q.2) = g (blockZ q.1) (blockZ q.2) := by
  have hS' := (isZeroErrorXorScheme_iff μ S).1 hS
  have h_uniq : ∀ q₁ ∈ (coupledBlockPMF μ S).support, ∀ q₂ ∈ (coupledBlockPMF μ S).support,
      blockZ q₁.1 = blockZ q₂.1 → blockZ q₁.2 = blockZ q₂.2 →
        vecXor (blockX q₁.1) (blockX q₁.2) = vecXor (blockX q₂.1) (blockX q₂.2) := by
    rintro ⟨ω₁, ω₂⟩ h1 ⟨ω₁', ω₂'⟩ h2 hZ1 hZ2
    have hm1 := (mem_support_coupledBlockPMF μ S ω₁ ω₂).1 h1
    have hm2 := (mem_support_coupledBlockPMF μ S ω₁' ω₂').1 h2
    let ω'' : Fin n → (Bool × Z × Bool) := fun i ↦ ((ω₁ i).1, (ω₁ i).2.1, (ω₁' i).2.2)
    let ω''' : Fin n → (Bool × Z × Bool) := fun i ↦ ((ω₂ i).1, (ω₂ i).2.1, (ω₂' i).2.2)
    have hω'' : ω'' ∈ (blockSourcePMF μ n).support := by
      rw [support_blockSourcePMF]
      intro i _
      have ha : ((ω₁ i).1, (ω₁ i).2.1, (ω₁ i).2.2) ∈ μ.support :=
        (support_blockSourcePMF μ n ▸ hm1.1) i (Set.mem_univ i)
      have hb0 : ((ω₁' i).1, (ω₁' i).2.1, (ω₁' i).2.2) ∈ μ.support :=
        (support_blockSourcePMF μ n ▸ hm2.1) i (Set.mem_univ i)
      have hzi : (ω₁ i).2.1 = (ω₁' i).2.1 := congrFun hZ1 i
      have hb : ((ω₁' i).1, (ω₁ i).2.1, (ω₁' i).2.2) ∈ μ.support := hzi ▸ hb0
      exact hμ.mem_support_mix ha hb
    have hω''' : ω''' ∈ (blockSourcePMF μ n).support := by
      rw [support_blockSourcePMF]
      intro i _
      have ha : ((ω₂ i).1, (ω₂ i).2.1, (ω₂ i).2.2) ∈ μ.support :=
        (support_blockSourcePMF μ n ▸ hm1.2.1) i (Set.mem_univ i)
      have hb0 : ((ω₂' i).1, (ω₂' i).2.1, (ω₂' i).2.2) ∈ μ.support :=
        (support_blockSourcePMF μ n ▸ hm2.2.1) i (Set.mem_univ i)
      have hzi : (ω₂ i).2.1 = (ω₂' i).2.1 := congrFun hZ2 i
      have hb : ((ω₂' i).1, (ω₂ i).2.1, (ω₂' i).2.2) ∈ μ.support := hzi ▸ hb0
      exact hμ.mem_support_mix ha hb
    have hr1 : S.rv₁ ω'' = S.rv₁ ω''' := congrArg Prod.fst hm1.2.2
    have hr2 : S.rv₂ ω'' = S.rv₂ ω''' := by
      have h2_eq : S.rv₂ ω₁' = S.rv₂ ω₂' := congrArg Prod.snd hm2.2.2
      change S.msg₂ (blockY ω₁') (blockZ ω₁') = S.msg₂ (blockY ω₂') (blockZ ω₂') at h2_eq
      change S.msg₂ (blockY ω₁') (blockZ ω'') = S.msg₂ (blockY ω₂') (blockZ ω''')
      rw [show blockZ ω'' = blockZ ω₁' from hZ1, show blockZ ω''' = blockZ ω₂' from hZ2]
      exact h2_eq
    have hmix_xor : blockXor ω'' = blockXor ω''' := by
      rw [← hS' ω'' hω'', ← hS' ω''' hω''', hr1, hr2]
    have h2_xor : blockXor ω₁' = blockXor ω₂' :=
      coupledBlockPMF_blockXor_eq μ S hS h2
    ext i
    have hi1 : bne ((ω₁ i).1) ((ω₁' i).2.2) = bne ((ω₂ i).1) ((ω₂' i).2.2) := congrFun hmix_xor i
    have hi2 : bne ((ω₁' i).1) ((ω₁' i).2.2) = bne ((ω₂' i).1) ((ω₂' i).2.2) := congrFun h2_xor i
    simp only [vecXor_apply, blockX_apply]
    revert hi1 hi2
    cases (ω₁ i).1 <;> cases (ω₂ i).1 <;> cases (ω₁' i).1 <;> cases (ω₂' i).1 <;>
      cases (ω₁' i).2.2 <;> cases (ω₂' i).2.2 <;> decide
  classical
  let g : (Fin n → Z) → (Fin n → Z) → (Fin n → Bool) := fun z₁ z₂ ↦
    if h : ∃ q ∈ (coupledBlockPMF μ S).support, blockZ q.1 = z₁ ∧ blockZ q.2 = z₂
    then vecXor (blockX h.choose.1) (blockX h.choose.2)
    else fun _ ↦ false
  refine ⟨g, fun q hq ↦ ?_⟩
  have hex : ∃ q' ∈ (coupledBlockPMF μ S).support,
      blockZ q'.1 = blockZ q.1 ∧ blockZ q'.2 = blockZ q.2 := ⟨q, hq, rfl, rfl⟩
  have hg : g (blockZ q.1) (blockZ q.2) =
      vecXor (blockX hex.choose.1) (blockX hex.choose.2) := by
    simp only [g, hex, ↓reduceDIte]
  have hX : vecXor (blockX q.1) (blockX q.2) = g (blockZ q.1) (blockZ q.2) := by
    rw [hg]
    exact h_uniq q hq hex.choose hex.choose_spec.1
      hex.choose_spec.2.1.symm hex.choose_spec.2.2.symm
  have hXY : vecXor (blockX q.1) (blockX q.2) = vecXor (blockY q.1) (blockY q.2) := by
    have hxor := coupledBlockPMF_blockXor_eq μ S hS hq
    ext i
    have hi := congrFun hxor i
    simp only [vecXor_apply, blockX_apply, blockY_apply, blockXor_apply] at hi ⊢
    revert hi
    cases (q.1 i).1 <;> cases (q.1 i).2.2 <;> cases (q.2 i).1 <;> cases (q.2 i).2.2 <;> decide
  exact ⟨hX, hXY.symm.trans hX⟩

private lemma coupledBlockPMF_map_triple_Z {Z : Type*}
    (μ : PMF (Bool × Z × Bool)) {n : ℕ} (S : XorCodingScheme Z n)
    (z₁ z₂ : Fin n → Z) (m : Fin S.L₁ × Fin S.L₂) :
    (coupledBlockPMF μ S).map (fun q ↦ (blockZ q.1, blockZ q.2, S.rvPair q.1)) (z₁, z₂, m) *
      (coupledBlockPMF μ S).map (fun q ↦ S.rvPair q.1) m =
    (coupledBlockPMF μ S).map (fun q ↦ (blockZ q.1, S.rvPair q.1)) (z₁, m) *
      (coupledBlockPMF μ S).map (fun q ↦ (blockZ q.2, S.rvPair q.1)) (z₂, m) := by
  classical
  let p := blockSourcePMF μ n
  have h1 : (coupledBlockPMF μ S).map (fun q ↦ (blockZ q.1, blockZ q.2, S.rvPair q.1))
      (z₁, z₂, m) =
      (p.map (fun ω ↦ (blockZ ω, S.rvPair ω)) (z₁, m)) *
        (p.map (fun ω ↦ (blockZ ω, S.rvPair ω)) (z₂, m)) / (p.map S.rvPair m) := by
    rw [PMF.map_apply, _root_.tsum_prod']
    have hstep : ∀ ω₁ : Fin n → (Bool × Z × Bool),
        (∑' ω₂, if (z₁, z₂, m) = (blockZ ω₁, blockZ ω₂, S.rvPair ω₁) then
          coupledBlockPMF μ S (ω₁, ω₂) else 0) =
        if (z₁, m) = (blockZ ω₁, S.rvPair ω₁) then
          (p ω₁ / (p.map S.rvPair m)) *
            (p.map (fun ω ↦ (blockZ ω, S.rvPair ω)) (z₂, m)) else 0 := fun ω₁ ↦ by
      by_cases h1cond : (z₁, m) = (blockZ ω₁, S.rvPair ω₁)
      · have hz1 : blockZ ω₁ = z₁ := (congrArg Prod.fst h1cond).symm
        have hm1 : S.rvPair ω₁ = m := (congrArg Prod.snd h1cond).symm
        simp only [h1cond, ↓reduceIte]
        have hterm : ∀ ω₂,
            (if (z₁, z₂, m) = (blockZ ω₁, blockZ ω₂, S.rvPair ω₁) then
              coupledBlockPMF μ S (ω₁, ω₂) else 0) =
            (p ω₁ / (p.map S.rvPair m)) *
              (if (z₂, m) = (blockZ ω₂, S.rvPair ω₂) then p ω₂ else 0) := fun ω₂ ↦ by
          rw [coupledBlockPMF_apply]
          by_cases h2cond : (z₂, m) = (blockZ ω₂, S.rvPair ω₂)
          · have hz2 : blockZ ω₂ = z₂ := (congrArg Prod.fst h2cond).symm
            have hm2 : S.rvPair ω₂ = m := (congrArg Prod.snd h2cond).symm
            have hpair : S.rvPair ω₁ = S.rvPair ω₂ := hm1.trans hm2.symm
            have hL : (z₁, z₂, m) = (blockZ ω₁, blockZ ω₂, S.rvPair ω₁) :=
              Prod.ext hz1.symm (Prod.ext hz2.symm hm1.symm)
            rw [ite_eq_left_of_eq_true _ _ (eq_true hL), ite_eq_left_of_eq_true _ _ (eq_true hpair),
              ite_eq_left_of_eq_true _ _ (eq_true h2cond), hm1]
            dsimp only [p]
            rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
          · by_cases hpair : S.rvPair ω₁ = S.rvPair ω₂
            · have hne : (z₁, z₂, m) ≠ (blockZ ω₁, blockZ ω₂, S.rvPair ω₁) := fun hp ↦ h2cond
                (Prod.ext (congrArg (fun t ↦ t.2.1) hp) (hm1.symm.trans hpair))
              simp only [hne, h2cond, ↓reduceIte, mul_zero]
            · simp only [hpair, h2cond, ↓reduceIte, ite_self, mul_zero]
        rw [tsum_congr hterm, ENNReal.tsum_mul_left]
        congr 1
        rw [PMF.map_apply]
        exact tsum_congr fun _ ↦ by split_ifs <;> rfl
      · have hterm : ∀ ω₂, (if (z₁, z₂, m) = (blockZ ω₁, blockZ ω₂, S.rvPair ω₁) then
            coupledBlockPMF μ S (ω₁, ω₂) else 0) = 0 := fun ω₂ ↦ by
          have hne : (z₁, z₂, m) ≠ (blockZ ω₁, blockZ ω₂, S.rvPair ω₁) := fun hp ↦ h1cond
            (Prod.ext (congrArg Prod.fst hp : z₁ = blockZ ω₁)
              (congrArg (fun t ↦ t.2.2) hp : m = S.rvPair ω₁))
          simp only [hne, ↓reduceIte]
        rw [tsum_congr hterm, tsum_zero]
        simp only [h1cond, ↓reduceIte]
    trans ∑' ω₁, (if (z₁, m) = (blockZ ω₁, S.rvPair ω₁) then
        (p ω₁ / (p.map S.rvPair m)) *
          (p.map (fun ω ↦ (blockZ ω, S.rvPair ω)) (z₂, m)) else 0)
    · exact tsum_congr fun ω₁ ↦ (tsum_congr fun _ ↦ by split_ifs <;> rfl).trans (hstep ω₁)
    · have hterm1 : ∀ ω₁, (if (z₁, m) = (blockZ ω₁, S.rvPair ω₁) then
          (p ω₁ / (p.map S.rvPair m)) *
            (p.map (fun ω ↦ (blockZ ω, S.rvPair ω)) (z₂, m)) else 0) =
          (if (z₁, m) = (blockZ ω₁, S.rvPair ω₁) then p ω₁ else 0) *
            ((p.map (fun ω ↦ (blockZ ω, S.rvPair ω)) (z₂, m)) / (p.map S.rvPair m)) := by
        intro ω₁
        by_cases h1c : (z₁, m) = (blockZ ω₁, S.rvPair ω₁)
        · simp only [h1c, ↓reduceIte]; rw [div_eq_mul_inv, div_eq_mul_inv]; ring
        · simp only [h1c, ↓reduceIte, zero_mul]
      rw [tsum_congr hterm1, ENNReal.tsum_mul_right, ← mul_div_assoc]
      congr 1; congr 1
      rw [PMF.map_apply]
      exact tsum_congr fun _ ↦ by split_ifs <;> rfl
  have h2 : (coupledBlockPMF μ S).map (fun q ↦ S.rvPair q.1) m = p.map S.rvPair m := by
    have hcomp : (coupledBlockPMF μ S).map (fun q ↦ S.rvPair q.1) =
        ((coupledBlockPMF μ S).map Prod.fst).map S.rvPair := by
      rw [PMF.map_comp]; rfl
    rw [hcomp, coupledBlockPMF_map_fst]
  have h3 : (coupledBlockPMF μ S).map (fun q ↦ (blockZ q.1, S.rvPair q.1)) (z₁, m) =
      p.map (fun ω ↦ (blockZ ω, S.rvPair ω)) (z₁, m) := by
    have hcomp : (coupledBlockPMF μ S).map (fun q ↦ (blockZ q.1, S.rvPair q.1)) =
        ((coupledBlockPMF μ S).map Prod.fst).map (fun ω ↦ (blockZ ω, S.rvPair ω)) := by
      rw [PMF.map_comp]; rfl
    rw [hcomp, coupledBlockPMF_map_fst]
  have h4 : (coupledBlockPMF μ S).map (fun q ↦ (blockZ q.2, S.rvPair q.1)) (z₂, m) =
      p.map (fun ω ↦ (blockZ ω, S.rvPair ω)) (z₂, m) := by
    rw [PMF.map_apply, _root_.tsum_prod']
    have hstep : ∀ ω₁, (∑' ω₂, if (z₂, m) = (blockZ ω₂, S.rvPair ω₁) then
        coupledBlockPMF μ S (ω₁, ω₂) else 0) =
        if m = S.rvPair ω₁ then
          (p ω₁ / p.map S.rvPair m) * p.map (fun ω ↦ (blockZ ω, S.rvPair ω)) (z₂, m) else 0 := by
      intro ω₁
      by_cases hm1 : m = S.rvPair ω₁
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hm1)]
        have hterm : ∀ ω₂, (if (z₂, m) = (blockZ ω₂, S.rvPair ω₁) then
            coupledBlockPMF μ S (ω₁, ω₂) else 0) =
            (p ω₁ / p.map S.rvPair m) *
              (if (z₂, m) = (blockZ ω₂, S.rvPair ω₂) then p ω₂ else 0) := fun ω₂ ↦ by
          by_cases h2c : (z₂, m) = (blockZ ω₂, S.rvPair ω₂)
          · have hz2 : z₂ = blockZ ω₂ := congrArg Prod.fst h2c
            have hm2 : m = S.rvPair ω₂ := congrArg Prod.snd h2c
            have hpair : S.rvPair ω₁ = S.rvPair ω₂ := hm1.symm.trans hm2
            have hL : (z₂, m) = (blockZ ω₂, S.rvPair ω₁) := Prod.ext hz2 hm1
            rw [coupledBlockPMF_apply, ite_eq_left_of_eq_true _ _ (eq_true hL),
              ite_eq_left_of_eq_true _ _ (eq_true hpair), ite_eq_left_of_eq_true _ _ (eq_true h2c),
              ← hm1]
            dsimp only [p]
            rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
          · rw [coupledBlockPMF_apply]
            by_cases hpair : S.rvPair ω₁ = S.rvPair ω₂
            · have hne : (z₂, m) ≠ (blockZ ω₂, S.rvPair ω₁) := fun hp ↦ h2c
                (Prod.ext (congrArg Prod.fst hp : z₂ = blockZ ω₂) (hm1.trans hpair))
              simp only [hne, h2c, ↓reduceIte, mul_zero]
            · simp only [hpair, h2c, ↓reduceIte, ite_self, mul_zero]
        rw [tsum_congr hterm, ENNReal.tsum_mul_left]
        congr 1
        rw [PMF.map_apply]
        exact tsum_congr fun _ ↦ by split_ifs <;> rfl
      · have hterm : ∀ ω₂, (if (z₂, m) = (blockZ ω₂, S.rvPair ω₁) then
            coupledBlockPMF μ S (ω₁, ω₂) else 0) = 0 := fun ω₂ ↦ by
          have hne : (z₂, m) ≠ (blockZ ω₂, S.rvPair ω₁) := fun hp ↦ hm1 (congrArg Prod.snd hp)
          simp only [hne, ↓reduceIte]
        rw [tsum_congr hterm, tsum_zero]
        simp only [hm1, ↓reduceIte]
    trans ∑' ω₁, (if m = S.rvPair ω₁ then
        (p ω₁ / p.map S.rvPair m) * p.map (fun ω ↦ (blockZ ω, S.rvPair ω)) (z₂, m) else 0)
    · exact tsum_congr fun ω₁ ↦ (tsum_congr fun _ ↦ by split_ifs <;> rfl).trans (hstep ω₁)
    · have hterm1 : ∀ ω₁, (if m = S.rvPair ω₁ then
          (p ω₁ / p.map S.rvPair m) * p.map (fun ω ↦ (blockZ ω, S.rvPair ω)) (z₂, m) else 0) =
          (if m = S.rvPair ω₁ then p ω₁ else 0) *
            (p.map (fun ω ↦ (blockZ ω, S.rvPair ω)) (z₂, m) / p.map S.rvPair m) := fun ω₁ ↦ by
        by_cases hm1 : m = S.rvPair ω₁
        · simp only [hm1, ↓reduceIte]; rw [div_eq_mul_inv, div_eq_mul_inv]; ring
        · simp only [hm1, ↓reduceIte, zero_mul]
      rw [tsum_congr hterm1, ENNReal.tsum_mul_right]
      by_cases hm0 : p.map S.rvPair m = 0
      · have hzm0 : p.map (fun ω ↦ (blockZ ω, S.rvPair ω)) (z₂, m) = 0 := by
          rw [PMF.map_apply, tsum_eq_zero_iff.2]
          intro ω; by_cases hc : (z₂, m) = (blockZ ω, S.rvPair ω)
          · have hm_eq : S.rvPair ω = m := (congrArg Prod.snd hc).symm
            have hpm : p ω = 0 := by
              by_contra hne
              have hmem := (PMF.mem_support_map_iff S.rvPair p m).2
                ⟨ω, (p.mem_support_iff _).2 hne, hm_eq⟩
              exact ((p.map S.rvPair).mem_support_iff m).1 hmem hm0
            simp only [hc, hpm, ↓reduceIte]
          · simp only [hc, ↓reduceIte]
        rw [hm0, hzm0, ENNReal.zero_div, mul_zero]
      · have hne_top : p.map S.rvPair m ≠ ⊤ := (p.map S.rvPair).apply_ne_top m
        have hpm_eq : (∑' a, if m = S.rvPair a then p a else 0) = p.map S.rvPair m := by
          rw [PMF.map_apply]; exact tsum_congr fun _ ↦ by split_ifs <;> rfl
        rw [hpm_eq, mul_comm, ENNReal.div_mul_cancel hm0 hne_top]
  rw [h1, h2, h3, h4]
  by_cases hm0 : p.map S.rvPair m = 0
  · have hzm_zero : ∀ z : Fin n → Z, p.map (fun ω ↦ (blockZ ω, S.rvPair ω)) (z, m) = 0 :=
      fun z ↦ by
        rw [PMF.map_apply, tsum_eq_zero_iff.2]
        intro ω; by_cases hc : (z, m) = (blockZ ω, S.rvPair ω)
        · have hm_eq : S.rvPair ω = m := (congrArg Prod.snd hc).symm
          have hpm : p ω = 0 := by
            by_contra hne
            have hmem := (PMF.mem_support_map_iff S.rvPair p m).2
              ⟨ω, (p.mem_support_iff _).2 hne, hm_eq⟩
            exact ((p.map S.rvPair).mem_support_iff m).1 hmem hm0
          simp only [hc, hpm, ↓reduceIte]
        · simp only [hc, ↓reduceIte]
    rw [hm0, hzm_zero z₁, hzm_zero z₂]
    simp
  · exact ENNReal.div_mul_cancel hm0 ((p.map S.rvPair).apply_ne_top m)

/-- **Equation `\eqref{eq:zeroErrorEq1}`** (lines 164–168): for any Markov source `μ` and
zero-error scheme `S`,
$$H_2(\mathbf{Z} \mid M_1, M_2) =
H_2(M_1, M_2 \mid \mathbf{Z}, \tilde{\mathbf{Z}}) + H_2(\tilde{\mathbf{Z}} \mid \mathbf{Z}) -
n (H_2(X \mid Z) + H_2(Y \mid Z)).$$ -/
theorem condEntropy_blockZ_given_msgPair_eq {Z : Type*} [Fintype Z]
    {μ : PMF (Bool × Z × Bool)} (hμ : IsMarkovChainSource μ) {n : ℕ}
    (S : XorCodingScheme Z n) (hS : IsZeroErrorXorScheme μ S) :
    condEntropyRVBits (blockSourcePMF μ n) blockZ S.rvPair =
      condEntropyRVBits (coupledBlockPMF μ S) (fun q ↦ S.rvPair q.1)
          (fun q ↦ (blockZ q.1, blockZ q.2)) +
        condEntropyRVBits (coupledBlockPMF μ S) (fun q ↦ blockZ q.2) (fun q ↦ blockZ q.1) -
        ((n : ℝ) * condEntropyRVBits μ sourceX sourceZ +
          (n : ℝ) * condEntropyRVBits μ sourceY sourceZ) := by
  let c := coupledBlockPMF μ S
  let p := blockSourcePMF μ n
  have hZ_eq : condEntropyRVBits p blockZ S.rvPair =
      condEntropyRVBits c (fun q ↦ blockZ q.2) (fun q ↦ S.rvPair q.1) := by
    simp only [condEntropyRVBits_eq_sub, entropyRVBits_def]
    have hm1 : c.map (fun q ↦ (blockZ q.2, S.rvPair q.1)) =
        p.map (fun ω ↦ (blockZ ω, S.rvPair ω)) := by
      have hsymm : c.map (fun q ↦ (blockZ q.2, S.rvPair q.1)) =
          c.map (fun q ↦ (blockZ q.1, S.rvPair q.1)) := by
        classical
        ext ⟨z, m⟩
        rw [PMF.map_apply, _root_.tsum_prod']
        have h_swap := coupledBlockPMF_symm μ S
        have hcomp : c.map (fun q ↦ (blockZ q.1, S.rvPair q.1)) =
            (c.map Prod.swap).map (fun q ↦ (blockZ q.1, S.rvPair q.1)) := by rw [h_swap]
        rw [hcomp, PMF.map_comp, PMF.map_apply, _root_.tsum_prod']
        refine tsum_congr fun ω₁ ↦ tsum_congr fun ω₂ ↦ ?_
        by_cases hp : S.rvPair ω₁ = S.rvPair ω₂
        · have hsw : c (ω₁, ω₂) = c (ω₂, ω₁) := by
            dsimp only [c]
            rw [coupledBlockPMF_apply, coupledBlockPMF_apply]
            simp only [hp, ↓reduceIte, mul_comm]
          simp only [hp, Function.comp_apply, Prod.swap_prod_mk, hsw]
        · have h1 : c (ω₁, ω₂) = 0 := by
            dsimp only [c]; rw [coupledBlockPMF_apply]; simp only [hp, ↓reduceIte]
          have h2 : c (ω₂, ω₁) = 0 := by
            dsimp only [c]; rw [coupledBlockPMF_apply]; simp only [Ne.symm hp, ↓reduceIte]
          simp only [Function.comp_apply, Prod.swap_prod_mk, h1, ite_self]
      have hfst : c.map (fun q ↦ (blockZ q.1, S.rvPair q.1)) =
          p.map (fun ω ↦ (blockZ ω, S.rvPair ω)) := by
        have hcomp : c.map (fun q ↦ (blockZ q.1, S.rvPair q.1)) =
            (c.map Prod.fst).map (fun ω ↦ (blockZ ω, S.rvPair ω)) := by
          rw [PMF.map_comp]; rfl
        rw [hcomp, coupledBlockPMF_map_fst]
      exact hsymm.trans hfst
    have hm2 : c.map (fun q ↦ S.rvPair q.1) = p.map S.rvPair := by
      have hcomp : c.map (fun q ↦ S.rvPair q.1) = (c.map Prod.fst).map S.rvPair := by
        rw [PMF.map_comp]; rfl
      rw [hcomp, coupledBlockPMF_map_fst]
    rw [hm1, hm2]
  have hmc : condMutualInfoRVBits c (fun q ↦ blockZ q.1) (fun q ↦ blockZ q.2)
      (fun q ↦ S.rvPair q.1) = 0 :=
    (condMutualInfoRVBits_eq_zero_iff c _ _ _).2 (coupledBlockPMF_map_triple_Z μ S)
  have h_drop : condEntropyRVBits c (fun q ↦ blockZ q.2)
      (fun q ↦ (blockZ q.1, S.rvPair q.1)) =
      condEntropyRVBits c (fun q ↦ blockZ q.2) (fun q ↦ S.rvPair q.1) := by
    rw [condMutualInfoRVBits_def, condEntropyRVBits_prod_right] at hmc
    linarith
  have hchain := condEntropyRVBits_prod_right c (fun q ↦ S.rvPair q.1) (fun q ↦ blockZ q.2)
    (fun q ↦ blockZ q.1)
  have hchain2 := condEntropyRVBits_prod_left c (fun q ↦ S.rvPair q.1) (fun q ↦ blockZ q.2)
    (fun q ↦ blockZ q.1)
  have hcomm_cond1 : condEntropyRVBits c (fun q ↦ blockZ q.2)
      (fun q ↦ (S.rvPair q.1, blockZ q.1)) =
      condEntropyRVBits c (fun q ↦ blockZ q.2) (fun q ↦ (blockZ q.1, S.rvPair q.1)) :=
    (condEntropyRVBits_comp_equiv_right c (Equiv.prodComm _ _)
      (fun q ↦ blockZ q.2) (fun q ↦ (S.rvPair q.1, blockZ q.1))).symm
  have hcomm_cond2 : condEntropyRVBits c (fun q ↦ S.rvPair q.1)
      (fun q ↦ (blockZ q.2, blockZ q.1)) =
      condEntropyRVBits c (fun q ↦ S.rvPair q.1) (fun q ↦ (blockZ q.1, blockZ q.2)) :=
    (condEntropyRVBits_comp_equiv_right c (Equiv.prodComm _ _)
      (fun q ↦ S.rvPair q.1) (fun q ↦ (blockZ q.2, blockZ q.1))).symm
  have hlem1 : condEntropyRVBits c (fun q ↦ S.rvPair q.1) (fun q ↦ blockZ q.1) =
      (n : ℝ) * condEntropyRVBits μ sourceX sourceZ +
        (n : ℝ) * condEntropyRVBits μ sourceY sourceZ := by
    have hmeq : c.map (fun q ↦ (S.rvPair q.1, blockZ q.1)) =
        p.map (fun ω ↦ (S.rvPair ω, blockZ ω)) := by
      have hcomp : c.map (fun q ↦ (S.rvPair q.1, blockZ q.1)) =
          (c.map Prod.fst).map (fun ω ↦ (S.rvPair ω, blockZ ω)) := by
        rw [PMF.map_comp]; rfl
      rw [hcomp, coupledBlockPMF_map_fst]
    have hzeq : c.map (fun q ↦ blockZ q.1) = p.map blockZ := by
      have hcomp : c.map (fun q ↦ blockZ q.1) = (c.map Prod.fst).map blockZ := by
        rw [PMF.map_comp]; rfl
      rw [hcomp, coupledBlockPMF_map_fst]
    rw [condEntropyRVBits_eq_sub, entropyRVBits_def, entropyRVBits_def, hmeq, hzeq,
      ← entropyRVBits_def, ← entropyRVBits_def, ← condEntropyRVBits_eq_sub]
    exact condEntropy_messages_given_blockZ_eq hμ S hS
  linarith

/-- **Equation `\eqref{eq:zeroErrorEq2}`** (lines 174–181): for any Markov source `μ` and
zero-error scheme `S`,
$H_2(M_1, M_2 \mid \mathbf{Z}, \tilde{\mathbf{Z}}) \le
H_2(\mathbf{X} \mid \mathbf{Z}, \tilde{\mathbf{Z}}) +
H_2(\mathbf{Y} \mid \mathbf{Z}, \tilde{\mathbf{Z}})$. -/
theorem condEntropy_msgPair_given_blockZ_pair_le {Z : Type*} [Fintype Z]
    (μ : PMF (Bool × Z × Bool)) {n : ℕ} (S : XorCodingScheme Z n) :
    condEntropyRVBits (coupledBlockPMF μ S) (fun q ↦ S.rvPair q.1)
        (fun q ↦ (blockZ q.1, blockZ q.2)) ≤
      condEntropyRVBits (coupledBlockPMF μ S) (fun q ↦ blockX q.1)
          (fun q ↦ (blockZ q.1, blockZ q.2)) +
        condEntropyRVBits (coupledBlockPMF μ S) (fun q ↦ blockY q.1)
          (fun q ↦ (blockZ q.1, blockZ q.2)) := by
  let c := coupledBlockPMF μ S
  have h1 : condEntropyRVBits c (fun q ↦ S.rvPair q.1) (fun q ↦ (blockZ q.1, blockZ q.2)) ≤
      condEntropyRVBits c (fun q ↦ (S.rvPair q.1, (blockX q.1, blockY q.1)))
        (fun q ↦ (blockZ q.1, blockZ q.2)) := by
    rw [condEntropyRVBits_prod_right c (fun q ↦ S.rvPair q.1)
      (fun q ↦ (blockX q.1, blockY q.1)) (fun q ↦ (blockZ q.1, blockZ q.2))]
    linarith [condEntropyRVBits_nonneg c (fun q ↦ (blockX q.1, blockY q.1))
      (fun q ↦ (S.rvPair q.1, (blockZ q.1, blockZ q.2)))]
  have h2 : condEntropyRVBits c (fun q ↦ (S.rvPair q.1, (blockX q.1, blockY q.1)))
        (fun q ↦ (blockZ q.1, blockZ q.2)) =
      condEntropyRVBits c (fun q ↦ (blockX q.1, blockY q.1))
        (fun q ↦ (blockZ q.1, blockZ q.2)) := by
    have hcomm : condEntropyRVBits c (fun q ↦ (S.rvPair q.1, (blockX q.1, blockY q.1)))
          (fun q ↦ (blockZ q.1, blockZ q.2)) =
        condEntropyRVBits c (fun q ↦ ((blockX q.1, blockY q.1), S.rvPair q.1))
          (fun q ↦ (blockZ q.1, blockZ q.2)) :=
      (condEntropyRVBits_comp_equiv_left c (Equiv.prodComm _ _)
        (fun q ↦ (S.rvPair q.1, (blockX q.1, blockY q.1)))
        (fun q ↦ (blockZ q.1, blockZ q.2))).symm
    rw [hcomm]
    refine condEntropyRVBits_prod_det_left c _ _ fun q₁ _ q₂ _ hXY hZ ↦ ?_
    have hX : blockX q₁.1 = blockX q₂.1 := congrArg Prod.fst hXY
    have hY : blockY q₁.1 = blockY q₂.1 := congrArg Prod.snd hXY
    have hZ1 : blockZ q₁.1 = blockZ q₂.1 := congrArg Prod.fst hZ
    simp [XorCodingScheme.rvPair_apply, XorCodingScheme.rv₁_apply,
      XorCodingScheme.rv₂_apply, hX, hY, hZ1]
  have h3 := condEntropyRVBits_prod_le_add c (fun q ↦ blockX q.1) (fun q ↦ blockY q.1)
    (fun q ↦ (blockZ q.1, blockZ q.2))
  linarith

end CouplingAndLemma2

/-! ### Normalized Hamming distance, `avgZDist`, Lemma 3, and conditional `Z` bound -/

section ZDistance

lemma pmf_pi_map_eval {α : Type*} {n : ℕ} (q : PMF α) (i : Fin n) :
    (PMF.pi (fun _ : Fin n ↦ q)).map (fun f ↦ f i) = q := by
  classical
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    ext z
    rw [PMF.map_apply,
      ← (Fin.consEquiv (fun _ : Fin (m + 1) ↦ α)).tsum_eq
        (fun f ↦ if z = f i then (PMF.pi (fun _ : Fin (m + 1) ↦ q)) f else 0),
      _root_.tsum_prod']
    have hpi : ∀ (a : α) (g : Fin m → α),
        (PMF.pi (fun _ : Fin (m + 1) ↦ q)) (Fin.cons a g) =
          q a * (PMF.pi (fun _ : Fin m ↦ q)) g := fun a g ↦ by
      simp [PMF.pi_apply, Fin.prod_univ_succ]
    refine Fin.cases ?_ ?_ i
    · have hstep : ∀ a : α, (∑' g : Fin m → α,
          if z = (Fin.consEquiv (fun _ ↦ α) (a, g)) 0 then
            (PMF.pi (fun _ : Fin (m + 1) ↦ q)) (Fin.consEquiv (fun _ ↦ α) (a, g)) else 0) =
          if z = a then q a else 0 := fun a ↦ by
        simp only [Fin.consEquiv_apply, Fin.cons_zero, hpi]
        by_cases hz : z = a
        · simp only [hz, ↓reduceIte, ENNReal.tsum_mul_left, (PMF.pi fun _ : Fin m ↦ q).tsum_coe,
            mul_one]
        · simp only [hz, ↓reduceIte, tsum_zero]
      trans ∑' a : α, if z = a then q a else 0
      · exact tsum_congr hstep
      · rw [tsum_eq_single z]
        · simp
        · intro a hne; simp [hne.symm]
    · intro j
      have hstep : ∀ a : α, (∑' g : Fin m → α,
          if z = (Fin.consEquiv (fun _ ↦ α) (a, g)) j.succ then
            (PMF.pi (fun _ : Fin (m + 1) ↦ q)) (Fin.consEquiv (fun _ ↦ α) (a, g)) else 0) =
          q a * ((PMF.pi (fun _ : Fin m ↦ q)).map (fun g ↦ g j) z) := fun a ↦ by
        simp only [Fin.consEquiv_apply, Fin.cons_succ, hpi, PMF.map_apply]
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun g ↦ by split_ifs <;> simp
      trans ∑' a : α, q a * ((PMF.pi (fun _ : Fin m ↦ q)).map (fun g ↦ g j) z)
      · exact tsum_congr hstep
      · rw [ih j, ENNReal.tsum_mul_right, q.tsum_coe, one_mul]

/-- Normalized Hamming distance $d_H(u, v) = \frac{1}{n} |\{i : u_i \ne v_i\}|$ on vectors of
length $n$ (totalized to $0$ when $n = 0$). -/
def normHammingDist {α : Type*} [DecidableEq α] {n : ℕ} (u v : Fin n → α) : ℝ :=
  (hammingDist u v : ℝ) / (n : ℝ)

/-- Definitional unfolding of `normHammingDist`. -/
lemma normHammingDist_def {α : Type*} [DecidableEq α] {n : ℕ} (u v : Fin n → α) :
    normHammingDist u v = (hammingDist u v : ℝ) / (n : ℝ) := by rfl

lemma normHammingDist_nonneg {α : Type*} [DecidableEq α] {n : ℕ} (u v : Fin n → α) :
    0 ≤ normHammingDist u v :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Average $\mathbf{Z}$-distance $d_{\mathrm{avg}}(\mathbf{Z}) = \mathbb{E}[d_H(\mathbf{Z},
\tilde{\mathbf{Z}})]$ of a coding scheme `S` under the coupling `coupledBlockPMF μ S`. -/
def avgZDist {Z : Type*} [Fintype Z] [DecidableEq Z] (μ : PMF (Bool × Z × Bool)) {n : ℕ}
    (S : XorCodingScheme Z n) : ℝ :=
  ∑ q : (Fin n → (Bool × Z × Bool)) × (Fin n → (Bool × Z × Bool)),
    (coupledBlockPMF μ S q).toReal * normHammingDist (blockZ q.1) (blockZ q.2)

/-- Definitional unfolding of `avgZDist`. -/
lemma avgZDist_def {Z : Type*} [Fintype Z] [DecidableEq Z] (μ : PMF (Bool × Z × Bool)) {n : ℕ}
    (S : XorCodingScheme Z n) :
    avgZDist μ S =
      ∑ q : (Fin n → (Bool × Z × Bool)) × (Fin n → (Bool × Z × Bool)),
        (coupledBlockPMF μ S q).toReal * normHammingDist (blockZ q.1) (blockZ q.2) := by rfl

/-- Coordinate disagreement probability $d_i = P(Z_i \ne \tilde{Z}_i)$ under `coupledBlockPMF`. -/
def coordZDist {Z : Type*} [DecidableEq Z] (μ : PMF (Bool × Z × Bool)) {n : ℕ}
    (S : XorCodingScheme Z n) (i : Fin n) : ℝ :=
  ((coupledBlockPMF μ S).map (fun q ↦ decide (blockZ q.1 i ≠ blockZ q.2 i)) true).toReal

/-- Definitional unfolding of `coordZDist`. -/
lemma coordZDist_def {Z : Type*} [DecidableEq Z] (μ : PMF (Bool × Z × Bool)) {n : ℕ}
    (S : XorCodingScheme Z n) (i : Fin n) :
    coordZDist μ S i =
      ((coupledBlockPMF μ S).map (fun q ↦ decide (blockZ q.1 i ≠ blockZ q.2 i)) true).toReal := by
  rfl

lemma coordZDist_nonneg {Z : Type*} [DecidableEq Z] (μ : PMF (Bool × Z × Bool)) {n : ℕ}
    (S : XorCodingScheme Z n) (i : Fin n) :
    0 ≤ coordZDist μ S i := ENNReal.toReal_nonneg

lemma coordZDist_eq_sum {Z : Type*} [Fintype Z] [DecidableEq Z]
    (μ : PMF (Bool × Z × Bool)) {n : ℕ} (S : XorCodingScheme Z n) (i : Fin n) :
    coordZDist μ S i =
      ∑ q : (Fin n → (Bool × Z × Bool)) × (Fin n → (Bool × Z × Bool)),
        if blockZ q.1 i ≠ blockZ q.2 i then (coupledBlockPMF μ S q).toReal else 0 := by
  classical
  rw [coordZDist, PMF.map_apply, tsum_fintype]
  have hsum : (∑ q, if true = decide (blockZ q.1 i ≠ blockZ q.2 i) then
      coupledBlockPMF μ S q else 0) =
      ∑ q, if blockZ q.1 i ≠ blockZ q.2 i then coupledBlockPMF μ S q else 0 := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (of_decide_eq_true h1.symm) h2
    · exact absurd h2 (fun h2' ↦ h1 (decide_eq_true h2').symm)
    · rfl
  trans (∑ q, if blockZ q.1 i ≠ blockZ q.2 i then coupledBlockPMF μ S q else 0).toReal
  · congr 1
    exact (Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> rfl).trans hsum
  · rw [ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs <;> simp
    · intro q _; split_ifs <;> simp [(coupledBlockPMF μ S).apply_ne_top q]

lemma avgZDist_nonneg {Z : Type*} [Fintype Z] [DecidableEq Z]
    (μ : PMF (Bool × Z × Bool)) {n : ℕ} (S : XorCodingScheme Z n) :
    0 ≤ avgZDist μ S :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (normHammingDist_nonneg _ _)

lemma avgZDist_eq_sum_coordZDist {Z : Type*} [Fintype Z] [DecidableEq Z]
    (μ : PMF (Bool × Z × Bool)) {n : ℕ} (S : XorCodingScheme Z n) :
    avgZDist μ S = (∑ i : Fin n, coordZDist μ S i) / (n : ℝ) := by
  simp_rw [coordZDist_eq_sum, Finset.sum_div, avgZDist_def, normHammingDist_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hcard : (hammingDist (blockZ q.1) (blockZ q.2) : ℝ) =
      ∑ i : Fin n, if blockZ q.1 i ≠ blockZ q.2 i then (1 : ℝ) else 0 := by
    rw [hammingDist, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  rw [hcard, mul_div_assoc', Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

lemma coordZDist_bool_eq_two_mul_offdiag (μ : PMF (Bool × Bool × Bool)) {n : ℕ}
    (S : XorCodingScheme Bool n) (i : Fin n) :
    coordZDist μ S i =
      2 * ((coupledBlockPMF μ S).map (fun q ↦ (blockZ q.1 i, blockZ q.2 i))
        (false, true)).toReal ∧
    ((coupledBlockPMF μ S).map (fun q ↦ (blockZ q.1 i, blockZ q.2 i)) (false, true)).toReal =
      ((coupledBlockPMF μ S).map (fun q ↦ (blockZ q.1 i, blockZ q.2 i)) (true, false)).toReal := by
  classical
  let Q : PMF (Bool × Bool) := (coupledBlockPMF μ S).map fun q ↦ (blockZ q.1 i, blockZ q.2 i)
  have hsymm : Q (false, true) = Q (true, false) := by
    dsimp only [Q]
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    have hcongr : ∀ ω₁ ω₂ : Fin n → Bool × Bool × Bool,
        (if (false, true) = (blockZ ω₁ i, blockZ ω₂ i) then
          coupledBlockPMF μ S (ω₁, ω₂) else 0) =
          (if (true, false) = (blockZ ω₂ i, blockZ ω₁ i) then
            coupledBlockPMF μ S (ω₂, ω₁) else 0) := by
      intro ω₁ ω₂
      by_cases h1 : (false, true) = (blockZ ω₁ i, blockZ ω₂ i)
      · have h1' : blockZ ω₁ i = false ∧ blockZ ω₂ i = true :=
          ⟨(congrArg Prod.fst h1).symm, (congrArg Prod.snd h1).symm⟩
        have h2 : (true, false) = (blockZ ω₂ i, blockZ ω₁ i) :=
          Prod.ext h1'.2.symm h1'.1.symm
        have hsw : coupledBlockPMF μ S (ω₁, ω₂) = coupledBlockPMF μ S (ω₂, ω₁) := by
          rw [coupledBlockPMF_apply, coupledBlockPMF_apply]
          by_cases hp : S.rvPair ω₁ = S.rvPair ω₂
          · simp only [hp, ↓reduceIte, mul_comm]
          · have hp' : S.rvPair ω₂ ≠ S.rvPair ω₁ := Ne.symm hp
            simp only [hp, hp', ↓reduceIte]
        simp only [h1, h2, ↓reduceIte, hsw]
      · have h2 : (true, false) ≠ (blockZ ω₂ i, blockZ ω₁ i) := fun hp ↦ h1
          (Prod.ext (congrArg Prod.snd hp) (congrArg Prod.fst hp))
        simp only [h1, h2, ↓reduceIte]
    trans ∑ ω₁, ∑ ω₂, if (true, false) = (blockZ ω₂ i, blockZ ω₁ i) then
        coupledBlockPMF μ S (ω₂, ω₁) else 0
    · refine Finset.sum_congr rfl fun ω₁ _ ↦ Finset.sum_congr rfl fun ω₂ _ ↦ ?_
      convert hcongr ω₁ ω₂
    · rw [Finset.sum_comm]
      conv_rhs => rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs <;> rfl
  have h1 : coordZDist μ S i = (Q (false, true) + Q (true, false)).toReal := by
    have hmap : (coupledBlockPMF μ S).map (fun q ↦ decide (blockZ q.1 i ≠ blockZ q.2 i)) =
        Q.map (fun b : Bool × Bool ↦ decide (b.1 ≠ b.2)) := by
      rw [PMF.map_comp]; rfl
    rw [coordZDist, hmap, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.sum_bool, Fintype.sum_bool]
    simp only [ne_eq, Bool.true_eq_false, not_false_eq_true, decide_true, ↓reduceIte,
      not_true_eq_false, decide_false, Bool.false_eq_true, add_zero, zero_add]
    rw [ENNReal.toReal_add (Q.apply_ne_top _) (Q.apply_ne_top _), add_comm,
      ← ENNReal.toReal_add (Q.apply_ne_top _) (Q.apply_ne_top _)]
  rw [h1, hsymm, ENNReal.toReal_add (Q.apply_ne_top _) (Q.apply_ne_top _)]
  exact ⟨by ring, rfl⟩

private lemma coordZDist_bool_le (μ : PMF (Bool × Bool × Bool)) {n : ℕ}
    (S : XorCodingScheme Bool n) (i : Fin n) :
    coordZDist μ S i ≤
      2 * (μ.map sourceZ false).toReal * (1 - (μ.map sourceZ false).toReal) := by
  classical
  let c := coupledBlockPMF μ S
  let p := blockSourcePMF μ n
  let pm := p.map S.rvPair
  let pZ0 : ℝ := (μ.map sourceZ false).toReal
  have hpZ0 : ((p.map fun ω ↦ blockZ ω i) false).toReal = pZ0 := by
    have hcomp : p.map (fun ω ↦ blockZ ω i) =
        (p.map (fun ω (j : Fin n) ↦ sourceZ (ω j))).map (fun f ↦ f i) := by
      rw [PMF.map_comp]; rfl
    rw [hcomp, blockSourcePMF_map_pi, pmf_pi_map_eval]
  have hcoord : coordZDist μ S i =
      ∑ m : Fin S.L₁ × Fin S.L₂,
        (pm m).toReal * (2 * (if hm : pm m = 0 then 0 else
          ((p.fiberCond S.rvPair m hm).map (fun ω ↦ blockZ ω i) false).toReal) *
          (1 - (if hm : pm m = 0 then 0 else
          ((p.fiberCond S.rvPair m hm).map (fun ω ↦ blockZ ω i) false).toReal))) := by
    rw [coordZDist_eq_sum]
    have hsplit_m : ∀ q : (Fin n → (Bool × Bool × Bool)) × (Fin n → (Bool × Bool × Bool)),
        (if blockZ q.1 i ≠ blockZ q.2 i then (c q).toReal else 0) =
          ∑ m : Fin S.L₁ × Fin S.L₂,
            if S.rvPair q.1 = m ∧ S.rvPair q.2 = m ∧ blockZ q.1 i ≠ blockZ q.2 i
            then (c q).toReal else 0 := fun q ↦ by
      by_cases hp : S.rvPair q.1 = S.rvPair q.2
      · rw [Finset.sum_eq_single (S.rvPair q.1)]
        · simp only [hp, true_and]
        · intro m _ hm
          have hne : S.rvPair q.1 ≠ m := hm.symm
          simp only [hne, false_and, ↓reduceIte]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      · have hc0 : c q = 0 := by
          rcases q with ⟨ω₁, ω₂⟩
          dsimp only [c]
          rw [coupledBlockPMF_apply]
          simp only [hp, ↓reduceIte]
        rw [hc0, ENNReal.toReal_zero, ite_self]
        refine (Finset.sum_eq_zero fun m _ ↦ ?_).symm
        by_cases h1 : S.rvPair q.1 = m
        · have h2 : S.rvPair q.2 ≠ m := fun h2 ↦ hp (h1.trans h2.symm)
          simp only [h2, false_and, and_false, ↓reduceIte]
        · simp only [h1, false_and, ↓reduceIte]
    trans ∑ m : Fin S.L₁ × Fin S.L₂,
        ∑ q : (Fin n → Bool × Bool × Bool) × (Fin n → Bool × Bool × Bool),
          if S.rvPair q.1 = m ∧ S.rvPair q.2 = m ∧ blockZ q.1 i ≠ blockZ q.2 i then
            (c q).toReal else 0
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ ↦ by convert hsplit_m q
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm0 : pm m = 0
    · simp only [hm0, ENNReal.toReal_zero, zero_mul, ↓reduceDIte]
      refine Finset.sum_eq_zero fun ⟨ω₁, ω₂⟩ _ ↦ ?_
      by_cases hcond : S.rvPair ω₁ = m ∧ S.rvPair ω₂ = m ∧ blockZ ω₁ i ≠ blockZ ω₂ i
      · have hp1 : p ω₁ = 0 := by
          by_contra hne
          have hmem := (PMF.mem_support_map_iff S.rvPair p m).2
            ⟨ω₁, (p.mem_support_iff _).2 hne, hcond.1⟩
          exact (pm.mem_support_iff m).1 hmem hm0
        have hc0 : c (ω₁, ω₂) = 0 := by
          dsimp only [c]; rw [coupledBlockPMF_apply]
          split_ifs
          · rw [hp1, zero_mul, ENNReal.zero_div]
          · rfl
        rw [hc0, ENNReal.toReal_zero, ite_self]
      · simp only [hcond, ↓reduceIte]
    · simp only [hm0, ↓reduceDIte]
      let f : PMF (Fin n → (Bool × Bool × Bool)) := p.fiberCond S.rvPair m hm0
      let qm : ℝ := (f.map (fun ω ↦ blockZ ω i) false).toReal
      have hqm1 : 1 - qm = (f.map (fun ω ↦ blockZ ω i) true).toReal := by
        let fZ := f.map (fun ω ↦ blockZ ω i)
        have h1 : fZ false + fZ true = 1 := by
          simpa [Fintype.sum_bool, add_comm] using (tsum_fintype fZ).symm.trans fZ.tsum_coe
        have hsum : (fZ false).toReal + (fZ true).toReal = 1 := by
          rw [← ENNReal.toReal_add (fZ.apply_ne_top _) (fZ.apply_ne_top _), h1, ENNReal.toReal_one]
        change 1 - (fZ false).toReal = (fZ true).toReal
        linarith
      have hfib_sum : ∀ b : Bool,
          ∑ ω : Fin n → (Bool × Bool × Bool),
            (if S.rvPair ω = m ∧ blockZ ω i = b then (p ω).toReal / (pm m).toReal else 0) =
            (f.map (fun ω ↦ blockZ ω i) b).toReal := fun b ↦ by
        conv_rhs => rw [PMF.map_apply, tsum_fintype]
        rw [ENNReal.toReal_sum]
        · refine Finset.sum_congr rfl fun ω _ ↦ ?_
          split_ifs with h1 h2 h2
          · rw [PMF.fiberCond_apply, Set.indicator_of_mem (show ω ∈ S.rvPair ⁻¹' {m} from h1.1),
              ENNReal.toReal_mul, ENNReal.toReal_inv, ← div_eq_mul_inv]
          · exact absurd h1.2.symm h2
          · have hne : ω ∉ S.rvPair ⁻¹' {m} := fun hm ↦ h1 ⟨hm, h2.symm⟩
            rw [PMF.fiberCond_apply, Set.indicator_of_notMem hne, zero_mul, ENNReal.toReal_zero]
          · exact ENNReal.toReal_zero.symm
        · intro ω _; split_ifs <;> simp [PMF.apply_ne_top]
      have hprod_sum : (∑ ω₁, ∑ ω₂,
          if S.rvPair ω₁ = m ∧ S.rvPair ω₂ = m ∧ blockZ ω₁ i ≠ blockZ ω₂ i then
            (c (ω₁, ω₂)).toReal else 0) =
          (pm m).toReal * (2 * qm * (1 - qm)) := by
        have hterm : ∀ ω₁ ω₂,
            (if S.rvPair ω₁ = m ∧ S.rvPair ω₂ = m ∧ blockZ ω₁ i ≠ blockZ ω₂ i then
              (c (ω₁, ω₂)).toReal else 0) =
            (pm m).toReal *
              ((if S.rvPair ω₁ = m ∧ blockZ ω₁ i = false then
                  (p ω₁).toReal / (pm m).toReal else 0) *
                (if S.rvPair ω₂ = m ∧ blockZ ω₂ i = true then
                  (p ω₂).toReal / (pm m).toReal else 0) +
               (if S.rvPair ω₁ = m ∧ blockZ ω₁ i = true then
                  (p ω₁).toReal / (pm m).toReal else 0) *
                (if S.rvPair ω₂ = m ∧ blockZ ω₂ i = false then
                  (p ω₂).toReal / (pm m).toReal else 0)) := by
          intro ω₁ ω₂
          have hpm_pos : (pm m).toReal ≠ 0 :=
            (ENNReal.toReal_pos hm0 (pm.apply_ne_top m)).ne'
          by_cases hm1 : S.rvPair ω₁ = m <;> by_cases hm2 : S.rvPair ω₂ = m
          · have hpair : S.rvPair ω₁ = S.rvPair ω₂ := hm1.trans hm2.symm
            have hc_eq : (c (ω₁, ω₂)).toReal = (p ω₁).toReal * (p ω₂).toReal / (pm m).toReal := by
              dsimp only [c]; rw [coupledBlockPMF_apply]
              simp only [hpair, ↓reduceIte, hm2, ENNReal.toReal_div, ENNReal.toReal_mul]; rfl
            cases h1 : blockZ ω₁ i <;> cases h2 : blockZ ω₂ i
            · simp
            · simp only [hm1, hm2, ne_eq, Bool.false_eq_true, not_false_eq_true,
                and_self, ↓reduceIte, Bool.true_eq_false, and_false, zero_mul, add_zero, hc_eq]
              field_simp [hpm_pos]
            · simp only [hm1, hm2, ne_eq, Bool.true_eq_false, not_false_eq_true,
                and_self, ↓reduceIte, Bool.false_eq_true, and_false, zero_mul, zero_add, hc_eq]
              field_simp [hpm_pos]
            · simp
          · simp only [hm1, hm2, and_false, false_and, ↓reduceIte, mul_zero, add_zero]
          · simp only [hm1, false_and, ↓reduceIte, zero_mul, add_zero, mul_zero]
          · simp only [hm1, false_and, ↓reduceIte, zero_mul, add_zero, mul_zero]
        simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
        congr 1
        have hsum1 : (∑ x, ∑ y,
            (if S.rvPair x = m ∧ blockZ x i = false then (p x).toReal / (pm m).toReal else 0) *
              (if S.rvPair y = m ∧ blockZ y i = true then (p y).toReal / (pm m).toReal else 0)) =
            qm * (1 - qm) := by
          rw [← Finset.sum_mul_sum, hfib_sum false, hfib_sum true, hqm1]
        have hsum2 : (∑ x, ∑ y,
            (if S.rvPair x = m ∧ blockZ x i = true then (p x).toReal / (pm m).toReal else 0) *
              (if S.rvPair y = m ∧ blockZ y i = false then (p y).toReal / (pm m).toReal else 0)) =
            (1 - qm) * qm := by
          rw [← Finset.sum_mul_sum, hfib_sum true, hfib_sum false, hqm1]
        rw [hsum1, hsum2]; ring
      rw [Fintype.sum_prod_type]
      exact hprod_sum
  have hmean : ∑ m : Fin S.L₁ × Fin S.L₂, (pm m).toReal *
      (if hm : pm m = 0 then 0 else
        ((p.fiberCond S.rvPair m hm).map (fun ω ↦ blockZ ω i) false).toReal) = pZ0 := by
    rw [← hpZ0, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · have hsplit_z : ∀ ω : Fin n → (Bool × Bool × Bool),
          (if false = blockZ ω i then (p ω).toReal else 0) =
            ∑ m : Fin S.L₁ × Fin S.L₂,
              if S.rvPair ω = m ∧ blockZ ω i = false then (p ω).toReal else 0 := fun ω ↦ by
        rw [Finset.sum_eq_single (S.rvPair ω)]
        · by_cases h : blockZ ω i = false
          · have ht : false = blockZ ω i := h.symm
            split_ifs <;> simp_all
          · have hf : false ≠ blockZ ω i := fun h0 ↦ h h0.symm
            split_ifs <;> simp_all
        · intro m _ hm
          have hne : S.rvPair ω ≠ m := hm.symm
          simp only [hne, false_and, ↓reduceIte]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      trans ∑ ω, if false = blockZ ω i then (p ω).toReal else 0
      · trans ∑ m, ∑ ω, if S.rvPair ω = m ∧ blockZ ω i = false then (p ω).toReal else 0
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          by_cases hm0 : pm m = 0
          · simp only [hm0, ENNReal.toReal_zero, zero_mul, ↓reduceDIte]
            refine (Finset.sum_eq_zero fun ω _ ↦ ?_).symm
            by_cases h : S.rvPair ω = m ∧ blockZ ω i = false
            · have hp0 : p ω = 0 := by
                by_contra hne
                have hmem := (PMF.mem_support_map_iff S.rvPair p m).2
                  ⟨ω, (p.mem_support_iff _).2 hne, h.1⟩
                exact (pm.mem_support_iff m).1 hmem hm0
              simp only [h, hp0, ENNReal.toReal_zero, ite_self]
            · simp only [h, ↓reduceIte]
          · simp only [hm0, ↓reduceDIte]
            let f := p.fiberCond S.rvPair m hm0
            have hf_eq : (f.map (fun ω ↦ blockZ ω i) false).toReal =
                ∑ ω, if S.rvPair ω = m ∧ blockZ ω i = false then
                  (p ω).toReal / (pm m).toReal else 0 := by
              conv_lhs => rw [PMF.map_apply, tsum_fintype]
              rw [ENNReal.toReal_sum]
              · refine Finset.sum_congr rfl fun ω _ ↦ ?_
                split_ifs with h1 h2 h2
                · rw [PMF.fiberCond_apply,
                    Set.indicator_of_mem (show ω ∈ S.rvPair ⁻¹' {m} from h2.1),
                    ENNReal.toReal_mul, ENNReal.toReal_inv, ← div_eq_mul_inv]
                · have hne : ω ∉ S.rvPair ⁻¹' {m} := fun hm ↦ h2 ⟨hm, h1.symm⟩
                  rw [PMF.fiberCond_apply, Set.indicator_of_notMem hne, zero_mul,
                    ENNReal.toReal_zero]
                · exact absurd h2.2.symm h1
                · exact ENNReal.toReal_zero
              · intro ω _; split_ifs <;> simp [PMF.apply_ne_top]
            change (pm m).toReal * (f.map (fun ω ↦ blockZ ω i) false).toReal = _
            rw [hf_eq, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω _ ↦ ?_
            have hpm_pos : (pm m).toReal ≠ 0 :=
              (ENNReal.toReal_pos hm0 (pm.apply_ne_top m)).ne'
            split_ifs
            · exact mul_div_cancel₀ _ hpm_pos
            · exact mul_zero _
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun ω _ ↦ (hsplit_z ω).symm
      · refine Finset.sum_congr rfl fun ω _ ↦ ?_
        split_ifs <;> simp
    · intro ω _; split_ifs <;> simp [PMF.apply_ne_top]
  let qm : (Fin S.L₁ × Fin S.L₂) → ℝ := fun m ↦
    if hm : pm m = 0 then 0 else ((p.fiberCond S.rvPair m hm).map (fun ω ↦ blockZ ω i) false).toReal
  have hsum_pm : ∑ m : Fin S.L₁ × Fin S.L₂, (pm m).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun m _ ↦ pm.apply_ne_top m),
      (tsum_fintype pm).symm.trans pm.tsum_coe, ENNReal.toReal_one]
  calc
    coordZDist μ S i
      = ∑ m, (pm m).toReal * (2 * qm m * (1 - qm m)) := hcoord
    _ ≤ ∑ m, (pm m).toReal * (2 * pZ0 * (1 - pZ0) + 2 * (1 - 2 * pZ0) * (qm m - pZ0)) := by
        refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        nlinarith [sq_nonneg (qm m - pZ0)]
    _ = ∑ m, ((2 * pZ0 * (1 - pZ0)) * (pm m).toReal +
          (2 * (1 - 2 * pZ0)) * ((pm m).toReal * qm m) -
          (2 * (1 - 2 * pZ0) * pZ0) * (pm m).toReal) :=
        Finset.sum_congr rfl fun m _ ↦ by ring
    _ = 2 * pZ0 * (1 - pZ0) * (∑ m, (pm m).toReal) +
          2 * (1 - 2 * pZ0) * (∑ m, (pm m).toReal * qm m - pZ0 * ∑ m, (pm m).toReal) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, ← Finset.mul_sum]
        ring
    _ = 2 * pZ0 * (1 - pZ0) := by
        rw [hsum_pm, hmean]; ring

/-- **Lemma 3 (``, lines 236–237, 282–301)**: for any binary $Z$ source
with $p = P(Z = 0)$ and any coding scheme `S`, $d_{\mathrm{avg}}(\mathbf{Z}) \le 2 p (1 - p)$. -/
theorem avgZDist_le (μ : PMF (Bool × Bool × Bool)) {n : ℕ} (S : XorCodingScheme Bool n) :
    avgZDist μ S ≤ 2 * (μ.map sourceZ false).toReal * (1 - (μ.map sourceZ false).toReal) := by
  have hp0 : 0 ≤ (μ.map sourceZ false).toReal := ENNReal.toReal_nonneg
  have hp1 : (μ.map sourceZ false).toReal ≤ 1 := by
    let pZ := μ.map sourceZ
    have h1 : pZ false + pZ true = 1 := by
      simpa [Fintype.sum_bool, add_comm] using (tsum_fintype pZ).symm.trans pZ.tsum_coe
    have hsum : (pZ false).toReal + (pZ true).toReal = 1 := by
      rw [← ENNReal.toReal_add (pZ.apply_ne_top _) (pZ.apply_ne_top _), h1, ENNReal.toReal_one]
    have ht : 0 ≤ (pZ true).toReal := ENNReal.toReal_nonneg
    change (pZ false).toReal ≤ 1
    linarith
  by_cases hn : n = 0
  · subst hn
    have h0 : avgZDist μ S = 0 := by simp [avgZDist_def, normHammingDist_def]
    rw [h0]
    exact mul_nonneg (mul_nonneg (by norm_num) hp0) (sub_nonneg.2 hp1)
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hn_real : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
    rw [avgZDist_eq_sum_coordZDist μ S, div_le_iff₀ hn_real]
    calc
      ∑ i : Fin n, coordZDist μ S i
        ≤ ∑ _ : Fin n, 2 * (μ.map sourceZ false).toReal *
            (1 - (μ.map sourceZ false).toReal) :=
          Finset.sum_le_sum fun i _ ↦ coordZDist_bool_le μ S i
      _ = 2 * (μ.map sourceZ false).toReal * (1 - (μ.map sourceZ false).toReal) * n := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Equation `\eqref{eq:zeroErrorEq4}` (lines 204–220)**: for any source `μ` with
$Z \in \{0, 1\}$, $p = P(Z = 0)$, and any coding scheme `S`,
$$H_2(\tilde{\mathbf{Z}} \mid \mathbf{Z}) \le
n \Bigl(p \, h_b\!\left(\frac{d_{\mathrm{avg}}(\mathbf{Z})}{2p}\right) +
(1 - p) \, h_b\!\left(\frac{d_{\mathrm{avg}}(\mathbf{Z})}{2(1 - p)}\right)\Bigr).$$ -/
theorem condEntropy_blockZ_snd_given_fst_le (μ : PMF (Bool × Bool × Bool)) {n : ℕ}
    (S : XorCodingScheme Bool n) :
    condEntropyRVBits (coupledBlockPMF μ S) (fun q ↦ blockZ q.2) (fun q ↦ blockZ q.1) ≤
      (n : ℝ) * ((μ.map sourceZ false).toReal *
          realBinaryEntropyBits (avgZDist μ S / (2 * (μ.map sourceZ false).toReal)) +
        (1 - (μ.map sourceZ false).toReal) *
          realBinaryEntropyBits (avgZDist μ S / (2 * (1 - (μ.map sourceZ false).toReal)))) := by
  let c := coupledBlockPMF μ S
  let p0 := (μ.map sourceZ false).toReal
  by_cases hn : n = 0
  · subst hn
    have h0 : condEntropyRVBits c (fun q ↦ blockZ q.2) (fun q ↦ blockZ q.1) = 0 :=
      (condEntropyRVBits_eq_zero_iff c _ _).2 fun _ _ _ _ _ ↦ Subsingleton.elim _ _
    change condEntropyRVBits c (fun q ↦ blockZ q.2) (fun q ↦ blockZ q.1) ≤ _
    rw [h0]; simp
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hn_real : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
    have hpi := condEntropyRVBits_pi_le_sum c (fun q ↦ blockZ q.2) (fun q ↦ blockZ q.1)
    have hcomp : ∀ i : Fin n,
        condEntropyRVBits c (fun q ↦ blockZ q.2 i) (fun q ↦ blockZ q.1) ≤
          condEntropyRVBits c (fun q ↦ blockZ q.2 i) (fun q ↦ blockZ q.1 i) := fun i ↦
      condEntropyRVBits_le_comp_right c (fun q ↦ blockZ q.2 i) (fun q ↦ blockZ q.1)
        (fun z ↦ z i)
    have hp_i : ∀ i : Fin n, (c.map (fun q ↦ blockZ q.1 i) false).toReal = p0 ∧
        (c.map (fun q ↦ blockZ q.1 i) true).toReal = 1 - p0 := fun i ↦ by
      have hmap : c.map (fun q ↦ blockZ q.1 i) = μ.map sourceZ := by
        have hc : c.map (fun q ↦ blockZ q.1 i) =
            ((blockSourcePMF μ n).map (fun ω (j : Fin n) ↦ sourceZ (ω j))).map
              (fun f ↦ f i) := by
          have h1 : c.map (fun q ↦ blockZ q.1 i) =
              ((c.map Prod.fst).map (fun ω (j : Fin n) ↦ sourceZ (ω j))).map (fun f ↦ f i) := by
            rw [PMF.map_comp, PMF.map_comp]; rfl
          rw [h1, coupledBlockPMF_map_fst]
        rw [hc, blockSourcePMF_map_pi, pmf_pi_map_eval]
      let pZi := c.map (fun q ↦ blockZ q.1 i)
      have hf : (pZi false).toReal = p0 := by rw [show pZi = μ.map sourceZ from hmap]
      have h1 : pZi false + pZi true = 1 := by
        simpa [Fintype.sum_bool, add_comm] using (tsum_fintype pZi).symm.trans pZi.tsum_coe
      have hsum : (pZi false).toReal + (pZi true).toReal = 1 := by
        rw [← ENNReal.toReal_add (pZi.apply_ne_top _) (pZi.apply_ne_top _), h1, ENNReal.toReal_one]
      exact ⟨hf, by linarith⟩
    have hsingle : ∀ i : Fin n,
        condEntropyRVBits c (fun q ↦ blockZ q.2 i) (fun q ↦ blockZ q.1 i) =
          perspectiveBinEntropy p0 (coordZDist μ S i / 2) +
            perspectiveBinEntropy (1 - p0) (coordZDist μ S i / 2) := fun i ↦ by
      rw [condEntropyRVBits_bool_eq_sum_perspectiveBinEntropy, Fintype.sum_bool]
      let Q : PMF (Bool × Bool) := c.map fun q ↦ (blockZ q.1 i, blockZ q.2 i)
      have hpair := coordZDist_bool_eq_two_mul_offdiag μ S i
      have h01 : (c.map (fun q ↦ (blockZ q.2 i, blockZ q.1 i)) (false, true)).toReal =
          coordZDist μ S i / 2 := by
        have hq : c.map (fun q ↦ (blockZ q.2 i, blockZ q.1 i)) (false, true) = Q (true, false) := by
          rw [PMF.map_apply, PMF.map_apply]
          refine tsum_congr fun q ↦ ?_
          by_cases h : (blockZ q.2 i, blockZ q.1 i) = (false, true)
          · have h1 : (false, true) = (blockZ q.2 i, blockZ q.1 i) := h.symm
            have h2 : (true, false) = (blockZ q.1 i, blockZ q.2 i) :=
              Prod.ext (congrArg Prod.snd h).symm (congrArg Prod.fst h).symm
            simp only [h1, h2, ↓reduceIte]
          · have h1 : (false, true) ≠ (blockZ q.2 i, blockZ q.1 i) := fun hp ↦ h hp.symm
            have h2 : (true, false) ≠ (blockZ q.1 i, blockZ q.2 i) := fun hp ↦ h
              (Prod.ext (congrArg Prod.snd hp).symm (congrArg Prod.fst hp).symm)
            simp only [h1, h2, ↓reduceIte]
        rw [hq, ← hpair.2]; linarith [hpair.1]
      have h00 : (c.map (fun q ↦ (blockZ q.2 i, blockZ q.1 i)) (false, false)).toReal =
          p0 - coordZDist μ S i / 2 := by
        have hcomp : c.map (fun q ↦ blockZ q.1 i) =
            (c.map (fun q ↦ (blockZ q.2 i, blockZ q.1 i))).map Prod.snd := by
          rw [PMF.map_comp]; rfl
        have hmarg : c.map (fun q ↦ blockZ q.1 i) false =
            (c.map (fun q ↦ (blockZ q.2 i, blockZ q.1 i))) (false, false) +
              (c.map (fun q ↦ (blockZ q.2 i, blockZ q.1 i))) (true, false) := by
          rw [hcomp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool]
          rw [Finset.sum_eq_single false, Finset.sum_eq_single false]
          · simp only [↓reduceIte, add_comm]
          · intro z' _ hz'; simp [hz'.symm]
          · intro hz; exact False.elim (hz (Finset.mem_univ _))
          · intro z' _ hz'; simp [hz'.symm]
          · intro hz; exact False.elim (hz (Finset.mem_univ _))
        have hmarg_r := congrArg ENNReal.toReal hmarg
        rw [ENNReal.toReal_add ((c.map _).apply_ne_top _) ((c.map _).apply_ne_top _)] at hmarg_r
        have h10 : (c.map (fun q ↦ (blockZ q.2 i, blockZ q.1 i)) (true, false)).toReal =
            coordZDist μ S i / 2 := by
          have hq : c.map (fun q ↦ (blockZ q.2 i, blockZ q.1 i)) (true, false) =
              Q (false, true) := by
            rw [PMF.map_apply, PMF.map_apply]
            refine tsum_congr fun q ↦ ?_
            by_cases h : (blockZ q.2 i, blockZ q.1 i) = (true, false)
            · have h1 : (true, false) = (blockZ q.2 i, blockZ q.1 i) := h.symm
              have h2 : (false, true) = (blockZ q.1 i, blockZ q.2 i) :=
                Prod.ext (congrArg Prod.snd h).symm (congrArg Prod.fst h).symm
              simp only [h1, h2, ↓reduceIte]
            · have h1 : (true, false) ≠ (blockZ q.2 i, blockZ q.1 i) := fun hp ↦ h hp.symm
              have h2 : (false, true) ≠ (blockZ q.1 i, blockZ q.2 i) := fun hp ↦ h
                (Prod.ext (congrArg Prod.snd hp).symm (congrArg Prod.fst hp).symm)
              simp only [h1, h2, ↓reduceIte]
          rw [hq]; linarith [hpair.1]
        linarith [(hp_i i).1]
      rw [(hp_i i).1, (hp_i i).2, h00, h01, perspectiveBinEntropy_sub_self, add_comm]
    have hbounds : ∀ i : Fin n,
        0 ≤ coordZDist μ S i / 2 ∧ coordZDist μ S i / 2 ≤ p0 ∧
          coordZDist μ S i / 2 ≤ 1 - p0 := fun i ↦ by
      have hnonneg : 0 ≤ coordZDist μ S i / 2 := div_nonneg (coordZDist_nonneg _ _ _) (by norm_num)
      have hle_p0 : coordZDist μ S i / 2 ≤ p0 := by
        have hcomp : c.map (fun q ↦ blockZ q.1 i) =
            (c.map (fun q ↦ (blockZ q.1 i, blockZ q.2 i))).map Prod.fst := by
          rw [PMF.map_comp]; rfl
        have h1 : (c.map (fun q ↦ (blockZ q.1 i, blockZ q.2 i)) (false, true)) ≤
            (c.map (fun q ↦ (blockZ q.1 i, blockZ q.2 i))).map Prod.fst false := by
          let Q := c.map (fun q ↦ (blockZ q.1 i, blockZ q.2 i))
          change Q (false, true) ≤ (Q.map Prod.fst) false
          conv_rhs =>
            rw [PMF.map_apply, tsum_fintype]
            simp [Fintype.sum_prod_type, Fintype.sum_bool]
          exact le_self_add
        rw [← hcomp] at h1
        have h1r := ENNReal.toReal_mono ((c.map _).apply_ne_top _) h1
        rw [(hp_i i).1] at h1r
        linarith [(coordZDist_bool_eq_two_mul_offdiag μ S i).1]
      have hle_p1 : coordZDist μ S i / 2 ≤ 1 - p0 := by
        have hcomp : c.map (fun q ↦ blockZ q.1 i) =
            (c.map (fun q ↦ (blockZ q.1 i, blockZ q.2 i))).map Prod.fst := by
          rw [PMF.map_comp]; rfl
        have h1 : (c.map (fun q ↦ (blockZ q.1 i, blockZ q.2 i)) (true, false)) ≤
            (c.map (fun q ↦ (blockZ q.1 i, blockZ q.2 i))).map Prod.fst true := by
          let Q := c.map (fun q ↦ (blockZ q.1 i, blockZ q.2 i))
          change Q (true, false) ≤ (Q.map Prod.fst) true
          conv_rhs =>
            rw [PMF.map_apply, tsum_fintype]
            simp [Fintype.sum_prod_type, Fintype.sum_bool]
          exact le_add_self
        rw [← hcomp] at h1
        have h1r := ENNReal.toReal_mono ((c.map _).apply_ne_top _) h1
        rw [(hp_i i).2] at h1r
        have hpair := coordZDist_bool_eq_two_mul_offdiag μ S i
        linarith [hpair.1, hpair.2]
      exact ⟨hnonneg, hle_p0, hle_p1⟩
    have hsum1 := sum_perspectiveBinEntropy_le (Finset.univ : Finset (Fin n))
      (a := fun _ ↦ p0) (b := fun i ↦ coordZDist μ S i / 2)
      (fun i _ ↦ (hbounds i).1) (fun i _ ↦ (hbounds i).2.1)
    have hsum2 := sum_perspectiveBinEntropy_le (Finset.univ : Finset (Fin n))
      (a := fun _ ↦ 1 - p0) (b := fun i ↦ coordZDist μ S i / 2)
      (fun i _ ↦ (hbounds i).1) (fun i _ ↦ (hbounds i).2.2)
    have hsum_b : ∑ i : Fin n, coordZDist μ S i / 2 = (n : ℝ) * (avgZDist μ S / 2) := by
      rw [← Finset.sum_div, avgZDist_eq_sum_coordZDist μ S]
      field_simp [hn_real.ne']
    have hsum_a1 : (∑ _ : Fin n, p0) = (n : ℝ) * p0 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hsum_a2 : (∑ _ : Fin n, (1 - p0)) = (n : ℝ) * (1 - p0) := by
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hsum_a1, hsum_b, perspectiveBinEntropy_mul_left] at hsum1
    rw [hsum_a2, hsum_b, perspectiveBinEntropy_mul_left] at hsum2
    have hdiv1 : perspectiveBinEntropy p0 (avgZDist μ S / 2) =
        p0 * realBinaryEntropyBits (avgZDist μ S / (2 * p0)) := by
      rw [perspectiveBinEntropy_def, div_div, mul_comm 2 p0]
    have hdiv2 : perspectiveBinEntropy (1 - p0) (avgZDist μ S / 2) =
        (1 - p0) * realBinaryEntropyBits (avgZDist μ S / (2 * (1 - p0))) := by
      rw [perspectiveBinEntropy_def, div_div, mul_comm 2 (1 - p0)]
    calc
      condEntropyRVBits c (fun q ↦ blockZ q.2) (fun q ↦ blockZ q.1)
        ≤ ∑ i : Fin n, condEntropyRVBits c (fun q ↦ blockZ q.2 i) (fun q ↦ blockZ q.1) := hpi
      _ ≤ ∑ i : Fin n, condEntropyRVBits c (fun q ↦ blockZ q.2 i) (fun q ↦ blockZ q.1 i) :=
          Finset.sum_le_sum fun i _ ↦ hcomp i
      _ = (∑ i : Fin n, perspectiveBinEntropy p0 (coordZDist μ S i / 2)) +
            (∑ i : Fin n, perspectiveBinEntropy (1 - p0) (coordZDist μ S i / 2)) := by
          simp_rw [hsingle, Finset.sum_add_distrib]
      _ ≤ (n : ℝ) * (p0 * realBinaryEntropyBits (avgZDist μ S / (2 * p0)) +
            (1 - p0) * realBinaryEntropyBits (avgZDist μ S / (2 * (1 - p0)))) := by
          rw [mul_add, ← hdiv1, ← hdiv2]; linarith

end ZDistance

end Papers.arxiv_2102_00697

end
