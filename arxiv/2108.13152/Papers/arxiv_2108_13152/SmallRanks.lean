module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reemon Spector, "On the Smallest
   Non-trivial Action of SAut(Fn) for Small n", arXiv:2108.13152,
   https://arxiv.org/abs/2108.13152. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Diagonal
public import Papers.arxiv_2108_13152.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases

/-!
# Background Identities and Small-Rank Actions of $\mathrm{SAut}(F_n)$ ($n \in \{1, 2\}$)

This module formalizes the explicit background identities from Sections 2.1--2.2 and the sharp
rank-$1$ and rank-$2$ action theorems (Propositions 3.1 and 3.2) of Reemon Spector, *"On the
Smallest Non-trivial Action of $\mathrm{SAut}(F_n)$ for Small $n$"* (`arXiv:2108.13152v2`,
`main.tex`, lines 46--144), proved under standard Lean axioms:

- **Section 2.1 (``, `main.tex:47-85`)**: explicit generator formula
  `symmNextHom_swap_last_of` for $\sigma_{i(n+1)}$, abelianization matrix identities
  `abMatrix_swapAut`, `abMatrix_flipAut`, and `abMatrix_symmNextHom_swap_last`, and the faithful
  actions `signedPointAction` and `evenSignedPointAction` of $B_n$ and $D_n'$ on the $2n$ signed
  points `Fin n × Bool`.
- **Section 2.2 (``, `main.tex:86-110`)**: Gersten's presentation relations
  $(r_1)$--$(r_4)$ with independent $\pm 1$ unit exponents (`u₁ u₂ : ℤˣ`), together with the
  explicit signed-permutation factorizations $\lambda_{ij} \lambda_{ji}^{-1} \rho_{ij} =
  \varepsilon_i \sigma_{ij}$ and $\rho_{ij} \rho_{ji}^{-1} \lambda_{ij} =
  \sigma_{ij} \varepsilon_j$.
- **Proposition 3.1 (``, `main.tex:113-128`)**: explicit isomorphism
  $F_1 \simeq^* \mathrm{Multiplicative}\,\mathbb{Z}$, classification of
  $\mathrm{Aut}(\mathbb{Z}) = \{\mathrm{id}, -\mathrm{id}\}$, triviality
  $\mathrm{SAut}(F_1) = \bot$, and triviality of every action of $\mathrm{SAut}(F_1)$ on any set.
- **Proposition 3.2 (``, `main.tex:129-144`)**: Conrad's surjective character
  $\chi : \mathrm{SL}_2(\mathbb{Z}) \twoheadrightarrow
  \mathrm{Multiplicative}(\mathbb{Z}/12\mathbb{Z})$, its sixth-power quotient to
  $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$, the induced nontrivial $2$-point action
  `conradSpecialAutTwoPerm` via $\mathrm{ab}_+ : \mathrm{SAut}(F_2) \twoheadrightarrow
  \mathrm{SL}_2(\mathbb{Z})$ alongside the mod-$2$ parity action `nontrivialActTwo`, and
  `smallestActionCard 2 = 2`.

## Main declarations

- `Papers.arxiv_2108_13152.symmNextHom_swap_last_of`,
  `Papers.arxiv_2108_13152.abMatrix_swapAut`,
  `Papers.arxiv_2108_13152.abMatrix_flipAut`,
  `Papers.arxiv_2108_13152.abMatrix_symmNextHom_swap_last`
- `Papers.arxiv_2108_13152.signedPointAction`,
  `Papers.arxiv_2108_13152.signedPointAction_injective`,
  `Papers.arxiv_2108_13152.evenSignedPointAction`,
  `Papers.arxiv_2108_13152.evenSignedPointAction_injective`,
  `Papers.arxiv_2108_13152.card_signedPoints`
- `Papers.arxiv_2108_13152.gersten_r1_rho_units`,
  `Papers.arxiv_2108_13152.gersten_r1_lambda_units`,
  `Papers.arxiv_2108_13152.gersten_r1_rho_lambda_units`,
  `Papers.arxiv_2108_13152.gersten_r2_rho`,
  `Papers.arxiv_2108_13152.gersten_r2_lambda`,
  `Papers.arxiv_2108_13152.gersten_r3_units`,
  `Papers.arxiv_2108_13152.gersten_r4_demystify`,
  `Papers.arxiv_2108_13152.gersten_r4_demystify_right`,
  `Papers.arxiv_2108_13152.gersten_r4_left`,
  `Papers.arxiv_2108_13152.gersten_r4_right`
- `Papers.arxiv_2108_13152.freeGroupOneMulEquivInt`,
  `Papers.arxiv_2108_13152.mulAutMultiplicativeInt_eq_refl_or_inv`,
  `Papers.arxiv_2108_13152.specialAut_one_eq_bot`,
  `Papers.arxiv_2108_13152.subsingleton_specialAut_one`,
  `Papers.arxiv_2108_13152.hom_specialAut_one_eq_one`,
  `Papers.arxiv_2108_13152.smul_eq_self_of_specialAut_one`,
  `Papers.arxiv_2108_13152.not_nontrivialActionCard_one`
- `Papers.arxiv_2108_13152.conradExp`,
  `Papers.arxiv_2108_13152.conradHom`,
  `Papers.arxiv_2108_13152.conradHom_surjective`,
  `Papers.arxiv_2108_13152.zmod12PowSixHom`,
  `Papers.arxiv_2108_13152.conradSpecialAutTwoPerm`,
  `Papers.arxiv_2108_13152.conradSpecialAutTwoPerm_ne_one`,
  `Papers.arxiv_2108_13152.nontrivialActTwo`,
  `Papers.arxiv_2108_13152.nontrivialActTwo_ne_one`,
  `Papers.arxiv_2108_13152.nontrivialActionCard_two_two`,
  `Papers.arxiv_2108_13152.hom_specialAut_two_eq_one_of_card_lt`,
  `Papers.arxiv_2108_13152.smul_eq_self_of_specialAut_two_of_card_lt`,
  `Papers.arxiv_2108_13152.smul_eq_self_of_specialAut_two_of_enatCard_lt`,
  `Papers.arxiv_2108_13152.smallestActionCard_two`

## Source correspondence

- `main.tex`: Section 2.1 (``, `main.tex:47-85`),
  Section 2.2 (``, `main.tex:86-110`), Proposition 3.1 (``,
  `main.tex:113-128`), and Proposition 3.2 (``, `main.tex:129-144`).

## Formalization Notes

In Proposition 3.2 (`main.tex:135, 143`), $\mathrm{SAut}(F_2)$ is written as isomorphic to
$\mathrm{SL}_2(\mathbb{Z})$; in fact $\mathrm{ab}_+ : \mathrm{SAut}(F_2) \twoheadrightarrow
\mathrm{SL}_2(\mathbb{Z})$ is surjective with nontrivial inner-automorphism kernel
$\mathrm{Inn}(F_2) \cong F_2$, which suffices without change to pull back Conrad's character to a
surjective homomorphism $\mathrm{SAut}(F_2) \twoheadrightarrow \mathbb{Z}/2\mathbb{Z}$.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2108_13152

/-! ### Abelianization Matrices and Faithful Signed-Point Actions of $B_n$ and $D_n'$ -/

/-- Action of the stabilized transposition $\sigma_{i(n+1)} \in S_{n+1}$ on free-group basis
elements: $a_i \mapsto a_i^{-1}$ and $a_k \mapsto a_k a_i^{-1}$ for $k \ne i$. -/
theorem symmNextHom_swap_last_of {n : ℕ} (i k : Fin n) :
    FreeGroup.symmNextHom n (Equiv.swap i.castSucc (Fin.last n)) (FreeGroup.of k) =
      if k = i then (FreeGroup.of i)⁻¹ else FreeGroup.of k * (FreeGroup.of i)⁻¹ := by
  rw [FreeGroup.symmNextHom_of, Equiv.swap_apply_right, Fin.lastCases_castSucc]
  split_ifs with hki
  · subst hki
    rw [Equiv.swap_apply_left, Fin.lastCases_last, one_mul]
  · rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_inj.ne.mpr hki) (Fin.castSucc_ne_last k),
      Fin.lastCases_castSucc]

/-- Under abelianization, the basis transposition $\sigma_{ij}$ maps to the identity matrix with
rows $i$ and $j$ swapped. -/
theorem abMatrix_swapAut {n : ℕ} (i j : Fin n) :
    FreeGroup.abMatrix (FreeGroup.swapAut i j) =
      fun r c ↦ (1 : Matrix (Fin n) (Fin n) ℤ) (Equiv.swap i j r) c := by
  ext r c
  rw [FreeGroup.abMatrix_apply, FreeGroup.swapAut_of, FreeGroup.expSum_of, Matrix.one_apply]
  by_cases h : Equiv.swap i j c = r
  · have h' : Equiv.swap i j r = c := by
      rw [← h, Equiv.swap_apply_self]
    simp [h, h']
  · have h' : Equiv.swap i j r ≠ c := fun hrc ↦ h (by rw [← hrc, Equiv.swap_apply_self])
    simp [h, h']

/-- Under abelianization, the basis sign flip $\varepsilon_i$ maps to the diagonal matrix with
$-1$ in position $(i, i)$ and $1$ elsewhere on the diagonal. -/
theorem abMatrix_flipAut {n : ℕ} (i : Fin n) :
    FreeGroup.abMatrix (FreeGroup.flipAut i) =
      Matrix.diagonal fun r ↦ if r = i then (-1 : ℤ) else 1 := by
  ext r c
  rw [FreeGroup.abMatrix_apply, FreeGroup.flipAut_of, Matrix.diagonal_apply]
  by_cases hrc : r = c
  · subst hrc
    by_cases hri : r = i <;> simp [hri]
  · by_cases hci : c = i
    · subst hci; simp [hrc, Ne.symm hrc]
    · simp [hrc, hci, Ne.symm hrc]

/-- Under abelianization, $\sigma_{i(n+1)}$ maps to the matrix agreeing with the identity matrix
outside row $i$ and having all entries equal to $-1$ in row $i$. -/
theorem abMatrix_symmNextHom_swap_last {n : ℕ} (i : Fin n) (r c : Fin n) :
    FreeGroup.abMatrix (FreeGroup.symmNextHom n (Equiv.swap i.castSucc (Fin.last n))) r c =
      if r = i then -1 else (1 : Matrix (Fin n) (Fin n) ℤ) r c := by
  rw [FreeGroup.abMatrix_apply, symmNextHom_swap_last_of, Matrix.one_apply]
  by_cases hci : c = i
  · subst hci
    by_cases hri : r = c
    · subst hri; simp
    · simp [hri, Ne.symm hri]
  · simp only [hci, ↓reduceIte, FreeGroup.expSum_mul, FreeGroup.expSum_inv, FreeGroup.expSum_of]
    by_cases hri : r = i
    · subst hri; simp [hci]
    · by_cases hrc : r = c
      · subst hrc; simp [hri, Ne.symm hri]
      · simp [hri, Ne.symm hri, hrc, Ne.symm hrc]

/-- Signed-point permutation associated to $(\sigma, \varepsilon) \in S_n \ltimes
(\mathbb{Z}/2\mathbb{Z})^n$ acting on `Fin n × Bool` by $(k, b) \mapsto
(\sigma(k), b = \varepsilon(k))$. -/
@[expose] def signedPermToPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) :
    Equiv.Perm (Fin n × Bool) where
  toFun p := (σ p.1, p.2 == ε p.1)
  invFun p := (σ⁻¹ p.1, p.2 == ε (σ⁻¹ p.1))
  left_inv p := by
    rcases p with ⟨k, b⟩
    dsimp only
    have hinv : σ⁻¹ (σ k) = k := σ.symm_apply_apply k
    have hbool : ((b == ε k) == ε (σ⁻¹ (σ k))) = b := by
      rw [hinv]
      cases b <;> cases ε k <;> rfl
    exact Prod.ext hinv hbool
  right_inv p := by
    rcases p with ⟨k, b⟩
    dsimp only
    have hinv : σ (σ⁻¹ k) = k := σ.apply_symm_apply k
    have hbool : ((b == ε (σ⁻¹ k)) == ε (σ⁻¹ k)) = b := by
      cases b <;> cases ε (σ⁻¹ k) <;> rfl
    exact Prod.ext hinv hbool

@[simp, grind =]
theorem signedPermToPerm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool)
    (p : Fin n × Bool) :
    signedPermToPerm σ ε p = (σ p.1, p.2 == ε p.1) := rfl

private lemma signedPermToPerm_refl (n : ℕ) :
    signedPermToPerm (Equiv.refl (Fin n)) (fun _ ↦ true) = 1 :=
  Equiv.ext fun ⟨_, b⟩ ↦ Prod.ext rfl (by cases b <;> rfl)

private lemma signedPermToPerm_mul {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) (ε₁ ε₂ : Fin n → Bool) :
    signedPermToPerm (σ₁ * σ₂) (fun i ↦ ε₂ i == ε₁ (σ₂ i)) =
      signedPermToPerm σ₁ ε₁ * signedPermToPerm σ₂ ε₂ := by
  refine Equiv.ext fun ⟨k, b⟩ ↦ Prod.ext rfl ?_
  dsimp only [signedPermToPerm_apply, Equiv.Perm.mul_apply]
  cases b <;> cases ε₂ k <;> cases ε₁ (σ₂ k) <;> rfl

private lemma signedPermToPerm_injective {n : ℕ} {σ₁ σ₂ : Equiv.Perm (Fin n)}
    {ε₁ ε₂ : Fin n → Bool} (h : signedPermToPerm σ₁ ε₁ = signedPermToPerm σ₂ ε₂) :
    σ₁ = σ₂ ∧ ε₁ = ε₂ := by
  refine ⟨Equiv.ext fun k ↦ ?_, funext fun k ↦ ?_⟩
  · exact congrArg Prod.fst (DFunLike.congr_fun h (k, true))
  · have hb := congrArg Prod.snd (DFunLike.congr_fun h (k, true))
    dsimp only [signedPermToPerm_apply] at hb
    cases h1 : ε₁ k <;> cases h2 : ε₂ k <;> simp [h1, h2] at hb ⊢

private noncomputable def extractSignedPerm {n : ℕ} (g : FreeGroup.signedPermSubgroup n) :
    Equiv.Perm (Fin n) × (Fin n → Bool) :=
  (show ∃ p : Equiv.Perm (Fin n) × (Fin n → Bool), g.1 = FreeGroup.signedPermAut p.1 p.2 from
    let ⟨σ, ε, hg⟩ := g.2; ⟨(σ, ε), hg⟩).choose

private lemma extractSignedPerm_spec {n : ℕ} (g : FreeGroup.signedPermSubgroup n) :
    g.1 = FreeGroup.signedPermAut (extractSignedPerm g).1 (extractSignedPerm g).2 :=
  (show ∃ p : Equiv.Perm (Fin n) × (Fin n → Bool), g.1 = FreeGroup.signedPermAut p.1 p.2 from
    let ⟨σ, ε, hg⟩ := g.2; ⟨(σ, ε), hg⟩).choose_spec

private lemma extractSignedPerm_eq {n : ℕ} (g : FreeGroup.signedPermSubgroup n)
    (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (hg : g.1 = FreeGroup.signedPermAut σ ε) :
    extractSignedPerm g = (σ, ε) := by
  obtain ⟨hσ, hε⟩ := FreeGroup.signedPermAut_injective ((extractSignedPerm_spec g).symm.trans hg)
  exact Prod.ext hσ hε

/-- Natural action of the hyperoctahedral subgroup $B_n \le \mathrm{Aut}(F_n)$ on the $2n$ signed
points `Fin n × Bool`. -/
noncomputable def signedPointAction (n : ℕ) :
    FreeGroup.signedPermSubgroup n →* Equiv.Perm (Fin n × Bool) where
  toFun g := signedPermToPerm (extractSignedPerm g).1 (extractSignedPerm g).2
  map_one' := by
    have h := extractSignedPerm_eq (1 : FreeGroup.signedPermSubgroup n) (Equiv.refl (Fin n))
      (fun _ ↦ true) (FreeGroup.signedPermAut_refl n).symm
    rw [h, signedPermToPerm_refl]
  map_mul' g₁ g₂ := by
    let p₁ := extractSignedPerm g₁
    let p₂ := extractSignedPerm g₂
    have hmul : (g₁ * g₂).1 =
        FreeGroup.signedPermAut (p₁.1 * p₂.1) (fun i ↦ p₂.2 i == p₁.2 (p₂.1 i)) := by
      rw [Subgroup.coe_mul, extractSignedPerm_spec g₁, extractSignedPerm_spec g₂,
        FreeGroup.signedPermAut_mul_signedPermAut]
    have h := extractSignedPerm_eq (g₁ * g₂) (p₁.1 * p₂.1)
      (fun i ↦ p₂.2 i == p₁.2 (p₂.1 i)) hmul
    rw [h, signedPermToPerm_mul]

theorem signedPointAction_eq {n : ℕ} (g : FreeGroup.signedPermSubgroup n)
    (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (hg : g.1 = FreeGroup.signedPermAut σ ε) :
    signedPointAction n g = signedPermToPerm σ ε := by
  change signedPermToPerm (extractSignedPerm g).1 (extractSignedPerm g).2 = signedPermToPerm σ ε
  rw [extractSignedPerm_eq g σ ε hg]

@[simp, grind =]
theorem signedPointAction_signedPermAut {n : ℕ} (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) :
    signedPointAction n ⟨FreeGroup.signedPermAut σ ε, ⟨σ, ε, rfl⟩⟩ = signedPermToPerm σ ε :=
  signedPointAction_eq _ σ ε rfl

/-- The natural action of $B_n$ on `Fin n × Bool` is faithful. -/
theorem signedPointAction_injective (n : ℕ) : Function.Injective (signedPointAction n) := by
  rintro ⟨φ₁, σ₁, ε₁, rfl⟩ ⟨φ₂, σ₂, ε₂, rfl⟩ h
  rw [signedPointAction_signedPermAut, signedPointAction_signedPermAut] at h
  obtain ⟨rfl, rfl⟩ := signedPermToPerm_injective h
  rfl

/-- Inclusion of $D_n' \le \mathrm{SAut}(F_n)$ into $B_n \le \mathrm{Aut}(F_n)$. -/
@[expose] noncomputable def evenSignedPermToSignedPerm (n : ℕ) :
    FreeGroup.evenSignedPermSubgroup n →* FreeGroup.signedPermSubgroup n where
  toFun g := ⟨g.1.1, let ⟨σ, ε, _, _, h⟩ := g.2; ⟨σ, ε, h⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma evenSignedPermToSignedPerm_injective (n : ℕ) :
    Function.Injective (evenSignedPermToSignedPerm n) :=
  fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun y : FreeGroup.signedPermSubgroup n ↦ y.1) h))

/-- Natural action of $D_n' = (\mathbb{Z}/2\mathbb{Z})^{n-1} \rtimes A_n$ on the $2n$ signed
points `Fin n × Bool`. -/
noncomputable def evenSignedPointAction (n : ℕ) :
    FreeGroup.evenSignedPermSubgroup n →* Equiv.Perm (Fin n × Bool) :=
  (signedPointAction n).comp (evenSignedPermToSignedPerm n)

theorem evenSignedPointAction_eq {n : ℕ} (g : FreeGroup.evenSignedPermSubgroup n)
    (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (hg : g.1.1 = FreeGroup.signedPermAut σ ε) :
    evenSignedPointAction n g = signedPermToPerm σ ε :=
  signedPointAction_eq (evenSignedPermToSignedPerm n g) σ ε hg

/-- The natural action of $D_n'$ on `Fin n × Bool` is faithful. -/
theorem evenSignedPointAction_injective (n : ℕ) :
    Function.Injective (evenSignedPointAction n) :=
  (signedPointAction_injective n).comp (evenSignedPermToSignedPerm_injective n)

/-- The set of signed basis points `Fin n × Bool` has cardinality $2n$. -/
theorem card_signedPoints (n : ℕ) : Fintype.card (Fin n × Bool) = 2 * n := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-! ### Gersten's Relations $(r_1)$--$(r_4)$ with Unit Exponents and $(r_4)$ Factorization -/

private lemma commute_zpow_units {G : Type*} [Group G] {a b : G} (h : Commute a b)
    (u₁ u₂ : ℤˣ) : Commute (a ^ (u₁ : ℤ)) (b ^ (u₂ : ℤ)) :=
  h.zpow_zpow (u₁ : ℤ) (u₂ : ℤ)

/-- Gersten's relation $(r_1)$ for right transvections with independent $\pm 1$ exponents. -/
theorem gersten_r1_rho_units {n : ℕ} {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (u₁ u₂ : ℤˣ) :
    Commute (FreeGroup.rhoTransvection hij ^ (u₁ : ℤ))
      (FreeGroup.rhoTransvection hkl ^ (u₂ : ℤ)) :=
  commute_zpow_units (FreeGroup.transvection_r1_rho hij hkl hik hil hjk) u₁ u₂

/-- Gersten's relation $(r_1)$ for left transvections with independent $\pm 1$ exponents. -/
theorem gersten_r1_lambda_units {n : ℕ} {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (u₁ u₂ : ℤˣ) :
    Commute (FreeGroup.lambdaTransvection hij ^ (u₁ : ℤ))
      (FreeGroup.lambdaTransvection hkl ^ (u₂ : ℤ)) :=
  commute_zpow_units (FreeGroup.transvection_r1_lambda hij hkl hik hil hjk) u₁ u₂

/-- Gersten's mixed relation $(r_1)$ between right and left transvections with independent $\pm 1$
exponents. -/
theorem gersten_r1_rho_lambda_units {n : ℕ} {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l)
    (hil : i ≠ l) (hjk : j ≠ k) (u₁ u₂ : ℤˣ) :
    Commute (FreeGroup.rhoTransvection hij ^ (u₁ : ℤ))
      (FreeGroup.lambdaTransvection hkl ^ (u₂ : ℤ)) :=
  commute_zpow_units (FreeGroup.transvection_r1_rho_lambda hij hkl hil hjk) u₁ u₂

/-- Gersten's commutator relation $(r_2)$ for inverse right transvections:
$[\rho_{ij}^{-1}, \rho_{jk}^{-1}] = \rho_{ik}^{-1}$. -/
theorem gersten_r2_rho {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ⁅(FreeGroup.rhoTransvection hij)⁻¹, (FreeGroup.rhoTransvection hjk)⁻¹⁆ =
      (FreeGroup.rhoTransvection hik)⁻¹ := by
  ext1
  refine FreeGroup.mulAut_ext_of fun a ↦ ?_
  rw [commutatorElement_def]
  simp only [inv_inv, Subgroup.coe_mul, Subgroup.coe_inv, MulAut.mul_apply]
  by_cases hai : a = i
  · subst hai; simp [hij, hij.symm, hik.symm]
  · by_cases haj : a = j
    · subst haj; simp [hai, hjk.symm, hik.symm]
    · simp [hai, haj]

/-- Gersten's commutator relation $(r_2)$ for inverse left transvections:
$[\lambda_{ij}^{-1}, \lambda_{jk}^{-1}] = \lambda_{ik}^{-1}$. -/
theorem gersten_r2_lambda {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ⁅(FreeGroup.lambdaTransvection hij)⁻¹, (FreeGroup.lambdaTransvection hjk)⁻¹⁆ =
      (FreeGroup.lambdaTransvection hik)⁻¹ := by
  ext1
  refine FreeGroup.mulAut_ext_of fun a ↦ ?_
  rw [commutatorElement_def]
  simp only [inv_inv, Subgroup.coe_mul, Subgroup.coe_inv, MulAut.mul_apply]
  by_cases hai : a = i
  · subst hai; simp [hij, hij.symm, hik.symm]
  · by_cases haj : a = j
    · subst haj; simp [hai, hjk.symm, hik.symm]
    · simp [hai, haj]

/-- Gersten's relation $(r_3)$: $[\rho_{ij}^{\pm 1}, \lambda_{il}^{\pm 1}] = 1$ with independent
$\pm 1$ exponents. -/
theorem gersten_r3_units {n : ℕ} {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l) (u₁ u₂ : ℤˣ) :
    Commute (FreeGroup.rhoTransvection hij ^ (u₁ : ℤ))
      (FreeGroup.lambdaTransvection hil ^ (u₂ : ℤ)) :=
  commute_zpow_units (FreeGroup.transvection_r1_rho_lambda hij hil hil hij.symm) u₁ u₂

private lemma gersten_r4_left_eq_gerstenW {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    FreeGroup.lambdaTransvection hij * (FreeGroup.lambdaTransvection hij.symm)⁻¹ *
      FreeGroup.rhoTransvection hij = FreeGroup.gerstenW hij := by
  ext1
  refine FreeGroup.mulAut_ext_of fun k ↦ ?_
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, MulAut.mul_apply]
  by_cases hki : k = i
  · subst hki; simp [hij, hij.symm]
  · by_cases hkj : k = j
    · subst hkj; simp [hki]
    · simp [hki, hkj]

private lemma gersten_r4_right_eq_gerstenW {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    FreeGroup.rhoTransvection hij * (FreeGroup.rhoTransvection hij.symm)⁻¹ *
      FreeGroup.lambdaTransvection hij = FreeGroup.gerstenW hij := by
  ext1
  refine FreeGroup.mulAut_ext_of fun k ↦ ?_
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, MulAut.mul_apply]
  by_cases hki : k = i
  · subst hki; simp [hij, hij.symm]
  · by_cases hkj : k = j
    · subst hkj; simp [hki]
    · simp [hki, hkj]

/-- Signed-permutation factorization $\lambda_{ij} \lambda_{ji}^{-1} \rho_{ij} =
\varepsilon_i \sigma_{ij}$ explaining Gersten's relation $(r_4)$. -/
theorem gersten_r4_demystify {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (FreeGroup.lambdaTransvection hij * (FreeGroup.lambdaTransvection hij.symm)⁻¹ *
      FreeGroup.rhoTransvection hij).1 =
      FreeGroup.flipAut i * FreeGroup.swapAut i j := by
  rw [gersten_r4_left_eq_gerstenW, FreeGroup.gerstenW_eq_swapAut_mul_flipAut]
  refine FreeGroup.mulAut_ext_of fun k ↦ ?_
  rw [MulAut.mul_apply, MulAut.mul_apply]
  by_cases hki : k = i
  · subst hki; simp [hij, hij.symm]
  · by_cases hkj : k = j
    · subst hkj; simp
    · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]

/-- Dual signed-permutation factorization
$\rho_{ij} \rho_{ji}^{-1} \lambda_{ij} = \sigma_{ij} \varepsilon_j$. -/
theorem gersten_r4_demystify_right {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (FreeGroup.rhoTransvection hij * (FreeGroup.rhoTransvection hij.symm)⁻¹ *
      FreeGroup.lambdaTransvection hij).1 =
      FreeGroup.swapAut i j * FreeGroup.flipAut j := by
  rw [gersten_r4_right_eq_gerstenW, FreeGroup.gerstenW_eq_swapAut_mul_flipAut]

/-- First half of Gersten's relation $(r_4)$: $(\lambda_{ij} \lambda_{ji}^{-1} \rho_{ij})^4 = 1$. -/
theorem gersten_r4_left {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (FreeGroup.lambdaTransvection hij * (FreeGroup.lambdaTransvection hij.symm)⁻¹ *
      FreeGroup.rhoTransvection hij) ^ 4 = 1 := by
  rw [gersten_r4_left_eq_gerstenW, FreeGroup.gerstenW_pow_four]

/-- Second half of Gersten's relation $(r_4)$: $(\rho_{ij} \rho_{ji}^{-1} \lambda_{ij})^4 = 1$. -/
theorem gersten_r4_right {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (FreeGroup.rhoTransvection hij * (FreeGroup.rhoTransvection hij.symm)⁻¹ *
      FreeGroup.lambdaTransvection hij) ^ 4 = 1 := by
  rw [gersten_r4_right_eq_gerstenW, FreeGroup.gerstenW_pow_four]

/-! ### Rank $1$: Isomorphism $F_1 \cong \mathbb{Z}$ and Triviality of $\mathrm{SAut}(F_1)$ -/

/-- Canonical multiplicative isomorphism $F_1 \simeq^* \mathrm{Multiplicative}\,\mathbb{Z}$ sending
the basis generator `FreeGroup.of 0` to `Multiplicative.ofAdd 1`. -/
def freeGroupOneMulEquivInt : FreeGroup (Fin 1) ≃* Multiplicative ℤ :=
  let toHom : FreeGroup (Fin 1) →* Multiplicative ℤ :=
    FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ℤ)
  let invHom : Multiplicative ℤ →* FreeGroup (Fin 1) :=
    { toFun := fun k ↦ FreeGroup.of 0 ^ Multiplicative.toAdd k
      map_one' := by simp
      map_mul' := fun x y ↦ by rw [toAdd_mul, zpow_add] }
  { toFun := toHom
    invFun := invHom
    left_inv := fun w ↦ by
      have hcomp : invHom.comp toHom = MonoidHom.id (FreeGroup (Fin 1)) := by
        apply FreeGroup.ext_hom
        intro i
        rw [Subsingleton.elim i 0]
        simp [toHom, invHom]
      exact DFunLike.congr_fun hcomp w
    right_inv := fun k ↦ by
      change toHom (FreeGroup.of 0 ^ Multiplicative.toAdd k) = k
      rw [toHom.map_zpow]
      dsimp only [toHom]
      rw [FreeGroup.lift_apply_of, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
    map_mul' := toHom.map_mul }

@[simp, grind =]
theorem freeGroupOneMulEquivInt_of (i : Fin 1) :
    freeGroupOneMulEquivInt (FreeGroup.of i) = Multiplicative.ofAdd 1 := by
  exact @FreeGroup.lift_apply_of (Fin 1) (Multiplicative ℤ) _ (fun _ ↦ Multiplicative.ofAdd 1) i

@[simp, grind =]
theorem freeGroupOneMulEquivInt_symm_ofAdd (m : ℤ) :
    freeGroupOneMulEquivInt.symm (Multiplicative.ofAdd m) = FreeGroup.of 0 ^ m := by rfl

private lemma mulAut_multiplicative_int_apply (g : Multiplicative ℤ →* Multiplicative ℤ)
    (m : ℤ) :
    g (Multiplicative.ofAdd m) =
      Multiplicative.ofAdd (m * Multiplicative.toAdd (g (Multiplicative.ofAdd 1))) := by
  have hm : Multiplicative.ofAdd m = Multiplicative.ofAdd (1 : ℤ) ^ m := by
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
  rw [hm, g.map_zpow]
  change (Multiplicative.ofAdd (Multiplicative.toAdd (g (Multiplicative.ofAdd 1)))) ^ m = _
  rw [← ofAdd_zsmul, smul_eq_mul]

/-- Every automorphism of $\mathrm{Multiplicative}\,\mathbb{Z}$ is either the identity
($1 \mapsto 1$) or inversion ($1 \mapsto -1$). -/
theorem mulAutMultiplicativeInt_eq_refl_or_inv (f : MulAut (Multiplicative ℤ)) :
    f = MulEquiv.refl (Multiplicative ℤ) ∨ f = MulEquiv.inv (Multiplicative ℤ) := by
  let a : ℤ := Multiplicative.toAdd (f (Multiplicative.ofAdd 1))
  let b : ℤ := Multiplicative.toAdd (f.symm (Multiplicative.ofAdd 1))
  have hab : a * b = 1 := by
    have h1 : f.symm (f (Multiplicative.ofAdd 1)) = Multiplicative.ofAdd 1 :=
      f.symm_apply_apply _
    have h2 : f.symm (Multiplicative.ofAdd a) = Multiplicative.ofAdd (a * b) :=
      mulAut_multiplicative_int_apply f.symm.toMonoidHom a
    exact Multiplicative.ofAdd.injective (h2.symm.trans h1)
  let u : ℤˣ := ⟨a, b, hab, mul_comm a b ▸ hab⟩
  rcases Int.units_eq_one_or u with hu | hu
  · left
    have ha : a = 1 := congrArg Units.val hu
    refine MulEquiv.ext fun x ↦ ?_
    change f.toMonoidHom (Multiplicative.ofAdd (Multiplicative.toAdd x)) = x
    rw [mulAut_multiplicative_int_apply]
    dsimp only [MulEquiv.coe_toMonoidHom]
    rw [show Multiplicative.toAdd (f (Multiplicative.ofAdd 1)) = 1 from ha, mul_one, ofAdd_toAdd]
  · right
    have ha : a = -1 := congrArg Units.val hu
    refine MulEquiv.ext fun x ↦ ?_
    change f.toMonoidHom (Multiplicative.ofAdd (Multiplicative.toAdd x)) = x⁻¹
    rw [mulAut_multiplicative_int_apply]
    dsimp only [MulEquiv.coe_toMonoidHom]
    rw [show Multiplicative.toAdd (f (Multiplicative.ofAdd 1)) = -1 from ha, mul_neg_one,
      ofAdd_neg, ofAdd_toAdd]

/-- $\mathrm{SAut}(F_1)$ is the trivial subgroup of $\mathrm{Aut}(F_1)$, proved from
$F_1 \simeq^* \mathrm{Multiplicative}\,\mathbb{Z}$ and the determinant check on inversion. -/
theorem specialAut_one_eq_bot : FreeGroup.specialAut 1 = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  let f : MulAut (Multiplicative ℤ) :=
    freeGroupOneMulEquivInt.symm.trans (φ.trans freeGroupOneMulEquivInt)
  have hf_of : φ (FreeGroup.of 0) = freeGroupOneMulEquivInt.symm (f (Multiplicative.ofAdd 1)) := by
    dsimp only [f, MulEquiv.trans_apply]
    rw [freeGroupOneMulEquivInt_symm_ofAdd, zpow_one, MulEquiv.symm_apply_apply]
  rcases mulAutMultiplicativeInt_eq_refl_or_inv f with hf | hf
  · refine FreeGroup.mulAut_ext_of fun i ↦ ?_
    rw [Subsingleton.elim i 0, hf_of, hf]
    simp
  · exfalso
    have hinv : φ (FreeGroup.of 0) = (FreeGroup.of 0)⁻¹ := by
      rw [hf_of, hf, MulEquiv.inv_apply, ← ofAdd_neg, freeGroupOneMulEquivInt_symm_ofAdd,
        zpow_neg_one]
    have hdet := FreeGroup.mem_specialAut_iff.mp hφ
    rw [Matrix.det_fin_one, FreeGroup.abMatrix_apply, hinv, FreeGroup.expSum_inv,
      FreeGroup.expSum_of_self] at hdet
    omega

/-- $\mathrm{SAut}(F_1)$ is a subsingleton group. -/
theorem subsingleton_specialAut_one : Subsingleton (FreeGroup.specialAut 1) :=
  ⟨fun a b ↦ Subtype.ext ((Subgroup.mem_bot.mp (specialAut_one_eq_bot ▸ a.2)).trans
    (Subgroup.mem_bot.mp (specialAut_one_eq_bot ▸ b.2)).symm)⟩

/-- Every homomorphism from $\mathrm{SAut}(F_1)$ to a symmetric group is trivial. -/
theorem hom_specialAut_one_eq_one {X : Type*} (ψ : FreeGroup.specialAut 1 →* Equiv.Perm X) :
    ψ = 1 := by
  let _ := subsingleton_specialAut_one
  ext g x
  rw [Subsingleton.elim g 1, _root_.map_one, MonoidHom.one_apply]

/-- Every action of $\mathrm{SAut}(F_1)$ on any type `X` is trivial. -/
theorem smul_eq_self_of_specialAut_one {X : Type*} [MulAction (FreeGroup.specialAut 1) X]
    (g : FreeGroup.specialAut 1) (x : X) : g • x = x := by
  let _ := subsingleton_specialAut_one
  rw [Subsingleton.elim g 1, one_smul]

/-- For every cardinality $m$, $\mathrm{SAut}(F_1)$ admits no nontrivial action on $m$ points. -/
theorem not_nontrivialActionCard_one (m : ℕ) : ¬ NontrivialActionCard 1 m := by
  rw [not_nontrivialActionCard_iff]
  exact hom_specialAut_one_eq_one

/-! ### Rank $2$: Conrad's Character of $\mathrm{SL}_2(\mathbb{Z})$ and Minimum Degree $x_2 = 2$ -/

private def conradPolyInt (a b c d : ℤ) : ℤ :=
  (1 - c ^ 2) * (b * d + 3 * (c - 1) * d + c + 3) + c * (a + d - 3)

private def conradDiffInt (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ) : ℤ :=
  conradPolyInt (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
      (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) -
    conradPolyInt a₁ b₁ c₁ d₁ - conradPolyInt a₂ b₂ c₂ d₂

private def sl2Mod3Blocks : Fin 3 → Array (ℤ × ℤ × ℤ × ℤ)
  | 0 => #[(0, 1, 2, 0), (0, 1, 2, 1), (0, 1, 2, 2), (0, 2, 1, 0),
           (0, 2, 1, 1), (0, 2, 1, 2), (1, 0, 0, 1), (1, 0, 1, 1)]
  | 1 => #[(1, 0, 2, 1), (1, 1, 0, 1), (1, 1, 1, 2), (1, 1, 2, 0),
           (1, 2, 0, 1), (1, 2, 1, 0), (1, 2, 2, 2), (2, 0, 0, 2)]
  | _ => #[(2, 0, 1, 2), (2, 0, 2, 2), (2, 1, 0, 2), (2, 1, 1, 1),
           (2, 1, 2, 0), (2, 2, 0, 2), (2, 2, 1, 0), (2, 2, 2, 1)]

private lemma mem_sl2Mod3Blocks :
    ∀ a b c d : Fin 3, ((a.1 : ℤ) * d.1 - b.1 * c.1 - 1) % 3 = 0 →
      ∃ (s : Fin 3) (i : Fin 8),
        (sl2Mod3Blocks s)[i.1]! = ((a.1 : ℤ), (b.1 : ℤ), (c.1 : ℤ), (d.1 : ℤ)) := by
  decide

private lemma sl2Mod3_block_dvd (s t : Fin 3) :
    ∀ i j : Fin 8,
      let (a₁, b₁, c₁, d₁) := (sl2Mod3Blocks s)[i.1]!
      let (a₂, b₂, c₂, d₂) := (sl2Mod3Blocks t)[j.1]!
      conradDiffInt a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ % 3 = 0 := by
  fin_cases s <;> fin_cases t <;> decide

private def sl2Mod4Blocks : Fin 6 → Array (ℤ × ℤ × ℤ × ℤ)
  | 0 => #[(0, 1, 3, 0), (0, 1, 3, 1), (0, 1, 3, 2), (0, 1, 3, 3),
           (0, 3, 1, 0), (0, 3, 1, 1), (0, 3, 1, 2), (0, 3, 1, 3)]
  | 1 => #[(1, 0, 0, 1), (1, 0, 1, 1), (1, 0, 2, 1), (1, 0, 3, 1),
           (1, 1, 0, 1), (1, 1, 1, 2), (1, 1, 2, 3), (1, 1, 3, 0)]
  | 2 => #[(1, 2, 0, 1), (1, 2, 1, 3), (1, 2, 2, 1), (1, 2, 3, 3),
           (1, 3, 0, 1), (1, 3, 1, 0), (1, 3, 2, 3), (1, 3, 3, 2)]
  | 3 => #[(2, 1, 1, 1), (2, 1, 1, 3), (2, 1, 3, 0), (2, 1, 3, 2),
           (2, 3, 1, 0), (2, 3, 1, 2), (2, 3, 3, 1), (2, 3, 3, 3)]
  | 4 => #[(3, 0, 0, 3), (3, 0, 1, 3), (3, 0, 2, 3), (3, 0, 3, 3),
           (3, 1, 0, 3), (3, 1, 1, 2), (3, 1, 2, 1), (3, 1, 3, 0)]
  | _ => #[(3, 2, 0, 3), (3, 2, 1, 1), (3, 2, 2, 3), (3, 2, 3, 1),
           (3, 3, 0, 3), (3, 3, 1, 0), (3, 3, 2, 1), (3, 3, 3, 2)]

private lemma mem_sl2Mod4Blocks (a : Fin 4) :
    ∀ b c d : Fin 4, ((a.1 : ℤ) * d.1 - b.1 * c.1 - 1) % 4 = 0 →
      ∃ (s : Fin 6) (i : Fin 8),
        (sl2Mod4Blocks s)[i.1]! = ((a.1 : ℤ), (b.1 : ℤ), (c.1 : ℤ), (d.1 : ℤ)) := by
  fin_cases a <;> decide

private lemma sl2Mod4_block_dvd (s t : Fin 6) :
    ∀ i j : Fin 8,
      let (a₁, b₁, c₁, d₁) := (sl2Mod4Blocks s)[i.1]!
      let (a₂, b₂, c₂, d₂) := (sl2Mod4Blocks t)[j.1]!
      conradDiffInt a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ % 4 = 0 := by
  fin_cases s <;> fin_cases t <;> decide

private lemma exists_fin_mod {k : ℕ} (hk : 0 < k) (x : ℤ) :
    ∃ r : Fin k, ((r.1 : ℤ) : ZMod k) = (x : ZMod k) := by
  have hnonneg : 0 ≤ x % (k : ℤ) := Int.emod_nonneg x (by omega)
  have hlt : x % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos x (by omega)
  refine ⟨⟨(x % (k : ℤ)).toNat, by omega⟩, ?_⟩
  have hval : (((x % (k : ℤ)).toNat : ℕ) : ℤ) = x % (k : ℤ) := Int.toNat_of_nonneg hnonneg
  rw [hval, ZMod.intCast_mod]

private lemma conradPolyInt_cast_eq {k : ℕ} {a b c d a' b' c' d' : ℤ}
    (ha : (a' : ZMod k) = (a : ZMod k)) (hb : (b' : ZMod k) = (b : ZMod k))
    (hc : (c' : ZMod k) = (c : ZMod k)) (hd : (d' : ZMod k) = (d : ZMod k)) :
    (conradPolyInt a' b' c' d' : ZMod k) = (conradPolyInt a b c d : ZMod k) := by
  dsimp only [conradPolyInt]
  push_cast
  rw [ha, hb, hc, hd]

private lemma conradDiffInt_cast_eq {k : ℕ}
    {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₁' b₁' c₁' d₁' a₂' b₂' c₂' d₂' : ℤ}
    (ha₁ : (a₁' : ZMod k) = (a₁ : ZMod k)) (hb₁ : (b₁' : ZMod k) = (b₁ : ZMod k))
    (hc₁ : (c₁' : ZMod k) = (c₁ : ZMod k)) (hd₁ : (d₁' : ZMod k) = (d₁ : ZMod k))
    (ha₂ : (a₂' : ZMod k) = (a₂ : ZMod k)) (hb₂ : (b₂' : ZMod k) = (b₂ : ZMod k))
    (hc₂ : (c₂' : ZMod k) = (c₂ : ZMod k)) (hd₂ : (d₂' : ZMod k) = (d₂ : ZMod k)) :
    (conradDiffInt a₁' b₁' c₁' d₁' a₂' b₂' c₂' d₂' : ZMod k) =
      (conradDiffInt a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ZMod k) := by
  have hm₁ : ((a₁' * a₂' + b₁' * c₂' : ℤ) : ZMod k) = ((a₁ * a₂ + b₁ * c₂ : ℤ) : ZMod k) := by
    push_cast; rw [ha₁, hb₁, ha₂, hc₂]
  have hm₂ : ((a₁' * b₂' + b₁' * d₂' : ℤ) : ZMod k) = ((a₁ * b₂ + b₁ * d₂ : ℤ) : ZMod k) := by
    push_cast; rw [ha₁, hb₁, hb₂, hd₂]
  have hm₃ : ((c₁' * a₂' + d₁' * c₂' : ℤ) : ZMod k) = ((c₁ * a₂ + d₁ * c₂ : ℤ) : ZMod k) := by
    push_cast; rw [hc₁, hd₁, ha₂, hc₂]
  have hm₄ : ((c₁' * b₂' + d₁' * d₂' : ℤ) : ZMod k) = ((c₁ * b₂ + d₁ * d₂ : ℤ) : ZMod k) := by
    push_cast; rw [hc₁, hd₁, hb₂, hd₂]
  dsimp only [conradDiffInt]
  rw [Int.cast_sub, Int.cast_sub, Int.cast_sub, Int.cast_sub,
    conradPolyInt_cast_eq hm₁ hm₂ hm₃ hm₄, conradPolyInt_cast_eq ha₁ hb₁ hc₁ hd₁,
    conradPolyInt_cast_eq ha₂ hb₂ hc₂ hd₂]

private lemma det_fin_mod_eq_zero {k : ℕ} {a b c d : ℤ} (hdet : a * d - b * c = 1)
    {ra rb rc rd : Fin k}
    (ha : ((ra.1 : ℤ) : ZMod k) = (a : ZMod k)) (hb : ((rb.1 : ℤ) : ZMod k) = (b : ZMod k))
    (hc : ((rc.1 : ℤ) : ZMod k) = (c : ZMod k)) (hd : ((rd.1 : ℤ) : ZMod k) = (d : ZMod k)) :
    ((ra.1 : ℤ) * rd.1 - rb.1 * rc.1 - 1) % (k : ℤ) = 0 := by
  have hz : (((ra.1 : ℤ) * rd.1 - rb.1 * rc.1 - 1 : ℤ) : ZMod k) = 0 := by
    have h0 : ((a * d - b * c - 1 : ℤ) : ZMod k) = 0 := by rw [hdet, sub_self, Int.cast_zero]
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_one, ha, hb, hc, hd] using h0
  exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ k).mp hz)

private lemma conradDiffInt_dvd_three {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ}
    (h₁ : a₁ * d₁ - b₁ * c₁ = 1) (h₂ : a₂ * d₂ - b₂ * c₂ = 1) :
    (3 : ℤ) ∣ conradDiffInt a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ := by
  obtain ⟨ra₁, ha₁⟩ := exists_fin_mod (by decide : 0 < 3) a₁
  obtain ⟨rb₁, hb₁⟩ := exists_fin_mod (by decide : 0 < 3) b₁
  obtain ⟨rc₁, hc₁⟩ := exists_fin_mod (by decide : 0 < 3) c₁
  obtain ⟨rd₁, hd₁⟩ := exists_fin_mod (by decide : 0 < 3) d₁
  obtain ⟨ra₂, ha₂⟩ := exists_fin_mod (by decide : 0 < 3) a₂
  obtain ⟨rb₂, hb₂⟩ := exists_fin_mod (by decide : 0 < 3) b₂
  obtain ⟨rc₂, hc₂⟩ := exists_fin_mod (by decide : 0 < 3) c₂
  obtain ⟨rd₂, hd₂⟩ := exists_fin_mod (by decide : 0 < 3) d₂
  obtain ⟨s, i, hsi⟩ :=
    mem_sl2Mod3Blocks ra₁ rb₁ rc₁ rd₁ (det_fin_mod_eq_zero h₁ ha₁ hb₁ hc₁ hd₁)
  obtain ⟨t, j, htj⟩ :=
    mem_sl2Mod3Blocks ra₂ rb₂ rc₂ rd₂ (det_fin_mod_eq_zero h₂ ha₂ hb₂ hc₂ hd₂)
  have hmod : conradDiffInt ra₁.1 rb₁.1 rc₁.1 rd₁.1 ra₂.1 rb₂.1 rc₂.1 rd₂.1 % 3 = 0 := by
    have hst := sl2Mod3_block_dvd s t i j
    rw [hsi, htj] at hst
    exact hst
  have hz : ((conradDiffInt a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ) : ZMod 3) = 0 := by
    rw [← conradDiffInt_cast_eq ha₁ hb₁ hc₁ hd₁ ha₂ hb₂ hc₂ hd₂]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (Int.dvd_of_emod_eq_zero hmod)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hz

private lemma conradDiffInt_dvd_four {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ}
    (h₁ : a₁ * d₁ - b₁ * c₁ = 1) (h₂ : a₂ * d₂ - b₂ * c₂ = 1) :
    (4 : ℤ) ∣ conradDiffInt a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ := by
  obtain ⟨ra₁, ha₁⟩ := exists_fin_mod (by decide : 0 < 4) a₁
  obtain ⟨rb₁, hb₁⟩ := exists_fin_mod (by decide : 0 < 4) b₁
  obtain ⟨rc₁, hc₁⟩ := exists_fin_mod (by decide : 0 < 4) c₁
  obtain ⟨rd₁, hd₁⟩ := exists_fin_mod (by decide : 0 < 4) d₁
  obtain ⟨ra₂, ha₂⟩ := exists_fin_mod (by decide : 0 < 4) a₂
  obtain ⟨rb₂, hb₂⟩ := exists_fin_mod (by decide : 0 < 4) b₂
  obtain ⟨rc₂, hc₂⟩ := exists_fin_mod (by decide : 0 < 4) c₂
  obtain ⟨rd₂, hd₂⟩ := exists_fin_mod (by decide : 0 < 4) d₂
  obtain ⟨s, i, hsi⟩ :=
    mem_sl2Mod4Blocks ra₁ rb₁ rc₁ rd₁ (det_fin_mod_eq_zero h₁ ha₁ hb₁ hc₁ hd₁)
  obtain ⟨t, j, htj⟩ :=
    mem_sl2Mod4Blocks ra₂ rb₂ rc₂ rd₂ (det_fin_mod_eq_zero h₂ ha₂ hb₂ hc₂ hd₂)
  have hmod : conradDiffInt ra₁.1 rb₁.1 rc₁.1 rd₁.1 ra₂.1 rb₂.1 rc₂.1 rd₂.1 % 4 = 0 := by
    have hst := sl2Mod4_block_dvd s t i j
    rw [hsi, htj] at hst
    exact hst
  have hz : ((conradDiffInt a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ) : ZMod 4) = 0 := by
    rw [← conradDiffInt_cast_eq ha₁ hb₁ hc₁ hd₁ ha₂ hb₂ hc₂ hd₂]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (Int.dvd_of_emod_eq_zero hmod)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hz

/-- Exponent modulo $12$ in Conrad's character $\chi : \mathrm{SL}_2(\mathbb{Z}) \to \mu_{12}$:
for $\begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$,
$(1 - c^2)(bd + 3(c - 1)d + c + 3) + c(a + d - 3) \pmod{12}$. -/
def conradExp (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) : ZMod 12 :=
  let a : ZMod 12 := M.1 0 0
  let b : ZMod 12 := M.1 0 1
  let c : ZMod 12 := M.1 1 0
  let d : ZMod 12 := M.1 1 1
  (1 - c ^ 2) * (b * d + 3 * (c - 1) * d + c + 3) + c * (a + d - 3)

lemma conradExp_def (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    conradExp M =
      (1 - (M.1 1 0 : ZMod 12) ^ 2) *
        ((M.1 0 1 : ZMod 12) * (M.1 1 1 : ZMod 12) +
          3 * ((M.1 1 0 : ZMod 12) - 1) * (M.1 1 1 : ZMod 12) +
          (M.1 1 0 : ZMod 12) + 3) +
      (M.1 1 0 : ZMod 12) * ((M.1 0 0 : ZMod 12) + (M.1 1 1 : ZMod 12) - 3) := by rfl

private lemma conradExp_eq_cast_conradPolyInt (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    conradExp M = (conradPolyInt (M.1 0 0) (M.1 0 1) (M.1 1 0) (M.1 1 1) : ZMod 12) := by
  dsimp only [conradExp, conradPolyInt]
  push_cast
  rfl

@[simp, grind =]
theorem conradExp_one : conradExp 1 = 0 := by
  simp [conradExp]

/-- Conrad's modulo-$12$ formula converts matrix multiplication in $\mathrm{SL}_2(\mathbb{Z})$ into
addition in $\mathbb{Z}/12\mathbb{Z}$. -/
@[simp, grind =]
theorem conradExp_mul (M N : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    conradExp (M * N) = conradExp M + conradExp N := by
  have hM : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact M.2
  have hN : N.1 0 0 * N.1 1 1 - N.1 0 1 * N.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact N.2
  have hm00 : (M * N).1 0 0 = M.1 0 0 * N.1 0 0 + M.1 0 1 * N.1 1 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hm01 : (M * N).1 0 1 = M.1 0 0 * N.1 0 1 + M.1 0 1 * N.1 1 1 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hm10 : (M * N).1 1 0 = M.1 1 0 * N.1 0 0 + M.1 1 1 * N.1 1 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hm11 : (M * N).1 1 1 = M.1 1 0 * N.1 0 1 + M.1 1 1 * N.1 1 1 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  rw [conradExp_eq_cast_conradPolyInt, conradExp_eq_cast_conradPolyInt,
    conradExp_eq_cast_conradPolyInt, hm00, hm01, hm10, hm11, ← Int.cast_add, ← sub_eq_zero,
    ← Int.cast_sub, sub_add_eq_sub_sub]
  change (conradDiffInt (M.1 0 0) (M.1 0 1) (M.1 1 0) (M.1 1 1)
      (N.1 0 0) (N.1 0 1) (N.1 1 0) (N.1 1 1) : ZMod 12) = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h3 := conradDiffInt_dvd_three hM hN
  have h4 := conradDiffInt_dvd_four hM hN
  omega

/-- Conrad's character $\chi : \mathrm{SL}_2(\mathbb{Z}) \to
\mathrm{Multiplicative}(\mathbb{Z}/12\mathbb{Z})$. -/
def conradHom : Matrix.SpecialLinearGroup (Fin 2) ℤ →* Multiplicative (ZMod 12) where
  toFun M := Multiplicative.ofAdd (conradExp M)
  map_one' := by rw [conradExp_one, ofAdd_zero]
  map_mul' M N := by rw [conradExp_mul, ofAdd_add]

@[simp, grind =]
theorem toAdd_conradHom (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Multiplicative.toAdd (conradHom M) = conradExp M := by rfl

private lemma conradExp_transvection_zero_one :
    conradExp (Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) 1) = 1 := by
  simp [conradExp, Matrix.SpecialLinearGroup.transvection_coe]

/-- Conrad's character $\chi : \mathrm{SL}_2(\mathbb{Z}) \to
\mathrm{Multiplicative}(\mathbb{Z}/12\mathbb{Z})$ is surjective. -/
theorem conradHom_surjective : Function.Surjective conradHom := by
  intro y
  let T : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) 1
  let k : ℕ := (Multiplicative.toAdd y).val
  refine ⟨T ^ k, ?_⟩
  rw [_root_.map_pow]
  change (Multiplicative.ofAdd (conradExp T)) ^ k = y
  rw [conradExp_transvection_zero_one, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val,
    ofAdd_toAdd]

/-- Surjective homomorphism $\mathrm{Multiplicative}(\mathbb{Z}/12\mathbb{Z}) \twoheadrightarrow
\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ representing the sixth-power map
$z \mapsto z^6$ from $12$th roots of unity onto $\{\pm 1\}$. -/
def zmod12PowSixHom : Multiplicative (ZMod 12) →* Multiplicative (ZMod 2) where
  toFun x := Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 12) (ZMod 2)
    (Multiplicative.toAdd x))
  map_one' := by simp
  map_mul' x y := by rw [toAdd_mul, _root_.map_add, ofAdd_add]

@[simp, grind =]
theorem toAdd_zmod12PowSixHom (x : Multiplicative (ZMod 12)) :
    Multiplicative.toAdd (zmod12PowSixHom x) =
      ZMod.castHom (by decide : 2 ∣ 12) (ZMod 2) (Multiplicative.toAdd x) := by rfl

/-- The sixth-power quotient homomorphism `zmod12PowSixHom` is surjective. -/
theorem zmod12PowSixHom_surjective : Function.Surjective zmod12PowSixHom := by
  intro y
  refine ⟨Multiplicative.ofAdd ((Multiplicative.toAdd y).val : ZMod 12), ?_⟩
  apply Multiplicative.toAdd.injective
  rw [toAdd_zmod12PowSixHom, toAdd_ofAdd, map_natCast, ZMod.natCast_zmod_val]

/-- Canonical embedding of $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ as the order-$2$
subgroup $\{0, 6\}$ of $\mathrm{Multiplicative}(\mathbb{Z}/12\mathbb{Z})$. -/
def zmod2ToZMod12Six : Multiplicative (ZMod 2) →* Multiplicative (ZMod 12) where
  toFun u := Multiplicative.ofAdd (if Multiplicative.toAdd u = 0 then (0 : ZMod 12) else 6)
  map_one' := by simp
  map_mul' u v := by
    rw [← ofAdd_add, toAdd_mul]
    congr 1
    generalize Multiplicative.toAdd u = a
    generalize Multiplicative.toAdd v = b
    revert a b
    decide

/-- The canonical subgroup embedding `zmod2ToZMod12Six` is injective. -/
theorem zmod2ToZMod12Six_injective : Function.Injective zmod2ToZMod12Six := by
  intro u v h
  have h' : (if Multiplicative.toAdd u = 0 then (0 : ZMod 12) else 6) =
      (if Multiplicative.toAdd v = 0 then (0 : ZMod 12) else 6) :=
    Multiplicative.ofAdd.injective h
  suffices Multiplicative.toAdd u = Multiplicative.toAdd v from
    Multiplicative.toAdd.injective this
  generalize Multiplicative.toAdd u = a at h' ⊢
  generalize Multiplicative.toAdd v = b at h' ⊢
  revert a b h'
  decide

/-- Under the canonical embedding `zmod2ToZMod12Six`, `zmod12PowSixHom` is the sixth-power
homomorphism $z \mapsto z^6$. -/
theorem zmod2ToZMod12Six_zmod12PowSixHom (x : Multiplicative (ZMod 12)) :
    zmod2ToZMod12Six (zmod12PowSixHom x) = x ^ 6 := by
  have hz : ∀ z : ZMod 12,
      (if ZMod.castHom (by decide : 2 ∣ 12) (ZMod 2) z = 0 then (0 : ZMod 12) else 6) = 6 • z := by
    decide
  change Multiplicative.ofAdd
      (if ZMod.castHom (by decide : 2 ∣ 12) (ZMod 2) (Multiplicative.toAdd x) = 0 then (0 : ZMod 12)
        else 6) =
    (Multiplicative.ofAdd (Multiplicative.toAdd x)) ^ 6
  rw [← ofAdd_nsmul, hz]

private def multiplicativeZModTwoToPerm : Multiplicative (ZMod 2) →* Equiv.Perm (Fin 2) where
  toFun u := if Multiplicative.toAdd u = 0 then 1 else Equiv.swap 0 1
  map_one' := by simp
  map_mul' u v := by
    refine Equiv.ext fun x ↦ ?_
    change (if Multiplicative.toAdd (u * v) = 0 then (1 : Equiv.Perm (Fin 2)) else Equiv.swap 0 1) x
      = ((if Multiplicative.toAdd u = 0 then (1 : Equiv.Perm (Fin 2)) else Equiv.swap 0 1) *
          (if Multiplicative.toAdd v = 0 then (1 : Equiv.Perm (Fin 2)) else Equiv.swap 0 1)) x
    rw [toAdd_mul]
    generalize Multiplicative.toAdd u = a
    generalize Multiplicative.toAdd v = b
    revert a b x
    decide

/-- Nontrivial permutation action of $\mathrm{SAut}(F_2)$ on two points obtained by composing
$\mathrm{ab}_+ : \mathrm{SAut}(F_2) \twoheadrightarrow \mathrm{SL}_2(\mathbb{Z})$ with Conrad's
character $\chi$ and the sixth-power map onto $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$. -/
noncomputable def conradSpecialAutTwoPerm : FreeGroup.specialAut 2 →* Equiv.Perm (Fin 2) :=
  multiplicativeZModTwoToPerm.comp
    (zmod12PowSixHom.comp (conradHom.comp (FreeGroup.specialAutToSL 2)))

/-- Conrad's $2$-point action `conradSpecialAutTwoPerm` of $\mathrm{SAut}(F_2)$ is nontrivial. -/
theorem conradSpecialAutTwoPerm_ne_one : conradSpecialAutTwoPerm ≠ 1 := by
  let h10 : (1 : Fin 2) ≠ 0 := by decide
  let ρ : FreeGroup.specialAut 2 := FreeGroup.rhoTransvection h10
  intro h1
  have hval := congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) (DFunLike.congr_fun h1 ρ)
  dsimp only [conradSpecialAutTwoPerm, MonoidHom.comp_apply, MonoidHom.one_apply,
    Equiv.Perm.coe_one, id_eq] at hval
  rw [FreeGroup.specialAutToSL_rhoTransvection] at hval
  have hexp : conradExp (Matrix.SpecialLinearGroup.transvection h10.symm 1) = 1 :=
    conradExp_transvection_zero_one
  change multiplicativeZModTwoToPerm
      (zmod12PowSixHom (Multiplicative.ofAdd
        (conradExp (Matrix.SpecialLinearGroup.transvection h10.symm 1)))) 0 = 0 at hval
  rw [hexp] at hval
  simp [multiplicativeZModTwoToPerm, zmod12PowSixHom] at hval

private def signToPermTwo : ℤˣ →* Equiv.Perm (Fin 2) where
  toFun u := if u = 1 then 1 else Equiv.swap 0 1
  map_one' := by simp
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp [Equiv.swap_mul_self]

/-- Nontrivial permutation representation $\mathrm{SAut}(F_2) \to S_2$ given by the parity of the
mod-$2$ abelianization action on $\mathbb{F}_2^2 \setminus \{0\}$. -/
noncomputable def nontrivialActTwo : FreeGroup.specialAut 2 →* Equiv.Perm (Fin 2) :=
  signToPermTwo.comp (Equiv.Perm.sign.comp (slModTwoNonzeroAction 2))

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨k, hk⟩
  interval_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The mod-$2$ parity action `nontrivialActTwo` of $\mathrm{SAut}(F_2)$ on two points is
nontrivial. -/
theorem nontrivialActTwo_ne_one : nontrivialActTwo ≠ 1 := by
  let h01 : (0 : Fin 2) ≠ 1 := by decide
  let ρ : FreeGroup.specialAut 2 := FreeGroup.rhoTransvection h01
  let V := { v : Fin 2 → ZMod 2 // v ≠ 0 }
  let T : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.transvection 1 0 1
  have hM : (FreeGroup.toSLModTwo 2 ρ : Matrix (Fin 2) (Fin 2) (ZMod 2)) = T := by
    rw [toSLModTwo_rhoTransvection h01, Matrix.SpecialLinearGroup.transvection_coe]
    rfl
  have hmv01 : T.mulVec ![0, 1] = ![0, 1] := by ext i; fin_cases i <;> decide
  have hmv10 : T.mulVec ![1, 0] = ![1, 1] := by ext i; fin_cases i <;> decide
  have hmv11 : T.mulVec ![1, 1] = ![1, 0] := by ext i; fin_cases i <;> decide
  let p1 : V := ⟨![1, 0], by decide⟩
  let p2 : V := ⟨![1, 1], by decide⟩
  have hact : slModTwoNonzeroAction 2 ρ = Equiv.swap p1 p2 := by
    refine Equiv.ext fun ⟨v, hv⟩ ↦ Subtype.ext ?_
    have hv_cases : v = ![0, 1] ∨ v = ![1, 0] ∨ v = ![1, 1] := by
      rcases zmod2_eq_zero_or_one (v 0) with h0 | h0 <;>
        rcases zmod2_eq_zero_or_one (v 1) with h1 | h1
      · exfalso; apply hv; ext k; fin_cases k <;> assumption
      · exact Or.inl (by ext k; fin_cases k <;> assumption)
      · exact Or.inr (Or.inl (by ext k; fin_cases k <;> assumption))
      · exact Or.inr (Or.inr (by ext k; fin_cases k <;> assumption))
    rw [slModTwoNonzeroAction_apply_coe, hM]
    rcases hv_cases with rfl | rfl | rfl
    · rw [hmv01]
      have hne1 : (⟨![0, 1], hv⟩ : V) ≠ p1 := fun h ↦
        absurd (show (![0, 1] : Fin 2 → ZMod 2) = ![1, 0] from congrArg Subtype.val h) (by decide)
      have hne2 : (⟨![0, 1], hv⟩ : V) ≠ p2 := fun h ↦
        absurd (show (![0, 1] : Fin 2 → ZMod 2) = ![1, 1] from congrArg Subtype.val h) (by decide)
      exact (congrArg Subtype.val (Equiv.swap_apply_of_ne_of_ne hne1 hne2)).symm
    · rw [hmv10]; exact (congrArg Subtype.val (Equiv.swap_apply_left p1 p2)).symm
    · rw [hmv11]; exact (congrArg Subtype.val (Equiv.swap_apply_right p1 p2)).symm
  have hsign : Equiv.Perm.sign (slModTwoNonzeroAction 2 ρ) = -1 := by
    rw [hact, Equiv.Perm.sign_swap (by decide)]
  intro h1
  have hval := congrArg (fun f : Equiv.Perm (Fin 2) ↦ f 0) (DFunLike.congr_fun h1 ρ)
  change signToPermTwo (Equiv.Perm.sign (slModTwoNonzeroAction 2 ρ)) 0 = 0 at hval
  rw [hsign] at hval
  simp [signToPermTwo] at hval

/-- $\mathrm{SAut}(F_2)$ admits a nontrivial action on a set of $2$ elements. -/
theorem nontrivialActionCard_two_two : NontrivialActionCard 2 2 := by
  rw [nontrivialActionCard_def]
  exact ⟨conradSpecialAutTwoPerm, conradSpecialAutTwoPerm_ne_one⟩

/-- Every permutation homomorphism from $\mathrm{SAut}(F_2)$ to a finite set with fewer than $2$
elements is trivial. -/
theorem hom_specialAut_two_eq_one_of_card_lt {X : Type*} [Finite X] (hX : Nat.card X < 2)
    (ψ : FreeGroup.specialAut 2 →* Equiv.Perm X) : ψ = 1 :=
  hom_perm_eq_one_of_forall_fin_lt
    (fun hm φ ↦ not_nontrivialActionCard_iff 2 _ |>.mp
      (fun hnt ↦ Nat.not_le_of_gt hm (two_le_of_nontrivialActionCard hnt)) φ)
    hX ψ

/-- Every action of $\mathrm{SAut}(F_2)$ on a finite set with fewer than $2$ elements is
trivial. -/
theorem smul_eq_self_of_specialAut_two_of_card_lt {X : Type*} [Finite X]
    [MulAction (FreeGroup.specialAut 2) X] (hX : Nat.card X < 2)
    (g : FreeGroup.specialAut 2) (x : X) : g • x = x :=
  smul_eq_self_of_forall_fin_lt
    (fun hm φ ↦ not_nontrivialActionCard_iff 2 _ |>.mp
      (fun hnt ↦ Nat.not_le_of_gt hm (two_le_of_nontrivialActionCard hnt)) φ)
    hX g x

/-- Cardinal-guarded form: every action of $\mathrm{SAut}(F_2)$ on any type `X` with
`ENat.card X < 2` is trivial. -/
theorem smul_eq_self_of_specialAut_two_of_enatCard_lt {X : Type*}
    [MulAction (FreeGroup.specialAut 2) X] (hX : ENat.card X < 2)
    (g : FreeGroup.specialAut 2) (x : X) : g • x = x :=
  smul_eq_self_of_enatCard_lt
    (fun hm φ ↦ not_nontrivialActionCard_iff 2 _ |>.mp
      (fun hnt ↦ Nat.not_le_of_gt hm (two_le_of_nontrivialActionCard hnt)) φ)
    hX g x

/-- The minimum cardinality $x_2$ of a finite set on which $\mathrm{SAut}(F_2)$ acts nontrivially
is $2$. -/
@[simp, grind =]
theorem smallestActionCard_two : smallestActionCard 2 = 2 := by
  rw [smallestActionCard_eq_iff (by decide)]
  exact ⟨nontrivialActionCard_two_two,
    fun hm hnt ↦ Nat.not_le_of_gt hm (two_le_of_nontrivialActionCard hnt)⟩

end Papers.arxiv_2108_13152
