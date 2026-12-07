module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey B. Remmel and
   Sittipong Thamrongpairoj, "Positional Marked Patterns in Permutations",
   arXiv:2102.03867 (v4), https://arxiv.org/abs/2102.03867 (DOI: 10.46298/dmtcs.7171).
   Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Fin
public import Papers.arxiv_2102_03867.Defs
public import TauCeti.Data.Finset.Inversions

import Mathlib.Data.Fin.SuccPred
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Special Coefficients: Linear Coefficient of `P_{n+1, \underline{1}32}(x)` and Inversions

Formalization of the second half of Subsection 3.2 of `arXiv:2102.03867v4`
(`pmp.tex`, lines 665–777): Theorem 13 (`\label{suminv}`)
establishing `[x^1] P_{n+1, \underline{1}32}(x) = ∑_{σ ∈ S_n(132)} inv(σ)` via the explicit
bijection `Φ : IMS_n(132) ≃ {σ ∈ S_{n+1} | pmp_{\underline{1}32}(σ) = 1}`
(Definitions 14–16 and Lemmas 17–19).

## Main declarations

- `InversionMarked132`: the type `IMS_n(132)` of `132`-avoiding permutations on `Fin n`
  paired with a distinguished inversion `(fst, snd)`.
- `card_inversionMarked132`: `|IMS_n(132)| = ∑_{σ ∈ S_n(132)} inv(σ)`.
- `insertValAt`: the insertion operator `θ(σ, i, j) : Perm (Fin (n + 1))`.
- `imsToPmpOne`, `hasPmpMatch_pmp132At1_imsToPmpOneFun_iff`,
  `pmpCount_pmp132At1_imsToPmpOneFun`, `imsToPmpOne_injective`,
  `pmp132At1_unique_match_prop`, `imsToPmpOne_surjective`, `ims132EquivPmpOne`.
- `MarkedPattern.coeff_one_pmpGenPoly_pmp132At1` (**Theorem 13** / `\label{suminv}`).
- Concrete benchmarks: `inversionMarked132_three_card`,
  `insertValAt_benchmark`, and `ims132EquivPmpOne_fin8_example`.

## Source correspondence

- Theorem 13 (`\label{suminv}`, `pmp.tex` line 667): `MarkedPattern.coeff_one_pmpGenPoly_pmp132At1`.
- Definition 14 (`IMS_n(132)`, `pmp.tex` lines 675–678): `InversionMarked132`,
  `card_inversionMarked132`, `inversionMarked132_three_card`.
- Definition 15 (`θ(σ, i, j)`, `pmp.tex` lines 680–688): `insertValAt`,
  `insertValAt_benchmark`.
- Definition 16 (`Φ`, `pmp.tex` lines 690–695), Lemma 17 (`pmp.tex` lines 696–722), and
  injectivity (`pmp.tex` line 724): `imsToPmpOne`, `hasPmpMatch_pmp132At1_imsToPmpOneFun_iff`,
  `pmpCount_pmp132At1_imsToPmpOneFun`, `imsToPmpOne_injective`.
- Lemma 18 (`\label{lem5}`, `pmp.tex` lines 726–762): `pmp132At1_unique_match_prop`.
- Lemma 19 (`pmp.tex` lines 764–776): `imsToPmpOne_surjective`,
  `ims132EquivPmpOne`, `ims132EquivPmpOne_fin8_example`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_03867

open Equiv (Perm)

section InversionSum

/-- An element of `IMS_n(132)`: a `132`-avoiding permutation `σ : Perm (Fin n)` together with
a marked inversion `(fst, snd) ∈ Finset.univ.inversions σ` (`fst < snd` and `σ snd < σ fst`). -/
@[ext]
structure InversionMarked132 (n : ℕ) where
  /-- The underlying `132`-avoiding permutation. -/
  perm : Perm (Fin n)
  /-- Proof that `perm` avoids the classical pattern `132`. -/
  avoids : perm.AvoidsPattern PatternPerm.perm132
  /-- The earlier index of the marked inversion. -/
  fst : Fin n
  /-- The later index of the marked inversion. -/
  snd : Fin n
  /-- Order on positions: `fst < snd`. -/
  fst_lt_snd : fst < snd
  /-- Order reversal on values: `perm snd < perm fst`. -/
  val_snd_lt_fst : perm snd < perm fst

instance instDecidableEqInversionMarked132 (n : ℕ) : DecidableEq (InversionMarked132 n) :=
  fun a b ↦
    decidable_of_iff (a.perm = b.perm ∧ a.fst = b.fst ∧ a.snd = b.snd)
      ⟨fun ⟨h1, h2, h3⟩ ↦ by cases a; cases b; simp_all,
       fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩⟩

/-- Explicit equivalence between `InversionMarked132 n` and the Sigma type of `132`-avoiding
permutations paired with marked inversions. -/
noncomputable def inversionMarked132EquivSigma (n : ℕ) :
    InversionMarked132 n ≃
      Σ (σ : { σ : Perm (Fin n) // σ.AvoidsPattern PatternPerm.perm132 }),
        { p : Fin n × Fin n // p ∈ (Finset.univ : Finset (Fin n)).inversions σ.1 } where
  toFun x := ⟨⟨x.perm, x.avoids⟩, ⟨(x.fst, x.snd),
    Finset.mem_inversions.mpr
      ⟨Finset.mem_univ _, Finset.mem_univ _, x.fst_lt_snd, x.val_snd_lt_fst⟩⟩⟩
  invFun y :=
    { perm := y.1.1
      avoids := y.1.2
      fst := y.2.1.1
      snd := y.2.1.2
      fst_lt_snd := (Finset.mem_inversions.mp y.2.2).2.2.1
      val_snd_lt_fst := (Finset.mem_inversions.mp y.2.2).2.2.2 }
  left_inv x := by cases x; rfl
  right_inv y := by rcases y with ⟨⟨σ, hσ⟩, ⟨⟨a, b⟩, hab⟩⟩; rfl

noncomputable instance instFintypeInversionMarked132 (n : ℕ) : Fintype (InversionMarked132 n) :=
  Fintype.ofEquiv _ (inversionMarked132EquivSigma n).symm

/-- `|IMS_n(132)| = ∑_{σ ∈ S_n(132)} inv(σ)`. -/
theorem card_inversionMarked132 (n : ℕ) :
    Fintype.card (InversionMarked132 n) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) ↦ σ.AvoidsPattern PatternPerm.perm132),
        (Finset.univ.inversions σ).card := by
  classical
  rw [Fintype.card_congr (inversionMarked132EquivSigma n), Fintype.card_sigma]
  simp only [Fintype.card_coe]
  exact (Finset.sum_subtype (Finset.univ.filter
    (fun σ : Perm (Fin n) ↦ σ.AvoidsPattern PatternPerm.perm132))
    (fun _ ↦ by simp) (fun σ ↦ (Finset.univ.inversions σ).card)).symm

/-- For `σ : Perm (Fin n)`, `i : Fin (n + 1)` (the inserted value), and `j : Fin (n + 1)`
(the insertion position), `insertValAt σ i j : Perm (Fin (n + 1))` corresponds to `θ(σ, i, j)`:
it inserts `i` at position `j` and shifts values `≥ i` up by `1`. -/
def insertValAt {n : ℕ} (σ : Perm (Fin n)) (i j : Fin (n + 1)) : Perm (Fin (n + 1)) :=
  (finSuccEquiv' j).trans ((Equiv.optionCongr σ).trans (finSuccEquiv' i).symm)

@[simp, grind =] theorem insertValAt_apply_same {n : ℕ} (σ : Perm (Fin n)) (i j : Fin (n + 1)) :
    insertValAt σ i j j = i := by
  simp [insertValAt]

@[simp, grind =] theorem insertValAt_apply_succAbove {n : ℕ} (σ : Perm (Fin n))
    (i j : Fin (n + 1)) (k : Fin n) :
    insertValAt σ i j (j.succAbove k) = i.succAbove (σ k) := by
  simp [insertValAt]

theorem insertValAt_def {n : ℕ} (σ : Perm (Fin n)) (i j : Fin (n + 1)) (x : Fin (n + 1)) :
    insertValAt σ i j x =
      j.insertNth (α := fun _ ↦ Fin (n + 1)) i (fun k ↦ i.succAbove (σ k)) x := by
  refine Fin.succAboveCases j ?_ (fun k ↦ ?_) x <;> simp

/-- Concrete benchmark for `θ(2143, 3, 2) = 23154` (0-indexed). -/
theorem insertValAt_benchmark :
    let π4 := PatternPerm.ofList [2, 1, 4, 3] (by decide) (by decide) (by decide)
    let π5 := PatternPerm.ofList [2, 3, 1, 5, 4] (by decide) (by decide) (by decide)
    let σ : Perm (Fin 4) := Equiv.permCongr (Fin.castOrderIso rfl).toEquiv π4.perm
    (insertValAt σ ⟨2, by decide⟩ ⟨1, by decide⟩ : Perm (Fin 5)) =
      Equiv.permCongr (Fin.castOrderIso rfl).toEquiv π5.perm := by
  ext x; fin_cases x <;> decide

/-- The map `Φ : IMS_n(132) → {σ : Perm (Fin (n + 1)) // pmpCount σ pmp132At1 = 1}`
defined by `Φ(σ, k, ℓ) = insertValAt σ (σ ℓ).castSucc k.castSucc` (`θ(σ, σ_ℓ, k)` in 1-indexed
notation). -/
def imsToPmpOneFun {n : ℕ} (x : InversionMarked132 n) : Perm (Fin (n + 1)) :=
  insertValAt x.perm (x.perm x.snd).castSucc x.fst.castSucc

theorem imsToPmpOneFun_def {n : ℕ} (x : InversionMarked132 n) :
    imsToPmpOneFun x = insertValAt x.perm (x.perm x.snd).castSucc x.fst.castSucc := rfl

/-- For every `x ∈ IMS_n(132)`, `Φ(x)` has exact `\underline{1}32`-match count `1`, uniquely at
position `x.fst.castSucc`. -/
theorem hasPmpMatch_pmp132At1_imsToPmpOneFun_iff {n : ℕ} (x : InversionMarked132 n)
    (p : Fin (n + 1)) :
    HasPmpMatch (imsToPmpOneFun x) MarkedPattern.pmp132At1 p ↔ p = x.fst.castSucc := by
  rw [hasPmpMatch_pmp132At1_iff]
  set σ := x.perm
  set k := x.fst
  set ℓ := x.snd
  set i := (σ ℓ).castSucc
  set j := k.castSucc
  have hkl : k < ℓ := x.fst_lt_snd
  have hval : σ ℓ < σ k := x.val_snd_lt_fst
  have h132_k : ∃ u v : Fin (n + 1),
      j < u ∧ u < v ∧
        imsToPmpOneFun x j < imsToPmpOneFun x v ∧ imsToPmpOneFun x v < imsToPmpOneFun x u := by
    refine ⟨j.succAbove k, j.succAbove ℓ, ?_, ?_, ?_, ?_⟩
    · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [j])]
      exact Fin.castSucc_lt_succ
    · exact j.succAboveOrderEmb.strictMono hkl
    · rw [imsToPmpOneFun_def, insertValAt_apply_same, insertValAt_apply_succAbove,
        Fin.succAbove_of_le_castSucc _ _ (le_refl _)]
      exact Fin.castSucc_lt_succ
    · rw [imsToPmpOneFun_def, insertValAt_apply_succAbove, insertValAt_apply_succAbove]
      exact i.succAboveOrderEmb.strictMono hval
  constructor
  · rintro ⟨u, v, hpu, huv, hpv, hvu⟩
    by_contra hpne
    have hnot_132 : ∀ a b c : Fin n, a < b → b < c → ¬ (σ a < σ c ∧ σ c < σ b) :=
      (Equiv.Perm.avoidsPattern_perm132_iff σ).mp x.avoids
    obtain ⟨p', rfl⟩ := Fin.exists_succAbove_eq hpne
    by_cases hu_eq : u = j
    · subst hu_eq
      have hp'k : p' < k := (Fin.succAbove_lt_iff_castSucc_lt j p').mp hpu
      have hv_ne : v ≠ j := ne_of_gt huv
      obtain ⟨v', rfl⟩ := Fin.exists_succAbove_eq hv_ne
      have hk_le_v' : k ≤ v' := by
        by_contra hlt_vk
        have h1 : j.succAbove v' < j :=
          (Fin.succAbove_lt_iff_castSucc_lt j v').mpr (not_le.mp hlt_vk)
        exact absurd (huv.trans h1) (lt_irrefl _)
      have hpv' : σ p' < σ v' := by
        rw [imsToPmpOneFun_def, insertValAt_apply_succAbove, insertValAt_apply_succAbove] at hpv
        exact i.succAboveOrderEmb.lt_iff_lt.mp hpv
      have hvu' : i.succAbove (σ v') < i := by
        rw [imsToPmpOneFun_def, insertValAt_apply_succAbove, insertValAt_apply_same] at hvu
        exact hvu
      have hσv'_lt : σ v' < σ ℓ := by
        rcases lt_or_ge (σ v').castSucc i with hlt | hle
        · exact Fin.castSucc_lt_castSucc_iff.mp hlt
        · rw [Fin.succAbove_of_le_castSucc _ _ hle] at hvu'
          exact absurd hvu' (not_lt.mpr (hle.trans (Fin.castSucc_le_succ _)))
      rcases eq_or_lt_of_le hk_le_v' with rfl | hkv'
      · exact absurd (hσv'_lt.trans hval) (lt_irrefl _)
      · exact hnot_132 p' k v' hp'k hkv' ⟨hpv', hσv'_lt.trans hval⟩
    · obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq hu_eq
      by_cases hv_eq : v = j
      · subst hv_eq
        have hp'k : p' < k := (Fin.succAbove_lt_iff_castSucc_lt j p').mp (hpu.trans huv)
        have hσp'_lt : σ p' < σ ℓ := by
          have hpv' := hpv
          rw [imsToPmpOneFun_def, insertValAt_apply_succAbove, insertValAt_apply_same] at hpv'
          rcases lt_or_ge (σ p').castSucc i with hlt | hle
          · rw [Fin.succAbove_of_castSucc_lt _ _ hlt] at hpv'
            exact Fin.castSucc_lt_castSucc_iff.mp hpv'
          · rw [Fin.succAbove_of_le_castSucc _ _ hle] at hpv'
            exact absurd hpv' (not_lt.mpr (hle.trans (Fin.castSucc_le_succ _)))
        exact hnot_132 p' k ℓ hp'k hkl ⟨hσp'_lt, hval⟩
      · obtain ⟨v', rfl⟩ := Fin.exists_succAbove_eq hv_eq
        rw [imsToPmpOneFun_def, insertValAt_apply_succAbove, insertValAt_apply_succAbove] at hpv hvu
        have hpu' : p' < u' := j.succAboveOrderEmb.lt_iff_lt.mp hpu
        have huv' : u' < v' := j.succAboveOrderEmb.lt_iff_lt.mp huv
        have hpv' : σ p' < σ v' := i.succAboveOrderEmb.lt_iff_lt.mp hpv
        have hvu' : σ v' < σ u' := i.succAboveOrderEmb.lt_iff_lt.mp hvu
        exact hnot_132 p' u' v' hpu' huv' ⟨hpv', hvu'⟩
  · rintro rfl; exact h132_k

theorem pmpCount_pmp132At1_imsToPmpOneFun {n : ℕ} (x : InversionMarked132 n) :
    pmpCount (imsToPmpOneFun x) MarkedPattern.pmp132At1 = 1 := by
  rw [pmpCount_def, pmpMatchSet_def]
  have heq : Finset.univ.filter (HasPmpMatch (imsToPmpOneFun x) MarkedPattern.pmp132At1) =
      {x.fst.castSucc} := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact hasPmpMatch_pmp132At1_imsToPmpOneFun_iff x p
  rw [heq, Finset.card_singleton]

/-- The map `Φ : IMS_n(132) → {σ : Perm (Fin (n + 1)) // pmpCount σ pmp132At1 = 1}`. -/
def imsToPmpOne (n : ℕ) (x : InversionMarked132 n) :
    { σ : Perm (Fin (n + 1)) // pmpCount σ MarkedPattern.pmp132At1 = 1 } :=
  ⟨imsToPmpOneFun x, pmpCount_pmp132At1_imsToPmpOneFun x⟩

theorem imsToPmpOne_injective (n : ℕ) : Function.Injective (imsToPmpOne n) := by
  intro x y hxy
  have hfun : imsToPmpOneFun x = imsToPmpOneFun y := congrArg Subtype.val hxy
  have h1 : x.fst.castSucc = y.fst.castSucc := by
    rw [← hasPmpMatch_pmp132At1_imsToPmpOneFun_iff y x.fst.castSucc, ← hfun,
      hasPmpMatch_pmp132At1_imsToPmpOneFun_iff]
  have hfst : x.fst = y.fst := Fin.castSucc_injective _ h1
  have hval_i : (x.perm x.snd).castSucc = (y.perm y.snd).castSucc := by
    have ha := congrFun (congrArg DFunLike.coe hfun) x.fst.castSucc
    simp only [imsToPmpOneFun_def, insertValAt_apply_same] at ha
    rw [hfst, insertValAt_apply_same] at ha
    exact ha
  have hperm : x.perm = y.perm := by
    ext a
    have ha := congrFun (congrArg DFunLike.coe hfun) (x.fst.castSucc.succAbove a)
    simp only [imsToPmpOneFun_def, insertValAt_apply_succAbove] at ha
    rw [hfst, insertValAt_apply_succAbove, ← hval_i] at ha
    exact congrArg Fin.val (Fin.succAbove_right_injective ha)
  have hsnd : x.snd = y.snd := by
    apply y.perm.injective
    have heq := Fin.castSucc_injective _ hval_i
    simpa [hperm] using heq
  exact InversionMarked132.ext hperm hfst hsnd

/-- If `σ : Perm (Fin (n + 1))` has `pmp_{\underline{1}32}(σ) = 1` with unique
`\underline{1}32`-match at `t : Fin (n + 1)`, then:
1. `t.val + 1 < n + 1` and `σ t < σ ⟨t.val + 1, ...⟩` (`σ_t < σ_{t+1}`);
2. `σ t` is not `n` (`(σ t).val + 1 < n + 1`) and `t < σ.symm ⟨(σ t).val + 1, ...⟩` (`σ_t + 1`
   lies strictly to the right of `t`);
3. `σ ⟨t.val + 1, ...⟩ ≠ ⟨(σ t).val + 1, ...⟩` (`σ_{t+1} ≠ σ_t + 1`). -/
theorem pmp132At1_unique_match_prop {n : ℕ} {σ : Perm (Fin (n + 1))}
    (hcnt : pmpCount σ MarkedPattern.pmp132At1 = 1) {t : Fin (n + 1)}
    (ht : HasPmpMatch σ MarkedPattern.pmp132At1 t) :
    ∃ (ht1 : t.val + 1 < n + 1) (hv1 : (σ t).val + 1 < n + 1),
      σ t < σ ⟨t.val + 1, ht1⟩ ∧
        t < σ.symm ⟨(σ t).val + 1, hv1⟩ ∧
          σ ⟨t.val + 1, ht1⟩ ≠ ⟨(σ t).val + 1, hv1⟩ := by
  have huniq : ∀ p : Fin (n + 1), HasPmpMatch σ MarkedPattern.pmp132At1 p → p = t := by
    intro p hp
    rw [pmpCount_def, pmpMatchSet_def] at hcnt
    have hsub : {p, t} ⊆ Finset.univ.filter (HasPmpMatch σ MarkedPattern.pmp132At1) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simpa using ‹_›
    by_contra hne
    have h2 : 2 ≤ (Finset.univ.filter (HasPmpMatch σ MarkedPattern.pmp132At1)).card := by
      simpa [Finset.card_pair hne] using Finset.card_le_card hsub
    omega
  obtain ⟨u, v, htu, huv, htv, hvu⟩ := (hasPmpMatch_pmp132At1_iff σ t).mp ht
  have ht1 : t.val + 1 < n + 1 := by
    have := u.isLt; have htu' : t.val < u.val := htu; omega
  let t1 : Fin (n + 1) := ⟨t.val + 1, ht1⟩
  have hst1_gt : σ t < σ t1 := by
    by_contra hle
    have hlt1 : σ t1 < σ t := lt_of_le_of_ne (not_lt.mp hle)
      (fun he ↦ by have := Fin.ext_iff.mp (σ.injective he); dsimp [t1] at this; omega)
    rcases lt_or_eq_of_le (show t1.val ≤ u.val by change t.val + 1 ≤ u.val; exact htu) with h1 | h1
    · have hmatch : HasPmpMatch σ MarkedPattern.pmp132At1 t1 :=
        (hasPmpMatch_pmp132At1_iff σ t1).mpr ⟨u, v, h1, huv, hlt1.trans htv, hvu⟩
      have heq := Fin.ext_iff.mp (huniq t1 hmatch); dsimp [t1] at heq; omega
    · have hu_eq : t1 = u := Fin.ext h1
      rw [← hu_eq] at hvu
      exact absurd (hlt1.trans htv) (not_lt.mpr hvu.le)
  have hv1 : (σ t).val + 1 < n + 1 := by
    have := (σ v).isLt; have htv' : (σ t).val < (σ v).val := htv; omega
  let sv1 : Fin (n + 1) := ⟨(σ t).val + 1, hv1⟩
  have hpos_sv1 : t < σ.symm sv1 := by
    by_contra hle
    have hlt_pos : σ.symm sv1 < t := lt_of_le_of_ne (not_lt.mp hle)
      (fun he ↦ by
        have := congrArg (fun x ↦ (σ x).val) he
        simp only [Equiv.apply_symm_apply, Fin.val_mk, sv1] at this; omega)
    have hlt_sv1_v : sv1 < σ v := by
      rcases lt_or_eq_of_le (show sv1.val ≤ (σ v).val by
          change (σ t).val + 1 ≤ (σ v).val; exact htv) with h1 | h1
      · exact h1
      · exfalso
        have hv_eq : σ v = sv1 := Fin.ext h1.symm
        have hv_pos : v = σ.symm sv1 := σ.injective (by simp [hv_eq])
        have : t < t := htu.trans (huv.trans (hv_pos ▸ hlt_pos))
        exact lt_irrefl _ this
    have hmatch : HasPmpMatch σ MarkedPattern.pmp132At1 (σ.symm sv1) :=
      (hasPmpMatch_pmp132At1_iff σ (σ.symm sv1)).mpr
        ⟨u, v, hlt_pos.trans htu, huv, by simpa [sv1] using hlt_sv1_v, hvu⟩
    have heq := huniq _ hmatch
    exact absurd heq (ne_of_lt hlt_pos)
  have hne_st1_sv1 : σ t1 ≠ sv1 := by
    intro heq
    have hst1_lt_v : σ t1 < σ v := by
      rcases lt_or_eq_of_le (show sv1.val ≤ (σ v).val by
          change (σ t).val + 1 ≤ (σ v).val; exact htv) with h1 | h1
      · exact heq ▸ Fin.lt_def.mpr h1
      · exfalso
        have hv_eq : σ v = sv1 := Fin.ext h1.symm
        have heqv : t1 = v := σ.injective (heq.trans hv_eq.symm)
        have : u.val < t1.val := by rw [heqv]; exact huv
        have : t1.val ≤ u.val := htu
        omega
    have ht1_lt_u : t1 < u := by
      rcases lt_or_eq_of_le (show t1.val ≤ u.val by exact htu) with h1 | h1
      · exact h1
      · exfalso
        have hu_eq : t1 = u := Fin.ext h1
        rw [← hu_eq] at hvu
        exact absurd (hst1_lt_v.trans hvu) (lt_irrefl _)
    have hmatch : HasPmpMatch σ MarkedPattern.pmp132At1 t1 :=
      (hasPmpMatch_pmp132At1_iff σ t1).mpr ⟨u, v, ht1_lt_u, huv, hst1_lt_v, hvu⟩
    have heqt := Fin.ext_iff.mp (huniq t1 hmatch); dsimp [t1] at heqt; omega
  exact ⟨ht1, hv1, hst1_gt, hpos_sv1, hne_st1_sv1⟩

/-- The map `Φ : IMS_n(132) → {σ ∈ S_{n+1} | pmp_{\underline{1}32}(σ) = 1}` is surjective. -/
theorem imsToPmpOne_surjective (n : ℕ) : Function.Surjective (imsToPmpOne n) := by
  rintro ⟨σ, hcnt⟩
  have hne_set : (Finset.univ.filter (HasPmpMatch σ MarkedPattern.pmp132At1)).Nonempty := by
    rw [← Finset.card_pos, ← pmpMatchSet_def, ← pmpCount_def, hcnt]; exact Nat.zero_lt_one
  rcases hne_set with ⟨t, ht_mem⟩
  have ht : HasPmpMatch σ MarkedPattern.pmp132At1 t := (Finset.mem_filter.mp ht_mem).2
  obtain ⟨ht1, hv1, hst1_gt, hpos_sv1, hne_st1_sv1⟩ := pmp132At1_unique_match_prop hcnt ht
  let t1 : Fin (n + 1) := ⟨t.val + 1, ht1⟩
  let sv1 : Fin (n + 1) := ⟨(σ t).val + 1, hv1⟩
  have ht_lt_n : t.val < n := by omega
  have hvt_lt_n : (σ t).val < n := by omega
  let k : Fin n := ⟨t.val, ht_lt_n⟩
  let i0 : Fin n := ⟨(σ t).val, hvt_lt_n⟩
  have hk_cast : k.castSucc = t := Fin.ext rfl
  have hi0_cast : i0.castSucc = σ t := Fin.ext rfl
  let g : Fin n → Fin n := fun a ↦ i0.predAbove (σ (t.succAbove a))
  have hg_inj : Function.Injective g := fun a b hab ↦ by
    dsimp only [g] at hab
    have ha_ne : σ (t.succAbove a) ≠ i0.castSucc := fun h ↦
      Fin.succAbove_ne t a (σ.injective (hi0_cast ▸ h))
    have hb_ne : σ (t.succAbove b) ≠ i0.castSucc := fun h ↦
      Fin.succAbove_ne t b (σ.injective (hi0_cast ▸ h))
    have hsucc : i0.castSucc.succAbove (i0.predAbove (σ (t.succAbove a))) =
        i0.castSucc.succAbove (i0.predAbove (σ (t.succAbove b))) :=
      congrArg i0.castSucc.succAbove hab
    rw [Fin.succAbove_predAbove ha_ne, Fin.succAbove_predAbove hb_ne] at hsucc
    exact Fin.succAbove_right_injective (σ.injective hsucc)
  let τ : Perm (Fin n) :=
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩)
  have hτ_succ : ∀ a : Fin n, i0.castSucc.succAbove (τ a) = σ (t.succAbove a) := fun a ↦ by
    dsimp only [τ]; rw [Equiv.ofBijective_apply]
    exact Fin.succAbove_predAbove (fun h ↦ Fin.succAbove_ne t a (σ.injective (hi0_cast ▸ h)))
  have ht1_eq : t.succAbove k = t1 := by
    rw [Fin.succAbove_of_le_castSucc _ _ (by simp [k, hk_cast])]
    exact Fin.ext rfl
  have hpos_sv1_ne : σ.symm sv1 ≠ t := ne_of_gt hpos_sv1
  obtain ⟨ℓ, hℓ⟩ := Fin.exists_succAbove_eq hpos_sv1_ne
  have hσℓ : σ (t.succAbove ℓ) = sv1 := by rw [hℓ, Equiv.apply_symm_apply]
  have hk_lt_ℓ : k < ℓ := by
    have hlt : t.succAbove k < t.succAbove ℓ := by
      rw [ht1_eq, hℓ]
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hgt
      · exact hne_st1_sv1 (by
          change σ t1 = sv1
          rw [← hσℓ, hℓ, heq])
      · have hgt' : (σ.symm sv1).val ≤ t.val := by
          change (σ.symm sv1).val < t.val + 1 at hgt; omega
        exact absurd hpos_sv1 (not_lt.mpr hgt')
    exact t.succAboveOrderEmb.lt_iff_lt.mp hlt
  have hτℓ : τ ℓ = i0 := by
    have h1 : i0.castSucc.succAbove (τ ℓ) = i0.castSucc.succAbove i0 := by
      rw [hτ_succ ℓ, hσℓ, Fin.succAbove_of_le_castSucc _ _ (by simp [i0])]
      exact Fin.ext (by dsimp [sv1, i0])
    exact Fin.succAbove_right_injective h1
  have hτℓ_lt_τk : τ ℓ < τ k := by
    have hlt : i0.castSucc.succAbove (τ ℓ) < i0.castSucc.succAbove (τ k) := by
      rw [hτ_succ ℓ, hτ_succ k, hσℓ, ht1_eq]
      change (σ t).val + 1 < (σ t1).val
      have h1 : (σ t).val < (σ t1).val := hst1_gt
      have h2 : (σ t1).val ≠ (σ t).val + 1 := fun h ↦ hne_st1_sv1 (Fin.ext h)
      omega
    exact i0.castSucc.succAboveOrderEmb.lt_iff_lt.mp hlt
  have hΦ_eq : insertValAt τ (τ ℓ).castSucc k.castSucc = σ := by
    ext p
    refine Fin.succAboveCases t ?_ (fun a ↦ ?_) p
    · rw [← hk_cast, insertValAt_apply_same, hτℓ]
      exact congrArg Fin.val hi0_cast
    · rw [← hk_cast, insertValAt_apply_succAbove, hτℓ, hτ_succ a, hk_cast]
  have hτ_avoids : τ.AvoidsPattern PatternPerm.perm132 := by
    rw [Equiv.Perm.avoidsPattern_perm132_iff]
    intro a b c hab hbc ⟨hac, hcb⟩
    have h132_t : HasPmpMatch σ MarkedPattern.pmp132At1 (t.succAbove a) := by
      rw [hasPmpMatch_pmp132At1_iff]
      refine ⟨t.succAbove b, t.succAbove c,
        t.succAboveOrderEmb.strictMono hab, t.succAboveOrderEmb.strictMono hbc, ?_, ?_⟩
      · rw [← hτ_succ a, ← hτ_succ c]
        exact i0.castSucc.succAboveOrderEmb.strictMono hac
      · rw [← hτ_succ c, ← hτ_succ b]
        exact i0.castSucc.succAboveOrderEmb.strictMono hcb
    have hcard : 2 ≤ (Finset.univ.filter (HasPmpMatch σ MarkedPattern.pmp132At1)).card := by
      have hsub : {t.succAbove a, t} ⊆
          Finset.univ.filter (HasPmpMatch σ MarkedPattern.pmp132At1) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simpa using ‹_›
      simpa [Finset.card_pair (Fin.succAbove_ne t a)] using Finset.card_le_card hsub
    rw [← pmpMatchSet_def, ← pmpCount_def, hcnt] at hcard; omega
  refine ⟨⟨τ, hτ_avoids, k, ℓ, hk_lt_ℓ, hτℓ_lt_τk⟩, Subtype.ext ?_⟩
  simpa [imsToPmpOne, imsToPmpOneFun_def] using hΦ_eq

/-- Explicit bijection `IMS_n(132) ≃ {σ : Perm (Fin (n + 1)) // pmpCount σ pmp132At1 = 1}`. -/
noncomputable def ims132EquivPmpOne (n : ℕ) :
    InversionMarked132 n ≃
      { σ : Perm (Fin (n + 1)) // pmpCount σ MarkedPattern.pmp132At1 = 1 } :=
  Equiv.ofBijective (imsToPmpOne n) ⟨imsToPmpOne_injective n, imsToPmpOne_surjective n⟩

/-- Concrete benchmark: `|IMS_3(132)| = 8`. -/
theorem inversionMarked132_three_card :
    Fintype.card (InversionMarked132 3) = 8 := by
  have heq : Fintype.card (InversionMarked132 3) =
      (Finset.univ.filter (fun σ : Perm (Fin 4) ↦
        pmpCount σ MarkedPattern.pmp132At1 = 1)).card := by
    rw [Fintype.card_congr (ims132EquivPmpOne 3), Fintype.card_subtype]
  rw [heq]; decide

/-- Concrete benchmark (0-indexed): on `σ = 785269314 ∈ S_9`, the unique `\underline{1}32`-match
is at `2` (0-indexed `⟨3, 1⟩`), corresponding under `Φ` to
`674\underline{5}8\underline{2}13 ∈ IMS_8(132)`. -/
theorem ims132EquivPmpOne_fin8_example :
    let π8 := PatternPerm.ofList [6, 7, 4, 5, 8, 2, 1, 3] (by decide) (by decide) (by decide)
    let π9 := PatternPerm.ofList [7, 8, 5, 2, 6, 9, 3, 1, 4] (by decide) (by decide) (by decide)
    let τ : Perm (Fin 8) := Equiv.permCongr (Fin.castOrderIso rfl).toEquiv π8.perm
    imsToPmpOneFun
      { perm := τ
        avoids := by
          rw [Equiv.Perm.avoidsPattern_perm132_iff]
          decide
        fst := ⟨3, by decide⟩
        snd := ⟨5, by decide⟩
        fst_lt_snd := by decide
        val_snd_lt_fst := by decide } =
      Equiv.permCongr (Fin.castOrderIso rfl).toEquiv π9.perm := by
  ext x; fin_cases x <;> decide

end InversionSum

namespace MarkedPattern

section Theorem13

/-- For all `n : ℕ`, the coefficient of `x^1` in `P_{n+1, \underline{1}32}(x)` equals the total
number of inversions summed over all `132`-avoiding permutations in `S_n`. -/
theorem coeff_one_pmpGenPoly_pmp132At1 (n : ℕ) :
    (pmp132At1.pmpGenPoly (n + 1)).coeff 1 =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
          σ.AvoidsPattern PatternPerm.perm132),
        (Finset.univ.inversions σ).card := by
  rw [coeff_pmpGenPoly, ← card_inversionMarked132 n,
    Fintype.card_congr (ims132EquivPmpOne n), Fintype.card_subtype]

end Theorem13

end MarkedPattern

end Papers.arxiv_2102_03867
