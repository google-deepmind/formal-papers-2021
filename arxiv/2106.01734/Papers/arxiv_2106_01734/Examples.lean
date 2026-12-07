module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Bauer, "Instance reducibility and
   Weihrauch degrees", arXiv:2106.01734 (v5), https://arxiv.org/abs/2106.01734, DOI:
   https://doi.org/10.46298/lmcs-18(3:20)2022. Original paper copyright (c) 2022 Andrej Bauer,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Realizability.Kleene
public import Papers.arxiv_2106_01734.Weihrauch

/-!
# Examples of Instance Degrees and Extended Weihrauch Degrees

This file formalizes Section 4 of Andrej Bauer, *Instance reducibility and Weihrauch degrees*
(`arXiv:2106.01734v5`, `examples.tex`), under standard Lean axioms:
* Section 4.1 (``): collapse of non-`¬¬`-dense degrees to `⊤` when
  `A' = ⊤`, the exponential assembly `N^N` (`natExpAsm`), Church's thesis `CT` as both a
  realizability predicate (`ctAsmPred`) and an extended Weihrauch predicate (`ctExtPred`),
  triviality of `CT` in the effective topos `(KleeneFirst, ⊤)`, and `CT` in Kleene–Vesley
  realizability `(KleeneSecond, effectiveSubPCA)` as a non-trivial non-`¬¬`-dense degree strictly
  below `⊤` and outside the ordinary Weihrauch degrees.
* Section 4.2 (``): the monotone truth-value embedding `T_θ`
  (`monoTruthOrd`, `monoTruthExt`) and anti-monotone truth-value embedding `θ^⋆` (`antiTruthExt`),
  their assembly origins from Section 2.6, their order and meet-semilattice laws, and the
  characterization that `θ^⋆` belongs to the image of ordinary Weihrauch degrees iff `θ` is
  nonempty.
* Section 4.3 (``): the four uniformity regimes for maps
  `φ, ψ : ℕ → 𝒫(A)` between `N` and `∇ℕ` (including the corrected general criterion, the `A' = ⊤`
  characterization, and the Kleene–Vesley counterexample `diagConstPred` to `examples.tex:96`),
  together with Weak Excluded Middle (`wlemExt`) and the Limited Principle of Omniscience
  (`lpoExt`) satisfying `LPO <_W WLEM` in Kleene–Vesley realizability.

## Main declarations

* `pair_kComb_mem_existsUnary_notPred`, `exists_mem_existsUnary_notPred_iff`,
  `not_isNotNotDense_top_iff_equiv_itop`, `AsmInstanceDegree.not_isNotNotDense_top_iff_eq_top`:
  collapse of non-`¬¬`-dense predicates to `⊤` when `A' = ⊤`.
* `natExpAsm`, `ctAsmPred`, `ctExtPred`, `toExtWeihrauch_ctAsmPred`,
  `ctAsmPred_kleeneFirst_equiv_trueUnit`, `not_isNotNotDense_ctAsmPred_kleeneSecond`,
  `not_mem_existsUnary_notPred_ctAsmPred_kleeneSecond`, `ctExtDegree_kleeneSecond_lt_top`:
  Church's thesis on `N^N` in `(KleeneFirst, ⊤)` and `(KleeneSecond, effectiveSubPCA)`.
* `monoTruthOrd`, `monoTruthAsmPred`, `monoTruthExt`, `extWeihrauchLe_monoTruthExt_iff`,
  `antiTruthAsmPred`, `antiTruthExt`, `extWeihrauchLe_antiTruthExt_iff`,
  `antiTruthExt_mem_range_ordEmbedding_iff`: monotone and anti-monotone Medvedev/truth embeddings.
* `natModestPred`, `natNablaPred`, `rzInstanceLe_natModest_natModest_iff`,
  `rzInstanceLe_natNabla_natModest_iff`, `rzInstanceLe_natNabla_natModest_top_iff`,
  `diagConstPred_counterexample`, `rzInstanceLe_natModest_natNabla_iff`,
  `rzInstanceLe_natNabla_natNabla_iff`: the four `(N / ∇ℕ)` uniformity regimes and Kleene–Vesley
  counterexample.
* `rzWlemAsmPred`, `wlemExt`, `rzWlemAsmPred_toExtWeihrauch_equiv`, `lpoExt`,
  `lpoExt_le_wlemExt`, `not_wlemExt_le_lpoExt`, `lpoExtDegree_lt_wlemExtDegree`: separation
  `LPO <_W WLEM` in Kleene–Vesley realizability.

## Source correspondence

* Section 4.1 (`examples.tex`, ``, lines 6–47):
  `pair_kComb_mem_existsUnary_notPred`, `not_isNotNotDense_top_iff_equiv_itop`, `natExpAsm`,
  `natExpAsm_carrier_iff`, `realizes_natExpAsm_iff`, `ctAsmPred`, `ctExtPred`,
  `toExtWeihrauch_ctAsmPred`, `mem_forallUnary_ctAsmPred_iff`,
  `realizerToCodeComb_mem_forallUnary_ctAsmPred`, `ctAsmPred_kleeneFirst_equiv_trueUnit`,
  `not_isNotNotDense_ctAsmPred_kleeneSecond`, `ctExtDegree_kleeneSecond_notMem_ordRange`,
  `not_mem_existsUnary_notPred_ctAsmPred_kleeneSecond`, `ctExtDegree_kleeneSecond_lt_top`.
* Section 4.2 (`examples.tex`, ``, lines 49–75):
  `monoTruthOrd`, `monoTruthAsmPred`, `monoTruthExt`, `toExtWeihrauch_monoTruthOrd`,
  `toExtWeihrauch_monoTruthAsmPred`, `extWeihrauchLe_monoTruthExt_iff`, `antiTruthAsmPred`,
  `antiTruthExt`, `toExtWeihrauch_antiTruthAsmPred`, `extWeihrauchLe_antiTruthExt_iff`,
  `antiTruthExt_orPred_degree`, `antiTruthExt_mem_range_ordEmbedding_iff`.
* Section 4.3 (`examples.tex`, ``, lines 77–166):
  items (1)–(4) (``–``) via
  `rzInstanceLe_natModest_natModest_iff`, `rzInstanceLe_natNabla_natModest_iff`,
  `rzInstanceLe_natNabla_natModest_top_iff`, `diagConstPred_counterexample`,
  `rzInstanceLe_natModest_natNabla_iff`, `rzInstanceLe_natNabla_natNabla_iff`, and `WLEM` vs `LPO`
  (``) via `rzWlemAsmPred`, `wlemExt`, `lpoExt`,
  `lpoExt_le_wlemExt_of_cond`, `lpoExt_le_wlemExt`, `not_wlemExt_le_lpoExt`,
  `lpoExtDegree_lt_wlemExtDegree`.

## Formalization Notes

* Section 4.3, item 2 (`examples.tex`, line 96): the source states that `(φ, ∇ℕ) ≤_I (ψ, N)`
  "happens precisely when `ψ ≡_I ⊤⊤` or `φ ≡_I ⊤_1`". While the disjunction is always sufficient
  (`rzInstanceLe_natNabla_natModest_of_equiv_itop_or_trueUnit`) and is both necessary and sufficient
  when `A' = ⊤` (`rzInstanceLe_natNabla_natModest_top_iff`), necessity fails in relative
  realizability (`A' ≠ ⊤`): in Kleene–Vesley realizability `(KleeneSecond, effectiveSubPCA)`, the
  constant non-computable singleton predicate `diagConstPred _ = {ofSeq diagSeq}` satisfies
  `(diagConstPred, ∇ℕ) ≤_I (diagConstPred, N)` via `ℓ₂ = iComb`, while neither
  `(diagConstPred, N) ≡_I ⊤⊤` nor `(diagConstPred, ∇ℕ) ≡_I ⊤_1` holds
  (`diagConstPred_counterexample`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2106_01734

open Realizability PartialCombinatoryAlgebra

universe u v w

section HelperLemmas

variable {A : Type u} [PartialCombinatoryAlgebra A]

private abbrev sm := @Part.mem_some A

private lemma ev_app {n : ℕ} {t₁ t₂ : PCATerm A n} {e : Fin n → A} {a b c : A}
    (ha : a ∈ t₁.eval e) (hb : b ∈ t₂.eval e) (hc : c ∈ papp a b) :
    c ∈ (PCATerm.app t₁ t₂).eval e := mem_pappPart_iff.mpr ⟨a, ha, b, hb, hc⟩

private lemma ev_app₂ {n : ℕ} {t₀ t₁ t₂ : PCATerm A n} {e : Fin n → A} {f a b c : A}
    (hf : f ∈ t₀.eval e) (ha : a ∈ t₁.eval e) (hb : b ∈ t₂.eval e) (hc : c ∈ papp₂ f a b) :
    c ∈ (PCATerm.app (.app t₀ t₁) t₂).eval e :=
  let ⟨_, hm, hmc⟩ := mem_papp₂_iff.mp hc; ev_app (ev_app hf ha hm) hb hmc

private lemma ev_pair {n : ℕ} {t₁ t₂ : PCATerm A n} {e : Fin n → A} {a b : A}
    (ha : a ∈ t₁.eval e) (hb : b ∈ t₂.eval e) :
    pair a b ∈ (PCATerm.app (.app (.const pairComb) t₁) t₂).eval e := ev_app₂ (sm _) ha hb (by simp)

private lemma mem_papp_of_etaExpand₂ {ℓ s f u w : A} (hf : f ∈ papp (etaExpand₂ ℓ) s)
    (hw : w ∈ papp₂ ℓ s u) : w ∈ papp f u := by
  have hm := mem_papp₂_etaExpand₂ hw
  rwa [papp₂_def, Part.eq_some_iff.mpr hf, Part.bind_some] at hm

private def ignoreFirst (r : A) : A := abst₂ (.app (.const r) (.var 1))

private lemma ignoreFirst_mem {A' : ElementarySubPCA A} {r : A} (hr : r ∈ A') :
    ignoreFirst r ∈ A' := abst₂_mem ⟨hr, trivial⟩

private lemma mem_papp₂_ignoreFirst {r s p w : A} (hw : w ∈ papp r p) :
    w ∈ papp₂ (ignoreFirst r) s p := mem_papp₂_abst₂ (ev_app (sm r) (sm p) hw)

private lemma mem_trueUnit_pred (x : (AsmPred.trueUnit.{u, v} (A := A)).asm.carrier)
    (a : A) : a ∈ (AsmPred.trueUnit.{u, v} (A := A)).pred x := by
  have h : (AsmPred.trueUnit.{u, v} (A := A)) x = Set.univ := AsmPred.trueUnit_apply x
  exact h.symm ▸ Set.mem_univ a

end HelperLemmas

/-! ### Section 4.1: Non-trivial non-`¬¬`-dense degrees and Church's thesis -/

/-- Exponential assembly `N^N = (Assembly.natAsm A).expAsm (Assembly.natAsm A)` of PCA-tracked
functions `ℕ → ℕ`. -/
@[expose] def natExpAsm (A : Type u) [PartialCombinatoryAlgebra A] : Assembly.{u, 0} A :=
  (Assembly.natAsm A).expAsm (Assembly.natAsm A)

/-- Church's thesis realizability predicate `CT` on `natExpAsm A`, sending `f` to the set of
numerals `numeral m` of partial recursive codes `Nat.Partrec.Code.ofNatCode m` computing `f`. -/
@[expose] def ctAsmPred (A : Type u) [PartialCombinatoryAlgebra A] : AsmPred.{u, 0} A :=
  ⟨natExpAsm A, ⟨fun f ↦ { a : A | ∃ m : ℕ, a = numeral m ∧
    ∀ k : ℕ, (Nat.Partrec.Code.ofNatCode m).eval k = Part.some (f.1 k) }⟩⟩

/-- Extended Weihrauch predicate `CT : A → 𝒫(𝒫(A))` sending `r` to
`{{ m̄ ∈ A | ∀ k ∈ ℕ, r · k̄ = φ_m(k) }}` when `r · k̄` is a numeral for every `k : ℕ`, and `∅`
otherwise. -/
@[expose] def ctExtPred (A : Type u) [PartialCombinatoryAlgebra A] : ExtWeihrauchPred A :=
  ⟨fun r ↦ { θ : Set A |
    (∀ k : ℕ, ∃ n : ℕ, papp r (numeral k) = Part.some (numeral n)) ∧
    θ = { a : A | ∃ m : ℕ, a = numeral m ∧ ∀ k : ℕ,
      ∃ y ∈ (Nat.Partrec.Code.ofNatCode m).eval k,
        papp r (numeral k) = Part.some (numeral y) } }⟩

section NonNotNotDense

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}

/-- Whenever `r` realizes `a` in `P.asm` and `P.pred a = ∅`, the pair `⟨r, K⟩` realizes the
counterexample statement `∃ x : S, ¬ φ(x)` (`P.pred.notPred.existsUnary`). -/
theorem pair_kComb_mem_existsUnary_notPred {P : AsmPred.{u, v} A} {r : A} {a : P.asm.carrier}
    (hra : P.asm.Realizes r a) (ha : P.pred a = ∅) :
    pair r (kComb : A) ∈ P.pred.notPred.existsUnary :=
  RzPred.pair_mem_existsUnary hra (RzPred.mem_notPred_iff.mpr ha)

/-- Relative to any `A'`, the counterexample formula `∃ x : S, ¬ φ(x)` has an `A'`-realizer iff `P`
is instance-equivalent to `AsmPred.itop`. -/
theorem exists_mem_existsUnary_notPred_iff {P : AsmPred.{u, v} A} :
    (∃ p ∈ A', p ∈ P.pred.notPred.existsUnary) ↔
      RzInstanceEquiv A' P (AsmPred.itop.{u, w} (A := A)) := by
  rw [rzInstanceEquiv_iff, and_iff_right (AsmPred.le_itop A' P), AsmPred.itop_le_iff_exists_empty]
  constructor
  · rintro ⟨p, hpA, hmem⟩
    obtain ⟨a, ⟨r, hrp, hra⟩, ⟨v, _, hv⟩⟩ := RzPred.mem_existsUnary_iff.mp hmem
    exact ⟨a, ⟨r, A'.papp_mem (fstComb_mem A') hpA hrp, hra⟩, RzPred.mem_notPred_iff.mp hv⟩
  · rintro ⟨a, ⟨r, hrA, hra⟩, ha⟩
    exact ⟨pair r kComb, pair_mem hrA A'.kComb_mem, pair_kComb_mem_existsUnary_notPred hra ha⟩

/-- When `A' = ⊤`, a realizability predicate `P` fails to be `¬¬`-dense iff it represents the top
instance degree `AsmPred.itop`. -/
theorem not_isNotNotDense_top_iff_equiv_itop {P : AsmPred.{u, v} A} :
    ¬ P.IsNotNotDense ⊤ ↔ RzInstanceEquiv ⊤ P (AsmPred.itop.{u, w} (A := A)) := by
  rw [AsmPred.isNotNotDense_iff_forall_nonempty, not_forall, ← exists_mem_existsUnary_notPred_iff]
  simp only [ElementarySubPCA.mem_top, true_and, RzPred.mem_existsUnary_iff]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨r, hra⟩ := P.asm.exists_realizer a
    exact ⟨pair r kComb, RzPred.mem_existsUnary_iff.mp
      (pair_kComb_mem_existsUnary_notPred hra (Set.not_nonempty_iff_eq_empty.mp ha))⟩
  · rintro ⟨_, a, _, ⟨_, _, hv⟩⟩
    exact ⟨a, RzPred.mem_notPred_iff_not_nonempty.mp hv⟩

/-- When `A' = ⊤`, the top degree `⊤` is the unique non-`¬¬`-dense element of
`AsmInstanceDegree.{u, u} ⊤`. -/
theorem AsmInstanceDegree.not_isNotNotDense_top_iff_eq_top
    {d : AsmInstanceDegree.{u, u} (⊤ : ElementarySubPCA A)} :
    ¬ d.IsNotNotDense ↔ d = ⊤ := by
  induction d using AsmInstanceDegree.ind with
  | h P =>
    rw [AsmInstanceDegree.isNotNotDense_mk, not_isNotNotDense_top_iff_equiv_itop.{u, u, u},
      ← AsmInstanceDegree.mk_eq_mk_iff]
    rfl

/-- A function `g : ℕ → ℕ` belongs to `(natExpAsm A).carrier` iff some `r : A` satisfies
`∀ n : ℕ, papp r (numeral n) = Part.some (numeral (g n))`. -/
theorem natExpAsm_carrier_iff {g : ℕ → ℕ} :
    (∃ f : (natExpAsm A).carrier, f.1 = g) ↔
      ∃ r : A, ∀ n : ℕ, papp r (numeral n) = Part.some (numeral (g n)) := by
  refine (expAsm_carrier_iff_tracksInPCA (S := Assembly.natAsm A)
    (T := Assembly.natAsm A) g).trans ?_
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r, fun n ↦ ?_⟩, fun ⟨r, hr⟩ ↦ ⟨r, fun n s hs ↦ ?_⟩⟩
  · obtain ⟨t, ht, htn⟩ := hr (x := n) (s := numeral n) (Assembly.realizes_natAsm_iff.mpr rfl)
    rw [Assembly.realizes_natAsm_iff] at htn; subst htn
    exact Part.eq_some_iff.mpr ht
  · have hs' : s = numeral n := Assembly.realizes_natAsm_iff.mp hs
    subst hs'
    exact ⟨numeral (g n), Part.eq_some_iff.mp (hr n), Assembly.realizes_natAsm_iff.mpr rfl⟩

/-- An element `r : A` realizes `f : (natExpAsm A).carrier` iff
`∀ n : ℕ, papp r (numeral n) = Part.some (numeral (f.1 n))`. -/
theorem realizes_natExpAsm_iff {r : A} {f : (natExpAsm A).carrier} :
    (natExpAsm A).Realizes r f ↔
      ∀ n : ℕ, papp r (numeral n) = Part.some (numeral (f.1 n)) := by
  refine (Assembly.realizes_expAsm_iff (S := Assembly.natAsm A)
    (T := Assembly.natAsm A) (r := r) (f := f)).trans ?_
  refine ⟨fun hr n ↦ ?_, fun hr n s hs ↦ ?_⟩
  · obtain ⟨t, ht, htn⟩ := hr (x := n) (s := numeral n) (Assembly.realizes_natAsm_iff.mpr rfl)
    have htn' : t = numeral (f.1 n) := Assembly.realizes_natAsm_iff.mp htn
    subst htn'
    exact Part.eq_some_iff.mpr ht
  · have hs' : s = numeral n := Assembly.realizes_natAsm_iff.mp hs
    subst hs'
    exact ⟨numeral (f.1 n), Part.eq_some_iff.mp (hr n), Assembly.realizes_natAsm_iff.mpr rfl⟩

/-- Over a nontrivial PCA `A`, the exponential assembly `natExpAsm A` (`N^N`) is modest. -/
theorem isModest_natExpAsm [Nontrivial A] : (natExpAsm A).IsModest :=
  Assembly.isModest_expAsm_natAsm (Assembly.natAsm A)

@[simp, grind =] theorem ctAsmPred_apply (f : (natExpAsm A).carrier) :
    ctAsmPred A f = { a : A | ∃ m : ℕ, a = numeral m ∧
      ∀ k : ℕ, (Nat.Partrec.Code.ofNatCode m).eval k = Part.some (f.1 k) } := rfl

/-- Over a nontrivial PCA `A`, the associated extended Weihrauch predicate of `ctAsmPred A`
coincides with `ctExtPred A`. -/
theorem toExtWeihrauch_ctAsmPred [Nontrivial A] :
    (ctAsmPred A).toExtWeihrauch = ctExtPred A := by
  ext r θ
  by_cases hnum : ∀ k : ℕ, ∃ n : ℕ, papp r (numeral k) = Part.some (numeral n)
  · let g : ℕ → ℕ := fun k ↦ (hnum k).choose
    have hg : ∀ k : ℕ, papp r (numeral k) = Part.some (numeral (g k)) :=
      fun k ↦ (hnum k).choose_spec
    have htr : Assembly.TracksInPCA (S := Assembly.natAsm A) (T := Assembly.natAsm A) r g := by
      intro k s hs
      have hs' : s = numeral k := Assembly.realizes_natAsm_iff.mp hs
      subst hs'
      exact ⟨numeral (g k), Part.eq_some_iff.mp (hg k), Assembly.realizes_natAsm_iff.mpr rfl⟩
    let f : (natExpAsm A).carrier := ⟨g, r, htr⟩
    have hrf : (natExpAsm A).Realizes r f := htr
    rw [(ctAsmPred A).toExtWeihrauch_apply_of_realizes_of_isModest isModest_natExpAsm hrf]
    have hset : ctAsmPred A f = { a : A | ∃ m : ℕ, a = numeral m ∧ ∀ k : ℕ,
        ∃ y ∈ (Nat.Partrec.Code.ofNatCode m).eval k,
          papp r (numeral k) = Part.some (numeral y) } := by
      ext a
      change (∃ m : ℕ, a = numeral m ∧
          ∀ k : ℕ, (Nat.Partrec.Code.ofNatCode m).eval k = Part.some (g k)) ↔
        ∃ m : ℕ, a = numeral m ∧ ∀ k : ℕ,
          ∃ y ∈ (Nat.Partrec.Code.ofNatCode m).eval k,
            papp r (numeral k) = Part.some (numeral y)
      simp only [hg]
      refine exists_congr fun m ↦ and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
      constructor
      · intro hev; exact ⟨g k, Part.eq_some_iff.mp hev, rfl⟩
      · rintro ⟨y, hy, heq⟩
        obtain rfl : g k = y := numeral_injective (Part.some_injective heq)
        exact Part.eq_some_iff.mpr hy
    simp only [Set.mem_singleton_iff, ctExtPred, ExtWeihrauchPred.mk_apply, hset]
    exact ⟨fun h ↦ ⟨hnum, h⟩, fun h ↦ h.2⟩
  · have hn : ¬ ∃ f : (natExpAsm A).carrier, (natExpAsm A).Realizes r f := by
      rintro ⟨f, hrf⟩
      exact hnum fun k ↦ ⟨f.1 k, realizes_natExpAsm_iff.mp hrf k⟩
    rw [(ctAsmPred A).toExtWeihrauch_apply_of_not_exists_realizes hn]
    exact ⟨False.elim, fun h ↦ hnum h.1⟩

/-- An element `s : A` realizes `∀ f : N^N, CT(f)` iff for every `r ⊩_F f` there exists `m : ℕ`
with `papp s r = Part.some (numeral m)` and `f = φ_m`. -/
theorem mem_forallUnary_ctAsmPred_iff {s : A} :
    s ∈ (ctAsmPred A).pred.forallUnary ↔
      ∀ (r : A) (f : (natExpAsm A).carrier), (natExpAsm A).Realizes r f →
        ∃ m : ℕ, papp s r = Part.some (numeral m) ∧
          ∀ k : ℕ, (Nat.Partrec.Code.ofNatCode m).eval k = Part.some (f.1 k) := by
  rw [RzPred.mem_forallUnary_iff]
  refine forall₂_congr fun r f ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨w, hw, m, rfl, hm⟩
    exact ⟨m, Part.eq_some_iff.mpr hw, hm⟩
  · rintro ⟨m, hs, hm⟩
    exact ⟨numeral m, Part.eq_some_iff.mp hs, m, rfl, hm⟩

/-- In the effective topos `(KleeneFirst, ⊤)`, `KleeneFirst.realizerToCodeComb` realizes
`∀ f : N^N, CT(f)` with respect to uniform Curry numerals `numeral`. -/
theorem realizerToCodeComb_mem_forallUnary_ctAsmPred :
    KleeneFirst.realizerToCodeComb ∈ (ctAsmPred KleeneFirst).pred.forallUnary := by
  rw [mem_forallUnary_ctAsmPred_iff]
  intro r f hrf
  exact KleeneFirst.exists_code_of_realizer (realizes_natExpAsm_iff.mp hrf)

/-- Under the direct identity numeral representation `KleeneFirst.ofNat : ℕ → KleeneFirst` in
`(KleeneFirst, ⊤)`, the identity combinator `iComb` (`[a] a`) directly outputs a Gödel code
index of any `KleeneFirst`-tracked function `g : ℕ → ℕ`. -/
theorem iComb_realizes_ct_kleeneFirst_ofNat {r : KleeneFirst} {g : ℕ → ℕ}
    (hr : ∀ k : ℕ, papp r (KleeneFirst.ofNat k) = Part.some (KleeneFirst.ofNat (g k))) :
    ∃ m : ℕ, papp (iComb : KleeneFirst) r = Part.some (KleeneFirst.ofNat m) ∧
      ∀ k : ℕ, (Nat.Partrec.Code.ofNatCode m).eval k = Part.some (g k) := by
  refine ⟨r.toNat, by simp, fun k ↦ ?_⟩
  have hk : KleeneFirst.ofNat (g k) ∈ papp r (KleeneFirst.ofNat k) := Part.eq_some_iff.mp (hr k)
  rw [KleeneFirst.papp_eq, KleeneFirst.mem_papp_iff] at hk
  exact Part.eq_some_iff.mpr hk

/-- In the effective topos `(KleeneFirst, ⊤)`, Church's thesis `ctAsmPred KleeneFirst` is
instance-equivalent to `AsmPred.trueUnit`. -/
theorem ctAsmPred_kleeneFirst_equiv_trueUnit :
    RzInstanceEquiv ⊤ (ctAsmPred KleeneFirst) (AsmPred.trueUnit.{0, 0} (A := KleeneFirst)) := by
  refine ⟨AsmPred.le_trueUnit_iff.mpr ⟨KleeneFirst.realizerToCodeComb, trivial,
    realizerToCodeComb_mem_forallUnary_ctAsmPred⟩, ?_⟩
  have hid : ∃ f₀ : (natExpAsm KleeneFirst).carrier, f₀.1 = id :=
    natExpAsm_carrier_iff.mpr ⟨iComb, fun n ↦ by simp [id]⟩
  obtain ⟨f₀, _⟩ := hid
  obtain ⟨r₀, hr₀⟩ := (natExpAsm KleeneFirst).exists_realizer f₀
  exact ⟨kApp r₀, trivial, falseComb, trivial, fun x _ _ ↦
    ⟨f₀, ⟨r₀, by simp, hr₀⟩, fun p _ ↦ ⟨p, by simp, mem_trueUnit_pred x p⟩⟩⟩

/-- Diagonal non-computable function `KleeneSecond.diagSeq` as a member of
`(natExpAsm KleeneSecond).carrier`. -/
noncomputable def diagNatExpElem : (natExpAsm KleeneSecond).carrier :=
  ⟨KleeneSecond.diagSeq,
    let ⟨r, hr⟩ := (natExpAsm_carrier_iff (A := KleeneSecond) (g := KleeneSecond.diagSeq)).mpr
      (KleeneSecond.exists_realizer_natFun KleeneSecond.diagSeq)
    hr ▸ r.2⟩

@[simp] theorem diagNatExpElem_coe : (diagNatExpElem.1 : ℕ → ℕ) = KleeneSecond.diagSeq := by rfl

/-- At `diagNatExpElem`, `ctAsmPred KleeneSecond` is empty because `diagSeq` is not computable. -/
theorem ctAsmPred_kleeneSecond_diag_eq_empty :
    ctAsmPred KleeneSecond diagNatExpElem = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨m, _, hm⟩ ↦
    KleeneSecond.not_computable_diagSeq
      (KleeneFirst.computable_iff_exists_code_index.mpr ⟨m, hm⟩)

/-- In Kleene–Vesley realizability `(KleeneSecond, effectiveSubPCA)`, `ctAsmPred KleeneSecond` is
not `¬¬`-dense. -/
theorem not_isNotNotDense_ctAsmPred_kleeneSecond :
    ¬ (ctAsmPred KleeneSecond).IsNotNotDense KleeneSecond.effectiveSubPCA := by
  rw [AsmPred.isNotNotDense_iff_forall_nonempty]
  intro h
  exact (Set.not_nonempty_iff_eq_empty.mpr ctAsmPred_kleeneSecond_diag_eq_empty) (h diagNatExpElem)

/-- In Kleene–Vesley realizability, the extended Weihrauch degree of `ctExtPred KleeneSecond` does
not lie in the image of ordinary Weihrauch degrees. -/
theorem ctExtDegree_kleeneSecond_notMem_ordRange :
    ExtWeihrauchDegree.mk (A' := KleeneSecond.effectiveSubPCA) (ctExtPred KleeneSecond) ∉
      Set.range (OrdWeihrauchDegree.toExtWeihrauchOrderEmbedding KleeneSecond.effectiveSubPCA) := by
  intro hmem
  obtain ⟨f, heq, hfd, _⟩ := ExtWeihrauchDegree.mem_range_ordEmbedding_iff.mp hmem
  have hd : (ExtWeihrauchDegree.mk (A' := KleeneSecond.effectiveSubPCA)
      (ctExtPred KleeneSecond)).IsNotNotDense := by
    rw [← heq]; exact hfd
  rw [ExtWeihrauchDegree.isNotNotDense_mk, ← toExtWeihrauch_ctAsmPred,
    AsmPred.isNotNotDense_toExtWeihrauch_iff KleeneSecond.effectiveSubPCA] at hd
  exact not_isNotNotDense_ctAsmPred_kleeneSecond hd

/-- In Kleene–Vesley realizability, `∃ h : N^N, ¬ CT(h)` has no computable realizers in
`KleeneSecond.effectiveSubPCA`. -/
theorem not_mem_existsUnary_notPred_ctAsmPred_kleeneSecond
    {r : KleeneSecond} (hr : r ∈ KleeneSecond.effectiveSubPCA) :
    r ∉ (ctAsmPred KleeneSecond).pred.notPred.existsUnary := by
  intro hmem
  obtain ⟨h, ⟨u, hur, huh⟩, ⟨v, _, hvh⟩⟩ := RzPred.mem_existsUnary_iff.mp hmem
  have hu_eff : u ∈ KleeneSecond.effectiveSubPCA :=
    KleeneSecond.effectiveSubPCA.papp_mem (fstComb_mem _) hr hur
  let g : ℕ → ℕ := h.1
  have hcomp : Computable g := KleeneSecond.exists_effective_realizer_natFun_iff.mp
    ⟨u, hu_eff, realizes_natExpAsm_iff.mp huh⟩
  obtain ⟨m, hm⟩ := KleeneFirst.computable_iff_exists_code_index.mp hcomp
  have hct : (numeral m : KleeneSecond) ∈ ctAsmPred KleeneSecond h := ⟨m, rfl, hm⟩
  exact Set.notMem_empty (numeral m) (RzPred.mem_notPred_iff.mp hvh ▸ hct)

/-- In Kleene–Vesley realizability, `ctAsmPred KleeneSecond` is not instance-equivalent to
`AsmPred.itop`. -/
theorem not_ctAsmPred_kleeneSecond_equiv_itop :
    ¬ RzInstanceEquiv KleeneSecond.effectiveSubPCA (ctAsmPred KleeneSecond)
      (AsmPred.itop.{0, 0} (A := KleeneSecond)) := by
  rw [← exists_mem_existsUnary_notPred_iff]
  rintro ⟨r, hr, hmem⟩
  exact not_mem_existsUnary_notPred_ctAsmPred_kleeneSecond hr hmem

/-- In Kleene–Vesley realizability, the extended Weihrauch degree of `CT` is strictly below `⊤`
while failing `¬¬`-density (a non-trivial non-`¬¬`-dense degree). -/
theorem ctExtDegree_kleeneSecond_lt_top :
    ExtWeihrauchDegree.mk (A' := KleeneSecond.effectiveSubPCA) (ctExtPred KleeneSecond) < ⊤ ∧
      ¬ (ExtWeihrauchDegree.mk (A' := KleeneSecond.effectiveSubPCA)
          (ctExtPred KleeneSecond)).IsNotNotDense := by
  refine ⟨lt_top_iff_ne_top.mpr fun htop ↦ not_ctAsmPred_kleeneSecond_equiv_itop ?_, ?_⟩
  · let e := asmInstanceDegreeOrderIsoExtWeihrauch.{0, 0} KleeneSecond.effectiveSubPCA
    have hetop : e (AsmInstanceDegree.mk (AsmPred.itop.{0, 0} (A := KleeneSecond))) = ⊤ :=
      e.map_top
    rw [← hetop, ← toExtWeihrauch_ctAsmPred, asmInstanceDegreeOrderIsoExtWeihrauch_apply_mk,
      ExtWeihrauchDegree.mk_eq_mk_iff, extWeihrauchEquiv_iff,
      ← rzInstanceLe_iff_extWeihrauchLe, ← rzInstanceLe_iff_extWeihrauchLe] at htop
    exact htop
  · rw [ExtWeihrauchDegree.isNotNotDense_mk, ← toExtWeihrauch_ctAsmPred,
      AsmPred.isNotNotDense_toExtWeihrauch_iff KleeneSecond.effectiveSubPCA]
    exact not_isNotNotDense_ctAsmPred_kleeneSecond

end NonNotNotDense

/-! ### Section 4.2: Monotone and anti-monotone embeddings of truth values -/

section TruthValueEmbeddings

variable {A : Type u}

/-- Monotone truth-value predicate `T_θ` as an ordinary Weihrauch predicate with support `θ` and
total fiber `Set.univ`. -/
@[expose] def monoTruthOrd (θ : Set A) : OrdWeihrauchPred A :=
  ⟨{ p : A × A | p.1 ∈ θ }⟩

/-- Monotone truth-value predicate `T_θ : A → 𝒫(𝒫(A))`, mapping `r ∈ θ` to `{Set.univ}` and `r ∉ θ`
to `∅`. -/
@[expose] def monoTruthExt (θ : Set A) : ExtWeihrauchPred A :=
  ⟨fun r ↦ { ζ : Set A | r ∈ θ ∧ ζ = Set.univ }⟩

/-- For `r ∈ θ`, `monoTruthExt θ r = {Set.univ}`. -/
theorem monoTruthExt_apply_of_mem {θ : Set A} {r : A} (hr : r ∈ θ) :
    monoTruthExt θ r = {Set.univ} :=
  Set.ext fun _ ↦ ⟨fun h ↦ Set.mem_singleton_iff.mpr h.2, fun h ↦ ⟨hr, Set.mem_singleton_iff.mp h⟩⟩

/-- For `r ∉ θ`, `monoTruthExt θ r = ∅`. -/
theorem monoTruthExt_apply_of_notMem {θ : Set A} {r : A} (hr : r ∉ θ) :
    monoTruthExt θ r = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ hr h.1

/-- Anti-monotone truth-value predicate `θ^⋆ : A → 𝒫(𝒫(A))`, mapping every `r : A` to `{θ}`. -/
@[expose] def antiTruthExt (θ : Set A) : ExtWeihrauchPred A :=
  ⟨fun _ ↦ {θ}⟩

/-- For every `θ : Set A`, `antiTruthExt θ` is modest. -/
theorem isModest_antiTruthExt (θ : Set A) : (antiTruthExt θ).IsModest :=
  fun _ _ h₁ _ h₂ ↦ (Set.mem_singleton_iff.mp h₁).trans (Set.mem_singleton_iff.mp h₂).symm

/-- `antiTruthExt θ` is `¬¬`-dense if and only if `θ` is nonempty. -/
@[grind =] theorem isNotNotDense_antiTruthExt_iff [Nonempty A] {θ : Set A} :
    (antiTruthExt θ).IsNotNotDense ↔ θ.Nonempty := by
  rw [ExtWeihrauchPred.isNotNotDense_iff]
  exact ⟨fun h ↦ h (Classical.arbitrary A) θ rfl,
    fun h _ _ hξ ↦ Set.mem_singleton_iff.mp hξ ▸ h⟩

end TruthValueEmbeddings

section TruthValueEmbeddingTheorems

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}

/-- Subterminal assembly `‖θ‖ = { r : A // r ∈ θ }` of `1` classified by `θ : Set A`. -/
@[expose] def monoTruthAsm (θ : Set A) : Assembly.{u, u} A where
  carrier := { r : A // r ∈ θ }
  Realizes s x := s = x.1
  exists_realizer x := ⟨x.1, rfl⟩

/-- Assembly predicate `(‖θ‖, ⊤)` realizing the monotone embedding of Section 2.6 in
`Asm(A, A')`. -/
@[expose] def monoTruthAsmPred (θ : Set A) : AsmPred.{u, u} A :=
  ⟨monoTruthAsm θ, RzPred.top _⟩

/-- Converting `monoTruthOrd θ` to an extended Weihrauch predicate yields `monoTruthExt θ`. -/
@[simp] theorem toExtWeihrauch_monoTruthOrd (θ : Set A) :
    (monoTruthOrd θ).toExtWeihrauch = monoTruthExt θ := by
  ext r ζ
  exact ⟨fun ⟨⟨_, hr⟩, hζ⟩ ↦ ⟨hr, hζ.trans (Set.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ hr⟩)⟩,
    fun ⟨hr, hζ⟩ ↦ ⟨⟨kComb, hr⟩, hζ.trans (Set.ext fun _ ↦ ⟨fun _ ↦ hr, fun _ ↦ trivial⟩)⟩⟩

/-- Converting the subterminal assembly predicate `monoTruthAsmPred θ` to an extended Weihrauch
predicate yields `monoTruthExt θ`. -/
@[simp] theorem toExtWeihrauch_monoTruthAsmPred (θ : Set A) :
    (monoTruthAsmPred θ).toExtWeihrauch = monoTruthExt θ := by
  ext r ζ
  simp only [AsmPred.mem_toExtWeihrauch_iff, monoTruthAsmPred, monoTruthAsm, RzPred.top_apply,
    monoTruthExt, ExtWeihrauchPred.mk_apply]
  exact ⟨fun ⟨⟨_, hx⟩, heq, hζ⟩ ↦ ⟨heq ▸ hx, hζ⟩, fun ⟨hr, hζ⟩ ↦ ⟨⟨r, hr⟩, rfl, hζ⟩⟩

/-- `T_θ ≤_W T_ξ` holds relative to `A'` iff there exists `ℓ ∈ A'` realizing `θ → ξ`
(`rzTruthEntails A' θ ξ`). -/
theorem extWeihrauchLe_monoTruthExt_iff {θ ξ : Set A} :
    ExtWeihrauchLe A' (monoTruthExt θ) (monoTruthExt ξ) ↔ rzTruthEntails A' θ ξ := by
  rw [rzTruthEntails_iff]
  have hsup : ∀ ζ : Set A, (monoTruthExt ζ).support = ζ := fun ζ ↦
    Set.ext fun r ↦ ⟨fun ⟨_, hr, _⟩ ↦ hr, fun hr ↦ ⟨Set.univ, hr, rfl⟩⟩
  constructor
  · rintro ⟨ℓ₁, hℓ₁, _, _, hred⟩
    refine ⟨ℓ₁, hℓ₁, fun r hr ↦ ?_⟩
    obtain ⟨t, ht, htξ, _⟩ := hred r (by rwa [hsup])
    exact ⟨t, ht, by rwa [hsup] at htξ⟩
  · rintro ⟨ℓ, hℓ, himp⟩
    refine ⟨ℓ, hℓ, falseComb, falseComb_mem A', fun r hr ↦ ?_⟩
    rw [hsup] at hr
    obtain ⟨t, ht, htξ⟩ := himp r hr
    refine ⟨t, ht, by rwa [hsup], fun ζ hζ ↦ ?_⟩
    obtain ⟨_, rfl⟩ := hζ
    exact ⟨Set.univ, ⟨htξ, rfl⟩, fun s _ ↦ ⟨s, by simp, trivial⟩⟩

/-- Ordinary Weihrauch reducibility `monoTruthOrd θ ≤_w monoTruthOrd ξ` holds iff
`rzTruthEntails A' θ ξ`. -/
theorem ordWeihrauchLe_monoTruthOrd_iff {θ ξ : Set A} :
    OrdWeihrauchLe A' (monoTruthOrd θ) (monoTruthOrd ξ) ↔ rzTruthEntails A' θ ξ := by
  rw [ordWeihrauchLe_iff_extWeihrauchLe, toExtWeihrauch_monoTruthOrd, toExtWeihrauch_monoTruthOrd,
    extWeihrauchLe_monoTruthExt_iff]

/-- Assembly predicate `(1, _ ↦ θ)` realizing the anti-monotone embedding of Section 2.6. -/
@[expose] def antiTruthAsmPred (θ : Set A) : AsmPred.{u, 0} A :=
  ⟨Assembly.unitAsm A, ⟨fun _ ↦ θ⟩⟩

/-- Converting `antiTruthAsmPred θ` to an extended Weihrauch predicate yields `antiTruthExt θ`. -/
@[simp] theorem toExtWeihrauch_antiTruthAsmPred (θ : Set A) :
    (antiTruthAsmPred θ).toExtWeihrauch = antiTruthExt θ := by
  ext r ζ
  exact ⟨fun ⟨_, _, h⟩ ↦ by simpa [antiTruthExt, antiTruthAsmPred] using h,
    fun h ↦ ⟨(PUnit.unit : PUnit.{1}), Assembly.realizes_unitAsm.{u, 0} r PUnit.unit,
      by simpa [antiTruthExt, antiTruthAsmPred] using h⟩⟩

/-- `θ^⋆ ≤_W ξ^⋆` holds relative to `A'` iff `rzTruthEntails A' ξ θ` (order-reversing / Medvedev
dual embedding). -/
theorem extWeihrauchLe_antiTruthExt_iff {θ ξ : Set A} :
    ExtWeihrauchLe A' (antiTruthExt θ) (antiTruthExt ξ) ↔ rzTruthEntails A' ξ θ := by
  rw [rzTruthEntails_iff]
  constructor
  · rintro ⟨_, _, ℓ₂, hℓ₂, hred⟩
    obtain ⟨_, _, _, hback⟩ := hred kComb ⟨θ, rfl⟩
    obtain ⟨ζ, hζ, hs⟩ := hback θ rfl
    rw [antiTruthExt, ExtWeihrauchPred.mk_apply, Set.mem_singleton_iff] at hζ; subst hζ
    obtain ⟨q, hq⟩ := Part.dom_iff_mem.mp (dom_papp_etaExpand₂ ℓ₂ kComb)
    exact ⟨q, A'.papp_mem (etaExpand₂_mem hℓ₂) A'.kComb_mem hq, fun s hsξ ↦
      let ⟨w, hw, hwθ⟩ := hs s hsξ; ⟨w, mem_papp_of_etaExpand₂ hq hw, hwθ⟩⟩
  · rintro ⟨r₀, hr₀, himp⟩
    refine ⟨iComb, iComb_mem A', ignoreFirst r₀, ignoreFirst_mem hr₀, fun r _ ↦ ?_⟩
    refine ⟨r, by simp, ⟨ξ, rfl⟩, fun ζ hζ ↦ ?_⟩
    rw [antiTruthExt, ExtWeihrauchPred.mk_apply, Set.mem_singleton_iff] at hζ; subst hζ
    exact ⟨ξ, rfl, fun s hsξ ↦
      let ⟨w, hw, hwθ⟩ := himp s hsξ; ⟨w, mem_papp₂_ignoreFirst hw, hwθ⟩⟩

/-- Anti-monotone semilattice property: `antiTruthExt` sends realizability disjunction on `1` to the
infimum `⊓` in `ExtWeihrauchDegree A'`, and sends `∅` to `⊤`. -/
theorem antiTruthExt_orPred_degree (θ ξ : Set A) :
    ExtWeihrauchDegree.mk (A' := A') (antiTruthExt (∅ : Set A)) = ⊤ ∧
      ExtWeihrauchDegree.mk (A' := A')
        (antiTruthExt (((RzPred.mk (S := Assembly.unitAsm.{u, 0} A) fun _ ↦ θ).orPred
          ⟨fun _ ↦ ξ⟩) PUnit.unit)) =
        ExtWeihrauchDegree.mk (antiTruthExt θ) ⊓ ExtWeihrauchDegree.mk (antiTruthExt ξ) := by
  let e := asmInstanceDegreeOrderIsoExtWeihrauch.{u, u} A'
  constructor
  · have hetop : e (AsmInstanceDegree.mk (AsmPred.itop.{u, u} (A := A))) = ⊤ := e.map_top
    rw [← hetop, asmInstanceDegreeOrderIsoExtWeihrauch_apply_mk, ExtWeihrauchDegree.mk_eq_mk_iff,
      ← toExtWeihrauch_antiTruthAsmPred, extWeihrauchEquiv_iff,
      ← rzInstanceLe_iff_extWeihrauchLe, ← rzInstanceLe_iff_extWeihrauchLe]
    exact ⟨AsmPred.le_itop A' _, AsmPred.itop_le_iff_exists_empty.mpr
      ⟨(PUnit.unit : PUnit.{1}), ⟨kComb, A'.kComb_mem,
        Assembly.realizes_unitAsm.{u, 0} kComb PUnit.unit⟩, rfl⟩⟩
  · apply le_antisymm
    · refine le_inf ?_ ?_
      · exact ExtWeihrauchDegree.mk_le_mk_iff.mpr (extWeihrauchLe_antiTruthExt_iff.mpr
          (rzTruthEntails_iff.mpr
            ⟨abst₁ (.app (.app (.const pairComb) (.const (numeral 0))) (.var 0)),
              abst₁_mem ⟨⟨pairComb_mem A', numeral_mem A' 0⟩, trivial⟩,
              fun s hs ↦ ⟨pair (numeral 0) s, mem_papp_abst₁ (ev_pair (sm _) (sm s)),
                RzPred.pair_zero_mem_orPred _ hs⟩⟩))
      · exact ExtWeihrauchDegree.mk_le_mk_iff.mpr (extWeihrauchLe_antiTruthExt_iff.mpr
          (rzTruthEntails_iff.mpr
            ⟨abst₁ (.app (.app (.const pairComb) (.const (numeral 1))) (.var 0)),
              abst₁_mem ⟨⟨pairComb_mem A', numeral_mem A' 1⟩, trivial⟩,
              fun s hs ↦ ⟨pair (numeral 1) s, mem_papp_abst₁ (ev_pair (sm _) (sm s)),
                RzPred.pair_one_mem_orPred _ hs⟩⟩))
    · have hle : RzInstanceLe A' ((antiTruthAsmPred θ).iinf (antiTruthAsmPred ξ))
          (antiTruthAsmPred (((RzPred.mk (S := Assembly.unitAsm.{u, 0} A) fun _ ↦ θ).orPred
            ⟨fun _ ↦ ξ⟩) PUnit.unit)) := by
        refine ⟨iComb, iComb_mem A', falseComb, falseComb_mem A', fun xy s _ ↦
          ⟨(PUnit.unit : PUnit.{1}),
            ⟨s, by simp, Assembly.realizes_unitAsm.{u, 0} s PUnit.unit⟩,
            fun p hp ↦ ⟨p, by simp, ?_⟩⟩⟩
        change p ∈ (((antiTruthAsmPred θ).pred.reindex Prod.fst).orPred
          ((antiTruthAsmPred ξ).pred.reindex Prod.snd)) xy
        rw [RzPred.mem_orPred_iff]
        rcases RzPred.mem_orPred_iff.mp hp with ⟨h0, u, hu, huθ⟩ | ⟨h1, v, hv, hvξ⟩
        · exact Or.inl ⟨h0, u, hu, (RzPred.reindex_apply (S :=
            (antiTruthAsmPred θ).asm.prodAsm (antiTruthAsmPred ξ).asm) Prod.fst
            (antiTruthAsmPred θ).pred xy).symm ▸ huθ⟩
        · exact Or.inr ⟨h1, v, hv, (RzPred.reindex_apply (S :=
            (antiTruthAsmPred θ).asm.prodAsm (antiTruthAsmPred ξ).asm) Prod.snd
            (antiTruthAsmPred ξ).pred xy).symm ▸ hvξ⟩
      have hext : ExtWeihrauchLe A'
          ((antiTruthAsmPred θ).iinf (antiTruthAsmPred ξ)).toExtWeihrauch
          (antiTruthExt (((RzPred.mk (S := Assembly.unitAsm.{u, 0} A) fun _ ↦ θ).orPred
            ⟨fun _ ↦ ξ⟩) PUnit.unit)) := by
        rw [← toExtWeihrauch_antiTruthAsmPred]; exact AsmPred.toExtWeihrauch_mono hle
      let Pθ : AsmPred.{u, u} A := ⟨Assembly.unitAsm.{u, u} A, ⟨fun _ ↦ θ⟩⟩
      let Pξ : AsmPred.{u, u} A := ⟨Assembly.unitAsm.{u, u} A, ⟨fun _ ↦ ξ⟩⟩
      have hPθ : Pθ.toExtWeihrauch = antiTruthExt θ := by
        ext r ζ
        exact ⟨fun ⟨_, _, h⟩ ↦ by simpa [Pθ, antiTruthExt] using h,
          fun h ↦ ⟨(PUnit.unit : PUnit.{u + 1}), Assembly.realizes_unitAsm.{u, u} r PUnit.unit,
            by simpa [Pθ, antiTruthExt] using h⟩⟩
      have hPξ : Pξ.toExtWeihrauch = antiTruthExt ξ := by
        ext r ζ
        exact ⟨fun ⟨_, _, h⟩ ↦ by simpa [Pξ, antiTruthExt] using h,
          fun h ↦ ⟨(PUnit.unit : PUnit.{u + 1}), Assembly.realizes_unitAsm.{u, u} r PUnit.unit,
            by simpa [Pξ, antiTruthExt] using h⟩⟩
      have hinf : ExtWeihrauchDegree.mk (A' := A') (antiTruthExt θ) ⊓
          ExtWeihrauchDegree.mk (antiTruthExt ξ) =
          ExtWeihrauchDegree.mk (Pθ.iinf Pξ).toExtWeihrauch := by
        rw [← hPθ, ← hPξ, ← asmInstanceDegreeOrderIsoExtWeihrauch_apply_mk (A' := A') Pθ,
          ← asmInstanceDegreeOrderIsoExtWeihrauch_apply_mk (A' := A') Pξ, ← e.map_inf,
          ← AsmInstanceDegree.mk_iinf, asmInstanceDegreeOrderIsoExtWeihrauch_apply_mk]
      have hiinf_le : RzInstanceLe A' (Pθ.iinf Pξ)
          ((antiTruthAsmPred θ).iinf (antiTruthAsmPred ξ)) := by
        refine AsmPred.le_iinf ((AsmPred.iinf_le_left A' Pθ Pξ).trans ?_)
          ((AsmPred.iinf_le_right A' Pθ Pξ).trans ?_)
        · exact ⟨iComb, iComb_mem A', falseComb, falseComb_mem A', fun _ s _ ↦
            ⟨(PUnit.unit : PUnit.{1}),
              ⟨s, by simp, Assembly.realizes_unitAsm.{u, 0} s PUnit.unit⟩,
              fun p hp ↦ ⟨p, by simp, hp⟩⟩⟩
        · exact ⟨iComb, iComb_mem A', falseComb, falseComb_mem A', fun _ s _ ↦
            ⟨(PUnit.unit : PUnit.{1}),
              ⟨s, by simp, Assembly.realizes_unitAsm.{u, 0} s PUnit.unit⟩,
              fun p hp ↦ ⟨p, by simp, hp⟩⟩⟩
      rw [hinf]
      exact ExtWeihrauchDegree.mk_le_mk_iff.mpr ((AsmPred.toExtWeihrauch_mono hiinf_le).trans hext)

/-- `antiTruthExt θ` (`θ^⋆`) belongs to the image of ordinary Weihrauch degrees in
`ExtWeihrauchDegree A'` iff `θ` is nonempty (`θ = ∅` is the sole exception). -/
theorem antiTruthExt_mem_range_ordEmbedding_iff {θ : Set A} :
    ExtWeihrauchDegree.mk (A' := A') (antiTruthExt θ) ∈
      Set.range (OrdWeihrauchDegree.toExtWeihrauchOrderEmbedding A') ↔ θ.Nonempty := by
  constructor
  · intro hmem
    obtain ⟨f, heq, hfd, _⟩ := ExtWeihrauchDegree.mem_range_ordEmbedding_iff.mp hmem
    have hd : (ExtWeihrauchDegree.mk (A' := A') (antiTruthExt θ)).IsNotNotDense := heq ▸ hfd
    exact isNotNotDense_antiTruthExt_iff.mp (ExtWeihrauchDegree.isNotNotDense_mk.mp hd)
  · intro hne
    exact ExtWeihrauchDegree.mem_range_ordEmbedding_iff.mpr
      ⟨antiTruthExt θ, rfl, isNotNotDense_antiTruthExt_iff.mpr hne, isModest_antiTruthExt θ⟩

end TruthValueEmbeddingTheorems

/-! ### Section 4.3: Uniformity between `N` and `∇ℕ`, and `LPO <_W WLEM` -/

/-- Logical Weak Excluded Middle predicate `(∇(𝒫(A)), p ↦ ¬p ∨ ¬¬p)` representing
`∀ p : Ω, ¬p ∨ ¬¬p`. -/
@[expose] def rzWlemAsmPred (A : Type u) [PartialCombinatoryAlgebra A] : AsmPred.{u, u} A :=
  ⟨Assembly.nabla A (Set A),
    (RzPred.notPred (S := Assembly.nabla A (Set A)) ⟨id⟩).orPred
      (RzPred.notNotPred (S := Assembly.nabla A (Set A)) ⟨id⟩)⟩

/-- Extended Weihrauch predicate `WLEM(α) = {{0̄}, {1̄}}` over `A`. -/
@[expose] def wlemExt (A : Type u) [PartialCombinatoryAlgebra A] : ExtWeihrauchPred A :=
  ⟨fun _ ↦ {{numeral 0}, {numeral 1}}⟩

/-- Limited Principle of Omniscience `LPO : Baire → 𝒫(𝒫(Baire))` on `KleeneSecond`, mapping `α` to
`{{0̄}}` if `∀ n, α n = 0` and to `{{1̄}}` if `∃ n, α n ≠ 0`. -/
@[expose] def lpoExt : ExtWeihrauchPred KleeneSecond :=
  ⟨fun α ↦ { ζ : Set KleeneSecond |
    ((∀ n : ℕ, α n = 0) ∧ ζ = {numeral 0}) ∨
    ((∃ n : ℕ, α n ≠ 0) ∧ ζ = {numeral 1}) }⟩

/-- Constant predicate `m ↦ {ofSeq diagSeq}` on `ℕ` in `KleeneSecond`. -/
noncomputable def diagConstPred : ℕ → Set KleeneSecond :=
  fun _ ↦ {KleeneSecond.ofSeq KleeneSecond.diagSeq}

section UniformityAndOmniscience

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}

/-- Realizability predicate `(φ, N)` on the modest natural-number assembly `Assembly.natAsm A`. -/
@[expose] def natModestPred (φ : ℕ → Set A) : AsmPred.{u, 0} A :=
  ⟨Assembly.natAsm A, ⟨φ⟩⟩

/-- Realizability predicate `(φ, ∇ℕ)` on the codiscrete assembly `Assembly.nabla A ℕ`. -/
@[expose] def natNablaPred (φ : ℕ → Set A) : AsmPred.{u, 0} A :=
  ⟨Assembly.nabla A ℕ, ⟨φ⟩⟩

/-- Item (1) (`(φ, N) ≤_I (ψ, N)`): over a nontrivial PCA `A`, reduction between predicates on `N`
is witnessed by `ℓ₁, ℓ₂ ∈ A'` computing a unique `n` with `ℓ₁ · m̄ = n̄` and
`ℓ₂ · m̄ ∈ rzTruthImp (ψ n) (φ m)` for every `m : ℕ`. -/
theorem rzInstanceLe_natModest_natModest_iff [Nontrivial A] {φ ψ : ℕ → Set A} :
    RzInstanceLe A' (natModestPred φ) (natModestPred ψ) ↔
      ∃ ℓ₁ ∈ A', ∃ ℓ₂ ∈ A', ∀ m : ℕ, ∃! n : ℕ,
        papp ℓ₁ (numeral m) = Part.some (numeral n) ∧
          ∃ q ∈ papp ℓ₂ (numeral m), q ∈ rzTruthImp (ψ n) (φ m) := by
  simp only [rzInstanceLe_iff, natModestPred, Assembly.natAsm_def]
  constructor
  · rintro ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hred⟩
    refine ⟨ℓ₁, hℓ₁, etaExpand₂ ℓ₂, etaExpand₂_mem hℓ₂, fun m ↦ ?_⟩
    obtain ⟨n, ⟨_, ht, rfl⟩, hback⟩ := hred m (numeral m) rfl
    obtain ⟨q, hq⟩ := Part.dom_iff_mem.mp (dom_papp_etaExpand₂ ℓ₂ (numeral m))
    refine ⟨n, ⟨Part.eq_some_iff.mpr ht, q, hq, mem_rzTruthImp_iff.mpr fun p hp ↦ ?_⟩, ?_⟩
    · obtain ⟨w, hw, hwφ⟩ := hback p hp
      exact ⟨w, mem_papp_of_etaExpand₂ hq hw, hwφ⟩
    · rintro n' ⟨hn', _⟩
      exact numeral_injective (Part.some_injective (hn'.symm.trans (Part.eq_some_iff.mpr ht)))
  · rintro ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, h⟩
    refine ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, ?_⟩
    rintro m _ rfl
    obtain ⟨n, ⟨hn, q, hq, hqimp⟩, _⟩ := h m
    exact ⟨n, ⟨numeral n, Part.eq_some_iff.mp hn, rfl⟩, fun p hp ↦
      let ⟨w, hw, hwφ⟩ := mem_rzTruthImp_iff.mp hqimp p hp
      ⟨w, mem_papp₂_iff.mpr ⟨q, hq, hw⟩, hwφ⟩⟩

/-- Item (2) (`(φ, ∇ℕ) ≤_I (ψ, N)`): over a nontrivial PCA `A`, reduction from `∇ℕ` to `N` holds
iff there exist `ℓ₂ ∈ A'` and a single uniform index `n : ℕ` such that
`ℓ₂ ∈ rzTruthImp (ψ n) (φ m)` for every `m : ℕ` (equivalently
`∃ n : ℕ, rzTruthEntails A' (ψ n) (⋂ m : ℕ, φ m)`). -/
theorem rzInstanceLe_natNabla_natModest_iff [Nontrivial A] {φ ψ : ℕ → Set A} :
    RzInstanceLe A' (natNablaPred φ) (natModestPred ψ) ↔
      ∃ ℓ₂ ∈ A', ∃ n : ℕ, ∀ m : ℕ, ℓ₂ ∈ rzTruthImp (ψ n) (φ m) := by
  simp only [rzInstanceLe_iff, natNablaPred, natModestPred, Assembly.nabla_def,
    Assembly.natAsm_def]
  constructor
  · rintro ⟨ℓ₁, _, ℓ₂, hℓ₂, hred⟩
    obtain ⟨n₀, ⟨_, ht₀, rfl⟩, _⟩ := hred 0 kComb trivial
    obtain ⟨q, hq⟩ := Part.dom_iff_mem.mp (dom_papp_etaExpand₂ ℓ₂ kComb)
    refine ⟨q, A'.papp_mem (etaExpand₂_mem hℓ₂) A'.kComb_mem hq, n₀, fun m ↦ ?_⟩
    obtain ⟨nₘ, ⟨_, htₘ, rfl⟩, hback⟩ := hred m kComb trivial
    obtain rfl : nₘ = n₀ := numeral_injective (Part.mem_unique htₘ ht₀)
    exact mem_rzTruthImp_iff.mpr fun p hp ↦
      let ⟨w, hw, hwφ⟩ := hback p hp; ⟨w, mem_papp_of_etaExpand₂ hq hw, hwφ⟩
  · rintro ⟨ℓ₂, hℓ₂, n, hn⟩
    refine ⟨kApp (numeral n), A'.kApp_mem (numeral_mem A' n),
      ignoreFirst ℓ₂, ignoreFirst_mem hℓ₂, fun m _ _ ↦
        ⟨n, ⟨numeral n, by simp, rfl⟩, fun p hp ↦
          let ⟨w, hw, hwφ⟩ := mem_rzTruthImp_iff.mp (hn m) p hp
          ⟨w, mem_papp₂_ignoreFirst hw, hwφ⟩⟩⟩

/-- General sufficiency for `examples.tex:96`: if `(ψ, N) ≡_I itop` or `(φ, ∇ℕ) ≡_I trueUnit`, then
`(φ, ∇ℕ) ≤_I (ψ, N)` holds for every `(A, A')`. -/
theorem rzInstanceLe_natNabla_natModest_of_equiv_itop_or_trueUnit {φ ψ : ℕ → Set A}
    (h : RzInstanceEquiv A' (natModestPred ψ) (AsmPred.itop.{u, 0} (A := A)) ∨
      RzInstanceEquiv A' (natNablaPred φ) (AsmPred.trueUnit.{u, 0} (A := A))) :
    RzInstanceLe A' (natNablaPred φ) (natModestPred ψ) := by
  rcases h with hitop | htrue
  · exact (AsmPred.le_itop A' (natNablaPred φ)).trans hitop.2
  · have htrue_le : RzInstanceLe A' (AsmPred.trueUnit.{u, 0} (A := A)) (natModestPred ψ) :=
      ⟨kApp (numeral 0), A'.kApp_mem (numeral_mem A' 0), falseComb, falseComb_mem A',
        fun x _ _ ↦ ⟨(0 : ℕ), ⟨numeral 0, by simp, Assembly.realizes_natAsm_iff.mpr rfl⟩,
          fun p _ ↦ ⟨p, by simp, mem_trueUnit_pred x p⟩⟩⟩
    exact htrue.1.trans htrue_le

/-- Repaired characterization for `examples.tex:96` when `A' = ⊤`: over a nontrivial PCA `A`,
`(φ, ∇ℕ) ≤_I (ψ, N)` relative to `⊤` holds iff `(ψ, N) ≡_I itop` or `(φ, ∇ℕ) ≡_I trueUnit`. -/
theorem rzInstanceLe_natNabla_natModest_top_iff [Nontrivial A] {φ ψ : ℕ → Set A} :
    RzInstanceLe ⊤ (natNablaPred φ) (natModestPred ψ) ↔
      RzInstanceEquiv ⊤ (natModestPred ψ) (AsmPred.itop.{u, 0} (A := A)) ∨
        RzInstanceEquiv ⊤ (natNablaPred φ) (AsmPred.trueUnit.{u, 0} (A := A)) := by
  refine ⟨fun h ↦ ?_, rzInstanceLe_natNabla_natModest_of_equiv_itop_or_trueUnit⟩
  obtain ⟨ℓ₂, _, n, hn⟩ := rzInstanceLe_natNabla_natModest_iff.mp h
  by_cases hne : (ψ n).Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    obtain ⟨w₀, hw₀, _⟩ := mem_rzTruthImp_iff.mp (hn 0) p₀ hp₀
    have hall : ∀ m : ℕ, w₀ ∈ φ m := fun m ↦ by
      obtain ⟨wₘ, hwₘ, hwφ⟩ := mem_rzTruthImp_iff.mp (hn m) p₀ hp₀
      exact Part.mem_unique hw₀ hwₘ ▸ hwφ
    refine Or.inr ⟨AsmPred.le_trueUnit_iff.mpr ⟨kApp w₀, trivial,
        RzPred.mem_forallUnary_iff.mpr fun _ m _ ↦ ⟨w₀, by simp, hall m⟩⟩,
      ⟨kApp kComb, trivial, falseComb, trivial,
        fun x _ _ ↦ ⟨(0 : ℕ), ⟨kComb, by simp, Assembly.realizes_nabla kComb (0 : ℕ)⟩,
          fun p _ ↦ ⟨p, by simp, mem_trueUnit_pred x p⟩⟩⟩⟩
  · exact Or.inl ⟨AsmPred.le_itop ⊤ _, AsmPred.itop_le_iff_exists_empty.mpr
      ⟨(n : ℕ), ⟨numeral n, trivial, Assembly.realizes_natAsm_iff.mpr rfl⟩,
        Set.not_nonempty_iff_eq_empty.mp hne⟩⟩

/-- Counterexample to necessity in `examples.tex:96` over Kleene–Vesley realizability
`(KleeneSecond, effectiveSubPCA)`: `(diagConstPred, ∇ℕ) ≤_I (diagConstPred, N)` holds, whereas
neither `(diagConstPred, N) ≡_I itop` nor `(diagConstPred, ∇ℕ) ≡_I trueUnit` holds. -/
theorem diagConstPred_counterexample :
    RzInstanceLe KleeneSecond.effectiveSubPCA
        (natNablaPred diagConstPred) (natModestPred diagConstPred) ∧
      ¬ RzInstanceEquiv KleeneSecond.effectiveSubPCA
          (natModestPred diagConstPred) (AsmPred.itop.{0, 0} (A := KleeneSecond)) ∧
      ¬ RzInstanceEquiv KleeneSecond.effectiveSubPCA
          (natNablaPred diagConstPred) (AsmPred.trueUnit.{0, 0} (A := KleeneSecond)) := by
  refine ⟨rzInstanceLe_natNabla_natModest_iff.mpr
    ⟨iComb, iComb_mem _, 0, fun _ ↦ iComb_mem_rzTruthImp _⟩, ?_, ?_⟩
  · rintro ⟨_, hitop⟩
    obtain ⟨n, _, hempty⟩ := AsmPred.itop_le_iff_exists_empty.mp hitop
    exact Set.singleton_ne_empty (KleeneSecond.ofSeq KleeneSecond.diagSeq) hempty
  · rintro ⟨hle, _⟩
    obtain ⟨r, hr, hrall⟩ := AsmPred.le_trueUnit_iff.mp hle
    obtain ⟨w, hw, hwmem⟩ := RzPred.mem_forallUnary_iff.mp hrall kComb (0 : ℕ)
      (Assembly.realizes_nabla kComb (0 : ℕ))
    have hweq : w = KleeneSecond.ofSeq KleeneSecond.diagSeq := Set.mem_singleton_iff.mp hwmem
    subst hweq
    have heff : KleeneSecond.ofSeq KleeneSecond.diagSeq ∈ KleeneSecond.effectiveSubPCA :=
      KleeneSecond.effectiveSubPCA.papp_mem hr KleeneSecond.effectiveSubPCA.kComb_mem hw
    exact KleeneSecond.not_computable_diagSeq (KleeneSecond.mem_effectiveSubPCA_iff.mp heff)

/-- Item (3) (`(φ, N) ≤_I (ψ, ∇ℕ)`): non-uniform reduction from `N` to `∇ℕ` holds iff there exist
an arbitrary (not necessarily realized) map `f : ℕ → ℕ` and `ℓ₂ ∈ A'` such that for every `m : ℕ`,
`∃ q ∈ papp ℓ₂ (numeral m), q ∈ rzTruthImp (ψ (f m)) (φ m)`. -/
theorem rzInstanceLe_natModest_natNabla_iff {φ ψ : ℕ → Set A} :
    RzInstanceLe A' (natModestPred φ) (natNablaPred ψ) ↔
      ∃ (f : ℕ → ℕ), ∃ ℓ₂ ∈ A', ∀ m : ℕ,
        ∃ q ∈ papp ℓ₂ (numeral m), q ∈ rzTruthImp (ψ (f m)) (φ m) := by
  simp only [rzInstanceLe_iff, natModestPred, natNablaPred, Assembly.natAsm_def,
    Assembly.nabla_def]
  constructor
  · rintro ⟨_, _, ℓ₂, hℓ₂, hred⟩
    choose f hf using fun m : ℕ ↦ hred m (numeral m) rfl
    refine ⟨f, etaExpand₂ ℓ₂, etaExpand₂_mem hℓ₂, fun m ↦ ?_⟩
    obtain ⟨q, hq⟩ := Part.dom_iff_mem.mp (dom_papp_etaExpand₂ ℓ₂ (numeral m))
    exact ⟨q, hq, mem_rzTruthImp_iff.mpr fun p hp ↦
      let ⟨w, hw, hwφ⟩ := (hf m).2 p hp; ⟨w, mem_papp_of_etaExpand₂ hq hw, hwφ⟩⟩
  · rintro ⟨f, ℓ₂, hℓ₂, h⟩
    refine ⟨iComb, iComb_mem A', ℓ₂, hℓ₂, ?_⟩
    rintro m _ rfl
    obtain ⟨q, hq, hqimp⟩ := h m
    exact ⟨f m, ⟨numeral m, by simp, trivial⟩, fun p hp ↦
      let ⟨w, hw, hwφ⟩ := mem_rzTruthImp_iff.mp hqimp p hp
      ⟨w, mem_papp₂_iff.mpr ⟨q, hq, hw⟩, hwφ⟩⟩

/-- Item (4) (`(φ, ∇ℕ) ≤_I (ψ, ∇ℕ)`): reduction between codiscrete predicates holds iff there exist
`f : ℕ → ℕ` and a single `ℓ₂ ∈ A'` satisfying `ℓ₂ ∈ rzTruthImp (ψ (f m)) (φ m)` for all `m : ℕ`. -/
theorem rzInstanceLe_natNabla_natNabla_iff {φ ψ : ℕ → Set A} :
    RzInstanceLe A' (natNablaPred φ) (natNablaPred ψ) ↔
      ∃ (f : ℕ → ℕ), ∃ ℓ₂ ∈ A', ∀ m : ℕ, ℓ₂ ∈ rzTruthImp (ψ (f m)) (φ m) := by
  simp only [rzInstanceLe_iff, natNablaPred, Assembly.nabla_def]
  constructor
  · rintro ⟨_, _, ℓ₂, hℓ₂, hred⟩
    choose f hf using fun m : ℕ ↦ hred m kComb trivial
    obtain ⟨q, hq⟩ := Part.dom_iff_mem.mp (dom_papp_etaExpand₂ ℓ₂ kComb)
    exact ⟨f, q, A'.papp_mem (etaExpand₂_mem hℓ₂) A'.kComb_mem hq, fun m ↦
      mem_rzTruthImp_iff.mpr fun p hp ↦
        let ⟨w, hw, hwφ⟩ := (hf m).2 p hp; ⟨w, mem_papp_of_etaExpand₂ hq hw, hwφ⟩⟩
  · rintro ⟨f, ℓ₂, hℓ₂, h⟩
    refine ⟨iComb, iComb_mem A', ignoreFirst ℓ₂, ignoreFirst_mem hℓ₂, fun m s _ ↦
      ⟨f m, ⟨s, by simp, trivial⟩, fun p hp ↦
        let ⟨w, hw, hwφ⟩ := mem_rzTruthImp_iff.mp (h m) p hp
        ⟨w, mem_papp₂_ignoreFirst hw, hwφ⟩⟩⟩

@[simp] private lemma mem_wlemExt_iff {r : A} {ζ : Set A} :
    ζ ∈ wlemExt A r ↔ ζ = {numeral 0} ∨ ζ = {numeral 1} := by
  simp [wlemExt]

/-- For every nontrivial PCA `(A, A')`, the logical Weak Excluded Middle predicate `rzWlemAsmPred A`
is extended-Weihrauch-equivalent to `wlemExt A`. -/
theorem rzWlemAsmPred_toExtWeihrauch_equiv [Nontrivial A] (A' : ElementarySubPCA A) :
    ExtWeihrauchEquiv A' (rzWlemAsmPred A).toExtWeihrauch (wlemExt A) := by
  constructor
  · refine ⟨iComb, iComb_mem A',
      abst₂ (.app (.app (.const pairComb) (.var 1)) (.const kComb)),
      abst₂_mem ⟨⟨pairComb_mem A', trivial⟩, A'.kComb_mem⟩, fun r _ ↦ ?_⟩
    refine ⟨r, by simp, ⟨{numeral 0}, by simp⟩, ?_⟩
    rintro _ ⟨θ, _, rfl⟩
    by_cases hθ : θ.Nonempty
    · refine ⟨{numeral 1}, by simp, fun b hb ↦ ?_⟩
      rw [Set.mem_singleton_iff] at hb; subst hb
      exact ⟨pair (numeral 1) kComb, mem_papp₂_abst₂ (ev_pair (sm _) (sm _)),
        RzPred.pair_one_mem_orPred _ (RzPred.mem_notNotPred_iff.mpr hθ)⟩
    · refine ⟨{numeral 0}, by simp, fun b hb ↦ ?_⟩
      rw [Set.mem_singleton_iff] at hb; subst hb
      exact ⟨pair (numeral 0) kComb, mem_papp₂_abst₂ (ev_pair (sm _) (sm _)),
        RzPred.pair_zero_mem_orPred _
          (RzPred.mem_notPred_iff.mpr (Set.not_nonempty_iff_eq_empty.mp hθ))⟩
  · refine ⟨iComb, iComb_mem A', ignoreFirst fstComb, ignoreFirst_mem (fstComb_mem A'),
      fun r _ ↦ ?_⟩
    let e0 : Set A := ∅
    let e1 : Set A := Set.univ
    refine ⟨r, by simp, ⟨(rzWlemAsmPred A) e0, e0, Assembly.realizes_nabla r e0, rfl⟩,
      fun ζ hζ ↦ ?_⟩
    rcases mem_wlemExt_iff.mp hζ with rfl | rfl
    · refine ⟨(rzWlemAsmPred A) e0, ⟨e0, Assembly.realizes_nabla r e0, rfl⟩, fun s hs ↦ ?_⟩
      rcases RzPred.mem_orPred_iff.mp hs with ⟨h0, _⟩ | ⟨_, _, _, hv⟩
      · exact ⟨numeral 0, mem_papp₂_ignoreFirst (Part.eq_some_iff.mp h0), rfl⟩
      · exact False.elim ((RzPred.mem_notNotPred_iff.mp hv).ne_empty rfl)
    · refine ⟨(rzWlemAsmPred A) e1, ⟨e1, Assembly.realizes_nabla r e1, rfl⟩, fun s hs ↦ ?_⟩
      rcases RzPred.mem_orPred_iff.mp hs with ⟨_, _, _, hu⟩ | ⟨h1, _⟩
      · exact False.elim (Set.univ_nonempty.ne_empty (RzPred.mem_notPred_iff.mp hu))
      · exact ⟨numeral 1, mem_papp₂_ignoreFirst (Part.eq_some_iff.mp h1), rfl⟩

/-- `wlemExt A` is `¬¬`-dense, and when `A` is nontrivial it is not modest. -/
theorem isNotNotDense_and_not_isModest_wlemExt [Nontrivial A] :
    (wlemExt A).IsNotNotDense ∧ ¬ (wlemExt A).IsModest := by
  refine ⟨fun _ _ h ↦ ?_, fun hmod ↦ ?_⟩
  · rcases mem_wlemExt_iff.mp h with rfl | rfl <;> exact Set.singleton_nonempty _
  · have heq : ({(numeral 0 : A)} : Set A) = {numeral 1} :=
      hmod kComb (by simp) (by simp)
    have h01 : (numeral 0 : A) = numeral 1 := Set.singleton_eq_singleton_iff.mp heq
    exact absurd (numeral_injective h01) (by omega)

/-- `lpoExt` is both `¬¬`-dense and modest (hence represents an ordinary Weihrauch degree). -/
theorem isNotNotDense_and_isModest_lpoExt :
    lpoExt.IsNotNotDense ∧ lpoExt.IsModest := by
  refine ⟨fun α ζ hζ ↦ ?_, fun α ζ₁ h₁ ζ₂ h₂ ↦ ?_⟩
  · rcases hζ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact Set.singleton_nonempty _
  · rcases h₁ with ⟨hz, rfl⟩ | ⟨⟨n, hn⟩, rfl⟩ <;> rcases h₂ with ⟨hz', rfl⟩ | ⟨⟨m, hm⟩, rfl⟩
    · rfl
    · exact False.elim (hm (hz m))
    · exact False.elim (hn (hz' n))
    · rfl

/-- Condition (c) (``): any `ℓ₂ ∈ effectiveSubPCA` fixing `0̄` on the zero
sequence and `1̄` on nonzero sequences witnesses `ExtWeihrauchLe effectiveSubPCA lpoExt wlemExt`. -/
theorem lpoExt_le_wlemExt_of_cond {ℓ₂ : KleeneSecond} (hℓ₂ : ℓ₂ ∈ KleeneSecond.effectiveSubPCA)
    (h0 : ∀ α : KleeneSecond, (∀ n : ℕ, α n = 0) →
      papp₂ ℓ₂ α (numeral 0) = Part.some (numeral 0))
    (h1 : ∀ α : KleeneSecond, (∃ n : ℕ, α n ≠ 0) →
      papp₂ ℓ₂ α (numeral 1) = Part.some (numeral 1)) :
    ExtWeihrauchLe KleeneSecond.effectiveSubPCA lpoExt (wlemExt KleeneSecond) := by
  refine ⟨iComb, iComb_mem _, ℓ₂, hℓ₂, fun α _ ↦ ⟨α, by simp, ⟨{numeral 0}, by simp⟩, ?_⟩⟩
  rintro θ (⟨hz, rfl⟩ | ⟨hnz, rfl⟩)
  · refine ⟨{numeral 0}, by simp, fun b hb ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hb; subst hb
    exact ⟨numeral 0, Part.eq_some_iff.mp (h0 α hz), rfl⟩
  · refine ⟨{numeral 1}, by simp, fun b hb ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hb; subst hb
    exact ⟨numeral 1, Part.eq_some_iff.mp (h1 α hnz), rfl⟩

/-- `LPO ≤_W WLEM` in Kleene–Vesley realizability, witnessed by `ℓ₂ = falseComb`
(`ℓ₂(α, b) = b`). -/
theorem lpoExt_le_wlemExt :
    ExtWeihrauchLe KleeneSecond.effectiveSubPCA lpoExt (wlemExt KleeneSecond) :=
  lpoExt_le_wlemExt_of_cond (falseComb_mem _) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

/-- `WLEM` does not reduce to `LPO` even relative to `⊤` (and hence not in Kleene–Vesley
realizability), because any witness `ℓ₂` must map `(α, b)` simultaneously to `0̄` and `1̄`. -/
theorem not_wlemExt_le_lpoExt {A' : ElementarySubPCA KleeneSecond} :
    ¬ ExtWeihrauchLe A' (wlemExt KleeneSecond) lpoExt := by
  rintro ⟨_, _, ℓ₂, _, hred⟩
  let α := KleeneSecond.constSeq 0
  obtain ⟨t, _, _, hback⟩ := hred α ⟨{numeral 0}, by simp⟩
  obtain ⟨ξ₀, hξ₀, hb₀⟩ := hback {numeral 0} (by simp)
  obtain ⟨ξ₁, hξ₁, hb₁⟩ := hback {numeral 1} (by simp)
  obtain rfl : ξ₀ = ξ₁ := isNotNotDense_and_isModest_lpoExt.2 t hξ₀ hξ₁
  obtain ⟨b, hb⟩ := isNotNotDense_and_isModest_lpoExt.1 t ξ₀ hξ₀
  obtain ⟨w₀, hw₀, hw₀_eq⟩ := hb₀ b hb
  obtain ⟨w₁, hw₁, hw₁_eq⟩ := hb₁ b hb
  rw [Set.mem_singleton_iff] at hw₀_eq hw₁_eq; subst hw₀_eq; subst hw₁_eq
  exact absurd (numeral_injective (Part.mem_unique hw₀ hw₁)) (by omega)

/-- Strict inequality `LPO <_W WLEM` in `ExtWeihrauchDegree KleeneSecond.effectiveSubPCA`. -/
theorem lpoExtDegree_lt_wlemExtDegree :
    ExtWeihrauchDegree.mk (A' := KleeneSecond.effectiveSubPCA) lpoExt <
      ExtWeihrauchDegree.mk (wlemExt KleeneSecond) :=
  lt_of_le_not_ge (ExtWeihrauchDegree.mk_le_mk_iff.mpr lpoExt_le_wlemExt)
    (ExtWeihrauchDegree.mk_le_mk_iff.not.mpr not_wlemExt_le_lpoExt)

end UniformityAndOmniscience

end Papers.arxiv_2106_01734

end
