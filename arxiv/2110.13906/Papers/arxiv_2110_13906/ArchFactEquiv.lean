module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Irving, Amarpreet Rattan,
   "$k$-Factorizations of the full cycle and generalized Mahonian statistics on $k$-forests",
   arXiv:2110.13906 (v2), https://arxiv.org/abs/2110.13906, DOI:
   https://doi.org/10.1016/j.aam.2023.102566. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13906.CycleSplit

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Bijection Between Arch Diagrams and Minimal Factorizations

This module formalizes the bijection `\mathsc{fact} : \mathcal{A}_n \to \mathcal{F}_n` and its
inverse `\mathsc{arch} : \mathcal{F}_n \to \mathcal{A}_n` between noncrossing counterclockwise-
increasing arch diagrams `ArchDiagram n` and minimal transposition factorizations
`minFactorizations n` of the canonical full cycle `fullCycle n = (0 1 ... n)`, together with the
Moszkowski correspondence `\mathcal{R}_n \leftrightarrow \mathcal{F}_n` and the enumeration
`|\mathcal{F}_n| = (n + 1) ^ (n - 1)`.

All results are proved under standard Lean axioms.

## Main declarations

* `factOfArch`, `isMinFactorization_factOfArch`: factorization map `\mathsc{fact}` sending an arch
  diagram `A` to `(l(1) r(1)) ... (l(n) r(n)) ∈ \mathcal{F}_n`.
* `archOfFact`, `archFactEquiv`, `moszkowskiEquiv`, `card_minFactorizations`: inverse arch-diagram
  construction `\mathsc{arch}`, the equivalence `ArchDiagram n ≃ {f // f ∈ minFactorizations n}`,
  Moszkowski's forest-factorization bijection, and enumeration of `minFactorizations n`.

## Source correspondence

* `kparking.tex` (`arXiv:2110.13906v2`), Section 1.2
  (`\label{sec:factorizations}`, `|\mathcal{F}_n| = (n + 1)^{n - 1}`) and Section 2.1
  (`\label{sec:arch}`, `\mathsc{fact} : \mathcal{A}_n \to \mathcal{F}_n` and
  `\mathsc{arch} : \mathcal{F}_n \to \mathcal{A}_n`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_13906

/-! ### 5. Forward Map `\mathsc{fact} : ArchDiagram n → minFactorizations n` -/

/-- Factorization `\mathsc{fact}(A)` mapping arch `i` of `A : ArchDiagram n` to the transposition
`(l(i) r(i))`. -/
def factOfArch {n : ℕ} (A : ArchDiagram n) : Fin n → Equiv.Perm (Fin (n + 1)) :=
  fun i ↦ Equiv.swap (A.leftEnd i) (A.rightEnd i)

/-- Definitional unfolding of `factOfArch`. -/
theorem factOfArch_def {n : ℕ} (A : ArchDiagram n) :
    factOfArch A = fun i ↦ Equiv.swap (A.leftEnd i) (A.rightEnd i) := by rfl

/-- Pointwise evaluation of `factOfArch`. -/
@[simp, grind =] theorem factOfArch_apply {n : ℕ} (A : ArchDiagram n) (i : Fin n) :
    factOfArch A i = Equiv.swap (A.leftEnd i) (A.rightEnd i) := by rfl

/-- Left endpoint of `factOfArch A i` equals `A.leftEnd i`. -/
@[grind =] theorem leftEnd_factOfArch {n : ℕ} (A : ArchDiagram n) (i : Fin n) :
    leftEnd (factOfArch A i) = A.leftEnd i :=
  leftEnd_swap_of_lt (A.lt i)

/-- Right endpoint of `factOfArch A i` equals `A.rightEnd i`. -/
@[grind =] theorem rightEnd_factOfArch {n : ℕ} (A : ArchDiagram n) (i : Fin n) :
    rightEnd (factOfArch A i) = A.rightEnd i :=
  rightEnd_swap_of_lt (A.lt i)

private lemma arch_early_same_side {m : ℕ} (A : ArchDiagram (m + 1)) (i : Fin m) :
    let a := A.leftEnd (Fin.last m)
    let b := A.rightEnd (Fin.last m)
    (a ≤ A.leftEnd i.castSucc ∧ A.leftEnd i.castSucc < b) ↔
      (a ≤ A.rightEnd i.castSucc ∧ A.rightEnd i.castSucc < b) := by
  let last := Fin.last m
  let e := i.castSucc
  have hel : e < last := i.castSucc_lt_last
  have hlt_e := A.lt e
  have hlt_l := A.lt last
  have hne_sym : s(A.leftEnd e, A.rightEnd e) ≠ s(A.leftEnd last, A.rightEnd last) :=
    A.edgeInj hel.ne
  constructor
  · rintro ⟨hal, hlb⟩
    rcases lt_trichotomy (A.rightEnd e) (A.rightEnd last) with hrb | hrb_eq | hbr
    · exact ⟨le_trans hal hlt_e.le, hrb⟩
    · rcases eq_or_lt_of_le hal with hal_eq | hal_lt
      · exact absurd (by rw [hal_eq, hrb_eq]) hne_sym
      · have hccw := A.ccwInc_otherEnd (v := A.rightEnd last) (Or.inr hrb_eq.symm) (Or.inr rfl) hel
        have he1 : A.otherEnd e (A.rightEnd last) = A.leftEnd e := by
          rw [← hrb_eq, A.otherEnd_rightEnd]
        have he2 : A.otherEnd last (A.rightEnd last) = A.leftEnd last := A.otherEnd_rightEnd last
        rw [he1, he2, ccwLt_iff_of_ne (hrb_eq ▸ (A.lt e).ne) (A.lt last).ne] at hccw
        rcases hccw with ⟨hbad, _⟩ | ⟨_, hbad⟩
        · exact absurd hbad (not_lt_of_gt (hrb_eq ▸ hlt_e))
        · exact absurd hbad (not_lt_of_gt hal_lt)
    · rcases eq_or_lt_of_le hal with hal_eq | hal_lt
      · have hccw := A.ccwInc_otherEnd (v := A.leftEnd last) (Or.inl hal_eq) (Or.inl rfl) hel
        have he1 : A.otherEnd e (A.leftEnd last) = A.rightEnd e := by
          rw [hal_eq, A.otherEnd_leftEnd]
        have he2 : A.otherEnd last (A.leftEnd last) = A.rightEnd last := A.otherEnd_leftEnd last
        rw [he1, he2, ccwLt_iff_of_ne (hal_eq ▸ (A.lt e).ne') (A.lt last).ne'] at hccw
        rcases hccw with ⟨_, hbad⟩ | ⟨_, hbad⟩
        · exact absurd hbad (not_lt_of_gt hlt_l)
        · exact absurd hbad (not_lt_of_gt hbr)
      · exact (A.noncrossing last e ⟨hal_lt, hlb, hbr⟩).elim
  · rintro ⟨har, hrb⟩
    have hal : A.leftEnd last ≤ A.leftEnd e := by
      by_contra hlt
      push Not at hlt
      rcases eq_or_lt_of_le har with har_eq | har_lt
      · have hccw := A.ccwInc_otherEnd (v := A.leftEnd last) (Or.inr har_eq) (Or.inl rfl) hel
        have he1 : A.otherEnd e (A.leftEnd last) = A.leftEnd e := by
          rw [har_eq, A.otherEnd_rightEnd]
        have he2 : A.otherEnd last (A.leftEnd last) = A.rightEnd last := A.otherEnd_leftEnd last
        rw [he1, he2, ccwLt_iff_of_ne (har_eq ▸ (A.lt e).ne) (A.lt last).ne'] at hccw
        rcases hccw with ⟨hbad, _⟩ | ⟨hiff, _⟩
        · exact absurd hbad (not_lt_of_gt (har_eq ▸ hlt_e))
        · exact absurd (hiff.mpr hlt_l) (not_lt_of_gt (har_eq ▸ hlt_e))
      · exact A.noncrossing e last ⟨hlt, har_lt, hrb⟩
    exact ⟨hal, lt_trans hlt_e hrb⟩

/-- Every arch diagram `A : ArchDiagram n` defines a minimal factorization of `fullCycle n`. -/
theorem isMinFactorization_factOfArch : ∀ {n : ℕ} (A : ArchDiagram n),
    IsMinFactorization n (factOfArch A) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A
    rw [isMinFactorization_iff]
    refine ⟨fun j ↦ isKPlusOneCycle_one_swap (A.lt j), ?_⟩
    cases n with
    | zero => rw [permProdLR_zero, fullCycle_zero]
    | succ m =>
      classical
      let last := Fin.last m
      let a := A.leftEnd last
      let b := A.rightEnd last
      have hab : a < b := A.lt last
      let d₁ := b.1 - a.1 - 1
      let d₂ := (m + 1) - (b.1 - a.1)
      have hd₁_lt : d₁ < m + 1 := by have := b.2; omega
      have hd₂_lt : d₂ < m + 1 := by have := Fin.lt_def.mp hab; omega
      let emb₁ := innerEmb a b hab
      let emb₂ := outerEmb a b hab
      have hemb₁ := (innerEmb_strictMono hab).injective
      have hemb₂ := (outerEmb_strictMono hab).injective
      let U : Set (Fin (m + 2)) := {x | a ≤ x ∧ x < b}
      have haU : a ∈ U := ⟨le_rfl, hab⟩
      have hbU : b ∉ U := fun h ↦ lt_irrefl b h.2
      have hbridge : ∀ ⦃x y : Fin (m + 2)⦄, A.graph.Adj x y → s(x, y) ≠ s(a, b) →
          (x ∈ U ↔ y ∈ U) := by
        intro x y hadj hne
        obtain ⟨e, he⟩ := (A.graph_adj x y).mp hadj
        have helast : e ≠ last := fun h ↦ by
          subst h
          rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hne rfl
          · exact hne Sym2.eq_swap
        let i : Fin m := ⟨e.1, lt_of_le_of_ne (Fin.le_last e) (Fin.val_ne_of_ne helast)⟩
        have hei : i.castSucc = e := Fin.ext rfl
        have hs := arch_early_same_side A i
        rw [hei] at hs
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hs
        · exact hs.symm
      let P : Fin m → Bool := fun i ↦ decide (A.leftEnd i.castSucc ∈ U)
      let S₁ : Finset (Fin m) := Finset.univ.filter (fun i ↦ P i = true)
      let S₂ : Finset (Fin m) := Finset.univ.filter (fun i ↦ P i = false)
      -- Induced subgraphs on `Fin (d₁ + 1)` and `Fin (d₂ + 1)` are trees!
      let G₁ := A.graph.comap emb₁
      let G₂ := A.graph.comap emb₂
      have hG₁_acyc : G₁.IsAcyclic := A.isTree_graph.isAcyclic.of_comap ⟨emb₁, hemb₁⟩
      have hG₂_acyc : G₂.IsAcyclic := A.isTree_graph.isAcyclic.of_comap ⟨emb₂, hemb₂⟩
      have hG₁_conn : G₁.Connected := ⟨fun x y ↦ by
        obtain ⟨p, hp, _⟩ := (A.isTree_graph.connected (emb₁ x) (emb₁ y)).exists_path_of_dist
        have hxU : emb₁ x ∈ U := (mem_range_innerEmb hab _).mp ⟨x, rfl⟩
        have hyU : emb₁ y ∈ U := (mem_range_innerEmb hab _).mp ⟨y, rfl⟩
        have hnot_ab : s(a, b) ∉ p.edges := fun hin ↦
          (walk_same_side_of_notMem_bridge haU hbU hbridge p).2 hp hin ⟨fun _ ↦ hyU, fun _ ↦ hxU⟩
        have hlift : ∀ {u v : Fin (m + 2)} (w : A.graph.Walk u v) (hu : u ∈ U) (hv : v ∈ U),
            s(a, b) ∉ w.edges →
            ∀ (iu iv : Fin (d₁ + 1)), emb₁ iu = u → emb₁ iv = v → G₁.Reachable iu iv := by
          intro u v w
          induction w with
          | nil =>
            intro _ _ _ iu iv hiu hiv
            rw [hemb₁ (hiu.trans hiv.symm)]
          | @cons u z v huz rest ihw =>
            intro hu hv hnot iu iv hiu hiv
            simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnot
            have hz : z ∈ U := (hbridge huz (Ne.symm hnot.1)).mp hu
            obtain ⟨iz, hiz⟩ := (mem_range_innerEmb hab z).mpr hz
            have hadj₁ : G₁.Adj iu iz := by
              change A.graph.Adj (innerEmb a b hab iu) (innerEmb a b hab iz)
              dsimp only [emb₁] at hiu
              rwa [hiu, hiz]
            exact hadj₁.reachable.trans (ihw hz hv hnot.2 iz iv hiz hiv)
        exact hlift p hxU hyU hnot_ab x y rfl rfl⟩
      have hG₂_conn : G₂.Connected := ⟨fun x y ↦ by
        obtain ⟨p, hp, _⟩ := (A.isTree_graph.connected (emb₂ x) (emb₂ y)).exists_path_of_dist
        have hxU : emb₂ x ∉ U := (mem_range_outerEmb hab _).mp ⟨x, rfl⟩
        have hyU : emb₂ y ∉ U := (mem_range_outerEmb hab _).mp ⟨y, rfl⟩
        have hnot_ab : s(a, b) ∉ p.edges := fun hin ↦
          (walk_same_side_of_notMem_bridge haU hbU hbridge p).2 hp hin
            ⟨fun h ↦ (hxU h).elim, fun h ↦ (hyU h).elim⟩
        have hlift : ∀ {u v : Fin (m + 2)} (w : A.graph.Walk u v) (hu : u ∉ U) (hv : v ∉ U),
            s(a, b) ∉ w.edges →
            ∀ (iu iv : Fin (d₂ + 1)), emb₂ iu = u → emb₂ iv = v → G₂.Reachable iu iv := by
          intro u v w
          induction w with
          | nil =>
            intro _ _ _ iu iv hiu hiv
            rw [hemb₂ (hiu.trans hiv.symm)]
          | @cons u z v huz rest ihw =>
            intro hu hv hnot iu iv hiu hiv
            simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnot
            have hz : z ∉ U := mt (hbridge huz (Ne.symm hnot.1)).mpr hu
            obtain ⟨iz, hiz⟩ := (mem_range_outerEmb hab z).mpr hz
            have hadj₂ : G₂.Adj iu iz := by
              change A.graph.Adj (outerEmb a b hab iu) (outerEmb a b hab iz)
              dsimp only [emb₂] at hiu
              rwa [hiu, hiz]
            exact hadj₂.reachable.trans (ihw hz hv hnot.2 iz iv hiz hiv)
        exact hlift p hxU hyU hnot_ab x y rfl rfl⟩
      have hT₁ : G₁.IsTree := ⟨hG₁_conn, hG₁_acyc⟩
      have hT₂ : G₂.IsTree := ⟨hG₂_conn, hG₂_acyc⟩
      let l₁ : {i : Fin m // P i = true} → Fin (d₁ + 1) := fun i ↦
        ((mem_range_innerEmb hab _).mpr (of_decide_eq_true i.2)).choose
      let r₁ : {i : Fin m // P i = true} → Fin (d₁ + 1) := fun i ↦
        ((mem_range_innerEmb hab _).mpr
          ((arch_early_same_side A i.1).mp (of_decide_eq_true i.2))).choose
      have hl₁_spec : ∀ i, innerEmb a b hab (l₁ i) = A.leftEnd i.1.castSucc := fun i ↦
        ((mem_range_innerEmb hab _).mpr (of_decide_eq_true i.2)).choose_spec
      have hr₁_spec : ∀ i, innerEmb a b hab (r₁ i) = A.rightEnd i.1.castSucc := fun i ↦
        ((mem_range_innerEmb hab _).mpr
          ((arch_early_same_side A i.1).mp (of_decide_eq_true i.2))).choose_spec
      let l₂ : {i : Fin m // P i = false} → Fin (d₂ + 1) := fun i ↦
        ((mem_range_outerEmb hab _).mpr (of_decide_eq_false i.2)).choose
      let r₂ : {i : Fin m // P i = false} → Fin (d₂ + 1) := fun i ↦
        ((mem_range_outerEmb hab _).mpr
          (mt (arch_early_same_side A i.1).mpr (of_decide_eq_false i.2))).choose
      have hl₂_spec : ∀ i, outerEmb a b hab (l₂ i) = A.leftEnd i.1.castSucc := fun i ↦
        ((mem_range_outerEmb hab _).mpr (of_decide_eq_false i.2)).choose_spec
      have hr₂_spec : ∀ i, outerEmb a b hab (r₂ i) = A.rightEnd i.1.castSucc := fun i ↦
        ((mem_range_outerEmb hab _).mpr
          (mt (arch_early_same_side A i.1).mpr (of_decide_eq_false i.2))).choose_spec
      have hcard₁ : Fintype.card {i : Fin m // P i = true} = d₁ := by
        have heq_e : Fintype.card G₁.edgeSet = d₁ := by
          rw [Fintype.card_congr (hT₁.isRootedForest_singleton 0).edgeEquivNonRoot]
          have hc : Fintype.card {v : Fin (d₁ + 1) // v ≠ 0} = d₁ := by
            rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
            omega
          exact (Fintype.card_congr (Equiv.subtypeEquivRight (by simp))).trans hc
        rw [← heq_e]
        refine Fintype.card_congr (Equiv.ofBijective
          (fun i ↦ ⟨s(l₁ i, r₁ i), G₁.mem_edgeSet.mpr (by
            change A.graph.Adj (innerEmb a b hab _) (innerEmb a b hab _)
            rw [hl₁_spec, hr₁_spec, A.graph_adj]
            exact ⟨i.1.castSucc, Or.inl ⟨rfl, rfl⟩⟩)⟩) ⟨fun i j hij ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩)
        · have hs : s(innerEmb a b hab (l₁ i), innerEmb a b hab (r₁ i)) =
              s(innerEmb a b hab (l₁ j), innerEmb a b hab (r₁ j)) :=
            congrArg (Sym2.map (innerEmb a b hab)) (congrArg Subtype.val hij)
          rw [hl₁_spec, hr₁_spec, hl₁_spec, hr₁_spec] at hs
          apply Subtype.ext; apply Fin.castSucc_injective
          by_contra hne; exact A.edgeInj hne hs
        · induction e using Sym2.inductionOn with | _ x y =>
          have hadj : A.graph.Adj (emb₁ x) (emb₁ y) := G₁.mem_edgeSet.mp he
          obtain ⟨e₀, he₀⟩ := (A.graph_adj _ _).mp hadj
          have helast : e₀ ≠ last := fun h ↦ by
            subst h
            have hxU : emb₁ x ∈ U := (mem_range_innerEmb hab _).mp ⟨x, rfl⟩
            have hyU : emb₁ y ∈ U := (mem_range_innerEmb hab _).mp ⟨y, rfl⟩
            rcases he₀ with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact hbU (by dsimp only [b]; rwa [h2])
            · exact hbU (by dsimp only [b]; rwa [h2])
          let idx : Fin m := ⟨e₀.1, lt_of_le_of_ne (Fin.le_last e₀) (Fin.val_ne_of_ne helast)⟩
          have hidx : idx.castSucc = e₀ := Fin.ext rfl
          have hP : P idx = true := by
            dsimp [P]; rw [decide_eq_true_iff, hidx]
            rcases he₀ with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact h1 ▸ (mem_range_innerEmb hab _).mp ⟨x, rfl⟩
            · exact h1 ▸ (mem_range_innerEmb hab _).mp ⟨y, rfl⟩
          refine ⟨⟨idx, hP⟩, Subtype.ext ?_⟩
          apply Sym2.map.injective hemb₁
          change s(innerEmb a b hab (l₁ ⟨idx, hP⟩), innerEmb a b hab (r₁ ⟨idx, hP⟩)) =
            s(emb₁ x, emb₁ y)
          rw [hl₁_spec, hr₁_spec]
          dsimp only
          rw [hidx]
          rcases he₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2, Sym2.eq_swap]
      have hcard₂ : Fintype.card {i : Fin m // P i = false} = d₂ := by
        have htot : Fintype.card {i : Fin m // P i = true} +
            Fintype.card {i : Fin m // P i = false} = m := by
          have := Fintype.card_congr (Equiv.sumCompl (fun i : Fin m ↦ P i = true))
          simp only [Fintype.card_sum, Fintype.card_fin, Bool.not_eq_true] at this
          exact this
        have hm_eq : d₁ + d₂ = m := by
          have := Fin.lt_def.mp hab; have := b.2; dsimp [d₁, d₂]; omega
        omega
      let iso₁ : Fin d₁ ≃o {i : Fin m // P i = true} := Fintype.orderIsoFinOfCardEq _ hcard₁
      let iso₂ : Fin d₂ ≃o {i : Fin m // P i = false} := Fintype.orderIsoFinOfCardEq _ hcard₂
      have hG₁_eq : archGraphOf (l₁ ∘ iso₁) (r₁ ∘ iso₁) = G₁ := by
        ext x y
        rw [archGraphOf_adj]
        constructor
        · rintro ⟨_, k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · change A.graph.Adj (innerEmb a b hab _) (innerEmb a b hab _)
            rw [Function.comp_apply, Function.comp_apply, hl₁_spec, hr₁_spec, A.graph_adj]
            exact ⟨_, Or.inl ⟨rfl, rfl⟩⟩
          · change A.graph.Adj (innerEmb a b hab _) (innerEmb a b hab _)
            rw [Function.comp_apply, Function.comp_apply, hl₁_spec, hr₁_spec, A.graph_adj]
            exact ⟨_, Or.inr ⟨rfl, rfl⟩⟩
        · intro hadj
          obtain ⟨e₀, he₀⟩ := (A.graph_adj (emb₁ x) (emb₁ y)).mp hadj
          have helast : e₀ ≠ last := fun h ↦ by
            subst h
            have hxU : emb₁ x ∈ U := (mem_range_innerEmb hab _).mp ⟨x, rfl⟩
            have hyU : emb₁ y ∈ U := (mem_range_innerEmb hab _).mp ⟨y, rfl⟩
            rcases he₀ with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact hbU (by dsimp only [b]; rwa [h2])
            · exact hbU (by dsimp only [b]; rwa [h2])
          let idx : Fin m := ⟨e₀.1, lt_of_le_of_ne (Fin.le_last e₀) (Fin.val_ne_of_ne helast)⟩
          have hidx : idx.castSucc = e₀ := Fin.ext rfl
          have hP : P idx = true := by
            dsimp [P]; rw [decide_eq_true_iff, hidx]
            rcases he₀ with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact h1 ▸ (mem_range_innerEmb hab _).mp ⟨x, rfl⟩
            · exact h1 ▸ (mem_range_innerEmb hab _).mp ⟨y, rfl⟩
          let k := iso₁.symm ⟨idx, hP⟩
          have hk : iso₁ k = ⟨idx, hP⟩ := iso₁.apply_symm_apply _
          refine ⟨hadj.ne, k, ?_⟩
          simp only [Function.comp_apply, hk]
          rcases he₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨hemb₁ ((hl₁_spec _).trans (hidx.symm ▸ h1)),
              hemb₁ ((hr₁_spec _).trans (hidx.symm ▸ h2))⟩
          · exact Or.inr ⟨hemb₁ ((hl₁_spec _).trans (hidx.symm ▸ h1)),
              hemb₁ ((hr₁_spec _).trans (hidx.symm ▸ h2))⟩
      have hG₂_eq : archGraphOf (l₂ ∘ iso₂) (r₂ ∘ iso₂) = G₂ := by
        ext x y
        rw [archGraphOf_adj]
        constructor
        · rintro ⟨_, k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · change A.graph.Adj (outerEmb a b hab _) (outerEmb a b hab _)
            rw [Function.comp_apply, Function.comp_apply, hl₂_spec, hr₂_spec, A.graph_adj]
            exact ⟨_, Or.inl ⟨rfl, rfl⟩⟩
          · change A.graph.Adj (outerEmb a b hab _) (outerEmb a b hab _)
            rw [Function.comp_apply, Function.comp_apply, hl₂_spec, hr₂_spec, A.graph_adj]
            exact ⟨_, Or.inr ⟨rfl, rfl⟩⟩
        · intro hadj
          obtain ⟨e₀, he₀⟩ := (A.graph_adj (emb₂ x) (emb₂ y)).mp hadj
          have helast : e₀ ≠ last := fun h ↦ by
            subst h
            have hxU : emb₂ x ∉ U := (mem_range_outerEmb hab _).mp ⟨x, rfl⟩
            have hyU : emb₂ y ∉ U := (mem_range_outerEmb hab _).mp ⟨y, rfl⟩
            rcases he₀ with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hxU (by dsimp only [a] at haU; rwa [h1] at haU)
            · exact hyU (by dsimp only [a] at haU; rwa [h1] at haU)
          let idx : Fin m := ⟨e₀.1, lt_of_le_of_ne (Fin.le_last e₀) (Fin.val_ne_of_ne helast)⟩
          have hidx : idx.castSucc = e₀ := Fin.ext rfl
          have hP : P idx = false := by
            dsimp [P]; rw [decide_eq_false_iff_not, hidx]
            rcases he₀ with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact h1 ▸ (mem_range_outerEmb hab _).mp ⟨x, rfl⟩
            · exact h1 ▸ (mem_range_outerEmb hab _).mp ⟨y, rfl⟩
          let k := iso₂.symm ⟨idx, hP⟩
          have hk : iso₂ k = ⟨idx, hP⟩ := iso₂.apply_symm_apply _
          refine ⟨hadj.ne, k, ?_⟩
          simp only [Function.comp_apply, hk]
          rcases he₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨hemb₂ ((hl₂_spec _).trans (hidx.symm ▸ h1)),
              hemb₂ ((hr₂_spec _).trans (hidx.symm ▸ h2))⟩
          · exact Or.inr ⟨hemb₂ ((hl₂_spec _).trans (hidx.symm ▸ h1)),
              hemb₂ ((hr₂_spec _).trans (hidx.symm ▸ h2))⟩
      let A₁ : ArchDiagram d₁ :=
        { leftEnd := l₁ ∘ iso₁
          rightEnd := r₁ ∘ iso₁
          lt := fun k ↦ (innerEmb_strictMono hab).lt_iff_lt.mp <| by
            rw [Function.comp_apply, Function.comp_apply, hl₁_spec, hr₁_spec]
            exact A.lt _
          noncrossing := fun k₁ k₂ ⟨h1, h2, h3⟩ ↦ A.noncrossing (iso₁ k₁).1.castSucc
            (iso₁ k₂).1.castSucc <| by
              rw [← hl₁_spec, ← hr₁_spec, ← hl₁_spec, ← hr₁_spec]
              exact ⟨innerEmb_strictMono hab h1, innerEmb_strictMono hab h2,
                innerEmb_strictMono hab h3⟩
          ccwInc := fun {k₁ k₂ v} hv₁ hv₂ hk ↦ by
            dsimp only [Function.comp_apply] at hv₁ hv₂ ⊢
            have hlt₁ : l₁ (iso₁ k₁) < r₁ (iso₁ k₁) := (innerEmb_strictMono hab).lt_iff_lt.mp
              (by rw [hl₁_spec, hr₁_spec]; exact A.lt _)
            have hlt₂ : l₁ (iso₁ k₂) < r₁ (iso₁ k₂) := (innerEmb_strictMono hab).lt_iff_lt.mp
              (by rw [hl₁_spec, hr₁_spec]; exact A.lt _)
            have hw₁ : (if v = l₁ (iso₁ k₁) then r₁ (iso₁ k₁) else l₁ (iso₁ k₁)) ≠ v := by
              rcases hv₁ with rfl | rfl
              · simp [hlt₁.ne']
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt₁.ne']; exact hlt₁.ne
            have hw₂ : (if v = l₁ (iso₁ k₂) then r₁ (iso₁ k₂) else l₁ (iso₁ k₂)) ≠ v := by
              rcases hv₂ with rfl | rfl
              · simp [hlt₂.ne']
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt₂.ne']; exact hlt₂.ne
            rw [← ccwLt_strictMono (innerEmb_strictMono hab) hw₁ hw₂]
            have hif₁ : innerEmb a b hab
                (if v = l₁ (iso₁ k₁) then r₁ (iso₁ k₁) else l₁ (iso₁ k₁)) =
                if innerEmb a b hab v = A.leftEnd (iso₁ k₁).1.castSucc then
                  A.rightEnd (iso₁ k₁).1.castSucc
                else A.leftEnd (iso₁ k₁).1.castSucc := by
              rw [← hl₁_spec, ← hr₁_spec]; split_ifs with h1 h2 h2
              · rfl
              · exact absurd (congrArg (innerEmb a b hab) h1) h2
              · exact absurd (hemb₁ h2) h1
              · rfl
            have hif₂ : innerEmb a b hab
                (if v = l₁ (iso₁ k₂) then r₁ (iso₁ k₂) else l₁ (iso₁ k₂)) =
                if innerEmb a b hab v = A.leftEnd (iso₁ k₂).1.castSucc then
                  A.rightEnd (iso₁ k₂).1.castSucc
                else A.leftEnd (iso₁ k₂).1.castSucc := by
              rw [← hl₁_spec, ← hr₁_spec]; split_ifs with h1 h2 h2
              · rfl
              · exact absurd (congrArg (innerEmb a b hab) h1) h2
              · exact absurd (hemb₁ h2) h1
              · rfl
            rw [hif₁, hif₂]
            exact A.ccwInc
              (hv₁.imp (fun h ↦ (congrArg (innerEmb a b hab) h).trans (hl₁_spec _))
                (fun h ↦ (congrArg (innerEmb a b hab) h).trans (hr₁_spec _)))
              (hv₂.imp (fun h ↦ (congrArg (innerEmb a b hab) h).trans (hl₁_spec _))
                (fun h ↦ (congrArg (innerEmb a b hab) h).trans (hr₁_spec _)))
              (Fin.castSucc_lt_castSucc_iff.mpr (iso₁.strictMono hk))
          isTree := hG₁_eq ▸ hT₁ }
      let A₂ : ArchDiagram d₂ :=
        { leftEnd := l₂ ∘ iso₂
          rightEnd := r₂ ∘ iso₂
          lt := fun k ↦ (outerEmb_strictMono hab).lt_iff_lt.mp <| by
            rw [Function.comp_apply, Function.comp_apply, hl₂_spec, hr₂_spec]
            exact A.lt _
          noncrossing := fun k₁ k₂ ⟨h1, h2, h3⟩ ↦ A.noncrossing (iso₂ k₁).1.castSucc
            (iso₂ k₂).1.castSucc <| by
              rw [← hl₂_spec, ← hr₂_spec, ← hl₂_spec, ← hr₂_spec]
              exact ⟨outerEmb_strictMono hab h1, outerEmb_strictMono hab h2,
                outerEmb_strictMono hab h3⟩
          ccwInc := fun {k₁ k₂ v} hv₁ hv₂ hk ↦ by
            dsimp only [Function.comp_apply] at hv₁ hv₂ ⊢
            have hlt₁ : l₂ (iso₂ k₁) < r₂ (iso₂ k₁) := (outerEmb_strictMono hab).lt_iff_lt.mp
              (by rw [hl₂_spec, hr₂_spec]; exact A.lt _)
            have hlt₂ : l₂ (iso₂ k₂) < r₂ (iso₂ k₂) := (outerEmb_strictMono hab).lt_iff_lt.mp
              (by rw [hl₂_spec, hr₂_spec]; exact A.lt _)
            have hw₁ : (if v = l₂ (iso₂ k₁) then r₂ (iso₂ k₁) else l₂ (iso₂ k₁)) ≠ v := by
              rcases hv₁ with rfl | rfl
              · simp [hlt₁.ne']
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt₁.ne']; exact hlt₁.ne
            have hw₂ : (if v = l₂ (iso₂ k₂) then r₂ (iso₂ k₂) else l₂ (iso₂ k₂)) ≠ v := by
              rcases hv₂ with rfl | rfl
              · simp [hlt₂.ne']
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt₂.ne']; exact hlt₂.ne
            rw [← ccwLt_strictMono (outerEmb_strictMono hab) hw₁ hw₂]
            have hif₁ : outerEmb a b hab
                (if v = l₂ (iso₂ k₁) then r₂ (iso₂ k₁) else l₂ (iso₂ k₁)) =
                if outerEmb a b hab v = A.leftEnd (iso₂ k₁).1.castSucc then
                  A.rightEnd (iso₂ k₁).1.castSucc
                else A.leftEnd (iso₂ k₁).1.castSucc := by
              rw [← hl₂_spec, ← hr₂_spec]; split_ifs with h1 h2 h2
              · rfl
              · exact absurd (congrArg (outerEmb a b hab) h1) h2
              · exact absurd (hemb₂ h2) h1
              · rfl
            have hif₂ : outerEmb a b hab
                (if v = l₂ (iso₂ k₂) then r₂ (iso₂ k₂) else l₂ (iso₂ k₂)) =
                if outerEmb a b hab v = A.leftEnd (iso₂ k₂).1.castSucc then
                  A.rightEnd (iso₂ k₂).1.castSucc
                else A.leftEnd (iso₂ k₂).1.castSucc := by
              rw [← hl₂_spec, ← hr₂_spec]; split_ifs with h1 h2 h2
              · rfl
              · exact absurd (congrArg (outerEmb a b hab) h1) h2
              · exact absurd (hemb₂ h2) h1
              · rfl
            rw [hif₁, hif₂]
            exact A.ccwInc
              (hv₁.imp (fun h ↦ (congrArg (outerEmb a b hab) h).trans (hl₂_spec _))
                (fun h ↦ (congrArg (outerEmb a b hab) h).trans (hr₂_spec _)))
              (hv₂.imp (fun h ↦ (congrArg (outerEmb a b hab) h).trans (hl₂_spec _))
                (fun h ↦ (congrArg (outerEmb a b hab) h).trans (hr₂_spec _)))
              (Fin.castSucc_lt_castSucc_iff.mpr (iso₂.strictMono hk))
          isTree := hG₂_eq ▸ hT₂ }
      have hdisj : ∀ x y, emb₁ x ≠ emb₂ y := fun x y h ↦
        (mem_range_outerEmb hab (emb₁ x)).mp ⟨y, h.symm⟩
          ((mem_range_innerEmb hab _).mp ⟨x, rfl⟩)
      let g₁ : {i : Fin m // P i = true} → Equiv.Perm (Fin (d₁ + 1)) :=
        fun x ↦ Equiv.swap (l₁ x) (r₁ x)
      let g₂ : {i : Fin m // P i = false} → Equiv.Perm (Fin (d₂ + 1)) :=
        fun x ↦ Equiv.swap (l₂ x) (r₂ x)
      have hsplit := permProdLR_split_subtypes hemb₁ hemb₂ hdisj P
        (fun i : Fin m ↦ factOfArch A i.castSucc) g₁ g₂
        (fun i hi ↦ by
          dsimp [factOfArch, g₁]
          rw [liftPerm_swap hemb₁, hl₁_spec ⟨i, hi⟩, hr₁_spec ⟨i, hi⟩])
        (fun i hi ↦ by
          dsimp [factOfArch, g₂]
          rw [liftPerm_swap hemb₂, hl₂_spec ⟨i, hi⟩, hr₂_spec ⟨i, hi⟩])
        iso₁ iso₂
      have hg₁_eq : g₁ ∘ iso₁ = factOfArch A₁ := rfl
      have hg₂_eq : g₂ ∘ iso₂ = factOfArch A₂ := rfl
      rw [permProdLR_succ_right, hsplit, hg₁_eq, hg₂_eq,
        (isMinFactorization_iff.mp (ih d₁ hd₁_lt A₁)).2,
        (isMinFactorization_iff.mp (ih d₂ hd₂_lt A₂)).2,
        ← swap_mul_fullCycle_eq_liftPerm hab, factOfArch_apply,
        ← mul_assoc, Equiv.swap_mul_self, one_mul]

/-! ### 6. Inverse Map `\mathsc{arch} : minFactorizations n → ArchDiagram n` and Bijection -/

private noncomputable def archOfMinFact : ∀ {n : ℕ} (f : Fin n → Equiv.Perm (Fin (n + 1))),
    IsMinFactorization n f →
    {A : ArchDiagram n // A.leftEnd = (fun i ↦ leftEnd (f i)) ∧
      A.rightEnd = (fun i ↦ rightEnd (f i))} := by
  intro n
  refine Nat.strongRecOn n <| by
    intro n ih f hf
    have hf' := isMinFactorization_iff.mp hf
    cases n with
    | zero =>
      refine ⟨{
        leftEnd := fun i ↦ i.elim0
        rightEnd := fun i ↦ i.elim0
        lt := fun i ↦ i.elim0
        noncrossing := fun i ↦ i.elim0
        ccwInc := fun {i} ↦ i.elim0
        isTree := ⟨⟨fun x y ↦ by
          have hxy : x = y := Fin.ext (by have := x.2; have := y.2; omega)
          subst hxy; exact SimpleGraph.Reachable.refl x⟩,
          fun _ c hc ↦ by
            cases c with
            | nil => exact absurd SimpleGraph.Walk.Nil.nil hc.not_nil
            | cons h _ =>
              obtain ⟨_, e, _⟩ := (archGraphOf_adj _ _ _ _).mp h
              exact e.elim0⟩
      }, funext fun i ↦ i.elim0, funext fun i ↦ i.elim0⟩
    | succ m =>
      classical
      let last := Fin.last m
      let a := leftEnd (f last)
      let b := rightEnd (f last)
      have hab : a < b := (hf'.1 last).leftEnd_lt_rightEnd
      have hlast_swap : f last = Equiv.swap a b := ((hf'.1 last).swap_leftEnd_rightEnd).symm
      let g : Fin m → Equiv.Perm (Fin (m + 2)) := fun i ↦ f i.castSucc
      have hg_prod : permProdLR g = Equiv.swap a b * fullCycle (m + 1) := by
        have hp := hf'.2
        rw [permProdLR_succ_right, hlast_swap] at hp
        calc
          permProdLR g = Equiv.swap a b * (Equiv.swap a b * permProdLR g) := by
            rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
          _ = Equiv.swap a b * fullCycle (m + 1) := by rw [hp]
      let U : Set (Fin (m + 2)) := {x | a ≤ x ∧ x < b}
      let d₁ := b.1 - a.1 - 1
      let d₂ := (m + 1) - (b.1 - a.1)
      have hd₁_lt : d₁ < m + 1 := by have := b.2; omega
      have hd₂_lt : d₂ < m + 1 := by have := Fin.lt_def.mp hab; omega
      let emb₁ := innerEmb a b hab
      let emb₂ := outerEmb a b hab
      have hemb₁ := (innerEmb_strictMono hab).injective
      have hemb₂ := (outerEmb_strictMono hab).injective
      -- Show `orbitCount (permProdLR g) = 2` and `permProdLR g` preserves `U`!
      have horb_g : TauCeti.orbitCount (permProdLR g) + m = m + 2 := by
        rw [hg_prod]
        have hsc_rot : (fullCycle (m + 1)).SameCycle a b := by
          refine ⟨((b.1 - a.1 : ℕ) : ℤ), ?_⟩
          rw [zpow_natCast]
          have hiter : ∀ (t : ℕ) (ht : a.1 + t < m + 2),
              ((fullCycle (m + 1)) ^ t) a = ⟨a.1 + t, ht⟩ := by
            intro t; induction t with
            | zero => intro _; exact Fin.ext (by simp)
            | succ t iht =>
              intro ht
              rw [pow_succ', Equiv.Perm.mul_apply, iht (by omega),
                fullCycle_apply_lt _ (by dsimp; omega)]
              exact Fin.ext (by dsimp; omega)
          have hb_eq : (⟨a.1 + (b.1 - a.1), by have := b.2; omega⟩ : Fin (m + 2)) = b :=
            Fin.ext (by have := Fin.lt_def.mp hab; dsimp; omega)
          exact (hiter (b.1 - a.1) (by have := b.2; omega)).trans hb_eq
        rw [TauCeti.orbitCount_swap_mul_of_sameCycle hab.ne hsc_rot, fullCycle_def,
          TauCeti.orbitCount_finRotate (m + 2)]
        simp [Nat.add_comm]
      have hU_inv : ∀ z : Fin (m + 2), permProdLR g z ∈ U ↔ z ∈ U := by
        intro z
        rw [hg_prod, swap_mul_fullCycle_eq_liftPerm hab, Equiv.Perm.mul_apply]
        by_cases hz : z ∈ U
        · obtain ⟨k, rfl⟩ := (mem_range_innerEmb hab z).mpr hz
          have hnot : emb₁ k ∉ Set.range emb₂ := fun hk ↦
            (mem_range_outerEmb hab _).mp hk hz
          rw [liftPerm_apply_of_notMem hemb₂ _ hnot, liftPerm_apply_emb hemb₁]
          exact iff_of_true ((mem_range_innerEmb hab _).mp ⟨_, rfl⟩) hz
        · obtain ⟨k, rfl⟩ := (mem_range_outerEmb hab z).mpr hz
          have hnot : ∀ j, emb₂ j ∉ Set.range emb₁ := fun j hj ↦
            (mem_range_outerEmb hab _).mp ⟨j, rfl⟩ ((mem_range_innerEmb hab _).mp hj)
          rw [liftPerm_apply_emb hemb₂, liftPerm_apply_of_notMem hemb₁ _ (hnot _)]
          exact iff_of_false ((mem_range_outerEmb hab _).mp ⟨_, rfl⟩) hz
      let L := (List.ofFn g).reverse
      have hL_prod : L.prod = permProdLR g := (permProdLR_def g).symm
      have hL_swap : ∀ τ ∈ L, τ.IsSwap := by
        intro τ hτ
        rw [List.mem_reverse, List.mem_ofFn] at hτ
        rcases hτ with ⟨i, rfl⟩
        exact isKPlusOneCycle_one_iff_isSwap.mp (hf'.1 i.castSucc)
      have hL_min : TauCeti.orbitCount L.prod + L.length = Nat.card (Fin (m + 2)) := by
        rw [hL_prod]
        simp [L, horb_g]
      have hsame_side : ∀ i : Fin m, leftEnd (g i) ∈ U ↔ rightEnd (g i) ∈ U := by
        intro i
        have hgi_mem : g i ∈ L := by rw [List.mem_reverse, List.mem_ofFn]; exact ⟨i, rfl⟩
        have hU_inv' : ∀ z : Fin (m + 2), L.prod z ∈ U ↔ z ∈ U := by
          intro z; rw [hL_prod]; exact hU_inv z
        have hpres := isSwap_preserves_set_of_minimal_prod hL_swap hL_min hU_inv' (g i) hgi_mem
          (leftEnd (g i))
        have hgi_eq : g i (leftEnd (g i)) = rightEnd (g i) := by rw [leftEnd_def, rightEnd_def]
        rw [hgi_eq] at hpres
        exact hpres.symm
      let P : Fin m → Bool := fun i ↦ decide (leftEnd (g i) ∈ U)
      let l₁ : {i : Fin m // P i = true} → Fin (d₁ + 1) := fun i ↦
        ((mem_range_innerEmb hab _).mpr (of_decide_eq_true i.2)).choose
      let r₁ : {i : Fin m // P i = true} → Fin (d₁ + 1) := fun i ↦
        ((mem_range_innerEmb hab _).mpr ((hsame_side i.1).mp (of_decide_eq_true i.2))).choose
      have hl₁_spec : ∀ i, innerEmb a b hab (l₁ i) = leftEnd (g i.1) := fun i ↦
        ((mem_range_innerEmb hab _).mpr (of_decide_eq_true i.2)).choose_spec
      have hr₁_spec : ∀ i, innerEmb a b hab (r₁ i) = rightEnd (g i.1) := fun i ↦
        ((mem_range_innerEmb hab _).mpr ((hsame_side i.1).mp (of_decide_eq_true i.2))).choose_spec
      let l₂ : {i : Fin m // P i = false} → Fin (d₂ + 1) := fun i ↦
        ((mem_range_outerEmb hab _).mpr (of_decide_eq_false i.2)).choose
      let r₂ : {i : Fin m // P i = false} → Fin (d₂ + 1) := fun i ↦
        ((mem_range_outerEmb hab _).mpr (mt (hsame_side i.1).mpr (of_decide_eq_false i.2))).choose
      have hl₂_spec : ∀ i, outerEmb a b hab (l₂ i) = leftEnd (g i.1) := fun i ↦
        ((mem_range_outerEmb hab _).mpr (of_decide_eq_false i.2)).choose_spec
      have hr₂_spec : ∀ i, outerEmb a b hab (r₂ i) = rightEnd (g i.1) := fun i ↦
        ((mem_range_outerEmb hab _).mpr
          (mt (hsame_side i.1).mpr (of_decide_eq_false i.2))).choose_spec
      let g₁ : {i : Fin m // P i = true} → Equiv.Perm (Fin (d₁ + 1)) :=
        fun x ↦ Equiv.swap (l₁ x) (r₁ x)
      let g₂ : {i : Fin m // P i = false} → Equiv.Perm (Fin (d₂ + 1)) :=
        fun x ↦ Equiv.swap (l₂ x) (r₂ x)
      let m₁ := Fintype.card {i : Fin m // P i = true}
      let m₂ := Fintype.card {i : Fin m // P i = false}
      let iso₁₀ : Fin m₁ ≃o {i : Fin m // P i = true} := Fintype.orderIsoFinOfCardEq _ rfl
      let iso₂₀ : Fin m₂ ≃o {i : Fin m // P i = false} := Fintype.orderIsoFinOfCardEq _ rfl
      have hdisj : ∀ x y, emb₁ x ≠ emb₂ y := fun x y h ↦
        (mem_range_outerEmb hab (emb₁ x)).mp ⟨y, h.symm⟩
          ((mem_range_innerEmb hab _).mp ⟨x, rfl⟩)
      have hsplit := permProdLR_split_subtypes hemb₁ hemb₂ hdisj P g g₁ g₂
        (fun i hi ↦ by
          dsimp [g₁]
          rw [liftPerm_swap hemb₁, hl₁_spec ⟨i, hi⟩, hr₁_spec ⟨i, hi⟩,
            (hf'.1 i.castSucc).swap_leftEnd_rightEnd])
        (fun i hi ↦ by
          dsimp [g₂]
          rw [liftPerm_swap hemb₂, hl₂_spec ⟨i, hi⟩, hr₂_spec ⟨i, hi⟩,
            (hf'.1 i.castSucc).swap_leftEnd_rightEnd])
        iso₁₀ iso₂₀
      have hprod_eq : liftPerm (innerEmb a b hab) hemb₁ (permProdLR (g₁ ∘ iso₁₀)) *
          liftPerm (outerEmb a b hab) hemb₂ (permProdLR (g₂ ∘ iso₂₀)) =
          liftPerm (innerEmb a b hab) hemb₁ (fullCycle d₁) *
            liftPerm (outerEmb a b hab) hemb₂ (fullCycle d₂) := by
        rw [← hsplit, hg_prod, swap_mul_fullCycle_eq_liftPerm hab]
      have hprod₁ : permProdLR (g₁ ∘ iso₁₀) = fullCycle d₁ := by
        refine Equiv.Perm.ext fun k ↦ ?_
        have hk_not : innerEmb a b hab k ∉ Set.range (outerEmb a b hab) := fun hk ↦
          (mem_range_outerEmb hab _).mp hk ((mem_range_innerEmb hab _).mp ⟨k, rfl⟩)
        have h1 := congrArg (fun π : Equiv.Perm (Fin (m + 2)) ↦ π (innerEmb a b hab k)) hprod_eq
        simp only [Equiv.Perm.mul_apply, liftPerm_apply_of_notMem hemb₂ _ hk_not,
          liftPerm_apply_emb hemb₁] at h1
        exact hemb₁ h1
      have hprod₂ : permProdLR (g₂ ∘ iso₂₀) = fullCycle d₂ := by
        refine Equiv.Perm.ext fun k ↦ ?_
        have hnot₁ : ∀ j, outerEmb a b hab j ∉ Set.range (innerEmb a b hab) := fun j hj ↦
          (mem_range_outerEmb hab _).mp ⟨j, rfl⟩ ((mem_range_innerEmb hab _).mp hj)
        have h1 := congrArg (fun π : Equiv.Perm (Fin (m + 2)) ↦ π (outerEmb a b hab k)) hprod_eq
        simp only [Equiv.Perm.mul_apply, liftPerm_apply_emb hemb₂,
          liftPerm_apply_of_notMem hemb₁ _ (hnot₁ _)] at h1
        exact hemb₂ h1
      have hlt_l₁ : ∀ x, l₁ x < r₁ x := fun x ↦ (innerEmb_strictMono hab).lt_iff_lt.mp <| by
        rw [hl₁_spec, hr₁_spec]; exact (hf'.1 x.1.castSucc).leftEnd_lt_rightEnd
      have hlt_l₂ : ∀ x, l₂ x < r₂ x := fun x ↦ (outerEmb_strictMono hab).lt_iff_lt.mp <| by
        rw [hl₂_spec, hr₂_spec]; exact (hf'.1 x.1.castSucc).leftEnd_lt_rightEnd
      have hd₁_le : d₁ ≤ m₁ := by
        let L₁ : List (Equiv.Perm (Fin (d₁ + 1))) := (List.ofFn (g₁ ∘ iso₁₀)).reverse
        have hsw₁ : ∀ σ ∈ L₁, σ.IsSwap := by
          intro σ hσ; rw [List.mem_reverse, List.mem_ofFn] at hσ; rcases hσ with ⟨j, rfl⟩
          exact ⟨_, _, (hlt_l₁ (iso₁₀ j)).ne, rfl⟩
        have hb := TauCeti.card_le_orbitCount_add_length hsw₁
        have hpr : L₁.prod = fullCycle d₁ := (permProdLR_def (g₁ ∘ iso₁₀)).symm.trans hprod₁
        rw [hpr, fullCycle_def, TauCeti.orbitCount_finRotate (d₁ + 1)] at hb
        have hc : Nat.card (Fin (d₁ + 1)) = d₁ + 1 := Nat.card_fin (d₁ + 1)
        have hl : L₁.length = m₁ := by simp [L₁]
        have hne : d₁ + 1 ≠ 0 := Nat.succ_ne_zero d₁
        simp only [hc, hl, hne, ↓reduceIte] at hb
        omega
      have hd₂_le : d₂ ≤ m₂ := by
        let L₂ : List (Equiv.Perm (Fin (d₂ + 1))) := (List.ofFn (g₂ ∘ iso₂₀)).reverse
        have hsw₂ : ∀ σ ∈ L₂, σ.IsSwap := by
          intro σ hσ; rw [List.mem_reverse, List.mem_ofFn] at hσ; rcases hσ with ⟨j, rfl⟩
          exact ⟨_, _, (hlt_l₂ (iso₂₀ j)).ne, rfl⟩
        have hb := TauCeti.card_le_orbitCount_add_length hsw₂
        have hpr : L₂.prod = fullCycle d₂ := (permProdLR_def (g₂ ∘ iso₂₀)).symm.trans hprod₂
        rw [hpr, fullCycle_def, TauCeti.orbitCount_finRotate (d₂ + 1)] at hb
        have hc : Nat.card (Fin (d₂ + 1)) = d₂ + 1 := Nat.card_fin (d₂ + 1)
        have hl : L₂.length = m₂ := by simp [L₂]
        have hne : d₂ + 1 ≠ 0 := Nat.succ_ne_zero d₂
        simp only [hc, hl, hne, ↓reduceIte] at hb
        omega
      have hsum_m : m₁ + m₂ = m := by
        have := Fintype.card_congr (Equiv.sumCompl (fun i : Fin m ↦ P i = true))
        simp only [Fintype.card_sum, Fintype.card_fin, Bool.not_eq_true] at this
        exact this
      have hsum_d : d₁ + d₂ = m := by
        have := Fin.lt_def.mp hab; have := b.2; dsimp [d₁, d₂]; omega
      have hm₁_eq : m₁ = d₁ := by omega
      have hm₂_eq : m₂ = d₂ := by omega
      let iso₁ : Fin d₁ ≃o {i : Fin m // P i = true} :=
        (Fin.castOrderIso hm₁_eq.symm).trans iso₁₀
      let iso₂ : Fin d₂ ≃o {i : Fin m // P i = false} :=
        (Fin.castOrderIso hm₂_eq.symm).trans iso₂₀
      have hcast_prod : ∀ {α : Type} {p q : ℕ} (hpq : p = q) (h : Fin q → Equiv.Perm α),
          permProdLR (h ∘ Fin.castOrderIso hpq) = permProdLR h := by
        rintro α p _ rfl _; rfl
      have hmin₁ : IsMinFactorization d₁ (g₁ ∘ iso₁) := isMinFactorization_iff.mpr <| by
        refine ⟨fun j ↦ isKPlusOneCycle_one_swap (hlt_l₁ (iso₁ j)), ?_⟩
        exact (hcast_prod hm₁_eq.symm (g₁ ∘ iso₁₀)).trans hprod₁
      have hmin₂ : IsMinFactorization d₂ (g₂ ∘ iso₂) := isMinFactorization_iff.mpr <| by
        refine ⟨fun j ↦ isKPlusOneCycle_one_swap (hlt_l₂ (iso₂ j)), ?_⟩
        exact (hcast_prod hm₂_eq.symm (g₂ ∘ iso₂₀)).trans hprod₂
      obtain ⟨A₁, hA₁_l, hA₁_r⟩ := ih d₁ hd₁_lt (g₁ ∘ iso₁) hmin₁
      obtain ⟨A₂, hA₂_l, hA₂_r⟩ := ih d₂ hd₂_lt (g₂ ∘ iso₂) hmin₂
      have hA₁_le : ∀ k, A₁.leftEnd k = l₁ (iso₁ k) := fun k ↦ by
        rw [hA₁_l]; exact leftEnd_swap_of_lt (hlt_l₁ (iso₁ k))
      have hA₁_re : ∀ k, A₁.rightEnd k = r₁ (iso₁ k) := fun k ↦ by
        rw [hA₁_r]; exact rightEnd_swap_of_lt (hlt_l₁ (iso₁ k))
      have hA₂_le : ∀ k, A₂.leftEnd k = l₂ (iso₂ k) := fun k ↦ by
        rw [hA₂_l]; exact leftEnd_swap_of_lt (hlt_l₂ (iso₂ k))
      have hA₂_re : ∀ k, A₂.rightEnd k = r₂ (iso₂ k) := fun k ↦ by
        rw [hA₂_r]; exact rightEnd_swap_of_lt (hlt_l₂ (iso₂ k))
      let L_end : Fin (m + 1) → Fin (m + 2) := fun i ↦ leftEnd (f i)
      let R_end : Fin (m + 1) → Fin (m + 2) := fun i ↦ rightEnd (f i)
      have hlt_all : ∀ e : Fin (m + 1), L_end e < R_end e :=
        fun e ↦ (hf'.1 e).leftEnd_lt_rightEnd
      -- Check noncrossing of `(L_end, R_end)`
      have hnoncross : ∀ e₁ e₂ : Fin (m + 1),
          ¬ (L_end e₁ < L_end e₂ ∧ L_end e₂ < R_end e₁ ∧ R_end e₁ < R_end e₂) := by
        intro e₁ e₂ ⟨h1, h2, h3⟩
        induction e₁ using Fin.lastCases with
        | last =>
          induction e₂ using Fin.lastCases with
          | last => exact lt_irrefl _ h1
          | cast i₂ =>
            have hi₂U : L_end i₂.castSucc ∈ U := ⟨h1.le, h2⟩
            have hr₂U : R_end i₂.castSucc ∈ U := (hsame_side i₂).mp hi₂U
            exact not_lt_of_gt h3 hr₂U.2
        | cast i₁ =>
          induction e₂ using Fin.lastCases with
          | last =>
            have hr₁U : R_end i₁.castSucc ∈ U := ⟨h2.le, h3⟩
            have hl₁U : L_end i₁.castSucc ∈ U := (hsame_side i₁).mpr hr₁U
            exact not_le_of_gt h1 hl₁U.1
          | cast i₂ =>
            cases hp₁ : P i₁ <;> cases hp₂ : P i₂
            · let k₁ := iso₂.symm ⟨i₁, hp₁⟩
              let k₂ := iso₂.symm ⟨i₂, hp₂⟩
              have hk₁ := iso₂.apply_symm_apply ⟨i₁, hp₁⟩
              have hk₂ := iso₂.apply_symm_apply ⟨i₂, hp₂⟩
              have hl_k₁ : outerEmb a b hab (A₂.leftEnd k₁) = L_end i₁.castSucc := by
                rw [hA₂_le, hk₁, hl₂_spec]
              have hr_k₁ : outerEmb a b hab (A₂.rightEnd k₁) = R_end i₁.castSucc := by
                rw [hA₂_re, hk₁, hr₂_spec]
              have hl_k₂ : outerEmb a b hab (A₂.leftEnd k₂) = L_end i₂.castSucc := by
                rw [hA₂_le, hk₂, hl₂_spec]
              have hr_k₂ : outerEmb a b hab (A₂.rightEnd k₂) = R_end i₂.castSucc := by
                rw [hA₂_re, hk₂, hr₂_spec]
              exact A₂.noncrossing k₁ k₂
                ⟨(outerEmb_strictMono hab).lt_iff_lt.mp (by rwa [hl_k₁, hl_k₂]),
                 (outerEmb_strictMono hab).lt_iff_lt.mp (by rwa [hl_k₂, hr_k₁]),
                 (outerEmb_strictMono hab).lt_iff_lt.mp (by rwa [hr_k₁, hr_k₂])⟩
            · have hl₂U : L_end i₂.castSucc ∈ U := of_decide_eq_true hp₂
              have hr₂U : R_end i₂.castSucc ∈ U := (hsame_side i₂).mp hl₂U
              have hr₁_not : R_end i₁.castSucc ∉ U :=
                mt (hsame_side i₁).mpr (of_decide_eq_false hp₁)
              exact hr₁_not ⟨le_trans hl₂U.1 h2.le, lt_trans h3 hr₂U.2⟩
            · have hl₁U : L_end i₁.castSucc ∈ U := of_decide_eq_true hp₁
              have hr₁U : R_end i₁.castSucc ∈ U := (hsame_side i₁).mp hl₁U
              have hl₂_not : L_end i₂.castSucc ∉ U := of_decide_eq_false hp₂
              exact hl₂_not ⟨le_trans hl₁U.1 h1.le, lt_trans h2 hr₁U.2⟩
            · let k₁ := iso₁.symm ⟨i₁, hp₁⟩
              let k₂ := iso₁.symm ⟨i₂, hp₂⟩
              have hk₁ := iso₁.apply_symm_apply ⟨i₁, hp₁⟩
              have hk₂ := iso₁.apply_symm_apply ⟨i₂, hp₂⟩
              have hl_k₁ : innerEmb a b hab (A₁.leftEnd k₁) = L_end i₁.castSucc := by
                rw [hA₁_le, hk₁, hl₁_spec]
              have hr_k₁ : innerEmb a b hab (A₁.rightEnd k₁) = R_end i₁.castSucc := by
                rw [hA₁_re, hk₁, hr₁_spec]
              have hl_k₂ : innerEmb a b hab (A₁.leftEnd k₂) = L_end i₂.castSucc := by
                rw [hA₁_le, hk₂, hl₁_spec]
              have hr_k₂ : innerEmb a b hab (A₁.rightEnd k₂) = R_end i₂.castSucc := by
                rw [hA₁_re, hk₂, hr₁_spec]
              exact A₁.noncrossing k₁ k₂
                ⟨(innerEmb_strictMono hab).lt_iff_lt.mp (by rwa [hl_k₁, hl_k₂]),
                 (innerEmb_strictMono hab).lt_iff_lt.mp (by rwa [hl_k₂, hr_k₁]),
                 (innerEmb_strictMono hab).lt_iff_lt.mp (by rwa [hr_k₁, hr_k₂])⟩
      -- Check `ccwInc` of `(L_end, R_end)`
      have hccw : ∀ {e₁ e₂ : Fin (m + 1)} {v : Fin (m + 2)},
          (v = L_end e₁ ∨ v = R_end e₁) → (v = L_end e₂ ∨ v = R_end e₂) → e₁ < e₂ →
          ccwLt v (if v = L_end e₁ then R_end e₁ else L_end e₁)
            (if v = L_end e₂ then R_end e₂ else L_end e₂) := by
        intro e₁ e₂ v hv₁ hv₂ he
        induction e₂ using Fin.lastCases with
        | last =>
          have he₁_lt : e₁ < last := he
          let i₁ : Fin m :=
            ⟨e₁.1, by simp only [Fin.lt_def, Fin.val_last, last] at he₁_lt; exact he₁_lt⟩
          have hi₁_eq : i₁.castSucc = e₁ := Fin.ext rfl
          rw [← hi₁_eq] at hv₁ ⊢
          rcases hv₂ with rfl | rfl
          · -- `v = a ∈ U`: `e₁ = i₁.castSucc` touches `a ∈ U`, so both endpoints lie in `U`!
            have ha_mem : a ∈ U := ⟨le_rfl, hab⟩
            have hl₁U : L_end i₁.castSucc ∈ U := by
              rcases hv₁ with h | h
              · dsimp only [L_end] at h ⊢; rwa [← h]
              · exact (hsame_side i₁).mpr (by dsimp only [L_end, R_end, g, a] at h ⊢; rwa [← h])
            have hr₁U : R_end i₁.castSucc ∈ U := (hsame_side i₁).mp hl₁U
            have hva : a = L_end i₁.castSucc := by
              rcases hv₁ with h | h
              · exact h
              · exfalso
                have hlt' : L_end i₁.castSucc < R_end i₁.castSucc := hlt_all i₁.castSucc
                dsimp only [L_end, R_end, a] at h hlt' hl₁U
                rw [← h] at hlt'
                exact not_lt_of_ge hl₁U.1 hlt'
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hva h, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
            change ccwLt a (R_end i₁.castSucc) b
            rw [ccwLt_iff_of_ne (hva ▸ (hlt_all i₁.castSucc).ne') hab.ne']
            exact Or.inr ⟨iff_of_true (hva ▸ hlt_all i₁.castSucc) hab, hr₁U.2⟩
          · have hb_not : b ∉ U := fun h ↦ lt_irrefl b h.2
            have hl₁_not : L_end i₁.castSucc ∉ U := by
              rcases hv₁ with h | h
              · dsimp only [L_end, R_end, b] at h hb_not ⊢; rwa [← h]
              · exact mt (hsame_side i₁).mp (by dsimp only [R_end, g, b] at h hb_not ⊢; rwa [← h])
            have hr₁_not : R_end i₁.castSucc ∉ U := mt (hsame_side i₁).mpr hl₁_not
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab.ne']
            let w₁ := if b = L_end i₁.castSucc then R_end i₁.castSucc else L_end i₁.castSucc
            have hw₁_ne : w₁ ≠ b := by
              dsimp [w₁]; rcases hv₁ with h | h
              · dsimp only [R_end] at h
                rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h']
                exact (h ▸ hlt_all i₁.castSucc).ne'
              · have hlt := hlt_all i₁.castSucc
                dsimp only [L_end, R_end, b] at h hlt ⊢
                rw [ite_eq_right_iff.mpr fun h' ↦ absurd (h.symm.trans h') hlt.ne', h]
                exact hlt.ne
            have hw₁_not : w₁ ∉ U := by dsimp [w₁]; split_ifs <;> assumption
            change ccwLt b w₁ a
            rw [ccwLt_iff_of_ne hw₁_ne hab.ne]
            rcases lt_or_gt_of_ne hw₁_ne with hwb | hbw
            · have hwa : w₁ < a := not_le.mp fun haw ↦ hw₁_not ⟨haw, hwb⟩
              exact Or.inr ⟨iff_of_false (not_lt_of_gt hwb) (not_lt_of_gt hab), hwa⟩
            · exact Or.inl ⟨hbw, hab⟩
        | cast i₂ =>
          have hi₁_lt : e₁ < i₂.castSucc := he
          let i₁ : Fin m := ⟨e₁.1, lt_trans (Fin.lt_def.mp hi₁_lt) i₂.2⟩
          have hi₁_eq : i₁.castSucc = e₁ := Fin.ext rfl
          have hii : i₁ < i₂ := Fin.castSucc_lt_castSucc_iff.mp (hi₁_eq.symm ▸ hi₁_lt)
          rw [← hi₁_eq] at hv₁ ⊢
          by_cases hvU : v ∈ U
          · have hp₁ : P i₁ = true := by
              dsimp [P]; rw [decide_eq_true_iff]
              rcases hv₁ with h | h
              · dsimp only [L_end, g] at h ⊢; rwa [← h]
              · exact (hsame_side i₁).mpr (by dsimp only [R_end, g] at h ⊢; rwa [← h])
            have hp₂ : P i₂ = true := by
              dsimp [P]; rw [decide_eq_true_iff]
              rcases hv₂ with h | h
              · dsimp only [L_end, g] at h ⊢; rwa [← h]
              · exact (hsame_side i₂).mpr (by dsimp only [R_end, g] at h ⊢; rwa [← h])
            let k₁ := iso₁.symm ⟨i₁, hp₁⟩
            let k₂ := iso₁.symm ⟨i₂, hp₂⟩
            have hk₁ := iso₁.apply_symm_apply ⟨i₁, hp₁⟩
            have hk₂ := iso₁.apply_symm_apply ⟨i₂, hp₂⟩
            have hk_lt : k₁ < k₂ := iso₁.symm.strictMono hii
            obtain ⟨v₀, rfl⟩ := (mem_range_innerEmb hab v).mpr hvU
            have hl_k₁ : innerEmb a b hab (A₁.leftEnd k₁) = L_end i₁.castSucc := by
              rw [hA₁_le, hk₁, hl₁_spec]
            have hr_k₁ : innerEmb a b hab (A₁.rightEnd k₁) = R_end i₁.castSucc := by
              rw [hA₁_re, hk₁, hr₁_spec]
            have hl_k₂ : innerEmb a b hab (A₁.leftEnd k₂) = L_end i₂.castSucc := by
              rw [hA₁_le, hk₂, hl₁_spec]
            have hr_k₂ : innerEmb a b hab (A₁.rightEnd k₂) = R_end i₂.castSucc := by
              rw [hA₁_re, hk₂, hr₁_spec]
            have hv₀₁ : v₀ = A₁.leftEnd k₁ ∨ v₀ = A₁.rightEnd k₁ :=
              hv₁.imp (fun h ↦ hemb₁ (h.trans hl_k₁.symm)) (fun h ↦ hemb₁ (h.trans hr_k₁.symm))
            have hv₀₂ : v₀ = A₁.leftEnd k₂ ∨ v₀ = A₁.rightEnd k₂ :=
              hv₂.imp (fun h ↦ hemb₁ (h.trans hl_k₂.symm)) (fun h ↦ hemb₁ (h.trans hr_k₂.symm))
            have hccw₁ := A₁.ccwInc_otherEnd hv₀₁ hv₀₂ hk_lt
            rw [← ccwLt_strictMono (innerEmb_strictMono hab)
              (A₁.otherEnd_ne hv₀₁) (A₁.otherEnd_ne hv₀₂)] at hccw₁
            have hif₁ : innerEmb a b hab (A₁.otherEnd k₁ v₀) =
                if innerEmb a b hab v₀ = L_end i₁.castSucc then R_end i₁.castSucc
                else L_end i₁.castSucc := by
              rw [ArchDiagram.otherEnd_def, ← hl_k₁, ← hr_k₁]
              split_ifs with h1 h2 h2
              · rfl
              · exact absurd (congrArg (innerEmb a b hab) h1) h2
              · exact absurd (hemb₁ h2) h1
              · rfl
            have hif₂ : innerEmb a b hab (A₁.otherEnd k₂ v₀) =
                if innerEmb a b hab v₀ = L_end i₂.castSucc then R_end i₂.castSucc
                else L_end i₂.castSucc := by
              rw [ArchDiagram.otherEnd_def, ← hl_k₂, ← hr_k₂]
              split_ifs with h1 h2 h2
              · rfl
              · exact absurd (congrArg (innerEmb a b hab) h1) h2
              · exact absurd (hemb₁ h2) h1
              · rfl
            rwa [hif₁, hif₂] at hccw₁
          · have hp₁ : P i₁ = false := by
              dsimp [P]; rw [decide_eq_false_iff_not]
              rcases hv₁ with h | h
              · dsimp only [L_end, g] at h ⊢; rwa [← h]
              · exact mt (hsame_side i₁).mp (by dsimp only [R_end, g] at h ⊢; rwa [← h])
            have hp₂ : P i₂ = false := by
              dsimp [P]; rw [decide_eq_false_iff_not]
              rcases hv₂ with h | h
              · dsimp only [L_end, g] at h ⊢; rwa [← h]
              · exact mt (hsame_side i₂).mp (by dsimp only [R_end, g] at h ⊢; rwa [← h])
            let k₁ := iso₂.symm ⟨i₁, hp₁⟩
            let k₂ := iso₂.symm ⟨i₂, hp₂⟩
            have hk₁ := iso₂.apply_symm_apply ⟨i₁, hp₁⟩
            have hk₂ := iso₂.apply_symm_apply ⟨i₂, hp₂⟩
            have hk_lt : k₁ < k₂ := iso₂.symm.strictMono hii
            obtain ⟨v₀, rfl⟩ := (mem_range_outerEmb hab v).mpr hvU
            have hl_k₁ : outerEmb a b hab (A₂.leftEnd k₁) = L_end i₁.castSucc := by
              rw [hA₂_le, hk₁, hl₂_spec]
            have hr_k₁ : outerEmb a b hab (A₂.rightEnd k₁) = R_end i₁.castSucc := by
              rw [hA₂_re, hk₁, hr₂_spec]
            have hl_k₂ : outerEmb a b hab (A₂.leftEnd k₂) = L_end i₂.castSucc := by
              rw [hA₂_le, hk₂, hl₂_spec]
            have hr_k₂ : outerEmb a b hab (A₂.rightEnd k₂) = R_end i₂.castSucc := by
              rw [hA₂_re, hk₂, hr₂_spec]
            have hv₀₁ : v₀ = A₂.leftEnd k₁ ∨ v₀ = A₂.rightEnd k₁ :=
              hv₁.imp (fun h ↦ hemb₂ (h.trans hl_k₁.symm)) (fun h ↦ hemb₂ (h.trans hr_k₁.symm))
            have hv₀₂ : v₀ = A₂.leftEnd k₂ ∨ v₀ = A₂.rightEnd k₂ :=
              hv₂.imp (fun h ↦ hemb₂ (h.trans hl_k₂.symm)) (fun h ↦ hemb₂ (h.trans hr_k₂.symm))
            have hccw₂ := A₂.ccwInc_otherEnd hv₀₁ hv₀₂ hk_lt
            rw [← ccwLt_strictMono (outerEmb_strictMono hab)
              (A₂.otherEnd_ne hv₀₁) (A₂.otherEnd_ne hv₀₂)] at hccw₂
            have hif₁ : outerEmb a b hab (A₂.otherEnd k₁ v₀) =
                if outerEmb a b hab v₀ = L_end i₁.castSucc then R_end i₁.castSucc
                else L_end i₁.castSucc := by
              rw [ArchDiagram.otherEnd_def, ← hl_k₁, ← hr_k₁]
              split_ifs with h1 h2 h2
              · rfl
              · exact absurd (congrArg (outerEmb a b hab) h1) h2
              · exact absurd (hemb₂ h2) h1
              · rfl
            have hif₂ : outerEmb a b hab (A₂.otherEnd k₂ v₀) =
                if outerEmb a b hab v₀ = L_end i₂.castSucc then R_end i₂.castSucc
                else L_end i₂.castSucc := by
              rw [ArchDiagram.otherEnd_def, ← hl_k₂, ← hr_k₂]
              split_ifs with h1 h2 h2
              · rfl
              · exact absurd (congrArg (outerEmb a b hab) h1) h2
              · exact absurd (hemb₂ h2) h1
              · rfl
            rwa [hif₁, hif₂] at hccw₂
      -- Check `isTree` of `archGraphOf L_end R_end` via `isTree_glue_bridge`!
      let G := archGraphOf L_end R_end
      have hab_adj : G.Adj a b :=
        (archGraphOf_adj L_end R_end a b).mpr ⟨hab.ne, last, Or.inl ⟨rfl, rfl⟩⟩
      have hbridge : ∀ ⦃x y : Fin (m + 2)⦄, G.Adj x y → s(x, y) ≠ s(a, b) →
          (x ∈ U ↔ y ∈ U) := by
        intro x y hadj hne
        obtain ⟨_, e, he⟩ := (archGraphOf_adj L_end R_end x y).mp hadj
        induction e using Fin.lastCases with
        | last =>
          rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd rfl hne
          · exact absurd Sym2.eq_swap hne
        | cast i =>
          rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hsame_side i
          · exact (hsame_side i).symm
      have hcomap₁ : G.comap emb₁ = A₁.graph := by
        ext x y
        change G.Adj (innerEmb a b hab x) (innerEmb a b hab y) ↔ A₁.graph.Adj x y
        rw [archGraphOf_adj, A₁.graph_adj]
        constructor
        · rintro ⟨_, e, he⟩
          induction e using Fin.lastCases with
          | last =>
            have hxU : innerEmb a b hab x ∈ U := (mem_range_innerEmb hab _).mp ⟨x, rfl⟩
            have hyU : innerEmb a b hab y ∈ U := (mem_range_innerEmb hab _).mp ⟨y, rfl⟩
            rcases he with ⟨_, h2⟩ | ⟨_, h2⟩
            · have hyU' : R_end last ∈ U := by dsimp only [R_end] at h2 ⊢; rwa [← h2] at hyU
              exact (lt_irrefl b hyU'.2).elim
            · have hxU' : R_end last ∈ U := by dsimp only [R_end] at h2 ⊢; rwa [← h2] at hxU
              exact (lt_irrefl b hxU'.2).elim
          | cast i =>
            have hp : P i = true := by
              dsimp [P]; rw [decide_eq_true_iff]
              rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
              · dsimp only [L_end, g] at h1 ⊢
                rw [h1]; exact (mem_range_innerEmb hab _).mp ⟨x, rfl⟩
              · exact (hsame_side i).mpr (by
                  dsimp only [R_end, g] at h2 ⊢
                  rw [h2]; exact (mem_range_innerEmb hab _).mp ⟨x, rfl⟩)
            let k := iso₁.symm ⟨i, hp⟩
            have hk := iso₁.apply_symm_apply ⟨i, hp⟩
            refine ⟨k, ?_⟩
            rw [hA₁_le, hA₁_re, hk]
            rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨hemb₁ ((hl₁_spec _).trans h1), hemb₁ ((hr₁_spec _).trans h2)⟩
            · exact Or.inr ⟨hemb₁ ((hl₁_spec _).trans h1), hemb₁ ((hr₁_spec _).trans h2)⟩
        · rintro ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · refine ⟨hemb₁.ne (A₁.lt k).ne, (iso₁ k).1.castSucc, Or.inl ?_⟩
            rw [hA₁_le, hA₁_re]; exact ⟨(hl₁_spec _).symm, (hr₁_spec _).symm⟩
          · refine ⟨hemb₁.ne (A₁.lt k).ne', (iso₁ k).1.castSucc, Or.inr ?_⟩
            rw [hA₁_le, hA₁_re]; exact ⟨(hl₁_spec _).symm, (hr₁_spec _).symm⟩
      have hcomap₂ : G.comap emb₂ = A₂.graph := by
        ext x y
        change G.Adj (outerEmb a b hab x) (outerEmb a b hab y) ↔ A₂.graph.Adj x y
        rw [archGraphOf_adj, A₂.graph_adj]
        constructor
        · rintro ⟨_, e, he⟩
          induction e using Fin.lastCases with
          | last =>
            have hxU : outerEmb a b hab x ∉ U := (mem_range_outerEmb hab _).mp ⟨x, rfl⟩
            have hyU : outerEmb a b hab y ∉ U := (mem_range_outerEmb hab _).mp ⟨y, rfl⟩
            rcases he with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact (hxU (by dsimp only [L_end] at h1; rw [← h1]; exact ⟨le_rfl, hab⟩)).elim
            · exact (hyU (by dsimp only [L_end] at h1; rw [← h1]; exact ⟨le_rfl, hab⟩)).elim
          | cast i =>
            have hp : P i = false := by
              dsimp [P]; rw [decide_eq_false_iff_not]
              rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
              · dsimp only [L_end, g] at h1 ⊢
                rw [h1]; exact (mem_range_outerEmb hab _).mp ⟨x, rfl⟩
              · exact mt (hsame_side i).mp (by
                  dsimp only [R_end, g] at h2 ⊢
                  rw [h2]; exact (mem_range_outerEmb hab _).mp ⟨x, rfl⟩)
            let k := iso₂.symm ⟨i, hp⟩
            have hk := iso₂.apply_symm_apply ⟨i, hp⟩
            refine ⟨k, ?_⟩
            rw [hA₂_le, hA₂_re, hk]
            rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨hemb₂ ((hl₂_spec _).trans h1), hemb₂ ((hr₂_spec _).trans h2)⟩
            · exact Or.inr ⟨hemb₂ ((hl₂_spec _).trans h1), hemb₂ ((hr₂_spec _).trans h2)⟩
        · rintro ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · refine ⟨hemb₂.ne (A₂.lt k).ne, (iso₂ k).1.castSucc, Or.inl ?_⟩
            rw [hA₂_le, hA₂_re]; exact ⟨(hl₂_spec _).symm, (hr₂_spec _).symm⟩
          · refine ⟨hemb₂.ne (A₂.lt k).ne', (iso₂ k).1.castSucc, Or.inr ?_⟩
            rw [hA₂_le, hA₂_re]; exact ⟨(hl₂_spec _).symm, (hr₂_spec _).symm⟩
      have htree_G : G.IsTree :=
        isTree_glue_bridge (U := U) hab_adj ⟨le_rfl, hab⟩ (fun h ↦ lt_irrefl b h.2) hbridge
          hemb₁ hemb₂
          (Set.ext fun x ↦ mem_range_innerEmb hab x)
          (Set.ext fun x ↦ mem_range_outerEmb hab x)
          (hcomap₁ ▸ A₁.isTree_graph) (hcomap₂ ▸ A₂.isTree_graph)
      exact ⟨⟨L_end, R_end, hlt_all, hnoncross, hccw, htree_G⟩, rfl, rfl⟩

/-- Inverse arch-diagram map `\mathsc{arch}(f)` constructing the arch diagram of a minimal
factorization `f ∈ minFactorizations n` with endpoints `(leftEnd (f i), rightEnd (f i))`. -/
noncomputable def archOfFact {n : ℕ} (f : {f // f ∈ minFactorizations n}) : ArchDiagram n :=
  (archOfMinFact f.1 (mem_minFactorizations.mp f.2)).1

/-- Left endpoints of `archOfFact f` equal `leftEnd (f.1 i)`. -/
@[simp, grind =] theorem archOfFact_leftEnd {n : ℕ} (f : {f // f ∈ minFactorizations n})
    (i : Fin n) : (archOfFact f).leftEnd i = leftEnd (f.1 i) :=
  congrFun (archOfMinFact f.1 (mem_minFactorizations.mp f.2)).2.1 i

/-- Right endpoints of `archOfFact f` equal `rightEnd (f.1 i)`. -/
@[simp, grind =] theorem archOfFact_rightEnd {n : ℕ} (f : {f // f ∈ minFactorizations n})
    (i : Fin n) : (archOfFact f).rightEnd i = rightEnd (f.1 i) :=
  congrFun (archOfMinFact f.1 (mem_minFactorizations.mp f.2)).2.2 i

/-- Explicit bijection `archFactEquiv n : ArchDiagram n ≃ {f // f ∈ minFactorizations n}`
(`\mathsc{fact}` and its inverse `\mathsc{arch}`). -/
noncomputable def archFactEquiv (n : ℕ) :
    ArchDiagram n ≃ {f // f ∈ minFactorizations n} where
  toFun A := ⟨factOfArch A, mem_minFactorizations.mpr (isMinFactorization_factOfArch A)⟩
  invFun := archOfFact
  left_inv A := ArchDiagram.ext
    (funext fun i ↦ (archOfFact_leftEnd _ i).trans (leftEnd_factOfArch A i))
    (funext fun i ↦ (archOfFact_rightEnd _ i).trans (rightEnd_factOfArch A i))
  right_inv f := Subtype.ext <| funext fun i ↦ by
    dsimp only
    rw [factOfArch_apply, archOfFact_leftEnd, archOfFact_rightEnd]
    exact ((isMinFactorization_iff.mp (mem_minFactorizations.mp f.2)).1 i).swap_leftEnd_rightEnd

/-- Forward evaluation of `archFactEquiv n`. -/
@[simp, grind =] theorem archFactEquiv_apply_coe {n : ℕ} (A : ArchDiagram n) :
    (archFactEquiv n A).1 = factOfArch A := by rfl

/-- Inverse evaluation of `archFactEquiv n`. -/
@[simp, grind =] theorem archFactEquiv_symm_apply {n : ℕ}
    (f : {f // f ∈ minFactorizations n}) :
    (archFactEquiv n).symm f = archOfFact f := by rfl

/-- Moszkowski's bijection `\mathsc{fact} \circ \mathsc{cay}^{-1} : 𝓡_n ≃ 𝓕_n` between rooted
forests on `Fin n` and minimal transposition factorizations of `fullCycle n`. -/
noncomputable def moszkowskiEquiv (n : ℕ) :
    RootedForestN n ≃ {f // f ∈ minFactorizations n} :=
  (cayleyEquiv n).symm.trans ((archToTreeEquiv n).symm.trans (archFactEquiv n))

/-- Forward evaluation of `moszkowskiEquiv n`. -/
theorem moszkowskiEquiv_apply_coe {n : ℕ} (F : RootedForestN n) :
    (moszkowskiEquiv n F).1 = factOfArch (archOfTree ((cayleyEquiv n).symm F)) := by
  simp [moszkowskiEquiv]

/-- Dénes–Hurwitz enumeration `|𝓕_n| = (n + 1) ^ (n - 1)` for `1 ≤ n`. -/
theorem card_minFactorizations (n : ℕ) (hn : 1 ≤ n) :
    (minFactorizations n).card = (n + 1) ^ (n - 1) := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (archFactEquiv n), card_archDiagram n hn]

/-- At `n = 0`, `minFactorizations 0` has cardinality `1`. -/
@[simp, grind =] theorem card_minFactorizations_zero : (minFactorizations 0).card = 1 := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (archFactEquiv 0), card_archDiagram_zero]

end Papers.arxiv_2110_13906
