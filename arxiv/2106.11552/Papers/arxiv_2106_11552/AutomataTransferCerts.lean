module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Darbinyan, Rostislav Grigorchuk, Asif
   Shaikh, "Finitely generated subgroups of free groups as formal languages and their cogrowth",
   arXiv:2106.11552 (v2), https://arxiv.org/abs/2106.11552, DOI:
   https://doi.org/10.46298/jgcc.2021.13.2.7617. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Index
public import Papers.arxiv_2106_11552.AutomataDefs
public import Papers.arxiv_2106_11552.CoreAndStallings
public import Papers.arxiv_2106_11552.CoreAutomata
public import Papers.arxiv_2106_11552.ErgodicAndEntropy
public import Papers.arxiv_2106_11552.ErgodicAutomata
public import Papers.arxiv_2106_11552.HatDAutomaton
public import Papers.arxiv_2106_11552.NielsenCogrowth
public import Papers.arxiv_2106_11552.TransferMatrix

import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Reversible-Core Isomorphisms, Minimal-DFA Uniqueness, and Transfer Certificates

General finite-automaton, reversible-core, minimal-partial-DFA, polynomial-certificate, and
Collatz–Wielandt theorems supporting concrete cogrowth computations via $\mathcal{D}_H$ and Nielsen
bases (§5.2.1, §6.1, §6.2, §7.1, §7.2) in Darbinyan, Grigorchuk, and Shaikh,
*Finitely generated subgroups of free groups as formal languages and their cogrowth*
(`arXiv:2106.11552v2`):

- **Reversible-core subgroup & index characterizations**:
  `reversibleCoreSubgroup_eq`, `index_eq_of_total_reversibleCore`,
  `normal_of_generators_fix_all_vertices`, `index_eq_zero_of_cyclicallyReduced_none`.
- **Minimal partial DFA uniqueness & concrete $\mathcal{D}_H$/$\widehat{\mathcal{D}}_H$ models**:
  `PartialDFA.isoOfMinimal`, `coreDModel`, `coreDModel_accepts_eq`, `coreDModel_isMinimal`,
  `nfaAdjMatrixInt_reindex_of_iso`, `coreDHatEquivOfCoreDIso`, `hatDNFA_card_and_adj_of_coreDIso`,
  `ratCogrowthSeries_eq_walkMatrix_of_coreDIso`.
- **Determinant-free walk-matrix & Nielsen linear-system certificates + Perron bounds**:
  `listToPoly`, `walkMatrix_rational_of_cert`, `perronRoot_mem_Ioo_of_mulVec_bounds`,
  `signedIndexEquiv`, `isNielsenSystem_range_of_decide`, `nielsen_rational_of_cert`.

All results are proved under standard Lean axioms (`0` `native_decide`).
-/

public section

namespace Papers.arxiv_2106_11552

open TauCeti
open scoped Matrix

/-! ### 1. Reversible-Core Subgroup, Index, and Normality Criteria -/

section ReversibleCoreCriteria

/-- If `H ≤ reversibleCoreSubgroup M hrev` and every Schreier edge element along `treeWord` lies in
`H`, then `H = reversibleCoreSubgroup M hrev` and `subgroupLanguage H` is accepted at `M.start`. -/
theorem reversibleCoreSubgroup_eq {α V : Type*} [DecidableEq α]
    {H : Subgroup (FreeGroup α)} (M : PartialDFA (α × Bool) V)
    (hrev : ∀ u v x, M.step u x = some v ↔ M.step v (x.1, !x.2) = some u)
    (treeWord : V → List (α × Bool))
    (ht0 : treeWord M.start = [])
    (hschreier : ∀ (u v : V) (x : α × Bool), M.step u x = some v →
      FreeGroup.mk (treeWord u ++ [x] ++ FreeGroup.invRev (treeWord v)) ∈ H)
    (hle : H ≤ reversibleCoreSubgroup M hrev) :
    H = reversibleCoreSubgroup M hrev ∧
      ∀ w : List (α × Bool),
        w ∈ subgroupLanguage H ↔
          FreeGroup.IsReduced w ∧ M.evalFrom M.start w = some M.start := by
  have hpath_mem : ∀ (w : List (α × Bool)) (u v : V),
      M.evalFrom u w = some v →
      FreeGroup.mk (treeWord u) * FreeGroup.mk w * (FreeGroup.mk (treeWord v))⁻¹ ∈ H := by
    intro w
    induction w with
    | nil =>
      intro u v h
      rw [PartialDFA.evalFrom_nil, Option.some.injEq] at h; subst h
      rw [← FreeGroup.one_eq_mk, mul_one, mul_inv_cancel]
      exact H.one_mem
    | cons x xs ih =>
      intro u v h
      rw [PartialDFA.evalFrom_cons, Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, hxs⟩ := h
      have hedge := hschreier u m x hm
      rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk] at hedge
      have htail := ih m v hxs
      have hprod : FreeGroup.mk (treeWord u) * FreeGroup.mk (x :: xs) *
            (FreeGroup.mk (treeWord v))⁻¹ =
          (FreeGroup.mk (treeWord u) * FreeGroup.mk [x] * (FreeGroup.mk (treeWord m))⁻¹) *
            (FreeGroup.mk (treeWord m) * FreeGroup.mk xs * (FreeGroup.mk (treeWord v))⁻¹) := by
        rw [← List.singleton_append, ← FreeGroup.mul_mk]
        group
      rw [hprod]
      exact H.mul_mem hedge htail
  have heq : H = reversibleCoreSubgroup M hrev := by
    refine le_antisymm hle fun g hg ↦ ?_
    rw [mem_reversibleCoreSubgroup_iff] at hg
    have hm := hpath_mem g.toWord M.start M.start hg
    rw [ht0, ← FreeGroup.one_eq_mk, one_mul, inv_one, mul_one, FreeGroup.mk_toWord] at hm
    exact hm
  refine ⟨heq, fun w ↦ ?_⟩
  rw [mem_subgroupLanguage_iff, heq, mem_reversibleCoreSubgroup_iff]
  refine ⟨fun ⟨hr, hm⟩ ↦ ⟨hr, ?_⟩, fun ⟨hr, hev⟩ ↦ ⟨hr, ?_⟩⟩
  · rwa [FreeGroup.toWord_mk, hr.reduce_eq] at hm
  · rwa [FreeGroup.toWord_mk, hr.reduce_eq]

/-- Total reversible core on `Fin k` with reduced reachable tree words yields `H.index = k`. -/
theorem index_eq_of_total_reversibleCore {α : Type*} [DecidableEq α] {k : ℕ}
    {H : Subgroup (FreeGroup α)} (M : PartialDFA (α × Bool) (Fin k))
    (hrev : ∀ u v x, M.step u x = some v ↔ M.step v (x.1, !x.2) = some u)
    (heq : H = reversibleCoreSubgroup M hrev)
    (htot : ∀ (u : Fin k) (x : α × Bool), (M.step u x).isSome)
    (treeWord : Fin k → List (α × Bool))
    (htred : ∀ v : Fin k, FreeGroup.IsReduced (treeWord v))
    (hteval : ∀ v : Fin k, M.evalFrom M.start (treeWord v) = some v) :
    H.index = k := by
  have heval_tot : ∀ (u : Fin k) (w : List (α × Bool)), (M.evalFrom u w).isSome := by
    intro u w
    induction w generalizing u with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (htot u x)
      rw [PartialDFA.evalFrom_cons, hm, Option.bind_some]
      exact ih m
  let endpoint (g : FreeGroup α) : Fin k :=
    (M.evalFrom M.start g⁻¹.toWord).get (heval_tot M.start g⁻¹.toWord)
  have hend_spec : ∀ g : FreeGroup α, M.evalFrom M.start g⁻¹.toWord = some (endpoint g) :=
    fun _ ↦ (Option.some_get _).symm
  have hrel_iff : ∀ g₁ g₂ : FreeGroup α,
      g₁⁻¹ * g₂ ∈ H ↔ endpoint g₁ = endpoint g₂ := by
    intro g₁ g₂
    have hev₁ := hend_spec g₁
    have hev₂ := hend_spec g₂
    obtain ⟨p, r, q, h1, h2, _, hpq_eq⟩ :=
      exists_split_reduce_append (FreeGroup.isReduced_toWord (x := g₁⁻¹))
        (FreeGroup.isReduced_toWord (x := g₂))
    have hprod_word : (g₁⁻¹ * g₂).toWord = p ++ q := by
      rw [← FreeGroup.mk_toWord (x := g₁⁻¹), ← FreeGroup.mk_toWord (x := g₂), FreeGroup.mul_mk,
        FreeGroup.toWord_mk, hpq_eq]
    rw [h1, PartialDFA.evalFrom_append, Option.bind_eq_some_iff] at hev₁
    obtain ⟨m, hp, hr⟩ := hev₁
    have hg₂_inv : g₂⁻¹.toWord = FreeGroup.invRev q ++ r := by
      rw [FreeGroup.toWord_inv, h2, FreeGroup.invRev_append, FreeGroup.invRev_invRev]
    rw [heq, mem_reversibleCoreSubgroup_iff, hprod_word, PartialDFA.evalFrom_append, hp,
      Option.bind_some]
    constructor
    · intro hmq
      have hinv_q := M.evalFrom_invRev_of_reversible hrev hmq
      have hev₂' : M.evalFrom M.start g₂⁻¹.toWord = some (endpoint g₁) := by
        rw [hg₂_inv, PartialDFA.evalFrom_append, hinv_q, Option.bind_some, hr]
      exact Option.some.inj (hev₂'.symm.trans hev₂)
    · intro hend_eq
      rw [← hend_eq, hg₂_inv, PartialDFA.evalFrom_append, Option.bind_eq_some_iff] at hev₂
      obtain ⟨m', hinv_q, hr'⟩ := hev₂
      have hm_eq : m' = m := Option.some.inj
        ((M.evalFrom_invRev_of_reversible hrev hr').symm.trans
          (M.evalFrom_invRev_of_reversible hrev hr))
      subst hm_eq
      have hq := M.evalFrom_invRev_of_reversible hrev hinv_q
      rwa [FreeGroup.invRev_invRev] at hq
  let φ : FreeGroup α ⧸ H → Fin k :=
    Quotient.lift endpoint fun g₁ g₂ hrel ↦
      (hrel_iff g₁ g₂).mp (QuotientGroup.leftRel_apply.mp hrel)
  let ψ : Fin k → FreeGroup α ⧸ H :=
    fun v ↦ QuotientGroup.mk (FreeGroup.mk (treeWord v))⁻¹
  have hleft : Function.LeftInverse ψ φ := by
    intro x
    refine Quotient.inductionOn' x fun g ↦ ?_
    apply QuotientGroup.eq.mpr
    rw [hrel_iff]
    dsimp only [φ, ψ]
    change endpoint (FreeGroup.mk (treeWord (endpoint g)))⁻¹ = endpoint g
    exact Option.some.inj ((hend_spec _).symm.trans (by
      rw [inv_inv, FreeGroup.toWord_mk, (htred (endpoint g)).reduce_eq]
      exact hteval (endpoint g)))
  have hright : Function.RightInverse ψ φ := by
    intro v
    dsimp only [φ, ψ]
    change endpoint (FreeGroup.mk (treeWord v))⁻¹ = v
    exact Option.some.inj ((hend_spec _).symm.trans (by
      rw [inv_inv, FreeGroup.toWord_mk, (htred v).reduce_eq]
      exact hteval v))
  rw [Subgroup.index, Nat.card_congr ⟨φ, ψ, hleft, hright⟩, Nat.card_fin]

/-- If `M` is total and reversible and every generator of `H` loops at every vertex `v`, then `H`
is a normal subgroup. -/
theorem normal_of_generators_fix_all_vertices {α V : Type*} [DecidableEq α]
    {S : Set (FreeGroup α)} {H : Subgroup (FreeGroup α)} (hH : H = Subgroup.closure S)
    (M : PartialDFA (α × Bool) V)
    (hrev : ∀ u v x, M.step u x = some v ↔ M.step v (x.1, !x.2) = some u)
    (heq : H = reversibleCoreSubgroup M hrev)
    (htot : ∀ (u : V) (x : α × Bool), (M.step u x).isSome)
    (hfix : ∀ g ∈ S, ∀ u : V, M.evalFrom u g.toWord = some u) :
    H.Normal := by
  have heval_tot : ∀ (u : V) (w : List (α × Bool)), (M.evalFrom u w).isSome := by
    intro u w
    induction w generalizing u with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (htot u x)
      rw [PartialDFA.evalFrom_cons, hm, Option.bind_some]; exact ih m
  let perm (g : FreeGroup α) (u : V) : V :=
    (M.evalFrom u g.toWord).get (heval_tot u g.toWord)
  have hperm_spec : ∀ g u, M.evalFrom u g.toWord = some (perm g u) :=
    fun _ _ ↦ (Option.some_get _).symm
  have hperm_one : ∀ u, perm 1 u = u := fun u ↦
    Option.some.inj ((hperm_spec 1 u).symm.trans (by simp))
  have hperm_mul : ∀ g₁ g₂ u, perm (g₁ * g₂) u = perm g₂ (perm g₁ u) := by
    intro g₁ g₂ u
    obtain ⟨p, r, q, h1, h2, _, hpq_eq⟩ :=
      exists_split_reduce_append (FreeGroup.isReduced_toWord (x := g₁))
        (FreeGroup.isReduced_toWord (x := g₂))
    have hprod : (g₁ * g₂).toWord = p ++ q := by
      rw [← FreeGroup.mk_toWord (x := g₁), ← FreeGroup.mk_toWord (x := g₂), FreeGroup.mul_mk,
        FreeGroup.toWord_mk, hpq_eq]
    have he₁ := hperm_spec g₁ u
    have he₂ := hperm_spec g₂ (perm g₁ u)
    rw [h1, PartialDFA.evalFrom_append, Option.bind_eq_some_iff] at he₁
    obtain ⟨m, hp, hr⟩ := he₁
    rw [h2, PartialDFA.evalFrom_append, M.evalFrom_invRev_of_reversible hrev hr,
      Option.bind_some] at he₂
    exact Option.some.inj ((hperm_spec (g₁ * g₂) u).symm.trans (by
      rw [hprod, PartialDFA.evalFrom_append, hp, Option.bind_some]; exact he₂))
  let fixSub : Subgroup (FreeGroup α) := {
    carrier := {g | ∀ u : V, perm g u = u}
    one_mem' := hperm_one
    mul_mem' := fun {g₁ g₂} hg₁ hg₂ u ↦ by
      change perm (g₁ * g₂) u = u
      rw [hperm_mul, hg₁ u, hg₂ u]
    inv_mem' := fun {g} hg u ↦ by
      have hm := hperm_mul g⁻¹ g u
      rw [inv_mul_cancel, hperm_one, hg (perm g⁻¹ u)] at hm
      exact hm.symm }
  have hle_fix : H ≤ fixSub := by
    rw [hH, Subgroup.closure_le]
    intro g hg u
    exact Option.some.inj ((hperm_spec g u).symm.trans (hfix g hg u))
  refine ⟨fun h hh k ↦ ?_⟩
  have hfix_h : ∀ u : V, perm h u = u := hle_fix hh
  have hconj : perm (k * h * k⁻¹) M.start = M.start := by
    rw [hperm_mul, hperm_mul, hfix_h, ← hperm_mul, mul_inv_cancel, hperm_one]
  rw [heq, mem_reversibleCoreSubgroup_iff, hperm_spec, hconj]

/-- If a cyclically reduced word `u` evaluates to `none` from `M.start` in a reversible core `M`
for `H`, then `FreeGroup α ⧸ H` is infinite and `H.index = 0`. -/
theorem index_eq_zero_of_cyclicallyReduced_none {α V : Type*} [DecidableEq α]
    {H : Subgroup (FreeGroup α)} (M : PartialDFA (α × Bool) V)
    (hrev : ∀ u v x, M.step u x = some v ↔ M.step v (x.1, !x.2) = some u)
    (heq : H = reversibleCoreSubgroup M hrev)
    {u : List (α × Bool)} (hcr : FreeGroup.IsCyclicallyReduced u)
    (hev : M.evalFrom M.start u = none) :
    Infinite (FreeGroup α ⧸ H) ∧ H.index = 0 := by
  let g₀ : FreeGroup α := FreeGroup.mk u
  have hmk_rep : ∀ n : ℕ, g₀ ^ n = FreeGroup.mk ((List.replicate n u).flatten) := by
    intro n
    induction n with
    | zero => simp [← FreeGroup.one_eq_mk]
    | succ n ih =>
      rw [pow_succ', List.replicate_succ, List.flatten_cons, ← FreeGroup.mul_mk, ← ih]
  have hpow_not_mem : ∀ m : ℕ, g₀ ^ (m + 1) ∉ H := by
    intro m hmem
    rw [heq, mem_reversibleCoreSubgroup_iff] at hmem
    have hred : FreeGroup.IsReduced ((List.replicate (m + 1) u).flatten) :=
      (hcr.flatten_replicate (m + 1)).isReduced
    have hword : (g₀ ^ (m + 1)).toWord = u ++ (List.replicate m u).flatten := by
      rw [hmk_rep (m + 1), FreeGroup.toWord_mk, hred.reduce_eq, List.replicate_succ,
        List.flatten_cons]
    rw [hword, PartialDFA.evalFrom_append, hev, Option.bind_none] at hmem
    simp at hmem
  have hinj : Function.Injective (fun n : ℕ ↦ (QuotientGroup.mk (g₀ ^ n) : FreeGroup α ⧸ H)) := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exfalso
      have hmem : (g₀ ^ i)⁻¹ * g₀ ^ j ∈ H := QuotientGroup.eq.mp hij
      have hj : j = i + (j - i - 1 + 1) := by omega
      rw [hj, pow_add, inv_mul_cancel_left] at hmem
      exact hpow_not_mem (j - i - 1) hmem
    · rfl
    · exfalso
      have hmem : (g₀ ^ j)⁻¹ * g₀ ^ i ∈ H := QuotientGroup.eq.mp hij.symm
      have hi : i = j + (i - j - 1 + 1) := by omega
      rw [hi, pow_add, inv_mul_cancel_left] at hmem
      exact hpow_not_mem (i - j - 1) hmem
  have hinf : Infinite (FreeGroup α ⧸ H) := Infinite.of_injective _ hinj
  exact ⟨hinf, by rw [Subgroup.index]; exact Nat.card_eq_zero_of_infinite⟩

end ReversibleCoreCriteria

/-! ### 2. Minimal Partial DFA Isomorphism and Finite Core Automaton Models -/

section MinimalPartialDFAAndModels

/-- Uniqueness of minimal partial DFAs: any two minimal partial DFAs recognizing the same language
are canonically isomorphic via an equivalence preserving `start`, `accept`, and `step`. -/
noncomputable def PartialDFA.isoOfMinimal {α Q₁ Q₂ : Type*}
    {M₁ : PartialDFA α Q₁} {M₂ : PartialDFA α Q₂}
    (hmin₁ : M₁.IsMinimalPartialDFA) (hmin₂ : M₂.IsMinimalPartialDFA)
    (hlang : M₁.toNFA.accepts = M₂.toNFA.accepts) :
    {e : Q₁ ≃ Q₂ // e M₁.start = M₂.start ∧
      (∀ q : Q₁, e q ∈ M₂.accept ↔ q ∈ M₁.accept) ∧
      ∀ (q : Q₁) (a : α), (M₁.step q a).map e = M₂.step (e q) a} := by
  classical
  obtain ⟨hr₁, hcr₁, hd₁⟩ := (PartialDFA.isMinimalPartialDFA_def M₁).mp hmin₁
  obtain ⟨hr₂, hcr₂, hd₂⟩ := (PartialDFA.isMinimalPartialDFA_def M₂).mp hmin₂
  let fut₁ (q : Q₁) (w : List α) : Prop := ∃ t ∈ M₁.accept, M₁.evalFrom q w = some t
  let fut₂ (q : Q₂) (w : List α) : Prop := ∃ t ∈ M₂.accept, M₂.evalFrom q w = some t
  have hacc_iff : ∀ w : List α, fut₁ M₁.start w ↔ fut₂ M₂.start w := by
    intro w
    have hw := congrArg (w ∈ ·) hlang
    simpa only [NFA.mem_accepts, PartialDFA.toNFA_start, PartialDFA.toNFA_evalFrom_singleton,
      PartialDFA.toNFA_accept, Set.mem_ofPred_eq, eq_iff_iff] using hw
  have hex₁₂ : ∀ q₁ : Q₁, ∃ q₂ : Q₂, ∀ w : List α, fut₂ q₂ w ↔ fut₁ q₁ w := by
    intro q₁
    obtain ⟨u, hu⟩ := hr₁ q₁
    obtain ⟨v, t₁, ht₁, hv⟩ := hcr₁ q₁
    have huv₁ : fut₁ M₁.start (u ++ v) := by
      refine ⟨t₁, ht₁, ?_⟩
      rw [PartialDFA.evalFrom_append, hu, Option.bind_some]; exact hv
    obtain ⟨_, _, huv₂⟩ := (hacc_iff (u ++ v)).mp huv₁
    rw [PartialDFA.evalFrom_append, Option.bind_eq_some_iff] at huv₂
    obtain ⟨q₂, hu₂, _⟩ := huv₂
    refine ⟨q₂, fun w ↦ ?_⟩
    have h1 : fut₁ q₁ w ↔ fut₁ M₁.start (u ++ w) := by
      dsimp only [fut₁]
      rw [PartialDFA.evalFrom_append, hu, Option.bind_some]
    have h2 : fut₂ q₂ w ↔ fut₂ M₂.start (u ++ w) := by
      dsimp only [fut₂]
      rw [PartialDFA.evalFrom_append, hu₂, Option.bind_some]
    rw [h1, h2, hacc_iff]
  have hex₂₁ : ∀ q₂ : Q₂, ∃ q₁ : Q₁, ∀ w : List α, fut₁ q₁ w ↔ fut₂ q₂ w := by
    intro q₂
    obtain ⟨u, hu⟩ := hr₂ q₂
    obtain ⟨v, t₂, ht₂, hv⟩ := hcr₂ q₂
    have huv₂ : fut₂ M₂.start (u ++ v) := by
      refine ⟨t₂, ht₂, ?_⟩
      rw [PartialDFA.evalFrom_append, hu, Option.bind_some]; exact hv
    obtain ⟨_, _, huv₁⟩ := (hacc_iff (u ++ v)).mpr huv₂
    rw [PartialDFA.evalFrom_append, Option.bind_eq_some_iff] at huv₁
    obtain ⟨q₁, hu₁, _⟩ := huv₁
    refine ⟨q₁, fun w ↦ ?_⟩
    have h1 : fut₁ q₁ w ↔ fut₁ M₁.start (u ++ w) := by
      dsimp only [fut₁]
      rw [PartialDFA.evalFrom_append, hu₁, Option.bind_some]
    have h2 : fut₂ q₂ w ↔ fut₂ M₂.start (u ++ w) := by
      dsimp only [fut₂]
      rw [PartialDFA.evalFrom_append, hu, Option.bind_some]
    rw [h1, h2, hacc_iff]
  let toF (q₁ : Q₁) : Q₂ := Classical.choose (hex₁₂ q₁)
  have htoF : ∀ (q₁ : Q₁) (w : List α), fut₂ (toF q₁) w ↔ fut₁ q₁ w :=
    fun q₁ ↦ Classical.choose_spec (hex₁₂ q₁)
  let invF (q₂ : Q₂) : Q₁ := Classical.choose (hex₂₁ q₂)
  have hinvF : ∀ (q₂ : Q₂) (w : List α), fut₁ (invF q₂) w ↔ fut₂ q₂ w :=
    fun q₂ ↦ Classical.choose_spec (hex₂₁ q₂)
  let e : Q₁ ≃ Q₂ := {
    toFun := toF
    invFun := invF
    left_inv := fun q₁ ↦ hd₁ _ _ fun w ↦ (hinvF (toF q₁) w).trans (htoF q₁ w)
    right_inv := fun q₂ ↦ hd₂ _ _ fun w ↦ (htoF (invF q₂) w).trans (hinvF q₂ w) }
  have he_start : e M₁.start = M₂.start :=
    hd₂ _ _ fun w ↦ (htoF M₁.start w).trans (hacc_iff w)
  have he_acc : ∀ q : Q₁, e q ∈ M₂.accept ↔ q ∈ M₁.accept := by
    intro q
    have hw := htoF q []
    dsimp only [fut₁, fut₂] at hw
    rw [PartialDFA.evalFrom_nil, PartialDFA.evalFrom_nil] at hw
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨t, ht, heq⟩ := hw.mp ⟨_, h, rfl⟩
      have h1 : q = t := Option.some.inj heq
      rwa [h1]
    · obtain ⟨t, ht, heq⟩ := hw.mpr ⟨_, h, rfl⟩
      have h1 : toF q = t := Option.some.inj heq
      change toF q ∈ M₂.accept
      rwa [h1]
  have he_step : ∀ (q : Q₁) (a : α), (M₁.step q a).map e = M₂.step (e q) a := by
    intro q a
    cases hs₁ : M₁.step q a with
    | none =>
      rw [Option.map_none]
      cases hs₂ : M₂.step (e q) a with
      | none => rfl
      | some r₂ =>
        exfalso
        obtain ⟨v, t₂, ht₂, hv⟩ := hcr₂ r₂
        have hf₂ : fut₂ (e q) (a :: v) := by
          refine ⟨t₂, ht₂, ?_⟩
          rw [PartialDFA.evalFrom_cons, hs₂, Option.bind_some]; exact hv
        obtain ⟨_, _, hf₁⟩ := (htoF q (a :: v)).mp hf₂
        rw [PartialDFA.evalFrom_cons, hs₁, Option.bind_none] at hf₁
        simp at hf₁
    | some r₁ =>
      rw [Option.map_some]
      obtain ⟨v, t₁, ht₁, hv⟩ := hcr₁ r₁
      have hf₁ : fut₁ q (a :: v) := by
        refine ⟨t₁, ht₁, ?_⟩
        rw [PartialDFA.evalFrom_cons, hs₁, Option.bind_some]; exact hv
      obtain ⟨_, _, hf₂⟩ := (htoF q (a :: v)).mpr hf₁
      rw [PartialDFA.evalFrom_cons, Option.bind_eq_some_iff] at hf₂
      obtain ⟨r₂, hs₂, _⟩ := hf₂
      change M₂.step (e q) a = some r₂ at hs₂
      rw [hs₂, Option.some.injEq]
      refine hd₂ _ _ fun w ↦ ?_
      have hw := htoF q (a :: w)
      dsimp only [fut₁, fut₂] at hw
      rw [PartialDFA.evalFrom_cons, PartialDFA.evalFrom_cons, hs₁, Option.bind_some,
        show M₂.step (toF q) a = some r₂ from hs₂, Option.bind_some] at hw
      exact (htoF r₁ w).trans hw.symm
  exact ⟨e, he_start, he_acc, he_step⟩

/-- Concrete finite model of $\mathcal{D}_H$ built from a finite core `C : PartialDFA _ (Fin k)` and
an explicit state table `statePair : Fin (d + 1) → Option (Fin k × (Fin m × Bool))`. -/
@[expose]
def coreDModel {m k d : ℕ} (C : PartialDFA (Fin m × Bool) (Fin k))
    (statePair : Fin (d + 1) → Option (Fin k × (Fin m × Bool))) :
    PartialDFA (Fin m × Bool) (Fin (d + 1)) where
  start := 0
  accept := {q | match statePair q with | none => True | some (v, _) => v.val = 0}
  step q x :=
    match statePair q with
    | none =>
      (C.step C.start x).bind fun v' ↦
        (List.finRange (d + 1)).find? fun r ↦ statePair r == some (v', x)
    | some (v, prev) =>
      if x = (prev.1, !prev.2) then none
      else (C.step v x).bind fun v' ↦
        (List.finRange (d + 1)).find? fun r ↦ statePair r == some (v', x)

/-- Boolean acceptance predicate for `coreDModel` (for kernel `decide` witnesses). -/
@[expose]
def coreDModelAccBool {m k d : ℕ} (C : PartialDFA (Fin m × Bool) (Fin k))
    (statePair : Fin (d + 1) → Option (Fin k × (Fin m × Bool)))
    (q : Fin (d + 1)) (w : List (Fin m × Bool)) : Bool :=
  match (coreDModel C statePair).evalFrom q w with
  | none => false
  | some t => match statePair t with | none => true | some (v, _) => decide (v.val = 0)

theorem coreDModelAccBool_eq_true_iff {m k d : ℕ} (C : PartialDFA (Fin m × Bool) (Fin k))
    (statePair : Fin (d + 1) → Option (Fin k × (Fin m × Bool)))
    (q : Fin (d + 1)) (w : List (Fin m × Bool)) :
    coreDModelAccBool C statePair q w = true ↔
      ∃ t ∈ (coreDModel C statePair).accept, (coreDModel C statePair).evalFrom q w = some t := by
  dsimp only [coreDModelAccBool]
  cases hev : (coreDModel C statePair).evalFrom q w with
  | none => simp
  | some t =>
    dsimp only
    constructor
    · intro h
      refine ⟨t, ?_, rfl⟩
      dsimp only [coreDModel]
      rw [Set.mem_ofPred_eq]
      cases hsp : statePair t with
      | none => trivial
      | some vp => rcases vp with ⟨v, _⟩; rw [hsp] at h; exact of_decide_eq_true h
    · rintro ⟨t', ht', heq⟩
      have hteq : t' = t := Option.some.inj heq.symm
      subst hteq
      dsimp only [coreDModel] at ht'
      rw [Set.mem_ofPred_eq] at ht'
      cases hsp : statePair t' with
      | none => rfl
      | some vp => rcases vp with ⟨v, _⟩; rw [hsp] at ht'; exact decide_eq_true ht'

theorem mem_coreDModel_accept_iff {m k d : ℕ} (C : PartialDFA (Fin m × Bool) (Fin k))
    (statePair : Fin (d + 1) → Option (Fin k × (Fin m × Bool))) (q : Fin (d + 1)) :
    q ∈ (coreDModel C statePair).accept ↔
      coreDModelAccBool C statePair q [] = true := by
  rw [coreDModelAccBool_eq_true_iff]
  simp

/-- Language of `coreDModel C statePair` equals reduced words accepted at `0` in `C`. -/
theorem coreDModel_accepts_eq {m k d : ℕ} {H : Subgroup (FreeGroup (Fin m))}
    (C : PartialDFA (Fin m × Bool) (Fin (k + 1)))
    (statePair : Fin (d + 1) → Option (Fin (k + 1) × (Fin m × Bool)))
    (hc0 : C.start = 0)
    (hlng : ∀ w : List (Fin m × Bool),
      w ∈ subgroupLanguage H ↔ FreeGroup.IsReduced w ∧ C.evalFrom C.start w = some C.start)
    (hsp0 : statePair 0 = none)
    (hidx : ∀ (u v : Fin (k + 1)) (x : Fin m × Bool),
      C.step u x = some v → ∃ r : Fin (d + 1), statePair r = some (v, x)) :
    (coreDModel C statePair).toNFA.accepts = subgroupLanguage H := by
  let D := coreDModel C statePair
  have hfind : ∀ (v : Fin (k + 1)) (x : Fin m × Bool),
      (∃ r : Fin (d + 1), statePair r = some (v, x)) →
      ∃ r : Fin (d + 1),
        ((List.finRange (d + 1)).find? fun s ↦ statePair s == some (v, x)) = some r ∧
          statePair r = some (v, x) := by
    intro v x ⟨r₀, hr₀⟩
    have his : ((List.finRange (d + 1)).find? fun s ↦ statePair s == some (v, x)).isSome :=
      List.find?_isSome.mpr ⟨r₀, List.mem_finRange r₀, beq_iff_eq.mpr hr₀⟩
    obtain ⟨r, hr_eq⟩ := Option.isSome_iff_exists.mp his
    have hpred := List.find?_some (p := fun s ↦ statePair s == some (v, x)) hr_eq
    exact ⟨r, hr_eq, beq_iff_eq.mp hpred⟩
  have hpair_eval : ∀ (w : List (Fin m × Bool)) (q : Fin (d + 1))
      (v : Fin (k + 1)) (prev : Fin m × Bool),
      statePair q = some (v, prev) →
      ((∃ t ∈ D.accept, D.evalFrom q w = some t) ↔
        FreeGroup.IsReduced (prev :: w) ∧ C.evalFrom v w = some 0) := by
    intro w
    induction w with
    | nil =>
      intro q v prev hq
      dsimp only [D]
      rw [PartialDFA.evalFrom_nil, PartialDFA.evalFrom_nil]
      have hsing : FreeGroup.IsReduced [prev] := by simp [FreeGroup.IsReduced]
      constructor
      · rintro ⟨t, ht, hqt⟩
        have hqt' : t = q := Option.some.inj hqt.symm
        subst hqt'
        dsimp only [coreDModel] at ht
        rw [Set.mem_ofPred_eq, hq] at ht
        exact ⟨hsing, congrArg some (Fin.ext ht)⟩
      · rintro ⟨_, hv0⟩
        refine ⟨q, ?_, rfl⟩
        dsimp only [coreDModel]
        rw [Set.mem_ofPred_eq, hq, Option.some.inj hv0]
        rfl
    | cons x xs ih =>
      intro q v prev hq
      have hstepD : D.step q x =
          if x = (prev.1, !prev.2) then none
          else (C.step v x).bind fun v' ↦
            (List.finRange (d + 1)).find? fun r ↦ statePair r == some (v', x) := by
        dsimp only [D, coreDModel]; rw [hq]
      by_cases hinv : x = (prev.1, !prev.2)
      · subst hinv
        have hnot_red : ¬ FreeGroup.IsReduced (prev :: (prev.1, !prev.2) :: xs) := by
          rw [FreeGroup.isReduced_cons_cons]; simp
        rw [PartialDFA.evalFrom_cons, hstepD, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          Option.bind_none]
        exact ⟨fun ⟨_, _, h⟩ ↦ by simp at h, fun ⟨hr, _⟩ ↦ absurd hr hnot_red⟩
      · have hpair_ok : prev.1 = x.1 → prev.2 = x.2 := by
          intro h1; rcases prev with ⟨p1, p2⟩; rcases x with ⟨x1, x2⟩
          cases p2 <;> cases x2 <;> simp_all
        rw [PartialDFA.evalFrom_cons, hstepD, ite_eq_right_iff.mpr (fun h ↦ absurd h hinv),
          PartialDFA.evalFrom_cons, FreeGroup.isReduced_cons_cons]
        cases hcs : C.step v x with
        | none =>
          simp only [Option.bind_none, reduceCtorEq, exists_false, and_false]
        | some v' =>
          obtain ⟨r, hr_find, hr_sp⟩ := hfind v' x (hidx v v' x hcs)
          rw [Option.bind_some, hr_find, Option.bind_some, Option.bind_some, ih r v' x hr_sp]
          exact ⟨fun ⟨hr, he⟩ ↦ ⟨⟨hpair_ok, hr⟩, he⟩, fun ⟨⟨_, hr⟩, he⟩ ↦ ⟨hr, he⟩⟩
  ext w
  rw [NFA.mem_accepts, PartialDFA.toNFA_start, PartialDFA.toNFA_evalFrom_singleton,
    PartialDFA.toNFA_accept, hlng, hc0]
  change (∃ t ∈ D.accept, D.evalFrom 0 w = some t) ↔
    FreeGroup.IsReduced w ∧ C.evalFrom 0 w = some 0
  cases w with
  | nil =>
    rw [PartialDFA.evalFrom_nil, PartialDFA.evalFrom_nil]
    refine ⟨fun _ ↦ ⟨FreeGroup.IsReduced.nil, rfl⟩, fun _ ↦ ⟨0, ?_, rfl⟩⟩
    dsimp only [D, coreDModel]
    rw [Set.mem_ofPred_eq, hsp0]
    trivial
  | cons x xs =>
    have hstep0 : D.step 0 x =
        (C.step 0 x).bind fun v' ↦
          (List.finRange (d + 1)).find? fun r ↦ statePair r == some (v', x) := by
      dsimp only [D, coreDModel]; rw [hsp0, hc0]
    rw [PartialDFA.evalFrom_cons, hstep0, PartialDFA.evalFrom_cons]
    cases hcs : C.step 0 x with
    | none => simp
    | some v' =>
      obtain ⟨r, hr_find, hr_sp⟩ := hfind v' x (hidx 0 v' x hcs)
      rw [Option.bind_some, hr_find, Option.bind_some, Option.bind_some]
      exact hpair_eval xs r v' x hr_sp

/-- Minimality criterion for `coreDModel` via computable reachability, co-reachability, and a finite
list of separating words. -/
theorem coreDModel_isMinimal {m k d : ℕ} (C : PartialDFA (Fin m × Bool) (Fin k))
    (statePair : Fin (d + 1) → Option (Fin k × (Fin m × Bool)))
    (reachW : Fin (d + 1) → List (Fin m × Bool))
    (coReachW : Fin (d + 1) → List (Fin m × Bool))
    (sepWords : List (List (Fin m × Bool)))
    (hreach : ∀ q : Fin (d + 1), (coreDModel C statePair).evalFrom 0 (reachW q) = some q)
    (hcoreach : ∀ q : Fin (d + 1), coreDModelAccBool C statePair q (coReachW q) = true)
    (hsep : ∀ q₁ q₂ : Fin (d + 1), q₁ ≠ q₂ →
      ∃ w ∈ sepWords, coreDModelAccBool C statePair q₁ w ≠ coreDModelAccBool C statePair q₂ w) :
    (coreDModel C statePair).IsMinimalPartialDFA := by
  rw [PartialDFA.isMinimalPartialDFA_def]
  refine ⟨fun q ↦ ⟨reachW q, hreach q⟩, fun q ↦
    ⟨coReachW q, (coreDModelAccBool_eq_true_iff C statePair q (coReachW q)).mp (hcoreach q)⟩,
    fun q₁ q₂ hfut ↦ ?_⟩
  by_contra hne
  obtain ⟨w, _, hw_ne⟩ := hsep q₁ q₂ hne
  apply hw_ne
  rw [Bool.eq_iff_iff, coreDModelAccBool_eq_true_iff, coreDModelAccBool_eq_true_iff]
  exact hfut w

/-- Adjacency matrix isomorphism induced by a `PartialDFA` isomorphism. -/
theorem nfaAdjMatrixInt_reindex_of_iso {α Q₁ Q₂ : Type*} [Fintype α]
    {M₁ : PartialDFA α Q₁} {M₂ : PartialDFA α Q₂} (e : Q₁ ≃ Q₂)
    (hstep : ∀ (q : Q₁) (a : α), (M₁.step q a).map e = M₂.step (e q) a) :
    Matrix.reindex e e (nfaAdjMatrixInt M₁.toNFA) = nfaAdjMatrixInt M₂.toNFA := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, nfaAdjMatrixInt_apply, nfaAdjMatrixInt_apply]
  congr 1
  rw [nfaAdjMatrixNat_apply, nfaAdjMatrixNat_apply]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ ?_)
  have hs := hstep (e.symm i) a
  rw [e.apply_symm_apply] at hs
  rw [PartialDFA.mem_toNFA_step, PartialDFA.mem_toNFA_step, ← hs]
  cases M₁.step (e.symm i) a with
  | none => simp
  | some r =>
    simp only [Option.map_some, Option.some.injEq]
    exact ⟨fun hr ↦ by rw [hr, e.apply_symm_apply], fun hr ↦ by rw [← hr, e.symm_apply_apply]⟩

/-- Computable entry characterization of `nfaAdjMatrixInt M.toNFA` on `Fin m × Bool` and `Fin n`. -/
theorem nfaAdjMatrixInt_partialDFA_eq {m n : ℕ}
    (M : PartialDFA (Fin m × Bool) (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i j : Fin n,
      ((((List.finRange m).map (·, true) ++ (List.finRange m).map (·, false)).countP
        fun x ↦ M.step i x == some j : ℕ) : ℤ) = Matrix.of.symm A i j) :
    nfaAdjMatrixInt M.toNFA = A := by
  let L : List (Fin m × Bool) :=
    (List.finRange m).map (·, true) ++ (List.finRange m).map (·, false)
  have hmem : ∀ x : Fin m × Bool, x ∈ L := by
    rintro ⟨a, _ | _⟩ <;> simp [L, List.mem_finRange]
  have hnodup : L.Nodup := by
    refine List.nodup_append.mpr ⟨(List.nodup_finRange m).map fun _ _ h1 ↦ (Prod.mk.inj h1).1,
      (List.nodup_finRange m).map fun _ _ h1 ↦ (Prod.mk.inj h1).1, ?_⟩
    intro x hx1 y hy2 hxy
    subst hxy
    simp only [List.mem_map, List.mem_finRange, true_and] at hx1 hy2
    obtain ⟨a, ha⟩ := hx1
    obtain ⟨b, hb⟩ := hy2
    exact Bool.noConfusion (Prod.mk.inj (ha.trans hb.symm)).2
  ext i j
  change nfaAdjMatrixInt M.toNFA i j = Matrix.of.symm A i j
  rw [← h i j, nfaAdjMatrixInt_apply, nfaAdjMatrixNat_apply]
  congr 1
  let p : Fin m × Bool → Bool := fun x ↦ M.step i x == some j
  let s : Finset (Fin m × Bool) := (L.filter p).toFinset
  have heq : ∀ x : Fin m × Bool, j ∈ M.toNFA.step i x ↔ x ∈ s := by
    intro x
    rw [PartialDFA.mem_toNFA_step]
    simp only [s, List.mem_toFinset, List.mem_filter, p, beq_iff_eq]
    exact ⟨fun hx ↦ ⟨hmem x, hx⟩, fun hx ↦ hx.2⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight heq), Nat.card_eq_fintype_card, Fintype.card_coe]
  dsimp only [s]
  rw [List.toFinset_card_of_nodup (hnodup.filter p), ← List.countP_eq_length_filter]

/-- Restricting a `CoreDState H ≃ Fin (d + 1)` isomorphism (sending `mk_start` to `0`) yields an
equivalence `CoreDHatState H ≃ Fin d` intertwining `hatDNFA H` with states `1..d`. -/
noncomputable def coreDHatEquivOfCoreDIso {α : Type*}
    {H : Subgroup (FreeGroup α)} {d : ℕ}
    (e : CoreDState H ≃ Fin (d + 1)) (he0 : e (CoreDState.mk_start H) = 0) :
    {eHat : CoreDHatState H ≃ Fin d //
      ∀ q : CoreDHatState H, (eHat q).succ = e q.toCoreDState} := by
  classical
  have _ : Finite (CoreDState H) := Finite.of_equiv (Fin (d + 1)) e.symm
  have _ : Finite (Unit ⊕ H.subgroupGraph.graph.E) :=
    Finite.of_equiv (CoreDState H) (coreDStateEquivSumUnitDart H)
  have _ : Finite H.subgroupGraph.graph.E :=
    Finite.of_injective (Sum.inr : H.subgroupGraph.graph.E → Unit ⊕ H.subgroupGraph.graph.E)
      Sum.inr_injective
  have _ : Finite (CoreDHatState H) :=
    Finite.of_equiv H.subgroupGraph.graph.E (coreDHatStateEquivDart H).symm
  let _ : Fintype (CoreDHatState H) := Fintype.ofFinite (CoreDHatState H)
  have hcardD : Nat.card (CoreDState H) = d + 1 := by
    rw [Nat.card_congr e, Nat.card_fin]
  have hcardE : Nat.card H.subgroupGraph.graph.E = d := by
    rw [Nat.card_congr (coreDStateEquivSumUnitDart H), Nat.card_sum, Nat.card_unique] at hcardD
    omega
  have hcardHat : Fintype.card (CoreDHatState H) = d := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (coreDHatStateEquivDart H), hcardE]
  have hne0 : ∀ q : CoreDHatState H, e q.toCoreDState ≠ 0 := by
    intro q h0
    have heq := e.injective (h0.trans he0.symm)
    have hval := congrArg CoreDState.val heq
    rw [CoreDHatState.val_toCoreDState, CoreDState.val_mk_start] at hval
    simp at hval
  let f : CoreDHatState H → Fin d := fun q ↦ (e q.toCoreDState).pred (hne0 q)
  have hf_succ : ∀ q : CoreDHatState H, (f q).succ = e q.toCoreDState :=
    fun q ↦ Fin.succ_pred _ _
  have hf_inj : Function.Injective f := by
    intro q₁ q₂ h
    have hs := congrArg Fin.succ h
    rw [hf_succ, hf_succ] at hs
    exact CoreDHatState.toCoreDState_injective H (e.injective hs)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, hcardHat.trans (Fintype.card_fin d).symm⟩
  exact ⟨Equiv.ofBijective f hbij, hf_succ⟩

/-- From an isomorphism `CoreDState H ≃ Fin (d + 1)` onto `D` with `accept = {i | i.val < k + 1}`,
deduce `Nat.card (hatDNFA H).start = k` and the `(d × d)` adjacency matrix of `hatDNFA H`. -/
theorem hatDNFA_card_and_adj_of_coreDIso {α : Type*} [Fintype α] [DecidableEq α]
    {H : Subgroup (FreeGroup α)} {d k : ℕ} (hk : k ≤ d)
    {D : PartialDFA (α × Bool) (Fin (d + 1))}
    (e : CoreDState H ≃ Fin (d + 1))
    (_he0 : e (CoreDState.mk_start H) = 0)
    (heacc : ∀ q : CoreDState H, q ∈ (coreDPartialDFA H).accept ↔ (e q).val < k + 1)
    (hestep : ∀ (q : CoreDState H) (x : α × Bool),
      ((coreDPartialDFA H).step q x).map e = D.step (e q) x)
    (eHat : CoreDHatState H ≃ Fin d)
    (heHat : ∀ q : CoreDHatState H, (eHat q).succ = e q.toCoreDState) :
    Nat.card (hatDNFA H).start = k ∧
      ∀ q₁ q₂ : CoreDHatState H,
        nfaAdjMatrixNat (hatDNFA H) q₁ q₂ =
          nfaAdjMatrixNat D.toNFA (eHat q₁).succ (eHat q₂).succ := by
  have hstart_iff : ∀ q : CoreDHatState H, q ∈ (hatDNFA H).start ↔ (eHat q).val < k := by
    intro q
    have h1 : q ∈ (hatDNFA H).start ↔ q.toCoreDState ∈ (coreDPartialDFA H).accept := by
      rw [hatDNFA_start, Set.mem_ofPred_eq, mem_coreDPartialDFA_accept_iff,
        CoreDHatState.val_toCoreDState]
    rw [h1, heacc, ← heHat q, Fin.val_succ]
    omega
  have hcard : Nat.card (hatDNFA H).start = k := by
    let φ : (hatDNFA H).start ≃ Fin k := {
      toFun := fun ⟨q, hq⟩ ↦ ⟨(eHat q).val, (hstart_iff q).mp hq⟩
      invFun := fun i ↦ ⟨eHat.symm ⟨i.val, lt_of_lt_of_le i.isLt hk⟩,
        (hstart_iff _).mpr (by rw [eHat.apply_symm_apply]; exact i.isLt)⟩
      left_inv := fun ⟨q, _⟩ ↦ Subtype.ext (by dsimp only; exact eHat.symm_apply_apply q)
      right_inv := fun i ↦ Fin.ext (by simp) }
    rw [Nat.card_congr φ, Nat.card_fin]
  refine ⟨hcard, fun q₁ q₂ ↦ ?_⟩
  rw [nfaAdjMatrixNat_apply, nfaAdjMatrixNat_apply]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
  rw [mem_hatDNFA_step_iff_coreDPartialDFA_step, PartialDFA.mem_toNFA_step, heHat q₁, heHat q₂,
    ← hestep q₁.toCoreDState x]
  cases (coreDPartialDFA H).step q₁.toCoreDState x with
  | none => simp
  | some r => simp [e.injective.eq_iff]

/-- Transport `prop_cogrow_from_auto` along a state bijection `CoreDState H ≃ Fin (d + 1)`. -/
theorem ratCogrowthSeries_eq_walkMatrix_of_coreDIso {α : Type*} [Fintype α] [DecidableEq α]
    {H : Subgroup (FreeGroup α)} {d accBound : ℕ} {M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ}
    (e : CoreDState H ≃ Fin (d + 1))
    (he0 : e (CoreDState.mk_start H) = 0)
    (heacc : ∀ q : CoreDState H, q ∈ (coreDPartialDFA H).accept ↔ (e q).val < accBound)
    (heM : Matrix.reindex e e (nfaAdjMatrixInt (coreDNFA H)) = M) :
    ratCogrowthSeries H =
      (Pi.single (0 : Fin (d + 1)) 1 : Fin (d + 1) → PowerSeries ℚ) ⬝ᵥ
        (walkMatrix M *ᵥ fun i : Fin (d + 1) ↦ if i.val < accBound then 1 else 0) := by
  classical
  let _ : Fintype (CoreDState H) := Fintype.ofEquiv (Fin (d + 1)) e.symm
  let _ : DecidableEq (CoreDState H) := Equiv.decidableEq e
  have hpow : ∀ (n : ℕ) (q : CoreDState H),
      (nfaAdjMatrixInt (coreDNFA H) ^ n) (CoreDState.mk_start H) q =
        ((Matrix.reindex e e) (nfaAdjMatrixInt (coreDNFA H)) ^ n)
          (e (CoreDState.mk_start H)) (e q) := by
    intro n
    induction n with
    | zero => intro q; simp [Matrix.one_apply, e.injective.eq_iff]
    | succ n ih =>
      intro q
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [ih r]; simp
  rw [prop_cogrow_from_auto H]
  simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.mulVec, walkMatrix_apply]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hacc_q : (q.val.1 = H.subgroupGraph.base) ↔ (e q).val < accBound :=
    (mem_coreDPartialDFA_accept_iff H q).symm.trans (heacc q)
  have hw_q : walkSeries (nfaAdjMatrixInt (coreDNFA H)) (CoreDState.mk_start H) q =
      walkSeries M 0 (e q) := by
    ext n
    rw [coeff_walkSeries, coeff_walkSeries, ← heM, ← he0, hpow n q]
  by_cases h2 : (e q).val < accBound
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hacc_q.mpr h2) h,
      ite_eq_left_iff.mpr fun h ↦ absurd h2 h, mul_one, mul_one, hw_q]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hacc_q.mp h) h2,
      ite_eq_right_iff.mpr fun h ↦ absurd h h2, mul_zero, mul_zero]

end MinimalPartialDFAAndModels

/-! ### 3. Polynomial Rationality Certificates and Collatz–Wielandt Perron Bounds -/

section CertificatesAndPerron

/-- Convert a little-endian integer coefficient list `[c₀, c₁, ...]` to `Polynomial R`. -/
noncomputable def listToPoly (R : Type*) [Ring R] : List ℤ → Polynomial R
  | [] => 0
  | c :: cs => Polynomial.C (c : R) + Polynomial.X * listToPoly R cs

@[simp]
theorem listToPoly_nil (R : Type*) [Ring R] : listToPoly R [] = 0 := by rfl

@[simp]
theorem listToPoly_cons (R : Type*) [Ring R] (c : ℤ) (cs : List ℤ) :
    listToPoly R (c :: cs) = Polynomial.C (c : R) + Polynomial.X * listToPoly R cs := by rfl

/-- Step unfolding of `listToPoly` using integer ring casts `(c : Polynomial R)`. -/
theorem listToPoly_cons_eq (R : Type*) [Ring R] (c : ℤ) (cs : List ℤ) :
    listToPoly R (c :: cs) = (c : Polynomial R) + Polynomial.X * listToPoly R cs := by
  rw [listToPoly_cons, map_intCast]

/-- Coefficient formula for `listToPoly`. -/
theorem coeff_listToPoly (R : Type*) [Ring R] (cs : List ℤ) :
    ∀ d : ℕ, (listToPoly R cs).coeff d = (cs.getD d 0 : R) := by
  induction cs with
  | nil =>
    intro d
    rw [listToPoly, Polynomial.coeff_zero, List.getD_nil, Int.cast_zero]
  | cons c cs ih =>
    intro d
    cases d with
    | zero =>
      rw [listToPoly, Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
        add_zero]
      rfl
    | succ d =>
      rw [listToPoly, Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero d),
        Polynomial.coeff_X_mul, zero_add, ih d]
      rfl

private lemma list_getD_eq_zero_of_le {l : List ℤ} {d : ℕ} (h : l.length ≤ d) :
    l.getD d 0 = 0 := by
  simp [List.getD, List.getElem?_eq_none h]

/-- Determinant-free walk-matrix rationality certificate: verifying `(I - X M) V = Q f` on integer
coefficient lists proves `Q(X) * (i ⬝ᵥ (walkMatrix M *ᵥ f)) = V₀(X)` in `PowerSeries ℚ`. -/
theorem walkMatrix_rational_of_cert {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℤ)
    (accBound degBound : ℕ) (V : Fin n → List ℤ) (Q : List ℤ)
    (hlenV : ∀ i : Fin n, (V i).length ≤ degBound)
    (hlenQ : Q.length ≤ degBound + 1)
    (hc0 : ∀ i : Fin n, (V i).getD 0 0 = if i.val < accBound then Q.getD 0 0 else 0)
    (hcs : ∀ (i : Fin n) (d : Fin degBound),
      (V i).getD (d.val + 1) 0 - ∑ j : Fin n, M i j * (V j).getD d.val 0 =
        if i.val < accBound then Q.getD (d.val + 1) 0 else 0) :
    let s0 : Fin n := ⟨0, hn⟩
    let initVec : Fin n → PowerSeries ℚ := Pi.single s0 1
    let finalVec : Fin n → PowerSeries ℚ := fun i ↦ if i.val < accBound then 1 else 0
    ((listToPoly ℚ Q : Polynomial ℚ) : PowerSeries ℚ) *
        (initVec ⬝ᵥ (walkMatrix M *ᵥ finalVec)) =
      ((listToPoly ℚ (V s0) : Polynomial ℚ) : PowerSeries ℚ) := by
  intro s0 initVec finalVec
  let B : Matrix (Fin n) (Fin n) (PowerSeries ℚ) :=
    1 - (PowerSeries.X : PowerSeries ℚ) • M.map (algebraMap ℤ (PowerSeries ℚ))
  let Vs : Fin n → PowerSeries ℚ := fun i ↦ ((listToPoly ℚ (V i) : Polynomial ℚ) : PowerSeries ℚ)
  let Qs : PowerSeries ℚ := ((listToPoly ℚ Q : Polynomial ℚ) : PowerSeries ℚ)
  have hBVs : B *ᵥ Vs = Qs • finalVec := by
    ext i d
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, map_sum]
    have hterm : ∀ j : Fin n, B i j * Vs j =
        (if i = j then Vs j else 0) -
          PowerSeries.X * (PowerSeries.C (M i j : ℚ) * Vs j) := by
      intro j
      have hmap : algebraMap ℤ (PowerSeries ℚ) (M i j) = PowerSeries.C (M i j : ℚ) := by
        ext m; simp
      dsimp only [B]
      rw [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply, hmap,
        smul_eq_mul, sub_mul]
      split_ifs <;> ring
    simp_rw [hterm, map_sub, Finset.sum_sub_distrib]
    have hdiag : ∑ j : Fin n, (PowerSeries.coeff d) (if i = j then Vs j else 0) =
        ((V i).getD d 0 : ℚ) := by
      have h1 : ∀ j : Fin n, (PowerSeries.coeff d) (if i = j then Vs j else 0) =
          if i = j then (PowerSeries.coeff d) (Vs j) else 0 := by
        intro j; split_ifs <;> simp
      simp_rw [h1]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      dsimp only [Vs]
      rw [Polynomial.coeff_coe, coeff_listToPoly]
    rw [hdiag]
    have hrhs : (PowerSeries.coeff d) (Qs * finalVec i) =
        if i.val < accBound then (Q.getD d 0 : ℚ) else 0 := by
      dsimp only [finalVec, Qs]
      split_ifs with hi
      · rw [mul_one, Polynomial.coeff_coe, coeff_listToPoly]
      · rw [mul_zero, map_zero]
    rw [hrhs]
    cases d with
    | zero =>
      have h0 : ∑ x : Fin n,
          (PowerSeries.coeff 0) (PowerSeries.X * (PowerSeries.C (M i x : ℚ) * Vs x)) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X,
          zero_mul]
      rw [h0, sub_zero]
      exact_mod_cast hc0 i
    | succ m =>
      have hm_sum : ∑ x : Fin n,
          (PowerSeries.coeff (m + 1)) (PowerSeries.X * (PowerSeries.C (M i x : ℚ) * Vs x)) =
            ∑ x : Fin n, (M i x : ℚ) * ((V x).getD m 0 : ℚ) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
        dsimp only [Vs]
        rw [Polynomial.coeff_coe, coeff_listToPoly]
      rw [hm_sum]
      by_cases hm : m < degBound
      · have hstep := congrArg (Int.cast (R := ℚ)) (hcs i ⟨m, hm⟩)
        push_cast at hstep
        simpa [apply_ite (Int.cast (R := ℚ))] using hstep
      · have hge : degBound ≤ m := not_lt.mp hm
        have hVi0 : (V i).getD (m + 1) 0 = 0 :=
          list_getD_eq_zero_of_le (le_trans (hlenV i) (by omega))
        have hVj0 : ∀ x : Fin n, (V x).getD m 0 = 0 :=
          fun x ↦ list_getD_eq_zero_of_le (le_trans (hlenV x) hge)
        have hQ0 : Q.getD (m + 1) 0 = 0 :=
          list_getD_eq_zero_of_le (le_trans hlenQ (Nat.succ_le_succ hge))
        rw [hVi0, hQ0]
        simp_rw [hVj0]
        simp
  have hmul := congrArg (walkMatrix M *ᵥ ·) hBVs
  rw [Matrix.mulVec_mulVec, walkMatrix_mul_one_sub_X_smul M, Matrix.one_mulVec,
    Matrix.mulVec_smul] at hmul
  have hs0 := congrFun hmul s0
  rw [Pi.smul_apply, smul_eq_mul] at hs0
  have hdot : initVec ⬝ᵥ (walkMatrix M *ᵥ finalVec) = (walkMatrix M *ᵥ finalVec) s0 := by
    rw [dotProduct, Fintype.sum_eq_single s0]
    · simp [initVec]
    · intro x hx; simp [initVec, Pi.single_eq_of_ne hx]
  rw [hdot, ← hs0]

/-- Strict two-sided Collatz–Wielandt bounds for the Perron root of a finite irreducible
nonnegative matrix `A`. -/
theorem perronRoot_mem_Ioo_of_mulVec_bounds {Q : Type*} [Fintype Q] [Nonempty Q]
    {A : Matrix Q Q ℝ} (hA_nn : ∀ i j, 0 ≤ A i j) (hirr : A.IsIrreducible)
    {u : Q → ℝ} (hu : ∀ i, 0 < u i) {α β : ℝ}
    (hlow : ∀ i, α * u i < (A *ᵥ u) i) (hhigh : ∀ i, (A *ᵥ u) i < β * u i) :
    α < A.perronRoot ∧ A.perronRoot < β := by
  classical
  have hAT_nn : ∀ i j, 0 ≤ Aᵀ i j := fun i j ↦ hA_nn j i
  have hpow_transpose : ∀ k : ℕ, Aᵀ ^ k = (A ^ k)ᵀ := by
    intro k
    induction k with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, pow_succ', ← Matrix.transpose_mul]
  have hirr_T : Aᵀ.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hAT_nn]
    have hirr' := (Matrix.isIrreducible_iff_exists_pow_pos hA_nn).mp hirr
    intro i j
    obtain ⟨k, hk, hpos⟩ := hirr' j i
    refine ⟨k, hk, ?_⟩
    rwa [hpow_transpose k, Matrix.transpose_apply]
  obtain ⟨ρ, hρ, v, hv, hAv⟩ := hirr.exists_mulVec_eq_smul
  have hroot : A.perronRoot = ρ := Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr hρ.le hv hAv
  obtain ⟨r, _, w, hw, hATw⟩ := hirr_T.exists_mulVec_eq_smul
  have hbilin : ∀ x : Q → ℝ, ∑ i, w i * (A *ᵥ x) i = r * ∑ j, w j * x j := by
    intro x
    calc ∑ i, w i * (A *ᵥ x) i
        = ∑ i, ∑ j, w i * (A i j * x j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      _ = ∑ j, (∑ i, Aᵀ j i * w i) * x j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.transpose_apply]; ring
      _ = ∑ j, (r * w j) * x j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj := congrFun hATw j
          simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hj
          rw [hj]
      _ = r * ∑ j, w j * x j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hwv_pos : 0 < ∑ j, w j * v j :=
    Finset.sum_pos (fun j _ ↦ mul_pos (hw j) (hv j)) Finset.univ_nonempty
  have hr_eq : r = ρ := by
    have h1 := hbilin v
    have h2 : ∑ i, w i * (A *ᵥ v) i = ρ * ∑ i, w i * v i := by
      rw [hAv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul]; ring
    nlinarith
  have hwu_pos : 0 < ∑ j, w j * u j :=
    Finset.sum_pos (fun j _ ↦ mul_pos (hw j) (hu j)) Finset.univ_nonempty
  have hlt1 : α * ∑ i, w i * u i < r * ∑ i, w i * u i := by
    rw [← hbilin u, Finset.mul_sum]
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
    have hi := mul_lt_mul_of_pos_left (hlow i) (hw i)
    linarith
  have hlt2 : r * ∑ i, w i * u i < β * ∑ i, w i * u i := by
    rw [← hbilin u, Finset.mul_sum]
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
    have hi := mul_lt_mul_of_pos_left (hhigh i) (hw i)
    linarith
  rw [hroot, ← hr_eq]
  exact ⟨lt_of_mul_lt_mul_right hlt1 hwu_pos.le, lt_of_mul_lt_mul_right hlt2 hwu_pos.le⟩

/-- Canonical signed-generator enumeration `(0, true), (0, false), (1, true), (1, false), ...`
matching `Y = (H_1^1, H_1^{-1}, ..., H_r^1, H_r^{-1})^T` in §6.1 and §7.2. -/
@[expose]
def signedIndexEquiv (r : ℕ) : Fin r × Bool ≃ Fin (2 * r) where
  toFun p := ⟨2 * p.1.val + if p.2 then 0 else 1, by
    rcases p with ⟨⟨i, hi⟩, _ | _⟩ <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      omega⟩
  invFun k := (⟨k.val / 2, by omega⟩, k.val % 2 == 0)
  left_inv p := by
    rcases p with ⟨⟨i, hi⟩, _ | _⟩
    · ext <;> simp; omega
    · ext <;> simp
  right_inv k := by
    ext
    dsimp only
    split_ifs with h
    · have hm : k.val % 2 = 0 := beq_iff_eq.mp h; omega
    · have hm : k.val % 2 ≠ 0 := fun h0 ↦ h (beq_iff_eq.mpr h0); omega

/-- Computable remaining-length exponent `|w_p| - β(w_q, w_p)` for `decide` certificates. -/
@[expose]
def nielsenExp {α ι : Type*} [DecidableEq α] (w : ι → FreeGroup α) (q p : ι × Bool) : ℕ :=
  FreeGroup.norm (FreeGroup.signedElem w p) -
    (FreeGroup.norm (FreeGroup.signedElem w q) + FreeGroup.norm (FreeGroup.signedElem w p) -
      FreeGroup.norm (FreeGroup.signedElem w q * FreeGroup.signedElem w p))

private lemma nielsenExp_eq {α ι : Type*} [DecidableEq α] (w : ι → FreeGroup α)
    (q p : ι × Bool) :
    FreeGroup.norm (FreeGroup.signedElem w p) - nielsenCancel w q p = nielsenExp w q p := by
  rw [nielsenCancel_def, cancelCount_def, nielsenExp]

/-- Boolean test whether `a, b` are distinct paired indices (`a / 2 = b / 2` and `a ≠ b`). -/
def isInvIndex (a b : ℕ) : Bool :=
  match Nat.beq (a / 2) (b / 2), Nat.beq a b with
  | true, false => true
  | _, _ => false

@[simp]
theorem isInvIndex_apply (a b : ℕ) :
    isInvIndex a b =
      match Nat.beq (a / 2) (b / 2), Nat.beq a b with
      | true, false => true
      | _, _ => false := by rfl

/-- Entry formula for `nielsenMatrixIntPoly w` reindexed along `signedIndexEquiv r`. -/
theorem reindex_nielsenMatrixIntPoly_apply {α : Type*} [DecidableEq α] {r : ℕ}
    (w : Fin r → FreeGroup α) (expTab : Fin (2 * r) → Fin (2 * r) → ℕ)
    (hexp : ∀ a b : Fin (2 * r),
      ¬ (a.val / 2 = b.val / 2 ∧ a ≠ b) →
      nielsenExp w ((signedIndexEquiv r).symm b) ((signedIndexEquiv r).symm a) = expTab a b)
    (a b : Fin (2 * r)) :
    Matrix.reindex (signedIndexEquiv r) (signedIndexEquiv r) (nielsenMatrixIntPoly w) a b =
      cond (Nat.beq a.val b.val) 1 0 -
        cond (isInvIndex a.val b.val) 0 (Polynomial.X ^ expTab a b) := by
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, nielsenMatrixIntPoly_apply, nielsenExp_eq]
  have hpq : ((signedIndexEquiv r).symm a = (signedIndexEquiv r).symm b) ↔ a = b :=
    (signedIndexEquiv r).symm.injective.eq_iff
  have hinv : ((signedIndexEquiv r).symm b =
      (((signedIndexEquiv r).symm a).1, !((signedIndexEquiv r).symm a).2)) ↔
      (a.val / 2 = b.val / 2 ∧ a ≠ b) := by
    dsimp only [signedIndexEquiv, Equiv.coe_fn_symm_mk]
    rw [Prod.mk.injEq, Fin.ext_iff, ne_eq, Fin.ext_iff]
    dsimp only
    by_cases hdiv : a.val / 2 = b.val / 2
    · have ha : a.val % 2 = 0 ∨ a.val % 2 = 1 := by omega
      have hb : b.val % 2 = 0 ∨ b.val % 2 = 1 := by omega
      rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1
      · have hab : a.val = b.val := by omega
        simp [hb0, hab]
      · have hab : a.val ≠ b.val := by omega
        simp [ha0, hb1, hdiv, hab]
      · have hab : a.val ≠ b.val := by omega
        simp [ha1, hb0, hdiv, hab]
      · have hab : a.val = b.val := by omega
        simp [hb1, hab]
    · have hba : b.val / 2 ≠ a.val / 2 := Ne.symm hdiv
      simp [hdiv, hba]
  congr 1
  · by_cases h : a = b
    · have hb1 : Nat.beq a.val b.val = true := Nat.beq_eq.mpr (congrArg Fin.val h)
      rw [ite_eq_left_iff.mpr fun h' ↦ absurd (hpq.mpr h) h', hb1]; rfl
    · have hb1 : Nat.beq a.val b.val = false :=
        Bool.eq_false_iff.mpr fun ht ↦ h (Fin.ext (Nat.beq_eq.mp ht))
      rw [ite_eq_right_iff.mpr fun h' ↦ absurd (hpq.mp h') h, hb1]; rfl
  · by_cases h : a.val / 2 = b.val / 2 ∧ a ≠ b
    · have hb1 : Nat.beq (a.val / 2) (b.val / 2) = true := Nat.beq_eq.mpr h.1
      have hb2 : Nat.beq a.val b.val = false :=
        Bool.eq_false_iff.mpr fun ht ↦ h.2 (Fin.ext (Nat.beq_eq.mp ht))
      rw [ite_eq_left_iff.mpr fun h' ↦ absurd (hinv.mpr h) h']
      dsimp only [isInvIndex]
      rw [hb1, hb2]; rfl
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd (hinv.mp h') h, hexp a b h]
      dsimp only [isInvIndex]
      cases hb1 : Nat.beq (a.val / 2) (b.val / 2) <;> cases hb2 : Nat.beq a.val b.val
      · rfl
      · rfl
      · exfalso
        exact h ⟨Nat.beq_eq.mp hb1, fun hab ↦
          Bool.false_ne_true (hb2.symm.trans (Nat.beq_eq.mpr (congrArg Fin.val hab)))⟩
      · rfl

/-- Entry formula for `nielsenRHSIntPoly w` reindexed along `signedIndexEquiv r`. -/
theorem reindex_nielsenRHSIntPoly_apply {α : Type*} [DecidableEq α] {r : ℕ}
    (w : Fin r → FreeGroup α) (rhsTab : Fin (2 * r) → ℕ)
    (hrhs : ∀ a : Fin (2 * r),
      FreeGroup.norm (FreeGroup.signedElem w ((signedIndexEquiv r).symm a)) = rhsTab a)
    (a : Fin (2 * r)) :
    nielsenRHSIntPoly w ((signedIndexEquiv r).symm a) = Polynomial.X ^ rhsTab a := by
  rw [nielsenRHSIntPoly_apply, hrhs a]

/-- Finite decidability reduction for `IsNielsenSystem (Set.range w)`. -/
theorem isNielsenSystem_range_of_decide {α : Type*} [DecidableEq α] {r : ℕ}
    (w : Fin r → FreeGroup α)
    (hne1 : ∀ i : Fin r, w i ≠ 1)
    (hp1 : ∀ p q : Fin r × Bool,
      FreeGroup.signedElem w p ≠ (FreeGroup.signedElem w q)⁻¹ →
      FreeGroup.norm (FreeGroup.signedElem w p) ≤
          FreeGroup.norm (FreeGroup.signedElem w p * FreeGroup.signedElem w q) ∧
        FreeGroup.norm (FreeGroup.signedElem w q) ≤
          FreeGroup.norm (FreeGroup.signedElem w p * FreeGroup.signedElem w q))
    (hp2 : ∀ p q s : Fin r × Bool,
      FreeGroup.signedElem w p ≠ (FreeGroup.signedElem w q)⁻¹ →
      FreeGroup.signedElem w q ≠ (FreeGroup.signedElem w s)⁻¹ →
      (FreeGroup.norm (FreeGroup.signedElem w p) : ℤ) +
          FreeGroup.norm (FreeGroup.signedElem w s) -
          FreeGroup.norm (FreeGroup.signedElem w q) <
        FreeGroup.norm
          (FreeGroup.signedElem w p * FreeGroup.signedElem w q * FreeGroup.signedElem w s)) :
    IsNielsenSystem (Set.range w) := by
  have hmem : ∀ u ∈ symmSet (Set.range w), ∃ p : Fin r × Bool, u = FreeGroup.signedElem w p := by
    intro u hu
    rw [mem_symmSet_iff] at hu
    rcases hu with ⟨i, rfl⟩ | ⟨i, hi⟩
    · exact ⟨(i, true), rfl⟩
    · exact ⟨(i, false), inv_eq_iff_eq_inv.mp hi.symm⟩
  rw [isNielsenSystem_iff, hasNielsenProperty₁_iff, hasNielsenProperty₂_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨i, hi⟩; exact hne1 i hi
  · intro u hu v hv huv
    obtain ⟨p, rfl⟩ := hmem u hu; obtain ⟨q, rfl⟩ := hmem v hv
    exact hp1 p q huv
  · intro u hu v hv z hz huv hvz
    obtain ⟨p, rfl⟩ := hmem u hu; obtain ⟨q, rfl⟩ := hmem v hv; obtain ⟨s, rfl⟩ := hmem z hz
    exact hp2 p q s huv hvz

private lemma coeff_finset_sum_int {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (d : ℕ) :
    (∑ x ∈ s, f x).coeff d = ∑ x ∈ s, (f x).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private lemma eq_of_coeff_zero_one_mul_eq {f g₁ g₂ : PowerSeries ℤ}
    (hf0 : PowerSeries.coeff 0 f = 1) (hfg : f * g₁ = f * g₂) : g₁ = g₂ := by
  have hsub : f * (g₁ - g₂) = 0 := by rw [mul_sub, hfg, sub_self]
  suffices h0 : ∀ n : ℕ, PowerSeries.coeff n (g₁ - g₂) = 0 by
    ext n; exact sub_eq_zero.mp (h0 n)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hc := congrArg (PowerSeries.coeff n) hsub
    rw [map_zero, PowerSeries.coeff_mul,
      Finset.sum_eq_single (0, n)
        (fun ab hab hne ↦ by
          have hsum := Finset.mem_antidiagonal.mp hab
          have hlt : ab.2 < n := by
            by_cases ha0 : ab.1 = 0
            · exact absurd (Prod.ext ha0 (by omega)) hne
            · omega
          rw [ih ab.2 hlt, mul_zero])
        (fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr (Nat.zero_add n)) hnot),
      hf0, one_mul] at hc
    exact hc

/-- Determinant-free Nielsen linear-system rationality certificate: verifying
`B(X) U(X) = Q(X) Z(X)` and `Q(X) + ∑ U_p(X) = P(X)` on integer coefficient lists proves
`Q(X) * ratCogrowthSeries H = P(X)` via cancellation of `det B(X)` (`det B(0) = 1`). -/
theorem nielsen_rational_of_cert {α : Type*} [DecidableEq α] {r : ℕ}
    {H : Subgroup (FreeGroup α)} {w : Fin r → FreeGroup α}
    (hS : IsNielsenSystem (Set.range w))
    (hw_inj : Function.Injective w)
    (hw_ninv : ∀ i j, w i ≠ (w j)⁻¹)
    (hgen : Subgroup.closure (Set.range w) = H)
    (degBound : ℕ) (U : Fin (2 * r) → List ℤ) (Q P : List ℤ)
    (hlenU : ∀ k : Fin (2 * r), (U k).length +
      (Finset.univ.sup fun p : Fin r × Bool ↦ FreeGroup.norm (FreeGroup.signedElem w p)) ≤
      degBound)
    (hlenQ : Q.length +
      (Finset.univ.sup fun p : Fin r × Bool ↦ FreeGroup.norm (FreeGroup.signedElem w p)) ≤
      degBound)
    (hlenP : P.length ≤ degBound)
    (hBU : ∀ (p : Fin r × Bool) (d : Fin degBound),
      let kp := signedIndexEquiv r p
      let norm_p := FreeGroup.norm (FreeGroup.signedElem w p)
      (U kp).getD d.val 0 -
        ∑ q : Fin r × Bool,
          (if q = (p.1, !p.2) then 0
           else if nielsenExp w q p ≤ d.val then
             (U (signedIndexEquiv r q)).getD (d.val - nielsenExp w q p) 0
           else 0) =
        if norm_p ≤ d.val then Q.getD (d.val - norm_p) 0 else 0)
    (hsum : ∀ d : Fin degBound,
      Q.getD d.val 0 + ∑ k : Fin (2 * r), (U k).getD d.val 0 = P.getD d.val 0) :
    ((listToPoly ℚ Q : Polynomial ℚ) : PowerSeries ℚ) * ratCogrowthSeries H =
      ((listToPoly ℚ P : Polynomial ℚ) : PowerSeries ℚ) := by
  let Up : Fin r × Bool → Polynomial ℤ := fun p ↦ listToPoly ℤ (U (signedIndexEquiv r p))
  let Qp : Polynomial ℤ := listToPoly ℤ Q
  let Pp : Polynomial ℤ := listToPoly ℤ P
  let Msup : ℕ := Finset.univ.sup fun p : Fin r × Bool ↦ FreeGroup.norm (FreeGroup.signedElem w p)
  have hnorm_le : ∀ p : Fin r × Bool, FreeGroup.norm (FreeGroup.signedElem w p) ≤ Msup :=
    fun p ↦ Finset.le_sup (f := fun s : Fin r × Bool ↦ FreeGroup.norm (FreeGroup.signedElem w s))
      (Finset.mem_univ p)
  have hBUp : nielsenMatrixIntPoly w *ᵥ Up = Qp • nielsenRHSIntPoly w := by
    ext p d
    change (∑ q, nielsenMatrixIntPoly w p q * Up q).coeff d =
      (Qp * nielsenRHSIntPoly w p).coeff d
    rw [coeff_finset_sum_int]
    have hterm : ∀ q : Fin r × Bool,
        (nielsenMatrixIntPoly w p q * Up q).coeff d =
          (if p = q then (Up q).coeff d else 0) -
            if q = (p.1, !p.2) then 0
            else if FreeGroup.norm (FreeGroup.signedElem w p) - nielsenCancel w q p ≤ d then
              (Up q).coeff (d - (FreeGroup.norm (FreeGroup.signedElem w p) - nielsenCancel w q p))
            else 0 := by
      intro q
      rw [nielsenMatrixIntPoly_apply, sub_mul, Polynomial.coeff_sub]
      congr 1
      · split_ifs <;> simp
      · by_cases hinv : q = (p.1, !p.2)
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hinv h, zero_mul, Polynomial.coeff_zero,
            ite_eq_left_iff.mpr fun h ↦ absurd hinv h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hinv, Polynomial.X_pow_mul,
            Polynomial.coeff_mul_X_pow', ite_eq_right_iff.mpr fun h ↦ absurd h hinv]
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hdiag : ∑ q : Fin r × Bool, (if p = q then (Up q).coeff d else 0) =
        (U (signedIndexEquiv r p)).getD d 0 := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact (coeff_listToPoly ℤ _ d).trans Int.cast_id
    have hoff : ∀ q : Fin r × Bool, (Up q).coeff
        (d - (FreeGroup.norm (FreeGroup.signedElem w p) - nielsenCancel w q p)) =
        (U (signedIndexEquiv r q)).getD
          (d - (FreeGroup.norm (FreeGroup.signedElem w p) - nielsenCancel w q p)) 0 :=
      fun q ↦ (coeff_listToPoly ℤ _ _).trans Int.cast_id
    simp_rw [hdiag, hoff]
    rw [nielsenRHSIntPoly_apply, mul_comm Qp, Polynomial.X_pow_mul, Polynomial.coeff_mul_X_pow',
      coeff_listToPoly ℤ Q, Int.cast_id]
    by_cases hd : d < degBound
    · simp_rw [nielsenExp_eq]
      exact hBU p ⟨d, hd⟩
    · have hge : degBound ≤ d := not_lt.mp hd
      have hnp := hnorm_le p
      have hU0 : (U (signedIndexEquiv r p)).getD d 0 = 0 :=
        list_getD_eq_zero_of_le (by have := hlenU (signedIndexEquiv r p); omega)
      have hUq0 : ∀ q : Fin r × Bool,
          (if q = (p.1, !p.2) then (0 : ℤ)
           else if FreeGroup.norm (FreeGroup.signedElem w p) - nielsenCancel w q p ≤ d then
             (U (signedIndexEquiv r q)).getD
               (d - (FreeGroup.norm (FreeGroup.signedElem w p) - nielsenCancel w q p)) 0
           else 0) = 0 := by
        intro q
        split_ifs with h1 h2
        · rfl
        · refine list_getD_eq_zero_of_le ?_
          have hq := hlenU (signedIndexEquiv r q)
          omega
        · rfl
      have hQ0 : (if FreeGroup.norm (FreeGroup.signedElem w p) ≤ d then
          Q.getD (d - FreeGroup.norm (FreeGroup.signedElem w p)) 0 else 0) = 0 := by
        split_ifs with h1
        · exact list_getD_eq_zero_of_le (by omega)
        · rfl
      rw [hU0, hQ0]
      simp_rw [hUq0]
      simp
  have hsum_poly : Qp + ∑ p : Fin r × Bool, Up p = Pp := by
    ext d
    rw [Polynomial.coeff_add, coeff_finset_sum_int]
    simp_rw [Qp, Pp, Up, coeff_listToPoly ℤ, Int.cast_id]
    rw [Equiv.sum_comp (signedIndexEquiv r) (fun k ↦ (U k).getD d 0)]
    by_cases hd : d < degBound
    · exact hsum ⟨d, hd⟩
    · have hge : degBound ≤ d := not_lt.mp hd
      have hQ0 : Q.getD d 0 = 0 := list_getD_eq_zero_of_le (by omega)
      have hP0 : P.getD d 0 = 0 := list_getD_eq_zero_of_le (le_trans hlenP hge)
      have hU0 : ∀ k : Fin (2 * r), (U k).getD d 0 = 0 :=
        fun k ↦ list_getD_eq_zero_of_le (by have := hlenU k; omega)
      rw [hQ0, hP0]
      simp_rw [hU0]
      simp
  have hadj_U := congrArg ((nielsenMatrixIntPoly w).adjugate *ᵥ ·) hBUp
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_smul] at hadj_U
  have hcramer := intCogrowthSeries_eq_nielsen_cramer hS hw_inj hw_ninv hgen
  have hdet_mul : ((nielsenMatrixIntPoly w).det : PowerSeries ℤ) *
      ((Qp : PowerSeries ℤ) * intCogrowthSeries H) =
      ((nielsenMatrixIntPoly w).det : PowerSeries ℤ) * (Pp : PowerSeries ℤ) := by
    calc ((nielsenMatrixIntPoly w).det : PowerSeries ℤ) *
          ((Qp : PowerSeries ℤ) * intCogrowthSeries H)
        = (Qp : PowerSeries ℤ) *
            (((nielsenMatrixIntPoly w).det : PowerSeries ℤ) * intCogrowthSeries H) := by ring
      _ = ((Qp * ((nielsenMatrixIntPoly w).det +
            ∑ p, ((nielsenMatrixIntPoly w).adjugate *ᵥ nielsenRHSIntPoly w) p) :
            Polynomial ℤ) : PowerSeries ℤ) := by
            rw [hcramer, ← Polynomial.coe_mul]
      _ = (((nielsenMatrixIntPoly w).det * Pp : Polynomial ℤ) : PowerSeries ℤ) := by
            congr 1
            rw [mul_add, Finset.mul_sum]
            have hsum_adj : ∑ p, Qp * ((nielsenMatrixIntPoly w).adjugate *ᵥ nielsenRHSIntPoly w) p =
                (nielsenMatrixIntPoly w).det * ∑ p, Up p := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              have hp := congrFun hadj_U p
              simpa only [Pi.smul_apply, smul_eq_mul] using hp.symm
            rw [hsum_adj, ← hsum_poly]
            ring
      _ = ((nielsenMatrixIntPoly w).det : PowerSeries ℤ) * (Pp : PowerSeries ℤ) := by
            rw [Polynomial.coe_mul]
  have hf0 : PowerSeries.coeff 0 ((nielsenMatrixIntPoly w).det : PowerSeries ℤ) = 1 := by
    rw [Polynomial.coeff_coe]
    exact coeff_zero_det_nielsenMatrixIntPoly hS hw_inj hw_ninv
  have heq_z : (Qp : PowerSeries ℤ) * intCogrowthSeries H = (Pp : PowerSeries ℤ) :=
    eq_of_coeff_zero_one_mul_eq hf0 hdet_mul
  have heq_q := congrArg (PowerSeries.map (Int.castRingHom ℚ)) heq_z
  rw [map_mul, map_intCast_intCogrowthSeries] at heq_q
  have hcast : ∀ cs : List ℤ,
      PowerSeries.map (Int.castRingHom ℚ) ((listToPoly ℤ cs : Polynomial ℤ) : PowerSeries ℤ) =
        ((listToPoly ℚ cs : Polynomial ℚ) : PowerSeries ℚ) := by
    intro cs
    ext d
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe,
      coeff_listToPoly ℤ, coeff_listToPoly ℚ]
    rfl
  rwa [hcast Q, hcast P] at heq_q

end CertificatesAndPerron

end Papers.arxiv_2106_11552
