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

public import Papers.arxiv_2106_11552.CoreAndStallings
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.Combinatorics.Graph.Stallings.Coset.Comparison
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Finite-Index and Normal Subgroup Core Characterizations

Formalization of Section 3.3 `lem:properties_core` items (3) and (4) and Formalization Note #2 of
Darbinyan, Grigorchuk, and Shaikh,
*Finitely generated subgroups of free groups as formal languages and their cogrowth*
(`arXiv:2106.11552v2`):

- Finite index characterization (`finiteIndex_iff_subgroupGraph_regular`,
  `index_eq_natCard_subgroupGraph_of_finiteIndex`).
- Formalization Note #2 (`erratum_normal_bot_not_regular`): the trivial subgroup
  `⊥ ≤ FreeGroup (Fin 2)` is normal, yet its extended core has a single vertex of degree `0 ≠ 4`.
- Corrected normality characterization (`normal_iff_subgroupGraph_regular_and_root_homogeneous`):
  for `H ≠ ⊥` (or empty alphabet), `H.Normal` iff `H.subgroupGraph` is `2m`-regular and
  root-homogeneous.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2106_11552

open TauCeti

section FiniteIndexAndNormalCores

variable {α : Type*}

/-- Local quiver instance for `H.subgroupGraph.graph`. -/
local instance instQuiverSubgroupGraphNorm (H : Subgroup (FreeGroup α)) :
    Quiver H.subgroupGraph.graph.V :=
  H.subgroupGraph.graph.toQuiver

/-- Local quiver instance for `H.cosetGraph.graph`. -/
local instance instQuiverCosetGraphNorm (H : Subgroup (FreeGroup α)) :
    Quiver H.cosetGraph.graph.V :=
  H.cosetGraph.graph.toQuiver

private theorem exists_orbit_period_of_finite {X : Type*} [Finite X] (f : X → X)
    (hf : Function.Bijective f) (x : X) :
    ∃ d : ℕ, 0 < d ∧ f^[d] x = x := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have hinf : ¬ Function.Injective (fun n : ℕ => f^[n] x) := by
    intro hinj
    have : Finite ℕ := Finite.of_injective _ hinj
    exact not_finite ℕ
  rw [Function.Injective] at hinf
  push Not at hinf
  obtain ⟨m, n, hmn, hne⟩ := hinf
  wlog hlt : m < n generalizing m n
  · exact this n m hmn.symm hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  refine ⟨n - m, Nat.sub_pos_of_lt hlt, ?_⟩
  have heq : f^[m] (f^[n - m] x) = f^[m] x := by
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]
    exact hmn.symm
  exact (hf.1.iterate m) heq

private theorem cosetStep_iterate_mk_replicate (H : Subgroup (FreeGroup α))
    (q : FreeGroup α ⧸ H) (l : α × Bool) (n : ℕ) :
    (fun r => Subgroup.cosetStep H r (FreeGroup.mk [l]))^[n] q =
      Subgroup.cosetStep H q (FreeGroup.mk (List.replicate n l)) := by
  induction n generalizing q with
  | zero =>
    rw [Function.iterate_zero_apply, List.replicate_zero, ← FreeGroup.one_eq_mk,
      Subgroup.cosetStep_one]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, Subgroup.cosetStep_mul, FreeGroup.mul_mk,
      List.singleton_append, List.replicate_succ]

private theorem isReduced_peel_suffix_letter (w : List (α × Bool)) (hw : FreeGroup.IsReduced w)
    (c : α × Bool) :
    ∃ (x₀ : List (α × Bool)) (k : ℕ),
      w = x₀ ++ List.replicate k c ∧ FreeGroup.IsReduced x₀ ∧ x₀.getLast? ≠ some c := by
  induction w using List.reverseRecOn with
  | nil =>
    exact ⟨[], 0, rfl, FreeGroup.IsReduced.nil, by simp⟩
  | append_singleton w a ih =>
    have hw' : FreeGroup.IsReduced w := hw.infix ⟨[], [a], by simp⟩
    obtain ⟨x₀, k, hdecomp, hx₀_red, hx₀_ne⟩ := ih hw'
    by_cases hac : a = c
    · subst hac
      refine ⟨x₀, k + 1, ?_, hx₀_red, hx₀_ne⟩
      rw [hdecomp, List.replicate_succ', ← List.append_assoc]
    · refine ⟨w ++ [a], 0, by simp, hw, ?_⟩
      simpa using hac

private theorem cosetStep_iterate_replicate_mul (H : Subgroup (FreeGroup α))
    (u : FreeGroup α ⧸ H) (l : α × Bool) {d : ℕ}
    (hd : Subgroup.cosetStep H u (FreeGroup.mk (List.replicate d l)) = u) (m : ℕ) :
    Subgroup.cosetStep H u (FreeGroup.mk (List.replicate (m * d) l)) = u := by
  rw [← cosetStep_iterate_mk_replicate, Nat.mul_comm, Function.iterate_mul]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    simpa [cosetStep_iterate_mk_replicate] using hd

private theorem prod_eq_inv_of_inv_eq {a l : α × Bool} (h : (a.1, !a.2) = l) :
    a = (l.1, !l.2) := by
  rcases a with ⟨a1, a2⟩
  rcases l with ⟨l1, l2⟩
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  cases a2 <;> rfl

private theorem exists_reduced_loop_of_finiteIndex (H : Subgroup (FreeGroup α))
    [H.FiniteIndex] (e : H.cosetGraph.graph.E) :
    e ∈ H.cosetGraph.graph.coreDarts H.cosetGraph.base := by
  classical
  obtain ⟨q, l⟩ := e
  have : Finite (FreeGroup α ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let linv : α × Bool := (l.1, !l.2)
  have hstep_bij : Function.Bijective (fun r => Subgroup.cosetStep H r (FreeGroup.mk [l])) := by
    refine ⟨fun r₁ r₂ h => ?_, fun r => ?_⟩
    · have h' := congrArg (fun x => Subgroup.cosetStep H x (FreeGroup.mk [linv])) h
      have hinv : FreeGroup.mk [l] * FreeGroup.mk [linv] = 1 := by
        rw [← FreeGroup.inv_mk_singleton l, mul_inv_cancel]
      simpa [Subgroup.cosetStep_mul, hinv] using h'
    · refine ⟨Subgroup.cosetStep H r (FreeGroup.mk [linv]), ?_⟩
      have hinv : FreeGroup.mk [linv] * FreeGroup.mk [l] = 1 := by
        rw [← FreeGroup.inv_mk_singleton l, inv_mul_cancel]
      simp [Subgroup.cosetStep_mul, hinv]
  obtain ⟨p₀⟩ := H.cosetGraph_base_reachable q
  let x := H.cosetGraph.read p₀
  have hqx : Subgroup.cosetStep H H.cosetGraph.base x = q := by
    simpa [x] using (H.cosetGraph_path_endpoint p₀).symm
  obtain ⟨x₀, k, hdecomp, hx₀_red, hx₀_not_linv⟩ :=
    isReduced_peel_suffix_letter x.toWord FreeGroup.isReduced_toWord linv
  let u : FreeGroup α ⧸ H := Subgroup.cosetStep H H.cosetGraph.base (FreeGroup.mk x₀)
  have hqu : Subgroup.cosetStep H u (FreeGroup.mk (List.replicate k linv)) = q := by
    rw [Subgroup.cosetStep_mul, FreeGroup.mul_mk, ← hdecomp, FreeGroup.mk_toWord]
    exact hqx
  obtain ⟨d, hd_pos, hd_eq⟩ :=
    exists_orbit_period_of_finite (fun r => Subgroup.cosetStep H r (FreeGroup.mk [l])) hstep_bij u
  rw [cosetStep_iterate_mk_replicate] at hd_eq
  let m : ℕ := k + 1
  have hk_lt_md : k < m * d := by
    have : m ≤ m * d := Nat.le_mul_of_pos_right m hd_pos
    omega
  let s : ℕ := m * d - k
  have hus : Subgroup.cosetStep H u (FreeGroup.mk (List.replicate s l)) = q := by
    have hpow_l_linv :
        ∀ t : ℕ, FreeGroup.mk (List.replicate t l) * FreeGroup.mk (List.replicate t linv) = 1 := by
      intro t
      induction t with
      | zero => simp [FreeGroup.one_eq_mk]
      | succ t ih =>
        rw [List.replicate_succ, List.replicate_succ', ← List.singleton_append,
          ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, mul_assoc,
          ← mul_assoc (FreeGroup.mk (List.replicate t l)), ih, one_mul,
          ← FreeGroup.inv_mk_singleton l, mul_inv_cancel]
    have hmd_u := cosetStep_iterate_replicate_mul H u l hd_eq m
    have hadd : List.replicate (m * d) l = List.replicate s l ++ List.replicate k l := by
      rw [← List.replicate_add, Nat.sub_add_cancel hk_lt_md.le]
    calc
      Subgroup.cosetStep H u (FreeGroup.mk (List.replicate s l))
        = Subgroup.cosetStep H u (FreeGroup.mk (List.replicate s l) *
            (FreeGroup.mk (List.replicate k l) * FreeGroup.mk (List.replicate k linv))) := by
          rw [hpow_l_linv k, mul_one]
      _ = Subgroup.cosetStep H
            (Subgroup.cosetStep H u (FreeGroup.mk (List.replicate (m * d) l)))
            (FreeGroup.mk (List.replicate k linv)) := by
          rw [← mul_assoc, FreeGroup.mul_mk, ← hadd, ← Subgroup.cosetStep_mul H u]
      _ = q := by rw [hmd_u, hqu]
  by_cases hlast_l : x₀.getLast? = some l
  · have hk0 : k = 0 := by
      by_contra hkne
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkne
      have hx₀_ne : x₀ ≠ [] := by
        intro hnil
        simp [hnil] at hlast_l
      have hx₀_eq : x₀ = x₀.dropLast ++ [l] := by
        have hg := List.getLast?_eq_some_getLast hx₀_ne
        rw [hg, Option.some.injEq] at hlast_l
        simpa [hlast_l] using (List.dropLast_append_getLast hx₀_ne).symm
      have hred_pair : FreeGroup.IsReduced [l, linv] := by
        have hsub : FreeGroup.IsReduced (x₀ ++ linv :: List.replicate k' linv) := by
          simpa [hdecomp, List.replicate_succ] using FreeGroup.isReduced_toWord (x := x)
        refine hsub.infix ⟨x₀.dropLast, List.replicate k' linv, ?_⟩
        rw [hx₀_eq]
        simp [List.append_assoc]
      exact FreeGroup.ne_inv_of_isReduced_cons_cons hred_pair rfl
    have hxeq : x.toWord = x₀ := by simpa [hk0] using hdecomp
    obtain ⟨y, r, hydecomp, hy_red, hy_not_l⟩ :=
      isReduced_peel_suffix_letter x.toWord FreeGroup.isReduced_toWord l
    have hr_pos : 0 < r := by
      by_contra hr0
      have hr_zero : r = 0 := by omega
      rw [hr_zero, List.replicate_zero, List.append_nil] at hydecomp
      rw [← hxeq, hydecomp] at hlast_l
      exact hy_not_l hlast_l
    have hy_not_linv : y.getLast? ≠ some linv := by
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
      intro hlast
      have hy_ne : y ≠ [] := by
        intro hnil
        simp [hnil] at hlast
      have hy_eq : y = y.dropLast ++ [linv] := by
        have hg := List.getLast?_eq_some_getLast hy_ne
        rw [hg, Option.some.injEq] at hlast
        simpa [hlast] using (List.dropLast_append_getLast hy_ne).symm
      have hred_pair : FreeGroup.IsReduced [linv, l] := by
        have hsub : FreeGroup.IsReduced (y ++ l :: List.replicate r' l) := by
          simpa [hydecomp, List.replicate_succ] using FreeGroup.isReduced_toWord (x := x)
        refine hsub.infix ⟨y.dropLast, List.replicate r' l, ?_⟩
        rw [hy_eq]
        simp [List.append_assoc]
      exact FreeGroup.ne_inv_of_isReduced_cons_cons hred_pair (by simp [linv])
    let u' : FreeGroup α ⧸ H := Subgroup.cosetStep H H.cosetGraph.base (FreeGroup.mk y)
    obtain ⟨d', hd'_pos, hd'_eq⟩ :=
      exists_orbit_period_of_finite (fun r => Subgroup.cosetStep H r (FreeGroup.mk [l]))
        hstep_bij u'
    rw [cosetStep_iterate_mk_replicate] at hd'_eq
    let m' : ℕ := r + 1
    have hr_lt : r < m' * d' := by
      have : m' ≤ m' * d' := Nat.le_mul_of_pos_right m' hd'_pos
      omega
    have hmd_u' := cosetStep_iterate_replicate_mul H u' l hd'_eq m'
    let w := y ++ List.replicate (m' * d') l ++ FreeGroup.invRev y
    have hw_mem : FreeGroup.mk w ∈ H := by
      rw [← Subgroup.cosetStep_one_eq_iff, ← H.cosetGraph_base]
      have hw_mk : FreeGroup.mk w =
          FreeGroup.mk y * FreeGroup.mk (List.replicate (m' * d') l) * (FreeGroup.mk y)⁻¹ := by
        simp [w, FreeGroup.mul_mk, FreeGroup.inv_mk, List.append_assoc]
      rw [hw_mk, ← Subgroup.cosetStep_mul, ← Subgroup.cosetStep_mul]
      change Subgroup.cosetStep H (Subgroup.cosetStep H u'
          (FreeGroup.mk (List.replicate (m' * d') l))) (FreeGroup.mk y)⁻¹ = H.cosetGraph.base
      rw [hmd_u', Subgroup.cosetStep_mul, mul_inv_cancel, Subgroup.cosetStep_one]
    have hw_red : FreeGroup.IsReduced w := by
      refine FreeGroup.IsReduced.append_append_invRev
        hy_red (isReduced_replicate_letter _ _) ?_ ?_ ?_
      · simp [m', hd'_pos.ne']
      · intro a ha hb
        have hhead : (List.replicate (m' * d') l).head? = some l := by
          cases hlen : m' * d' with
          | zero => simp [m', hd'_pos.ne'] at hlen
          | succ n => simp [List.replicate_succ]
        rw [hhead, Option.mem_def, Option.some.injEq] at hb
        have ha' : a = linv := prod_eq_inv_of_inv_eq hb.symm
        exact hy_not_linv (Option.mem_def.mp (ha' ▸ ha))
      · intro a ha hb
        have hlast_rep : (List.replicate (m' * d') l).getLast? = some l := by
          cases hlen : m' * d' with
          | zero => simp [m', hd'_pos.ne'] at hlen
          | succ n => simp [List.replicate_succ']
        rw [hlast_rep, Option.mem_def, Option.some.injEq] at hb
        exact hy_not_l (hb ▸ Option.mem_def.mp ha)
    have hi : y.length + r < w.length := by
      simp [w, List.length_append]
      omega
    have htake : w.take (y.length + r) = y ++ List.replicate r l := by
      simp only [w, List.append_assoc]
      rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _)]
      rw [Nat.add_sub_cancel_left]
      rw [List.take_append_of_le_length (by rw [List.length_replicate]; exact hr_lt.le)]
      rw [List.take_replicate, min_eq_left hr_lt.le]
    have hget : w[y.length + r] = l := by
      have hlen1 : y.length ≤ y.length + r := Nat.le_add_right _ _
      have hlen2 : r < (List.replicate (m' * d') l).length := by
        rw [List.length_replicate]
        exact hr_lt
      have h1 : w[y.length + r] =
          (List.replicate (m' * d') l ++ FreeGroup.invRev y)[r]'(by simp; omega) := by
        simp only [w, List.append_assoc]
        rw [List.getElem_append_right hlen1]
        simp
      have h2 : (List.replicate (m' * d') l ++ FreeGroup.invRev y)[r]'(by simp; omega) =
          (List.replicate (m' * d') l)[r]'hlen2 :=
        List.getElem_append_left hlen2
      rw [h1, h2]
      exact List.getElem_replicate _
    have hcoset :
        Subgroup.cosetStep H H.cosetGraph.base (FreeGroup.mk (w.take (y.length + r))) = q := by
      rw [htake, ← hydecomp, FreeGroup.mk_toWord]
      exact hqx
    simpa [hcoset, hget] using mem_coreDarts_of_reduced_loop_word H w hw_red hw_mem hi
  · have hs_lt : s < (m + 1) * d := by
      have h1 : s ≤ m * d := Nat.sub_le _ _
      have h2 : m * d < m * d + d := Nat.lt_add_of_pos_right hd_pos
      have h3 : (m + 1) * d = m * d + d := by rw [Nat.add_mul, one_mul]
      omega
    let N : ℕ := (m + 1) * d
    let w := x₀ ++ List.replicate N l ++ FreeGroup.invRev x₀
    have hNd_u := cosetStep_iterate_replicate_mul H u l hd_eq (m + 1)
    have hw_mem : FreeGroup.mk w ∈ H := by
      rw [← Subgroup.cosetStep_one_eq_iff, ← H.cosetGraph_base]
      have hw_mk : FreeGroup.mk w =
          FreeGroup.mk x₀ * FreeGroup.mk (List.replicate N l) * (FreeGroup.mk x₀)⁻¹ := by
        simp [w, FreeGroup.mul_mk, FreeGroup.inv_mk, List.append_assoc]
      rw [hw_mk, ← Subgroup.cosetStep_mul, ← Subgroup.cosetStep_mul]
      change Subgroup.cosetStep H (Subgroup.cosetStep H u
          (FreeGroup.mk (List.replicate N l))) (FreeGroup.mk x₀)⁻¹ = H.cosetGraph.base
      rw [hNd_u, Subgroup.cosetStep_mul, mul_inv_cancel, Subgroup.cosetStep_one]
    have hN_pos : 0 < N := Nat.mul_pos (Nat.succ_pos m) hd_pos
    have hw_red : FreeGroup.IsReduced w := by
      refine FreeGroup.IsReduced.append_append_invRev
        hx₀_red (isReduced_replicate_letter _ _) ?_ ?_ ?_
      · simp [hN_pos.ne']
      · intro a ha hb
        have hhead : (List.replicate N l).head? = some l := by
          cases hN : N with
          | zero => simp [hN_pos.ne'] at hN
          | succ n => simp [List.replicate_succ]
        rw [hhead, Option.mem_def, Option.some.injEq] at hb
        have ha' : a = linv := prod_eq_inv_of_inv_eq hb.symm
        exact hx₀_not_linv (Option.mem_def.mp (ha' ▸ ha))
      · intro a ha hb
        have hlast_rep : (List.replicate N l).getLast? = some l := by
          cases hN : N with
          | zero => simp [hN_pos.ne'] at hN
          | succ n => simp [List.replicate_succ']
        rw [hlast_rep, Option.mem_def, Option.some.injEq] at hb
        exact hlast_l (hb ▸ Option.mem_def.mp ha)
    have hi : x₀.length + s < w.length := by
      simp [w, List.length_append]
      omega
    have htake : w.take (x₀.length + s) = x₀ ++ List.replicate s l := by
      simp only [w, List.append_assoc]
      rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _)]
      rw [Nat.add_sub_cancel_left]
      rw [List.take_append_of_le_length (by rw [List.length_replicate]; exact hs_lt.le)]
      rw [List.take_replicate, min_eq_left hs_lt.le]
    have hget : w[x₀.length + s] = l := by
      have hlen1 : x₀.length ≤ x₀.length + s := Nat.le_add_right _ _
      have hlen2 : s < (List.replicate N l).length := by
        rw [List.length_replicate]
        exact hs_lt
      have h1 : w[x₀.length + s] =
          (List.replicate N l ++ FreeGroup.invRev x₀)[s]'(by simp; omega) := by
        simp only [w, List.append_assoc]
        rw [List.getElem_append_right hlen1]
        simp
      have h2 : (List.replicate N l ++ FreeGroup.invRev x₀)[s]'(by simp; omega) =
          (List.replicate N l)[s]'hlen2 :=
        List.getElem_append_left hlen2
      rw [h1, h2]
      exact List.getElem_replicate _
    have hcoset :
        Subgroup.cosetStep H H.cosetGraph.base (FreeGroup.mk (w.take (x₀.length + s))) = q := by
      rw [htake, ← FreeGroup.mul_mk, ← Subgroup.cosetStep_mul]
      exact hus
    simpa [hcoset, hget] using mem_coreDarts_of_reduced_loop_word H w hw_red hw_mem hi

private theorem coreVertices_eq_univ_of_coreDarts_eq_univ (H : Subgroup (FreeGroup α))
    [Nonempty α] (hd : H.cosetGraph.graph.coreDarts H.cosetGraph.base = Set.univ) :
    H.cosetGraph.graph.coreVertices H.cosetGraph.base = Set.univ := by
  ext q
  simp only [Set.mem_univ, iff_true]
  obtain ⟨a⟩ := ‹Nonempty α›
  have he : (q, (a, true)) ∈ H.cosetGraph.graph.coreDarts H.cosetGraph.base := by
    rw [hd]
    trivial
  exact H.cosetGraph.graph.src_mem_coreVertices H.cosetGraph.base he

private theorem vertexDegree_cosetCore_eq_two_mul_of_coreDarts_eq_univ [Fintype α]
    (H : Subgroup (FreeGroup α))
    (hd : H.cosetGraph.graph.coreDarts H.cosetGraph.base = Set.univ)
    (v : H.cosetGraph.core.graph.V) :
    vertexDegree H.cosetGraph.core.graph v = 2 * Fintype.card α := by
  rw [vertexDegree_def, outDegree_def]
  let f : { e : H.cosetGraph.core.graph.E // H.cosetGraph.core.graph.src e = v } → α × Bool :=
    fun e => H.cosetGraph.core.label e.1
  have hbij : Function.Bijective f := by
    refine ⟨injective_label_of_isFolded H.cosetGraph_isFolded.core v, ?_⟩
    intro l
    have he_mem : (v.1, l) ∈ H.cosetGraph.graph.coreDarts H.cosetGraph.base := by
      rw [hd]
      trivial
    let e_core : H.cosetGraph.core.graph.E := ⟨(v.1, l), he_mem⟩
    have hsrc_e : H.cosetGraph.core.graph.src e_core = v := Subtype.ext rfl
    refine ⟨⟨e_core, hsrc_e⟩, ?_⟩
    exact H.cosetGraph.core_label e_core
  have hcard := Nat.card_eq_of_bijective f hbij
  simpa [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool, mul_comm] using hcard

private theorem vertexDegree_subgroupGraph_eq_two_mul_of_coreDarts_eq_univ [Fintype α]
    (H : Subgroup (FreeGroup α))
    (hd : H.cosetGraph.graph.coreDarts H.cosetGraph.base = Set.univ)
    (v : H.subgroupGraph.graph.V) :
    vertexDegree H.subgroupGraph.graph v = 2 * Fintype.card α := by
  revert v
  rw [H.subgroupGraph_def]
  exact vertexDegree_cosetCore_eq_two_mul_of_coreDarts_eq_univ H hd

private theorem coreDarts_eq_univ_of_regular [Fintype α] (H : Subgroup (FreeGroup α))
    (hreg : ∀ v : H.subgroupGraph.graph.V,
      vertexDegree H.subgroupGraph.graph v = 2 * Fintype.card α) :
    H.cosetGraph.graph.coreDarts H.cosetGraph.base = Set.univ := by
  classical
  have hreg_core : ∀ v : H.cosetGraph.core.graph.V,
      vertexDegree H.cosetGraph.core.graph v = 2 * Fintype.card α := by
    rwa [← H.subgroupGraph_def]
  have hbij_out : ∀ v : H.cosetGraph.core.graph.V,
      Function.Bijective
        (fun e : { e : H.cosetGraph.core.graph.E // H.cosetGraph.core.graph.src e = v } =>
          H.cosetGraph.core.label e.1) := by
    intro v
    have hinj := injective_label_of_isFolded H.cosetGraph_isFolded.core v
    have : Finite { e : H.cosetGraph.core.graph.E // H.cosetGraph.core.graph.src e = v } :=
      Finite.of_injective _ hinj
    have hle : Nat.card (α × Bool) ≤
        Nat.card { e : H.cosetGraph.core.graph.E // H.cosetGraph.core.graph.src e = v } := by
      have hv := hreg_core v
      rw [vertexDegree_def, outDegree_def] at hv
      rw [hv]
      simp [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool, mul_comm]
    exact hinj.bijective_of_nat_card_le hle
  have hclosed : ∀ e : H.cosetGraph.graph.E,
      H.cosetGraph.graph.src e ∈ H.cosetGraph.graph.coreVertices H.cosetGraph.base →
      e ∈ H.cosetGraph.graph.coreDarts H.cosetGraph.base := by
    intro e hsrc
    let v : H.cosetGraph.core.graph.V := ⟨H.cosetGraph.graph.src e, hsrc⟩
    obtain ⟨⟨d, hd_src⟩, hd_lbl⟩ := (hbij_out v).2 (H.cosetGraph.label e)
    have hd_src_val : d.1.1 = H.cosetGraph.graph.src e := congrArg Subtype.val hd_src
    have hd_lbl_val : H.cosetGraph.label d.1 = H.cosetGraph.label e := by
      simpa [TauCeti.StallingsGraph.core_label] using hd_lbl
    have hd_eq_e : d.1 = e :=
      (TauCeti.StallingsGraph.isFolded_def H.cosetGraph).mp H.cosetGraph_isFolded
        d.1 e hd_src_val hd_lbl_val
    exact hd_eq_e ▸ d.2
  have hvert : ∀ q : H.cosetGraph.graph.V,
      q ∈ H.cosetGraph.graph.coreVertices H.cosetGraph.base := by
    intro q
    obtain ⟨p⟩ := H.cosetGraph_base_reachable q
    induction p with
    | nil => exact (H.cosetGraph.graph.mem_coreVertices_iff _ _).mpr (Or.inl rfl)
    | cons p e ih =>
      have hs : H.cosetGraph.graph.src e.1 ∈
          H.cosetGraph.graph.coreVertices H.cosetGraph.base := by
        rw [H.cosetGraph_src, show e.1.1 = _ from e.2.1]
        exact ih
      have he : e.1 ∈ H.cosetGraph.graph.coreDarts H.cosetGraph.base := hclosed e.1 hs
      have ht := H.cosetGraph.graph.tgt_mem_coreVertices H.cosetGraph.base he
      rw [show H.cosetGraph.graph.tgt e.1 = _ from e.2.2] at ht
      exact ht
  ext e
  simp only [Set.mem_univ, iff_true]
  exact hclosed e (hvert (H.cosetGraph.graph.src e))

private theorem coreVertices_eq_univ_of_coreDarts_eq_univ_any (H : Subgroup (FreeGroup α))
    (hd : H.cosetGraph.graph.coreDarts H.cosetGraph.base = Set.univ) :
    H.cosetGraph.graph.coreVertices H.cosetGraph.base = Set.univ := by
  ext q
  simp only [Set.mem_univ, iff_true]
  by_cases hq : q = H.cosetGraph.base
  · subst hq
    exact (H.cosetGraph.graph.mem_coreVertices_iff _ _).mpr (Or.inl rfl)
  · by_cases ha : Nonempty α
    · exact coreVertices_eq_univ_of_coreDarts_eq_univ H hd ▸ trivial
    · have : IsEmpty α := not_nonempty_iff.mp ha
      have : Subsingleton (FreeGroup α) := inferInstance
      exfalso
      apply hq
      induction q using QuotientGroup.induction_on with
      | H g =>
        rw [H.cosetGraph_base]
        have : g = 1 := Subsingleton.elim g 1
        subst this
        rfl

private noncomputable def cosetCoreVEquivCosetGraphV (H : Subgroup (FreeGroup α))
    (hverts : H.cosetGraph.graph.coreVertices H.cosetGraph.base = Set.univ) :
    H.cosetGraph.core.graph.V ≃ H.cosetGraph.graph.V :=
  Equiv.ofBijective (fun v => v.1)
    ⟨fun _ _ h => Subtype.ext h, fun q => ⟨⟨q, hverts ▸ trivial⟩, rfl⟩⟩

/-- Lemma `lem:properties_core` (3): `H.FiniteIndex` if and only if `H.subgroupGraph` is a finite
`2m`-regular graph. -/
theorem finiteIndex_iff_subgroupGraph_regular [Fintype α] (H : Subgroup (FreeGroup α)) :
    H.FiniteIndex ↔
      Finite H.subgroupGraph.graph.V ∧
        ∀ v : H.subgroupGraph.graph.V,
          vertexDegree H.subgroupGraph.graph v = 2 * Fintype.card α := by
  constructor
  · intro _
    have hV_fin : Finite H.cosetGraph.graph.V := Subgroup.finite_quotient_of_finiteIndex
    have hsg_fin : Finite H.subgroupGraph.graph.V := by
      rw [H.subgroupGraph_def, TauCeti.StallingsGraph.core_graph]
      exact inferInstance
    refine ⟨hsg_fin, fun v => ?_⟩
    apply vertexDegree_subgroupGraph_eq_two_mul_of_coreDarts_eq_univ
    ext e
    simp only [Set.mem_univ, iff_true]
    exact exists_reduced_loop_of_finiteIndex H e
  · rintro ⟨hfin, hreg⟩
    have hd : H.cosetGraph.graph.coreDarts H.cosetGraph.base = Set.univ :=
      coreDarts_eq_univ_of_regular H hreg
    have hverts := coreVertices_eq_univ_of_coreDarts_eq_univ_any H hd
    have hfin_core : Finite H.cosetGraph.core.graph.V := by
      rwa [← H.subgroupGraph_def]
    have : Finite (FreeGroup α ⧸ H) :=
      Finite.of_equiv H.cosetGraph.core.graph.V (cosetCoreVEquivCosetGraphV H hverts)
    exact Subgroup.finiteIndex_of_finite_quotient

/-- When `H` has finite index, `H.index` equals the number of vertices of `H.subgroupGraph`. -/
theorem index_eq_natCard_subgroupGraph_of_finiteIndex (H : Subgroup (FreeGroup α))
    [H.FiniteIndex] :
    H.index = Nat.card H.subgroupGraph.graph.V := by
  have hd : H.cosetGraph.graph.coreDarts H.cosetGraph.base = Set.univ := by
    ext e
    simp only [Set.mem_univ, iff_true]
    exact exists_reduced_loop_of_finiteIndex H e
  have hverts := coreVertices_eq_univ_of_coreDarts_eq_univ_any H hd
  rw [← natCard_cosetGraph_V H, H.subgroupGraph_def]
  exact (Nat.card_congr (cosetCoreVEquivCosetGraphV H hverts)).symm

/-- Formalization Note #2 counterexample: the trivial subgroup `⊥` of `FreeGroup (Fin 2)` is
normal, yet its extended core has only one vertex (the base) of degree `0 ≠ 2 * 2 = 4`. -/
theorem erratum_normal_bot_not_regular :
    (⊥ : Subgroup (FreeGroup (Fin 2))).Normal ∧
      vertexDegree (⊥ : Subgroup (FreeGroup (Fin 2))).subgroupGraph.graph
          (⊥ : Subgroup (FreeGroup (Fin 2))).subgroupGraph.base = 0 ∧
        0 ≠ 2 * Fintype.card (Fin 2) := by
  refine ⟨inferInstance, ?_, by decide⟩
  have hbase :
      vertexDegree (⊥ : Subgroup (FreeGroup (Fin 2))).subgroupGraph.graph
          (⊥ : Subgroup (FreeGroup (Fin 2))).subgroupGraph.base =
        vertexDegree (⊥ : Subgroup (FreeGroup (Fin 2))).cosetGraph.core.graph
          (⊥ : Subgroup (FreeGroup (Fin 2))).cosetGraph.core.base := by
    rw [Subgroup.subgroupGraph_def]
  rw [hbase, vertexDegree_def, outDegree_def]
  have hempty :
      IsEmpty { e : (⊥ : Subgroup (FreeGroup (Fin 2))).cosetGraph.core.graph.E //
        (⊥ : Subgroup (FreeGroup (Fin 2))).cosetGraph.core.graph.src e =
          (⊥ : Subgroup (FreeGroup (Fin 2))).cosetGraph.core.base } := by
    refine ⟨fun e => ?_⟩
    obtain ⟨p, hp_red, hp_mem⟩ :=
      ((⊥ : Subgroup (FreeGroup (Fin 2))).cosetGraph.graph.mem_coreDarts_iff _ _).mp e.1.2
    have hp_read : (⊥ : Subgroup (FreeGroup (Fin 2))).cosetGraph.read p ∈
        (⊥ : Subgroup (FreeGroup (Fin 2))).cosetGraph.subgroup
          (⊥ : Subgroup (FreeGroup (Fin 2))).cosetGraph.base :=
      (⊥ : Subgroup (FreeGroup (Fin 2))).cosetGraph.read_mem_subgroup p
    rw [Subgroup.cosetGraph_subgroup, Subgroup.mem_bot] at hp_read
    have hword_red := (⊥ : Subgroup (FreeGroup (Fin 2))).cosetGraph_isFolded.isReduced_word
      _ p hp_red
    have hmk : FreeGroup.mk ((⊥ : Subgroup (FreeGroup (Fin 2))).cosetGraph.word p) =
        FreeGroup.mk [] := by
      rw [← (⊥ : Subgroup (FreeGroup (Fin 2))).cosetGraph.read_eq_mk_word, hp_read,
        ← FreeGroup.one_eq_mk]
    have hnil : (⊥ : Subgroup (FreeGroup (Fin 2))).cosetGraph.word p = [] :=
      hword_red.eq_of_mk_eq FreeGroup.IsReduced.nil hmk
    cases p with
    | nil =>
      exact absurd hp_mem (by
        rw [TauCeti.SerreGraph.Path.darts_nil]
        simp)
    | cons _ _ => simp [(⊥ : Subgroup (FreeGroup (Fin 2))).cosetGraph.word_cons] at hnil
  exact Nat.card_of_isEmpty

private theorem exists_reduced_loop_of_normal_ne_bot [Finite α] (H : Subgroup (FreeGroup α))
    [H.Normal] (hH : H ≠ ⊥) (e : H.cosetGraph.graph.E) :
    e ∈ H.cosetGraph.graph.coreDarts H.cosetGraph.base := by
  classical
  let _ := Fintype.ofFinite α
  by_cases hsub : Subsingleton α
  · by_cases hne : Nonempty α
    · obtain ⟨a⟩ := hne
      have : Nontrivial H := (Subgroup.nontrivial_iff_ne_bot H).mpr hH
      obtain ⟨⟨h, hmem⟩, hhne1⟩ := exists_ne (1 : H)
      have hne1 : h ≠ 1 := fun h1 => hhne1 (Subtype.ext h1)
      have htop : Subgroup.closure ({FreeGroup.of a} : Set (FreeGroup α)) = ⊤ := by
        rw [Subgroup.eq_top_iff']
        intro g
        induction g using FreeGroup.induction_on with
        | one => exact Subgroup.one_mem _
        | of b =>
          rw [Subsingleton.elim b a]
          exact Subgroup.subset_closure rfl
        | inv_of b _ =>
          rw [Subsingleton.elim b a]
          exact Subgroup.inv_mem _ (Subgroup.subset_closure rfl)
        | mul x y hx hy => exact Subgroup.mul_mem _ hx hy
      have hfind : ∃ n : ℕ, 0 < n ∧ (FreeGroup.of a) ^ n ∈ H := by
        have hcl : h ∈ Subgroup.closure ({FreeGroup.of a} : Set (FreeGroup α)) :=
          htop ▸ Subgroup.mem_top _
        obtain ⟨z, hz⟩ := Subgroup.mem_closure_singleton.mp hcl
        have hz0 : z ≠ 0 := by
          intro h0
          apply hne1
          rw [← hz, h0, zpow_zero]
        refine ⟨z.natAbs, Int.natAbs_pos.mpr hz0, ?_⟩
        rcases Int.natAbs_eq z with hpos | hneg
        · rw [← zpow_natCast, ← hpos, hz]
          exact hmem
        · have hneg' : (z.natAbs : ℤ) = -z := by omega
          rw [← zpow_natCast, hneg', zpow_neg, hz]
          exact H.inv_mem hmem
      obtain ⟨n, hn_pos, hn_mem⟩ := hfind
      let φ : FreeGroup α →* Multiplicative (ZMod n) :=
        FreeGroup.lift fun _ => Multiplicative.ofAdd (1 : ZMod n)
      have hker_le : φ.ker ≤ H := by
        intro g hg
        have hcl : g ∈ Subgroup.closure ({FreeGroup.of a} : Set (FreeGroup α)) :=
          htop ▸ Subgroup.mem_top _
        obtain ⟨z, rfl⟩ := Subgroup.mem_closure_singleton.mp hcl
        have hφg : φ (FreeGroup.of a ^ z) = 1 := hg
        have hφ_of : φ (FreeGroup.of a) = Multiplicative.ofAdd (1 : ZMod n) :=
          FreeGroup.lift_apply_of
        rw [map_zpow, hφ_of, ← ofAdd_zsmul, zsmul_one] at hφg
        have hzmod : (z : ZMod n) = 0 := Multiplicative.ofAdd.injective hφg
        obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z n).mp hzmod
        rw [hq, zpow_mul, zpow_natCast]
        exact H.zpow_mem hn_mem q
      have : NeZero n := ⟨hn_pos.ne'⟩
      have : Finite (Multiplicative (ZMod n)) := Finite.of_equiv (ZMod n) Multiplicative.toAdd
      have : Finite (FreeGroup α ⧸ φ.ker) :=
        Finite.of_injective _ (QuotientGroup.kerLift_injective φ)
      have : φ.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
      have : H.FiniteIndex := Subgroup.finiteIndex_of_le hker_le
      exact exists_reduced_loop_of_finiteIndex H e
    · exfalso
      have : IsEmpty α := not_nonempty_iff.mp hne
      have : Subsingleton (FreeGroup α) := inferInstance
      exact hH (Subgroup.eq_bot_of_subsingleton H)
  · have hnt : Nontrivial α := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨q, l⟩ := e
    have : Nontrivial H := (Subgroup.nontrivial_iff_ne_bot H).mpr hH
    obtain ⟨⟨h, hh_mem⟩, hh_ne1⟩ := exists_ne (1 : H)
    have hh_ne1' : h ≠ 1 := fun h1 => hh_ne1 (Subtype.ext h1)
    have hh_word_ne : h.toWord ≠ [] := by
      intro hnil
      exact hh_ne1' (FreeGroup.toWord_eq_nil_iff.mp hnil)
    let hfirst := h.toWord.head hh_word_ne
    let hlast := h.toWord.getLast hh_word_ne
    let forbidden_b : Finset (α × Bool) := {(hfirst.1, !hfirst.2), hlast}
    have hcard4 : 4 ≤ Fintype.card (α × Bool) := by
      have h2 : 2 ≤ Fintype.card α := Fintype.one_lt_card
      rw [Fintype.card_prod, Fintype.card_bool]
      omega
    have hfb : forbidden_b.card ≤ 2 := Finset.card_le_two
    have hb_exists : ∃ b : α × Bool, b ∉ forbidden_b := by
      by_contra hnone
      push Not at hnone
      have hle := Finset.card_le_card (fun x _ => hnone x : Finset.univ ⊆ forbidden_b)
      rw [Finset.card_univ] at hle
      omega
    obtain ⟨b, hb_mem⟩ := hb_exists
    dsimp only [forbidden_b] at hb_mem
    have hb1 : b ≠ (hfirst.1, !hfirst.2) := fun heq =>
      hb_mem (Finset.mem_insert.mpr (Or.inl heq))
    have hb2 : b ≠ hlast := fun heq =>
      hb_mem (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr heq)))
    let binv : α × Bool := (b.1, !b.2)
    let forbidden_d1 : Finset (α × Bool) := {b, binv, l}
    have hfd1 : forbidden_d1.card ≤ 3 := Finset.card_le_three
    have hd1_exists : ∃ d₁ : α × Bool, d₁ ∉ forbidden_d1 := by
      by_contra hnone
      push Not at hnone
      have hle := Finset.card_le_card (fun x _ => hnone x : Finset.univ ⊆ forbidden_d1)
      rw [Finset.card_univ] at hle
      omega
    obtain ⟨d₁, hd1_mem⟩ := hd1_exists
    dsimp only [forbidden_d1] at hd1_mem
    have hd1_nebi : d₁ ≠ binv := fun heq =>
      hd1_mem (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl heq))))
    have hd1_nel : d₁ ≠ l := fun heq =>
      hd1_mem (Finset.mem_insert.mpr
        (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr heq)))))
    let linv : α × Bool := (l.1, !l.2)
    let forbidden_d2 : Finset (α × Bool) := {b, binv, linv}
    have hfd2 : forbidden_d2.card ≤ 3 := Finset.card_le_three
    have hd2_exists : ∃ d₂ : α × Bool, d₂ ∉ forbidden_d2 := by
      by_contra hnone
      push Not at hnone
      have hle := Finset.card_le_card (fun x _ => hnone x : Finset.univ ⊆ forbidden_d2)
      rw [Finset.card_univ] at hle
      omega
    obtain ⟨d₂, hd2_mem⟩ := hd2_exists
    dsimp only [forbidden_d2] at hd2_mem
    have hd2_nebi : d₂ ≠ binv := fun heq =>
      hd2_mem (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl heq))))
    have hd2_neli : d₂ ≠ linv := fun heq =>
      hd2_mem (Finset.mem_insert.mpr
        (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr heq)))))
    obtain ⟨p₀⟩ := H.cosetGraph_base_reachable q
    let x := H.cosetGraph.read p₀
    have hqx : Subgroup.cosetStep H H.cosetGraph.base x = q := by
      simpa [x] using (H.cosetGraph_path_endpoint p₀).symm
    let n₁ := x.toWord.length + 1
    let u₁_word := List.replicate n₁ d₁ ++ [b]
    have hu₁_red : FreeGroup.IsReduced u₁_word := by
      refine isReduced_append_of_getLast?_ne (isReduced_replicate_letter n₁ d₁)
        FreeGroup.IsReduced.singleton ?_
      intro a ha c hc hc_eq
      have hlast : (List.replicate n₁ d₁).getLast? = some d₁ := by
        simp [n₁, List.replicate_succ']
      rw [hlast, Option.mem_def, Option.some.injEq] at ha
      rw [List.head?_singleton, Option.mem_def, Option.some.injEq] at hc
      subst ha hc
      exact hd1_nebi (prod_eq_inv_of_inv_eq hc_eq.symm)
    let z₁_word := u₁_word ++ h.toWord ++ FreeGroup.invRev u₁_word
    have hz₁_red : FreeGroup.IsReduced z₁_word := by
      refine FreeGroup.IsReduced.append_append_invRev hu₁_red FreeGroup.isReduced_toWord
        hh_word_ne ?_ ?_
      · intro a ha
        have hab : a = b := by
          have : a ∈ ([b] : List (α × Bool)).getLast? := by simpa [u₁_word] using ha
          exact (Option.some.inj (Option.mem_def.mp (by simpa using this))).symm
        rw [hab, List.head?_eq_some_head hh_word_ne, Option.mem_def, Option.some.injEq]
        intro heq
        exact hb1 (prod_eq_inv_of_inv_eq heq.symm)
      · intro a ha
        have hab : a = b := by
          have : a ∈ ([b] : List (α × Bool)).getLast? := by simpa [u₁_word] using ha
          exact (Option.some.inj (Option.mem_def.mp (by simpa using this))).symm
        rw [hab, List.getLast?_eq_some_getLast hh_word_ne, Option.mem_def, Option.some.injEq]
        exact hb2.symm
    let z₁ := FreeGroup.mk z₁_word
    have hz₁_mem : z₁ ∈ H := by
      have hz₁_conj : z₁ = FreeGroup.mk u₁_word * h * (FreeGroup.mk u₁_word)⁻¹ := by
        dsimp only [z₁, z₁_word]
        rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, FreeGroup.mk_toWord]
      rw [hz₁_conj]
      exact Subgroup.Normal.conj_mem h hh_mem _
    let y₁ := x * z₁
    have hy₁_coset : Subgroup.cosetStep H H.cosetGraph.base y₁ = q := by
      have hy₁_eq : Subgroup.cosetStep H H.cosetGraph.base (x * z₁) =
          Subgroup.cosetStep H H.cosetGraph.base x := by
        have hx_conj : x * z₁ * x⁻¹ ∈ H := Subgroup.Normal.conj_mem z₁ hz₁_mem x
        rw [Subgroup.cosetGraph_base]
        simp only [Subgroup.cosetStep_mk, mul_one]
        rw [QuotientGroup.eq]
        simpa [mul_inv_rev, mul_assoc] using hx_conj
      exact hy₁_eq.trans hqx
    have hy₁_ends : y₁.toWord.getLast? = some (d₁.1, !d₁.2) := by
      let x₂' := List.replicate x.toWord.length d₁ ++ [b] ++
        FreeGroup.invRev h.toWord ++ FreeGroup.invRev u₁_word
      have hsplit : [d₁] ++ x₂' = FreeGroup.invRev z₁_word := by
        dsimp only [z₁_word, x₂']
        conv_rhs =>
          rw [FreeGroup.invRev_append, FreeGroup.invRev_invRev, FreeGroup.invRev_append]
          lhs
          dsimp only [u₁_word, n₁]
          rw [List.replicate_succ, ← List.singleton_append]
        simp only [List.append_assoc]
      have hred_split : FreeGroup.IsReduced ([d₁] ++ x₂') := by
        rw [hsplit]
        exact hz₁_red.invRev
      have hnot_pref : ¬ FreeGroup.invRev x₂' <+: (x⁻¹).toWord := by
        intro hpref
        have hlen := hpref.length_le
        rw [FreeGroup.toWord_inv, FreeGroup.invRev_length, FreeGroup.invRev_length] at hlen
        simp only [List.length_append, List.length_replicate, List.length_singleton, x₂'] at hlen
        omega
      have hpref := FreeGroup.prefix_toWord_mk_append_mul hred_split hnot_pref
      rw [hsplit] at hpref
      have hy₁_inv : FreeGroup.mk (FreeGroup.invRev z₁_word) * x⁻¹ = y₁⁻¹ := by
        simp [y₁, z₁, FreeGroup.inv_mk, mul_inv_rev]
      rw [hy₁_inv, FreeGroup.toWord_inv] at hpref
      obtain ⟨rest, hrest⟩ := hpref
      have hinv := congrArg FreeGroup.invRev hrest
      rw [FreeGroup.invRev_invRev, List.singleton_append, FreeGroup.invRev_cons] at hinv
      have hsin : FreeGroup.invRev [d₁] = [(d₁.1, !d₁.2)] := rfl
      rw [← hinv, hsin, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton]
    let y₂ := y₁ * FreeGroup.mk [l]
    have hy₂_word : y₂.toWord = y₁.toWord ++ [l] := by
      have hred_y₂ : FreeGroup.IsReduced (y₁.toWord ++ [l]) := by
        refine isReduced_append_of_getLast?_ne FreeGroup.isReduced_toWord
          FreeGroup.IsReduced.singleton ?_
        intro a ha c hc hne
        rw [hy₁_ends, Option.mem_def, Option.some.injEq] at ha
        rw [List.head?_singleton, Option.mem_def, Option.some.injEq] at hc
        rw [← ha, ← hc] at hne
        apply hd1_nel
        ext <;> simp_all
      have hy₂_mk : y₂ = FreeGroup.mk (y₁.toWord ++ [l]) := by
        dsimp only [y₂]
        rw [← FreeGroup.mul_mk, FreeGroup.mk_toWord]
      rw [hy₂_mk, FreeGroup.toWord_mk, hred_y₂.reduce_eq]
    let u₂_word : List (α × Bool) := [d₂, b]
    have hu₂_red : FreeGroup.IsReduced u₂_word := by
      rw [FreeGroup.isReduced_cons_cons]
      refine ⟨fun h1 => ?_, FreeGroup.IsReduced.singleton⟩
      by_contra h2
      apply hd2_nebi
      rcases d₂ with ⟨d21, d22⟩
      rcases b with ⟨b1, b2⟩
      cases d22 <;> cases b2 <;> simp_all [binv]
    let z₂_word := u₂_word ++ h.toWord ++ FreeGroup.invRev u₂_word
    have hz₂_red : FreeGroup.IsReduced z₂_word := by
      refine FreeGroup.IsReduced.append_append_invRev hu₂_red FreeGroup.isReduced_toWord
        hh_word_ne ?_ ?_
      · intro a ha
        have hab : a = b := by
          have : a ∈ ([b] : List (α × Bool)).getLast? := by simpa [u₂_word] using ha
          exact (Option.some.inj (Option.mem_def.mp (by simpa using this))).symm
        rw [hab, List.head?_eq_some_head hh_word_ne, Option.mem_def, Option.some.injEq]
        intro heq
        exact hb1 (prod_eq_inv_of_inv_eq heq.symm)
      · intro a ha
        have hab : a = b := by
          have : a ∈ ([b] : List (α × Bool)).getLast? := by simpa [u₂_word] using ha
          exact (Option.some.inj (Option.mem_def.mp (by simpa using this))).symm
        rw [hab, List.getLast?_eq_some_getLast hh_word_ne, Option.mem_def, Option.some.injEq]
        exact hb2.symm
    let z₂ := FreeGroup.mk z₂_word
    have hz₂_mem : z₂ ∈ H := by
      have hz₂_conj : z₂ = FreeGroup.mk u₂_word * h * (FreeGroup.mk u₂_word)⁻¹ := by
        dsimp only [z₂, z₂_word]
        rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, FreeGroup.mk_toWord]
      rw [hz₂_conj]
      exact Subgroup.Normal.conj_mem h hh_mem _
    let w_loop := y₂.toWord ++ z₂_word ++ FreeGroup.invRev y₂.toWord
    have hz₂_ne : z₂_word ≠ [] := by simp [z₂_word, u₂_word]
    have hw_loop_red : FreeGroup.IsReduced w_loop := by
      refine FreeGroup.IsReduced.append_append_invRev FreeGroup.isReduced_toWord hz₂_red
        hz₂_ne ?_ ?_
      · intro a ha
        have hal : a = l := by
          rw [hy₂_word, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha
          exact ha.symm
        rw [hal]
        have hz₂_head : z₂_word.head? = some d₂ := by simp [z₂_word, u₂_word]
        rw [hz₂_head, Option.mem_def, Option.some.injEq]
        exact hd2_neli
      · intro a ha
        have hal : a = l := by
          rw [hy₂_word, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha
          exact ha.symm
        rw [hal]
        have hz₂_last : z₂_word.getLast? = some (d₂.1, !d₂.2) := by
          have hinv2 : FreeGroup.invRev u₂_word = [binv, (d₂.1, !d₂.2)] := rfl
          dsimp only [z₂_word]
          rw [hinv2, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_cons_cons, List.getLast?_singleton]
        rw [hz₂_last, Option.mem_def, Option.some.injEq]
        intro hEq
        exact hd2_neli (prod_eq_inv_of_inv_eq hEq)
    have hw_loop_mem : FreeGroup.mk w_loop ∈ H := by
      have hw_mk : FreeGroup.mk w_loop = y₂ * z₂ * y₂⁻¹ := by
        dsimp only [w_loop, z₂]
        rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, FreeGroup.mk_toWord]
      rw [hw_mk]
      exact Subgroup.Normal.conj_mem z₂ hz₂_mem y₂
    have hi : y₁.toWord.length < w_loop.length := by
      simp [w_loop, hy₂_word]
    have htake : w_loop.take y₁.toWord.length = y₁.toWord := by
      simp only [w_loop, List.append_assoc, hy₂_word]
      rw [List.take_append_of_le_length (by simp), List.take_length]
    have hget : w_loop[y₁.toWord.length] = l := by
      have hlen1 : y₁.toWord.length < y₂.toWord.length := by simp [hy₂_word]
      simp only [w_loop, List.append_assoc]
      rw [List.getElem_append_left hlen1]
      simp [hy₂_word]
    have hcoset :
        Subgroup.cosetStep H H.cosetGraph.base
          (FreeGroup.mk (w_loop.take y₁.toWord.length)) = q := by
      rw [htake, FreeGroup.mk_toWord]
      exact hy₁_coset
    have hdart := mem_coreDarts_of_reduced_loop_word H w_loop hw_loop_red hw_loop_mem hi
    rw [hcoset, hget] at hdart
    exact hdart

/-- Repaired Lemma `lem:properties_core` (4): for `H ≠ ⊥` (or when `α` is empty), `H` is normal
in `FreeGroup α` if and only if `H.subgroupGraph` is `2m`-regular and every vertex can serve as
the base vertex of an isomorphic based labelled graph. -/
theorem normal_iff_subgroupGraph_regular_and_root_homogeneous [Fintype α]
    (H : Subgroup (FreeGroup α)) (hH : H ≠ ⊥ ∨ IsEmpty α) :
    H.Normal ↔
      (∀ v : H.subgroupGraph.graph.V, vertexDegree H.subgroupGraph.graph v = 2 * Fintype.card α) ∧
        ∀ v : H.subgroupGraph.graph.V,
          Nonempty (TauCeti.StallingsGraph.Iso H.subgroupGraph
            { graph := H.subgroupGraph.graph
              base := v
              label := H.subgroupGraph.label
              label_rev := H.subgroupGraph.label_rev }) := by
  classical
  by_cases hEmpty : IsEmpty α
  · have : Subsingleton (FreeGroup α) := inferInstance
    have hNorm : H.Normal := ⟨fun h hh g => by rw [Subsingleton.elim (g * h * g⁻¹) h]; exact hh⟩
    have hemptyE : IsEmpty H.subgroupGraph.graph.E := by
      rw [H.subgroupGraph_def]
      exact ⟨fun e => hEmpty.false e.1.2.1⟩
    have hreg : ∀ v : H.subgroupGraph.graph.V,
        vertexDegree H.subgroupGraph.graph v = 2 * Fintype.card α := by
      intro v
      rw [vertexDegree_def, outDegree_def, Fintype.card_eq_zero, mul_zero]
      have : IsEmpty { e : H.subgroupGraph.graph.E // H.subgroupGraph.graph.src e = v } :=
        ⟨fun e => hemptyE.false e.1⟩
      exact Nat.card_of_isEmpty
    have hiso : ∀ v : H.subgroupGraph.graph.V,
        Nonempty (TauCeti.StallingsGraph.Iso H.subgroupGraph
          { graph := H.subgroupGraph.graph
            base := v
            label := H.subgroupGraph.label
            label_rev := H.subgroupGraph.label_rev }) := by
      intro v
      obtain ⟨hreach, _⟩ := (H.subgroupGraph.graph.isCore_iff H.subgroupGraph.base).mp
        H.subgroupGraph_isCore
      obtain ⟨p⟩ := hreach v
      have hv : v = H.subgroupGraph.base := by
        cases p with
        | nil => rfl
        | cons _ e => exact False.elim (hemptyE.false e.1)
      rw [hv]
      exact ⟨TauCeti.StallingsGraph.Iso.refl _⟩
    exact ⟨fun _ => ⟨hreg, hiso⟩, fun _ => hNorm⟩
  · have hne : Nonempty α := not_isEmpty_iff.mp hEmpty
    have hHne : H ≠ ⊥ := hH.elim id fun hem => False.elim (hEmpty hem)
    constructor
    · intro hNorm
      have hd : H.cosetGraph.graph.coreDarts H.cosetGraph.base = Set.univ := by
        ext e
        simp only [Set.mem_univ, iff_true]
        exact exists_reduced_loop_of_normal_ne_bot H hHne e
      refine ⟨vertexDegree_subgroupGraph_eq_two_mul_of_coreDarts_eq_univ H hd, ?_⟩
      have hverts : H.cosetGraph.graph.coreVertices H.cosetGraph.base = Set.univ :=
        coreVertices_eq_univ_of_coreDarts_eq_univ H hd
      rw [H.subgroupGraph_def]
      intro v
      let q₀ : FreeGroup α ⧸ H := v.1
      have hmul_cosetStep : ∀ (r : FreeGroup α ⧸ H) (g : FreeGroup α),
          Subgroup.cosetStep H (r * q₀) g = Subgroup.cosetStep H r g * q₀ := by
        intro r g
        induction r using QuotientGroup.induction_on with
        | H y =>
          induction q₀ using QuotientGroup.induction_on with
          | H k =>
            rw [← QuotientGroup.mk_mul, Subgroup.cosetStep_mk, Subgroup.cosetStep_mk,
              ← QuotientGroup.mk_mul, mul_assoc]
      let eV : H.cosetGraph.core.graph.V ≃ H.cosetGraph.core.graph.V := {
        toFun := fun x => ⟨x.1 * q₀, (Set.ext_iff.mp hverts _).mpr trivial⟩
        invFun := fun x => ⟨x.1 * q₀⁻¹, (Set.ext_iff.mp hverts _).mpr trivial⟩
        left_inv := fun x => Subtype.ext (by simp [mul_assoc])
        right_inv := fun x => Subtype.ext (by simp [mul_assoc]) }
      let eE : H.cosetGraph.core.graph.E ≃ H.cosetGraph.core.graph.E := {
        toFun := fun e => ⟨(e.1.1 * q₀, e.1.2), (Set.ext_iff.mp hd _).mpr trivial⟩
        invFun := fun e => ⟨(e.1.1 * q₀⁻¹, e.1.2), (Set.ext_iff.mp hd _).mpr trivial⟩
        left_inv := fun e => Subtype.ext (Prod.ext (by simp [mul_assoc]) rfl)
        right_inv := fun e => Subtype.ext (Prod.ext (by simp [mul_assoc]) rfl) }
      refine ⟨{
        vertexEquiv := eV
        dartEquiv := eE
        map_src := fun e => Subtype.ext rfl
        map_rev := fun e => by
          apply Subtype.ext
          change (((H.cosetGraph.graph.core H.cosetGraph.base).rev e).1.1 * q₀,
            ((H.cosetGraph.graph.core H.cosetGraph.base).rev e).1.2) =
            ((H.cosetGraph.graph.core H.cosetGraph.base).rev (eE e)).1
          have hrev₁ :
              ((H.cosetGraph.graph.core H.cosetGraph.base).rev e).1 =
                H.cosetGraph.graph.rev e.1 := rfl
          have hrev₂ :
              ((H.cosetGraph.graph.core H.cosetGraph.base).rev (eE e)).1 =
                H.cosetGraph.graph.rev (eE e).1 := rfl
          rw [hrev₁, hrev₂]
          apply Prod.ext
          · rw [← H.cosetGraph_src (H.cosetGraph.graph.rev e.1),
              ← H.cosetGraph_src (H.cosetGraph.graph.rev (eE e).1),
              H.cosetGraph.graph.src_rev, H.cosetGraph.graph.src_rev,
              H.cosetGraph_tgt, H.cosetGraph_tgt]
            exact (hmul_cosetStep e.1.1 (FreeGroup.mk [e.1.2])).symm
          · rw [← H.cosetGraph_label (H.cosetGraph.graph.rev e.1),
              ← H.cosetGraph_label (H.cosetGraph.graph.rev (eE e).1),
              H.cosetGraph.label_rev, H.cosetGraph.label_rev,
              H.cosetGraph_label, H.cosetGraph_label]
            rfl
        map_base := Subtype.ext (by
          change (H.cosetGraph.core.base).1 * q₀ = q₀
          rw [TauCeti.StallingsGraph.core_base, TauCeti.SerreGraph.coreBase_val,
            H.cosetGraph_base]
          exact one_mul q₀)
        map_label := fun e => by
          change H.cosetGraph.core.label (eE e) = H.cosetGraph.core.label e
          rw [TauCeti.StallingsGraph.core_label, TauCeti.StallingsGraph.core_label]
          rfl }⟩
    · rintro ⟨hreg, hiso⟩
      have hconj_letter : ∀ (l : α × Bool) (h : FreeGroup α),
          h ∈ H → FreeGroup.mk [l] * h * (FreeGroup.mk [l])⁻¹ ∈ H := by
        intro l h hh
        let v₀ := H.subgroupGraph.base
        have hinj := injective_label_of_isFolded H.subgroupGraph_isFolded v₀
        have : Finite { e : H.subgroupGraph.graph.E // H.subgroupGraph.graph.src e = v₀ } :=
          Finite.of_injective _ hinj
        have hle : Nat.card (α × Bool) ≤
            Nat.card { e : H.subgroupGraph.graph.E // H.subgroupGraph.graph.src e = v₀ } := by
          have hv := hreg v₀
          rw [vertexDegree_def, outDegree_def] at hv
          rw [hv]
          simp [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool, mul_comm]
        have hbij := hinj.bijective_of_nat_card_le hle
        obtain ⟨⟨e, he_src⟩, he_lbl⟩ := hbij.2 l
        let v := H.subgroupGraph.graph.tgt e
        let eHom : @Quiver.Hom H.subgroupGraph.graph.V H.subgroupGraph.graph.toQuiver v₀ v :=
          ⟨e, he_src, rfl⟩
        have hread : H.subgroupGraph.read eHom.toPath = FreeGroup.mk [l] := by
          rw [H.subgroupGraph.read_toPath, ← he_lbl]
        have hconj := H.subgroupGraph.subgroup_conj eHom.toPath
        rw [hread] at hconj
        obtain ⟨iso⟩ := hiso v
        have heq_sub : H.subgroupGraph.subgroup v₀ = H.subgroupGraph.subgroup v := by
          have hs := iso.subgroup_eq
          have hTv :
              ({ graph := H.subgroupGraph.graph
                 base := v
                 label := H.subgroupGraph.label
                 label_rev := H.subgroupGraph.label_rev } :
                TauCeti.StallingsGraph α).subgroup v =
              H.subgroupGraph.subgroup v := by
            ext g
            simp only [TauCeti.StallingsGraph.mem_subgroup_iff,
              TauCeti.StallingsGraph.read_eq_weight]
          exact hs.trans hTv
        rw [H.subgroupGraph_subgroup] at hconj heq_sub
        have hh' : h ∈ (H.map (MulAut.conj (FreeGroup.mk [l])⁻¹).toMonoidHom) := by
          rw [← hconj, ← heq_sub]
          exact hh
        obtain ⟨k, hk, hkeq⟩ := Subgroup.mem_map.mp hh'
        change (FreeGroup.mk [l])⁻¹ * k * ((FreeGroup.mk [l])⁻¹)⁻¹ = h at hkeq
        rw [inv_inv] at hkeq
        have hres : FreeGroup.mk [l] * h * (FreeGroup.mk [l])⁻¹ = k := by
          rw [← hkeq]
          simp only [mul_assoc, mul_inv_cancel, mul_one]
          rw [← mul_assoc, mul_inv_cancel, one_mul]
        exact hres ▸ hk
      refine ⟨fun h hh g => ?_⟩
      induction g using FreeGroup.induction_on generalizing h with
      | one => simpa using hh
      | of a => exact hconj_letter (a, true) h hh
      | inv_of a _ =>
        have hinv : (FreeGroup.of a)⁻¹ = FreeGroup.mk [(a, false)] :=
          (FreeGroup.inv_mk_singleton (a, true)).symm
        simpa [← hinv] using hconj_letter (a, false) h hh
      | mul x y hx hy =>
        have hmul : (x * y) * h * (x * y)⁻¹ = x * (y * h * y⁻¹) * x⁻¹ := by
          rw [mul_inv_rev]
          simp only [mul_assoc]
        rw [hmul]
        exact hx _ (hy h hh)

end FiniteIndexAndNormalCores

end Papers.arxiv_2106_11552
