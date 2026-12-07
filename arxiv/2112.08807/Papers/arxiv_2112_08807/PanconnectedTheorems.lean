module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samvel Kh. Darbinyan, Gregory Z. Gutin, "On
   d-panconnected tournaments with large semidegrees", arXiv:2112.08807 (v1),
   https://arxiv.org/abs/2112.08807, DOI: https://doi.org/10.1016/j.disc.2022.112931. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_08807.MainProof
public import Papers.arxiv_2112_08807.SmallOrders

/-!
# Panconnectivity and Arc-Pancyclicity Theorems for Semidegree-Bounded Tournaments

This module completes Section 1 (`main.tex`, L86–161) of Darbinyan
and Gutin (`arXiv:2112.08807v1`) under standard Lean axioms, assembling the path-extension engine
(`MainProof.lean`), the preliminary `3`-path dichotomy (`Preliminaries.lean`), and the small-order
and exceptional-family analyses (`SmallOrders.lean`, `FamilyG.lean`) to prove every main theorem,
remark, corollary, and classical consequence stated in Section 1:

1. **Order-`9` regular tournaments and Moon's embedding** (`isStronglyPanconnected_of_card_eq_nine`,
   `theorem_1_3`, `remark_1` — `main.tex`  L109–110 and Remark 1 L127–128).
2. **`m`-irregular panconnectivity dichotomy and semidegree reformulation** (`theorem_1_6_eq`,
   `theorem_1_6`, `remark_2` — `main.tex`  L136–147 and Remark 2 L149–152).
3. **Consequences (i)–(iii) and classical / prior results** (`main.tex` L86–116, L154–161):
   - Alspach–Reid–Roselle (`alspach_reid_roselle_regular_isStronglyPanconnected`) and Alspach
     (`alspach_regular_isArcPancyclic`) for regular tournaments;
   - Darbinyan (`darbinyan_almostRegular_isStronglyPanconnected`) and Jacobsen
     (`jacobsen_almostRegular_isDArcPancyclic_four`) for almost regular tournaments;
   - Thomassen's theorem (`theorem_1_1`, `theorem_1_1_eq` —  L93–95);
   - Darbinyan's deleted-vertex theorems and corollary (`theorem_1_2_i`, `theorem_1_2_ii`,
     `theorem_1_2`, `corollary_1_4`, `corollary_1_4_eq` —  L99–105,
     L115–116).

## Main declarations

- `Papers.arxiv_2112_08807.isStronglyPanconnected_of_card_eq_nine`
- `Papers.arxiv_2112_08807.theorem_1_3`, `Papers.arxiv_2112_08807.remark_1`
- `Papers.arxiv_2112_08807.theorem_1_6_eq`, `Papers.arxiv_2112_08807.theorem_1_6`,
  `Papers.arxiv_2112_08807.remark_2`, `Papers.arxiv_2112_08807.remark_2_i`,
  `Papers.arxiv_2112_08807.remark_2_ii`
- `Papers.arxiv_2112_08807.alspach_reid_roselle_regular_isStronglyPanconnected`,
  `Papers.arxiv_2112_08807.alspach_regular_isArcPancyclic`,
  `Papers.arxiv_2112_08807.darbinyan_almostRegular_isStronglyPanconnected`,
  `Papers.arxiv_2112_08807.jacobsen_almostRegular_isDArcPancyclic_four`
- `Papers.arxiv_2112_08807.theorem_1_1`, `Papers.arxiv_2112_08807.theorem_1_1_eq`,
  `Papers.arxiv_2112_08807.theorem_1_2_i`, `Papers.arxiv_2112_08807.theorem_1_2_ii`,
  `Papers.arxiv_2112_08807.theorem_1_2`, `Papers.arxiv_2112_08807.corollary_1_4`,
  `Papers.arxiv_2112_08807.corollary_1_4_eq`

## Source correspondence & errata

- `main.tex` (Section 1, L86–161).
- In  (`main.tex` L138), the exceptional class for an `m`-irregular tournament `T` is
  `IsFamilyGMinusS T` (`{G - S | G ∈ \cal G}`, order `5m + 3`, irregularity `m`) rather than the
  regular family `\cal G` (`IsFamilyGTournament`, order `6m + 3`, irregularity `0`).
- In Remark 2 (`main.tex` L149–152), the order bound `11 ≤ Fintype.card V + T.irregularity` from
   is included explicitly (necessity at order `5` is proved in `SmallOrders.lean`).
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2112_08807

open Digraph Finset Function

/-! ### Section 1: Induced-Complement Isomorphisms and Cardinality Helpers -/

section Helpers
variable {V : Type*}

/-- Canonical digraph isomorphism between `D` and `D.induce ((∅ : Finset V) : Set V)ᶜ`. -/
private def isoInduceComplEmpty (D : Digraph V) :
    D.Iso (D.induce ((∅ : Finset V) : Set V)ᶜ) where
  toFun u := ⟨u, Finset.notMem_empty u⟩
  invFun u := u.1
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by simp [induce_adj]

/-- Canonical digraph isomorphism between `H : Digraph V` and the induced subdigraph
`G.induce (Sᶜ)` on `V ⊕ Fin m` where `S = Finset.univ.map Sum.inr` and `G` restricts to `H` on
`Sum.inl`. -/
private def isoInduceComplSumInr {m : ℕ} (H : Digraph V) (G : Digraph (V ⊕ Fin m))
    (hadj : ∀ u v : V, G.Adj (.inl u) (.inl v) ↔ H.Adj u v) :
    H.Iso (G.induce
      ((Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (V ⊕ Fin m)) : Set _)ᶜ) where
  toFun u := ⟨.inl u, by simp⟩
  invFun w := match hw : w.1 with
    | .inl u => u
    | .inr j => False.elim (w.2 (by simp [hw]))
  left_inv _ := rfl
  right_inv w := by
    rcases w with ⟨u | j, hw⟩
    · rfl
    · exact False.elim (hw (by simp))
  map_rel_iff' := by simp [induce_adj, hadj]

private lemma card_compl_finset [Fintype V] (S : Finset V) [Fintype ↑((S : Set V)ᶜ)] :
    Fintype.card ↑((S : Set V)ᶜ) + #S = Fintype.card V := by
  classical
  have hc1 : Fintype.card ↑((S : Set V)ᶜ) =
      @Fintype.card ↑((S : Set V)ᶜ) (Subtype.fintype _) := by
    congr 1; exact Subsingleton.elim _ _
  have hc2 : Fintype.card ↑(S : Set V) = Fintype.card S :=
    Fintype.card_congr (Equiv.refl _)
  rw [hc1, Fintype.card_compl_set, hc2, Fintype.card_coe]
  exact Nat.sub_add_cancel (Finset.card_le_univ S)

end Helpers

/-! ### Section 2: Order-9 Regular Tournaments, Moon's Embedding, and Remark 1 -/

section MoonAndOrderNine
variable {V : Type*}

/-- Every regular tournament of order `9` is strongly panconnected. -/
theorem isStronglyPanconnected_of_card_eq_nine [Fintype V] {T : Digraph V}
    (hreg : T.IsRegularTournament) (hcard : Fintype.card V = 9) :
    T.IsStronglyPanconnected := by
  rw [isStronglyPanconnected_iff]
  refine isDStronglyPanconnected_of_extend (fun u v hne _ ↦ ?_) (fun u v _ r hr3 hr_up hpath ↦ ?_)
  · rcases exists_hasDirectedPathOfLength_three_or_isFamilyGPartition hreg (n := 4) (by omega)
        (by decide) (S := ∅) (by simp) hne (Finset.notMem_empty u) (Finset.notMem_empty v) with
      hp | ⟨_, _, _, _, hpart⟩
    · exact hp.map_subtypeVal
    · exact False.elim (by have := hpart.one_le_k; simp at this)
  · have hp_ind := (isoInduceComplEmpty T).hasDirectedPathOfLength_iff.mpr hpath
    exact (regular_compl_path_extend hreg (n := 4) (by omega) (.inr ⟨rfl, rfl⟩)
      (Finset.notMem_empty u) (Finset.notMem_empty v) hr3 (by simp; omega) hp_ind).map_subtypeVal

/-- Every `m`-irregular tournament `H` of order `p ≥ 2` embeds as an induced subtournament into a
regular tournament on `V ⊕ Fin m` of order `p + m`. -/
theorem theorem_1_3 [Fintype V] {H : Digraph V} (hH : H.IsTournament)
    (hp : 2 ≤ Fintype.card V) {m : ℕ} (hm : H.irregularity = m) :
    ∃ T : Digraph (V ⊕ Fin m), T.IsRegularTournament ∧
      Fintype.card (V ⊕ Fin m) = Fintype.card V + m ∧
      ∀ u v : V, T.Adj (.inl u) (.inl v) ↔ H.Adj u v := by
  have : Nonempty V := Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two hp)
  obtain ⟨T, hreg, hadj⟩ := hH.exists_regular_super_tournament_on_sum hm.le
    (hm ▸ hH.odd_card_add_irregularity)
  exact ⟨T, hreg, by simp [Fintype.card_sum], hadj⟩

/-- Embedding an `m`-irregular tournament `H` of order `p ≥ 5` with `3 * m + 5 ≤ p` into a regular
tournament `T` of order `2 * n + 1 = p + m` on `V ⊕ Fin m` yields a deleted set `S = V(T) \ V(H)`
of size `m` satisfying `2 * #S + 2 ≤ n`. -/
theorem remark_1 [Fintype V] {H : Digraph V} (hH : H.IsTournament)
    (hp : 5 ≤ Fintype.card V) {m : ℕ} (hm_irr : H.irregularity = m)
    (hm_bound : 3 * m + 5 ≤ Fintype.card V) :
    ∃ (n : ℕ) (T : Digraph (V ⊕ Fin m)),
      T.IsRegularTournament ∧
      Fintype.card (V ⊕ Fin m) = 2 * n + 1 ∧
      #(Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (V ⊕ Fin m)) = m ∧
      2 * #(Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (V ⊕ Fin m)) + 2 ≤ n ∧
      ∀ u v : V, T.Adj (.inl u) (.inl v) ↔ H.Adj u v := by
  obtain ⟨T, hreg, hcard, hadj⟩ := theorem_1_3 hH (Nat.le_trans (by decide : 2 ≤ 5) hp) hm_irr
  have : Nonempty V := Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le (by decide : 0 < 5) hp)
  have : Nonempty (V ⊕ Fin m) := ⟨.inl Classical.ofNonempty⟩
  obtain ⟨n, hn_card, _⟩ := hreg.exists_card_eq_two_mul_add_one
  have hScard : #(Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (V ⊕ Fin m)) = m := by simp
  refine ⟨n, T, hreg, hn_card, hScard, ?_, hadj⟩
  omega

end MoonAndOrderNine

/-! ### Section 3: Panconnectivity Dichotomy and Semidegree Form (`Remark 2`) -/

section Theorem16AndRemark2
variable {V : Type*}

/-- Exact-irregularity panconnectivity dichotomy for a tournament `T` with `T.irregularity = m`
and `11 ≤ Fintype.card V + m`:
(1) if `3 * m + 5 ≤ Fintype.card V`, then `T` is `4`-strongly panconnected;
(2) if `5 * m + 3 ≤ Fintype.card V`, then `T` is strongly panconnected or belongs to
`IsFamilyGMinusS`. -/
theorem theorem_1_6_eq [Fintype V] {T : Digraph V} (hT : T.IsTournament) {m : ℕ}
    (hm : T.irregularity = m) (h11 : 11 ≤ Fintype.card V + m) :
    (3 * m + 5 ≤ Fintype.card V → T.IsDStronglyPanconnected 4) ∧
      (5 * m + 3 ≤ Fintype.card V → T.IsStronglyPanconnected ∨ IsFamilyGMinusS T) := by
  refine ⟨fun h3m ↦ ?_, fun h5m ↦ ?_⟩
  · obtain ⟨n, G, hGreg, hGcard, hScard, h2S, hadj⟩ := remark_1 hT (by omega) hm h3m
    have hcard_sum : Fintype.card (V ⊕ Fin m) = Fintype.card V + m := by simp [Fintype.card_sum]
    have hn5 : 5 ≤ n := by omega
    let φ := isoInduceComplSumInr T G hadj
    refine isDStronglyPanconnected_of_extend (fun u v hne _ ↦ ?_)
      (fun u v _ r hr4 hr_up hpath ↦ ?_)
    · by_cases hp3 : T.HasDirectedPathOfLength u v 3
      · exact φ.hasDirectedPathOfLength_iff.mp (theorem_1_5 hGreg hGcard hn5 h2S
          (by simp) (by simp) (by decide) (by omega)
          (φ.hasDirectedPathOfLength_iff.mpr hp3))
      · exact φ.hasDirectedPathOfLength_iff.mp (lemma_3_2_ii hGreg hGcard hn5 (by omega)
          (Sum.inl_injective.ne hne) (by simp) (by simp)
          (fun hp ↦ hp3 (φ.hasDirectedPathOfLength_iff.mp hp)))
    · exact φ.hasDirectedPathOfLength_iff.mp (theorem_1_5 hGreg hGcard hn5 h2S
        (by simp) (by simp) (by omega) (by omega)
        (φ.hasDirectedPathOfLength_iff.mpr hpath))
  · have h3m : 3 * m + 5 ≤ Fintype.card V := by omega
    obtain ⟨n, G, hGreg, hGcard, hScard, h2S, hadj⟩ := remark_1 hT (by omega) hm h3m
    have hcard_sum : Fintype.card (V ⊕ Fin m) = Fintype.card V + m := by simp [Fintype.card_sum]
    have hn5 : 5 ≤ n := by omega
    let φ := isoInduceComplSumInr T G hadj
    by_cases hall3 : ∀ u v : V, u ≠ v → T.HasDirectedPathOfLength u v 3
    · left
      rw [isStronglyPanconnected_iff]
      refine isDStronglyPanconnected_of_extend (fun u v hne _ ↦ hall3 u v hne)
        (fun u v _ r hr3 hr_up hpath ↦
          φ.hasDirectedPathOfLength_iff.mp (theorem_1_5 hGreg hGcard hn5 h2S
            (by simp) (by simp) hr3 (by omega)
            (φ.hasDirectedPathOfLength_iff.mpr hpath)))
    · right
      push Not at hall3
      obtain ⟨u, v, hne, hno3⟩ := hall3
      rcases exists_hasDirectedPathOfLength_three_or_isFamilyGPartition hGreg hGcard
          (by omega) (by omega) (Sum.inl_injective.ne hne)
          (by simp : Sum.inl u ∉ (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset _))
          (by simp : Sum.inl v ∉ (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset _))
        with hp3 | ⟨z, A, B, C, hpart⟩
      · exact False.elim (hno3 (φ.hasDirectedPathOfLength_iff.mp hp3))
      · rw [hScard] at hpart
        exact isFamilyGMinusS_iff.mpr ⟨m, G, .inl u, .inl v, z, A, B, C, hpart, hadj⟩

/-- Bounded-irregularity panconnectivity dichotomy: for any tournament `T` with
`T.irregularity ≤ m` and `11 ≤ Fintype.card V + m`, `3 * m + 5 ≤ Fintype.card V` implies `4`-strong
panconnectivity and `5 * m + 3 ≤ Fintype.card V` implies strong panconnectivity or membership in
`IsFamilyGMinusS`. -/
theorem theorem_1_6 [Fintype V] {T : Digraph V} (hT : T.IsTournament) {m : ℕ}
    (hm : T.irregularity ≤ m) (h11 : 11 ≤ Fintype.card V + m) :
    (3 * m + 5 ≤ Fintype.card V → T.IsDStronglyPanconnected 4) ∧
      (5 * m + 3 ≤ Fintype.card V → T.IsStronglyPanconnected ∨ IsFamilyGMinusS T) := by
  have h11_irr : 3 * m + 5 ≤ Fintype.card V ∨ 5 * m + 3 ≤ Fintype.card V →
      11 ≤ Fintype.card V + T.irregularity := fun hbr ↦ by
    have hp10 : 10 ≤ Fintype.card V := by omega
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨k, hk⟩ := hT.odd_card_add_irregularity
    omega
  exact ⟨fun h3m ↦ (theorem_1_6_eq hT rfl (h11_irr (.inl h3m))).1 (by omega),
    fun h5m ↦ (theorem_1_6_eq hT rfl (h11_irr (.inr h5m))).2 (by omega)⟩

/-- Semidegree reformulation of the panconnectivity dichotomy on tournaments satisfying
`11 ≤ Fintype.card V + T.irregularity`:
(1) if `(p + 1) / 3 ≤ d^±(v) ≤ (2p - 4) / 3` for all `v`, then `T` is `4`-strongly panconnected;
(2) if `(2p - 1) / 5 ≤ d^±(v) ≤ (3p - 4) / 5` for all `v`, then `T` is strongly panconnected or
belongs to `IsFamilyGMinusS`. -/
theorem remark_2 [Fintype V] {T : Digraph V} (hT : T.IsTournament)
    (h11 : 11 ≤ Fintype.card V + T.irregularity) :
    ((∀ v : V,
        Fintype.card V + 1 ≤ 3 * T.outDegree v ∧
        3 * T.outDegree v ≤ 2 * Fintype.card V - 4 ∧
        Fintype.card V + 1 ≤ 3 * T.inDegree v ∧
        3 * T.inDegree v ≤ 2 * Fintype.card V - 4) →
      T.IsDStronglyPanconnected 4) ∧
    ((∀ v : V,
        2 * Fintype.card V - 1 ≤ 5 * T.outDegree v ∧
        5 * T.outDegree v ≤ 3 * Fintype.card V - 4 ∧
        2 * Fintype.card V - 1 ≤ 5 * T.inDegree v ∧
        5 * T.inDegree v ≤ 3 * Fintype.card V - 4) →
      T.IsStronglyPanconnected ∨ IsFamilyGMinusS T) := by
  have hirr_le := hT.irregularity_le_card_sub_one
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀, hv₀⟩ := exists_irregularity_eq_natAbs T
  have h16 := theorem_1_6_eq hT rfl h11
  refine ⟨fun hsemi ↦ h16.1 ?_, fun hsemi ↦ h16.2 ?_⟩
  · have := hsemi v₀; omega
  · have := hsemi v₀; omega

/-- First branch of the semidegree panconnectivity criterion: on a tournament `T` with
`11 ≤ Fintype.card V + T.irregularity`, the semidegree bounds
`p + 1 ≤ 3 * d^±(v) ≤ 2 * p - 4` for all `v` imply `4`-strong panconnectivity. -/
theorem remark_2_i [Fintype V] {T : Digraph V} (hT : T.IsTournament)
    (h11 : 11 ≤ Fintype.card V + T.irregularity)
    (hsemi : ∀ v : V,
      Fintype.card V + 1 ≤ 3 * T.outDegree v ∧
      3 * T.outDegree v ≤ 2 * Fintype.card V - 4 ∧
      Fintype.card V + 1 ≤ 3 * T.inDegree v ∧
      3 * T.inDegree v ≤ 2 * Fintype.card V - 4) :
    T.IsDStronglyPanconnected 4 :=
  (remark_2 hT h11).1 hsemi

/-- Second branch of the semidegree panconnectivity criterion: on a tournament `T` with
`11 ≤ Fintype.card V + T.irregularity`, the semidegree bounds
`2 * p - 1 ≤ 5 * d^±(v) ≤ 3 * p - 4` for all `v` imply strong panconnectivity or membership in
`IsFamilyGMinusS`. -/
theorem remark_2_ii [Fintype V] {T : Digraph V} (hT : T.IsTournament)
    (h11 : 11 ≤ Fintype.card V + T.irregularity)
    (hsemi : ∀ v : V,
      2 * Fintype.card V - 1 ≤ 5 * T.outDegree v ∧
      5 * T.outDegree v ≤ 3 * Fintype.card V - 4 ∧
      2 * Fintype.card V - 1 ≤ 5 * T.inDegree v ∧
      5 * T.inDegree v ≤ 3 * Fintype.card V - 4) :
    T.IsStronglyPanconnected ∨ IsFamilyGMinusS T :=
  (remark_2 hT h11).2 hsemi

end Theorem16AndRemark2

/-! ### Section 4: Classical Theorems and Section 1 Consequences `(i)–(iii)` -/

section ClassicalAndPriorResults
variable {V : Type*}

/-- Alspach–Reid–Roselle theorem: every regular tournament of order at least `7` is strongly
panconnected. -/
theorem alspach_reid_roselle_regular_isStronglyPanconnected [Fintype V] {T : Digraph V}
    (hreg : T.IsRegularTournament) (hcard : 7 ≤ Fintype.card V) :
    T.IsStronglyPanconnected := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨n, hn, _⟩ := hreg.exists_card_eq_two_mul_add_one
  have h0 : T.irregularity = 0 := (isRegularTournament_iff_irregularity_eq_zero.mp hreg).2
  by_cases hn3 : n = 3
  · exact isStronglyPanconnected_of_card_eq_seven hreg (by omega)
  · by_cases hn4 : n = 4
    · exact isStronglyPanconnected_of_card_eq_nine hreg (by omega)
    · rcases (theorem_1_6_eq hreg.isTournament h0 (by omega)).2 (by omega) with hpan | hG
      · exact hpan
      · obtain ⟨k, hk1, _, hirr⟩ := hG.exists_card_and_irregularity; omega

/-- Alspach's theorem: every regular tournament is arc pancyclic. -/
theorem alspach_regular_isArcPancyclic [Fintype V] {T : Digraph V}
    (hreg : T.IsRegularTournament) :
    T.IsArcPancyclic := by
  by_cases hle5 : Fintype.card V ≤ 5
  · exact isArcPancyclic_of_card_le_five hreg hle5
  · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨m, hm⟩ := hreg.odd_card
    have hpan := alspach_reid_roselle_regular_isStronglyPanconnected hreg (by omega)
    have h4 := hreg.isTournament.isLoopless.isDArcPancyclic_four_of_isStronglyPanconnected hpan
    rw [isArcPancyclic_iff, isDArcPancyclic_iff]
    intro u v huv k hk3 hk_le
    rcases Nat.eq_or_lt_of_le hk3 with rfl | hk4
    · exact hasDirectedCycleOfArc_three hreg huv
    · exact h4 huv k hk4 hk_le

/-- Darbinyan's theorem on almost regular tournaments: every almost regular tournament of order at
least `10` is strongly panconnected. -/
theorem darbinyan_almostRegular_isStronglyPanconnected [Fintype V] {T : Digraph V}
    (halm : T.IsAlmostRegularTournament) (hcard : 10 ≤ Fintype.card V) :
    T.IsStronglyPanconnected := by
  have h1 : T.irregularity = 1 := halm.irregularity_eq
  rcases (theorem_1_6_eq halm.isTournament h1 (by omega)).2 (by omega) with hpan | hG
  · exact hpan
  · obtain ⟨k, _, hc, hirr⟩ := hG.exists_card_and_irregularity; omega

/-- Jacobsen's theorem: every almost regular tournament of order at least `8` is `4`-arc pancyclic.
-/
theorem jacobsen_almostRegular_isDArcPancyclic_four [Fintype V] {T : Digraph V}
    (halm : T.IsAlmostRegularTournament) (hcard : 8 ≤ Fintype.card V) :
    T.IsDArcPancyclic 4 := by
  obtain ⟨k, hk⟩ := halm.even_card
  by_cases h8 : Fintype.card V = 8
  · exact isDArcPancyclic_four_of_card_eq_eight halm h8
  · exact halm.isTournament.isLoopless.isDArcPancyclic_four_of_isStronglyPanconnected
      (darbinyan_almostRegular_isStronglyPanconnected halm (by omega))

/-- Thomassen's theorem for tournaments of irregularity at most `m`: `5 * m + 9 ≤ Fintype.card V`
implies strong panconnectivity, and `5 * m + 3 ≤ Fintype.card V` implies `4`-arc pancyclicity. -/
theorem theorem_1_1 [Fintype V] {T : Digraph V} (hT : T.IsTournament) {m : ℕ}
    (hm : T.irregularity ≤ m) :
    (5 * m + 9 ≤ Fintype.card V → T.IsStronglyPanconnected) ∧
      (5 * m + 3 ≤ Fintype.card V → T.IsDArcPancyclic 4) := by
  refine ⟨fun h9 ↦ ?_, fun h3 ↦ ?_⟩
  · rcases h0 : T.irregularity with _ | _ | k
    · exact alspach_reid_roselle_regular_isStronglyPanconnected
        (isRegularTournament_iff_irregularity_eq_zero.mpr ⟨hT, h0⟩) (by omega)
    · exact darbinyan_almostRegular_isStronglyPanconnected
        (isAlmostRegularTournament_iff.mpr ⟨hT, h0⟩) (by omega)
    · rcases (theorem_1_6_eq hT h0 (by omega)).2 (by omega) with hpan | hG
      · exact hpan
      · obtain ⟨k', _, hc, hirr⟩ := hG.exists_card_and_irregularity; omega
  · rcases h0 : T.irregularity with _ | _ | k
    · exact (alspach_regular_isArcPancyclic
        (isRegularTournament_iff_irregularity_eq_zero.mpr ⟨hT, h0⟩)).isDArcPancyclic.of_le
        (by decide)
    · exact jacobsen_almostRegular_isDArcPancyclic_four
        (isAlmostRegularTournament_iff.mpr ⟨hT, h0⟩) (by omega)
    · have h16 := theorem_1_6_eq hT h0 (by omega)
      rcases h16.2 (by omega) with hpan3 | hG
      · exact hT.isLoopless.isDArcPancyclic_four_of_isStronglyPanconnected hpan3
      · exact hG.isDArcPancyclic_four_of_isDStronglyPanconnected_four (h16.1 (by omega))

/-- Thomassen's theorem for exact `m`-irregular tournaments (`T.irregularity = m`):
`5 * m + 9 ≤ Fintype.card V` implies strong panconnectivity, and `5 * m + 3 ≤ Fintype.card V`
implies `4`-arc pancyclicity. -/
theorem theorem_1_1_eq [Fintype V] {T : Digraph V} (hT : T.IsTournament) {m : ℕ}
    (hm : T.irregularity = m) :
    (5 * m + 9 ≤ Fintype.card V → T.IsStronglyPanconnected) ∧
      (5 * m + 3 ≤ Fintype.card V → T.IsDArcPancyclic 4) :=
  theorem_1_1 hT hm.le

/-- Strong panconnectivity of `T - S` in a regular tournament `T` of order `2 * n + 1` whenever
`2 ≤ #S` and `3 * #S + 2 ≤ n`. -/
theorem theorem_1_2_i [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament) {n : ℕ}
    (hcard : Fintype.card V = 2 * n + 1) {S : Finset V} [Fintype ↑((S : Set V)ᶜ)]
    (hS_lo : 2 ≤ #S) (hS_hi : 3 * #S + 2 ≤ n) :
    (T.induce (S : Set V)ᶜ).IsStronglyPanconnected := by
  have hn5 : 5 ≤ n := by omega
  have hcard_compl := card_compl_finset S
  rw [isStronglyPanconnected_iff]
  refine isDStronglyPanconnected_of_extend (fun x' y' hne _ ↦ ?_)
    (fun x' y' _ r hr3 hr_up hpath ↦ ?_)
  · rcases exists_hasDirectedPathOfLength_three_or_isFamilyGPartition hreg hcard (by omega)
        (by omega) (Subtype.coe_ne_coe.mpr hne) x'.2 y'.2 with hp3 | ⟨_, _, _, _, hpart⟩
    · exact hp3
    · have := hpart.card_eq; omega
  · exact theorem_1_5 hreg hcard hn5 (by omega) x'.2 y'.2 hr3 (by omega) hpath

/-- One-step path extension in `T - S` for any regular tournament `T` of order `2 * n + 1` and
subset `S` satisfying `2 * #S + 3 ≤ n`. -/
theorem theorem_1_2_ii [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament) {n : ℕ}
    (hcard : Fintype.card V = 2 * n + 1) {S : Finset V} (hS : 2 * #S + 3 ≤ n)
    {x y : V} (hne : x ≠ y) (hxS : x ∉ S) (hyS : y ∉ S) {r : ℕ} (hr_lo : 3 ≤ r)
    (hr_hi : r + 1 ≤ 2 * n - #S)
    (hpath : (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength ⟨x, hxS⟩ ⟨y, hyS⟩ r) :
    (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength ⟨x, hxS⟩ ⟨y, hyS⟩ (r + 1) := by
  by_cases hn5 : 5 ≤ n
  · exact theorem_1_5 hreg hcard hn5 (by omega) hxS hyS hr_lo hr_hi hpath
  · have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS0
    by_cases hn4 : n = 4
    · exact regular_compl_path_extend hreg hcard (.inr ⟨hn4, rfl⟩) hxS hyS hr_lo hr_hi hpath
    · have hpan := isStronglyPanconnected_of_card_eq_seven hreg (by omega)
      have hp_T :=
        hpan.hasDirectedPathOfLength hne (k := r + 1) (by omega) (by simp at hr_hi; omega)
      exact (isoInduceComplEmpty T).hasDirectedPathOfLength_iff.mpr hp_T

/-- Combined two-part deleted-subtournament panconnectivity and path-extension theorem for regular
tournaments of order `2 * n + 1`. -/
theorem theorem_1_2 [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament) {n : ℕ}
    (hcard : Fintype.card V = 2 * n + 1) :
    (∀ {S : Finset V} [Fintype ↑((S : Set V)ᶜ)], 2 ≤ #S → 3 * #S + 2 ≤ n →
      (T.induce (S : Set V)ᶜ).IsStronglyPanconnected) ∧
    (∀ {S : Finset V}, 2 * #S + 3 ≤ n → ∀ {x y : V}, x ≠ y →
      (hxS : x ∉ S) → (hyS : y ∉ S) → ∀ {r : ℕ}, 3 ≤ r → r + 1 ≤ 2 * n - #S →
      (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength ⟨x, hxS⟩ ⟨y, hyS⟩ r →
      (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength ⟨x, hxS⟩ ⟨y, hyS⟩ (r + 1)) :=
  ⟨fun hlo hhi ↦ theorem_1_2_i hreg hcard hlo hhi,
    fun hS _ _ hne hxS hyS _ hr_lo hr_hi hp ↦
      theorem_1_2_ii hreg hcard hS hne hxS hyS hr_lo hr_hi hp⟩

/-- One-step path extension for tournaments `T` of order `p ≥ 7` and irregularity at most `m`
satisfying `3 * m + 7 ≤ p`: any `(x, y)`-path of length `r ∈ [3, p - 2]` extends to length
`r + 1`. -/
theorem corollary_1_4 [Fintype V] {T : Digraph V} (hT : T.IsTournament)
    (hp : 7 ≤ Fintype.card V) {m : ℕ} (hm : T.irregularity ≤ m)
    (hm_bound : 3 * m + 7 ≤ Fintype.card V) {x y : V} (hne : x ≠ y) {r : ℕ}
    (hr_lo : 3 ≤ r) (hr_hi : r + 2 ≤ Fintype.card V)
    (hpath : T.HasDirectedPathOfLength x y r) :
    T.HasDirectedPathOfLength x y (r + 1) := by
  classical
  obtain ⟨G, hGreg, hGcard, hadj⟩ :=
    theorem_1_3 hT (Nat.le_trans (by decide : 2 ≤ 7) hp) rfl
  have : Nonempty V := Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le (by decide : 0 < 7) hp)
  have : Nonempty (V ⊕ Fin T.irregularity) := ⟨.inl Classical.ofNonempty⟩
  obtain ⟨n, hn_card, _⟩ := hGreg.exists_card_eq_two_mul_add_one
  let S : Finset (V ⊕ Fin T.irregularity) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hScard : #S = T.irregularity := by simp [S]
  let φ := isoInduceComplSumInr T G hadj
  have hp_ind : (G.induce (S : Set _)ᶜ).HasDirectedPathOfLength
      ⟨.inl x, by simp [S]⟩ ⟨.inl y, by simp [S]⟩ r := φ.hasDirectedPathOfLength_iff.mpr hpath
  have hp_ext := theorem_1_2_ii hGreg hn_card (S := S) (by omega) (Sum.inl_injective.ne hne)
    (by simp [S]) (by simp [S]) hr_lo (by omega) hp_ind
  exact φ.hasDirectedPathOfLength_iff.mp hp_ext

/-- One-step path extension for exact `m`-irregular tournaments (`T.irregularity = m`) of order
`p ≥ 7` satisfying `3 * m + 7 ≤ p`: any `(x, y)`-path of length `r ∈ [3, p - 2]` extends to length
`r + 1`. -/
theorem corollary_1_4_eq [Fintype V] {T : Digraph V} (hT : T.IsTournament)
    (hp : 7 ≤ Fintype.card V) {m : ℕ} (hm : T.irregularity = m)
    (hm_bound : 3 * m + 7 ≤ Fintype.card V) {x y : V} (hne : x ≠ y) {r : ℕ}
    (hr_lo : 3 ≤ r) (hr_hi : r + 2 ≤ Fintype.card V)
    (hpath : T.HasDirectedPathOfLength x y r) :
    T.HasDirectedPathOfLength x y (r + 1) :=
  corollary_1_4 hT hp hm.le hm_bound hne hr_lo hr_hi hpath

end ClassicalAndPriorResults

end Papers.arxiv_2112_08807
