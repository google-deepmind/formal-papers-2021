module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takao Komatsu, "Asymmetric Circular Graph
   with Hosoya Index and Negative Continued Fractions", arXiv:2105.08277,
   https://arxiv.org/abs/2105.08277. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Papers.arxiv_2105_08277.PointedWedge

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Graph.Delete

/-!
# Branched Caterpillar-Bond Graphs, Radial Graphs, and Crystal Examples

Formalization of the main Section 4 results of Komatsu (`arXiv:2105.08277v2`) under standard Lean
axioms: combined branched caterpillar-bond multigraphs (``) together with
genuine-carrier counterexamples to naive scalar rational substitution and fraction reduction, the
ice-crystal `m`-fold radial family, general `m`-fold radial multigraphs via multidimensional
continued fractions (``), and periodic two-dimensional continued fraction radial
crystals.

## Main declarations

- `Papers.arxiv_2105_08277.caterpillarBondWithBranch`,
  `Papers.arxiv_2105_08277.hosoyaPair_caterpillarBondWithBranch`,
  `Papers.arxiv_2105_08277.hosoyaIndex_caterpillarBondWithBranch`,
  `Papers.arxiv_2105_08277.hosoyaIndex_caterpillarBondWithSubCaterpillar`:
  exact unreduced-pair Hosoya formula for caterpillar-bond multigraphs with a rooted branch at an
  arbitrary spine vertex, together with genuine-carrier counterexamples
  `hosoyaIndex_caterpillarBondWithBranch_head_ne_continuantNum_rat`,
  `hosoyaIndex_caterpillarBondWithBranch_interior_ne_continuantNum_rat`, and
  `hosoyaIndex_caterpillarBondWithBranch_ne_reduced_pair`.
- `Papers.arxiv_2105_08277.hosoyaIndex_mFoldRadialGraph_caterpillarBondGraph`,
  `Papers.arxiv_2105_08277.iceCrystalArm`,
  `Papers.arxiv_2105_08277.iceCrystalRadialGraph`,
  `Papers.arxiv_2105_08277.hosoyaIndex_iceCrystalRadialGraph`,
  `Papers.arxiv_2105_08277.hosoyaIndex_iceCrystalRadialGraph_examples`:
  `m`-fold caterpillar-bond radial formula and the `D_3(2, 3, 3; 2, 3)` radial family
  `(18 m + 12) · 12^{m - 1}` (`m = 1, 2, 3, 8`).
- `Papers.arxiv_2105_08277.BranchedGraph`,
  `Papers.arxiv_2105_08277.branchedRadialArm`,
  `Papers.arxiv_2105_08277.branchedRadialGraph`,
  `Papers.arxiv_2105_08277.hosoyaPair_branchedRadialGraph`,
  `Papers.arxiv_2105_08277.hosoyaIndex_branchedRadialGraph`:
  inductive family of finite loopless branched caterpillar-bond and radial multigraphs and the
  multidimensional continued-fraction Hosoya index formula.
- `Papers.arxiv_2105_08277.periodicRadialCrystal`,
  `Papers.arxiv_2105_08277.hosoyaPair_periodicRadialCrystal`,
  `Papers.arxiv_2105_08277.hosoyaIndex_periodicRadialCrystal`,
  `Papers.arxiv_2105_08277.hosoyaIndex_periodicRadialCrystal_two_two_three`:
  recursive `2`-fold radial crystal multigraphs for periodic two-dimensional continued fractions
  (`143118495` at depth `3` for `a_0 = b = 2`).

## Source correspondence

- Lemma 3 (``, lines 441–456 of `main.tex`):
  combined caterpillar-bond multigraphs and branched continued fractions.
- Ice-crystal `m`-fold radial example (`m = 1, 2, 3, 8` and general `m`, lines 458–540).
- Theorem 2 (``, lines 542–564): `m`-fold radial multigraphs and
  multidimensional continued fractions.
- Periodic `2`-dimensional continued fraction radial crystal and depth-`3` example (lines 566–595).

## Formalization Notes

- In Lemma 3 (``, lines 443–456), substituting the rational number
  `A_i = P_i / Q_i` directly into the scalar three-term recurrence `\eqref{rec:pn}` does not in
  general produce the integer Hosoya index when `Q_i > 1`: for `n = 1, i = 0` with `D_2(1, 2; 1)`
  (`A_0 = 3/2`), `Z = 3 ≠ 3/2`, and for `n = 2, i = 1` with `a_0 = 2, b_1 = 1` and `D_2(1, 2; 1)`
  (`A_1 = 3/2`), `Z = 8 ≠ 4 = p_1`. Likewise, canceling `gcd(P_i, Q_i)` fails (`(10, 6)` gives
  `Z = 26`, whereas `(5, 3)` gives `13`). Evaluating the branched continued fraction via unreduced
  pairs `(P_i, Q_i)` (`evalBranchedCFPair`) gives the exact Hosoya index at every spine index.
- Minor typographical notes in Section 4 illustrations: line 458 writes `D_3(2, 3, 3; 3, 2)` in
  prose whereas all diagrams and formulas on lines 461–539 use bond order `(b_1, b_2) = (2, 3)`,
  i.e., `D_3(2, 3, 3; 2, 3)`; line 528 writes `3 + 6/12 + 6/12 + 6/12` in an intermediate step for
  `4 + 6/12 + 6/12 + 6/12 = 9504/1728`.
-/

public section

open Set
open scoped Graph Finset

namespace Papers.arxiv_2105_08277

/-! ### Combined Branched Caterpillar-Bond Multigraphs and Counterexamples -/

section CombinedCaterpillarBond

/-- Combined caterpillar-bond multigraph obtained from `D_n(a_0, ..., a_{n-1}; b_1, ..., b_{n-1})`
by replacing the `a idx - 1` pendant leaves at spine vertex `idx` with `(H, w₀)`. -/
noncomputable def caterpillarBondWithBranch {V E : Type*} (a b : ℕ → ℕ) (n : ℕ) (idx : Fin n)
    (H : Graph V E) (w₀ : V) :
    Graph (PointedWedgeVert (CBVert (Function.update a idx.val 1) n) V w₀)
      (CBEdge (Function.update a idx.val 1) b n ⊕ E) :=
  pointedWedge (caterpillarBondGraph (Function.update a idx.val 1) b n) (.inl idx) H w₀

/-- Unfolding characterization of `caterpillarBondWithBranch`. -/
theorem caterpillarBondWithBranch_def {V E : Type*} (a b : ℕ → ℕ) (n : ℕ) (idx : Fin n)
    (H : Graph V E) (w₀ : V) :
    caterpillarBondWithBranch a b n idx H w₀ =
      pointedWedge (caterpillarBondGraph (Function.update a idx.val 1) b n) (.inl idx) H w₀ := by
  rfl

private noncomputable def caterpillarBondUpdateTwoIso (a b : ℕ → ℕ) (n : ℕ) (idx : Fin n) :
    (caterpillarBondGraph (Function.update a idx.val 2) b n).Iso
      (pointedWedge (caterpillarBondGraph (Function.update a idx.val 1) b n) (.inl idx)
        (Graph.banana false true (Set.univ : Set Unit)) false) := by
  classical
  let a₁ := Function.update a idx.val 1
  let a₂ := Function.update a idx.val 2
  let B₁ := Graph.banana false true (Set.univ : Set Unit)
  let leafB : {v : Bool // v ≠ false} := ⟨true, by decide⟩
  have hleafB : ∀ v : {v : Bool // v ≠ false}, v = leafB := by
    rintro ⟨_ | _, hv⟩
    · exact absurd rfl hv
    · rfl
  let vTo : CBVert a₂ n → PointedWedgeVert (CBVert a₁ n) Bool false := fun
    | .inl i => .inl (.inl i)
    | .inr ⟨i, k⟩ =>
      if hi : i = idx then .inr leafB
      else .inl (.inr ⟨i, Fin.cast (by
        have hne : i.val ≠ idx.val := fun h ↦ hi (Fin.ext h)
        simp [a₁, a₂, hne]) k⟩)
  let vInv : PointedWedgeVert (CBVert a₁ n) Bool false → CBVert a₂ n := fun
    | .inl (.inl i) => .inl i
    | .inl (.inr ⟨i, k⟩) =>
      .inr ⟨i, Fin.cast (by
        have hne : i.val ≠ idx.val := fun h ↦ by
          have hk0 : Fin (a₁ i.val - 1) = Fin 0 := by simp [a₁, h]
          exact Fin.elim0 (hk0 ▸ k)
        simp [a₁, a₂, hne]) k⟩
    | .inr _ => .inr ⟨idx, ⟨0, by simp [a₂]⟩⟩
  have hvLeft : Function.LeftInverse vInv vTo := by
    rintro (i | ⟨i, k⟩)
    · rfl
    · by_cases hi : i = idx
      · subst hi
        have hk : k.val = 0 := by have hklt := k.isLt; simp [a₂] at hklt; omega
        simp only [vTo, ↓reduceDIte, vInv, Sum.inr.injEq, Sigma.mk.injEq, true_and, heq_eq_eq]
        exact Fin.ext hk.symm
      · simp [vTo, hi, vInv]
  have hvRight : Function.RightInverse vInv vTo := by
    rintro ((i | ⟨i, k⟩) | v)
    · rfl
    · have hi : i ≠ idx := fun h ↦ by subst h; have hklt := k.isLt; simp [a₁] at hklt
      simp [vInv, vTo, hi]
    · rw [hleafB v]; simp [vInv, vTo]
  let eTo : CBEdge a₂ b n → CBEdge a₁ b n ⊕ Unit := fun
    | .inl ⟨i, k⟩ =>
      if hi : i = idx then .inr ()
      else .inl (.inl ⟨i, Fin.cast (by
        have hne : i.val ≠ idx.val := fun h ↦ hi (Fin.ext h)
        simp [a₁, a₂, hne]) k⟩)
    | .inr ⟨i, j⟩ => .inl (.inr ⟨i, j⟩)
  let eInv : CBEdge a₁ b n ⊕ Unit → CBEdge a₂ b n := fun
    | .inl (.inl ⟨i, k⟩) =>
      .inl ⟨i, Fin.cast (by
        have hne : i.val ≠ idx.val := fun h ↦ by
          have hk0 : Fin (a₁ i.val - 1) = Fin 0 := by simp [a₁, h]
          exact Fin.elim0 (hk0 ▸ k)
        simp [a₁, a₂, hne]) k⟩
    | .inl (.inr ⟨i, j⟩) => .inr ⟨i, j⟩
    | .inr () => .inl ⟨idx, ⟨0, by simp [a₂]⟩⟩
  have heLeft : Function.LeftInverse eInv eTo := by
    rintro (⟨i, k⟩ | ⟨i, j⟩)
    · by_cases hi : i = idx
      · subst hi
        have hk : k.val = 0 := by have hklt := k.isLt; simp [a₂] at hklt; omega
        simp only [eTo, ↓reduceDIte, eInv, Sum.inl.injEq, Sigma.mk.injEq, true_and, heq_eq_eq]
        exact Fin.ext hk.symm
      · simp [eTo, hi, eInv]
    · rfl
  have heRight : Function.RightInverse eInv eTo := by
    rintro ((⟨i, k⟩ | ⟨i, j⟩) | ⟨⟩)
    · have hi : i ≠ idx := fun h ↦ by subst h; have hklt := k.isLt; simp [a₁] at hklt
      simp [eInv, eTo, hi]
    · rfl
    · simp [eInv, eTo]
  let φV : CBVert a₂ n ≃ PointedWedgeVert (CBVert a₁ n) Bool false :=
    ⟨vTo, vInv, hvLeft, hvRight⟩
  let φE : CBEdge a₂ b n ≃ CBEdge a₁ b n ⊕ Unit := ⟨eTo, eInv, heLeft, heRight⟩
  have hVRHS_univ : V(pointedWedge (caterpillarBondGraph a₁ b n) (.inl idx) B₁ false) =
      Set.univ := by
    ext w
    simp only [mem_univ, iff_true]
    rcases w with w₁ | v
    · exact mem_vertexSet_pointedWedge_inl_of_mem (G₁ := caterpillarBondGraph a₁ b n)
        (.inl idx) trivial B₁ false
    · rw [inr_mem_vertexSet_pointedWedge_iff, hleafB v]
      simp [B₁, Graph.banana, leafB]
  have hERHS_univ : E(pointedWedge (caterpillarBondGraph a₁ b n) (.inl idx) B₁ false) =
      Set.univ := by
    ext e
    rcases e with e₁ | ⟨⟩
    · simp
    · simp [B₁, Graph.banana]
  refine
    { vertexEquiv :=
        { toFun := fun v ↦ ⟨φV v.1, hVRHS_univ ▸ trivial⟩
          invFun := fun w ↦ ⟨φV.symm w.1, trivial⟩
          left_inv := fun v ↦ Subtype.ext (φV.symm_apply_apply v.1)
          right_inv := fun w ↦ Subtype.ext (φV.apply_symm_apply w.1) }
      edgeEquiv :=
        { toFun := fun e ↦ ⟨φE e.1, hERHS_univ ▸ trivial⟩
          invFun := fun f ↦ ⟨φE.symm f.1, trivial⟩
          left_inv := fun e ↦ Subtype.ext (φE.symm_apply_apply e.1)
          right_inv := fun f ↦ Subtype.ext (φE.apply_symm_apply f.1) }
      map_isLink_iff := ?_ }
  rintro ⟨e, _⟩ ⟨x, _⟩ ⟨y, _⟩
  change (pointedWedge (caterpillarBondGraph a₁ b n) (.inl idx) B₁ false).IsLink
      (φE e) (φV x) (φV y) ↔ (caterpillarBondGraph a₂ b n).IsLink e x y
  rcases e with ⟨i, k⟩ | ⟨i, j⟩
  · by_cases hi : i = idx
    · subst hi
      have hφE : φE (.inl ⟨i, k⟩) = .inr () := by simp [φE, eTo]
      rw [hφE, isLink_pointedWedge_inr, isLink_caterpillarBondGraph, cbEnds_inl]
      simp only [B₁, Graph.banana_isLink, mem_univ, true_and]
      constructor
      · rintro ⟨x₀, y₀, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hx, hy⟩
        · have h0 : pointedWedgeRightEmb (.inl i) false false = φV (.inl i) := by simp [φV, vTo]
          have h1 : pointedWedgeRightEmb (.inl i) false true = φV (.inr ⟨i, k⟩) := by
            simp [φV, vTo, leafB]
          cases φV.injective (h0.symm.trans hx)
          cases φV.injective (h1.symm.trans hy)
          rfl
        · have h0 : pointedWedgeRightEmb (.inl i) false false = φV (.inl i) := by simp [φV, vTo]
          have h1 : pointedWedgeRightEmb (.inl i) false true = φV (.inr ⟨i, k⟩) := by
            simp [φV, vTo, leafB]
          cases φV.injective (h1.symm.trans hx)
          cases φV.injective (h0.symm.trans hy)
          exact Sym2.eq_swap
      · intro hlink
        rcases Sym2.eq_iff.mp hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨false, true, Or.inl ⟨rfl, rfl⟩, by simp [φV, vTo],
            by simp [φV, vTo, leafB]⟩
        · exact ⟨true, false, Or.inr ⟨rfl, rfl⟩, by simp [φV, vTo, leafB],
            by simp [φV, vTo]⟩
    · let k' : Fin (a₁ i.val - 1) := Fin.cast (by
        have hne : i.val ≠ idx.val := fun h ↦ hi (Fin.ext h)
        simp [a₁, hne]) k
      have hφE : φE (.inl ⟨i, k⟩) = .inl (.inl ⟨i, k'⟩) := by simp [φE, eTo, hi, k']
      rw [hφE, isLink_pointedWedge_inl, isLink_caterpillarBondGraph, cbEnds_inl]
      simp only [isLink_caterpillarBondGraph, cbEnds_inl]
      constructor
      · rintro ⟨x₀, y₀, hlink, hx, hy⟩
        have h0 : (.inl (.inl i) : PointedWedgeVert _ _ _) = φV (.inl i) := rfl
        have h1 : (.inl (.inr ⟨i, k'⟩) : PointedWedgeVert _ _ _) =
            φV (.inr ⟨i, k⟩) := by simp [φV, vTo, hi, k']
        rcases Sym2.eq_iff.mp hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · cases φV.injective (h0.symm.trans hx)
          cases φV.injective (h1.symm.trans hy)
          rfl
        · cases φV.injective (h1.symm.trans hx)
          cases φV.injective (h0.symm.trans hy)
          exact Sym2.eq_swap
      · intro hlink
        rcases Sym2.eq_iff.mp hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨.inl i, .inr ⟨i, k'⟩, rfl, rfl, by simp [φV, vTo, hi, k']⟩
        · exact ⟨.inr ⟨i, k'⟩, .inl i, Sym2.eq_swap, by simp [φV, vTo, hi, k'], rfl⟩
  · have hφE : φE (.inr ⟨i, j⟩) = .inl (.inr ⟨i, j⟩) := rfl
    rw [hφE, isLink_pointedWedge_inl, isLink_caterpillarBondGraph, cbEnds_inr]
    simp only [isLink_caterpillarBondGraph, cbEnds_inr]
    constructor
    · rintro ⟨x₀, y₀, hlink, hx, hy⟩
      have h0 : (.inl (.inl ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) : PointedWedgeVert _ _ _) =
          φV (.inl ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) := rfl
      have h1 : (.inl (.inl ⟨i.val + 1, by omega⟩) : PointedWedgeVert _ _ _) =
          φV (.inl ⟨i.val + 1, by omega⟩) := rfl
      rcases Sym2.eq_iff.mp hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases φV.injective (h0.symm.trans hx)
        cases φV.injective (h1.symm.trans hy)
        rfl
      · cases φV.injective (h1.symm.trans hx)
        cases φV.injective (h0.symm.trans hy)
        exact Sym2.eq_swap
    · intro hlink
      rcases Sym2.eq_iff.mp hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, _, rfl, rfl, rfl⟩
      · exact ⟨_, _, Sym2.eq_swap, rfl, rfl⟩

/-- **Unreduced-pair Hosoya identity for combined branched caterpillar-bond multigraphs**:
attaching any finite rooted multigraph `(H, w₀)` at spine vertex `idx` of `D_n` (`n ≥ 1`) gives
the exact Hosoya pair `evalBranchedCFPair` with `A idx = (Z(H), Z(H - {w₀}))` and `A h = (a h, 1)`
for `h ≠ idx`. -/
theorem hosoyaPair_caterpillarBondWithBranch {V E : Type*} (a b : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n)
    (idx : Fin n) (ha : ∀ h, h < n → h ≠ idx.val → 1 ≤ a h)
    (H : Graph V E) {w₀ : V} (hw₀ : w₀ ∈ V(H)) [Finite E(H)] :
    let Gc := caterpillarBondWithBranch a b n idx H w₀
    let r₀ : PointedWedgeVert (CBVert (Function.update a idx.val 1) n) V w₀ := .inl (.inl ⟨0, hn⟩)
    let A := Function.update (fun h ↦ (a h, 1)) idx.val
      (H.hosoyaIndex, (H.deleteVerts {w₀}).hosoyaIndex)
    (Gc.hosoyaIndex, (Gc.deleteVerts {r₀}).hosoyaIndex) = evalBranchedCFPair A b (n - 1) := by
  dsimp only
  let a₁ := Function.update a idx.val 1
  let a₂ := Function.update a idx.val 2
  let G₁ := caterpillarBondGraph a₁ b n
  let G₂ := caterpillarBondGraph a₂ b n
  let B₁ := Graph.banana false true (Set.univ : Set Unit)
  have hfinB₁ : Finite E(B₁) := by rw [Graph.edgeSet_banana]; infer_instance
  have hfalse : false ∈ V(B₁) := by simp [B₁, Graph.banana]
  have hZB₁ : B₁.hosoyaIndex = 2 := by
    rw [Graph.hosoyaIndex_banana Bool.false_ne_true]; simp
  have hSB₁ : B₁.satHosoyaIndex false = 1 := by
    rw [Graph.satHosoyaIndex_banana_left Bool.false_ne_true]; simp
  have hdelB₁ : (B₁.deleteVerts {false}).hosoyaIndex = 1 := by
    have h := Graph.hosoyaIndex_eq_deleteVerts_add_satHosoyaIndex B₁ false
    omega
  have ha₁ : ∀ h, h < n → 1 ≤ a₁ h := fun h hh ↦ by
    by_cases heq : h = idx.val
    · simp [a₁, heq]
    · simpa [a₁, heq] using ha h hh heq
  have ha₂ : ∀ h, h < n → 1 ≤ a₂ h := fun h hh ↦ by
    by_cases heq : h = idx.val
    · simp [a₂, heq]
    · simpa [a₂, heq] using ha h hh heq
  have hidx : idx.val ≤ n - 1 := by have := idx.isLt; omega
  have hlin := evalBranchedCFPair_update_linear a b hidx
  dsimp only at hlin
  have hupd1 : Function.update (fun h ↦ (a h, 1)) idx.val (1, 1) = fun h ↦ (a₁ h, 1) := by
    ext h <;> by_cases hh : h = idx.val <;> simp [a₁, hh]
  have hupd2 : Function.update (fun h ↦ (a h, 1)) idx.val (2, 1) = fun h ↦ (a₂ h, 1) := by
    ext h <;> by_cases hh : h = idx.val <;> simp [a₂, hh]
  have hc1 := hlin 1 1
  rw [hupd1, evalBranchedCFPair_eq_continuant] at hc1
  have hc2 := hlin 2 1
  rw [hupd2, evalBranchedCFPair_eq_continuant] at hc2
  let φ := caterpillarBondUpdateTwoIso a b n idx
  have hZG₁ : G₁.hosoyaIndex = continuantNum a₁ b (n - 1) :=
    hosoyaIndex_caterpillarBondGraph a₁ b hn ha₁
  have hZG₂ : G₂.hosoyaIndex = G₁.hosoyaIndex + (G₁.deleteVerts {.inl idx}).hosoyaIndex := by
    rw [φ.hosoyaIndex_eq, hosoyaIndex_pointedWedge G₁ trivial B₁ hfalse, hdelB₁, hSB₁]
    ring
  have hZG₂_cont : G₂.hosoyaIndex = continuantNum a₂ b (n - 1) :=
    hosoyaIndex_caterpillarBondGraph a₂ b hn ha₂
  have hHPQ : H.hosoyaIndex = (H.deleteVerts {w₀}).hosoyaIndex + H.satHosoyaIndex w₀ :=
    Graph.hosoyaIndex_eq_deleteVerts_add_satHosoyaIndex H w₀
  rw [hlin H.hosoyaIndex (H.deleteVerts {w₀}).hosoyaIndex]
  set u := evalBranchedCFPair (Function.update (fun h ↦ (a h, 1)) idx.val (1, 0)) b (n - 1)
  set v := evalBranchedCFPair (Function.update (fun h ↦ (a h, 1)) idx.val (0, 1)) b (n - 1)
  ext
  · have hc1_fst := congrArg Prod.fst hc1
    have hc2_fst := congrArg Prod.fst hc2
    dsimp only at hc1_fst hc2_fst ⊢
    have hu1 : u.1 = (G₁.deleteVerts {.inl idx}).hosoyaIndex := by omega
    have huv1 : G₁.hosoyaIndex = u.1 + v.1 := by omega
    rw [caterpillarBondWithBranch_def, hosoyaIndex_pointedWedge G₁ trivial H hw₀,
      hHPQ, huv1, ← hu1]
    ring
  · by_cases hidx0 : idx.val = 0
    · have hidx_eq : idx = ⟨0, hn⟩ := Fin.ext hidx0
      subst hidx_eq
      have hu_snd : u.2 = 0 := by
        dsimp only [u]
        rcases n with _ | _ | m
        · omega
        · simp
        · simp
      have hc1_snd := congrArg Prod.snd hc1
      dsimp only at hc1_snd ⊢
      have hdelG₁ : (G₁.deleteVerts {.inl ⟨0, hn⟩}).hosoyaIndex = continuantDen a₁ b (n - 1) :=
        hosoyaIndex_deleteVerts_head_caterpillarBondGraph a₁ b hn ha₁
      have hv_eq : v.2 = continuantDen a₁ b (n - 1) := by omega
      rw [caterpillarBondWithBranch_def, hosoyaIndex_deleteVerts_pointedWedge G₁ trivial H hw₀,
        hdelG₁, hu_snd, hv_eq, mul_zero, zero_add, mul_comm]
    · have hne : (.inl ⟨0, hn⟩ : CBVert a₁ n) ≠ .inl idx := by
        intro h; exact hidx0 (Fin.ext_iff.mp (Sum.inl.inj h)).symm
      have hidx_mem : (.inl idx : CBVert a₁ n) ∈ V(G₁.deleteVerts {.inl ⟨0, hn⟩}) := by
        rw [Graph.vertexSet_deleteVerts]; exact ⟨trivial, by simp [hne.symm]⟩
      have hdelG₁ : (G₁.deleteVerts {.inl ⟨0, hn⟩}).hosoyaIndex = continuantDen a₁ b (n - 1) :=
        hosoyaIndex_deleteVerts_head_caterpillarBondGraph a₁ b hn ha₁
      have hdelG₂_cont :
          (G₂.deleteVerts {.inl ⟨0, hn⟩}).hosoyaIndex = continuantDen a₂ b (n - 1) :=
        hosoyaIndex_deleteVerts_head_caterpillarBondGraph a₂ b hn ha₂
      have hdelG₂ :
          (G₂.deleteVerts {.inl ⟨0, hn⟩}).hosoyaIndex =
            (G₁.deleteVerts {.inl ⟨0, hn⟩}).hosoyaIndex +
              ((G₁.deleteVerts {.inl ⟨0, hn⟩}).deleteVerts {.inl idx}).hosoyaIndex := by
        have hiso := iso_deleteVerts_hosoyaIndex_eq φ ⟨.inl ⟨0, hn⟩, trivial⟩
        have himg : (φ.vertexEquiv ⟨.inl ⟨0, hn⟩, trivial⟩).1 = .inl (.inl ⟨0, hn⟩) := rfl
        rw [hiso, himg, deleteVerts_pointedWedge_left_of_ne G₁ (.inl idx) B₁ false hne,
          hosoyaIndex_pointedWedge (G₁.deleteVerts {.inl ⟨0, hn⟩}) hidx_mem B₁ hfalse,
          hdelB₁, hSB₁]
        ring
      have hc1_snd := congrArg Prod.snd hc1
      have hc2_snd := congrArg Prod.snd hc2
      dsimp only at hc1_snd hc2_snd ⊢
      have hu2 : u.2 = ((G₁.deleteVerts {.inl ⟨0, hn⟩}).deleteVerts {.inl idx}).hosoyaIndex := by
        omega
      have huv2 : (G₁.deleteVerts {.inl ⟨0, hn⟩}).hosoyaIndex = u.2 + v.2 := by omega
      rw [caterpillarBondWithBranch_def, deleteVerts_pointedWedge_left_of_ne G₁ (.inl idx) H w₀ hne,
        hosoyaIndex_pointedWedge (G₁.deleteVerts {.inl ⟨0, hn⟩}) hidx_mem H hw₀,
        hHPQ, huv2, ← hu2]
      ring

/-- **Hosoya index of a combined branched caterpillar-bond multigraph**: attaching `(H, w₀)` at
spine vertex `idx` of `D_n` yields the first component of `evalBranchedCFPair`. -/
theorem hosoyaIndex_caterpillarBondWithBranch {V E : Type*} (a b : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n)
    (idx : Fin n) (ha : ∀ h, h < n → h ≠ idx.val → 1 ≤ a h)
    (H : Graph V E) {w₀ : V} (hw₀ : w₀ ∈ V(H)) [Finite E(H)] :
    (caterpillarBondWithBranch a b n idx H w₀).hosoyaIndex =
      (evalBranchedCFPair
        (Function.update (fun h ↦ (a h, 1)) idx.val
          (H.hosoyaIndex, (H.deleteVerts {w₀}).hosoyaIndex)) b (n - 1)).1 :=
  congrArg Prod.fst (hosoyaPair_caterpillarBondWithBranch a b hn idx ha H hw₀)

/-- Specialization to a caterpillar-bond branch `D_{m+1}(1, c_1, ..., c_m; d_1, ..., d_m)`
attached at spine vertex `idx` of `D_n`, whose unreduced continued-fraction pair for
`1 + d_1 / (c_1 + ... + d_m / c_m)` is `(continuantNum c d m, continuantDen c d m)`. -/
theorem hosoyaIndex_caterpillarBondWithSubCaterpillar (a b : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n)
    (idx : Fin n) (ha : ∀ h, h < n → h ≠ idx.val → 1 ≤ a h)
    (c d : ℕ → ℕ) (m : ℕ) (hc0 : c 0 = 1) (hc : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ c j) :
    (caterpillarBondWithBranch a b n idx
        (caterpillarBondGraph c d (m + 1)) (.inl 0)).hosoyaIndex =
      (evalBranchedCFPair
        (Function.update (fun h ↦ (a h, 1)) idx.val
          (continuantNum c d m, continuantDen c d m)) b (n - 1)).1 := by
  have hc_all : ∀ j, j < m + 1 → 1 ≤ c j := fun j hj ↦ by
    rcases j with _ | j'
    · omega
    · exact hc (j' + 1) (by omega) (by omega)
  have h0_eq : (0 : Fin (m + 1)) = ⟨0, Nat.succ_pos m⟩ := rfl
  rw [hosoyaIndex_caterpillarBondWithBranch a b hn idx ha _ trivial,
    hosoyaIndex_caterpillarBondGraph c d (Nat.succ_pos m) hc_all, h0_eq,
    hosoyaIndex_deleteVerts_head_caterpillarBondGraph c d (Nat.succ_pos m) hc_all,
    Nat.succ_sub_one]

/-- Genuine-carrier counterexample at `n = 1, idx = 0`: attaching `D_2(1, 2; 1)` (`A_0 = 3/2`)
gives Hosoya index `3`, whereas the scalar rational continuant `p_0` equals `3/2`. -/
theorem hosoyaIndex_caterpillarBondWithBranch_head_ne_continuantNum_rat :
    let c : ℕ → ℕ := fun | 0 => 1 | _ => 2
    let H := caterpillarBondGraph c (fun _ ↦ 1) 2
    let Gc := caterpillarBondWithBranch (fun _ ↦ 1) (fun _ ↦ 1) 1 0 H (.inl 0)
    Gc.hosoyaIndex = 3 ∧
      continuantNum (fun _ ↦ (3 : ℚ) / 2) (fun _ ↦ 1) 0 = 3 / 2 ∧
      (Gc.hosoyaIndex : ℚ) ≠ continuantNum (fun _ ↦ (3 : ℚ) / 2) (fun _ ↦ 1) 0 := by
  dsimp only
  set Gc := caterpillarBondWithBranch (fun _ ↦ 1) (fun _ ↦ 1) 1 0
    (caterpillarBondGraph (fun | 0 => 1 | _ => 2) (fun _ ↦ 1) 2) (.inl 0)
  have hZ : Gc.hosoyaIndex = 3 := by
    rw [hosoyaIndex_caterpillarBondWithSubCaterpillar (fun _ ↦ 1) (fun _ ↦ 1) le_rfl 0
      (fun _ _ _ ↦ le_rfl) (fun | 0 => 1 | _ => 2) (fun _ ↦ 1) 1 rfl
      (fun j h1 _ ↦ by rcases j with _ | _ <;> simp at h1 ⊢)]
    simp
  have hQ : continuantNum (fun _ ↦ (3 : ℚ) / 2) (fun _ ↦ 1) 0 = 3 / 2 := by simp
  exact ⟨hZ, hQ, by rw [hZ, hQ]; norm_num⟩

/-- Genuine-carrier counterexample at `n = 2, idx = 1` (`1 ≤ idx`): attaching `D_2(1, 2; 1)`
(`c_1 = 2, d_1 = 1, A_1 = 3/2`) at spine vertex `1` of `D_2(2, A_1; 1)` forms the `5`-vertex path
with Hosoya index `8`, whereas the scalar rational recurrence gives `p_1 = 2 · (3/2) + 1 = 4`. -/
theorem hosoyaIndex_caterpillarBondWithBranch_interior_ne_continuantNum_rat :
    let a : ℕ → ℕ := fun | 0 => 2 | _ => 1
    let c : ℕ → ℕ := fun | 0 => 1 | _ => 2
    let aRat : ℕ → ℚ := fun | 0 => 2 | _ => (3 : ℚ) / 2
    let H := caterpillarBondGraph c (fun _ ↦ 1) 2
    let Gc := caterpillarBondWithBranch a (fun _ ↦ 1) 2 1 H (.inl 0)
    Gc.hosoyaIndex = 8 ∧
      continuantNum aRat (fun _ ↦ 1) 1 = 4 ∧
      (Gc.hosoyaIndex : ℚ) ≠ continuantNum aRat (fun _ ↦ 1) 1 := by
  dsimp only
  set Gc := caterpillarBondWithBranch (fun | 0 => 2 | _ => 1) (fun _ ↦ 1) 2 1
    (caterpillarBondGraph (fun | 0 => 1 | _ => 2) (fun _ ↦ 1) 2) (.inl 0)
  set aRat : ℕ → ℚ := fun | 0 => 2 | _ => (3 : ℚ) / 2
  have hZ : Gc.hosoyaIndex = 8 := by
    rw [hosoyaIndex_caterpillarBondWithSubCaterpillar (fun | 0 => 2 | _ => 1) (fun _ ↦ 1)
      (by omega) 1 (fun h _ _ ↦ by rcases h with _ | _ <;> simp)
      (fun | 0 => 1 | _ => 2) (fun _ ↦ 1) 1 rfl
      (fun j h1 _ ↦ by rcases j with _ | _ <;> simp at h1 ⊢)]
    simp
  have hQ : continuantNum aRat (fun _ ↦ 1) 1 = 4 := by
    rw [continuantNum_one]
    norm_num [aRat]
  exact ⟨hZ, hQ, by rw [hZ, hQ]; norm_num⟩

/-- Genuine-carrier counterexample to canceling common factors in a branch pair `(P_i, Q_i)`:
attaching `D_3(1, 2, 2; 2, 2)` (`P = 10, Q = 6`) at spine vertex `1` of `D_2(2, A_1; 1)` yields
Hosoya index `26`, whereas substituting the reduced pair `(5, 3)` yields `13`. -/
theorem hosoyaIndex_caterpillarBondWithBranch_ne_reduced_pair :
    let a : ℕ → ℕ := fun | 0 => 2 | _ => 1
    let c : ℕ → ℕ := fun | 0 => 1 | _ => 2
    let redA : ℕ → ℕ × ℕ := fun | 0 => (2, 1) | _ => (5, 3)
    let H := caterpillarBondGraph c (fun _ ↦ 2) 3
    let Gc := caterpillarBondWithBranch a (fun _ ↦ 1) 2 1 H (.inl 0)
    Gc.hosoyaIndex = 26 ∧
      (evalBranchedCFPair redA (fun _ ↦ 1) 1).1 = 13 ∧
      Gc.hosoyaIndex ≠ (evalBranchedCFPair redA (fun _ ↦ 1) 1).1 := by
  dsimp only
  set Gc := caterpillarBondWithBranch (fun | 0 => 2 | _ => 1) (fun _ ↦ 1) 2 1
    (caterpillarBondGraph (fun | 0 => 1 | _ => 2) (fun _ ↦ 2) 3) (.inl 0)
  set redA : ℕ → ℕ × ℕ := fun | 0 => (2, 1) | _ => (5, 3)
  have hZ : Gc.hosoyaIndex = 26 := by
    rw [hosoyaIndex_caterpillarBondWithSubCaterpillar (fun | 0 => 2 | _ => 1) (fun _ ↦ 1)
      (by omega) 1 (fun h _ _ ↦ by rcases h with _ | _ <;> simp)
      (fun | 0 => 1 | _ => 2) (fun _ ↦ 2) 2 rfl
      (fun j h1 _ ↦ by rcases j with _ | _ <;> simp at h1 ⊢)]
    simp
  have hRed : (evalBranchedCFPair redA (fun _ ↦ 1) 1).1 = 13 := by
    simp [redA]
  exact ⟨hZ, hRed, by rw [hZ, hRed]; decide⟩

end CombinedCaterpillarBond

/-! ### `m`-Fold Radial Multigraphs, Ice Crystals, and Periodic 2D Continued Fractions -/

section RadialMultigraphsAndCrystals

/-- **Hosoya index of an `m`-fold radial graph with caterpillar-bond radial arms**: when each of
the `m` radial parts (`m ≥ 1`) is `D_{n+1}(a_0, a_1, ..., a_n; b_1, ..., b_n)` (`n ≥ 1`,
`1 ≤ a k`) amalgamated at its head vertex `.inl 0`, the Hosoya index equals the numerator of
`evalMultiDimCFPair (a 0) m (fun k ↦ (a k, 1)) b n`. -/
theorem hosoyaIndex_mFoldRadialGraph_caterpillarBondGraph (a b : ℕ → ℕ) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (ha : ∀ k, k ≤ n → 1 ≤ a k) :
    (mFoldRadialGraph m (caterpillarBondGraph a b (n + 1)) (.inl 0)).hosoyaIndex =
      (evalMultiDimCFPair (a 0) m (fun k ↦ (a k, 1)) b n).1 := by
  let G := caterpillarBondGraph a b (n + 1)
  have ha' : ∀ k, k < n + 1 → 1 ≤ a k := fun k hk ↦ ha k (by omega)
  have hZ : G.hosoyaIndex = continuantNum a b n := by
    simpa using hosoyaIndex_caterpillarBondGraph a b (Nat.succ_pos n) ha'
  have h0_eq : (0 : Fin (n + 1)) = ⟨0, Nat.succ_pos n⟩ := rfl
  have hdel : (G.deleteVerts {.inl 0}).hosoyaIndex = continuantDen a b n := by
    rw [h0_eq, hosoyaIndex_deleteVerts_head_caterpillarBondGraph a b (Nat.succ_pos n) ha',
      Nat.succ_sub_one]
  rcases n with _ | k
  · omega
  · have hnum := continuantNum_succ_eq_shift a b k
    have hden := continuantDen_succ_eq_shift a b k
    have hsplit := Graph.hosoyaIndex_eq_deleteVerts_add_satHosoyaIndex G (.inl 0)
    have ha0 : 1 ≤ a 0 := ha 0 (Nat.zero_le _)
    set P := continuantNum (fun i ↦ a (i + 1)) (fun i ↦ b (i + 1)) k
    set Q := continuantDen (fun i ↦ a (i + 1)) (fun i ↦ b (i + 1)) k
    have ha0P : a 0 * P = P + (a 0 - 1) * P := by
      calc
        a 0 * P = (1 + (a 0 - 1)) * P := by rw [Nat.add_sub_of_le ha0]
        _ = P + (a 0 - 1) * P := by ring
    have hsat : G.satHosoyaIndex (.inl 0) = (a 0 - 1) * P + b 1 * Q := by
      rw [hZ, hdel, hnum, hden] at hsplit
      omega
    rw [hosoyaIndex_mFoldRadialGraph_of_pos hm G trivial, hdel, hden, hsat,
      evalMultiDimCFPair_succ_eq_of_pos (a 0) hm, evalBranchedCFPair_eq_continuant]
    dsimp only
    congr 1
    ring

/-- Single radial arm `D_3(2, 3, 3; 2, 3)` of the ice-crystal radial family. -/
noncomputable def iceCrystalArm :
    Graph (CBVert iceCrystalASeq 3) (CBEdge iceCrystalASeq iceCrystalBSeq 3) :=
  caterpillarBondGraph iceCrystalASeq iceCrystalBSeq 3

/-- Unfolding characterization of `iceCrystalArm`. -/
theorem iceCrystalArm_def :
    iceCrystalArm = caterpillarBondGraph iceCrystalASeq iceCrystalBSeq 3 := by rfl

/-- The `m`-fold ice-crystal radial multigraph formed by wedging `m` copies of `iceCrystalArm`
at the central white-circle vertex. -/
noncomputable def iceCrystalRadialGraph (m : ℕ) :
    Graph (RadialVert m (CBVert iceCrystalASeq 3) (.inl 0))
      (Fin m × CBEdge iceCrystalASeq iceCrystalBSeq 3) :=
  mFoldRadialGraph m iceCrystalArm (.inl 0)

/-- Unfolding characterization of `iceCrystalRadialGraph`. -/
theorem iceCrystalRadialGraph_def (m : ℕ) :
    iceCrystalRadialGraph m = mFoldRadialGraph m iceCrystalArm (.inl 0) := by rfl

/-- For every `m ≥ 1`, the `m`-fold ice-crystal radial multigraph has Hosoya index
`(18 * m + 12) * 12 ^ (m - 1)`. -/
theorem hosoyaIndex_iceCrystalRadialGraph {m : ℕ} (hm : 1 ≤ m) :
    (iceCrystalRadialGraph m).hosoyaIndex = (18 * m + 12) * 12 ^ (m - 1) := by
  have ha : ∀ k, k ≤ 2 → 1 ≤ iceCrystalASeq k := fun k _ ↦ iceCrystalASeq_pos k
  rw [iceCrystalRadialGraph_def, iceCrystalArm_def,
    hosoyaIndex_mFoldRadialGraph_caterpillarBondGraph iceCrystalASeq iceCrystalBSeq hm
      (by omega) ha]
  have hcf :
      evalMultiDimCFPair (iceCrystalASeq 0) m (fun k ↦ (iceCrystalASeq k, 1)) iceCrystalBSeq 2 =
        evalMultiDimCFPair 2 m (fun _ ↦ (3, 1)) iceCrystalBSeq 2 := by
    rw [iceCrystalASeq_zero, evalMultiDimCFPair_succ, evalMultiDimCFPair_succ]
    have htail :
        evalBranchedCFPair (fun k ↦ (iceCrystalASeq (k + 1), 1))
          (fun k ↦ iceCrystalBSeq (k + 1)) 1 =
          evalBranchedCFPair (fun _ ↦ (3, 1)) (fun k ↦ iceCrystalBSeq (k + 1)) 1 :=
      evalBranchedCFPair_congr (fun k _ ↦ by simp) (fun _ _ _ ↦ rfl)
    rw [htail]
  rw [hcf, evalMultiDimCFPair_iceCrystal hm]

/-- Concrete Hosoya indices of the `m`-fold ice-crystal radial multigraph for `m = 1, 2, 3, 8`. -/
theorem hosoyaIndex_iceCrystalRadialGraph_examples :
    (iceCrystalRadialGraph 1).hosoyaIndex = 30 ∧
      (iceCrystalRadialGraph 2).hosoyaIndex = 576 ∧
      (iceCrystalRadialGraph 3).hosoyaIndex = 9504 ∧
      (iceCrystalRadialGraph 8).hosoyaIndex = 5589762048 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [hosoyaIndex_iceCrystalRadialGraph (by omega)]; norm_num)

/-- Reversing the bond multiplicities `(2, 3)` to `(3, 2)` produces `D_3(2, 3, 3; 3, 2)`, whose
Hosoya index is `31` rather than `30`. -/
theorem hosoyaIndex_caterpillarBondGraph_swapped_ice_arm :
    let bSwap : ℕ → ℕ := fun | 1 => 3 | _ => 2
    (caterpillarBondGraph iceCrystalASeq bSwap 3).hosoyaIndex = 31 ∧
      (caterpillarBondGraph iceCrystalASeq bSwap 3).hosoyaIndex ≠
        (iceCrystalRadialGraph 1).hosoyaIndex := by
  dsimp only
  set bSwap : ℕ → ℕ := fun | 1 => 3 | _ => 2
  have hZ : (caterpillarBondGraph iceCrystalASeq bSwap 3).hosoyaIndex = 31 := by
    rw [hosoyaIndex_caterpillarBondGraph iceCrystalASeq bSwap (by omega)
      (fun k _ ↦ iceCrystalASeq_pos k)]
    simp [bSwap]
  exact ⟨hZ, by rw [hZ, hosoyaIndex_iceCrystalRadialGraph_examples.1]; decide⟩

/-- **General single-bond-step `m`-fold radial Hosoya formula**: for any finite rooted multigraph
`(G_tail, r_tail)`, if each radial arm attaches `a₀ - 1` pendant leaves (`1 ≤ a₀`) and `b₁`
parallel bond edges from the central vertex to `r_tail`, then the `m`-fold radial graph (`1 ≤ m`)
has pair `iterUnreducedAdd (m * (a₀ - 1) + 1, 1) (b₁ * Z(G_tail - {r_tail}), Z(G_tail)) m`. -/
theorem hosoyaPair_mFoldRadialGraph_arm {V E : Type*} {a₀ m : ℕ} (ha₀ : 1 ≤ a₀) (hm : 1 ≤ m)
    (b₁ : ℕ) (G_tail : Graph V E) {r_tail : V} (hr : r_tail ∈ V(G_tail)) [Finite E(G_tail)] :
    let arm := pointedWedge (caterpillarBondGraph (fun _ ↦ a₀) 0 1) (.inl 0)
      (prependBondBundle b₁ G_tail r_tail) (.inl false)
    let R := mFoldRadialGraph m arm (.inl (.inl 0))
    (R.hosoyaIndex, (R.deleteVerts {.inl ()}).hosoyaIndex) =
      iterUnreducedAdd (m * (a₀ - 1) + 1, 1)
        (b₁ * (G_tail.deleteVerts {r_tail}).hosoyaIndex, G_tail.hosoyaIndex) m := by
  dsimp only
  let S₀ := caterpillarBondGraph (fun _ ↦ a₀) 0 1
  let B₁ := prependBondBundle b₁ G_tail r_tail
  let arm := pointedWedge S₀ (.inl 0) B₁ (.inl false)
  have hrB₁ : (.inl false : PointedWedgeVert Bool V r_tail) ∈ V(B₁) :=
    mem_vertexSet_prependBondBundle b₁ G_tail r_tail
  have hrArm : (.inl (.inl 0) : PointedWedgeVert (CBVert (fun _ ↦ a₀) 1) _ (.inl false)) ∈
      V(arm) := mem_vertexSet_pointedWedge_left trivial B₁ (.inl false)
  have hZS₀ : S₀.hosoyaIndex = a₀ := hosoyaIndex_caterpillarBondGraph_one _ _ ha₀
  have hdelS₀ : (S₀.deleteVerts {.inl 0}).hosoyaIndex = 1 :=
    hosoyaIndex_deleteVerts_head_caterpillarBondGraph _ _ le_rfl (fun _ _ ↦ ha₀)
  have hSS₀ : S₀.satHosoyaIndex (.inl 0) = a₀ - 1 := by
    have h := Graph.hosoyaIndex_eq_deleteVerts_add_satHosoyaIndex S₀ (.inl 0)
    omega
  have hdelArm : (arm.deleteVerts {.inl (.inl 0)}).hosoyaIndex = G_tail.hosoyaIndex := by
    rw [hosoyaIndex_deleteVerts_pointedWedge S₀ trivial B₁ hrB₁, hdelS₀, one_mul,
      hosoyaIndex_deleteVerts_prependBondBundle b₁ G_tail hr]
  have hsatArm : arm.satHosoyaIndex (.inl (.inl 0)) =
      (a₀ - 1) * G_tail.hosoyaIndex + b₁ * (G_tail.deleteVerts {r_tail}).hosoyaIndex := by
    rw [satHosoyaIndex_pointedWedge S₀ trivial B₁ hrB₁, hSS₀, hdelS₀, one_mul,
      hosoyaIndex_deleteVerts_prependBondBundle b₁ G_tail hr,
      satHosoyaIndex_prependBondBundle b₁ G_tail hr]
  rw [hosoyaIndex_mFoldRadialGraph_of_pos hm arm hrArm,
    hosoyaIndex_deleteVerts_center_mFoldRadialGraph m arm hrArm,
    hdelArm, hsatArm, iterUnreducedAdd_eq_of_pos _ _ _ hm]
  ext
  · simp only [Nat.cast_id]
    ring
  · rfl

/-- Inductive family of finite loopless rooted branched caterpillar-bond and `m`-fold radial
multigraphs. -/
inductive BranchedGraph : Type
  | star (a : ℕ) : BranchedGraph
  | consStep (head : BranchedGraph) (bond : ℕ) (tail : BranchedGraph) : BranchedGraph
  | radial (m : ℕ) (arm : BranchedGraph) : BranchedGraph

/-- Positivity condition ensuring every star parameter `a ≥ 1` and radial multiplicity `m ≥ 1`. -/
def BranchedGraph.WellFormed : BranchedGraph → Prop
  | .star a => 1 ≤ a
  | .consStep head _ tail => head.WellFormed ∧ tail.WellFormed
  | .radial m arm => 1 ≤ m ∧ arm.WellFormed

@[simp]
theorem BranchedGraph.wellFormed_star_iff (a : ℕ) :
    (BranchedGraph.star a).WellFormed ↔ 1 ≤ a := by rfl

@[simp]
theorem BranchedGraph.wellFormed_consStep_iff (head : BranchedGraph) (bond : ℕ)
    (tail : BranchedGraph) :
    (BranchedGraph.consStep head bond tail).WellFormed ↔ head.WellFormed ∧ tail.WellFormed := by
  rfl

@[simp]
theorem BranchedGraph.wellFormed_radial_iff (m : ℕ) (arm : BranchedGraph) :
    (BranchedGraph.radial m arm).WellFormed ↔ 1 ≤ m ∧ arm.WellFormed := by rfl

/-- Ambient vertex type paired with the distinguished root vertex of `T : BranchedGraph`. -/
@[expose] def BranchedGraph.carrier : BranchedGraph → Σ V : Type, V
  | .star a => ⟨CBVert (fun _ ↦ a) 1, .inl 0⟩
  | .consStep head _ tail =>
    let h := head.carrier
    let t := tail.carrier
    ⟨PointedWedgeVert h.1 (PointedWedgeVert Bool t.1 t.2) (.inl false), .inl h.2⟩
  | .radial m arm =>
    let c := arm.carrier
    ⟨RadialVert m c.1 c.2, .inl ()⟩

/-- Ambient vertex type of the concrete multigraph realized by `T : BranchedGraph`. -/
@[expose] def BranchedVert (T : BranchedGraph) : Type :=
  T.carrier.1

/-- Distinguished root vertex of `T : BranchedGraph`. -/
@[expose] def BranchedGraph.root (T : BranchedGraph) : BranchedVert T :=
  T.carrier.2

/-- Ambient edge type of the concrete multigraph realized by `T : BranchedGraph`. -/
@[expose] def BranchedEdge : BranchedGraph → Type
  | .star a => CBEdge (fun _ ↦ a) 0 1
  | .consStep head bond tail => BranchedEdge head ⊕ (Fin bond ⊕ BranchedEdge tail)
  | .radial m arm => Fin m × BranchedEdge arm

/-- Concrete pointed multigraph realized by `T : BranchedGraph`. -/
noncomputable def BranchedGraph.toGraph :
    (T : BranchedGraph) → Graph (BranchedVert T) (BranchedEdge T)
  | .star a => caterpillarBondGraph (fun _ ↦ a) 0 1
  | .consStep head bond tail =>
    pointedWedge head.toGraph head.root
      (prependBondBundle bond tail.toGraph tail.root) (.inl false)
  | .radial m arm => mFoldRadialGraph m arm.toGraph arm.root

@[simp]
theorem BranchedGraph.toGraph_star (a : ℕ) :
    (BranchedGraph.star a).toGraph = caterpillarBondGraph (fun _ ↦ a) 0 1 := by rfl

@[simp]
theorem BranchedGraph.toGraph_consStep (head : BranchedGraph) (bond : ℕ) (tail : BranchedGraph) :
    (BranchedGraph.consStep head bond tail).toGraph =
      pointedWedge head.toGraph head.root
        (prependBondBundle bond tail.toGraph tail.root) (.inl false) := by rfl

@[simp]
theorem BranchedGraph.toGraph_radial (m : ℕ) (arm : BranchedGraph) :
    (BranchedGraph.radial m arm).toGraph = mFoldRadialGraph m arm.toGraph arm.root := by rfl

/-- The distinguished root `T.root` belongs to `V(T.toGraph)`. -/
theorem BranchedGraph.root_mem_vertexSet (T : BranchedGraph) :
    T.root ∈ V(T.toGraph) := by
  induction T with
  | star a =>
    rw [BranchedGraph.toGraph_star]
    trivial
  | consStep head bond tail ih_head _ =>
    rw [BranchedGraph.toGraph_consStep]
    exact mem_vertexSet_pointedWedge_left ih_head
      (prependBondBundle bond tail.toGraph tail.root) (.inl false)
  | radial m arm _ =>
    rw [BranchedGraph.toGraph_radial]
    exact center_mem_mFoldRadialGraph m arm.toGraph arm.root

instance instFiniteEdgeSetBranchedGraph (T : BranchedGraph) : Finite E(T.toGraph) := by
  induction T with
  | star _ =>
    change Finite E(caterpillarBondGraph _ 0 1)
    infer_instance
  | consStep head bond tail ih_head ih_tail =>
    exact instFiniteEdgeSetPointedWedge head.toGraph head.root
      (prependBondBundle bond tail.toGraph tail.root) (.inl false)
  | radial m arm ih_arm =>
    exact instFiniteEdgeSetMFoldRadialGraph m arm.toGraph arm.root

instance instLooplessBranchedGraph (T : BranchedGraph) : T.toGraph.Loopless := by
  induction T with
  | star _ =>
    change (caterpillarBondGraph _ 0 1).Loopless
    infer_instance
  | consStep head bond tail ih_head ih_tail =>
    exact instLooplessPointedWedge head.toGraph head.root
      (prependBondBundle bond tail.toGraph tail.root) (.inl false)
  | radial m arm ih_arm =>
    exact instLooplessMFoldRadialGraph m arm.toGraph arm.root

/-- Unreduced continued-fraction pair `(P, Q)` associated recursively to `T : BranchedGraph`. -/
def BranchedGraph.evalCFPair : BranchedGraph → ℕ × ℕ
  | .star a => (a, 1)
  | .consStep head bond tail =>
    let t := tail.evalCFPair
    unreducedAdd head.evalCFPair (bond * t.2, t.1)
  | .radial m arm =>
    let p := arm.evalCFPair
    iterUnreducedAdd (1, 1) (p.1 - p.2, p.2) m

@[simp]
theorem BranchedGraph.evalCFPair_star (a : ℕ) :
    (BranchedGraph.star a).evalCFPair = (a, 1) := by rfl

@[simp]
theorem BranchedGraph.evalCFPair_consStep (head : BranchedGraph) (bond : ℕ)
    (tail : BranchedGraph) :
    (BranchedGraph.consStep head bond tail).evalCFPair =
      let t := tail.evalCFPair
      unreducedAdd head.evalCFPair (bond * t.2, t.1) := by rfl

@[simp]
theorem BranchedGraph.evalCFPair_radial (m : ℕ) (arm : BranchedGraph) :
    (BranchedGraph.radial m arm).evalCFPair =
      let p := arm.evalCFPair
      iterUnreducedAdd (1, 1) (p.1 - p.2, p.2) m := by rfl

/-- For every well-formed `T : BranchedGraph`, the pair `(Z(T), Z(T - {root}))` equals
`T.evalCFPair`. -/
theorem BranchedGraph.hosoyaPair_eq_evalCFPair {T : BranchedGraph} (hwf : T.WellFormed) :
    (T.toGraph.hosoyaIndex, (T.toGraph.deleteVerts {T.root}).hosoyaIndex) = T.evalCFPair := by
  induction T with
  | star a =>
    rw [BranchedGraph.wellFormed_star_iff] at hwf
    ext
    · exact hosoyaIndex_caterpillarBondGraph_one (fun _ ↦ a) 0 hwf
    · exact hosoyaIndex_deleteVerts_head_caterpillarBondGraph (fun _ ↦ a) 0 le_rfl (fun _ _ ↦ hwf)
  | consStep head bond tail ih_head ih_tail =>
    rcases hwf with ⟨hwf_h, hwf_t⟩
    have ihH := ih_head hwf_h
    have ihT := ih_tail hwf_t
    have hZh : head.toGraph.hosoyaIndex = (head.evalCFPair).1 := congrArg Prod.fst ihH
    have hQh : (head.toGraph.deleteVerts {head.root}).hosoyaIndex = (head.evalCFPair).2 :=
      congrArg Prod.snd ihH
    have hZt : tail.toGraph.hosoyaIndex = (tail.evalCFPair).1 := congrArg Prod.fst ihT
    have hQt : (tail.toGraph.deleteVerts {tail.root}).hosoyaIndex = (tail.evalCFPair).2 :=
      congrArg Prod.snd ihT
    let B₁ := prependBondBundle bond tail.toGraph tail.root
    have hrB₁ : (.inl false : PointedWedgeVert Bool _ tail.root) ∈ V(B₁) :=
      mem_vertexSet_prependBondBundle bond tail.toGraph tail.root
    ext
    · change (pointedWedge head.toGraph head.root B₁ (.inl false)).hosoyaIndex = _
      rw [hosoyaIndex_pointedWedge head.toGraph head.root_mem_vertexSet B₁ hrB₁,
        hosoyaIndex_deleteVerts_prependBondBundle bond tail.toGraph tail.root_mem_vertexSet,
        satHosoyaIndex_prependBondBundle bond tail.toGraph tail.root_mem_vertexSet,
        hZh, hQh, hZt, hQt, BranchedGraph.evalCFPair_consStep, unreducedAdd_fst]
    · change ((pointedWedge head.toGraph head.root B₁ (.inl false)).deleteVerts
        {.inl head.root}).hosoyaIndex = _
      rw [hosoyaIndex_deleteVerts_pointedWedge head.toGraph head.root_mem_vertexSet B₁ hrB₁,
        hosoyaIndex_deleteVerts_prependBondBundle bond tail.toGraph tail.root_mem_vertexSet,
        hQh, hZt, BranchedGraph.evalCFPair_consStep, unreducedAdd_snd]
  | radial m arm ih_arm =>
    rcases hwf with ⟨hm, hwf_a⟩
    have ihA := ih_arm hwf_a
    have hZa : arm.toGraph.hosoyaIndex = (arm.evalCFPair).1 := congrArg Prod.fst ihA
    have hQa : (arm.toGraph.deleteVerts {arm.root}).hosoyaIndex = (arm.evalCFPair).2 :=
      congrArg Prod.snd ihA
    have hsplit := Graph.hosoyaIndex_eq_deleteVerts_add_satHosoyaIndex arm.toGraph arm.root
    have hsa : arm.toGraph.satHosoyaIndex arm.root = (arm.evalCFPair).1 - (arm.evalCFPair).2 := by
      omega
    change ((mFoldRadialGraph m arm.toGraph arm.root).hosoyaIndex,
      ((mFoldRadialGraph m arm.toGraph arm.root).deleteVerts {.inl ()}).hosoyaIndex) = _
    rw [hosoyaIndex_mFoldRadialGraph_of_pos hm arm.toGraph arm.root_mem_vertexSet,
      hosoyaIndex_deleteVerts_center_mFoldRadialGraph m arm.toGraph arm.root_mem_vertexSet,
      BranchedGraph.evalCFPair_radial, iterUnreducedAdd_eq_of_pos _ _ _ hm, hQa, hsa]
    ext <;> simp

/-- For every well-formed `T : BranchedGraph`, `Z(T) = (T.evalCFPair).1`. -/
theorem BranchedGraph.hosoyaIndex_eq_evalCFPair_fst {T : BranchedGraph} (hwf : T.WellFormed) :
    T.toGraph.hosoyaIndex = (T.evalCFPair).1 :=
  congrArg Prod.fst (T.hosoyaPair_eq_evalCFPair hwf)

/-- Build a branched spine chain of length `k + 1` from rooted subgraphs `sub 0, ..., sub k` and
bond multiplicities `b 1, ..., b k`. -/
def branchedSpineChain : ℕ → (ℕ → ℕ) → (ℕ → BranchedGraph) → BranchedGraph
  | 0, _, sub => sub 0
  | k + 1, b, sub =>
    .consStep (sub 0) (b 1)
      (branchedSpineChain k (fun i ↦ b (i + 1)) (fun i ↦ sub (i + 1)))

@[simp]
theorem branchedSpineChain_zero (b : ℕ → ℕ) (sub : ℕ → BranchedGraph) :
    branchedSpineChain 0 b sub = sub 0 := by rfl

@[simp]
theorem branchedSpineChain_succ (k : ℕ) (b : ℕ → ℕ) (sub : ℕ → BranchedGraph) :
    branchedSpineChain (k + 1) b sub =
      .consStep (sub 0) (b 1)
        (branchedSpineChain k (fun i ↦ b (i + 1)) (fun i ↦ sub (i + 1))) := by rfl

/-- A `branchedSpineChain` of well-formed subgraphs is well-formed. -/
theorem wellFormed_branchedSpineChain (k : ℕ) (b : ℕ → ℕ) (sub : ℕ → BranchedGraph)
    (hsub : ∀ i ≤ k, (sub i).WellFormed) :
    (branchedSpineChain k b sub).WellFormed := by
  induction k generalizing b sub with
  | zero =>
    rw [branchedSpineChain_zero]
    exact hsub 0 le_rfl
  | succ j ih =>
    rw [branchedSpineChain_succ, BranchedGraph.wellFormed_consStep_iff]
    exact ⟨hsub 0 (Nat.zero_le _), ih _ _ (fun i hi ↦ hsub (i + 1) (by omega))⟩

@[simp]
theorem evalCFPair_branchedSpineChain (k : ℕ) (b : ℕ → ℕ) (sub : ℕ → BranchedGraph) :
    (branchedSpineChain k b sub).evalCFPair =
      evalBranchedCFPair (fun i ↦ (sub i).evalCFPair) b k := by
  induction k generalizing b sub with
  | zero => simp
  | succ j ih => simp [ih]

/-- General radial arm `ℜ` with `a₀ - 1` leaves at the central vertex and `n` spine steps
(`b 1 .. b n`) carrying arbitrary branched or radial subgraphs `𝔄 1 .. 𝔄 n`. -/
def branchedRadialArm (a₀ : ℕ) (b : ℕ → ℕ) (𝔄 : ℕ → BranchedGraph) : ℕ → BranchedGraph
  | 0 => .star a₀
  | n + 1 =>
    .consStep (.star a₀) (b 1)
      (branchedSpineChain n (fun i ↦ b (i + 1)) (fun i ↦ 𝔄 (i + 1)))

@[simp]
theorem branchedRadialArm_zero (a₀ : ℕ) (b : ℕ → ℕ) (𝔄 : ℕ → BranchedGraph) :
    branchedRadialArm a₀ b 𝔄 0 = .star a₀ := by rfl

@[simp]
theorem branchedRadialArm_succ (a₀ : ℕ) (b : ℕ → ℕ) (𝔄 : ℕ → BranchedGraph) (n : ℕ) :
    branchedRadialArm a₀ b 𝔄 (n + 1) =
      .consStep (.star a₀) (b 1)
        (branchedSpineChain n (fun i ↦ b (i + 1)) (fun i ↦ 𝔄 (i + 1))) := by rfl

/-- The `m`-fold radial graph whose `m` radial parts are copies of `branchedRadialArm a₀ b 𝔄 n`
amalgamated at the central white-circle vertex. -/
def branchedRadialGraph (m a₀ : ℕ) (b : ℕ → ℕ) (𝔄 : ℕ → BranchedGraph) (n : ℕ) :
    BranchedGraph :=
  .radial m (branchedRadialArm a₀ b 𝔄 n)

/-- Unfolding characterization of `branchedRadialGraph`. -/
theorem branchedRadialGraph_def (m a₀ : ℕ) (b : ℕ → ℕ) (𝔄 : ℕ → BranchedGraph) (n : ℕ) :
    branchedRadialGraph m a₀ b 𝔄 n = .radial m (branchedRadialArm a₀ b 𝔄 n) := by rfl

/-- **Multidimensional continued-fraction Hosoya pair identity for `m`-fold radial graphs**:
for `1 ≤ m`, `1 ≤ a₀`, and well-formed radial subgraphs `𝔄 1, ..., 𝔄 n`, the `m`-fold radial
multigraph `(branchedRadialGraph m a₀ b 𝔄 n).toGraph` has Hosoya pair
`evalMultiDimCFPair a₀ m (fun k ↦ (𝔄 k).evalCFPair) b n`. -/
theorem hosoyaPair_branchedRadialGraph {m a₀ : ℕ} (hm : 1 ≤ m) (ha₀ : 1 ≤ a₀)
    (b : ℕ → ℕ) (𝔄 : ℕ → BranchedGraph) (n : ℕ)
    (h𝔄 : ∀ k, 1 ≤ k → k ≤ n → (𝔄 k).WellFormed) :
    let G := (branchedRadialGraph m a₀ b 𝔄 n).toGraph
    let r := (branchedRadialGraph m a₀ b 𝔄 n).root
    (G.hosoyaIndex, (G.deleteVerts {r}).hosoyaIndex) =
      evalMultiDimCFPair a₀ m (fun k ↦ (𝔄 k).evalCFPair) b n := by
  dsimp only
  have hwf : (branchedRadialGraph m a₀ b 𝔄 n).WellFormed := by
    rw [branchedRadialGraph_def, BranchedGraph.wellFormed_radial_iff]
    refine ⟨hm, ?_⟩
    rcases n with _ | k
    · simpa using ha₀
    · rw [branchedRadialArm_succ, BranchedGraph.wellFormed_consStep_iff,
        BranchedGraph.wellFormed_star_iff]
      exact ⟨ha₀, wellFormed_branchedSpineChain k _ _
        (fun i hi ↦ h𝔄 (i + 1) (by omega) (by omega))⟩
  rw [BranchedGraph.hosoyaPair_eq_evalCFPair hwf, branchedRadialGraph_def]
  rcases n with _ | k
  · simp [iterUnreducedAdd_eq_of_pos _ _ _ hm]
    omega
  · simp only [branchedRadialArm_succ, BranchedGraph.evalCFPair_radial,
      BranchedGraph.evalCFPair_consStep, BranchedGraph.evalCFPair_star,
      evalCFPair_branchedSpineChain, unreducedAdd_fst, unreducedAdd_snd, one_mul]
    rw [iterUnreducedAdd_eq_of_pos _ _ _ hm, evalMultiDimCFPair_succ_eq_of_pos a₀ hm]
    set tail := evalBranchedCFPair (fun i ↦ (𝔄 (i + 1)).evalCFPair) (fun i ↦ b (i + 1)) k
    have hsub : a₀ * tail.1 + b 1 * tail.2 - tail.1 = (a₀ - 1) * tail.1 + b 1 * tail.2 := by
      have haP : a₀ * tail.1 = tail.1 + (a₀ - 1) * tail.1 := by
        calc
          a₀ * tail.1 = (1 + (a₀ - 1)) * tail.1 := by rw [Nat.add_sub_of_le ha₀]
          _ = tail.1 + (a₀ - 1) * tail.1 := by ring
      omega
    ext
    · simp only [Nat.cast_id, hsub]
      ring
    · rfl

/-- **Hosoya index of an `m`-fold radial graph via multidimensional continued fractions**:
for `1 ≤ m`, `1 ≤ a₀`, and well-formed subgraphs `𝔄 1, ..., 𝔄 n`, the Hosoya index of the
`m`-fold radial multigraph `(branchedRadialGraph m a₀ b 𝔄 n).toGraph` equals the numerator of
`evalMultiDimCFPair a₀ m (fun k ↦ (𝔄 k).evalCFPair) b n`. -/
theorem hosoyaIndex_branchedRadialGraph {m a₀ : ℕ} (hm : 1 ≤ m) (ha₀ : 1 ≤ a₀)
    (b : ℕ → ℕ) (𝔄 : ℕ → BranchedGraph) (n : ℕ)
    (h𝔄 : ∀ k, 1 ≤ k → k ≤ n → (𝔄 k).WellFormed) :
    (branchedRadialGraph m a₀ b 𝔄 n).toGraph.hosoyaIndex =
      (evalMultiDimCFPair a₀ m (fun k ↦ (𝔄 k).evalCFPair) b n).1 :=
  congrArg Prod.fst (hosoyaPair_branchedRadialGraph hm ha₀ b 𝔄 n h𝔄)

/-- Recursive `2`-fold radial crystal multigraph corresponding to the depth-`d` convergent of the
period-`1` two-dimensional continued fraction with parameters `(a₀, b)`. -/
def periodicRadialCrystal (a₀ b : ℕ) : ℕ → BranchedGraph
  | 0 => .star (2 * (a₀ - 1) + 1)
  | d + 1 => branchedRadialGraph 2 a₀ (fun _ ↦ b) (fun _ ↦ periodicRadialCrystal a₀ b d) 1

@[simp]
theorem periodicRadialCrystal_zero (a₀ b : ℕ) :
    periodicRadialCrystal a₀ b 0 = .star (2 * (a₀ - 1) + 1) := by rfl

@[simp]
theorem periodicRadialCrystal_succ (a₀ b d : ℕ) :
    periodicRadialCrystal a₀ b (d + 1) =
      branchedRadialGraph 2 a₀ (fun _ ↦ b) (fun _ ↦ periodicRadialCrystal a₀ b d) 1 := by rfl

/-- For `1 ≤ a₀`, every convergent `periodicRadialCrystal a₀ b d` is well-formed. -/
theorem wellFormed_periodicRadialCrystal {a₀ : ℕ} (ha₀ : 1 ≤ a₀) (b d : ℕ) :
    (periodicRadialCrystal a₀ b d).WellFormed := by
  induction d with
  | zero => simp
  | succ _ ih =>
    rw [periodicRadialCrystal_succ, branchedRadialGraph_def]
    simp [ha₀, ih]

/-- For `1 ≤ a₀`, the Hosoya pair of `(periodicRadialCrystal a₀ b d).toGraph` equals
`periodic2DCFPair a₀ b d`. -/
theorem hosoyaPair_periodicRadialCrystal {a₀ : ℕ} (ha₀ : 1 ≤ a₀) (b d : ℕ) :
    let G := (periodicRadialCrystal a₀ b d).toGraph
    let r := (periodicRadialCrystal a₀ b d).root
    (G.hosoyaIndex, (G.deleteVerts {r}).hosoyaIndex) = periodic2DCFPair a₀ b d := by
  dsimp only
  induction d with
  | zero =>
    rw [BranchedGraph.hosoyaPair_eq_evalCFPair (wellFormed_periodicRadialCrystal ha₀ b 0)]
    simp
  | succ k ih =>
    have heval : (periodicRadialCrystal a₀ b k).evalCFPair = periodic2DCFPair a₀ b k := by
      rw [← BranchedGraph.hosoyaPair_eq_evalCFPair (wellFormed_periodicRadialCrystal ha₀ b k), ih]
    rw [periodicRadialCrystal_succ, hosoyaPair_branchedRadialGraph (by omega) ha₀ _ _ 1
      (fun _ _ _ ↦ wellFormed_periodicRadialCrystal ha₀ b k)]
    simp [heval]

/-- For `1 ≤ a₀`, the Hosoya index of `(periodicRadialCrystal a₀ b d).toGraph` equals the
numerator of `periodic2DCFPair a₀ b d`. -/
theorem hosoyaIndex_periodicRadialCrystal {a₀ : ℕ} (ha₀ : 1 ≤ a₀) (b d : ℕ) :
    (periodicRadialCrystal a₀ b d).toGraph.hosoyaIndex = (periodic2DCFPair a₀ b d).1 :=
  congrArg Prod.fst (hosoyaPair_periodicRadialCrystal ha₀ b d)

/-- At `a₀ = 2, b = 2, d = 3`, the `45`-vertex, `58`-edge periodic radial crystal multigraph has
Hosoya index `143118495`. -/
theorem hosoyaIndex_periodicRadialCrystal_two_two_three :
    (periodicRadialCrystal 2 2 3).toGraph.hosoyaIndex = 143118495 := by
  rw [hosoyaIndex_periodicRadialCrystal (by omega) 2 3, periodic2DCFPair_two_two_three]

end RadialMultigraphsAndCrystals

end Papers.arxiv_2105_08277
