module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shai Haran,
"Meditations on the Farey Fractal", arXiv:2105.14537 (v2),
https://arxiv.org/abs/2105.14537. Original paper copyright (c) 2021 Shai Haran,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2105_14537.FriezePatterns
public import Papers.arxiv_2105_14537.StarSets

import Mathlib.Tactic

/-!
# Boundary Fins, Star-Set Fibration, and Coronas

Formalization of Section 6 (Remark 6.6--(6.13), including
Definition 6.11) of Shai Haran, *Meditations on the Farey Fractal* (`arXiv:2105.14537v2`).

## Main declarations

- Remark 6.6--(6.10): `IdealSet.phiIdeal_vertex_eq`,
  `IdealSet.phiIdeal_boundaryEdges`, `IdealSet.starSet_fin_cases`,
  `IdealSet.remark62_treeLT_counterexample`, `IdealSet.lambda`, `IdealSet.eq_compVec_lambda`,
  `IdealSet.lambda_compVec`, `IdealSet.nonemptyStarSetEquivSigma`.
- Definition 6.11, (6.12)--(6.13): `IdealSet.IsIterStarSet`,
  `IdealSet.IsCorona`, `IdealSet.Corona`, `IdealSet.CoronaDeg`, `IdealSet.phiCorona`,
  `IdealSet.two_mul_m_phiCorona_add_vecL1Norm`, `IdealSet.nonemptyCoronaEquivSigma`,
  `IdealSet.instDecidablePredIsCorona`.

## Formalization Notes

- **Parenthetical tree-order condition in Remark 6.6 (`arXiv:2105.14537v2`,
  `fib.tex:1575, 1590`)**: In (6.7), for $(f_{c_i}^+)$ with $c_{i'} = (c_i)_+ + n c_i$,
  $c_{i'} \lideal c_i$ when $n = 0$ and $c_i \lideal c_{i'}$ when $n \ge 1$ (and symmetrically in
  $(f_{c_{i'}}^-)$), whereas `fib.tex:1575, 1590` swap $n = 0$ and $n \ge 1$. See
  `IdealSet.starSet_fin_cases` and `IdealSet.remark62_treeLT_counterexample`.
-/

public section

namespace Papers.arxiv_2105_14537

namespace IdealSet

private lemma fin_cast_cast_eq {n m : ℕ} (h1 : n = m) (h2 : m = n) (i : Fin n) :
    (i.cast h1).cast h2 = i := Fin.ext rfl

private def vX (c : IdealSet) (k : ℕ) : ℤ := if hk : k < c.m + 1 then (c.vertex ⟨k, hk⟩).x else 0
private def vY (c : IdealSet) (k : ℕ) : ℤ := if hk : k < c.m + 1 then (c.vertex ⟨k, hk⟩).y else 0
private lemma vX_eq {c : IdealSet} {k : ℕ} (hk : k < c.m + 1) :
    vX c k = (c.vertex ⟨k, hk⟩).x := by simp [vX, hk]
private lemma vY_eq {c : IdealSet} {k : ℕ} (hk : k < c.m + 1) :
    vY c k = (c.vertex ⟨k, hk⟩).y := by simp [vY, hk]

private lemma affine_prog_left (g : ℕ → ℤ) {lo hi : ℕ} (hlo : lo < hi)
    (hstep : ∀ k, lo < k → k < hi → 2 * g k = g (k - 1) + g (k + 1)) :
    ∀ t ≤ hi - lo, g (lo + t) = g lo + (t : ℤ) * (g (lo + 1) - g lo) := by
  intro t ht; induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | _ | t' <;> [simp; simp; skip]
    have h2 := hstep (lo + t' + 1) (by omega) (by omega)
    have ih1 := ih t' (by omega) (by omega); have ih2 := ih (t' + 1) (by omega) (by omega)
    rw [show lo + t' + 1 - 1 = lo + t' by omega, show lo + t' + 1 + 1 = lo + (t' + 1 + 1) by omega]
      at h2
    rw [show lo + (t' + 1) = lo + t' + 1 by omega] at ih2; push_cast at ih1 ih2 ⊢; linarith

private lemma affine_prog_right (g : ℕ → ℤ) {lo hi : ℕ} (hlo : lo < hi)
    (hstep : ∀ k, lo < k → k < hi → 2 * g k = g (k - 1) + g (k + 1)) :
    ∀ s ≤ hi - lo, g (hi - s) = g hi + (s : ℤ) * (g (hi - 1) - g hi) := by
  let g' : ℕ → ℤ := fun t ↦ if t ≤ hi - lo then g (hi - t) else 0
  have hstep' : ∀ k, 0 < k → k < hi - lo → 2 * g' k = g' (k - 1) + g' (k + 1) := fun k _ _ ↦ by
    simp only [g', show k ≤ hi - lo by omega, show k - 1 ≤ hi - lo by omega,
      show k + 1 ≤ hi - lo by omega, ↓reduceIte]
    have h2 := hstep (hi - k) (by omega) (by omega)
    rw [show hi - k - 1 = hi - (k + 1) by omega, show hi - k + 1 = hi - (k - 1) by omega] at h2
    linarith
  intro s hs; simpa [g', hs, show 1 ≤ hi - lo by omega] using
    affine_prog_left g' (Nat.sub_pos_of_lt hlo) hstep' s hs

/-! ### Part 4: Boundary Fins, Unique Factorization $c = \Phi c \circ \lambda_c$, and Fibration -/

/-- Boundary vertices of $\Phi c$ coincide with $c^{\min}$ (Remark 6.6, (6.7)).
-/
theorem phiIdeal_vertex_eq {c : IdealSet} (hc : c.IsStarSet)
    {jIdx : Fin (c.Phi.card + 2) → Fin (c.m + 1)} (hj_mono : StrictMono jIdx)
    (hmin : c.minSet = Finset.univ.image fun r ↦ c.vertex (jIdx r))
    (r : Fin ((phiIdeal hc).m + 1)) :
    (phiIdeal hc).vertex r = c.vertex (jIdx (r.cast (by rw [m_phiIdeal]))) := by
  have hvl : (phiIdeal hc).vertexList = List.ofFn fun s ↦ c.vertex (jIdx s) := by
    apply List.SortedLT.eq_of_mem_iff (phiIdeal hc).sortedLT_vertexList
    · rw [List.sortedLT_iff_pairwise, List.pairwise_iff_getElem]; intro a b ha hb hab
      simp only [List.getElem_ofFn]; exact (c.strictMono_vertex.comp hj_mono) hab
    · intro x; simp only [vertexList_def, List.mem_cons, List.mem_append, List.mem_map,
        List.mem_nil_iff, or_false, mem_sortedList, mem_phiIdeal, List.mem_ofFn]
      rw [show (x = FareyVertex.zero ∨ (∃ v ∈ c.Phi, (v : FareyVertex) = x) ∨
          x = FareyVertex.infty) ↔ x ∈ c.minSet by
            rw [mem_minSet]; exact or_congr_right or_comm, hmin, Finset.mem_image]
      simp
  have hr : r.1 < (List.ofFn fun s ↦ c.vertex (jIdx s)).length := by
    rw [List.length_ofFn]; exact Nat.lt_of_lt_of_eq r.2 (by rw [m_phiIdeal])
  exact Option.some.inj <| by
    rw [vertex_def, ← List.getElem?_eq_getElem, hvl, List.getElem?_eq_getElem hr, List.getElem_ofFn]
    rfl

/-- Boundary edges of $\Phi c$ match consecutive points of $c^{\min}$ (Remark 6.6). -/
theorem phiIdeal_boundaryEdges {c : IdealSet} (hc : c.IsStarSet)
    {jIdx : Fin (c.Phi.card + 2) → Fin (c.m + 1)} (hj_mono : StrictMono jIdx)
    (hmin : c.minSet = Finset.univ.image fun r ↦ c.vertex (jIdx r)) (r : Fin (c.Phi.card + 1)) :
    IsFareyEdge (c.vertex (jIdx r.castSucc)) (c.vertex (jIdx r.succ)) ∧
      ((phiIdeal hc).boundaryEdges[r.1]'(by rw [length_boundaryEdges, m_phiIdeal]; exact r.2)).1 =
        (c.vertex (jIdx r.castSucc), c.vertex (jIdx r.succ)) := by
  let r' : Fin (phiIdeal hc).m := r.cast (m_phiIdeal hc).symm
  have he := (phiIdeal hc).isFareyEdge_vertex r'
  have hL := phiIdeal_vertex_eq hc hj_mono hmin r'.castSucc
  have hR := phiIdeal_vertex_eq hc hj_mono hmin r'.succ
  rw [hL, hR] at he; refine ⟨he, ?_⟩
  simp only [boundaryEdges_def, List.getElem_map, List.getElem_finRange]; exact Prod.ext hL hR

private lemma addMul_congr_left {u₁ w₁ u₂ w₂ : FareyVertex} (h₁ : IsFareyEdge u₁ w₁)
    (h₂ : IsFareyEdge u₂ w₂) (hu : u₁ = u₂) (hw : w₁ = w₂) (s : ℕ) :
    h₁.addMulLeft s = h₂.addMulLeft s := by ext <;> simp [hu, hw]

private lemma addMul_congr_right {u₁ w₁ u₂ w₂ : FareyVertex} (h₁ : IsFareyEdge u₁ w₁)
    (h₂ : IsFareyEdge u₂ w₂) (hu : u₁ = u₂) (hw : w₁ = w₂) (t : ℕ) :
    h₁.addMulRight t = h₂.addMulRight t := by ext <;> simp [hu, hw]

private lemma affine_endpoints (g : ℕ → ℤ) {a j b : ℕ} (haj : a < j) (hjb : j < b)
    (hL : ∀ t ≤ j - a, g (a + t) = g a + (t : ℤ) * (g (a + 1) - g a))
    (hR : ∀ s ≤ b - j, g (b - s) = g b + (s : ℤ) * (g (b - 1) - g b))
    (hj : g j = g (j - 1) + g (j + 1)) :
    g (a + 1) - g a = g (j + 1) ∧ g (b - 1) - g b = g (j - 1) ∧
      g a = g (j - 1) - (((j - a : ℕ) : ℤ) - 1) * g (j + 1) ∧
      g b = g (j + 1) - (((b - j : ℕ) : ℤ) - 1) * g (j - 1) := by
  have hL1 := hL (j - a) le_rfl; have hL2 := hL (j - a - 1) (Nat.sub_le _ 1)
  have hR1 := hR (b - j) le_rfl; have hR2 := hR (b - j - 1) (Nat.sub_le _ 1)
  rw [show a + (j - a) = j by omega] at hL1
  rw [show a + (j - a - 1) = j - 1 by omega,
    show ((j - a - 1 : ℕ) : ℤ) = ((j - a : ℕ) : ℤ) - 1 by omega] at hL2
  rw [show b - (b - j) = j by omega] at hR1
  rw [show b - (b - j - 1) = j + 1 by omega,
    show ((b - j - 1 : ℕ) : ℤ) = ((b - j : ℕ) : ℤ) - 1 by omega] at hR2
  have hdx : g (a + 1) - g a = g (j + 1) := by linarith
  have hdy : g (b - 1) - g b = g (j - 1) := by linarith
  rw [hdx] at hL2; rw [hdy] at hR2; exact ⟨hdx, hdy, by linarith, by linarith⟩

private lemma interval_fin_structure {c : IdealSet} (hc : c.IsStarSet)
    {iIdx : Fin (c.Phi.card + 1) → Fin (c.m + 1)} {jIdx : Fin (c.Phi.card + 2) → Fin (c.m + 1)}
    (hj_mono : StrictMono jIdx)
    (hinter : ∀ r : Fin (c.Phi.card + 1), jIdx r.castSucc < iIdx r ∧ iIdx r < jIdx r.succ)
    (hmax : (c.maxSet.image PosRatPair.toVertex : Finset FareyVertex) =
      Finset.univ.image fun r ↦ c.vertex (iIdx r))
    (hmin : c.minSet = Finset.univ.image fun r ↦ c.vertex (jIdx r))
    (r : Fin (c.Phi.card + 1)) :
    ∃ (he : IsFareyEdge (c.vertex (jIdx r.castSucc)) (c.vertex (jIdx r.succ))),
      ((iIdx r).1 = (jIdx r.castSucc).1 + 1 ∧ ∀ s ≤ (jIdx r.succ).1 - (iIdx r).1,
          c.vertex ⟨(jIdx r.succ).1 - s, by have := (jIdx r.succ).2; omega⟩ =
            he.addMulLeft s) ∨
        ((iIdx r).1 + 1 = (jIdx r.succ).1 ∧
          ∀ t (ht : t ≤ (iIdx r).1 - (jIdx r.castSucc).1),
            c.vertex ⟨(jIdx r.castSucc).1 + t, by have := (hinter r).1; have := (iIdx r).2; omega⟩ =
              he.addMulRight t) := by
  set a := jIdx r.castSucc; set j := iIdx r; set b := jIdx r.succ
  have haj : a.1 < j.1 := (hinter r).1; have hjb : j.1 < b.1 := (hinter r).2; have hb2 := b.2
  have he := (phiIdeal_boundaryEdges hc hj_mono hmin r).1; refine ⟨he, ?_⟩
  have hstep : ∀ k, a.1 < k → k < b.1 → k ≠ j.1 →
      2 * vX c k = vX c (k - 1) + vX c (k + 1) ∧ 2 * vY c k = vY c (k - 1) + vY c (k + 1) :=
    fun k hak hkb hkj ↦ by
      have hk_lt : k < c.m + 1 := by omega
      rcases hc ⟨k, hk_lt⟩ (by dsimp; omega) (by dsimp; omega) with
          ⟨v, hv, hvi⟩ | ⟨v, hv, hvi⟩ | ⟨hx, hy⟩
      · exfalso
        rcases Finset.mem_image.mp (hmax ▸ Finset.mem_image.mpr ⟨v, hv, hvi.symm⟩) with ⟨r', -, hr'⟩
        have hkr' : (⟨k, hk_lt⟩ : Fin (c.m + 1)) = iIdx r' := c.vertex_injective hr'.symm
        rcases lt_or_gt_of_ne (fun h ↦ hkj (congrArg Fin.val (hkr'.trans (congrArg iIdx h)))) with
            hlt | hgt
        · have hlt' := (hinter r').2.trans_le
            (hj_mono.monotone (Fin.le_def.mpr hlt : r'.succ ≤ r.castSucc))
          rw [← hkr'] at hlt'; exact absurd hlt' (not_lt_of_ge (Nat.le_of_lt hak))
        · have hgt' := (hj_mono.monotone (Fin.le_def.mpr hgt : r.succ ≤ r'.castSucc)).trans_lt
            (hinter r').1
          rw [← hkr'] at hgt'; exact absurd hgt' (not_lt_of_ge (Nat.le_of_lt hkb))
      · exfalso; rcases Finset.mem_image.mp
            (hmin ▸ mem_minSet.mpr (.inr (.inr ⟨v, hv, hvi.symm⟩))) with ⟨s, -, hs⟩
        have hks : (⟨k, hk_lt⟩ : Fin (c.m + 1)) = jIdx s := c.vertex_injective hs.symm
        have h1 : r.1 < s.1 := (hj_mono.lt_iff_lt (a := r.castSucc) (b := s)).mp
          (Fin.lt_def.mpr (by rw [congrArg Fin.val hks.symm]; exact hak))
        have h2 : s.1 < r.1 + 1 := (hj_mono.lt_iff_lt (a := s) (b := r.succ)).mp
          (Fin.lt_def.mpr (by rw [congrArg Fin.val hks.symm]; exact hkb))
        omega
      · simp only [vX_eq hk_lt, vX_eq (by omega : k - 1 < c.m + 1),
          vX_eq (by omega : k + 1 < c.m + 1), vY_eq hk_lt, vY_eq (by omega : k - 1 < c.m + 1),
          vY_eq (by omega : k + 1 < c.m + 1)]
        exact ⟨by exact_mod_cast hx, by exact_mod_cast hy⟩
  have hLx := affine_prog_left (vX c) haj (fun k h1 h2 ↦ (hstep k h1 (h2.trans hjb) h2.ne).1)
  have hLy := affine_prog_left (vY c) haj (fun k h1 h2 ↦ (hstep k h1 (h2.trans hjb) h2.ne).2)
  have hRx := affine_prog_right (vX c) hjb (fun k h1 h2 ↦ (hstep k (haj.trans h1) h2 h1.ne').1)
  have hRy := affine_prog_right (vY c) hjb (fun k h1 h2 ↦ (hstep k (haj.trans h1) h2 h1.ne').2)
  rcases Finset.mem_image.mp (hmax ▸ Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩) with
    ⟨v_max, hv_max, hv_eq⟩
  have hadd := (c.mem_maxSet_iff_eq_add_adjacent (maxSet_subset c hv_max) hv_eq.symm).mp hv_max
  have hxj_eq : vX c j.1 = vX c (j.1 - 1) + vX c (j.1 + 1) := by
    rw [vX_eq j.2, vX_eq (by omega), vX_eq (by omega)]
    have h1 := hadd.2.2.1; rw [← PosRatPair.toVertex_x, hv_eq] at h1; exact_mod_cast h1
  have hyj_eq : vY c j.1 = vY c (j.1 - 1) + vY c (j.1 + 1) := by
    rw [vY_eq j.2, vY_eq (by omega), vY_eq (by omega)]
    have h2 := hadd.2.2.2; rw [← PosRatPair.toVertex_y, hv_eq] at h2; exact_mod_cast h2
  obtain ⟨hdx, hdxR, hux, hwx⟩ := affine_endpoints (vX c) haj hjb hLx hRx hxj_eq
  obtain ⟨hdy, hdyR, huy, hwy⟩ := affine_endpoints (vY c) haj hjb hLy hRy hyj_eq
  set p := j.1 - a.1; set q := b.1 - j.1
  have hp_or_q : p = 1 ∨ q = 1 := by
    have hdetL := isFareyEdge_iff.mp (c.isFareyEdge_vertex ⟨j.1 - 1, by have := j.2; omega⟩)
    rw [show (⟨j.1 - 1, by have := j.2; omega⟩ : Fin c.m).castSucc = ⟨j.1 - 1, by omega⟩ from rfl,
      show (⟨j.1 - 1, by have := j.2; omega⟩ : Fin c.m).succ = j from Fin.ext (by simp; omega),
      ← vX_eq j.2, ← vY_eq j.2, ← vX_eq (by omega), ← vY_eq (by omega), hxj_eq, hyj_eq] at hdetL
    have hdet_uw : vX c a.1 * vY c b.1 - vY c a.1 * vX c b.1 = 1 := by
      rw [vX_eq a.2, vY_eq a.2, vX_eq b.2, vY_eq b.2]; exact isFareyEdge_iff.mp he
    rw [hux, huy, hwx, hwy] at hdet_uw
    have hmul0 : ((p : ℤ) - 1) * ((q : ℤ) - 1) = 0 := by
      linear_combination (1 - ((p : ℤ) - 1) * ((q : ℤ) - 1)) * hdetL - hdet_uw
    rcases mul_eq_zero.mp hmul0 with hp | hq <;> [left; right] <;> omega
  rcases hp_or_q with hp1 | hq1
  · left; refine ⟨by omega, fun s hs ↦ ?_⟩
    have hj_prev : (⟨j.1 - 1, by omega⟩ : Fin (c.m + 1)) = a := Fin.ext (by simp; omega)
    have hx := hRx s hs; have hy := hRy s hs; rw [hdxR] at hx; rw [hdyR] at hy
    rw [vX_eq (by omega), vX_eq b.2, vX_eq (by omega), hj_prev] at hx
    rw [vY_eq (by omega), vY_eq b.2, vY_eq (by omega), hj_prev] at hy
    ext <;> apply Int.ofNat_inj.mp <;> simp only [IsFareyEdge.addMulLeft_x,
      IsFareyEdge.addMulLeft_y, Nat.cast_add, Nat.cast_mul] <;> [exact hx; exact hy]
  · right; refine ⟨by omega, fun t ht ↦ ?_⟩
    have hj_next : (⟨j.1 + 1, by omega⟩ : Fin (c.m + 1)) = b := Fin.ext (by simp; omega)
    have hx := hLx t ht; have hy := hLy t ht; rw [hdx] at hx; rw [hdy] at hy
    rw [vX_eq (by omega), vX_eq a.2, vX_eq (by omega), hj_next] at hx
    rw [vY_eq (by omega), vY_eq a.2, vY_eq (by omega), hj_next] at hy
    ext <;> apply Int.ofNat_inj.mp <;> simp only [IsFareyEdge.addMulRight_x,
      IsFareyEdge.addMulRight_y, Nat.cast_add, Nat.cast_mul] <;> [exact hx; exact hy]

private lemma posFinElem_treeLT {u : PosRatPair} (n : ℕ) :
    (n = 0 → (u.posFinElem n).TreeLT (u : FareyVertex)) ∧
      (0 < n → (u : FareyVertex).TreeLT (u.posFinElem n)) := by
  refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
  · subst hn; rw [show u.posFinElem 0 = u.upperVertex by ext <;> simp]
    exact PosRatPair.upperVertex_treeLT u
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; clear hn
    rw [← PosRatPair.toVertex_posFinAt, FareyVertex.treeLT_def, FareyVertex.coe_treeLE_coe]
    refine ⟨(PosRatPair.treeLE_def _ _).mpr ⟨k + 1, ?_⟩, (PosRatPair.toVertex_lt_toVertex.mpr
      (PosRatPair.lt_of_mem_posFin (PosRatPair.posFin_def u ▸ ⟨k, rfl⟩))).ne⟩
    induction k with
    | zero => simp [PosRatPair.mother_upperChild]
    | succ k ih =>
      rw [posFinAt_succ, Function.iterate_succ_apply, PosRatPair.mother_lowerChild]; exact ih

private lemma negFinElem_treeLT {w : PosRatPair} (n : ℕ) :
    (n = 0 → (w.negFinElem n).TreeLT (w : FareyVertex)) ∧
      (0 < n → (w : FareyVertex).TreeLT (w.negFinElem n)) := by
  refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
  · subst hn; rw [show w.negFinElem 0 = w.lowerVertex by ext <;> simp]
    exact PosRatPair.lowerVertex_treeLT w
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; clear hn
    rw [← PosRatPair.toVertex_negFinAt, FareyVertex.treeLT_def, FareyVertex.coe_treeLE_coe]
    refine ⟨(PosRatPair.treeLE_def _ _).mpr ⟨k + 1, ?_⟩, (PosRatPair.toVertex_lt_toVertex.mpr
      (PosRatPair.lt_of_mem_negFin (PosRatPair.negFin_def w ▸ ⟨k, rfl⟩))).ne'⟩
    induction k with
    | zero => simp [PosRatPair.mother_lowerChild]
    | succ k ih =>
      rw [negFinAt_succ, Function.iterate_succ_apply, PosRatPair.mother_upperChild]; exact ih

private lemma iff_of_treeLT_dichotomy {n : ℕ} {x y : FareyVertex}
    (h0 : n = 0 → x.TreeLT y) (hpos : 0 < n → y.TreeLT x) :
    (n = 0 ↔ x.TreeLT y) ∧ (0 < n ↔ y.TreeLT x) :=
  ⟨⟨h0, fun h ↦ by by_contra hn; exact FareyVertex.treeLT_asymm (hpos (Nat.pos_of_ne_zero hn)) h⟩,
    ⟨hpos, fun h ↦ by by_contra hn; exact FareyVertex.treeLT_asymm h (h0 (by omega))⟩⟩

private lemma fin_coord_solve {ax ay ux uy wx wy lx ly m q : ℕ}
    (hx : ax + m * ux = wx + q * ux) (hy : ay + m * uy = wy + q * uy)
    (hux : ux = lx + ax) (huy : uy = ly + ay) (hl : 1 ≤ lx + ly) (hw : 1 ≤ wx + wy) :
    q ≤ m ∧ wx = ax + (m - q) * ux ∧ wy = ay + (m - q) * uy := by
  have hqm : q ≤ m := by
    by_contra hlt; rw [show q = m + (q - m) by omega, add_mul] at hx hy
    have := Nat.le_mul_of_pos_left ux (by omega : 0 < q - m)
    have := Nat.le_mul_of_pos_left uy (by omega : 0 < q - m); omega
  rw [show m = q + (m - q) by omega, add_mul] at hx hy; exact ⟨hqm, by omega, by omega⟩

/-- Boundary-fin structure of $\star$-sets (Remark 6.6, (6.7)). -/
theorem starSet_fin_cases {c : IdealSet} (hc : c.IsStarSet)
    {iIdx : Fin (c.Phi.card + 1) → Fin (c.m + 1)} {jIdx : Fin (c.Phi.card + 2) → Fin (c.m + 1)}
    (hj_mono : StrictMono jIdx)
    (hinter : ∀ r : Fin (c.Phi.card + 1), jIdx r.castSucc < iIdx r ∧ iIdx r < jIdx r.succ)
    (hmax : (c.maxSet.image PosRatPair.toVertex : Finset FareyVertex) =
      Finset.univ.image fun r ↦ c.vertex (iIdx r))
    (hmin : c.minSet = Finset.univ.image fun r ↦ c.vertex (jIdx r))
    (r : Fin (c.Phi.card + 1)) :
    ∃ (he : IsFareyEdge (c.vertex (jIdx r.castSucc)) (c.vertex (jIdx r.succ))),
      ((iIdx r).1 = (jIdx r.castSucc).1 + 1 ∧
        (∀ s ≤ (jIdx r.succ).1 - (iIdx r).1,
          c.vertex ⟨(jIdx r.succ).1 - s, by have := (jIdx r.succ).2; omega⟩ = he.addMulLeft s) ∧
        (∀ u₀ ∈ c.Phi, c.vertex (jIdx r.castSucc) = (u₀ : FareyVertex) →
          ∃ m n : ℕ, n < m ∧ c.vertex (iIdx r) = u₀.posFinElem m ∧
            c.vertex (jIdx r.succ) = u₀.posFinElem n ∧
            (∀ s ≤ (jIdx r.succ).1 - (iIdx r).1,
              c.vertex ⟨(jIdx r.succ).1 - s, by have := (jIdx r.succ).2; omega⟩ =
                u₀.posFinElem (n + s)) ∧
            (n = 0 ↔ (c.vertex (jIdx r.succ)).TreeLT (c.vertex (jIdx r.castSucc))) ∧
            (0 < n ↔ (c.vertex (jIdx r.castSucc)).TreeLT (c.vertex (jIdx r.succ))))) ∨
      ((iIdx r).1 + 1 = (jIdx r.succ).1 ∧
        (∀ t (ht : t ≤ (iIdx r).1 - (jIdx r.castSucc).1),
          c.vertex ⟨(jIdx r.castSucc).1 + t,
            by have := (hinter r).1; have := (iIdx r).2; omega⟩ = he.addMulRight t) ∧
        (∀ w₀ ∈ c.Phi, c.vertex (jIdx r.succ) = (w₀ : FareyVertex) →
          ∃ m n : ℕ, n < m ∧ c.vertex (iIdx r) = w₀.negFinElem m ∧
            c.vertex (jIdx r.castSucc) = w₀.negFinElem n ∧
            (∀ t (ht : t ≤ (iIdx r).1 - (jIdx r.castSucc).1),
              c.vertex ⟨(jIdx r.castSucc).1 + t,
                by have := (hinter r).1; have := (iIdx r).2; omega⟩ = w₀.negFinElem (n + t)) ∧
            (n = 0 ↔ (c.vertex (jIdx r.castSucc)).TreeLT (c.vertex (jIdx r.succ))) ∧
            (0 < n ↔ (c.vertex (jIdx r.succ)).TreeLT (c.vertex (jIdx r.castSucc))))) := by
  have ha_lt_j := (hinter r).1; have hj_lt_b := (hinter r).2; have hb2 := (jIdx r.succ).2
  obtain ⟨he, hcases⟩ := interval_fin_structure hc hj_mono hinter hmax hmin r; refine ⟨he, ?_⟩
  rcases hcases with ⟨hj1, hs⟩ | ⟨hj1, ht⟩
  · left; refine ⟨hj1, hs, fun u₀ hu₀ hu_eq ↦ ?_⟩
    set q := (jIdx r.succ).1 - (iIdx r).1; set m := c.friezePosIndex (jIdx r.castSucc)
    have hsucc := c.vertex_succ_eq_posFinElem (i := jIdx r.castSucc) (Phi_subset c hu₀)
      hu_eq (by omega)
    rw [show (⟨(jIdx r.castSucc).1 + 1, by omega⟩ : Fin (c.m + 1)) = iIdx r from Fin.ext hj1.symm]
      at hsucc
    have hcj := hs q le_rfl
    rw [show (⟨(jIdx r.succ).1 - q, by omega⟩ : Fin (c.m + 1)) = iIdx r from
      Fin.ext (by simp [q]; omega)] at hcj
    have hx : u₀.upperVertex.x + m * u₀.x = (c.vertex (jIdx r.succ)).x + q * u₀.x := by
      simpa [hu_eq] using congrArg FareyVertex.x (hsucc.symm.trans hcj)
    have hy : u₀.upperVertex.y + m * u₀.y = (c.vertex (jIdx r.succ)).y + q * u₀.y := by
      simpa [hu_eq] using congrArg FareyVertex.y (hsucc.symm.trans hcj)
    have hmed := u₀.mediant_isFareyEdge_lower_upper
    obtain ⟨hqm, hwx, hwy⟩ := fin_coord_solve hx hy (congrArg PosRatPair.x hmed).symm
      (congrArg PosRatPair.y hmed).symm (FareyVertex.one_le_l1Norm u₀.lowerVertex)
      (FareyVertex.one_le_l1Norm (c.vertex (jIdx r.succ)))
    set n := m - q
    have hw_eq : c.vertex (jIdx r.succ) = u₀.posFinElem n := by
      ext <;> simp [PosRatPair.posFinElem_x, PosRatPair.posFinElem_y, hwx, hwy]
    obtain ⟨h1, h2⟩ := iff_of_treeLT_dichotomy (posFinElem_treeLT n).1 (posFinElem_treeLT n).2
    refine ⟨m, n, by omega, hsucc, hw_eq, fun s hs_le ↦ ?_,
      by rwa [hw_eq, hu_eq], by rwa [hw_eq, hu_eq]⟩
    rw [hs s hs_le]; ext <;> simp only [IsFareyEdge.addMulLeft_x, IsFareyEdge.addMulLeft_y,
      PosRatPair.posFinElem_x, PosRatPair.posFinElem_y, hu_eq, hw_eq, PosRatPair.toVertex_x,
      PosRatPair.toVertex_y] <;> ring
  · right; refine ⟨hj1, ht, fun w₀ hw₀ hw_eq ↦ ?_⟩
    set p := (iIdx r).1 - (jIdx r.castSucc).1; set m := c.friezeNegIndex (jIdx r.succ)
    have hpred := c.vertex_pred_eq_negFinElem (i := jIdx r.succ) (Phi_subset c hw₀) hw_eq
    rw [show (⟨(jIdx r.succ).1 - 1, by omega⟩ : Fin (c.m + 1)) = iIdx r from
      Fin.ext (by simp; omega)] at hpred
    have hcj := ht p le_rfl
    rw [show (⟨(jIdx r.castSucc).1 + p, by omega⟩ : Fin (c.m + 1)) = iIdx r from
      Fin.ext (by simp [p]; omega)] at hcj
    have hx : w₀.lowerVertex.x + m * w₀.x = (c.vertex (jIdx r.castSucc)).x + p * w₀.x := by
      simpa [hw_eq] using congrArg FareyVertex.x (hpred.symm.trans hcj)
    have hy : w₀.lowerVertex.y + m * w₀.y = (c.vertex (jIdx r.castSucc)).y + p * w₀.y := by
      simpa [hw_eq] using congrArg FareyVertex.y (hpred.symm.trans hcj)
    have hmed := w₀.mediant_isFareyEdge_lower_upper
    obtain ⟨hpm, hux, huy⟩ := fin_coord_solve hx hy
      (by rw [add_comm]; exact (congrArg PosRatPair.x hmed).symm)
      (by rw [add_comm]; exact (congrArg PosRatPair.y hmed).symm)
      (FareyVertex.one_le_l1Norm w₀.upperVertex)
      (FareyVertex.one_le_l1Norm (c.vertex (jIdx r.castSucc)))
    set n := m - p
    have hu_eq : c.vertex (jIdx r.castSucc) = w₀.negFinElem n := by
      ext <;> simp [PosRatPair.negFinElem_x, PosRatPair.negFinElem_y, hux, huy]
    obtain ⟨h1, h2⟩ := iff_of_treeLT_dichotomy (negFinElem_treeLT n).1 (negFinElem_treeLT n).2
    refine ⟨m, n, by omega, hpred, hu_eq, fun t ht_le ↦ ?_,
      by rwa [hu_eq, hw_eq], by rwa [hu_eq, hw_eq]⟩
    rw [ht t ht_le]; ext <;> simp only [IsFareyEdge.addMulRight_x, IsFareyEdge.addMulRight_y,
      PosRatPair.negFinElem_x, PosRatPair.negFinElem_y, hu_eq, hw_eq, PosRatPair.toVertex_x,
      PosRatPair.toVertex_y] <;> ring

/-- Counterexample to the parenthetical tree-order swap in Remark 6.6
(`arXiv:2105.14537v2`, `fib.tex:1575`). -/
theorem remark62_treeLT_counterexample :
    ∃ (c : IdealSet) (_ : c.IsStarSet) (u w : PosRatPair),
      u ∈ c.Phi ∧ w ∈ c.Phi ∧ (∀ z ∈ c.Phi, ¬ (u < z ∧ z < w)) ∧
        (w : FareyVertex) = u.posFinElem 1 ∧
        (∃ vmax ∈ c.maxSet, (vmax : FareyVertex) = u.posFinElem 4 ∧ u < vmax ∧ vmax < w ∧
          ∀ z ∈ c, ¬ (u < z ∧ z < vmax)) ∧
        (u : FareyVertex).TreeLT (w : FareyVertex) ∧
        ¬ (w : FareyVertex).TreeLT (u : FareyVertex) := by
  let b := intIdeal 1; let ν : Fin b.m → ℤ := ![0, -2, 0] ∘ Fin.cast (m_intIdeal 1)
  let c := b.compVec ν; let u : PosRatPair := .one
  let w : PosRatPair := ⟨1, 2, Nat.one_pos, by decide, by decide⟩
  let vmax : PosRatPair := ⟨4, 5, by decide, by decide, by decide⟩
  let r : Fin b.m := ⟨1, by rw [m_intIdeal]; decide⟩
  have hvl : b.vertexList = [FareyVertex.zero, (u : FareyVertex), (w : FareyVertex),
      FareyVertex.infty] := by
    rw [vertexList_intIdeal_nonneg (by omega)]
    simp only [Int.natAbs_one, Nat.reduceAdd, List.range_succ, List.range_zero, List.nil_append,
      List.map_cons, List.map_nil, List.cons_append]
    refine congrArg (FareyVertex.zero :: ·) (congrArg₂ List.cons
      (congrArg PosRatPair.toVertex (by ext <;> simp [u])) (congrArg₂ List.cons
      (congrArg PosRatPair.toVertex (by ext <;> simp [w])) rfl))
  have hru : b.vertex r.castSucc = (u : FareyVertex) := Option.some.inj <| by
    rw [vertex_def, ← List.getElem?_eq_getElem (by rw [hvl]; decide), hvl]; rfl
  have hrw : b.vertex r.succ = (w : FareyVertex) := Option.some.inj <| by
    rw [vertex_def, ← List.getElem?_eq_getElem (by rw [hvl]; decide), hvl]; rfl
  have hact : ∀ z : PosRatPair, z.act (b.edgeMat r) ∈ c ↔ z ∈ intIdeal (ν r) := fun z ↦ by
    have hb := between_edge_of_mem_act b r z
    rw [show c = b.comp fun j ↦ intIdeal (ν j) from rfl,
      mem_comp_between_edge_iff b (fun j ↦ intIdeal (ν j)) r hb.1 hb.2]
    exact ⟨fun ⟨z', hz', hz'eq⟩ ↦ (PosRatPair.strictMono_act (b.edgeMat r)).injective hz'eq ▸ hz',
      fun hz ↦ ⟨z, hz, rfl⟩⟩
  let qmax : PosRatPair := ⟨3, 1, by decide, Nat.one_pos, by decide⟩
  have hqmax : qmax ∈ (intIdeal (ν r)).maxSet := by
    rw [show ν r = -2 by simp [ν, r], maxSet_intIdeal_nonpos (by omega), Finset.mem_singleton]
    ext <;> simp [qmax]
  have hvmax : qmax.act (b.edgeMat r) = vmax := by
    ext <;> apply Int.ofNat_inj.mp <;>
      simp [edgeMat_00, edgeMat_01, edgeMat_10, edgeMat_11, qmax, vmax, hru, hrw, u, w]
  have huw : (u : FareyVertex).TreeLT (w : FareyVertex) := by
    rw [FareyVertex.treeLT_def, FareyVertex.coe_treeLE_coe, PosRatPair.treeLE_def]
    refine ⟨⟨1, ?_⟩, PosRatPair.toVertex_inj.not.mpr (mt (congrArg PosRatPair.y) (by simp [u, w]))⟩
    rw [show w = PosRatPair.one.upperChild by ext <;> simp [w], Function.iterate_one]
    exact PosRatPair.mother_upperChild _
  have hbw : ∀ {z : PosRatPair}, z ∈ c.Phi ↔ z.x = 1 ∧ z.y ≤ 2 := fun {z} ↦ by
    rw [show c.Phi = b.carrier from Phi_compVec b ν, mem_carrier, mem_intIdeal_nonneg (by omega)]
    rfl
  refine ⟨c, isStarSet_compVec b ν, u, w, hbw.mpr (by simp [u]), hbw.mpr (by simp [w]),
    fun z hz ⟨h1, h2⟩ ↦ ?_, by ext <;> simp [u, w], ⟨vmax, ?_, by ext <;> simp [vmax, u],
      PosRatPair.lt_iff.mpr (by simp [u, vmax]), PosRatPair.lt_iff.mpr (by simp [w, vmax]), ?_⟩,
    huw, FareyVertex.treeLT_asymm huw⟩
  · rw [PosRatPair.lt_iff] at h1 h2; rcases hbw.mp hz with ⟨hx, hy⟩; simp [u, w, hx] at h1 h2; omega
  · rw [mem_maxSet] at hqmax; rw [← hvmax, mem_maxSet]
    refine ⟨(hact qmax).mpr hqmax.1, ?_, ?_⟩
    · rw [← PosRatPair.upperChild_act, hact]; exact hqmax.2.1
    · rw [← PosRatPair.lowerChild_act, hact]; exact hqmax.2.2
  · intro z hz ⟨hz1, hz2⟩
    have hvw : vmax < w := PosRatPair.lt_iff.mpr (by simp [w, vmax])
    have hm := (mem_compVec_between_edge_iff b ν r (hru ▸ PosRatPair.toVertex_lt_toVertex.mpr hz1)
      (hrw ▸ PosRatPair.toVertex_lt_toVertex.mpr (hz2.trans hvw))).2.1 (by simp [ν, r])
    obtain ⟨k, _, hk3, hk⟩ := hm.mp hz; rw [show ν r = -2 by simp [ν, r]] at hk3
    have hkx := congrArg FareyVertex.x hk; have hky := congrArg FareyVertex.y hk
    simp [hru, hrw, u, w] at hkx hky; rw [PosRatPair.lt_iff] at hz2; simp [vmax, hkx, hky] at hz2
    omega

/-- Boundary fin parameter vector $\lambda_c \in \mathbb{Z}\partial(\Phi c)$ ((6.8)). -/
@[expose] noncomputable def lambda {c : IdealSet} (hc : c.IsStarSet) : Fin (phiIdeal hc).m → ℤ :=
  if hcn : c.carrier.Nonempty then
    let h := intertwining_maxSet_minSet hcn; let iIdx := h.choose; let jIdx := h.choose_spec.choose
    fun r' ↦
      let r : Fin (c.Phi.card + 1) := r'.cast (m_phiIdeal hc)
      2 * ((iIdx r).1 : ℤ) - ((jIdx r.castSucc).1 : ℤ) - ((jIdx r.succ).1 : ℤ)
  else fun _ ↦ 0

private lemma partition_interval_of_strictMono {L M : ℕ} {f : Fin (L + 2) → Fin (M + 1)}
    (hf0 : f 0 = 0) (hfL : f (Fin.last (L + 1)) = Fin.last M) (k : Fin (M + 1)) :
    (∃ r : Fin (L + 2), k = f r) ∨ ∃ r : Fin (L + 1), f r.castSucc < k ∧ k < f r.succ := by
  let S : Finset (Fin (L + 2)) := Finset.univ.filter fun r ↦ f r ≤ k
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hf0]; simp⟩⟩
  set r₀ := S.max' hS; have hr₀ : f r₀ ≤ k := (Finset.mem_filter.mp (S.max'_mem hS)).2
  rcases eq_or_lt_of_le hr₀ with heq | hlt; · exact .inl ⟨r₀, heq.symm⟩
  have hr₀_lt : r₀.1 < L + 1 := by_contra fun hge ↦ by
    have hlast : r₀ = Fin.last (L + 1) := Fin.ext (by simp [Fin.val_last]; omega)
    rw [hlast, hfL] at hlt; exact hlt.not_ge (Fin.is_le k)
  refine .inr ⟨⟨r₀.1, hr₀_lt⟩, hlt, by_contra fun hle ↦ ?_⟩
  have := Finset.le_max' S _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩)
  change r₀.1 + 1 ≤ r₀.1 at this; omega

private lemma sum_fin_succ_sub_castSucc :
    ∀ {L : ℕ} (g : Fin (L + 2) → ℤ),
      (∑ r : Fin (L + 1), (g r.succ - g r.castSucc)) = g (Fin.last (L + 1)) - g 0
  | 0, g => by simp
  | L + 1, g => by
    rw [Fin.sum_univ_castSucc]
    have hrec := sum_fin_succ_sub_castSucc (fun r : Fin (L + 2) ↦ g r.castSucc)
    simp only [← Fin.succ_castSucc] at hrec; rw [hrec, Fin.castSucc_zero, Fin.succ_last]; ring

private lemma eq_compVec_lambda_aux {c : IdealSet} (hc : c.IsStarSet)
    {iIdx : Fin (c.Phi.card + 1) → Fin (c.m + 1)} {jIdx : Fin (c.Phi.card + 2) → Fin (c.m + 1)}
    (hj_mono : StrictMono jIdx) (hj0 : jIdx 0 = 0)
    (hjL : jIdx (Fin.last (c.Phi.card + 1)) = Fin.last c.m)
    (hinter : ∀ r : Fin (c.Phi.card + 1), jIdx r.castSucc < iIdx r ∧ iIdx r < jIdx r.succ)
    (hmax : (c.maxSet.image PosRatPair.toVertex : Finset FareyVertex) =
      Finset.univ.image fun r ↦ c.vertex (iIdx r))
    (hmin : c.minSet = Finset.univ.image fun r ↦ c.vertex (jIdx r)) :
    c = (phiIdeal hc).compVec fun r' ↦
      let r := r'.cast (m_phiIdeal hc)
      2 * ((iIdx r).1 : ℤ) - ((jIdx r.castSucc).1 : ℤ) - ((jIdx r.succ).1 : ℤ) := by
  let ν : Fin (phiIdeal hc).m → ℤ := fun r' ↦
    2 * ((iIdx (r'.cast (m_phiIdeal hc))).1 : ℤ) -
      ((jIdx (r'.cast (m_phiIdeal hc)).castSucc).1 : ℤ) -
      ((jIdx (r'.cast (m_phiIdeal hc)).succ).1 : ℤ)
  have hedge := fun r ↦ interval_fin_structure hc hj_mono hinter hmax hmin r
  have hterm : ∀ r : Fin (c.Phi.card + 1),
      (2 : ℤ) + ((2 * ((iIdx r).1 : ℤ) - ((jIdx r.castSucc).1 : ℤ) -
          ((jIdx r.succ).1 : ℤ)).natAbs : ℤ) =
        ((jIdx r.succ).1 : ℤ) - ((jIdx r.castSucc).1 : ℤ) := fun r ↦ by
    have := (hinter r).1; have := (hinter r).2
    rcases (hedge r).2 with ⟨hj1, _⟩ | ⟨hj1, _⟩ <;> omega
  have hcard_eq : ((phiIdeal hc).compVec ν).card = c.card := by
    have hm_sum : ((phiIdeal hc).compVec ν).m = c.m := by
      have hZ : ((2 * (phiIdeal hc).m + vecL1Norm ν : ℕ) : ℤ) = (c.m : ℤ) := by
        have hsum_two : (2 : ℤ) * ((phiIdeal hc).m : ℤ) = ∑ _ : Fin (phiIdeal hc).m, (2 : ℤ) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]
        rw [vecL1Norm_def, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum,
          hsum_two, ← Finset.sum_add_distrib]
        simp_rw [show ∀ r' : Fin (phiIdeal hc).m, (2 : ℤ) + ((ν r').natAbs : ℤ) =
            ((jIdx (finCongr (m_phiIdeal hc) r').succ).1 : ℤ) -
              ((jIdx (finCongr (m_phiIdeal hc) r').castSucc).1 : ℤ) from
          fun r' ↦ hterm (r'.cast (m_phiIdeal hc))]
        rw [Equiv.sum_comp (finCongr (m_phiIdeal hc))
            (fun r : Fin (c.Phi.card + 1) ↦ ((jIdx r.succ).1 : ℤ) - ((jIdx r.castSucc).1 : ℤ)),
          sum_fin_succ_sub_castSucc (fun s ↦ ((jIdx s).1 : ℤ)), hj0, hjL,
          Fin.val_zero, Fin.val_last]; simp
      rw [m_compVec]; exact_mod_cast hZ
    rw [m_def, ← card_def, m_def, ← card_def] at hm_sum; omega
  refine IdealSet.ext (Finset.eq_of_subset_of_card_le (fun v hv ↦ ?_) hcard_eq.le)
  change v ∈ c at hv; change v ∈ (phiIdeal hc).compVec ν
  obtain ⟨k, hk⟩ := c.mem_range_vertex_iff.mpr (.inr (.inr ⟨v, hv, rfl⟩))
  rcases partition_interval_of_strictMono hj0 hjL k with ⟨r, rfl⟩ | ⟨r, h1, h2⟩
  · have hm : (v : FareyVertex) ∈ c.minSet := hmin ▸ Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hk⟩
    rw [mem_minSet] at hm; rcases hm with h0 | hi | ⟨w, hw, hweq⟩
    · exact absurd h0 (PosRatPair.toVertex_ne_zero v)
    · exact absurd hi (PosRatPair.toVertex_ne_infty v)
    · rw [PosRatPair.toVertex_inj.mp hweq] at hw; exact compVec_def _ _ ▸ mem_comp_iff.mpr (.inl hw)
  · let r' : Fin (phiIdeal hc).m := r.cast (m_phiIdeal hc).symm
    have hL := phiIdeal_vertex_eq hc hj_mono hmin r'.castSucc
    have hR := phiIdeal_vertex_eq hc hj_mono hmin r'.succ
    have hbt := mem_compVec_between_edge_iff (phiIdeal hc) ν r'
      (hL ▸ hk ▸ c.strictMono_vertex h1) (hR ▸ hk ▸ c.strictMono_vertex h2)
    obtain ⟨he, hcases⟩ := hedge r
    have ha_lt : (jIdx r.castSucc).1 < k.1 := h1; have hk_lt : k.1 < (jIdx r.succ).1 := h2
    rcases hcases with ⟨hj1, hs⟩ | ⟨hj1, ht⟩
    · rw [hbt.2.1 (by dsimp [ν, r']; omega)]
      refine ⟨(jIdx r.succ).1 - k.1, by omega, by dsimp [ν, r']; omega, ?_⟩
      rw [← hk]; exact (congrArg c.vertex (Fin.ext (by dsimp; omega))).trans
        ((hs ((jIdx r.succ).1 - k.1) (by omega)).trans
          (addMul_congr_left he ((phiIdeal hc).isFareyEdge_vertex r') hL.symm hR.symm _))
    · rw [hbt.1 (by dsimp [ν, r']; omega)]
      refine ⟨k.1 - (jIdx r.castSucc).1, by omega, by dsimp [ν, r']; omega, ?_⟩
      rw [← hk]; exact (congrArg c.vertex (Fin.ext (by dsimp; omega))).trans
        ((ht (k.1 - (jIdx r.castSucc).1) (by omega)).trans
          (addMul_congr_right he ((phiIdeal hc).isFareyEdge_vertex r') hL.symm hR.symm _))

/-- Unique factorization $c = \Phi c \circ \lambda_c$ for nonempty $\star$-sets ((6.8)).
-/
theorem eq_compVec_lambda {c : IdealSet} (hc : c.IsStarSet) (hcn : c.carrier.Nonempty) :
    c = (phiIdeal hc).compVec (lambda hc) := by
  simp only [lambda, hcn, ↓reduceDIte]
  obtain ⟨_, hj_mono, hj0, hjL, hinter, hmax, hmin⟩ :=
    (intertwining_maxSet_minSet hcn).choose_spec.choose_spec
  exact eq_compVec_lambda_aux hc hj_mono hj0 hjL hinter hmax hmin

private lemma sigma_compVec_ext {b₁ b₂ : IdealSet} {ν₁ : Fin b₁.m → ℤ} {ν₂ : Fin b₂.m → ℤ}
    (hb : b₁ = b₂) (hν : ∀ i : Fin b₁.m, ν₁ i = ν₂ (i.cast (congrArg IdealSet.m hb))) :
    (⟨b₁, ν₁⟩ : Σ b : IdealSet, Fin b.m → ℤ) = ⟨b₂, ν₂⟩ := by
  subst hb; congr 1; funext i; exact hν i

/-- Uniqueness of the factorization vector ((6.8)--(6.10)). -/
theorem eq_lambda_of_eq_compVec {c b : IdealSet} (hc : c.IsStarSet) {ν : Fin b.m → ℤ}
    (h : c = b.compVec ν) :
    ∃ hb : b = phiIdeal hc,
      ∀ i : Fin b.m, ν i = lambda hc (i.cast (congrArg IdealSet.m hb)) := by
  have hb : b = phiIdeal hc := by ext v; change v ∈ b ↔ v ∈ c.Phi; rw [h, Phi_compVec]; rfl
  refine ⟨hb, fun i ↦ ?_⟩
  have heq_comp : (phiIdeal hc).compVec (fun j ↦ ν (j.cast (congrArg IdealSet.m hb.symm))) =
      (phiIdeal hc).compVec (lambda hc) := by
    have heq_b : b.compVec ν =
        (phiIdeal hc).compVec (fun j ↦ ν (j.cast (congrArg IdealSet.m hb.symm))) := by subst hb; rfl
    rw [← heq_b, ← h]; exact eq_compVec_lambda hc (h ▸ compVec_nonempty b ν)
  have hfun := congrFun (compVec_injective (phiIdeal hc) heq_comp) (i.cast (congrArg IdealSet.m hb))
  rwa [fin_cast_cast_eq] at hfun

/-- Uniqueness on composed ideals ((6.10)): $\lambda_{b \circ \nu} = \nu$. -/
theorem lambda_compVec (b : IdealSet) (ν : Fin b.m → ℤ) (i : Fin b.m) :
    lambda (isStarSet_compVec b ν) (i.cast (congrArg IdealSet.m (phiIdeal_compVec b ν).symm)) =
      ν i := by
  obtain ⟨_, hν⟩ := eq_lambda_of_eq_compVec (isStarSet_compVec b ν) rfl; exact (hν i).symm

/-- The $\star$-set fibration bijection ((6.10)):
$\{c \in \mathcal{C}^\star \mid c \ne \emptyset\} \simeq \Sigma_{b \in \mathcal{C}}
\mathbb{Z}\partial b$. -/
@[expose] noncomputable def nonemptyStarSetEquivSigma :
    {c : IdealSet // c.IsStarSet ∧ c.carrier.Nonempty} ≃ Σ b : IdealSet, Fin b.m → ℤ where
  toFun c := ⟨phiIdeal c.2.1, lambda c.2.1⟩
  invFun p := ⟨p.1.compVec p.2, isStarSet_compVec p.1 p.2, compVec_nonempty p.1 p.2⟩
  left_inv c := Subtype.ext (eq_compVec_lambda c.2.1 c.2.2).symm
  right_inv p := by
    rcases p with ⟨b, ν⟩
    refine sigma_compVec_ext (phiIdeal_compVec b ν) fun i ↦ ?_
    have h := lambda_compVec b ν (i.cast (congrArg IdealSet.m (phiIdeal_compVec b ν)))
    rwa [fin_cast_cast_eq] at h

/-! ### Part 5: Iterated Pullbacks $\Phi^{-n}(\mathcal{C}^\star)$ and Coronas $\mathcal{K}$ -/

/-- Iterated pullback membership $c \in \Phi^{-n}(\mathcal{C}^\star)$ (Definition 6.11). -/
@[expose] def IsIterStarSet : ℕ → IdealSet → Prop
  | 0, c => c.IsStarSet
  | n + 1, c => ∃ hc : c.IsStarSet, IsIterStarSet n (phiIdeal hc)

@[simp] theorem isIterStarSet_zero (c : IdealSet) : c.IsIterStarSet 0 ↔ c.IsStarSet := Iff.rfl
theorem isIterStarSet_succ_iff (n : ℕ) (c : IdealSet) :
    c.IsIterStarSet (n + 1) ↔ ∃ hc : c.IsStarSet, (phiIdeal hc).IsIterStarSet n := Iff.rfl

theorem isIterStarSet_antitone {m n : ℕ} (hmn : m ≤ n) {c : IdealSet}
    (hc : c.IsIterStarSet n) : c.IsIterStarSet m := by
  induction m generalizing n c with
  | zero => cases n with | zero => exact hc | succ _ => exact hc.1
  | succ m ih =>
    cases n with | zero => omega | succ n => exact ⟨hc.1, ih (Nat.le_of_succ_le_succ hmn) hc.2⟩

@[simp] theorem isIterStarSet_empty (n : ℕ) : empty.IsIterStarSet n := by
  induction n with | zero => exact isStarSet_empty | succ _ ih => exact ⟨isStarSet_empty, by simpa⟩

@[simp] theorem isIterStarSet_intIdeal (n : ℕ) (m : ℤ) : (intIdeal m).IsIterStarSet n := by
  cases n with
  | zero => exact isStarSet_intIdeal m
  | succ n =>
    refine ⟨isStarSet_intIdeal m, ?_⟩
    rw [show phiIdeal (isStarSet_intIdeal m) = empty by ext v; simp]; exact isIterStarSet_empty n

@[simp] theorem isIterStarSet_compVec_iff (n : ℕ) (c : IdealSet) (ν : Fin c.m → ℤ) :
    (c.compVec ν).IsIterStarSet (n + 1) ↔ c.IsIterStarSet n :=
  ⟨fun ⟨_, h⟩ ↦ phiIdeal_compVec c ν ▸ h,
    fun h ↦ ⟨isStarSet_compVec c ν, by rwa [phiIdeal_compVec]⟩⟩

/-- Corona predicate $c \in \mathcal{K} := \bigcap_{n \ge 0} \Phi^{-n}(\mathcal{C}^\star)$
(Definition 6.11). -/
@[expose] def IsCorona (c : IdealSet) : Prop := ∀ n : ℕ, c.IsIterStarSet n

/-- The collection $\mathcal{K}$ of coronas (Definition 6.11). -/
abbrev Corona : Type := {c : IdealSet // c.IsCorona}

/-- Degree-$m$ coronas $\mathcal{K}_m = \{c \in \mathcal{K} \mid \#c = m - 1\}$
(Definition 6.11). -/
abbrev CoronaDeg (m : ℕ) : Type := {c : Corona // c.1.m = m}

theorem isCorona_isStarSet {c : IdealSet} (hc : c.IsCorona) : c.IsStarSet := hc 0

theorem isCorona_iff_phiIdeal (c : IdealSet) :
    c.IsCorona ↔ ∃ hc : c.IsStarSet, (phiIdeal hc).IsCorona :=
  ⟨fun hc ↦ ⟨hc 0, fun n ↦ (hc (n + 1)).2⟩,
    fun ⟨hc, h⟩ n ↦ match n with | 0 => hc | n + 1 => ⟨hc, h n⟩⟩

@[simp] theorem isCorona_empty : empty.IsCorona := isIterStarSet_empty
@[simp] theorem isCorona_intIdeal (m : ℤ) : (intIdeal m).IsCorona :=
  fun n ↦ isIterStarSet_intIdeal n m
@[simp] theorem isCorona_root : root.IsCorona := by rw [← intIdeal_zero]; exact isCorona_intIdeal 0

@[simp] theorem isCorona_compVec_iff (c : IdealSet) (ν : Fin c.m → ℤ) :
    (c.compVec ν).IsCorona ↔ c.IsCorona := by
  rw [isCorona_iff_phiIdeal]
  exact ⟨fun ⟨_, h⟩ ↦ phiIdeal_compVec c ν ▸ h,
    fun h ↦ ⟨isStarSet_compVec c ν, by rwa [phiIdeal_compVec]⟩⟩

/-- Local-minima map $\Phi : \mathcal{K} \to \mathcal{K}$ on coronas ((6.12)). -/
@[expose] noncomputable def phiCorona (c : Corona) : Corona :=
  ⟨phiIdeal (isCorona_isStarSet c.2), (isCorona_iff_phiIdeal c.1).mp c.2 |>.2⟩

@[simp] theorem phiCorona_empty : phiCorona ⟨empty, isCorona_empty⟩ = ⟨empty, isCorona_empty⟩ :=
  Subtype.ext phiIdeal_empty

/-- Composition $c \circ \nu \in \mathcal{K}$ of a corona with an integral boundary vector
((6.12)--(6.13)). -/
@[expose] noncomputable def compVecCorona (c : Corona) (ν : Fin c.1.m → ℤ) : Corona :=
  ⟨c.1.compVec ν, (isCorona_compVec_iff c.1 ν).mpr c.2⟩

@[simp] theorem phiCorona_compVec (c : Corona) (ν : Fin c.1.m → ℤ) :
    phiCorona (compVecCorona c ν) = c := Subtype.ext (phiIdeal_compVec c.1 ν)

/-- Unique factorization $c = \Phi(c) \circ \lambda_c$ for nonempty coronas ((6.13)). -/
theorem eq_compVecCorona_lambda {c : Corona} (hcn : c.1.carrier.Nonempty) :
    c = compVecCorona (phiCorona c) (lambda (isCorona_isStarSet c.2)) :=
  Subtype.ext (eq_compVec_lambda (isCorona_isStarSet c.2) hcn)

/-- Degree relation $2 \cdot (\Phi c).m + |\lambda_c| = c.m$ ((6.13)). -/
theorem two_mul_m_phiCorona_add_vecL1Norm {c : Corona} (hcn : c.1.carrier.Nonempty) :
    2 * (phiCorona c).1.m + vecL1Norm (lambda (isCorona_isStarSet c.2)) = c.1.m := by
  have h := congrArg IdealSet.m (eq_compVec_lambda (isCorona_isStarSet c.2) hcn)
  rw [m_compVec] at h; exact h.symm

private lemma sigma_corona_ext {b₁ b₂ : Corona} {ν₁ : Fin b₁.1.m → ℤ} {ν₂ : Fin b₂.1.m → ℤ}
    (hb : b₁ = b₂)
    (hν : ∀ i : Fin b₁.1.m, ν₁ i = ν₂ (i.cast (congrArg (fun x : Corona ↦ x.1.m) hb))) :
    (⟨b₁, ν₁⟩ : Σ b : Corona, Fin b.1.m → ℤ) = ⟨b₂, ν₂⟩ := by
  subst hb; congr 1; funext i; exact hν i

/-- The corona fibration bijection ((6.12)--(6.13)):
$\{c \in \mathcal{K} \mid c \ne \emptyset\} \simeq \Sigma_{b \in \mathcal{K}} \mathbb{Z}\partial b$.
-/
@[expose] noncomputable def nonemptyCoronaEquivSigma :
    {c : Corona // c.1.carrier.Nonempty} ≃ Σ b : Corona, Fin b.1.m → ℤ where
  toFun c := ⟨phiCorona c.1, lambda (isCorona_isStarSet c.1.2)⟩
  invFun p := ⟨compVecCorona p.1 p.2, compVec_nonempty p.1.1 p.2⟩
  left_inv c := Subtype.ext (eq_compVecCorona_lambda c.2).symm
  right_inv p := by
    rcases p with ⟨b, ν⟩
    refine sigma_corona_ext (phiCorona_compVec b ν) fun i ↦ ?_; dsimp only at i ⊢
    have h := lambda_compVec b.1 ν
      (i.cast (congrArg (fun x : Corona ↦ x.1.m) (phiCorona_compVec b ν)))
    change lambda (isStarSet_compVec b.1 ν) i = _ at ⊢
    exact (congrArg (lambda (isStarSet_compVec b.1 ν)) (Fin.ext rfl :
      i = (i.cast (congrArg (fun x : Corona ↦ x.1.m) (phiCorona_compVec b ν))).cast
        (congrArg IdealSet.m (phiIdeal_compVec b.1 ν).symm))).trans h

/-- Computable extraction of $\Phi c$ via boundary tree comparisons. -/
@[expose] def phiFinset (c : IdealSet) : Finset PosRatPair :=
  ((List.finRange (c.m + 1)).filterMap fun i ↦
    if hi0 : 0 < i.1 then if him : i.1 < c.m then
      if hxy : 0 < (c.vertex i).x ∧ 0 < (c.vertex i).y then
        if (c.vertex i).TreeLT (c.vertex ⟨i.1 + 1, by omega⟩) ∧
            (c.vertex i).TreeLT (c.vertex ⟨i.1 - 1, by have := i.2; omega⟩) then
          some ⟨(c.vertex i).x, (c.vertex i).y, hxy.1, hxy.2, (c.vertex i).coprime⟩
        else none else none else none else none).toFinset

lemma phiFinset_eq_Phi (c : IdealSet) : phiFinset c = c.Phi := by
  ext v; simp only [phiFinset, List.mem_toFinset, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, hi_some⟩; split_ifs at hi_some with hi0 him hxy hlt; cases hi_some
    obtain ⟨w, hw, hweq⟩ := vertex_posRat_of_interior hi0 him
    have hvw : w = ⟨(c.vertex i).x, (c.vertex i).y, hxy.1, hxy.2, (c.vertex i).coprime⟩ :=
      PosRatPair.toVertex_injective (by ext <;> simp [hweq])
    exact hvw ▸ (c.mem_Phi_iff_adjacent_treeLT hw hweq.symm).mpr ⟨⟨him, hlt.1⟩, ⟨hi0, hlt.2⟩⟩
  · intro hvphi; have hv := Phi_subset c hvphi
    obtain ⟨i, hi⟩ := c.mem_range_vertex_iff.mpr (.inr (.inr ⟨v, hv, rfl⟩))
    obtain ⟨⟨him, h1⟩, ⟨hi0, h2⟩⟩ := (c.mem_Phi_iff_adjacent_treeLT hv hi).mp hvphi
    have hxy : 0 < (c.vertex i).x ∧ 0 < (c.vertex i).y := by rw [hi]; exact ⟨v.x_pos, v.y_pos⟩
    refine ⟨i, ?_⟩
    simp only [hi0, ↓reduceDIte, him, hxy, h1, h2, and_self, ↓reduceIte, Option.some.injEq]
    exact PosRatPair.toVertex_injective (by ext <;> simp [hi])

/-- Bounded-fuel boolean decision procedure for `IdealSet.IsCorona`. -/
@[expose] def isCoronaBoolAux : ℕ → IdealSet → Bool
  | 0, _ => false
  | fuel + 1, c =>
    if h : c.IsStarSet then
      if c.carrier.card == 0 then true
      else isCoronaBoolAux fuel ⟨phiFinset c, by rw [phiFinset_eq_Phi]; exact h.closed_Phi⟩
    else false

lemma isCoronaBoolAux_eq_true_iff :
    ∀ fuel (c : IdealSet), c.card < fuel → (isCoronaBoolAux fuel c = true ↔ c.IsCorona)
  | 0, _, h => by omega
  | fuel + 1, c, hfuel => by
    rw [isCoronaBoolAux]; by_cases hc : c.IsStarSet
    · simp only [hc, ↓reduceDIte]; by_cases h0 : c.carrier.card = 0
      · have hce : c = empty := IdealSet.ext (Finset.card_eq_zero.mp h0); subst hce; simp
      · have hcn : c.carrier.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
        simp only [h0, beq_iff_eq, ↓reduceIte]
        let phi : IdealSet := ⟨phiFinset c, by rw [phiFinset_eq_Phi]; exact hc.closed_Phi⟩
        have hphi_eq : phi = phiIdeal hc := IdealSet.ext (phiFinset_eq_Phi c)
        have hcard_lt : phi.card < c.card := by
          rw [hphi_eq, card_def, card_def]; change c.Phi.card < c.carrier.card
          have h1 := c.card_maxSet_eq_card_Phi_add_one hcn
          have h2 : c.maxSet.card + c.Phi.card ≤ c.carrier.card := by
            rw [← Finset.card_union_of_disjoint c.disjoint_maxSet_Phi]
            exact Finset.card_le_card (Finset.union_subset c.maxSet_subset c.Phi_subset)
          omega
        rw [isCoronaBoolAux_eq_true_iff fuel phi (by omega), hphi_eq]
        exact ⟨fun h ↦ (isCorona_iff_phiIdeal c).mpr ⟨hc, h⟩,
          fun h ↦ ((isCorona_iff_phiIdeal c).mp h).2⟩
    · simp only [hc, ↓reduceDIte, Bool.false_eq_true, false_iff]
      exact fun hcor ↦ hc (isCorona_isStarSet hcor)

/-- Computable decidability of `IdealSet.IsCorona`. -/
instance instDecidablePredIsCorona : DecidablePred IdealSet.IsCorona := fun c ↦
  decidable_of_iff (isCoronaBoolAux (c.card + 1) c = true)
    (isCoronaBoolAux_eq_true_iff (c.card + 1) c (Nat.lt_succ_self _))

end IdealSet

end Papers.arxiv_2105_14537

end
