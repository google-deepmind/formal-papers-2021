module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Klobusicky, "Markov models of
   coarsening in two-dimensional foams with edge rupture", arXiv:2101.00966 (v2),
   https://arxiv.org/abs/2101.00966, DOI: https://doi.org/10.1007/s00332-021-09696-3. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_00966.CombinatorialFoam

import all Papers.arxiv_2101_00966.CombinatorialFoam
import all Papers.arxiv_2101_00966.SimpleFoam

/-!
# Concrete 3-Cube Foam Non-Vacuity Witness (`arXiv:2101.00966v2`)

Constructs the concrete 8-vertex, 12-edge, 6-face cubic foam `Q_3` in `[0, 1]^2` as `SimpleFoam`
and `CombinatorialFoam` witnesses, and establishes face-size and edge-rupturability witnesses.

## Source correspondence

- `manuscript.tex:390-492` (Section 2.1, Definitions 1–3): `cubeSimpleFoam`, `cubeCombFoam`.
- `manuscript.tex:542-615` (Section 2.2, Definitions 4–6): `cube_interior_edge_rupturable`,
  `cube_boundary_edge_rupturable`, `cube_wall_edge_not_rupturable`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_00966

open Complex Function Set SimpleGraph TauCeti
open scoped unitInterval

/-! ### 1. Concrete Cube Graph `Q_3` -/

section CubeGraph

/-- Vertex set `{0, ..., 7}` of the 3-cube foam witness. -/
def cubeVerts : Finset ℕ := Finset.range 8

/-- Membership characterization for `cubeVerts`. -/
@[simp] theorem mem_cubeVerts_iff (n : ℕ) : n ∈ cubeVerts ↔ n < 8 := Finset.mem_range

private def cubeVertEquiv : cubeVerts ≃ Fin 8 where
  toFun v := ⟨v.1, (mem_cubeVerts_iff v.1).mp v.2⟩
  invFun i := ⟨i.1, (mem_cubeVerts_iff i.1).mpr i.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Fin.ext rfl
private abbrev cv (i : Fin 8) : cubeVerts := ⟨i.1, (mem_cubeVerts_iff i.1).mpr i.2⟩
private def cubeAdjFin (a b : Fin 8) : Bool :=
  match a.1, b.1 with
  | 0, 1 | 0, 3 | 0, 4 | 1, 0 | 1, 2 | 1, 5 | 2, 1 | 2, 3 | 2, 6 | 3, 0 | 3, 2 | 3, 7
  | 4, 0 | 4, 5 | 4, 7 | 5, 1 | 5, 4 | 5, 6 | 6, 2 | 6, 5 | 6, 7 | 7, 3 | 7, 4 | 7, 6 => true
  | _, _ => false

/-- 3-cube graph `Q_3` on `cubeVerts` (`0-1-2-3-0`, `4-5-6-7-4`, spokes `0-4..3-7`). -/
def cubeGraph : SimpleGraph cubeVerts where
  Adj u v := cubeAdjFin (cubeVertEquiv u) (cubeVertEquiv v) = true
  symm := ⟨fun a b h ↦ ((by decide : ∀ x y : Fin 8, cubeAdjFin x y = cubeAdjFin y x)
    (cubeVertEquiv a) (cubeVertEquiv b)).symm.trans h⟩
  loopless := ⟨fun u h ↦ Bool.false_ne_true
    (((by decide : ∀ x : Fin 8, cubeAdjFin x x = false) (cubeVertEquiv u)).symm.trans h)⟩

private lemma cubeAdj_cv {a b : Fin 8} (h : cubeAdjFin a b = true) :
    cubeGraph.Adj (cv a) (cv b) := h
private lemma cubeGraph_reachable_fin (i : Fin 8) : cubeGraph.Reachable (cv 0) (cv i) := by
  have r1 {a b : Fin 8} (h : cubeAdjFin a b = true) := SimpleGraph.Adj.reachable (cubeAdj_cv h)
  fin_cases i <;> first | exact .refl _ | exact r1 rfl |
    exact (r1 (a := 0) (b := 1) rfl).trans (r1 rfl) |
    exact (r1 (a := 0) (b := 3) rfl).trans (r1 rfl) |
    exact (r1 (a := 0) (b := 1) rfl).trans ((r1 (a := 1) (b := 2) rfl).trans (r1 rfl))

/-- `cubeGraph` is connected. -/
theorem cubeGraph_connected : cubeGraph.Connected where
  preconnected u v := (cubeGraph_reachable_fin (cubeVertEquiv u)).symm.trans
    (cubeGraph_reachable_fin (cubeVertEquiv v))
  nonempty := ⟨cv 0⟩

private def cubeNbrFin (a : Fin 8) (j : Fin 3) : Fin 8 :=
  match a.1, j.1 with
  | 0, 0 => 1 | 0, 1 => 3 | 0, _ => 4 | 1, 0 => 0 | 1, 1 => 2 | 1, _ => 5
  | 2, 0 => 1 | 2, 1 => 3 | 2, _ => 6 | 3, 0 => 0 | 3, 1 => 2 | 3, _ => 7
  | 4, 0 => 0 | 4, 1 => 5 | 4, _ => 7 | 5, 0 => 1 | 5, 1 => 4 | 5, _ => 6
  | 6, 0 => 2 | 6, 1 => 5 | 6, _ => 7 | 7, 0 => 3 | 7, 1 => 4 | _, _ => 6
private def cubeNbrIdx (a b : Fin 8) : Fin 3 :=
  if b == cubeNbrFin a 0 then 0 else if b == cubeNbrFin a 1 then 1 else 2

/-- `cubeGraph` is cubic (every vertex has degree `3`). -/
theorem cubeGraph_isCubic : cubeGraph.IsCubic := by
  rw [SimpleGraph.isCubic_iff_encard]; intro v
  let e : cubeGraph.neighborSet v ≃ Fin 3 :=
    { toFun := fun ⟨u, _⟩ ↦ cubeNbrIdx (cubeVertEquiv v) (cubeVertEquiv u)
      invFun := fun j ↦ ⟨cv (cubeNbrFin (cubeVertEquiv v) j),
        (by decide : ∀ a : Fin 8, ∀ k : Fin 3, cubeAdjFin a (cubeNbrFin a k) = true) _ j⟩
      left_inv := fun ⟨_, hu⟩ ↦ Subtype.ext (cubeVertEquiv.injective
        ((by decide : ∀ a b : Fin 8, cubeAdjFin a b = true →
          cubeNbrFin a (cubeNbrIdx a b) = b) _ _ hu))
      right_inv := fun j ↦
        (by decide : ∀ a : Fin 8, ∀ k : Fin 3, cubeNbrIdx a (cubeNbrFin a k) = k) _ j }
  have _ : Fintype (cubeGraph.neighborSet v) := Fintype.ofEquiv (Fin 3) e.symm
  rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card, Fintype.card_congr e, Fintype.card_fin]
  rfl

end CubeGraph

/-! ### 2. Geometric Embedding `cubeNu`, `cubePoly`, and `cubeOuter` -/

section CubeEmbedding

/-- Vertex coordinates of the 3-cube foam in `[0, 1]^2`. -/
noncomputable def cubeNu (v : cubeVerts) : ℂ :=
  match v.1 with
  | 0 => 0 | 1 => 1 | 2 => 1 + Complex.I | 3 => Complex.I
  | 4 => ((1 / 4 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * Complex.I
  | 5 => ((3 / 4 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * Complex.I
  | 6 => ((3 / 4 : ℝ) : ℂ) + ((3 / 4 : ℝ) : ℂ) * Complex.I
  | 7 => ((1 / 4 : ℝ) : ℂ) + ((3 / 4 : ℝ) : ℂ) * Complex.I | _ => 0

private def cubeCoordFin (i : Fin 8) : ℕ × ℕ :=
  match i.1 with
  | 0 => (0, 0) | 1 => (4, 0) | 2 => (4, 4) | 3 => (0, 4)
  | 4 => (1, 1) | 5 => (3, 1) | 6 => (3, 3) | _ => (1, 3)
private lemma cubeNu_re_im (v : cubeVerts) :
    4 * (cubeNu v).re = ((cubeCoordFin (cubeVertEquiv v)).1 : ℝ) ∧
    4 * (cubeNu v).im = ((cubeCoordFin (cubeVertEquiv v)).2 : ℝ) :=
  (fun i : Fin 8 ↦ by fin_cases i <;> simp [cubeNu, cubeCoordFin] <;> norm_num :
    ∀ i, 4 * (cubeNu (cv i)).re = ((cubeCoordFin i).1 : ℝ) ∧
      4 * (cubeNu (cv i)).im = ((cubeCoordFin i).2 : ℝ)) (cubeVertEquiv v)
private lemma cubeNu_inj : Injective cubeNu := fun u v huv ↦ by
  have hu := cubeNu_re_im u; have hv := cubeNu_re_im v
  exact cubeVertEquiv.injective
    ((by decide : ∀ a b : Fin 8, cubeCoordFin a = cubeCoordFin b → a = b) _ _ (Prod.ext
      (Nat.cast_injective (by rw [← hu.1, ← hv.1, huv]))
      (Nat.cast_injective (by rw [← hu.2, ← hv.2, huv]))))
private lemma cubeNu_mem_unitSquare (v : cubeVerts) : cubeNu v ∈ unitSquare :=
  (fun i : Fin 8 ↦ by fin_cases i <;>
    simp [TopologicalSpace.mem_unitSquare_iff, cubeNu] <;> norm_num :
    ∀ i, cubeNu (cv i) ∈ unitSquare) (cubeVertEquiv v)
private lemma segment_subset_unitSquare {a b : ℂ} (ha : a ∈ unitSquare) (hb : b ∈ unitSquare) :
    segment ℝ a b ⊆ unitSquare := by
  intro z hz; rw [segment_eq_image] at hz; rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  rw [TopologicalSpace.mem_unitSquare_iff, mem_Icc, mem_Icc] at ha hb ⊢
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  exact ⟨⟨by nlinarith [ha.1.1, hb.1.1], by nlinarith [ha.1.2, hb.1.2]⟩,
    ⟨by nlinarith [ha.2.1, hb.2.1], by nlinarith [ha.2.2, hb.2.2]⟩⟩

/-- Straight-line polygonal edge paths for `cubeGraph`. -/
noncomputable def cubePoly : ∀ ⦃u v : cubeVerts⦄, cubeGraph.Adj u v → PolygonalPath :=
  fun u v _ ↦ PolygonalPath.ofPair (cubeNu u) (cubeNu v)

theorem cubePoly_start ⦃u v : cubeVerts⦄ (h : cubeGraph.Adj u v) :
    (cubePoly h).start = cubeNu u := by dsimp [cubePoly]
theorem cubePoly_finish ⦃u v : cubeVerts⦄ (h : cubeGraph.Adj u v) :
    (cubePoly h).finish = cubeNu v := by dsimp [cubePoly]
private lemma cubePoly_simple ⦃u v : cubeVerts⦄ (h : cubeGraph.Adj u v) :
    (cubePoly h).IsSimple := PolygonalPath.isSimple_ofPair (fun heq ↦ h.ne (cubeNu_inj heq))
private lemma cubePoly_symm ⦃u v : cubeVerts⦄ (h : cubeGraph.Adj u v) :
    (cubePoly h.symm).pts = (cubePoly h).pts.reverse := rfl
private lemma cubePoly_trace ⦃u v : cubeVerts⦄ (h : cubeGraph.Adj u v) :
    (cubePoly h).trace = segment ℝ (cubeNu u) (cubeNu v) := PolygonalPath.trace_ofPair _ _

/-- Clockwise outer boundary cycle `[0, 3, 2, 1]` of `cubeGraph`. -/
def cubeOuter : List cubeVerts := [cv 0, cv 3, cv 2, cv 1]

/-- `cubeOuter` is a simple cycle in `cubeGraph`. -/
theorem cubeOuter_isSimpleCycle : ChenYuPlanar.IsSimpleCycle cubeGraph cubeOuter := by
  refine ⟨by simp [cubeOuter, Subtype.ext_iff], by simp [cubeOuter], fun i hi ↦ ?_⟩
  simp only [cubeOuter, List.length_cons, List.length_nil] at hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    exact cubeAdj_cv rfl

/-- The signed shoelace sum around `cubeOuter` equals `-2 < 0` (clockwise orientation). -/
theorem cubeOuter_cycleShoelace : cycleShoelace cubeOuter_isSimpleCycle cubePoly = -2 := by
  have hp {u v : cubeVerts} (h : cubeGraph.Adj u v) :
      listShoelace (cubePoly h).pts = TauCeti.cross2 (cubeNu u) (cubeNu v) := by simp [cubePoly]
  change ∑ i : Fin 4, listShoelace (cubePoly (cycleDart cubeOuter_isSimpleCycle
    ⟨i.1, i.2⟩).adj).pts = -2
  simp only [hp, Fin.sum_univ_four]
  change TauCeti.cross2 (cubeNu (cv 0)) (cubeNu (cv 3)) + TauCeti.cross2 (cubeNu (cv 3))
    (cubeNu (cv 2)) + TauCeti.cross2 (cubeNu (cv 2)) (cubeNu (cv 1)) +
    TauCeti.cross2 (cubeNu (cv 1)) (cubeNu (cv 0)) = -2
  simp [cubeNu]; norm_num

private def cubeEdgePair12 (k : Fin 12) : Fin 8 × Fin 8 :=
  match k.1 with
  | 0 => (0, 1) | 1 => (1, 2) | 2 => (2, 3) | 3 => (3, 0) | 4 => (4, 5) | 5 => (5, 6)
  | 6 => (6, 7) | 7 => (7, 4) | 8 => (0, 4) | 9 => (1, 5) | 10 => (2, 6) | _ => (3, 7)
private def cubeEdgeIdx12 (a b : Fin 8) : Fin 12 :=
  match a.1, b.1 with
  | 0, 1 | 1, 0 => 0 | 1, 2 | 2, 1 => 1 | 2, 3 | 3, 2 => 2 | 3, 0 | 0, 3 => 3
  | 4, 5 | 5, 4 => 4 | 5, 6 | 6, 5 => 5 | 6, 7 | 7, 6 => 6 | 7, 4 | 4, 7 => 7
  | 0, 4 | 4, 0 => 8 | 1, 5 | 5, 1 => 9 | 2, 6 | 6, 2 => 10 | _, _ => 11
private def inOpen1D (p q : ℕ) (r : ℝ) : Prop :=
  if p = q then r = (p : ℝ) else (min p q : ℝ) < r ∧ r < (max p q : ℝ)
private def disjoint1D (p₁ q₁ p₂ q₂ : ℕ) : Bool :=
  max p₁ q₁ < min p₂ q₂ || (max p₁ q₁ == min p₂ q₂ && (p₁ != q₁ || p₂ != q₂))
private def boxDisjoint (a₁ b₁ a₂ b₂ : Fin 8) : Bool :=
  disjoint1D (cubeCoordFin a₁).1 (cubeCoordFin b₁).1 (cubeCoordFin a₂).1 (cubeCoordFin b₂).1 ||
  disjoint1D (cubeCoordFin a₂).1 (cubeCoordFin b₂).1 (cubeCoordFin a₁).1 (cubeCoordFin b₁).1 ||
  disjoint1D (cubeCoordFin a₁).2 (cubeCoordFin b₁).2 (cubeCoordFin a₂).2 (cubeCoordFin b₂).2 ||
  disjoint1D (cubeCoordFin a₂).2 (cubeCoordFin b₂).2 (cubeCoordFin a₁).2 (cubeCoordFin b₁).2
private lemma inOpen1D_comm {p q : ℕ} {r : ℝ} : inOpen1D p q r ↔ inOpen1D q p r := by
  by_cases h : p = q <;> simp [inOpen1D, h, eq_comm, min_comm, max_comm]
private lemma inOpen1D_seg {p q : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    inOpen1D p q ((1 - t) * (p : ℝ) + t * (q : ℝ)) := by
  dsimp [inOpen1D]; split_ifs with h
  · subst h; ring
  · rcases lt_or_gt_of_ne h with hpq | hqp
    · rw [min_eq_left (Nat.cast_le.mpr hpq.le), max_eq_right (Nat.cast_le.mpr hpq.le)]
      have : (p : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hpq; exact ⟨by nlinarith, by nlinarith⟩
    · rw [min_eq_right (Nat.cast_le.mpr hqp.le), max_eq_left (Nat.cast_le.mpr hqp.le)]
      have : (q : ℝ) < (p : ℝ) := Nat.cast_lt.mpr hqp; exact ⟨by nlinarith, by nlinarith⟩
private lemma not_both_inOpen1D {p₁ q₁ p₂ q₂ : ℕ} {r : ℝ}
    (hl : disjoint1D p₁ q₁ p₂ q₂ = true) (h1 : inOpen1D p₁ q₁ r) (h2 : inOpen1D p₂ q₂ r) :
    False := by
  have hb {p q : ℕ} (h : inOpen1D p q r) : (min p q : ℝ) ≤ r ∧ r ≤ (max p q : ℝ) := by
    dsimp [inOpen1D] at h; split_ifs at h with he <;>
      [exact ⟨by simp [he, h], by simp [he, h]⟩; exact ⟨h.1.le, h.2.le⟩]
  have b1 := hb h1; have b2 := hb h2; dsimp [disjoint1D] at hl
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hl
  rcases hl with hlt | ⟨heq, hp⟩
  · have : ((max p₁ q₁ : ℕ) : ℝ) < ((min p₂ q₂ : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
    simp only [Nat.cast_max, Nat.cast_min] at this; linarith
  · have heqR : ((max p₁ q₁ : ℕ) : ℝ) = ((min p₂ q₂ : ℕ) : ℝ) := congrArg Nat.cast heq
    simp only [Nat.cast_max, Nat.cast_min] at heqR
    rcases hp with hp1 | hp2
    · dsimp [inOpen1D] at h1; rw [ite_eq_right_iff.mpr fun he ↦ (hp1 he).elim] at h1
      linarith [h1.2, b2.1]
    · dsimp [inOpen1D] at h2; rw [ite_eq_right_iff.mpr fun he ↦ (hp2 he).elim] at h2
      linarith [b1.2, h2.1]
private lemma not_both_in_box {a₁ b₁ a₂ b₂ : Fin 8} {z : ℂ}
    (hd : boxDisjoint a₁ b₁ a₂ b₂ = true)
    (h1 : inOpen1D (cubeCoordFin a₁).1 (cubeCoordFin b₁).1 (4 * z.re) ∧
      inOpen1D (cubeCoordFin a₁).2 (cubeCoordFin b₁).2 (4 * z.im))
    (h2 : inOpen1D (cubeCoordFin a₂).1 (cubeCoordFin b₂).1 (4 * z.re) ∧
      inOpen1D (cubeCoordFin a₂).2 (cubeCoordFin b₂).2 (4 * z.im)) : False := by
  dsimp [boxDisjoint] at hd; simp only [Bool.or_eq_true] at hd
  rcases hd with ((h | h) | h) | h <;>
    [exact not_both_inOpen1D h h1.1 h2.1; exact not_both_inOpen1D h h2.1 h1.1;
     exact not_both_inOpen1D h h1.2 h2.2; exact not_both_inOpen1D h h2.2 h1.2]
private lemma image_Ioo_inOpen1D {u v : cubeVerts} (h : cubeGraph.Adj u v) {z : ℂ}
    (hz : z ∈ polyEdgePath cubePoly cubePoly_start cubePoly_finish h '' Ioo (0 : I) 1) :
    let p := cubeEdgePair12 (cubeEdgeIdx12 (cubeVertEquiv u) (cubeVertEquiv v))
    inOpen1D (cubeCoordFin p.1).1 (cubeCoordFin p.2).1 (4 * z.re) ∧
    inOpen1D (cubeCoordFin p.1).2 (cubeCoordFin p.2).2 (4 * z.im) := by
  rcases hz with ⟨t, ht, htz⟩
  let γ := polyEdgePath cubePoly cubePoly_start cubePoly_finish h
  have hinj := injective_polyEdgePath cubePoly cubePoly_start cubePoly_finish cubePoly_simple h
  have hz_seg : z ∈ segment ℝ (cubeNu u) (cubeNu v) := by
    rw [← cubePoly_trace h, ← range_polyEdgePath cubePoly cubePoly_start cubePoly_finish h]
    exact ⟨t, htz⟩
  rw [segment_eq_image] at hz_seg; rcases hz_seg with ⟨s, hs, hsz⟩
  have h0s : 0 < s := lt_of_le_of_ne hs.1 fun h0 ↦
    ht.1.ne' (hinj <| by rw [htz, ← hsz, ← h0, γ.source]; simp)
  have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun h1 ↦
    ht.2.ne (hinj <| by rw [htz, ← hsz, h1, γ.target]; simp)
  have hu := cubeNu_re_im u; have hv := cubeNu_re_im v
  have hre : 4 * z.re = (1 - s) * ((cubeCoordFin (cubeVertEquiv u)).1 : ℝ) +
      s * ((cubeCoordFin (cubeVertEquiv v)).1 : ℝ) := by
    rw [← hu.1, ← hv.1, ← hsz]; simp [Complex.real_smul]; ring
  have him : 4 * z.im = (1 - s) * ((cubeCoordFin (cubeVertEquiv u)).2 : ℝ) +
      s * ((cubeCoordFin (cubeVertEquiv v)).2 : ℝ) := by
    rw [← hu.2, ← hv.2, ← hsz]; simp [Complex.real_smul]; ring
  have hpair : ∀ a b : Fin 8, cubeAdjFin a b = true → cubeEdgePair12 (cubeEdgeIdx12 a b) = (a, b) ∨
      cubeEdgePair12 (cubeEdgeIdx12 a b) = (b, a) := by decide
  rcases hpair (cubeVertEquiv u) (cubeVertEquiv v) h with hp | hp <;> rw [hp]
  · exact ⟨hre ▸ inOpen1D_seg h0s hs1, him ▸ inOpen1D_seg h0s hs1⟩
  · exact ⟨inOpen1D_comm.mp (hre ▸ inOpen1D_seg h0s hs1),
      inOpen1D_comm.mp (him ▸ inOpen1D_seg h0s hs1)⟩
private lemma cubeGraph_isPlanarDrawing :
    cubeGraph.IsPlanarDrawing cubeNu (polyEdgePath cubePoly cubePoly_start cubePoly_finish) := by
  rw [SimpleGraph.isPlanarDrawing_iff]
  refine ⟨cubeNu_inj,
    fun _ _ h ↦ injective_polyEdgePath cubePoly cubePoly_start cubePoly_finish cubePoly_simple h,
    fun _ _ _ ↦ by
      rw [range_polyEdgePath, range_polyEdgePath, cubePoly_trace, cubePoly_trace]
      exact segment_symm ℝ _ _, ?_, ?_⟩
  · intro u v h w hw
    have hp := image_Ioo_inOpen1D h hw; have hw_c := cubeNu_re_im w
    have hchk : ∀ (x : Fin 8) (k : Fin 12),
        boxDisjoint x x (cubeEdgePair12 k).1 (cubeEdgePair12 k).2 = true := by decide
    exact not_both_in_box (hchk (cubeVertEquiv w) (cubeEdgeIdx12 _ _))
      ⟨by simp [inOpen1D, hw_c.1], by simp [inOpen1D, hw_c.2]⟩ hp
  · intro u v u' v' h h' hne; rw [Set.disjoint_left]; intro z hz1 hz2
    have hidx_ne : cubeEdgeIdx12 (cubeVertEquiv u) (cubeVertEquiv v) ≠
        cubeEdgeIdx12 (cubeVertEquiv u') (cubeVertEquiv v') := fun heq ↦ hne (by
      have hsym : ∀ a b : Fin 8, cubeAdjFin a b = true → s(a, b) =
          s((cubeEdgePair12 (cubeEdgeIdx12 a b)).1,
            (cubeEdgePair12 (cubeEdgeIdx12 a b)).2) := by decide
      exact Sym2.map.injective cubeVertEquiv.injective
        ((hsym _ _ h).trans (heq ▸ (hsym _ _ h').symm)))
    have hchk : ∀ i j : Fin 12, i ≠ j → boxDisjoint (cubeEdgePair12 i).1 (cubeEdgePair12 i).2
        (cubeEdgePair12 j).1 (cubeEdgePair12 j).2 = true := by decide
    exact not_both_in_box (hchk _ _ hidx_ne) (image_Ioo_inOpen1D h hz1) (image_Ioo_inOpen1D h' hz2)

/-- The outer cycle curve of `cubeOuter` coincides with `unitSquareBoundary`. -/
theorem cubeOuter_cycleCurve_eq :
    ChenYuPlanar.cycleCurve cubeNu (polyEdgePath cubePoly cubePoly_start cubePoly_finish)
      cubeOuter = unitSquareBoundary := by
  apply Subset.antisymm
  · intro z hz; rw [ChenYuPlanar.mem_cycleCurve_iff] at hz
    rcases hz with ⟨u, v, huv, ⟨i, hi, heq⟩, hz⟩; rw [range_polyEdgePath, cubePoly_trace huv] at hz
    have hseg : z ∈ segment ℝ (cubeNu cubeOuter[i])
        (cubeNu (cubeOuter[(i + 1) % 4]'(Nat.mod_lt _ (by decide)))) := by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hz; rwa [segment_symm]]
    have hsub := segment_subset_unitSquare (cubeNu_mem_unitSquare _) (cubeNu_mem_unitSquare _) hseg
    rw [segment_eq_image] at hseg; rcases hseg with ⟨t, -, rfl⟩
    rw [mem_unitSquareBoundary_iff]; refine ⟨hsub, ?_⟩
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    simp only [cubeOuter, List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simp [cubeOuter, cubeNu]
  · intro z hz; rw [mem_unitSquareBoundary_iff, TopologicalSpace.mem_unitSquare_iff] at hz
    rcases hz with ⟨⟨⟨h0r, hr1⟩, ⟨h0i, hi1⟩⟩, hside⟩
    have mem_seg (a b : Fin 8) (i : Fin 4) (heq : s(cv a, cv b) =
        s(cubeOuter[i.1], cubeOuter[(i.1 + 1) % 4]'(Nat.mod_lt _ (by decide))))
        (hadj : cubeGraph.Adj (cv a) (cv b)) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
        (htz : (1 - t) • cubeNu (cv a) + t • cubeNu (cv b) = z) :
        z ∈ ChenYuPlanar.cycleCurve cubeNu (polyEdgePath cubePoly cubePoly_start cubePoly_finish)
          cubeOuter :=
      ChenYuPlanar.mem_cycleCurve_iff.mpr ⟨cv a, cv b, hadj, ⟨i.1, i.2, heq⟩, by
        rw [range_polyEdgePath, cubePoly_trace, segment_eq_image]; exact ⟨t, ht, htz⟩⟩
    rcases hside with h | h | h | h
    · exact mem_seg 0 3 0 rfl (cubeAdj_cv rfl) z.im ⟨h0i, hi1⟩
        (Complex.ext (by simp [cubeNu, Complex.real_smul, h]) (by simp [cubeNu, Complex.real_smul]))
    · exact mem_seg 2 1 2 rfl (cubeAdj_cv rfl) (1 - z.im) ⟨by linarith, by linarith⟩
        (Complex.ext (by simp [cubeNu, Complex.real_smul, h]) (by simp [cubeNu, Complex.real_smul]))
    · exact mem_seg 1 0 3 rfl (cubeAdj_cv rfl) (1 - z.re) ⟨by linarith, by linarith⟩
        (Complex.ext (by simp [cubeNu, Complex.real_smul]) (by simp [cubeNu, Complex.real_smul, h]))
    · exact mem_seg 3 2 1 rfl (cubeAdj_cv rfl) z.re ⟨h0r, hr1⟩
        (Complex.ext (by simp [cubeNu, Complex.real_smul]) (by simp [cubeNu, Complex.real_smul, h]))

private lemma cubeOuter_isOuterCycleDrawing : ChenYuPlanar.IsOuterCycleDrawing cubeGraph cubeNu
    (polyEdgePath cubePoly cubePoly_start cubePoly_finish) cubeOuter where
  drawing := cubeGraph_isPlanarDrawing; cycle := cubeOuter_isSimpleCycle
  vertex_mem_filledHull x := by
    rw [cubeOuter_cycleCurve_eq, filledHull_unitSquareBoundary_eq]; exact cubeNu_mem_unitSquare x
  edge_subset_filledHull u v _ := by
    rw [cubeOuter_cycleCurve_eq, filledHull_unitSquareBoundary_eq,
      range_polyEdgePath, cubePoly_trace]
    exact segment_subset_unitSquare (cubeNu_mem_unitSquare u) (cubeNu_mem_unitSquare v)

end CubeEmbedding

/-! ### 3. Explicit Planar Map, Angle Ordering, `cubeSimpleFoam`, and `cubeCombFoam` -/

section CubePlanarMap

private def dartPair24 (k : Fin 24) : Fin 8 × Fin 8 :=
  match k.1 with
  | 0 => (0, 3) | 1 => (3, 2) | 2 => (2, 1) | 3 => (1, 0) | 4 => (4, 5) | 5 => (5, 6)
  | 6 => (6, 7) | 7 => (7, 4) | 8 => (0, 1) | 9 => (1, 5) | 10 => (5, 4) | 11 => (4, 0)
  | 12 => (1, 2) | 13 => (2, 6) | 14 => (6, 5) | 15 => (5, 1) | 16 => (2, 3) | 17 => (3, 7)
  | 18 => (7, 6) | 19 => (6, 2) | 20 => (3, 0) | 21 => (0, 4) | 22 => (4, 7) | _ => (7, 3)
private def dartIdx24 (a b : Fin 8) : Fin 24 :=
  match a.1, b.1 with
  | 0, 3 => 0 | 3, 2 => 1 | 2, 1 => 2 | 1, 0 => 3 | 4, 5 => 4 | 5, 6 => 5
  | 6, 7 => 6 | 7, 4 => 7 | 0, 1 => 8 | 1, 5 => 9 | 5, 4 => 10 | 4, 0 => 11
  | 1, 2 => 12 | 2, 6 => 13 | 6, 5 => 14 | 5, 1 => 15 | 2, 3 => 16 | 3, 7 => 17
  | 7, 6 => 18 | 6, 2 => 19 | 3, 0 => 20 | 0, 4 => 21 | 4, 7 => 22 | _, _ => 23
private lemma dartPair_idx24 : ∀ a b : Fin 8, cubeAdjFin a b = true →
    dartPair24 (dartIdx24 a b) = (a, b) := by decide
private def cubeDartEquiv : cubeGraph.Dart ≃ Fin 24 where
  toFun d := dartIdx24 (cubeVertEquiv d.fst) (cubeVertEquiv d.snd)
  invFun k := ⟨(cv (dartPair24 k).1, cv (dartPair24 k).2),
    (by decide : ∀ j : Fin 24, cubeAdjFin (dartPair24 j).1 (dartPair24 j).2 = true) k⟩
  left_inv d := Dart.ext _ _ (by
    have hd := dartPair_idx24 _ _ d.adj
    exact Prod.ext (Subtype.ext (congrArg (fun p ↦ p.1.1) hd))
      (Subtype.ext (congrArg (fun p ↦ p.2.1) hd)))
  right_inv := (by decide : ∀ j : Fin 24, dartIdx24 (dartPair24 j).1 (dartPair24 j).2 = j)
private def face24 : Equiv.Perm (Fin 24) where
  toFun k := ⟨(k.1 / 4) * 4 + (k.1 + 1) % 4, by omega⟩
  invFun k := ⟨(k.1 / 4) * 4 + (k.1 + 3) % 4, by omega⟩
  left_inv k := Fin.ext (by dsimp only; omega)
  right_inv k := Fin.ext (by dsimp only; omega)
private lemma symm24_invol (k : Fin 24) :
    dartIdx24 (dartPair24 (dartIdx24 (dartPair24 k).2 (dartPair24 k).1)).2
      (dartPair24 (dartIdx24 (dartPair24 k).2 (dartPair24 k).1)).1 = k :=
  (by decide : ∀ j : Fin 24, dartIdx24 (dartPair24 (dartIdx24 (dartPair24 j).2
    (dartPair24 j).1)).2 (dartPair24 (dartIdx24 (dartPair24 j).2 (dartPair24 j).1)).1 = j) k
private def symm24 : Equiv.Perm (Fin 24) where
  toFun k := dartIdx24 (dartPair24 k).2 (dartPair24 k).1
  invFun k := dartIdx24 (dartPair24 k).2 (dartPair24 k).1
  left_inv := symm24_invol; right_inv := symm24_invol
private def rot24 : Equiv.Perm (Fin 24) := face24 * symm24
private def vertRep24 (u : Fin 8) : Fin 24 :=
  match u.1 with
  | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 5 | 6 => 6 | _ => 7
private lemma permCongr_sameCycle_iff {α β : Type*} (e : α ≃ β) (p : Equiv.Perm α) (x y : β) :
    (e.permCongr p).SameCycle x y ↔ p.SameCycle (e.symm x) (e.symm y) := by
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩, fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩⟩ <;>
    have hz : (e.permCongr p) ^ m = e.permCongr (p ^ m) := (map_zpow e.permCongrHom p m).symm
  · rw [hz, Equiv.permCongr_apply] at hm; exact e.apply_eq_iff_eq.mp (by simpa using hm)
  · rw [hz, Equiv.permCongr_apply, hm, e.apply_symm_apply]
private lemma dartSymmPerm_eq_permCongr :
    cubeGraph.dartSymmPerm = cubeDartEquiv.symm.permCongr symm24 := by
  apply Equiv.ext; intro d; apply cubeDartEquiv.injective
  rw [Equiv.permCongr_apply, cubeDartEquiv.apply_symm_apply]
  change dartIdx24 (cubeVertEquiv d.snd) (cubeVertEquiv d.fst) =
    dartIdx24 (dartPair24 (dartIdx24 (cubeVertEquiv d.fst) (cubeVertEquiv d.snd))).2
      (dartPair24 (dartIdx24 (cubeVertEquiv d.fst) (cubeVertEquiv d.snd))).1
  rw [dartPair_idx24 _ _ d.adj]
private lemma zpow_inv_of_step {α β : Type*} (p : Equiv.Perm α) (f : α → β)
    (hf : ∀ x, f (p x) = f x) (m : ℤ) (x : α) : f ((p ^ m) x) = f x :=
  Int.induction_on m (fun _ ↦ rfl)
    (fun _ ih x ↦ by rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hf])
    (fun _ ih x ↦ by rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]; simpa using (hf (p⁻¹ x)).symm) x
private lemma sameCycle_of_iter4 (p : Equiv.Perm (Fin 24)) {r x : Fin 24}
    (h : x = r ∨ x = p r ∨ x = p (p r) ∨ x = p (p (p r))) : p.SameCycle r x := by
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, by simp⟩
  · exact ⟨2, by rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one, Equiv.Perm.mul_apply]⟩
  · exact ⟨3, by rw [show (3 : ℤ) = 1 + 1 + 1 from rfl, zpow_add, zpow_add, zpow_one,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]⟩
private lemma rot24_sameCycle_rep (j : Fin 24) :
    rot24.SameCycle (vertRep24 (dartPair24 j).1) j := by
  rcases (by decide : ∀ k : Fin 24, let r := vertRep24 (dartPair24 k).1
      k = r ∨ k = rot24 r ∨ k = rot24 (rot24 r)) j with hj | hj | hj
  · exact sameCycle_of_iter4 rot24 (Or.inl hj)
  · exact sameCycle_of_iter4 rot24 (Or.inr (Or.inl hj))
  · exact sameCycle_of_iter4 rot24 (Or.inr (Or.inr (Or.inl hj)))
private lemma face24_sameCycle_rep (j : Fin 24) :
    face24.SameCycle ⟨(j.1 / 4) * 4, by omega⟩ j :=
  sameCycle_of_iter4 face24 ((by decide : ∀ k : Fin 24, let r : Fin 24 := ⟨(k.1 / 4) * 4, by omega⟩
    k = r ∨ k = face24 r ∨ k = face24 (face24 r) ∨ k = face24 (face24 (face24 r))) j)
private def cubeRotPerm : Equiv.Perm cubeGraph.Dart := cubeDartEquiv.symm.permCongr rot24
private lemma cubeRotPerm_fst (d : cubeGraph.Dart) : (cubeRotPerm d).fst = d.fst := by
  have hp : ∀ k : Fin 24, (dartPair24 (rot24 k)).1 = (dartPair24 k).1 := by decide
  apply cubeVertEquiv.injective
  change (dartPair24 (rot24 (cubeDartEquiv d))).1 = cubeVertEquiv d.fst
  rw [hp]; exact congrArg Prod.fst (dartPair_idx24 _ _ d.adj)
private lemma cubeRotPerm_sameCycle (d₁ d₂ : cubeGraph.Dart) (h : d₁.fst = d₂.fst) :
    cubeRotPerm.SameCycle d₁ d₂ := by
  rw [cubeRotPerm, permCongr_sameCycle_iff, Equiv.symm_symm]
  have hfst (d : cubeGraph.Dart) : (dartPair24 (cubeDartEquiv d)).1 = cubeVertEquiv d.fst :=
    congrArg Prod.fst (dartPair_idx24 _ _ d.adj)
  have h1 := rot24_sameCycle_rep (cubeDartEquiv d₁)
  rw [hfst d₁, h, ← hfst d₂] at h1; exact h1.symm.trans (rot24_sameCycle_rep (cubeDartEquiv d₂))
private lemma orbitCount_eq_of_rep {n : ℕ} (p : Equiv.Perm (Fin 24)) (f : Fin 24 → Fin n)
    (rep : Fin n → Fin 24) (hinv : ∀ k, f (p k) = f k)
    (hcyc : ∀ k, p.SameCycle (rep (f k)) k) (hrep : ∀ a, f (rep a) = a) :
    TauCeti.orbitCount p = n := by
  let φ : Quotient (Equiv.Perm.SameCycle.setoid p) → Fin n :=
    Quotient.lift f fun _ _ ⟨m, hm⟩ ↦ hm ▸ (zpow_inv_of_step p f hinv m _).symm
  have hinj : Injective φ := fun q₁ q₂ h ↦ by
    induction q₁ using Quotient.inductionOn with | _ k₁ =>
    induction q₂ using Quotient.inductionOn with | _ k₂ =>
    apply Quotient.sound; have h1 := hcyc k₁; have h12 : f k₁ = f k₂ := h; rw [h12] at h1
    exact h1.symm.trans (hcyc k₂)
  rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective φ
    ⟨hinj, fun a ↦ ⟨Quotient.mk _ (rep a), hrep a⟩⟩), Nat.card_fin]
private lemma cubePlanarMap_euler :
    (TauCeti.orbitCount cubeRotPerm : ℤ) + TauCeti.orbitCount cubeGraph.dartSymmPerm +
      TauCeti.orbitCount (cubeGraph.dartSymmPerm * cubeRotPerm) =
        (Nat.card cubeGraph.Dart : ℤ) + 2 := by
  have hcard : Nat.card cubeGraph.Dart = 24 := by
    rw [Nat.card_congr cubeDartEquiv, Nat.card_fin]
  have hE : TauCeti.orbitCount cubeGraph.dartSymmPerm = 12 := by
    have hpm := (cubeGraph.isPerfectMatching_dartSymmPerm).two_mul_orbitCount
    rw [hcard] at hpm; omega
  have hV : TauCeti.orbitCount cubeRotPerm = 8 := by
    rw [cubeRotPerm, Equiv.orbitCount_permCongr]
    exact orbitCount_eq_of_rep rot24 (fun k ↦ (dartPair24 k).1) vertRep24 (by decide)
      rot24_sameCycle_rep (by decide)
  have hF : TauCeti.orbitCount (cubeGraph.dartSymmPerm * cubeRotPerm) = 6 := by
    have hsq : symm24 * symm24 = 1 := Equiv.ext symm24.left_inv
    rw [TauCeti.orbitCount_mul_comm, dartSymmPerm_eq_permCongr, cubeRotPerm, ← Equiv.permCongr_mul,
      Equiv.orbitCount_permCongr, rot24, mul_assoc, hsq, mul_one]
    exact orbitCount_eq_of_rep face24 (fun k ↦ ⟨k.1 / 4, by omega⟩) (fun a ↦ ⟨a.1 * 4, by omega⟩)
      (fun k ↦ Fin.ext (by dsimp [face24]; omega))
      (fun k ↦ by convert face24_sameCycle_rep k) (fun a ↦ Fin.ext (by dsimp; omega))
  rw [hV, hE, hF, hcard]; norm_num

/-- Combinatorial planar map `cubePlanarMap` on `cubeGraph` (`V - E + F = 8 - 12 + 6 = 2`). -/
def cubePlanarMap : PlanarMap cubeGraph where
  rot := cubeRotPerm; rot_fst := cubeRotPerm_fst
  sameCycle_of_fst_eq := cubeRotPerm_sameCycle; euler_eq_two := cubePlanarMap_euler

private def dir8 (k : Fin 8) : ℂ :=
  match k.1 with
  | 0 => 1 | 1 => 1 + Complex.I | 2 => Complex.I | 3 => -1 + Complex.I
  | 4 => -1 | 5 => -1 - Complex.I | 6 => -Complex.I | _ => 1 - Complex.I
private def dir8Coord (k : Fin 8) : ℤ × ℤ :=
  match k.1 with
  | 0 => (1, 0) | 1 => (1, 1) | 2 => (0, 1) | 3 => (-1, 1)
  | 4 => (-1, 0) | 5 => (-1, -1) | 6 => (0, -1) | _ => (1, -1)
private lemma dir8_re_im (k : Fin 8) :
    (dir8 k).re = ((dir8Coord k).1 : ℝ) ∧ (dir8 k).im = ((dir8Coord k).2 : ℝ) := by
  fin_cases k <;> simp [dir8, dir8Coord]
private lemma dir8_ne_zero (k : Fin 8) : dir8 k ≠ 0 := fun h ↦ by
  have h1 := dir8_re_im k
  exact (by decide : ∀ j : Fin 8, ¬ ((dir8Coord j).1 = 0 ∧ (dir8Coord j).2 = 0)) k
    ⟨Int.cast_injective (by rw [← h1.1, h]; simp), Int.cast_injective (by rw [← h1.2, h]; simp)⟩
private lemma ccwAngle_one_of_arg {z : ℂ} {θ c : ℝ} (harg : Complex.arg z = θ)
    (hθ : (if 0 ≤ θ then θ else θ + 2 * Real.pi) = c) : PlanarPacking.ccwAngle 1 z = c := by
  rw [PlanarPacking.ccwAngle_def, div_one, harg]; exact hθ
private lemma ccwAngle_one_sqrt2_pair (θ a b : ℝ) (hθ : θ ∈ Ioc (-Real.pi) Real.pi)
    {z : ℂ} (hcos : Real.cos θ = a * (Real.sqrt 2 / 2)) (hsin : Real.sin θ = b * (Real.sqrt 2 / 2))
    (hz : (a : ℂ) + (b : ℂ) * Complex.I = z) {c : ℝ}
    (hc : (if 0 ≤ θ then θ else θ + 2 * Real.pi) = c) : PlanarPacking.ccwAngle 1 z = c := by
  have hsq2 : (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1 := by
    norm_cast; nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ccwAngle_one_of_arg ?_ hc
  have harg := Complex.arg_mul_cos_add_sin_mul_I (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)) hθ
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin] at harg
  rw [← harg]; congr 1; push_cast; symm
  calc (Real.sqrt 2 : ℂ) * ((a : ℂ) * ((Real.sqrt 2 : ℂ) / 2) +
          (b : ℂ) * ((Real.sqrt 2 : ℂ) / 2) * Complex.I)
      = ((Real.sqrt 2 : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) * ((a : ℂ) + (b : ℂ) * Complex.I) := by
          push_cast; ring
    _ = z := by rw [hsq2, one_mul, hz]
private lemma ccwAngle_one_dir8 (k : Fin 8) :
    PlanarPacking.ccwAngle 1 (dir8 k) = (k.1 : ℝ) * (Real.pi / 4) := by
  have hpi := Real.pi_pos
  have hcos3 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hsin3 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  fin_cases k
  · exact ccwAngle_one_of_arg Complex.arg_one (by simp)
  · exact ccwAngle_one_sqrt2_pair (Real.pi / 4) 1 1 ⟨by linarith, by linarith⟩
      (by simp [Real.cos_pi_div_four]) (by simp [Real.sin_pi_div_four])
      (by simp [dir8]) (by split_ifs <;> linarith)
  · exact ccwAngle_one_of_arg Complex.arg_I (by split_ifs <;> linarith)
  · exact ccwAngle_one_sqrt2_pair (3 * Real.pi / 4) (-1) 1 ⟨by linarith, by linarith⟩
      (by simp [hcos3]) (by simp [hsin3]) (by simp [dir8]) (by split_ifs <;> linarith)
  · exact ccwAngle_one_of_arg Complex.arg_neg_one (by split_ifs <;> linarith)
  · exact ccwAngle_one_sqrt2_pair (-(3 * Real.pi / 4)) (-1) (-1) ⟨by linarith, by linarith⟩
      (by simp [Real.cos_neg, hcos3]) (by simp [Real.sin_neg, hsin3])
      (by simp [dir8]; ring) (by split_ifs <;> linarith)
  · exact ccwAngle_one_of_arg Complex.arg_neg_I (by split_ifs <;> linarith)
  · exact ccwAngle_one_sqrt2_pair (-(Real.pi / 4)) 1 (-1) ⟨by linarith, by linarith⟩
      (by simp [Real.cos_neg, Real.cos_pi_div_four])
      (by simp [Real.sin_neg, Real.sin_pi_div_four])
      (by simp [dir8]; ring) (by split_ifs <;> linarith)
private def dir8Scale (a b : Fin 8) : ℕ := if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then 2 else 1
private def dir8NormSq (a : Fin 8) : ℕ := if a.1 % 2 = 0 then 1 else 2
private lemma dir8_normSq (a : Fin 8) :
    dir8 a * starRingEnd ℂ (dir8 a) = ((dir8NormSq a : ℝ) : ℂ) := by
  (fin_cases a <;> apply Complex.ext <;> simp [dir8, dir8NormSq]) <;> norm_num
private lemma dir8_mul_star (a b : Fin 8) :
    dir8 b * starRingEnd ℂ (dir8 a) = ((dir8Scale a b : ℝ) : ℂ) * dir8 (b - a) := by
  have hre : ∀ x y : Fin 8, (dir8Coord y).1 * (dir8Coord x).1 +
      (dir8Coord y).2 * (dir8Coord x).2 = (dir8Scale x y : ℤ) * (dir8Coord (y - x)).1 := by decide
  have him : ∀ x y : Fin 8, (dir8Coord y).2 * (dir8Coord x).1 -
      (dir8Coord y).1 * (dir8Coord x).2 = (dir8Scale x y : ℤ) * (dir8Coord (y - x)).2 := by decide
  have ha := dir8_re_im a; have hb := dir8_re_im b; have hc := dir8_re_im (b - a)
  have hreR : (dir8 b).re * (dir8 a).re + (dir8 b).im * (dir8 a).im =
      (dir8Scale a b : ℝ) * (dir8 (b - a)).re := by
    rw [ha.1, ha.2, hb.1, hb.2, hc.1]; exact_mod_cast hre a b
  have himR : (dir8 b).im * (dir8 a).re - (dir8 b).re * (dir8 a).im =
      (dir8Scale a b : ℝ) * (dir8 (b - a)).im := by
    rw [ha.1, ha.2, hb.1, hb.2, hc.2]; exact_mod_cast him a b
  apply Complex.ext
  · simp [Complex.mul_re, Complex.conj_re, Complex.conj_im, hreR]
  · simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; linarith
private lemma ccwAngle_dir8 (a b : Fin 8) :
    PlanarPacking.ccwAngle (dir8 a) (dir8 b) = ((b - a : Fin 8).1 : ℝ) * (Real.pi / 4) := by
  have hna : 0 < (dir8NormSq a : ℝ) := by dsimp [dir8NormSq]; split_ifs <;> norm_num
  have hsc : 0 < (dir8Scale a b : ℝ) := by dsimp [dir8Scale]; split_ifs <;> norm_num
  have hst : starRingEnd ℂ (dir8 a) ≠ 0 :=
    fun h ↦ dir8_ne_zero a (by simpa using congrArg (starRingEnd ℂ) h)
  have hdiv : dir8 b / dir8 a =
      (((dir8Scale a b : ℝ) / (dir8NormSq a : ℝ) : ℝ) : ℂ) * dir8 (b - a) := by
    rw [← mul_div_mul_right _ _ hst, dir8_mul_star, dir8_normSq]; push_cast; ring
  have h11 : (1 : ℂ) = ((1 : ℝ) : ℂ) * 1 := by simp
  rw [← PlanarPacking.ccwAngle_eq_of_div_eq (by rw [div_one, hdiv]),
    h11, PlanarPacking.ccwAngle_pos_smul zero_lt_one (div_pos hsc hna), ccwAngle_one_dir8]
private def dir24 (k : Fin 24) : Fin 8 :=
  let (a, b) := dartPair24 k
  if (cubeCoordFin b).1 = (cubeCoordFin a).1 then
    if (cubeCoordFin a).2 < (cubeCoordFin b).2 then 2 else 6
  else if (cubeCoordFin b).2 = (cubeCoordFin a).2 then
    if (cubeCoordFin a).1 < (cubeCoordFin b).1 then 0 else 4
  else if (cubeCoordFin a).1 < (cubeCoordFin b).1 then
    if (cubeCoordFin a).2 < (cubeCoordFin b).2 then 1 else 7
  else if (cubeCoordFin a).2 < (cubeCoordFin b).2 then 3 else 5
private def scale4 (k : Fin 24) : ℕ :=
  let (a, b) := dartPair24 k
  if a.1 < 4 ∧ b.1 < 4 then 4 else if 4 ≤ a.1 ∧ 4 ≤ b.1 then 2 else 1
private lemma scale4_pos (k : Fin 24) : 0 < ((scale4 k : ℝ) / 4) := by
  dsimp [scale4]; split_ifs <;> norm_num
private lemma initVec_cubePoly_eq (d : cubeGraph.Dart) : initVec cubePoly d =
    (((scale4 (cubeDartEquiv d) : ℝ) / 4 : ℝ) : ℂ) * dir8 (dir24 (cubeDartEquiv d)) := by
  rw [initVec_def]; let k := cubeDartEquiv d; have hd := cubeDartEquiv.left_inv d
  have hfst : d.fst = cv (dartPair24 k).1 := congrArg (fun x : cubeGraph.Dart ↦ x.fst) hd.symm
  have hsnd : d.snd = cv (dartPair24 k).2 := congrArg (fun x : cubeGraph.Dart ↦ x.snd) hd.symm
  have hu : 4 * (cubeNu (cv (dartPair24 k).1)).re = ((cubeCoordFin (dartPair24 k).1).1 : ℝ) ∧
      4 * (cubeNu (cv (dartPair24 k).1)).im = ((cubeCoordFin (dartPair24 k).1).2 : ℝ) :=
    cubeNu_re_im (cv (dartPair24 k).1)
  have hv : 4 * (cubeNu (cv (dartPair24 k).2)).re = ((cubeCoordFin (dartPair24 k).2).1 : ℝ) ∧
      4 * (cubeNu (cv (dartPair24 k).2)).im = ((cubeCoordFin (dartPair24 k).2).2 : ℝ) :=
    cubeNu_re_im (cv (dartPair24 k).2)
  have hd8 := dir8_re_im (dir24 k)
  have hreR : ((cubeCoordFin (dartPair24 k).2).1 : ℝ) -
      ((cubeCoordFin (dartPair24 k).1).1 : ℝ) = (scale4 k : ℝ) * (dir8 (dir24 k)).re := by
    rw [hd8.1]; exact_mod_cast (by decide : ∀ j : Fin 24,
      ((cubeCoordFin (dartPair24 j).2).1 : ℤ) - ((cubeCoordFin (dartPair24 j).1).1 : ℤ) =
        (scale4 j : ℤ) * (dir8Coord (dir24 j)).1) k
  have himR : ((cubeCoordFin (dartPair24 k).2).2 : ℝ) -
      ((cubeCoordFin (dartPair24 k).1).2 : ℝ) = (scale4 k : ℝ) * (dir8 (dir24 k)).im := by
    rw [hd8.2]; exact_mod_cast (by decide : ∀ j : Fin 24,
      ((cubeCoordFin (dartPair24 j).2).2 : ℤ) - ((cubeCoordFin (dartPair24 j).1).2 : ℤ) =
        (scale4 j : ℤ) * (dir8Coord (dir24 j)).2) k
  change cubeNu d.snd - cubeNu d.fst = _; rw [hfst, hsnd]; apply Complex.ext
  · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    rw [div_mul_eq_mul_div, ← hreR, ← hu.1, ← hv.1]; ring
  · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero]
    rw [div_mul_eq_mul_div, ← himR, ← hu.2, ← hv.2]; ring
private lemma cube_rot_eq (d : cubeGraph.Dart) :
    cubeDartEquiv (cubePlanarMap.rot d) = rot24 (cubeDartEquiv d) := by
  change cubeDartEquiv (cubeRotPerm d) = _
  rw [cubeRotPerm, Equiv.permCongr_apply, cubeDartEquiv.apply_symm_apply]; rfl
private lemma cube_rotInv_eq (d : cubeGraph.Dart) :
    cubeDartEquiv (cubePlanarMap.rot⁻¹ d) = rot24⁻¹ (cubeDartEquiv d) := by
  apply Equiv.Perm.eq_inv_iff_eq.mpr; rw [← cube_rot_eq, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
private lemma cube_facePerm_eq (d : cubeGraph.Dart) :
    cubePlanarMap.facePerm d = cubeDartEquiv.symm (face24 (cubeDartEquiv d)) := by
  apply cubeDartEquiv.injective; rw [cubeDartEquiv.apply_symm_apply, PlanarMap.facePerm_apply,
    cube_rot_eq]
  have hs : cubeDartEquiv d.symm = symm24 (cubeDartEquiv d) := by
    rw [← cubeGraph.dartSymmPerm_apply, dartSymmPerm_eq_permCongr, Equiv.permCongr_apply,
      cubeDartEquiv.apply_symm_apply]; rfl
  rw [hs, rot24, Equiv.Perm.mul_apply]; exact congrArg face24 (symm24.left_inv _)
private lemma cubeEmbedding_rot_cw :
    ∀ ⦃d d' : cubeGraph.Dart⦄, d'.fst = d.fst → d' ≠ d → d' ≠ cubePlanarMap.rot d →
      PlanarPacking.ccwAngle (initVec cubePoly d) (initVec cubePoly d') <
        PlanarPacking.ccwAngle (initVec cubePoly d) (initVec cubePoly (cubePlanarMap.rot d)) := by
  intro d d' hfst hne1 hne2
  have hd' : d' = cubePlanarMap.rot⁻¹ d := by
    rcases rot_orbit_of_cubic cubeGraph_isCubic cubePlanarMap hfst with h | h | h <;>
      first | exact (hne1 h).elim | exact (hne2 h).elim | exact h
  subst hd'
  rw [initVec_cubePoly_eq, initVec_cubePoly_eq, initVec_cubePoly_eq,
    PlanarPacking.ccwAngle_pos_smul (scale4_pos _) (scale4_pos _),
    PlanarPacking.ccwAngle_pos_smul (scale4_pos _) (scale4_pos _), ccwAngle_dir8, ccwAngle_dir8]
  refine mul_lt_mul_of_pos_right (Nat.cast_lt.mpr ?_) (by positivity)
  rw [cube_rot_eq, cube_rotInv_eq]
  exact (by decide : ∀ k : Fin 24,
    (dir24 (rot24⁻¹ k) - dir24 k).1 < (dir24 (rot24 k) - dir24 k).1) (cubeDartEquiv d)
private lemma cubeEmbedding_outer_facePerm :
    ∀ i : Fin cubeOuter.length,
      cubePlanarMap.facePerm (cycleDart cubeOuter_isSimpleCycle i) =
        cycleDart cubeOuter_isSimpleCycle
          ⟨(i.1 + 1) % cubeOuter.length, Nat.mod_lt _ cubeOuter_isSimpleCycle.length_pos⟩ := by
  intro i; apply cubeDartEquiv.injective
  rw [cube_facePerm_eq, cubeDartEquiv.apply_symm_apply, cycleDart_def, cycleDart_def]
  rcases i with ⟨n, hn⟩; simp only [cubeOuter, List.length_cons, List.length_nil] at hn
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;>
    simp [cubeOuter, cubeDartEquiv, dartIdx24, cubeVertEquiv, face24]

/-- `cubeEmbedding_valid` establishes all `IsSimpleFoamEmbedding` axioms for `Q_3`. -/
theorem cubeEmbedding_valid :
    IsSimpleFoamEmbedding cubeGraph cubePlanarMap cubeOuter cubeNu cubePoly where
  poly_start := cubePoly_start; poly_finish := cubePoly_finish; poly_simple := cubePoly_simple
  poly_symm := cubePoly_symm; outerDrawing := cubeOuter_isOuterCycleDrawing
  outerCurve_eq := cubeOuter_cycleCurve_eq; rot_cw := cubeEmbedding_rot_cw
  outer_facePerm := cubeEmbedding_outer_facePerm
  outer_clockwise := by rw [cubeOuter_cycleShoelace]; norm_num

/-- Concrete `SimpleFoam` witness `cubeSimpleFoam` given by the 3-cube in `[0, 1]^2`. -/
noncomputable def cubeSimpleFoam : SimpleFoam where
  verts := cubeVerts; G := cubeGraph; connected := cubeGraph_connected
  cubic := cubeGraph_isCubic; M := cubePlanarMap; outer := cubeOuter
  ν := cubeNu; poly := cubePoly; valid := cubeEmbedding_valid

/-- Concrete `CombinatorialFoam` witness `cubeCombFoam := cubeSimpleFoam.toCombinatorial`. -/
noncomputable def cubeCombFoam : CombinatorialFoam := cubeSimpleFoam.toCombinatorial

/-- Membership helper for `cubeCombFoam.verts`. -/
theorem mem_cubeCombFoam_verts {n : ℕ} (hn : n < 8) : n ∈ cubeCombFoam.verts := by
  simpa [cubeCombFoam, cubeSimpleFoam, cubeVerts] using hn

end CubePlanarMap

/-! ### 4. Face Counts, Face Sizes, and Rupturability Witnesses -/

section CubeWitnesses

private abbrev cd (k : Fin 24) : cubeCombFoam.G.Dart := cubeDartEquiv.symm k
private noncomputable def cface (k : Fin 24) : FaceId cubeCombFoam.M := Quotient.mk _ (cd k)
private def cubeFaceOfDart (d : cubeGraph.Dart) : Fin 6 := ⟨(cubeDartEquiv d).1 / 4, by omega⟩
private lemma cubeFaceOfDart_symm (k : Fin 24) : cubeFaceOfDart (cd k) = ⟨k.1 / 4, by omega⟩ :=
  Fin.ext (by change (cubeDartEquiv (cd k)).1 / 4 = _; rw [cubeDartEquiv.apply_symm_apply])
private lemma cube_sameFace_iff (d₁ d₂ : cubeGraph.Dart) :
    cubePlanarMap.SameFace d₁ d₂ ↔ cubeFaceOfDart d₁ = cubeFaceOfDart d₂ := by
  have hfp : cubePlanarMap.facePerm = cubeDartEquiv.symm.permCongr face24 :=
    Equiv.ext cube_facePerm_eq
  change cubePlanarMap.facePerm.SameCycle d₁ d₂ ↔ _
  rw [hfp, permCongr_sameCycle_iff, Equiv.symm_symm]
  have hinv : ∀ k : Fin 24, (face24 k).1 / 4 = k.1 / 4 := fun k ↦ by dsimp [face24]; omega
  constructor
  · rintro ⟨m, hm⟩; apply Fin.ext; change (cubeDartEquiv d₁).1 / 4 = (cubeDartEquiv d₂).1 / 4
    rw [← hm, zpow_inv_of_step face24 (fun k ↦ k.1 / 4) hinv]
  · intro hid; have h1 := face24_sameCycle_rep (cubeDartEquiv d₁)
    have hq : (cubeDartEquiv d₁).1 / 4 = (cubeDartEquiv d₂).1 / 4 := congrArg Fin.val hid
    rw [show (⟨((cubeDartEquiv d₁).1 / 4) * 4, by omega⟩ : Fin 24) =
        ⟨((cubeDartEquiv d₂).1 / 4) * 4, by omega⟩ from Fin.ext (by dsimp; omega)] at h1
    exact h1.symm.trans (face24_sameCycle_rep (cubeDartEquiv d₂))
private lemma cube_faceSize_eq_four_all (f : FaceId cubePlanarMap) :
    faceSize cubePlanarMap f = 4 := by
  classical
  have _ : Finite cubeGraph.Dart := cubePlanarMap.finite_dart
  have _ : Fintype cubeGraph.Dart := Fintype.ofEquiv (Fin 24) cubeDartEquiv.symm
  induction f using Quotient.inductionOn with | _ d =>
  rw [faceSize_eq_card_sameFace cubePlanarMap d]; let q := (cubeDartEquiv d).1 / 4
  refine Finset.card_bij
    (fun d' _ ↦ (⟨(cubeDartEquiv d').1 % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4))
    (fun _ _ ↦ Finset.mem_univ _) (fun d₁ hd₁ d₂ hd₂ heq ↦ ?_) (fun m _ ↦ ?_)
  · rw [Finset.mem_filter] at hd₁ hd₂
    have h1 := congrArg Fin.val ((cube_sameFace_iff d d₁).mp hd₁.2).symm
    have h2 := congrArg Fin.val ((cube_sameFace_iff d d₂).mp hd₂.2).symm
    have hmod : (cubeDartEquiv d₁).1 % 4 = (cubeDartEquiv d₂).1 % 4 := congrArg Fin.val heq
    apply cubeDartEquiv.injective; apply Fin.ext; change _ / 4 = _ at h1 h2; omega
  · let k : Fin 24 := ⟨q * 4 + m.1, by have := (cubeDartEquiv d).2; omega⟩
    refine ⟨cd k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cube_sameFace_iff _ _).mpr ?_⟩, ?_⟩
    · apply Fin.ext; rw [cubeFaceOfDart_symm]; change (cubeDartEquiv d).1 / 4 = _; dsimp [k]; omega
    · apply Fin.ext; rw [cubeDartEquiv.apply_symm_apply]; dsimp [k]; omega

/-- `cubeCombFoam` has exactly `5` inner faces. -/
theorem cube_innerFaces_card : cubeCombFoam.innerFaces.card = 5 := by
  classical
  let φ : FaceId cubePlanarMap → Fin 6 :=
    Quotient.lift cubeFaceOfDart fun _ _ h ↦ (cube_sameFace_iff _ _).mp h
  have hbij : Bijective φ := ⟨fun q₁ q₂ h ↦ by
      induction q₁ using Quotient.inductionOn with | _ d₁ =>
      induction q₂ using Quotient.inductionOn with | _ d₂ =>
      exact Quotient.sound ((cube_sameFace_iff d₁ d₂).mpr h),
    fun f ↦ ⟨Quotient.mk _ (cd ⟨f.1 * 4, by omega⟩), Fin.ext (by
      change (cubeFaceOfDart (cd ⟨f.1 * 4, by omega⟩)).1 = f.1
      rw [cubeFaceOfDart_symm]; dsimp; omega)⟩⟩
  have hcard : Nat.card (FaceId cubeCombFoam.M) = 6 := by
    change Nat.card (FaceId cubePlanarMap) = 6
    rw [Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_fin]
  have _ : Finite cubeCombFoam.G.Dart := cubeCombFoam.M.finite_dart
  have _ : Finite (FaceId cubeCombFoam.M) := Finite.of_surjective _ Quotient.exists_rep
  have heq : cubeCombFoam.innerFaces = Finset.univ.erase cubeCombFoam.outerFace := by
    ext f; simp [CombinatorialFoam.mem_innerFaces_iff]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_eq_nat_card, hcard]

/-- Every inner face of `cubeCombFoam` is a `4`-gon. -/
theorem cube_faceSize_eq_four :
    ∀ f ∈ cubeCombFoam.innerFaces, faceSize cubeCombFoam.M f = 4 :=
  fun f _ ↦ cube_faceSize_eq_four_all f

private lemma cface_mem_innerFaces_iff (k : Fin 24) :
    cface k ∈ cubeCombFoam.innerFaces ↔ k.1 / 4 ≠ 0 := by
  have houter : cubeCombFoam.outerFace = cface 0 := congrArg (Quotient.mk _) (Dart.ext _ _ rfl)
  rw [CombinatorialFoam.mem_innerFaces_iff, ne_eq, houter, cface, cface, Quotient.eq]
  change ¬ cubePlanarMap.SameFace (cd k) (cd 0) ↔ _
  rw [cube_sameFace_iff, cubeFaceOfDart_symm, cubeFaceOfDart_symm]
  exact ⟨fun h h0 ↦ h (Fin.ext h0), fun h he ↦ h (congrArg Fin.val he)⟩
private lemma cface_ne {a b : Fin 24} (h : a.1 / 4 ≠ b.1 / 4) : cface a ≠ cface b :=
  fun hq ↦ h (by
    have := (cube_sameFace_iff (cd a) (cd b)).mp (Quotient.exact hq)
    rw [cubeFaceOfDart_symm, cubeFaceOfDart_symm] at this; exact congrArg Fin.val this)
private lemma dart_symm_eq24 (k : Fin 24) : (cd k).symm = cd (symm24 k) :=
  cubeDartEquiv.injective (by
    change cubeDartEquiv (cubeGraph.dartSymmPerm (cd k)) = _
    rw [dartSymmPerm_eq_permCongr, Equiv.permCongr_apply, Equiv.symm_symm]
    dsimp [cd]; simp only [cubeDartEquiv.apply_symm_apply])
private lemma cube_rot_symm (k : Fin 24) : cubeCombFoam.M.rot (cd k) = cd (rot24 k) :=
  cubeDartEquiv.injective (by
    change cubeDartEquiv (cubePlanarMap.rot (cd k)) = _
    rw [cube_rot_eq, cubeDartEquiv.apply_symm_apply, cubeDartEquiv.apply_symm_apply])
private lemma cube_rotInv_symm (k : Fin 24) : cubeCombFoam.M.rot⁻¹ (cd k) = cd (rot24⁻¹ k) :=
  cubeDartEquiv.injective (by
    change cubeDartEquiv (cubePlanarMap.rot⁻¹ (cd k)) = _
    rw [cube_rotInv_eq, cubeDartEquiv.apply_symm_apply, cubeDartEquiv.apply_symm_apply])
private lemma cube_edgeNeighbors_subset (k : Fin 24) {f : FaceId cubeCombFoam.M}
    (hf : f ∈ edgeNeighbors cubeCombFoam s((cd k).fst, (cd k).snd)) :
    f = cface k ∨ f = cface (symm24 k) := by
  rw [mem_edgeNeighbors_iff] at hf; rcases hf.2 with ⟨d', hd', rfl⟩
  rcases Sym2.eq_iff.mp hd' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact congrArg (Quotient.mk _) (Dart.ext _ _ (Prod.ext h1 h2))
  · right; rw [cface, ← dart_symm_eq24]
    exact congrArg (Quotient.mk _) (Dart.ext _ _ (Prod.ext h1 h2))
private lemma cube_vertexNeighbor_eq {d₀ d' : cubeCombFoam.G.Dart}
    (hfst : d'.symm.fst = d₀.fst) (hd'_fst : d'.fst ∉ s(d₀.fst, d₀.snd))
    (hfp : (cubeCombFoam.M.facePerm d').snd ∉ s(d₀.fst, d₀.snd)) :
    d' = (cubeCombFoam.M.rot d₀).symm := by
  rcases rot_orbit_of_cubic cubeCombFoam.cubic cubeCombFoam.M hfst with h | h | h
  · exact (hd'_fst (by
      rw [show d' = d₀.symm by simpa using congrArg Dart.symm h]; exact Sym2.mem_mk_right _ _)).elim
  · simpa using congrArg Dart.symm h
  · have hr : cubeCombFoam.M.rot d'.symm = d₀ := by simpa using congrArg cubeCombFoam.M.rot h
    exact (hfp (by
      change (cubeCombFoam.M.rot d'.symm).snd ∈ _; rw [hr]; exact Sym2.mem_mk_right _ _)).elim
private lemma cube_vertexNeighbors_subset (k : Fin 24) {f : FaceId cubeCombFoam.M}
    (hf : f ∈ vertexNeighbors cubeCombFoam s((cd k).fst, (cd k).snd)) :
    f = cface (symm24 (rot24 k)) ∨ f = cface (symm24 (rot24 (symm24 k))) := by
  rw [mem_vertexNeighbors_iff] at hf; rcases hf.2 with ⟨d', hd'_snd, hd'_fst, hfp, rfl⟩
  rcases Sym2.mem_iff.mp hd'_snd with hfst | hsnd
  · rw [cube_vertexNeighbor_eq hfst hd'_fst hfp, cube_rot_symm, dart_symm_eq24]; left; rfl
  · rw [Sym2.eq_swap] at hd'_fst hfp
    rw [cube_vertexNeighbor_eq (d₀ := (cd k).symm) hsnd hd'_fst hfp,
      dart_symm_eq24, cube_rot_symm, dart_symm_eq24]; right; rfl
private lemma cube_isBoundaryVertex_iff (v : cubeCombFoam.verts) :
    cubeCombFoam.isBoundaryVertex v ↔ (cubeVertEquiv v).1 < 4 :=
  (fun i : Fin 8 ↦ by fin_cases i <;> simp [cubeOuter] : ∀ i, cv i ∈ cubeOuter ↔ i.1 < 4)
    (cubeVertEquiv v)
private lemma cubeCombFoam_adj_cv {a b : Fin 8} :
    cubeCombFoam.G.Adj (cv a) (cv b) ↔ cubeAdjFin a b = true := Iff.rfl
private lemma cube_isRupturable_of_fin24 (k : Fin 24)
    (htyp : IsTypicalEdge cubeCombFoam s((cd k).fst, (cd k).snd))
    (hne : (edgeNeighbors cubeCombFoam s((cd k).fst, (cd k).snd)).Nonempty)
    (h1 : cubeAdjFin (dartPair24 (rot24⁻¹ k)).2 (dartPair24 (rot24 k)).2 = false)
    (h2 : cubeAdjFin (dartPair24 (rot24 (symm24 k))).2
      (dartPair24 (rot24⁻¹ (symm24 k))).2 = false)
    (h3 : s((dartPair24 (rot24⁻¹ k)).2, (dartPair24 (rot24 k)).2) ≠
      s((dartPair24 (rot24 (symm24 k))).2, (dartPair24 (rot24⁻¹ (symm24 k))).2))
    (h4 : ¬ ((dartPair24 k).1.1 < 4 ∧ (dartPair24 k).2.1 < 4)) :
    IsRupturable cubeCombFoam s((cd k).fst, (cd k).snd) := by
  classical
  have hu1 : u1OfDart cubeCombFoam.M (cd k) = cv (dartPair24 (rot24⁻¹ k)).2 := by
    change (cubeCombFoam.M.rot⁻¹ (cd k)).snd = _; rw [cube_rotInv_symm]; rfl
  have hu2 : u2OfDart cubeCombFoam.M (cd k) = cv (dartPair24 (rot24 k)).2 := by
    change (cubeCombFoam.M.rot (cd k)).snd = _; rw [cube_rot_symm]; rfl
  have hv1 : v1OfDart cubeCombFoam.M (cd k) = cv (dartPair24 (rot24 (symm24 k))).2 := by
    change (cubeCombFoam.M.rot (cd k).symm).snd = _; rw [dart_symm_eq24, cube_rot_symm]; rfl
  have hv2 : v2OfDart cubeCombFoam.M (cd k) = cv (dartPair24 (rot24⁻¹ (symm24 k))).2 := by
    change (cubeCombFoam.M.rot⁻¹ (cd k).symm).snd = _; rw [dart_symm_eq24, cube_rotInv_symm]; rfl
  have hnu : ¬ cubeCombFoam.G.Adj (u1OfDart cubeCombFoam.M (cd k))
      (u2OfDart cubeCombFoam.M (cd k)) := by
    rw [hu1, hu2, cubeCombFoam_adj_cv]; exact fun ha ↦ Bool.false_ne_true (h1.symm.trans ha)
  have hnv : ¬ cubeCombFoam.G.Adj (v1OfDart cubeCombFoam.M (cd k))
      (v2OfDart cubeCombFoam.M (cd k)) := by
    rw [hv1, hv2, cubeCombFoam_adj_cv]; exact fun ha ↦ Bool.false_ne_true (h2.symm.trans ha)
  have hsep : s(u1OfDart cubeCombFoam.M (cd k), u2OfDart cubeCombFoam.M (cd k)) ≠
      s(v1OfDart cubeCombFoam.M (cd k), v2OfDart cubeCombFoam.M (cd k)) := by
    rw [hu1, hu2, hv1, hv2]; exact fun heq ↦ h3 (congrArg (Sym2.map cubeVertEquiv) heq)
  have hlen : 3 + (if cubeCombFoam.isBoundaryVertex (cd k).fst then 1 else 0) +
      (if cubeCombFoam.isBoundaryVertex (cd k).snd then 1 else 0) ≤ cubeCombFoam.outer.length := by
    change _ ≤ cubeOuter.length; rw [cube_isBoundaryVertex_iff, cube_isBoundaryVertex_iff]
    split_ifs with ha hb <;> first | exact (h4 ⟨ha, hb⟩).elim | simp [cubeOuter]
  refine ⟨htyp, fun f _ ↦ le_of_eq (cube_faceSize_eq_four_all f).symm,
    let ⟨f, hf⟩ := hne; ⟨f, hf, le_of_eq (cube_faceSize_eq_four_all f).symm⟩, fun d' hd' ↦ ?_⟩
  rcases Sym2.eq_iff.mp hd' with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [show d' = cd k from Dart.ext _ _ (Prod.ext ha hb)]; exact ⟨hnu, hnv, hsep, hlen⟩
  · rw [show d' = (cd k).symm from Dart.ext _ _ (Prod.ext ha hb)]
    refine ⟨fun ha' ↦ hnv ha'.symm, fun ha' ↦ hnu ha'.symm, ?_, ?_⟩
    · change s(v2OfDart cubeCombFoam.M (cd k), v1OfDart cubeCombFoam.M (cd k)) ≠
        s(u2OfDart cubeCombFoam.M (cd k), u1OfDart cubeCombFoam.M (cd k))
      rw [Sym2.eq_swap, Sym2.eq_swap (a := u2OfDart _ _)]; exact hsep.symm
    · have hs : (cd k).symm.fst = (cd k).snd ∧ (cd k).symm.snd = (cd k).fst := ⟨rfl, rfl⟩
      rw [hs.1, hs.2]; omega
private lemma cube_mem_edgeNeighbors24 (k j : Fin 24) (hj : j.1 / 4 ≠ 0)
    (h : s((cd j).fst, (cd j).snd) = s((cd k).fst, (cd k).snd)) :
    cface j ∈ edgeNeighbors cubeCombFoam s((cd k).fst, (cd k).snd) :=
  (mem_edgeNeighbors_iff _ _ _).mpr ⟨(cface_mem_innerFaces_iff j).mpr hj, cd j, h, rfl⟩
private lemma cube_edgeNeighbors_pair (k : Fin 24) (h1 : k.1 / 4 ≠ 0)
    (h2 : (symm24 k).1 / 4 ≠ 0) [DecidableEq (FaceId cubeCombFoam.M)] :
    edgeNeighbors cubeCombFoam s((cd k).fst, (cd k).snd) = {cface k, cface (symm24 k)} := by
  have hE1 := cube_mem_edgeNeighbors24 k k h1 rfl
  have hE2 := cube_mem_edgeNeighbors24 k (symm24 k) h2 (dart_symm_eq24 k ▸ Sym2.eq_swap)
  refine Finset.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx <;>
      [exact hE1; exact (Finset.mem_singleton.mp hx) ▸ hE2])
  rcases cube_edgeNeighbors_subset k hx with rfl | rfl <;> simp
private lemma cube_mem_vertexNeighbors24 (k j : Fin 24) (hj : j.1 / 4 ≠ 0)
    (hsnd : (cd j).snd ∈ s((cd k).fst, (cd k).snd))
    (hfst1 : (dartPair24 j).1 ≠ (dartPair24 k).1) (hfst2 : (dartPair24 j).1 ≠ (dartPair24 k).2)
    (hfp1 : (dartPair24 (face24 j)).2 ≠ (dartPair24 k).1)
    (hfp2 : (dartPair24 (face24 j)).2 ≠ (dartPair24 k).2) :
    cface j ∈ vertexNeighbors cubeCombFoam s((cd k).fst, (cd k).snd) := by
  have hfp_snd : (cubeCombFoam.M.facePerm (cd j)).snd = cv (dartPair24 (face24 j)).2 := by
    change (cubePlanarMap.facePerm (cubeDartEquiv.symm j)).snd = _
    rw [cube_facePerm_eq, cubeDartEquiv.apply_symm_apply]; rfl
  refine (mem_vertexNeighbors_iff _ _ _).mpr
    ⟨(cface_mem_innerFaces_iff j).mpr hj, cd j, hsnd, ?_, ?_, rfl⟩
  · intro hm; rcases Sym2.mem_iff.mp hm with h | h <;>
      [exact hfst1 (congrArg cubeVertEquiv h); exact hfst2 (congrArg cubeVertEquiv h)]
  · rw [hfp_snd]; intro hm; rcases Sym2.mem_iff.mp hm with h | h <;>
      [exact hfp1 (congrArg cubeVertEquiv h); exact hfp2 (congrArg cubeVertEquiv h)]

/-- Positive witness: interior edge `s(4, 5)` of `cubeCombFoam` is a typical interior edge and is
rupturable. -/
theorem cube_interior_edge_rupturable :
    IsTypicalInteriorEdge cubeCombFoam s(⟨4, mem_cubeCombFoam_verts (by decide)⟩,
      ⟨5, mem_cubeCombFoam_verts (by decide)⟩) ∧
    IsRupturable cubeCombFoam s(⟨4, mem_cubeCombFoam_verts (by decide)⟩,
      ⟨5, mem_cubeCombFoam_verts (by decide)⟩) := by
  classical
  let d := cd 4
  have hEdge := cube_edgeNeighbors_pair 4 (by decide) (by decide)
  have hV1 := cube_mem_vertexNeighbors24 4 21 (by decide) (Sym2.mem_mk_left _ _)
    (by decide) (by decide) (by decide) (by decide)
  have hV2 := cube_mem_vertexNeighbors24 4 14 (by decide) (Sym2.mem_mk_right _ _)
    (by decide) (by decide) (by decide) (by decide)
  have hVert : vertexNeighbors cubeCombFoam s(d.fst, d.snd) = {cface 21, cface 14} := by
    refine Finset.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx <;>
        [exact hV1; exact (Finset.mem_singleton.mp hx) ▸ hV2])
    rcases cube_vertexNeighbors_subset 4 hx with rfl | rfl
    · rw [show symm24 (rot24 4) = 21 by decide]; simp
    · rw [show symm24 (rot24 (symm24 4)) = 14 by decide]; simp
  have hcard : (allNeighbors cubeCombFoam s(d.fst, d.snd)).card = 4 := by
    rw [allNeighbors_eq_union, hEdge, hVert,
      show ({cface 4, cface (symm24 4)} ∪ {cface 21, cface 14} : Finset _) =
        {cface 4, cface (symm24 4), cface 21, cface 14} by ext x; simp; tauto,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    · exact cface_ne (by decide)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨cface_ne (by decide), cface_ne (by decide)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨cface_ne (by decide), cface_ne (by decide), cface_ne (by decide)⟩
  have hnb : ¬ cubeCombFoam.isBoundaryVertex d.fst ∧ ¬ cubeCombFoam.isBoundaryVertex d.snd := by
    rw [cube_isBoundaryVertex_iff, cube_isBoundaryVertex_iff]; decide
  have htyp : IsTypicalInteriorEdge cubeCombFoam s(d.fst, d.snd) := ⟨d, rfl, hnb.1, hnb.2, hcard⟩
  exact ⟨htyp, cube_isRupturable_of_fin24 4 (Or.inl htyp) (by rw [hEdge]; simp)
    (by decide) (by decide) (by decide) (by decide)⟩

/-- Positive witness: `rupturableEdges cubeCombFoam` is nonempty. -/
theorem cube_rupturableEdges_nonempty : (rupturableEdges cubeCombFoam).Nonempty := by
  refine ⟨s(⟨4, mem_cubeCombFoam_verts (by decide)⟩, ⟨5, mem_cubeCombFoam_verts (by decide)⟩), ?_⟩
  rw [mem_rupturableEdges_iff]
  exact ⟨cubeAdj_cv (a := 4) (b := 5) rfl, cube_interior_edge_rupturable.2⟩

/-- Positive witness: boundary spoke `s(0, 4)` (having exactly `1` endpoint on `∂S`) is a
typical boundary edge and is rupturable. -/
theorem cube_boundary_edge_rupturable :
    IsTypicalBoundaryEdge cubeCombFoam s(⟨0, mem_cubeCombFoam_verts (by decide)⟩,
      ⟨4, mem_cubeCombFoam_verts (by decide)⟩) ∧
    IsRupturable cubeCombFoam s(⟨0, mem_cubeCombFoam_verts (by decide)⟩,
      ⟨4, mem_cubeCombFoam_verts (by decide)⟩) := by
  classical
  let d := cd 21
  have hEdge := cube_edgeNeighbors_pair 21 (by decide) (by decide)
  have hEcard : (edgeNeighbors cubeCombFoam s(d.fst, d.snd)).card = 2 := by
    rw [hEdge, Finset.card_pair]; exact cface_ne (by decide)
  have hV2 := cube_mem_vertexNeighbors24 21 7 (by decide) (Sym2.mem_mk_right _ _)
    (by decide) (by decide) (by decide) (by decide)
  have hVert : vertexNeighbors cubeCombFoam s(d.fst, d.snd) = {cface 7} := by
    refine Finset.Subset.antisymm (fun x hx ↦ ?_) (Finset.singleton_subset_iff.mpr hV2)
    rcases cube_vertexNeighbors_subset 21 hx with rfl | rfl
    · rw [show symm24 (rot24 21) = 3 by decide] at hx
      exact ((cface_mem_innerFaces_iff 3).not.mpr (by decide)
        ((mem_vertexNeighbors_iff _ _ _).mp hx).1).elim
    · rw [show symm24 (rot24 (symm24 21)) = 7 by decide]; simp
  have hdisj : Disjoint (edgeNeighbors cubeCombFoam s(d.fst, d.snd))
      (vertexNeighbors cubeCombFoam s(d.fst, d.snd)) := by
    rw [hEdge, hVert, Finset.disjoint_singleton_right]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨cface_ne (by decide), cface_ne (by decide)⟩
  have hbd : cubeCombFoam.isBoundaryVertex d.fst ≠ cubeCombFoam.isBoundaryVertex d.snd := by
    rw [cube_isBoundaryVertex_iff, cube_isBoundaryVertex_iff]; decide
  have htyp : IsTypicalBoundaryEdge cubeCombFoam s(d.fst, d.snd) :=
    ⟨d, rfl, Or.inl ⟨hbd, hEcard, by rw [hVert, Finset.card_singleton], hdisj⟩⟩
  exact ⟨htyp, cube_isRupturable_of_fin24 21 (Or.inr htyp) (by rw [hEdge]; simp)
    (by decide) (by decide) (by decide) (by decide)⟩

/-- Negative witness: wall edge `s(0, 1)` along `∂S` has only `1` edge neighbor, hence is neither a
typical edge nor rupturable. -/
theorem cube_wall_edge_not_rupturable :
    (edgeNeighbors cubeCombFoam s(⟨0, mem_cubeCombFoam_verts (by decide)⟩,
      ⟨1, mem_cubeCombFoam_verts (by decide)⟩)).card = 1 ∧
    ¬ IsTypicalEdge cubeCombFoam s(⟨0, mem_cubeCombFoam_verts (by decide)⟩,
      ⟨1, mem_cubeCombFoam_verts (by decide)⟩) ∧
    ¬ IsRupturable cubeCombFoam s(⟨0, mem_cubeCombFoam_verts (by decide)⟩,
      ⟨1, mem_cubeCombFoam_verts (by decide)⟩) := by
  classical
  let d := cd 8
  have hEdge : edgeNeighbors cubeCombFoam s(d.fst, d.snd) = {cface 8} := by
    refine Finset.Subset.antisymm (fun x hx ↦ ?_)
      (Finset.singleton_subset_iff.mpr (cube_mem_edgeNeighbors24 8 8 (by decide) rfl))
    rcases cube_edgeNeighbors_subset 8 hx with rfl | rfl
    · exact Finset.mem_singleton_self _
    · exact ((cface_mem_innerFaces_iff (symm24 8)).not.mpr (by decide)
        ((mem_edgeNeighbors_iff _ _ _).mp hx).1).elim
  have hcard : (edgeNeighbors cubeCombFoam s(d.fst, d.snd)).card = 1 := by
    rw [hEdge, Finset.card_singleton]
  have hnot_typ : ¬ IsTypicalEdge cubeCombFoam s(d.fst, d.snd) := by
    rintro (⟨d', hd', hd'1, hd'2, -⟩ | ⟨_, _, hcases⟩)
    · rcases Sym2.mem_iff.mp (hd' ▸ Sym2.mem_mk_left d.fst d.snd) with h | h
      · exact hd'1 (by rw [← h, cube_isBoundaryVertex_iff]; decide)
      · exact hd'2 (by rw [← h, cube_isBoundaryVertex_iff]; decide)
    · rcases hcases with ⟨-, hc, -, -⟩ | ⟨-, -, hc, -⟩ <;> omega
  exact ⟨hcard, hnot_typ, fun hr ↦ hnot_typ hr.1⟩

end CubeWitnesses

end Papers.arxiv_2101_00966
