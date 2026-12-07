module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shai Haran,
"Meditations on the Farey Fractal", arXiv:2105.14537 (v2),
https://arxiv.org/abs/2105.14537. Original paper copyright (c) 2021 Shai Haran,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See Papers/arxiv_2105_14537/README.md for full attribution. -/

public import PaperLib.NumberTheory.Farey.Sequence
public import Papers.arxiv_2105_14537.ArithmeticIntro
public import Papers.arxiv_2105_14537.TriangleIdeals

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-!
# Equidistribution, Farey Potentials, Franel--Landau Criteria, and Partial Ideals

Formalization of Section 10 (`fib.tex:3568-3724`, (10.1)--(10.12) and the
old-vertex spacing bounds) of Shai Haran, *Meditations on the Farey Fractal* (`arXiv:2105.14537v2`).

## Main declarations

- `Papers.arxiv_2105_14537.potentialEdge`, `potentialH`,
  `sum_zipWith_potentialEdge_eq_potentialH`, `sum_potentialEdge_idealSet`: potentials & integrals.
- `Papers.arxiv_2105_14537.idealRatio`, `deltaP`, `sq_deltaP_one_le`: ratio & discrepancy.
- `Papers.arxiv_2105_14537.posRatBoundedIdeal`,
  `posRatBoundedIdealVertexOrderIsoFareyFinset`, `riemannHypothesis_of_deltaP_one_isBigO`,
  `riemannHypothesis_of_deltaP_two_isBigO`: `Rat.fareyFinset` bridge, Landau, and Franel.
- `Papers.arxiv_2105_14537.PartialIdeal`, `IdealSet.toPartialIdeal`, `IdealSet.shiftToEdge`,
  `PartialIdeal.exists_idealSet_shiftToEdge`, `PartialIdeal.insertMediants`,
  `PartialIdeal.deltaP_insertMediants_le`, `PartialIdeal.append`,
  `PartialIdeal.abs_deltaP_append_sub_le`, `PartialIdeal.concat`,
  `PartialIdeal.abs_deltaP_concat_sub_sum_le`: partial $\lideal$-sets, shifts, mediants, concat.
- `Papers.arxiv_2105_14537.posRatBoundedIdeal_vertex_one`, `posRatBoundedIdeal_vertex_two`,
  `not_mem_posRatBoundedIdeal_R_one`, `posRatBoundedIdeal_posFin_spacing`,
  `posRatBoundedIdeal_negFin_spacing`: old-vertex spacing bounds.

## Source correspondence

- Equations (10.1)--(10.5): `potentialEdge`, `potentialEdge_add_mediant`,
  `potentialEdge_lowerVertex_upperVertex`, `potentialH`,
  `potentialH_sub_potentialH_of_isFareyEdge`, `sum_zipWith_potentialEdge_eq_potentialH`,
  `sum_potentialEdge_idealSet`.
- Equations (10.6)--(10.7): `idealRatio`, `deltaP`, `sq_deltaP_one_le`.
- Equations (10.8)--(10.9): `posRatBoundedIdeal`, `posRatBoundedIdeal_m_eq_fareyCard`,
  `potentialH_posRatBoundedIdeal_vertex_eq_fareyElem`, `deltaP_posRatBoundedIdeal_eq_fareyElem`,
  `abs_mertensNat_le_two_pi_mul_deltaP_one`, `riemannHypothesis_of_deltaP_one_isBigO`,
  `riemannHypothesis_of_deltaP_two_isBigO`.
- Equations (10.10)--(10.12): `PartialIdeal`, `PartialIdeal.deltaP`,
  `PartialIdeal.realLength`, `IdealSet.toPartialIdeal`, `IdealSet.deltaP_toPartialIdeal`,
  `IdealSet.shiftToEdge`, `PartialIdeal.exists_idealSet_shiftToEdge`,
  `PartialIdeal.insertMediants`, `PartialIdeal.deltaP_insertMediants_le`, `PartialIdeal.append`,
  `PartialIdeal.abs_deltaP_append_sub_le`, `PartialIdeal.concat`,
  `PartialIdeal.abs_deltaP_concat_sub_sum_le`.
- `fib.tex:3712-3724`: `posRatBoundedIdeal_vertex_one`, `posRatBoundedIdeal_vertex_two`,
  `not_mem_posRatBoundedIdeal_R_one`, `posRatBoundedIdeal_posFin_spacing`,
  `posRatBoundedIdeal_negFin_spacing`.

## Formalization Notes

- **Off-by-one shift in the $v = \underline{0}$ spacing example (`arXiv:2105.14537v2`,
  `fib.tex:3720-3722`)**: `fib.tex:3720` writes $c_1 = (R, 1)$ and $c_2 = (R - 1, 1)$ for
  $c_R = \{(x, y) \in \underline{\mathbb{Q}}^+ \mid x + y \le R\}$, but $|(R, 1)|_1 = R + 1 > R$
  (`not_mem_posRatBoundedIdeal_R_one`); the actual vertices are $c_1 = (R - 1, 1)$ with gap $1 / R$
  (`posRatBoundedIdeal_vertex_one`) and $c_2 = (R - 2, 1)$ with gap $1 / ((R - 1) R)$
  (`posRatBoundedIdeal_vertex_two`).
-/

public section

namespace Papers.arxiv_2105_14537

/-! ### Part 1: Edge Potential $h$, Vertex Potential $H$, and Path Integrals -/

/-- Exact edge potential $h(u, w) = 1 / (|u|_1 \cdot |w|_1)$ ((10.1)). -/
@[expose]
noncomputable def potentialEdge (u w : FareyVertex) : ℝ := 1 / ((u.l1Norm : ℝ) * (w.l1Norm : ℝ))

lemma potentialEdge_pos (u w : FareyVertex) : 0 < potentialEdge u w := div_pos one_pos
  (mul_pos (by exact_mod_cast u.one_le_l1Norm) (by exact_mod_cast w.one_le_l1Norm))
lemma potentialEdge_nonneg (u w : FareyVertex) : 0 ≤ potentialEdge u w := (potentialEdge_pos u w).le
lemma potentialEdge_le_one (u w : FareyVertex) : potentialEdge u w ≤ 1 := by
  have h : (1 : ℝ) ≤ (u.l1Norm : ℝ) * (w.l1Norm : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos u.one_le_l1Norm w.one_le_l1Norm)
  rw [potentialEdge, div_le_one (by positivity)]; exact h
lemma potentialEdge_mem_Icc (u w : FareyVertex) : potentialEdge u w ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨potentialEdge_nonneg u w, potentialEdge_le_one u w⟩
@[simp, grind =] lemma potentialEdge_zero_infty :
    potentialEdge FareyVertex.zero FareyVertex.infty = 1 := by simp [potentialEdge]

/-- Exactness of $h$ on any Farey triangle ((10.2)). -/
theorem potentialEdge_add_mediant {u w : FareyVertex} (h : IsFareyEdge u w) :
    potentialEdge u w =
      potentialEdge u (h.mediant : FareyVertex) + potentialEdge (h.mediant : FareyVertex) w := by
  have hu : (0 : ℝ) < u.l1Norm := by exact_mod_cast u.one_le_l1Norm
  have hw : (0 : ℝ) < w.l1Norm := by exact_mod_cast w.one_le_l1Norm
  have hm : ((h.mediant : FareyVertex).l1Norm : ℝ) = u.l1Norm + w.l1Norm := by
    simp [FareyVertex.l1Norm_def, IsFareyEdge.mediant_x, IsFareyEdge.mediant_y]; ring
  simp only [potentialEdge, hm]; field_simp; ring

/-- Exactness of $h$ on $\Delta_v$: $h(v_-, v_+) = h(v_-, v) + h(v, v_+)$ ((10.2)). -/
theorem potentialEdge_lowerVertex_upperVertex (v : PosRatPair) :
    potentialEdge v.lowerVertex v.upperVertex = potentialEdge v.lowerVertex (v : FareyVertex) +
      potentialEdge (v : FareyVertex) v.upperVertex := by
  simpa [PosRatPair.mediant_isFareyEdge_lower_upper] using
    potentialEdge_add_mediant v.isFareyEdge_lower_upper

/-- Rational potential $H_{\mathbb{Q}}(x, y) = y / (x + y) \in \mathbb{Q}$ on $\mathcal{G}_0$. -/
@[expose] def FareyVertex.potentialRat (v : FareyVertex) : ℚ := (v.y : ℚ) / ((v.x : ℚ) + (v.y : ℚ))
@[simp, grind =] lemma FareyVertex.potentialRat_zero : FareyVertex.zero.potentialRat = 0 := by
  simp [potentialRat]
@[simp, grind =] lemma FareyVertex.potentialRat_infty : FareyVertex.infty.potentialRat = 1 := by
  simp [potentialRat]
lemma FareyVertex.potentialRat_sub (u w : FareyVertex) :
    w.potentialRat - u.potentialRat = (u.det w : ℚ) / ((u.l1Norm : ℚ) * (w.l1Norm : ℚ)) := by
  have hu : (0 : ℚ) < u.l1Norm := by exact_mod_cast u.one_le_l1Norm
  have hw : (0 : ℚ) < w.l1Norm := by exact_mod_cast w.one_le_l1Norm
  rw [potentialRat, potentialRat, FareyVertex.det_def]
  simp only [FareyVertex.l1Norm_def, Nat.cast_add] at hu hw ⊢; field_simp; push_cast; ring
lemma FareyVertex.strictMono_potentialRat : StrictMono FareyVertex.potentialRat := fun u w h ↦ by
  have hdet : (0 : ℚ) < u.det w := by exact_mod_cast FareyVertex.lt_iff_det_pos.mp h
  rw [← sub_pos, FareyVertex.potentialRat_sub]
  exact div_pos hdet
    (mul_pos (by exact_mod_cast u.one_le_l1Norm) (by exact_mod_cast w.one_le_l1Norm))

/-- Potential function $H(x, y) = y / (x + y) \in [0, 1]$ on $\mathcal{G}_0$ ((10.4)). -/
@[expose] noncomputable def potentialH (v : FareyVertex) : ℝ := (v.y : ℝ) / ((v.x : ℝ) + (v.y : ℝ))
@[simp, grind =] lemma coe_potentialRat (v : FareyVertex) :
    (v.potentialRat : ℝ) = potentialH v := by simp [FareyVertex.potentialRat, potentialH]
@[simp, grind =] lemma potentialH_zero : potentialH FareyVertex.zero = 0 := by simp [potentialH]
@[simp, grind =] lemma potentialH_infty : potentialH FareyVertex.infty = 1 := by simp [potentialH]
@[simp, grind =] lemma potentialH_one : potentialH FareyVertex.one = 1 / 2 := by
  simp [potentialH]; norm_num
lemma potentialH_nonneg (v : FareyVertex) : 0 ≤ potentialH v := by rw [potentialH]; positivity
lemma potentialH_le_one (v : FareyVertex) : potentialH v ≤ 1 := by
  rw [potentialH, div_le_one (by exact_mod_cast v.l1Norm_def ▸ v.one_le_l1Norm)]
  linarith [Nat.cast_nonneg (α := ℝ) v.x]
lemma potentialH_mem_Icc (v : FareyVertex) : potentialH v ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨potentialH_nonneg v, potentialH_le_one v⟩
lemma potentialH_sub_potentialH (u w : FareyVertex) :
    potentialH w - potentialH u = (u.det w : ℝ) / ((u.l1Norm : ℝ) * (w.l1Norm : ℝ)) := by
  simpa [coe_potentialRat] using congrArg (Rat.cast (K := ℝ)) (FareyVertex.potentialRat_sub u w)
lemma strictMono_potentialH : StrictMono potentialH := fun _ _ h ↦ by
  simpa only [← coe_potentialRat] using Rat.cast_lt.mpr (FareyVertex.strictMono_potentialRat h)

/-- Coboundary identity $H(w) - H(u) = h(u, w)$ for $(u, w) \in \mathcal{G}_1$
((10.5)). -/
theorem potentialH_sub_potentialH_of_isFareyEdge {u w : FareyVertex} (h : IsFareyEdge u w) :
    potentialH w - potentialH u = potentialEdge u w := by
  rw [potentialH_sub_potentialH, (isFareyEdge_def u w).mp h, Int.cast_one, potentialEdge]

/-- Path-integral evaluation along a Farey edge chain ((10.3)). -/
theorem sum_zipWith_potentialEdge_eq_sub {l : List FareyVertex} {u v : FareyVertex}
    (hc : l.IsChain IsFareyEdge) (hu : l.head? = some u) (hv : l.getLast? = some v) :
    (l.zipWith potentialEdge l.tail).sum = potentialH v - potentialH u := by
  induction l generalizing u with
  | nil => simp at hu
  | cons a t ih => cases t with
    | nil => simp_all
    | cons b t' =>
      rcases List.isChain_cons_cons.mp hc with ⟨hab, hbt⟩
      simp only [List.head?_cons, Option.some.injEq] at hu; subst hu
      have hih := ih hbt rfl (by simpa [List.getLast?_cons_cons] using hv)
      simp only [List.tail_cons, List.zipWith_cons_cons, List.sum_cons] at hih ⊢
      rw [← potentialH_sub_potentialH_of_isFareyEdge hab, hih]; ring

/-- Path-integral representation $H(v) = \int_{\underline{0}}^v h(dg)$ ((10.3)). -/
theorem sum_zipWith_potentialEdge_eq_potentialH {l : List FareyVertex} {v : FareyVertex}
    (hc : l.IsChain IsFareyEdge) (h0 : l.head? = some FareyVertex.zero)
    (hv : l.getLast? = some v) : (l.zipWith potentialEdge l.tail).sum = potentialH v :=
  (sum_zipWith_potentialEdge_eq_sub hc h0 hv).trans (by simp)

private lemma sum_zipWith_potentialEdge_eq_fin_sum : ∀ (l : List FareyVertex), 1 ≤ l.length →
    (l.zipWith potentialEdge l.tail).sum =
      ∑ i : Fin (l.length - 1), potentialEdge (l[i.1]'(by omega)) (l[i.1 + 1]'(by omega))
  | [], hl => by simp at hl
  | [_], _ => by simp
  | a :: b :: t, _ => by
    have ih := sum_zipWith_potentialEdge_eq_fin_sum (b :: t) (by simp)
    simp only [List.tail_cons] at ih; rw [List.tail_cons, List.zipWith_cons_cons, List.sum_cons, ih]
    exact (Fin.sum_univ_succ fun i : Fin (t.length + 1) ↦ potentialEdge
      ((a :: b :: t)[i.1]'(by dsimp; omega)) ((a :: b :: t)[i.1 + 1]'(by dsimp; omega))).symm

/-- Total boundary edge-potential integral $\sum_{i=0}^{m-1} h(c_i, c_{i+1}) = 1$
((10.3)). -/
theorem sum_potentialEdge_idealSet (c : IdealSet) :
    ∑ i : Fin c.m, potentialEdge (c.vertex i.castSucc) (c.vertex i.succ) = 1 := by
  have hsum := (sum_zipWith_potentialEdge_eq_potentialH c.toFareyPath.isChain_edge
    c.toFareyPath.head_eq_zero c.toFareyPath.last_eq_infty).trans potentialH_infty
  have hfin := sum_zipWith_potentialEdge_eq_fin_sum c.vertexList
    (by rw [c.length_vertexList]; omega)
  rw [show (c.vertexList.zipWith potentialEdge c.vertexList.tail).sum = 1 from hsum] at hfin
  exact (Equiv.sum_comp (finCongr (by rw [c.length_vertexList, Nat.add_sub_cancel]))
    (fun i : Fin (c.vertexList.length - 1) ↦ potentialEdge (c.vertexList[i.1]'(by omega))
      (c.vertexList[i.1 + 1]'(by omega)))).trans hfin.symm

/-! ### Part 2: Boundary Ratio $R_c$ and $\ell_p$ Discrepancy $\delta_p$ -/

/-- Normalized boundary ratio $R_c(c_j) = j / m \in [0, 1]$ ((10.6)). -/
@[expose]
noncomputable def idealRatio (c : IdealSet) (j : Fin (c.m + 1)) : ℝ := (j.1 : ℝ) / (c.m : ℝ)
@[simp, grind =] lemma idealRatio_zero (c : IdealSet) : idealRatio c 0 = 0 := by simp [idealRatio]
@[simp, grind =] lemma idealRatio_last (c : IdealSet) : idealRatio c (Fin.last c.m) = 1 := by
  have hm : (c.m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt c.one_le_m
  simp [idealRatio, div_self hm]
lemma idealRatio_nonneg (c : IdealSet) (j : Fin (c.m + 1)) : 0 ≤ idealRatio c j := by
  rw [idealRatio]; positivity
lemma idealRatio_le_one (c : IdealSet) (j : Fin (c.m + 1)) : idealRatio c j ≤ 1 := by
  rw [idealRatio, div_le_one (by exact_mod_cast c.one_le_m)]; exact_mod_cast Nat.le_of_lt_succ j.2

/-- $\ell_p$ discrepancy $\delta_p(c) = \sum_{j=1}^{m-1} |j / m - H(c_j)|^p$ ((10.7)). -/
@[expose] noncomputable def deltaP (p : ℝ) (c : IdealSet) : ℝ := ∑ j : Fin (c.m + 1),
  if j = 0 ∨ j = Fin.last c.m then 0 else |idealRatio c j - potentialH (c.vertex j)| ^ p
lemma deltaP_nonneg (p : ℝ) (c : IdealSet) : 0 ≤ deltaP p c :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
lemma deltaP_eq_sum_univ {p : ℝ} (hp : 0 < p) (c : IdealSet) :
    deltaP p c = ∑ j : Fin (c.m + 1), |idealRatio c j - potentialH (c.vertex j)| ^ p :=
  Finset.sum_congr rfl fun j _ ↦ by
    by_cases hj : j = 0 ∨ j = Fin.last c.m
    · rcases hj with rfl | rfl <;> simp [Real.zero_rpow hp.ne']
    · simp [hj]

lemma deltaP_eq_sum_Icc (p : ℝ) (c : IdealSet) : deltaP p c = ∑ j ∈ Finset.Icc 1 (c.m - 1),
    |((j : ℝ) / (c.m : ℝ)) - potentialH (c.vertexList.getD j FareyVertex.zero)| ^ p := by
  have hfilt : deltaP p c = ∑ j ∈ Finset.univ.filter (fun j : Fin (c.m + 1) ↦
      ¬ (j = 0 ∨ j = Fin.last c.m)), |idealRatio c j - potentialH (c.vertex j)| ^ p := by
    rw [deltaP, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases h : j = 0 ∨ j = Fin.last c.m <;> simp [h]
  rw [hfilt]; refine Finset.sum_bij (fun j _ ↦ j.1) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun j hj ↦ ?_) fun j _ ↦ ?_
  · have h := (Finset.mem_filter.mp hj).2
    exact Finset.mem_Icc.mpr ⟨by have : j.1 ≠ 0 := fun e ↦ h (.inl (Fin.ext e)); omega,
      by have : j.1 ≠ c.m := fun e ↦ h (.inr (Fin.ext e)); have := j.2; omega⟩
  · rcases Finset.mem_Icc.mp hj with ⟨h1, hm⟩; have := c.one_le_m
    refine ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rintro (e | e) <;> have := congrArg Fin.val e <;> dsimp at this <;> omega
  · simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [c.length_vertexList]; exact j.2), c.vertex_def, idealRatio]

lemma deltaP_one (c : IdealSet) :
    deltaP 1 c = ∑ j : Fin (c.m + 1), |idealRatio c j - potentialH (c.vertex j)| := by
  simpa [Real.rpow_one] using deltaP_eq_sum_univ zero_lt_one c
lemma deltaP_two (c : IdealSet) :
    deltaP 2 c = ∑ j : Fin (c.m + 1), (idealRatio c j - potentialH (c.vertex j)) ^ 2 := by
  rw [deltaP_eq_sum_univ zero_lt_two]
  exact Finset.sum_congr rfl fun _ _ ↦ by norm_cast; exact sq_abs _

/-- Cauchy--Schwarz inequality $\delta_1(c)^2 \le (m - 1) \delta_2(c)$. -/
theorem sq_deltaP_one_le (c : IdealSet) :
    deltaP 1 c ^ 2 ≤ ((c.m - 1 : ℕ) : ℝ) * deltaP 2 c := by
  rw [deltaP_eq_sum_Icc, deltaP_eq_sum_Icc]
  simpa [Nat.card_Icc, Real.rpow_one, Real.rpow_two] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 (c.m - 1)) (fun _ ↦ (1 : ℝ))
      (fun j ↦ |((j : ℝ) / (c.m : ℝ)) - potentialH (c.vertexList.getD j FareyVertex.zero)|)

/-! ### Part 3: Bounded-Norm Ideal $c_R$, Farey Bridge, Landau, and Franel -/

/-- The bounded-norm $\lideal$-set $c_R = \{v \in \underline{\mathbb{Q}}^+ \mid |v|_1 \le R\}$
(`fib.tex:3646`). -/
@[expose] def posRatBoundedIdeal (R : ℕ) : IdealSet where
  carrier := posRatBoundedFinset R
  closed_tree {u v} hv huv := by
    rw [mem_posRatBoundedFinset] at hv ⊢; rcases (PosRatPair.treeLE_def u v).mp huv with ⟨n, rfl⟩
    suffices ∀ k : ℕ, (PosRatPair.mother^[k] v).l1Norm ≤ v.l1Norm from (this n).trans hv
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      by_cases hk : PosRatPair.mother^[k] v = PosRatPair.one
      · rw [hk, PosRatPair.mother_one, PosRatPair.l1Norm_one]; exact v.two_le_l1Norm
      · exact (PosRatPair.l1Norm_mother_lt hk).le.trans ih

@[simp, grind =] lemma mem_posRatBoundedIdeal {R : ℕ} {v : PosRatPair} :
    v ∈ posRatBoundedIdeal R ↔ v.l1Norm ≤ R := mem_posRatBoundedFinset
@[simp, grind =] lemma posRatBoundedIdeal_zero : posRatBoundedIdeal 0 = IdealSet.empty := by
  ext v; simp [show ¬ v.l1Norm ≤ 0 from by have := v.two_le_l1Norm; omega]
@[simp, grind =] lemma posRatBoundedIdeal_one : posRatBoundedIdeal 1 = IdealSet.empty := by
  ext v; simp [show ¬ v.l1Norm ≤ 1 from by have := v.two_le_l1Norm; omega]

private lemma den_potentialRat_posRatPair (v : PosRatPair) :
    (v : FareyVertex).potentialRat.den = v.l1Norm := by
  have hcop : Nat.Coprime (v.y : ℤ).natAbs ((v.x + v.y : ℕ) : ℤ).natAbs := by
    rw [Int.natAbs_natCast, Int.natAbs_natCast]; exact Nat.coprime_add_self_right.mpr v.coprime.symm
  have hden := Rat.den_div_eq_of_coprime (a := (v.y : ℤ)) (b := ((v.x + v.y : ℕ) : ℤ))
    (by exact_mod_cast Nat.add_pos_left v.x_pos v.y) hcop
  exact (Int.ofNat_inj.mp (by simpa [FareyVertex.potentialRat, Nat.cast_add] using hden)).trans
    v.l1Norm_def.symm

lemma potentialRat_mem_fareyFinset_iff {R : ℕ} (hR : 1 ≤ R) {u : FareyVertex} :
    u.potentialRat ∈ Rat.fareyFinset R ↔ u ∈ (posRatBoundedIdeal R).vertexList := by
  rw [Rat.mem_fareyFinset, (posRatBoundedIdeal R).vertexList_def]
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_nil_iff, or_false,
    IdealSet.mem_sortedList, mem_posRatBoundedIdeal]
  rcases FareyVertex.eq_zero_or_eq_infty_or_exists_posRatPair u with rfl | rfl | ⟨v, rfl⟩
  · simp [hR]
  · simp [hR]
  · have hpos : (0 : ℚ) ≤ (v : FareyVertex).potentialRat := by
      rw [FareyVertex.potentialRat]; positivity
    have hlt1 : (v : FareyVertex).potentialRat ≤ 1 := by
      rw [FareyVertex.potentialRat, div_le_one (by exact_mod_cast Nat.add_pos_left v.x_pos v.y)]
      exact_mod_cast Nat.le_add_left v.y v.x
    simp only [PosRatPair.toVertex_ne_zero, PosRatPair.toVertex_ne_infty, PosRatPair.toVertex_inj,
      exists_eq_right, false_or, or_false, hpos, hlt1, and_self, den_potentialRat_posRatPair,
      true_and]

private lemma mem_map_potentialRat_vertexList_iff {R : ℕ} (hR : 1 ≤ R) (r : ℚ) :
    r ∈ (posRatBoundedIdeal R).vertexList.map FareyVertex.potentialRat ↔ r ∈ Rat.fareyFinset R := by
  rw [List.mem_map]
  refine ⟨fun ⟨u, hu, h⟩ ↦ h ▸ (potentialRat_mem_fareyFinset_iff hR).mpr hu, fun hr ↦ ?_⟩
  rcases Rat.mem_fareyFinset.mp hr with ⟨⟨hr0, hr1⟩, hden⟩
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · exact ⟨FareyVertex.zero, by simp [IdealSet.vertexList_def], by simp⟩
  · rcases eq_or_lt_of_le hr1 with rfl | hr_lt1
    · exact ⟨FareyVertex.infty, by simp [IdealSet.vertexList_def], by simp⟩
    · have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
      have hnum_lt : r.num < r.den :=
        by exact_mod_cast (div_lt_one (Nat.cast_pos.mpr r.pos)).mp (Rat.num_div_den r ▸ hr_lt1)
      let y := r.num.natAbs; let x := r.den - y
      have hcop : Nat.Coprime x y := by
        have := r.reduced; rw [← (by omega : x + y = r.den), Nat.coprime_add_self_right] at this
        exact this.symm
      refine ⟨(⟨x, y, by omega, by omega, hcop⟩ : PosRatPair),
        by simp [IdealSet.vertexList_def, PosRatPair.l1Norm_def]; omega, ?_⟩
      rw [FareyVertex.potentialRat, PosRatPair.toVertex_x, PosRatPair.toVertex_y,
        show ((x : ℚ) + (y : ℚ)) = r.den by exact_mod_cast (by omega : x + y = r.den),
        show (y : ℚ) = r.num by rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos.le],
        Rat.num_div_den]

/-- Exact sorted-list identification between $H_{\mathbb{Q}}(c_R \cup \{\underline{0},
\underline{\infty}\})$ and the classical Farey sequence $\mathcal{F}(R)$ (`fib.tex:3646`). -/
theorem map_potentialRat_posRatBoundedIdeal_vertexList {R : ℕ} (hR : 1 ≤ R) :
    (posRatBoundedIdeal R).vertexList.map FareyVertex.potentialRat = Rat.fareyList R := by
  have hsorted : ((posRatBoundedIdeal R).vertexList.map FareyVertex.potentialRat).SortedLT := by
    rw [List.sortedLT_iff_pairwise, List.pairwise_map]
    exact (posRatBoundedIdeal R).sortedLT_vertexList.pairwise.imp
      (FareyVertex.strictMono_potentialRat ·)
  exact List.SortedLT.eq_of_mem_iff hsorted (Rat.sortedLT_fareyList R)
    fun r ↦ (mem_map_potentialRat_vertexList_iff hR r).trans Rat.mem_fareyList.symm

/-- Degree identity $(c_R).m = N(R) = \sum_{n=1}^R \varphi(n)$ for all $R \ge 1$. -/
theorem posRatBoundedIdeal_m_eq_fareyCard {R : ℕ} (hR : 1 ≤ R) :
    (posRatBoundedIdeal R).m = Rat.fareyCard R := by
  have hlen := congrArg List.length (map_potentialRat_posRatBoundedIdeal_vertexList hR)
  rw [List.length_map, IdealSet.length_vertexList, Rat.length_fareyList_eq_add_one hR] at hlen
  omega

/-- Vertex-potential correspondence $H((c_R)_j) = \mathcal{F}(R)_j$ for $R \ge 1$ and
$j \le N(R)$. -/
theorem potentialH_posRatBoundedIdeal_vertex_eq_fareyElem {R : ℕ} (hR : 1 ≤ R)
    (j : Fin ((posRatBoundedIdeal R).m + 1)) :
    potentialH ((posRatBoundedIdeal R).vertex j) = (Rat.fareyElem R j.1 : ℝ) := by
  rw [← coe_potentialRat]; congr 1
  have hlist := map_potentialRat_posRatBoundedIdeal_vertexList hR
  have hjv : j.1 < (posRatBoundedIdeal R).vertexList.length := by
    rw [IdealSet.length_vertexList]; exact j.2
  have hget := Rat.getElem?_fareyList_eq_some_fareyElem
    (by rw [← hlist, List.length_map]; exact hjv)
  rw [← hlist, List.getElem?_map, List.getElem?_eq_getElem hjv] at hget
  simpa [IdealSet.vertex_def] using hget

lemma idxOf_fareyList_lt_vertexList {R : ℕ} (hR : 1 ≤ R) {r : ℚ} (hr : r ∈ Rat.fareyFinset R) :
    (Rat.fareyList R).idxOf r < (posRatBoundedIdeal R).vertexList.length := by
  have hidx := List.idxOf_lt_length_iff.mpr (Rat.mem_fareyList.mpr hr)
  have hlen := congrArg List.length (map_potentialRat_posRatBoundedIdeal_vertexList hR)
  rw [List.length_map] at hlen; omega

lemma potentialRat_vertexList_idxOf {R : ℕ} (hR : 1 ≤ R) {r : ℚ} (hr : r ∈ Rat.fareyFinset R) :
    ((posRatBoundedIdeal R).vertexList[(Rat.fareyList R).idxOf r]'(
      idxOf_fareyList_lt_vertexList hR hr)).potentialRat = r := by
  have hidx := List.idxOf_lt_length_iff.mpr (Rat.mem_fareyList.mpr hr)
  have hm :=
    congrArg (·[(Rat.fareyList R).idxOf r]?) (map_potentialRat_posRatBoundedIdeal_vertexList hR)
  rw [List.getElem?_map, List.getElem?_eq_getElem (idxOf_fareyList_lt_vertexList hR hr),
    List.getElem?_eq_getElem hidx, List.getElem_idxOf hidx] at hm
  exact Option.some.inj (by simpa using hm)

/-- Order isomorphism between the full boundary vertices of $c_R$ and `Rat.fareyFinset R`
for $R \ge 1$. -/
@[expose] noncomputable def posRatBoundedIdealVertexOrderIsoFareyFinset {R : ℕ} (hR : 1 ≤ R) :
    {u : FareyVertex // u ∈ (posRatBoundedIdeal R).vertexList} ≃o Rat.fareyFinset R where
  toFun u := ⟨u.1.potentialRat, (potentialRat_mem_fareyFinset_iff hR).mpr u.2⟩
  invFun r := ⟨(posRatBoundedIdeal R).vertexList[(Rat.fareyList R).idxOf r.1]'(
    idxOf_fareyList_lt_vertexList hR r.2), List.getElem_mem _⟩
  left_inv u := Subtype.ext (FareyVertex.strictMono_potentialRat.injective
    (potentialRat_vertexList_idxOf hR ((potentialRat_mem_fareyFinset_iff hR).mpr u.2)))
  right_inv r := Subtype.ext (potentialRat_vertexList_idxOf hR r.2)
  map_rel_iff' := FareyVertex.strictMono_potentialRat.le_iff_le

/-- Identification of $\delta_p(c_R)$ with the classical Franel--Landau discrepancy sum over
$\mathcal{F}(R)$ (`fib.tex:3646-3655`). -/
theorem deltaP_posRatBoundedIdeal_eq_fareyElem {p : ℝ} (hp : 0 < p) {R : ℕ} (hR : 1 ≤ R) :
    deltaP p (posRatBoundedIdeal R) = ∑ j : Fin (Rat.fareyCard R + 1),
      |(j.1 : ℝ) / (Rat.fareyCard R : ℝ) - (Rat.fareyElem R j.1 : ℝ)| ^ p := by
  have hm := posRatBoundedIdeal_m_eq_fareyCard hR; rw [deltaP_eq_sum_univ hp]
  refine (Equiv.sum_comp (finCongr (congrArg (· + 1) hm)).symm _).symm.trans
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hj := potentialH_posRatBoundedIdeal_vertex_eq_fareyElem hR
    ((finCongr (congrArg (· + 1) hm)).symm j)
  rw [idealRatio, hj, show ((finCongr (congrArg (· + 1) hm)).symm j).1 = j.1 from rfl, hm]

private lemma norm_exp_two_pi_sub_le (x y : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) -
      Complex.exp (2 * Real.pi * Complex.I * (y : ℂ))‖ ≤ 2 * Real.pi * |x - y| := by
  set t := 2 * Real.pi * (x - y)
  have hfac : Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) -
      Complex.exp (2 * Real.pi * Complex.I * (y : ℂ)) =
      Complex.exp (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I) *
        (Complex.exp ((t : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2 <;> [dsimp [t]; skip] <;> (push_cast; ring)
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_def, Real.sqrt_le_iff]
  have hsub : Complex.exp ((t : ℂ) * Complex.I) - 1 =
      (((Real.cos t - 1 : ℝ) : ℂ) + ((Real.sin t : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_ofReal_mul_I]; push_cast; ring
  have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    have := Real.cos_add (t / 2) (t / 2); have := Real.cos_sq_add_sin_sq (t / 2)
    rw [show t / 2 + t / 2 = t by ring] at *; nlinarith
  have hsin : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
    simpa [sq_abs] using sq_le_sq.mpr (by simpa [abs_abs] using Real.abs_sin_le_abs (x := t / 2))
  have ht_sq : (2 * Real.pi * |x - y|) ^ 2 = t ^ 2 := by simp only [t, mul_pow, sq_abs]
  refine ⟨by positivity, ?_⟩
  rw [hsub, Complex.normSq_add_mul_I]; linarith [Real.cos_sq_add_sin_sq t]

private lemma mertensNat_eq_sum_vertex_exp {R : ℕ} (hR : 1 ≤ R) :
    (ArithmeticFunction.mertensNat R : ℂ) = ∑ j : Fin (posRatBoundedIdeal R).m,
      Complex.exp (2 * Real.pi * Complex.I *
        (potentialH ((posRatBoundedIdeal R).vertex j.castSucc) : ℂ)) := by
  let c := posRatBoundedIdeal R
  let f : FareyVertex → ℂ := fun u ↦ Complex.exp (2 * Real.pi * Complex.I * (potentialH u : ℂ))
  have hdrop : c.vertexList.dropLast =
      FareyVertex.zero :: c.sortedList.map PosRatPair.toVertex := by
    rw [IdealSet.vertexList_def, List.dropLast_cons_of_ne_nil (by simp), List.dropLast_concat]
  have hofFn : List.ofFn (fun j : Fin c.m ↦ c.vertex j.castSucc) = c.vertexList.dropLast :=
    List.ext_getElem (by
      simp [hdrop, c.length_sortedList, c.card_def, c.m_def]) fun i _ _ ↦ by
      simp [IdealSet.vertex_def]
  rw [show ∑ j : Fin c.m, f (c.vertex j.castSucc) = (c.vertexList.dropLast.map f).sum by
    rw [← hofFn, List.map_ofFn, List.sum_ofFn]; rfl, hdrop, List.map_cons, List.sum_cons,
    List.map_map, show f FareyVertex.zero = 1 from by simp [f],
    ← List.sum_toFinset _ c.nodup_sortedList,
    show c.sortedList.toFinset = posRatBoundedFinset R by ext v; simp [c, IdealSet.mem_sortedList],
    mertensNat_eq_one_add_sum_posRatBoundedFinset_exp hR]
  congr 1; exact Finset.sum_congr rfl fun v _ ↦ by
    simp [f, potentialH, PosRatPair.toVertex_x, PosRatPair.toVertex_y]

/-- Explicit exponential-sum bound for $M(R)$ in terms of $\delta_1(c_R)$ ((10.9)):
$|M(R)| \le 2 \pi \, \delta_1(c_R)$ for all $R \ge 2$. -/
theorem abs_mertensNat_le_two_pi_mul_deltaP_one {R : ℕ} (hR : 2 ≤ R) :
    |(ArithmeticFunction.mertensNat R : ℝ)| ≤ 2 * Real.pi * deltaP 1 (posRatBoundedIdeal R) := by
  let c := posRatBoundedIdeal R
  have hm2 : 2 ≤ c.m := IdealSet.nonempty_iff_two_le_m.mp
    ⟨PosRatPair.one, mem_posRatBoundedIdeal.mpr (by simpa using hR)⟩
  have hgeom : ∑ j : Fin c.m,
      Complex.exp (2 * Real.pi * Complex.I * (((j.1 : ℝ) / (c.m : ℝ) : ℝ) : ℂ)) = 0 := by
    have hsum := (Complex.isPrimitiveRoot_exp c.m (by omega)).geom_sum_eq_zero (by omega : 1 < c.m)
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans ((Fin.sum_univ_eq_sum_range _ _).trans hsum)
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hdiff : (ArithmeticFunction.mertensNat R : ℂ) = ∑ j : Fin c.m,
      (Complex.exp (2 * Real.pi * Complex.I * (potentialH (c.vertex j.castSucc) : ℂ)) -
        Complex.exp (2 * Real.pi * Complex.I * (((j.1 : ℝ) / (c.m : ℝ) : ℝ) : ℂ))) := by
    rw [mertensNat_eq_sum_vertex_exp (by omega), Finset.sum_sub_distrib, hgeom, sub_zero]
  have h1 : ∑ j : Fin c.m, |potentialH (c.vertex j.castSucc) - (j.1 : ℝ) / (c.m : ℝ)| ≤
      deltaP 1 c := by
    rw [deltaP_one, Fin.sum_univ_castSucc]
    exact le_add_of_le_of_nonneg (Finset.sum_le_sum fun j _ ↦
      by rw [abs_sub_comm, idealRatio, Fin.val_castSucc]) (abs_nonneg _)
  have hnorm : ‖(ArithmeticFunction.mertensNat R : ℂ)‖ ≤ 2 * Real.pi * deltaP 1 c :=
    (hdiff ▸ norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ ↦
      norm_exp_two_pi_sub_le _ _).trans (by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h1 (by positivity)))
  simpa [Complex.norm_intCast] using hnorm

/-- **Landau's criterion ((10.9))**: if $\delta_1(c_R) = O(R^{1/2} \log R)$ as
$R \to \infty$, then the Riemann Hypothesis holds. -/
theorem riemannHypothesis_of_deltaP_one_isBigO
    (h : (fun R : ℕ ↦ deltaP 1 (posRatBoundedIdeal R)) =O[Filter.atTop]
      (fun R : ℕ ↦ (R : ℝ) ^ (1 / 2 : ℝ) * Real.log R)) : RiemannHypothesis := by
  refine riemannHypothesis_of_mertensNat_isBigO_sqrt_mul_log (Asymptotics.IsBigO.trans ?_ h)
  refine Asymptotics.IsBigO.of_bound (2 * Real.pi) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with R hR
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (deltaP_nonneg 1 _)]
  exact abs_mertensNat_le_two_pi_mul_deltaP_one hR

/-- **Franel's criterion ((10.8))**: if $\delta_2(c_R) = O(\log R / R)$ as
$R \to \infty$, then the Riemann Hypothesis holds. -/
theorem riemannHypothesis_of_deltaP_two_isBigO
    (h : (fun R : ℕ ↦ deltaP 2 (posRatBoundedIdeal R)) =O[Filter.atTop]
      (fun R : ℕ ↦ Real.log R / R)) : RiemannHypothesis := by
  refine riemannHypothesis_of_deltaP_one_isBigO ?_
  obtain ⟨C, hC⟩ := h.bound; let K : ℝ := Real.sqrt (max C 0)
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [hC, Filter.eventually_ge_atTop 3] with R hRC hR
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hlog1 : (1 : ℝ) ≤ Real.log (R : ℝ) := (Real.le_log_iff_exp_le hR_pos).mpr
    ((Real.exp_one_lt_d9.le.trans (by norm_num : _ ≤ (3 : ℝ))).trans (by exact_mod_cast hR))
  have hm_le : ((posRatBoundedIdeal R).m : ℝ) ≤ (R : ℝ) ^ 2 := by
    rw [posRatBoundedIdeal_m_eq_fareyCard (by omega)]; exact_mod_cast Rat.fareyCard_le_sq R
  have hcs : deltaP 1 (posRatBoundedIdeal R) ^ 2 ≤ (R : ℝ) ^ 2 * deltaP 2 (posRatBoundedIdeal R) :=
    (sq_deltaP_one_le _).trans (mul_le_mul_of_nonneg_right
      (le_trans (by exact_mod_cast Nat.sub_le _ 1) hm_le) (deltaP_nonneg 2 _))
  have hbound2 : deltaP 2 (posRatBoundedIdeal R) ≤ max C 0 * (Real.log R / R) := by
    have hb := hRC.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))
    rwa [Real.norm_of_nonneg (deltaP_nonneg 2 _),
      Real.norm_of_nonneg (div_nonneg (by linarith) hR_pos.le)] at hb
  have hRhalf : ((R : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = R := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]; norm_num
  have hsq : deltaP 1 (posRatBoundedIdeal R) ^ 2 ≤
      (K * ((R : ℝ) ^ (1 / 2 : ℝ) * Real.log R)) ^ 2 :=
    calc deltaP 1 (posRatBoundedIdeal R) ^ 2
        ≤ (R : ℝ) ^ 2 * (max C 0 * (Real.log R / R)) :=
          hcs.trans (mul_le_mul_of_nonneg_left hbound2 (by positivity))
      _ = max C 0 * (R * Real.log R) := by field_simp [hR_pos.ne']
      _ ≤ max C 0 * (R * Real.log R ^ 2) := by gcongr; nlinarith
      _ = (K * ((R : ℝ) ^ (1 / 2 : ℝ) * Real.log R)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (le_max_right C 0), hRhalf]
  rw [Real.norm_of_nonneg (deltaP_nonneg 1 _),
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hR_pos.le _) (by linarith))]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (by positivity))

/-! ### Part 4: Partial Ideals, Unimodular Shifts, Subdivision, and Concatenation -/

/-- A partial $\lideal$-set (or $\lideal$-interval) (`fib.tex:3659`): a non-degenerate chain
$c = [c_0, c_1, \dots, c_m]$ ($m \ge 1$) of oriented Farey edges in $\mathcal{G}_1$. -/
@[ext]
structure PartialIdeal where
  /-- Ordered list of boundary vertices $[c_0, c_1, \dots, c_m]$. -/
  vertices : List FareyVertex
  /-- Non-degeneracy $m \ge 1$. -/
  two_le_length : 2 ≤ vertices.length
  /-- Consecutive vertices form oriented Farey edges. -/
  isChain_edge : vertices.IsChain IsFareyEdge
  deriving DecidableEq

private lemma isChain_fareyEdge_sortedLT :
    ∀ {l : List FareyVertex}, l.IsChain IsFareyEdge → l.SortedLT
  | [], _ => List.sortedLT_nil
  | [a], _ => List.sortedLT_iff_pairwise.mpr (List.pairwise_singleton _ a)
  | _ :: _ :: _, h => by
    rcases List.isChain_cons_cons.mp h with ⟨hab, hbt⟩
    have hs := List.sortedLT_iff_pairwise.mp (isChain_fareyEdge_sortedLT hbt)
    exact List.sortedLT_iff_pairwise.mpr (List.pairwise_cons.mpr ⟨fun x hx ↦
      (List.mem_cons.mp hx).elim (· ▸ hab.lt)
        (fun hxt ↦ hab.lt.trans ((List.pairwise_cons.mp hs).1 x hxt)), hs⟩)

namespace PartialIdeal

/-- Path degree $M(c) = m \ge 1$ ((10.10)). -/
@[expose] def m (c : PartialIdeal) : ℕ := c.vertices.length - 1
lemma one_le_m (c : PartialIdeal) : 1 ≤ c.m := by have := c.two_le_length; rw [m]; omega
lemma length_vertices (c : PartialIdeal) : c.vertices.length = c.m + 1 := by
  have := c.two_le_length; rw [m]; omega
/-- Indexed vertex $c_i \in \mathcal{G}_0$ for $i \in \mathrm{Fin}(c.m + 1)$. -/
@[expose] def vertex (c : PartialIdeal) (i : Fin (c.m + 1)) : FareyVertex :=
  c.vertices[i.1]'(by rw [length_vertices]; exact i.2)
/-- Initial point $c_0$. -/
@[expose] def initVertex (c : PartialIdeal) : FareyVertex := c.vertex 0
/-- End point $c_m$. -/
@[expose] def endVertex (c : PartialIdeal) : FareyVertex := c.vertex (Fin.last c.m)

lemma strictMono_vertex (c : PartialIdeal) : StrictMono c.vertex := fun _ _ hij ↦
  (isChain_fareyEdge_sortedLT c.isChain_edge).pairwise.rel_get_of_lt hij
lemma initVertex_lt_endVertex (c : PartialIdeal) : c.initVertex < c.endVertex :=
  c.strictMono_vertex (Fin.mk_lt_mk.mpr c.one_le_m)
lemma isFareyEdge_vertex (c : PartialIdeal) (i : Fin c.m) :
    IsFareyEdge (c.vertex i.castSucc) (c.vertex i.succ) :=
  (List.isChain_iff_getElem.mp c.isChain_edge) i.1 (by rw [length_vertices]; omega)

/-- Real length $h(c) = H(c_m) - H(c_0) \in (0, 1]$ ((10.10)). -/
@[expose] noncomputable def realLength (c : PartialIdeal) : ℝ :=
  potentialH c.endVertex - potentialH c.initVertex
lemma realLength_pos (c : PartialIdeal) : 0 < c.realLength :=
  sub_pos.mpr (strictMono_potentialH c.initVertex_lt_endVertex)
lemma realLength_nonneg (c : PartialIdeal) : 0 ≤ c.realLength := c.realLength_pos.le
lemma realLength_le_one (c : PartialIdeal) : c.realLength ≤ 1 := by
  rw [realLength]; linarith [potentialH_nonneg c.initVertex, potentialH_le_one c.endVertex]

/-- When $(c_0, c_m) \in \mathcal{G}_1$, $h(c) = 1 / (|c_0|_1 |c_m|_1)$ (`fib.tex:3681-3683`). -/
theorem realLength_of_isFareyEdge {c : PartialIdeal} (h : IsFareyEdge c.initVertex c.endVertex) :
    c.realLength = potentialEdge c.initVertex c.endVertex :=
  potentialH_sub_potentialH_of_isFareyEdge h

/-- Linear interpolation $H(c_0) + \frac{i}{m} h(c)$ along a partial $\lideal$-set. -/
@[expose] noncomputable def linearApprox (c : PartialIdeal) (i : Fin (c.m + 1)) : ℝ :=
  potentialH c.initVertex + (i.1 : ℝ) / (c.m : ℝ) * c.realLength
@[simp, grind =] lemma linearApprox_zero (c : PartialIdeal) :
    c.linearApprox 0 = potentialH c.initVertex := by simp [linearApprox]
@[simp, grind =] lemma linearApprox_last (c : PartialIdeal) :
    c.linearApprox (Fin.last c.m) = potentialH c.endVertex := by
  have hm : (c.m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt c.one_le_m
  simp [linearApprox, realLength, div_self hm]

/-- Partial $\ell_p$ discrepancy $\delta_p(c)$ ((10.10)). -/
@[expose] noncomputable def deltaP (p : ℝ) (c : PartialIdeal) : ℝ := ∑ i : Fin (c.m + 1),
  if i = 0 ∨ i = Fin.last c.m then 0 else |c.linearApprox i - potentialH (c.vertex i)| ^ p
lemma deltaP_nonneg (p : ℝ) (c : PartialIdeal) : 0 ≤ c.deltaP p :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
lemma deltaP_eq_sum_univ {p : ℝ} (hp : 0 < p) (c : PartialIdeal) :
    c.deltaP p = ∑ i : Fin (c.m + 1), |c.linearApprox i - potentialH (c.vertex i)| ^ p :=
  Finset.sum_congr rfl fun i _ ↦ by
    by_cases hi : i = 0 ∨ i = Fin.last c.m
    · rcases hi with rfl | rfl <;> simp [initVertex, endVertex, Real.zero_rpow hp.ne']
    · simp [hi]
lemma deltaP_one (c : PartialIdeal) :
    c.deltaP 1 = ∑ i : Fin (c.m + 1), |c.linearApprox i - potentialH (c.vertex i)| := by
  simpa [Real.rpow_one] using c.deltaP_eq_sum_univ zero_lt_one

/-- Right action of $g \in \mathrm{SL}_2(\mathbb{N})$ on a `PartialIdeal` (`fib.tex:3684-3686`). -/
@[expose] def act (c : PartialIdeal) (g : SL2Nat) : PartialIdeal where
  vertices := c.vertices.map (fun v ↦ v.act g)
  two_le_length := by simpa using c.two_le_length
  isChain_edge := List.isChain_iff_getElem.mpr fun i hi ↦ by
    simp only [List.length_map, List.getElem_map] at hi ⊢
    exact (List.isChain_iff_getElem.mp c.isChain_edge i hi).act g

@[simp, grind =] lemma m_act (c : PartialIdeal) (g : SL2Nat) : (c.act g).m = c.m := by simp [m, act]
lemma vertex_act (c : PartialIdeal) (g : SL2Nat) (i : Fin ((c.act g).m + 1)) :
    (c.act g).vertex i = (c.vertex (Fin.cast (by simp) i)).act g := by
  simp only [vertex, act, List.getElem_map]; rfl
@[simp, grind =] lemma initVertex_act (c : PartialIdeal) (g : SL2Nat) :
    (c.act g).initVertex = c.initVertex.act g := c.vertex_act g 0
@[simp, grind =] lemma endVertex_act (c : PartialIdeal) (g : SL2Nat) :
    (c.act g).endVertex = c.endVertex.act g := by
  simpa [endVertex] using c.vertex_act g (Fin.last (c.act g).m)

end PartialIdeal

/-- Embed an `IdealSet` as a `PartialIdeal` from $\underline{0}$ to $\underline{\infty}$. -/
@[expose] def IdealSet.toPartialIdeal (c : IdealSet) : PartialIdeal where
  vertices := c.vertexList
  two_le_length := by rw [c.length_vertexList]; have := c.one_le_m; omega
  isChain_edge := c.isChain_isFareyEdge_vertexList

@[simp, grind =] lemma IdealSet.m_toPartialIdeal (c : IdealSet) : c.toPartialIdeal.m = c.m := by
  simp [PartialIdeal.m, toPartialIdeal, c.length_vertexList]
@[simp, grind =] lemma IdealSet.initVertex_toPartialIdeal (c : IdealSet) :
    c.toPartialIdeal.initVertex = FareyVertex.zero := rfl
@[simp, grind =] lemma IdealSet.endVertex_toPartialIdeal (c : IdealSet) :
    c.toPartialIdeal.endVertex = FareyVertex.infty := by
  have hm := c.m_toPartialIdeal
  change c.vertexList[c.toPartialIdeal.m]'(by rw [c.length_vertexList, hm]; omega) =
    FareyVertex.infty
  simpa [IdealSet.vertex_def, hm] using c.vertex_last
@[simp, grind =] lemma IdealSet.realLength_toPartialIdeal (c : IdealSet) :
    c.toPartialIdeal.realLength = 1 := by simp [PartialIdeal.realLength]

/-- Agreement between partial discrepancy (10.10) and (10.7) when
$c_0 = \underline{0}$ and $c_m = \underline{\infty}$ (`fib.tex:3675-3676`). -/
theorem IdealSet.deltaP_toPartialIdeal (p : ℝ) (c : IdealSet) :
    c.toPartialIdeal.deltaP p = deltaP p c := by
  rw [PartialIdeal.deltaP, deltaP]
  let e : Fin (c.m + 1) ≃ Fin (c.toPartialIdeal.m + 1) :=
    (finCongr (congrArg (· + 1) c.m_toPartialIdeal)).symm
  refine (Equiv.sum_comp e _).symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  have h0 : (e j = 0) ↔ j = 0 := ⟨fun h ↦ Fin.ext (by simpa [e] using congrArg Fin.val h),
    fun h ↦ by subst h; rfl⟩
  have hl : (e j = Fin.last c.toPartialIdeal.m) ↔ j = Fin.last c.m :=
    ⟨fun h ↦ Fin.ext (by simpa [e, c.m_toPartialIdeal] using congrArg Fin.val h),
      fun h ↦ by subst h; ext; simp [e, c.m_toPartialIdeal]⟩
  have hr : c.toPartialIdeal.linearApprox (e j) = idealRatio c j := by
    simp [idealRatio, PartialIdeal.linearApprox, e, c.m_toPartialIdeal]
  simp only [h0, hl, hr]; rfl

/-- Shift an `IdealSet` along an oriented Farey edge $(u, w) \in \mathcal{G}_1$
(`fib.tex:3684-3686`). -/
@[expose]
def IdealSet.shiftToEdge (c : IdealSet) {u w : FareyVertex} (h : IsFareyEdge u w) : PartialIdeal :=
  c.toPartialIdeal.act (sl2NatEquivFareyEdge.symm ⟨(u, w), h⟩)

@[simp, grind =] lemma IdealSet.initVertex_shiftToEdge (c : IdealSet) {u w : FareyVertex}
    (h : IsFareyEdge u w) : (c.shiftToEdge h).initVertex = u := by simp [shiftToEdge]
@[simp, grind =] lemma IdealSet.endVertex_shiftToEdge (c : IdealSet) {u w : FareyVertex}
    (h : IsFareyEdge u w) : (c.shiftToEdge h).endVertex = w := by simp [shiftToEdge]
@[simp, grind =] lemma IdealSet.m_shiftToEdge (c : IdealSet) {u w : FareyVertex}
    (h : IsFareyEdge u w) : (c.shiftToEdge h).m = c.m := by simp [shiftToEdge]

private lemma pullbackEdgeVertex_coprime {u w v : FareyVertex} (he : IsFareyEdge u w)
    (huv : u ≤ v) (hvw : v ≤ w) : Nat.Coprime (v.det w).toNat (u.det v).toNat := by
  rw [← Nat.isCoprime_iff_coprime]; have hdet := isFareyEdge_iff.mp he
  have ha0 := FareyVertex.le_iff_det_nonneg.mp hvw; have hb0 := FareyVertex.le_iff_det_nonneg.mp huv
  rcases Nat.isCoprime_iff_coprime.mpr v.coprime with ⟨r, s, hrs⟩
  refine ⟨r * u.x + s * u.y, r * w.x + s * w.y, ?_⟩
  rw [Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0, FareyVertex.det_def, FareyVertex.det_def]
  linear_combination (r * (v.x : ℤ) + s * (v.y : ℤ)) * hdet + hrs

private def pullbackEdgeVertex (u w v : FareyVertex) : FareyVertex :=
  if h : u ≤ v ∧ v ≤ w ∧ IsFareyEdge u w then
    ⟨(v.det w).toNat, (u.det v).toNat, pullbackEdgeVertex_coprime h.2.2 h.1 h.2.1⟩
  else FareyVertex.zero

private lemma pullbackEdgeVertex_eq {u w v : FareyVertex} (he : IsFareyEdge u w)
    (huv : u ≤ v) (hvw : v ≤ w) : pullbackEdgeVertex u w v =
      ⟨(v.det w).toNat, (u.det v).toNat, pullbackEdgeVertex_coprime he huv hvw⟩ := by
  rw [pullbackEdgeVertex]; split_ifs with h'
  · rfl
  · exact False.elim (h' ⟨huv, hvw, he⟩)

private lemma pullbackEdgeVertex_act {u w v : FareyVertex} (he : IsFareyEdge u w)
    (huv : u ≤ v) (hvw : v ≤ w) :
    (pullbackEdgeVertex u w v).act (sl2NatEquivFareyEdge.symm ⟨(u, w), he⟩) = v := by
  have ha0 := FareyVertex.le_iff_det_nonneg.mp hvw; have hb0 := FareyVertex.le_iff_det_nonneg.mp huv
  rw [FareyVertex.det_def] at ha0 hb0; have hdet := isFareyEdge_iff.mp he
  ext <;> apply Int.ofNat_inj.mp <;>
    simp only [FareyVertex.act_x, FareyVertex.act_y, pullbackEdgeVertex_eq he huv hvw,
      sl2NatEquivFareyEdge_symm_00, sl2NatEquivFareyEdge_symm_01, sl2NatEquivFareyEdge_symm_10,
      sl2NatEquivFareyEdge_symm_11, FareyVertex.det_def,
      Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0]
  · linear_combination (v.x : ℤ) * hdet
  · linear_combination (v.y : ℤ) * hdet

/-- Every `PartialIdeal` with $(c_0, c_m) \in \mathcal{G}_1$ is the unimodular shift
$\check{c} \cdot \begin{pmatrix} c_0 \\ c_m \end{pmatrix}$ of an `IdealSet` $\check{c}$
(`fib.tex:3684-3686`). -/
theorem PartialIdeal.exists_idealSet_shiftToEdge {c : PartialIdeal}
    (h : IsFareyEdge c.initVertex c.endVertex) :
    ∃ cCheck : IdealSet, cCheck.shiftToEdge h = c := by
  let u := c.initVertex; let w := c.endVertex; let g := sl2NatEquivFareyEdge.symm ⟨(u, w), h⟩
  have hbounds : ∀ v ∈ c.vertices, u ≤ v ∧ v ≤ w := fun v hv ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    exact ⟨c.strictMono_vertex.monotone (Fin.zero_le ⟨i, by rw [← c.length_vertices]; exact hi⟩),
      c.strictMono_vertex.monotone (Fin.le_last ⟨i, by rw [← c.length_vertices]; exact hi⟩)⟩
  have hdet1 : c.initVertex.det c.endVertex = 1 := isFareyEdge_iff.mp h
  have hp0 : pullbackEdgeVertex u w u = FareyVertex.zero := by
    rw [pullbackEdgeVertex_eq h le_rfl c.initVertex_lt_endVertex.le]
    ext <;> apply Int.ofNat_inj.mp <;> simp [FareyVertex.det_self, hdet1]
  have hpw : pullbackEdgeVertex u w w = FareyVertex.infty := by
    rw [pullbackEdgeVertex_eq h c.initVertex_lt_endVertex.le le_rfl]
    ext <;> apply Int.ofNat_inj.mp <;> simp [FareyVertex.det_self, hdet1]
  have hlen : 0 < c.vertices.length := by have := c.two_le_length; omega
  let p : FareyPath :=
    { vertices := c.vertices.map (pullbackEdgeVertex u w)
      head_eq_zero := by
        rw [List.head?_map, List.head?_eq_getElem?, List.getElem?_eq_getElem hlen]
        exact congrArg some hp0
      last_eq_infty := by
        rw [List.getLast?_map, List.getLast?_eq_getElem?,
          List.getElem?_eq_getElem (Nat.sub_lt hlen Nat.one_pos)]
        exact congrArg some hpw
      isChain_edge := List.isChain_iff_getElem.mpr fun i hi ↦ by
        simp only [List.length_map] at hi; rw [List.getElem_map, List.getElem_map]
        have hb₁ := hbounds _ (List.getElem_mem (by omega : i < c.vertices.length))
        have hb₂ := hbounds _ (List.getElem_mem hi)
        rw [isFareyEdge_def, ← FareyVertex.det_act _ _ g,
          pullbackEdgeVertex_act h hb₁.1 hb₁.2, pullbackEdgeVertex_act h hb₂.1 hb₂.2]
        exact List.isChain_iff_getElem.mp c.isChain_edge i hi }
  refine ⟨p.toIdealSet, PartialIdeal.ext ?_⟩
  change (p.toIdealSet.vertexList).map (fun v ↦ v.act g) = c.vertices
  rw [FareyPath.vertexList_toIdealSet]; dsimp [p]; rw [List.map_map]
  exact (List.map_congr_left fun v hv ↦
    pullbackEdgeVertex_act h (hbounds v hv).1 (hbounds v hv).2).trans (List.map_id _)

/-- Insert the mediant $a + b$ between every adjacent pair $(a, b)$ of a Farey edge chain. -/
@[expose]
def insertMediantsVertices : ∀ (l : List FareyVertex), l.IsChain IsFareyEdge → List FareyVertex
  | [], _ => []
  | [a], _ => [a]
  | a :: b :: t, h => let h' := List.isChain_cons_cons.mp h
    a :: (h'.1.mediant : FareyVertex) :: insertMediantsVertices (b :: t) h'.2

lemma length_insertMediantsVertices : ∀ (l : List FareyVertex) (h : l.IsChain IsFareyEdge),
    1 ≤ l.length → (insertMediantsVertices l h).length = 2 * l.length - 1
  | [], _, hl => by simp at hl
  | [_], _, _ => rfl
  | _ :: b :: t, h, _ => by
    have ih := length_insertMediantsVertices (b :: t) (List.isChain_cons_cons.mp h).2 (by simp)
    simp only [insertMediantsVertices, List.length_cons] at ih ⊢; omega

lemma isChain_insertMediantsVertices : ∀ (l : List FareyVertex) (h : l.IsChain IsFareyEdge),
    (insertMediantsVertices l h).IsChain IsFareyEdge
  | [], _ => List.IsChain.nil
  | [a], _ => List.isChain_singleton a
  | _ :: [b], h => let h' := (List.isChain_cons_cons.mp h).1
    List.isChain_cons_cons.mpr ⟨h'.left_mediant,
      List.isChain_cons_cons.mpr ⟨h'.mediant_right, List.isChain_singleton b⟩⟩
  | _ :: b :: c :: t, h => let h' := List.isChain_cons_cons.mp h
    List.isChain_cons_cons.mpr ⟨h'.1.left_mediant, List.isChain_cons_cons.mpr
      ⟨h'.1.mediant_right, isChain_insertMediantsVertices (b :: c :: t) h'.2⟩⟩

private lemma getElem_two_mul_insertMediantsVertices :
    ∀ (l : List FareyVertex) (h : l.IsChain IsFareyEdge) (i : ℕ) (hi : i < l.length),
      (insertMediantsVertices l h)[2 * i]'(by
        rw [length_insertMediantsVertices l h (by omega)]; omega) = l[i]'hi
  | [], _, _, hi => by simp at hi
  | [_], _, 0, _ => rfl
  | [_], _, _ + 1, hi => by simp at hi
  | _ :: _ :: _, _, 0, _ => rfl
  | _ :: b :: t, h, i + 1, hi => by
    have ih := getElem_two_mul_insertMediantsVertices (b :: t) (List.isChain_cons_cons.mp h).2 i
      (by simp at hi ⊢; omega)
    simpa [insertMediantsVertices, show 2 * (i + 1) = (2 * i + 1) + 1 by omega] using ih

private lemma getElem_two_mul_add_one_insertMediantsVertices :
    ∀ (l : List FareyVertex) (h : l.IsChain IsFareyEdge) (i : ℕ) (hi : i + 1 < l.length),
      (insertMediantsVertices l h)[2 * i + 1]'(by
        rw [length_insertMediantsVertices l h (by omega)]; omega) =
        (((List.isChain_iff_getElem.mp h i hi).mediant : PosRatPair) : FareyVertex)
  | [], _, _, hi => by simp at hi
  | [_], _, _, hi => by simp at hi
  | _ :: _ :: _, _, 0, _ => rfl
  | _ :: b :: t, h, i + 1, hi => by
    have ih := getElem_two_mul_add_one_insertMediantsVertices (b :: t)
      (List.isChain_cons_cons.mp h).2 i (by simp at hi ⊢; omega)
    simpa [insertMediantsVertices, show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega] using ih

namespace PartialIdeal

/-- Mediant-subdivided partial $\lideal$-set $\tilde{c} = c \cup \{c_{i-1} + c_i\}_{i=1}^m$
(`fib.tex:3688-3690`). -/
@[expose] def insertMediants (c : PartialIdeal) : PartialIdeal where
  vertices := insertMediantsVertices c.vertices c.isChain_edge
  two_le_length := by
    rw [length_insertMediantsVertices _ _ (by have := c.two_le_length; omega)]
    have := c.two_le_length; omega
  isChain_edge := isChain_insertMediantsVertices c.vertices c.isChain_edge

@[simp, grind =] lemma m_insertMediants (c : PartialIdeal) : c.insertMediants.m = 2 * c.m := by
  have hlen := length_insertMediantsVertices c.vertices c.isChain_edge
    (by have := c.two_le_length; omega)
  rw [m]; change (insertMediantsVertices c.vertices c.isChain_edge).length - 1 = 2 * c.m
  rw [hlen, c.length_vertices]; omega

lemma vertex_insertMediants_two_mul (c : PartialIdeal) (i : Fin (c.m + 1)) :
    c.insertMediants.vertex ⟨2 * i.1, by rw [c.m_insertMediants]; omega⟩ = c.vertex i :=
  getElem_two_mul_insertMediantsVertices c.vertices c.isChain_edge i.1
    (by rw [c.length_vertices]; exact i.2)

lemma vertex_insertMediants_two_mul_add_one (c : PartialIdeal) (i : Fin c.m) :
    c.insertMediants.vertex ⟨2 * i.1 + 1, by rw [c.m_insertMediants]; omega⟩ =
      ((c.isFareyEdge_vertex i).mediant : FareyVertex) :=
  getElem_two_mul_add_one_insertMediantsVertices c.vertices c.isChain_edge i.1
    (by rw [c.length_vertices]; exact Nat.succ_lt_succ i.2)

@[simp, grind =] lemma initVertex_insertMediants (c : PartialIdeal) :
    c.insertMediants.initVertex = c.initVertex := c.vertex_insertMediants_two_mul 0
@[simp, grind =] lemma endVertex_insertMediants (c : PartialIdeal) :
    c.insertMediants.endVertex = c.endVertex := by
  have hlast : (Fin.last c.insertMediants.m : Fin (c.insertMediants.m + 1)) =
      ⟨2 * (Fin.last c.m).1, by rw [c.m_insertMediants]; omega⟩ := by ext; simp [c.m_insertMediants]
  rw [endVertex, hlast, c.vertex_insertMediants_two_mul]; rfl
@[simp, grind =] lemma realLength_insertMediants (c : PartialIdeal) :
    c.insertMediants.realLength = c.realLength := by simp [realLength]

private lemma sum_fin_two_mul_add_one (n : ℕ) (f : Fin (2 * n + 1) → ℝ) :
    (∑ j : Fin (2 * n + 1), f j) =
      (∑ i : Fin (n + 1), f ⟨2 * i.1, by omega⟩) + (∑ i : Fin n, f ⟨2 * i.1 + 1, by omega⟩) := by
  let e : Fin (n + 1) ⊕ Fin n ≃ Fin (2 * n + 1) :=
    { toFun := Sum.elim (fun i ↦ ⟨2 * i.1, by omega⟩) (fun i ↦ ⟨2 * i.1 + 1, by omega⟩)
      invFun := fun j ↦
        if h : j.1 % 2 = 0 then .inl ⟨j.1 / 2, by omega⟩ else .inr ⟨j.1 / 2, by omega⟩
      left_inv := by
        rintro (i | i) <;> dsimp <;> split_ifs with h <;>
          first | omega | (congr 1; exact Fin.ext (by dsimp; omega))
      right_inv := fun j ↦ by dsimp; split_ifs with h <;> exact Fin.ext (by dsimp; omega) }
  simpa [e, Fintype.sum_sum_type] using (Equiv.sum_comp e f).symm

/-- Mediant-subdivision discrepancy bound ((10.11)):
$\delta_1(\tilde{c}) \le 2 \, \delta_1(c) + \frac{1}{2} h(c)$. -/
theorem deltaP_insertMediants_le (c : PartialIdeal) :
    c.insertMediants.deltaP 1 ≤ 2 * c.deltaP 1 + (1 / 2 : ℝ) * c.realLength := by
  have hm_pos : (0 : ℝ) < c.m := by exact_mod_cast c.one_le_m
  let e := (finCongr (by rw [c.m_insertMediants] : c.insertMediants.m + 1 = 2 * c.m + 1)).symm
  let f : Fin (c.m + 1) → ℝ := fun i ↦ c.linearApprox i - potentialH (c.vertex i)
  rw [deltaP_one, ← Equiv.sum_comp e, sum_fin_two_mul_add_one]
  have heven : ∑ i : Fin (c.m + 1), |c.insertMediants.linearApprox (e ⟨2 * i.1, by omega⟩) -
      potentialH (c.insertMediants.vertex (e ⟨2 * i.1, by omega⟩))| = c.deltaP 1 := by
    rw [c.deltaP_one]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hl : c.insertMediants.linearApprox (e ⟨2 * i.1, by omega⟩) = c.linearApprox i := by
      rw [linearApprox, linearApprox, show (e ⟨2 * i.1, by omega⟩).1 = 2 * i.1 from rfl,
        initVertex_insertMediants, realLength_insertMediants, c.m_insertMediants]
      push_cast; field_simp [hm_pos.ne']
    rw [show c.insertMediants.vertex (e ⟨2 * i.1, by omega⟩) = c.vertex i by
      simpa [e] using c.vertex_insertMediants_two_mul i, hl]
  have hterm : ∀ i : Fin c.m, |c.insertMediants.linearApprox (e ⟨2 * i.1 + 1, by omega⟩) -
      potentialH (c.insertMediants.vertex (e ⟨2 * i.1 + 1, by omega⟩))| ≤
      c.realLength / (2 * c.m) + max (f i.castSucc) 0 + max (-f i.succ) 0 := fun i ↦ by
    have hv : c.insertMediants.vertex (e ⟨2 * i.1 + 1, by omega⟩) =
        ((c.isFareyEdge_vertex i).mediant : FareyVertex) := by
      simpa [e] using c.vertex_insertMediants_two_mul_add_one i
    have hlo := strictMono_potentialH.le_iff_le.mpr (c.isFareyEdge_vertex i).lt_mediant.le
    have hhi := strictMono_potentialH.le_iff_le.mpr (c.isFareyEdge_vertex i).mediant_lt.le
    have hmid : c.insertMediants.linearApprox (e ⟨2 * i.1 + 1, by omega⟩) =
        (c.linearApprox i.castSucc + c.linearApprox i.succ) / 2 := by
      rw [linearApprox, linearApprox, linearApprox,
        show (e ⟨2 * i.1 + 1, by omega⟩).1 = 2 * i.1 + 1 from rfl, realLength_insertMediants,
        c.m_insertMediants, initVertex_insertMediants, Fin.val_castSucc, Fin.val_succ]
      push_cast; field_simp [hm_pos.ne']; ring
    have hdiff : (c.linearApprox i.succ - c.linearApprox i.castSucc) / 2 =
        c.realLength / (2 * c.m) := by
      simp only [linearApprox, Fin.val_succ, Fin.val_castSucc]; push_cast
      field_simp [hm_pos.ne']; ring
    rw [hv, hmid, abs_le]; constructor <;> linarith [le_max_left (f i.castSucc) 0,
      le_max_right (f i.castSucc) 0, le_max_left (-f i.succ) 0, le_max_right (-f i.succ) 0]
  have h1 : ∑ i : Fin c.m, max (f i.castSucc) 0 ≤ ∑ i : Fin (c.m + 1), max (f i) 0 := by
    rw [Fin.sum_univ_castSucc]; exact le_add_of_nonneg_right (le_max_right _ 0)
  have h2 : ∑ i : Fin c.m, max (-f i.succ) 0 ≤ ∑ i : Fin (c.m + 1), max (-f i) 0 := by
    rw [Fin.sum_univ_succ]; exact le_add_of_nonneg_left (le_max_right _ 0)
  have hsum_abs : (∑ i : Fin (c.m + 1), max (f i) 0) +
      (∑ i : Fin (c.m + 1), max (-f i) 0) = c.deltaP 1 := by
    rw [← Finset.sum_add_distrib, c.deltaP_one]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; change max (f i) 0 + max (-f i) 0 = |f i|
    rcases le_total (f i) 0 with h | h <;> simp [abs_of_nonpos, abs_of_nonneg, h]
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hs
  have hhalf : (c.m : ℝ) * (c.realLength / (2 * c.m)) = (1 / 2 : ℝ) * c.realLength := by field_simp
  linarith

lemma isChain_append_tail (c₁ c₂ : PartialIdeal) (h : c₁.endVertex = c₂.initVertex) :
    (c₁.vertices ++ c₂.vertices.tail).IsChain IsFareyEdge := by
  rw [List.isChain_iff_getElem]; intro i hi
  have hlen1 := c₁.length_vertices; have hlen2 := c₂.length_vertices
  have htail : c₂.vertices.tail.length = c₂.m := by rw [List.length_tail, hlen2]; omega
  simp only [List.length_append, hlen1, htail] at hi
  by_cases hi1 : i + 1 < c₁.m + 1
  · rw [List.getElem_append_left (by rw [hlen1]; omega),
      List.getElem_append_left (by rw [hlen1]; omega)]
    exact (List.isChain_iff_getElem.mp c₁.isChain_edge) i (by rw [hlen1]; exact hi1)
  · by_cases hi_eq : i = c₁.m
    · have ha : (c₁.vertices ++ c₂.vertices.tail)[i]'(by simp [hlen1, htail]; omega) =
          c₁.endVertex := by
        rw [List.getElem_append_left (by rw [hlen1]; omega)]; simp [hi_eq, endVertex, vertex]
      have hb : (c₁.vertices ++ c₂.vertices.tail)[i + 1]'(by simp [hlen1, htail]; omega) =
          c₂.vertices[1]'(by rw [hlen2]; have := c₂.one_le_m; omega) := by
        rw [List.getElem_append_right (by rw [hlen1]; omega), List.getElem_tail]; congr 1; omega
      rw [ha, hb, h]; exact c₂.isFareyEdge_vertex ⟨0, c₂.one_le_m⟩
    · rw [List.getElem_append_right (by rw [hlen1]; omega),
        List.getElem_append_right (by rw [hlen1]; omega), List.getElem_tail, List.getElem_tail]
      simpa only [show i - c₁.vertices.length + 1 = i - c₁.m by omega,
        show i + 1 - c₁.vertices.length + 1 = i - c₁.m + 1 by omega] using
        (List.isChain_iff_getElem.mp c₂.isChain_edge) (i - c₁.m) (by rw [hlen2]; omega)

/-- Binary concatenation of two composable partial $\lideal$-sets with $c_1.\text{endVertex} =
c_2.\text{initVertex}$ (`fib.tex:3700-3701`). -/
@[expose] def append (c₁ c₂ : PartialIdeal) (h : c₁.endVertex = c₂.initVertex) : PartialIdeal where
  vertices := c₁.vertices ++ c₂.vertices.tail
  two_le_length := by
    have := c₁.two_le_length; have := c₂.two_le_length
    simp only [List.length_append, List.length_tail]; omega
  isChain_edge := isChain_append_tail c₁ c₂ h

@[simp, grind =] lemma m_append (c₁ c₂ : PartialIdeal) (h : c₁.endVertex = c₂.initVertex) :
    (c₁.append c₂ h).m = c₁.m + c₂.m := by
  have h1 := c₁.length_vertices; have h2 := c₂.length_vertices
  rw [m]; change (c₁.vertices ++ c₂.vertices.tail).length - 1 = c₁.m + c₂.m
  simp only [List.length_append, List.length_tail, h1, h2]; omega

lemma vertex_append_left (c₁ c₂ : PartialIdeal) (h : c₁.endVertex = c₂.initVertex)
    (i : Fin (c₁.m + 1)) :
    (c₁.append c₂ h).vertex ⟨i.1, by rw [m_append]; omega⟩ = c₁.vertex i :=
  List.getElem_append_left (by rw [c₁.length_vertices]; exact i.2)

lemma vertex_append_right (c₁ c₂ : PartialIdeal) (h : c₁.endVertex = c₂.initVertex)
    (i : Fin (c₂.m + 1)) :
    (c₁.append c₂ h).vertex ⟨c₁.m + i.1, by rw [m_append]; omega⟩ = c₂.vertex i := by
  rcases eq_or_lt_of_le (Nat.zero_le i.1) with hi0 | hipos
  · obtain rfl : i = 0 := Fin.ext hi0.symm
    exact (vertex_append_left c₁ c₂ h (Fin.last c₁.m)).trans h
  · change (c₁.vertices ++ c₂.vertices.tail)[c₁.m + i.1]'(by
      rw [List.length_append, List.length_tail, c₁.length_vertices, c₂.length_vertices]; omega) =
      c₂.vertices[i.1]'(by rw [c₂.length_vertices]; exact i.2)
    rw [List.getElem_append_right (by rw [c₁.length_vertices]; omega), List.getElem_tail]
    congr 1; rw [c₁.length_vertices]; omega

@[simp, grind =] lemma initVertex_append (c₁ c₂ : PartialIdeal)
    (h : c₁.endVertex = c₂.initVertex) : (c₁.append c₂ h).initVertex = c₁.initVertex :=
  c₁.vertex_append_left c₂ h 0
@[simp, grind =] lemma endVertex_append (c₁ c₂ : PartialIdeal)
    (h : c₁.endVertex = c₂.initVertex) : (c₁.append c₂ h).endVertex = c₂.endVertex := by
  have hlast : (Fin.last (c₁.append c₂ h).m : Fin ((c₁.append c₂ h).m + 1)) =
      ⟨c₁.m + (Fin.last c₂.m).1, by rw [m_append]; omega⟩ := by ext; simp [m_append]
  rw [endVertex, hlast, vertex_append_right]; rfl
@[simp, grind =] lemma realLength_append (c₁ c₂ : PartialIdeal) (h : c₁.endVertex = c₂.initVertex) :
    (c₁.append c₂ h).realLength = c₁.realLength + c₂.realLength := by
  rw [realLength, initVertex_append, endVertex_append, realLength, realLength, h]; ring

private lemma sum_fin_val_real : ∀ n : ℕ, ∑ i : Fin n, (i.1 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2
  | 0 => by simp
  | n + 1 => by rw [Fin.sum_univ_castSucc]; simp [sum_fin_val_real n]; ring

private lemma abs_sum_abs_sub_le {ι : Type*} (s : Finset ι) (a b v : ι → ℝ) :
    |(∑ i ∈ s, |a i - v i|) - (∑ i ∈ s, |b i - v i|)| ≤ ∑ i ∈ s, |a i - b i| := by
  rw [← Finset.sum_sub_distrib]; exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (congrArg abs (by ring)))

/-- Binary concatenation estimate ((10.12) for two intervals):
$|\delta_1(c_1 \amalg c_2) - (\delta_1(c_1) + \delta_1(c_2))| \le
\frac{1}{2} |h(c_1) M(c_2) - h(c_2) M(c_1)|$. -/
theorem abs_deltaP_append_sub_le (c₁ c₂ : PartialIdeal) (h : c₁.endVertex = c₂.initVertex) :
    |(c₁.append c₂ h).deltaP 1 - (c₁.deltaP 1 + c₂.deltaP 1)| ≤
      (1 / 2 : ℝ) * |c₁.realLength * (c₂.m : ℝ) - c₂.realLength * (c₁.m : ℝ)| := by
  let c := c₁.append c₂ h
  have hm₁_pos : (0 : ℝ) < c₁.m := by exact_mod_cast c₁.one_le_m
  have hm₂_pos : (0 : ℝ) < c₂.m := by exact_mod_cast c₂.one_le_m
  have hm_eq : c.m = c₁.m + c₂.m := c₁.m_append c₂ h
  have hm_pos : (0 : ℝ) < c.m := by rw [hm_eq]; exact_mod_cast Nat.add_pos_left c₁.one_le_m c₂.m
  have hm_cast : (c.m : ℝ) = (c₁.m : ℝ) + (c₂.m : ℝ) := by exact_mod_cast hm_eq
  have hlen_c : c.realLength = c₁.realLength + c₂.realLength := c₁.realLength_append c₂ h
  have hc_init : c.initVertex = c₁.initVertex := c₁.initVertex_append c₂ h
  let e : Fin (c₁.m + (c₂.m + 1)) ≃ Fin (c.m + 1) := finCongr (by rw [hm_eq]; omega)
  let L : Fin c₁.m → ℝ := fun i ↦ c.linearApprox (e (Fin.castAdd (c₂.m + 1) i))
  let R : Fin (c₂.m + 1) → ℝ := fun j ↦ c.linearApprox (e (Fin.natAdd c₁.m j))
  let D : ℝ := |c₁.realLength * (c₂.m : ℝ) - c₂.realLength * (c₁.m : ℝ)|
  have hc_split : c.deltaP 1 = (∑ i : Fin c₁.m, |L i - potentialH (c₁.vertex i.castSucc)|) +
      (∑ j : Fin (c₂.m + 1), |R j - potentialH (c₂.vertex j)|) := by
    rw [c.deltaP_one, ← Equiv.sum_comp e, Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_
    · have hv : c.vertex (e (Fin.castAdd (c₂.m + 1) k)) = c₁.vertex k.castSucc :=
        (congrArg c.vertex (Fin.ext rfl)).trans (c₁.vertex_append_left c₂ h k.castSucc)
      rw [hv]
    · have hv : c.vertex (e (Fin.natAdd c₁.m k)) = c₂.vertex k :=
        (congrArg c.vertex (Fin.ext rfl)).trans (c₁.vertex_append_right c₂ h k)
      rw [hv]
  have hc1_eq : c₁.deltaP 1 =
      ∑ i : Fin c₁.m, |c₁.linearApprox i.castSucc - potentialH (c₁.vertex i.castSucc)| := by
    rw [c₁.deltaP_one, Fin.sum_univ_castSucc, c₁.linearApprox_last,
      show |potentialH c₁.endVertex - potentialH (c₁.vertex (Fin.last c₁.m))| = 0 from by
        change |potentialH c₁.endVertex - potentialH c₁.endVertex| = 0; simp, add_zero]
  have hleft : |(∑ i : Fin c₁.m, |L i - potentialH (c₁.vertex i.castSucc)|) - c₁.deltaP 1| ≤
      ((c₁.m : ℝ) - 1) / (2 * (c.m : ℝ)) * D := by
    rw [hc1_eq]
    refine (abs_sum_abs_sub_le Finset.univ L (fun i ↦ c₁.linearApprox i.castSucc) _).trans_eq ?_
    calc ∑ i : Fin c₁.m, |L i - c₁.linearApprox i.castSucc|
        = ∑ i : Fin c₁.m, (i.1 : ℝ) * (D / ((c.m : ℝ) * (c₁.m : ℝ))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hdiff : L i - c₁.linearApprox i.castSucc = -(i.1 : ℝ) *
              ((c₁.realLength * (c₂.m : ℝ) - c₂.realLength * (c₁.m : ℝ)) /
                ((c.m : ℝ) * (c₁.m : ℝ))) := by
            dsimp [L]; rw [linearApprox, linearApprox,
              show (e (Fin.castAdd (c₂.m + 1) i)).1 = i.1 from rfl, hc_init, hlen_c,
              Fin.val_castSucc]; field_simp [hm_pos.ne', hm₁_pos.ne']; rw [hm_cast]; ring
          rw [hdiff, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_div,
            abs_of_pos (mul_pos hm_pos hm₁_pos)]
      _ = ((c₁.m : ℝ) - 1) / (2 * (c.m : ℝ)) * D := by
          rw [← Finset.sum_mul, sum_fin_val_real]; field_simp [hm_pos.ne', hm₁_pos.ne']
  have hright : |(∑ j : Fin (c₂.m + 1), |R j - potentialH (c₂.vertex j)|) - c₂.deltaP 1| ≤
      ((c₂.m : ℝ) + 1) / (2 * (c.m : ℝ)) * D := by
    rw [c₂.deltaP_one]
    refine (abs_sum_abs_sub_le Finset.univ R (fun j ↦ c₂.linearApprox j) _).trans_eq ?_
    calc ∑ j : Fin (c₂.m + 1), |R j - c₂.linearApprox j|
        = ∑ j : Fin (c₂.m + 1), ((c₂.m : ℝ) - (j.1 : ℝ)) * (D / ((c.m : ℝ) * (c₂.m : ℝ))) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hdiff : R j - c₂.linearApprox j = -((c₂.m : ℝ) - (j.1 : ℝ)) *
              ((c₁.realLength * (c₂.m : ℝ) - c₂.realLength * (c₁.m : ℝ)) /
                ((c.m : ℝ) * (c₂.m : ℝ))) := by
            dsimp [R]; rw [linearApprox, linearApprox,
              show (e (Fin.natAdd c₁.m j)).1 = c₁.m + j.1 from rfl, hc_init, hlen_c, ← h]
            push_cast; field_simp [hm_pos.ne', hm₂_pos.ne']; rw [hm_cast, realLength]; ring
          have hj_le : (j.1 : ℝ) ≤ (c₂.m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.2
          rw [hdiff, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hj_le), abs_div,
            abs_of_pos (mul_pos hm_pos hm₂_pos)]
      _ = ((c₂.m : ℝ) + 1) / (2 * (c.m : ℝ)) * D := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul, sum_fin_val_real]; push_cast; field_simp [hm_pos.ne', hm₂_pos.ne']; ring
  calc |c.deltaP 1 - (c₁.deltaP 1 + c₂.deltaP 1)|
      = |((∑ i : Fin c₁.m, |L i - potentialH (c₁.vertex i.castSucc)|) - c₁.deltaP 1) +
          ((∑ j : Fin (c₂.m + 1), |R j - potentialH (c₂.vertex j)|) - c₂.deltaP 1)| := by
        rw [hc_split]; congr 1; ring
    _ ≤ ((c₁.m : ℝ) - 1) / (2 * (c.m : ℝ)) * D + ((c₂.m : ℝ) + 1) / (2 * (c.m : ℝ)) * D :=
        (abs_add_le _ _).trans (add_le_add hleft hright)
    _ = (1 / 2 : ℝ) * D := by field_simp [hm_pos.ne']; rw [hm_cast]; ring

end PartialIdeal
end Papers.arxiv_2105_14537
end

public section
namespace Papers.arxiv_2105_14537
namespace PartialIdeal

private def concatAux : ∀ {k : ℕ} (cs : Fin (k + 1) → PartialIdeal),
    (∀ j : Fin k, (cs j.castSucc).endVertex = (cs j.succ).initVertex) →
    {c : PartialIdeal // c.initVertex = (cs 0).initVertex ∧
      c.endVertex = (cs (Fin.last k)).endVertex ∧ c.m = ∑ j : Fin (k + 1), (cs j).m ∧
      c.realLength = ∑ j : Fin (k + 1), (cs j).realLength}
  | 0, cs, _ => ⟨cs 0, rfl, rfl, (Fin.sum_univ_one (fun j : Fin 1 ↦ (cs j).m)).symm,
      (Fin.sum_univ_one (fun j : Fin 1 ↦ (cs j).realLength)).symm⟩
  | k + 1, cs, hcomp =>
    let pre := concatAux (fun j ↦ cs j.castSucc) (fun j ↦ hcomp j.castSucc)
    have hbr : pre.1.endVertex = (cs (Fin.last (k + 1))).initVertex :=
      pre.2.2.1.trans (by simpa [Fin.succ_last] using hcomp (Fin.last k))
    ⟨pre.1.append (cs (Fin.last (k + 1))) hbr,
      by rw [initVertex_append, pre.2.1]; rfl, by rw [endVertex_append],
      by rw [m_append, pre.2.2.2.1, ← Fin.sum_univ_castSucc (fun j : Fin (k + 2) ↦ (cs j).m)],
      by rw [realLength_append, pre.2.2.2.2,
        ← Fin.sum_univ_castSucc (fun j : Fin (k + 2) ↦ (cs j).realLength)]⟩

/-- Concatenation $\coprod_{j=0}^k c_j$ of a composable family of partial $\lideal$-sets
(`fib.tex:3700-3701`). -/
def concat {k : ℕ} (cs : Fin (k + 1) → PartialIdeal)
    (hcomp : ∀ j : Fin k, (cs j.castSucc).endVertex = (cs j.succ).initVertex) :
    PartialIdeal := (concatAux cs hcomp).1
@[simp, grind =] lemma initVertex_concat {k : ℕ} (cs : Fin (k + 1) → PartialIdeal)
    (hcomp : ∀ j : Fin k, (cs j.castSucc).endVertex = (cs j.succ).initVertex) :
    (concat cs hcomp).initVertex = (cs 0).initVertex := (concatAux cs hcomp).2.1
@[simp, grind =] lemma endVertex_concat {k : ℕ} (cs : Fin (k + 1) → PartialIdeal)
    (hcomp : ∀ j : Fin k, (cs j.castSucc).endVertex = (cs j.succ).initVertex) :
    (concat cs hcomp).endVertex = (cs (Fin.last k)).endVertex := (concatAux cs hcomp).2.2.1
@[simp, grind =] lemma m_concat {k : ℕ} (cs : Fin (k + 1) → PartialIdeal)
    (hcomp : ∀ j : Fin k, (cs j.castSucc).endVertex = (cs j.succ).initVertex) :
    (concat cs hcomp).m = ∑ j : Fin (k + 1), (cs j).m := (concatAux cs hcomp).2.2.2.1
lemma realLength_concat {k : ℕ} (cs : Fin (k + 1) → PartialIdeal)
    (hcomp : ∀ j : Fin k, (cs j.castSucc).endVertex = (cs j.succ).initVertex) :
    (concat cs hcomp).realLength = ∑ j : Fin (k + 1), (cs j).realLength :=
  (concatAux cs hcomp).2.2.2.2

/-- Concatenation discrepancy estimate ((10.12)): for $c = \coprod_j c_j$ with
composable endpoints, $\left|\delta_1(c) - \sum_j \delta_1(c_j)\right| \le
\frac{1}{2} \sum_{j_1 < j_2} |h(c_{j_1}) M(c_{j_2}) - h(c_{j_2}) M(c_{j_1})|$. -/
theorem abs_deltaP_concat_sub_sum_le {k : ℕ} (cs : Fin (k + 1) → PartialIdeal)
    (hcomp : ∀ j : Fin k, (cs j.castSucc).endVertex = (cs j.succ).initVertex) :
    |(concat cs hcomp).deltaP 1 - ∑ j : Fin (k + 1), (cs j).deltaP 1| ≤
      (1 / 2 : ℝ) * ∑ j₁ : Fin (k + 1), ∑ j₂ ∈ Finset.univ.filter (j₁ < ·),
        |(cs j₁).realLength * ((cs j₂).m : ℝ) - (cs j₂).realLength * ((cs j₁).m : ℝ)| := by
  induction k with
  | zero =>
    rw [show concat cs hcomp = cs 0 from rfl, Fin.sum_univ_one, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      abs_nonneg _)
  | succ k ih =>
    let cs_pre : Fin (k + 1) → PartialIdeal := fun j ↦ cs j.castSucc
    let hcomp_pre : ∀ j : Fin k, (cs_pre j.castSucc).endVertex = (cs_pre j.succ).initVertex :=
      fun j ↦ hcomp j.castSucc
    let c_pre := concat cs_pre hcomp_pre; let c_last := cs (Fin.last (k + 1))
    have hbr : c_pre.endVertex = c_last.initVertex := by
      change (concat cs_pre hcomp_pre).endVertex = (cs (Fin.last (k + 1))).initVertex
      rw [endVertex_concat]; simpa [Fin.succ_last] using hcomp (Fin.last k)
    have hc_eq : concat cs hcomp = c_pre.append c_last hbr := rfl
    have happ := c_pre.abs_deltaP_append_sub_le c_last hbr; have hih := ih cs_pre hcomp_pre
    have hcross : |c_pre.realLength * (c_last.m : ℝ) - c_last.realLength * (c_pre.m : ℝ)| ≤
        ∑ j : Fin (k + 1), |(cs j.castSucc).realLength * (c_last.m : ℝ) -
          c_last.realLength * ((cs j.castSucc).m : ℝ)| := by
      rw [realLength_concat cs_pre hcomp_pre, m_concat cs_pre hcomp_pre, Nat.cast_sum,
        Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    have hsplit : |(concat cs hcomp).deltaP 1 - ∑ j : Fin (k + 2), (cs j).deltaP 1| ≤
        |(c_pre.append c_last hbr).deltaP 1 - (c_pre.deltaP 1 + c_last.deltaP 1)| +
        |c_pre.deltaP 1 - ∑ j : Fin (k + 1), (cs_pre j).deltaP 1| := by
      rw [hc_eq, Fin.sum_univ_castSucc]; exact (abs_add_le _ _).trans_eq' (congrArg abs (by ring))
    let f : Fin (k + 2) → Fin (k + 2) → ℝ := fun j₁ j₂ ↦
      |(cs j₁).realLength * ((cs j₂).m : ℝ) - (cs j₂).realLength * ((cs j₁).m : ℝ)|
    have hrhs : ∑ j₁ : Fin (k + 2), ∑ j₂ ∈ Finset.univ.filter (j₁ < ·), f j₁ j₂ =
        (∑ j₁ : Fin (k + 1), ∑ j₂ ∈ Finset.univ.filter (j₁ < ·), f j₁.castSucc j₂.castSucc) +
        ∑ j : Fin (k + 1), f j.castSucc (Fin.last (k + 1)) := by
      rw [Fin.sum_univ_castSucc]
      have hlast0 : (Finset.univ.filter (Fin.last (k + 1) < ·) : Finset (Fin (k + 2))) = ∅ := by
        ext x; simp [Fin.not_lt.mpr (Fin.le_last x)]
      rw [hlast0, Finset.sum_empty, add_zero, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.sum_filter, Fin.sum_univ_castSucc, Finset.sum_filter]
      have hj_lt : j₁.castSucc < Fin.last (k + 1) := j₁.2
      simp only [hj_lt, ↓reduceIte, Fin.castSucc_lt_castSucc_iff]
    rw [show (∑ j₁ : Fin (k + 2), ∑ j₂ ∈ Finset.univ.filter (j₁ < ·),
        |(cs j₁).realLength * ((cs j₂).m : ℝ) - (cs j₂).realLength * ((cs j₁).m : ℝ)|) =
        _ from hrhs]; linarith

end PartialIdeal

/-! ### Part 5: Non-Equidistribution and Old-Vertex Spacing Bounds (`fib.tex:3712-3724`) -/

private lemma posRatBoundedIdeal_two_le_m {R : ℕ} (hR : 2 ≤ R) : 2 ≤ (posRatBoundedIdeal R).m :=
  IdealSet.nonempty_iff_two_le_m.mp ⟨PosRatPair.one, mem_posRatBoundedIdeal.mpr (by simpa using hR)⟩

private lemma posRatBoundedIdeal_three_le_m {R : ℕ} (hR : 3 ≤ R) :
    3 ≤ (posRatBoundedIdeal R).m := by
  let u₁ : PosRatPair := ⟨R - 1, 1, by omega, Nat.one_pos, Nat.coprime_one_right _⟩
  let u₂ : PosRatPair := ⟨R - 2, 1, by omega, Nat.one_pos, Nat.coprime_one_right _⟩
  have hne : u₁ ≠ u₂ := fun h ↦ by have := congrArg PosRatPair.x h; dsimp [u₁, u₂] at this; omega
  have hsub : {u₁, u₂} ⊆ (posRatBoundedIdeal R).carrier := fun v hv ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;>
      exact mem_posRatBoundedIdeal.mpr (by rw [PosRatPair.l1Norm_def]; dsimp [u₁, u₂]; omega)
  have hcard := Finset.card_le_card hsub; rw [Finset.card_pair hne, IdealSet.m_def] at *; omega

private lemma posRatBoundedIdeal_no_between_of_isFareyEdge {R : ℕ} {u₁ u₂ : PosRatPair}
    (he : IsFareyEdge (u₁ : FareyVertex) (u₂ : FareyVertex)) (hmin : R < u₁.l1Norm + u₂.l1Norm)
    {z : FareyVertex} (hz : z ∈ (posRatBoundedIdeal R).vertexList) :
    ¬ ((u₁ : FareyVertex) < z ∧ z < (u₂ : FareyVertex)) := by
  rintro ⟨hl, hu⟩
  obtain ⟨a, b, ha, hb, hzx, hzy⟩ := he.exists_pos_linear_combination_of_between hl hu
  rw [IdealSet.vertexList_def] at hz
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_nil_iff, or_false,
    IdealSet.mem_sortedList, mem_posRatBoundedIdeal] at hz
  rcases hz with rfl | ⟨z', hz', rfl⟩ | rfl
  · exact (FareyVertex.zero_le _).not_gt hl
  · have : z'.l1Norm = a * u₁.l1Norm + b * u₂.l1Norm := by
      simp only [PosRatPair.l1Norm_def, PosRatPair.toVertex_x, PosRatPair.toVertex_y] at hzx hzy ⊢
      rw [hzx, hzy]; ring
    nlinarith
  · exact (FareyVertex.le_infty _).not_gt hu

private lemma posRatBoundedIdeal_adj_of_no_between {R : ℕ} {v w : PosRatPair}
    (hv : v ∈ posRatBoundedIdeal R) (hw : w ∈ posRatBoundedIdeal R) (hvw : v < w)
    (hno : ∀ z ∈ (posRatBoundedIdeal R).vertexList,
      ¬ ((v : FareyVertex) < z ∧ z < (w : FareyVertex))) :
    ∃ i : Fin (posRatBoundedIdeal R).m,
      (posRatBoundedIdeal R).vertex i.castSucc = (v : FareyVertex) ∧
      (posRatBoundedIdeal R).vertex i.succ = (w : FareyVertex) := by
  let c := posRatBoundedIdeal R
  have mem_vl : ∀ u ∈ c, (u : FareyVertex) ∈ c.vertexList := fun u hu ↦ by
    rw [IdealSet.vertexList_def]; exact List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map.mpr ⟨u, IdealSet.mem_sortedList.mpr hu, rfl⟩))
  obtain ⟨iv, hiv_lt, hiv_eq⟩ := List.mem_iff_getElem.mp (mem_vl v hv)
  obtain ⟨iw, hiw_lt, hiw_eq⟩ := List.mem_iff_getElem.mp (mem_vl w hw)
  have hpw := List.pairwise_iff_getElem.mp c.sortedLT_vertexList.pairwise
  have hiv_lt_iw : iv < iw := by
    by_contra hle; rcases eq_or_lt_of_le (show iw ≤ iv by omega) with heq | hlt
    · subst heq; exact hvw.ne (PosRatPair.toVertex_injective (hiv_eq.symm.trans hiw_eq))
    · exact hvw.not_gt (by simpa [hiw_eq, hiv_eq] using hpw iw iv hiw_lt hiv_lt hlt)
  have hiw_eq_succ : iw = iv + 1 := by
    by_contra hne; have h1 := hpw iv (iv + 1) hiv_lt (by omega) (by omega)
    have h2 := hpw (iv + 1) iw (by omega) hiw_lt (by omega); rw [hiv_eq] at h1; rw [hiw_eq] at h2
    exact hno (c.vertexList[iv + 1]'(by omega)) (List.getElem_mem _) ⟨h1, h2⟩
  have hiv_m : iv < c.m := by rw [c.length_vertexList] at hiw_lt; omega
  exact ⟨⟨iv, hiv_m⟩, hiv_eq, by simpa [IdealSet.vertex_def, hiw_eq_succ] using hiw_eq⟩

private lemma abs_potentialH_sub_of_edge {a b : PosRatPair}
    (h : IsFareyEdge (a : FareyVertex) (b : FareyVertex)) :
    |potentialH (b : FareyVertex) - potentialH (a : FareyVertex)| =
      1 / ((a.l1Norm : ℝ) * (b.l1Norm : ℝ)) := by
  have ha : (0 : ℝ) < a.l1Norm := by exact_mod_cast a.toVertex.one_le_l1Norm
  have hb : (0 : ℝ) < b.l1Norm := by exact_mod_cast b.toVertex.one_le_l1Norm
  rw [potentialH_sub_potentialH_of_isFareyEdge h, potentialEdge, PosRatPair.l1Norm_toVertex,
    PosRatPair.l1Norm_toVertex, abs_of_pos (div_pos zero_lt_one (mul_pos ha hb))]

/-- **Erratum counterexample (`fib.tex:3720-3722`)**: for every $R \ge 1$, the pair
$(R, 1) \in \underline{\mathbb{Q}}^+$ has $\ell^1$ norm $R + 1 > R$ and therefore does not belong
to $c_R = \{v \in \underline{\mathbb{Q}}^+ \mid |v|_1 \le R\}$ (showing that `fib.tex:3720` shifts
$R$ by $1$). -/
theorem not_mem_posRatBoundedIdeal_R_one {R : ℕ} (hR : 1 ≤ R) :
    (⟨R, 1, hR, Nat.one_pos, Nat.coprime_one_right R⟩ : PosRatPair) ∉ posRatBoundedIdeal R := by
  rw [mem_posRatBoundedIdeal, PosRatPair.l1Norm_def]; simp

/-- First positive vertex of $c_R = \{v \in \underline{\mathbb{Q}}^+ \mid |v|_1 \le R\}$
for $R \ge 2$ (`fib.tex:3720-3722`, repaired): $c_1 = (R - 1, 1)$ with
$|H(c_1) - H(\underline{0})| = 1 / R$. -/
theorem posRatBoundedIdeal_vertex_one {R : ℕ} (hR : 2 ≤ R) :
    (posRatBoundedIdeal R).vertex ⟨1, by have := posRatBoundedIdeal_two_le_m hR; omega⟩ =
      (⟨R - 1, 1, by omega, Nat.one_pos, Nat.coprime_one_right _⟩ : PosRatPair) ∧
    |potentialH ((posRatBoundedIdeal R).vertex
        ⟨1, by have := posRatBoundedIdeal_two_le_m hR; omega⟩) -
      potentialH ((posRatBoundedIdeal R).vertex 0)| = 1 / (R : ℝ) := by
  let u₁ : PosRatPair := ⟨R - 1, 1, by omega, Nat.one_pos, Nat.coprime_one_right _⟩
  have hH1 : potentialH ((posRatBoundedIdeal R).vertex
      ⟨1, by have := posRatBoundedIdeal_two_le_m hR; omega⟩) = 1 / (R : ℝ) := by
    rw [potentialH_posRatBoundedIdeal_vertex_eq_fareyElem (by omega : 1 ≤ R),
      Rat.fareyElem_one (by omega : 1 ≤ R)]; simp
  have hu1_rat : (u₁ : FareyVertex).potentialRat = 1 / (R : ℚ) := by
    have hR1 : ((R - 1 : ℕ) : ℚ) + 1 = (R : ℚ) := by exact_mod_cast (by omega : R - 1 + 1 = R)
    simp [u₁, FareyVertex.potentialRat, hR1]
  have hv1 : (posRatBoundedIdeal R).vertex
      ⟨1, by have := posRatBoundedIdeal_two_le_m hR; omega⟩ = (u₁ : FareyVertex) :=
    FareyVertex.strictMono_potentialRat.injective (Rat.cast_injective
      (by rw [coe_potentialRat, coe_potentialRat, hH1, ← coe_potentialRat, hu1_rat]; simp))
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  exact ⟨hv1, by
    rw [hH1, IdealSet.vertex_zero, potentialH_zero, sub_zero, abs_of_pos (div_pos one_pos hR_pos)]⟩

/-- Second positive vertex of $c_R$ for $R \ge 3$ (`fib.tex:3720-3722`, repaired):
$c_2 = (R - 2, 1)$ with $|H(c_2) - H(c_1)| = 1 / ((R - 1) R)$. -/
theorem posRatBoundedIdeal_vertex_two {R : ℕ} (hR : 3 ≤ R) :
    (posRatBoundedIdeal R).vertex ⟨2, by have := posRatBoundedIdeal_three_le_m hR; omega⟩ =
      (⟨R - 2, 1, by omega, Nat.one_pos, Nat.coprime_one_right _⟩ : PosRatPair) ∧
    |potentialH ((posRatBoundedIdeal R).vertex
        ⟨2, by have := posRatBoundedIdeal_three_le_m hR; omega⟩) -
      potentialH ((posRatBoundedIdeal R).vertex
        ⟨1, by have := posRatBoundedIdeal_two_le_m (by omega : 2 ≤ R); omega⟩)| =
      1 / (((R : ℝ) - 1) * (R : ℝ)) := by
  let c := posRatBoundedIdeal R
  let u₁ : PosRatPair := ⟨R - 1, 1, by omega, Nat.one_pos, Nat.coprime_one_right _⟩
  let u₂ : PosRatPair := ⟨R - 2, 1, by omega, Nat.one_pos, Nat.coprime_one_right _⟩
  have hu₁ : u₁ ∈ c := mem_posRatBoundedIdeal.mpr (by rw [PosRatPair.l1Norm_def]; dsimp [u₁]; omega)
  have hu₂ : u₂ ∈ c := mem_posRatBoundedIdeal.mpr (by rw [PosRatPair.l1Norm_def]; dsimp [u₂]; omega)
  have hedge : IsFareyEdge (u₁ : FareyVertex) (u₂ : FareyVertex) := by
    rw [isFareyEdge_iff]; dsimp [u₁, u₂]; zify [show 1 ≤ R by omega, show 2 ≤ R by omega]; ring
  obtain ⟨i, hi1, hi2⟩ := posRatBoundedIdeal_adj_of_no_between hu₁ hu₂ hedge.lt fun z hz ↦
    posRatBoundedIdeal_no_between_of_isFareyEdge hedge
      (by simp [PosRatPair.l1Norm_def, u₁, u₂]; omega) hz
  have hv1 := (posRatBoundedIdeal_vertex_one (by omega : 2 ≤ R)).1
  have hi_val : i.1 = 1 := congrArg Fin.val (c.strictMono_vertex.injective (hi1.trans hv1.symm))
  have hv2 : (posRatBoundedIdeal R).vertex
      ⟨2, by have := posRatBoundedIdeal_three_le_m hR; omega⟩ = (u₂ : FareyVertex) :=
    (congrArg c.vertex (Fin.ext (by simp [hi_val]))).trans hi2
  refine ⟨hv2, ?_⟩; rw [hv2, hv1, abs_potentialH_sub_of_edge hedge, PosRatPair.l1Norm_def,
    PosRatPair.l1Norm_def]; dsimp [u₁, u₂]
  have h1 : ((R - 1 + 1 : ℕ) : ℝ) = (R : ℝ) := by exact_mod_cast (by omega : R - 1 + 1 = R)
  have h2 : ((R - 2 + 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by
    rw [show R - 2 + 1 = R - 1 by omega, Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_one]
  rw [h1, h2]; ring

/-- Adjacency and spacing bounds along the positive fin $f_v^+$ of an old vertex $v \in c_R$
(`fib.tex:3712-3719`): if $w = v_+ + m v$ ($m \ge 1$) is the last element of $f_v^+$ in $c_R$,
then $(v, w)$ is an adjacent edge of $\partial c_R$ with gap
$|H(w) - H(v)| = 1 / (|v|_1 |w|_1) \le 3 / (|v|_1 (R + |v_+|_1))$, while for $m \ge 2$ the
preceding fin element $w' = v_+ + (m - 1) v$ satisfies $(w, w') \in \partial c_R$ with
$|H(w') - H(w)| = 1 / (|w|_1 |w'|_1) \le 6 / (R (R + |v|_1))$ whenever $3 |v|_1 \le R$. -/
theorem posRatBoundedIdeal_posFin_spacing {R : ℕ} {v : PosRatPair} (hv : v ∈ posRatBoundedIdeal R)
    {m : ℕ} (hm1 : 1 ≤ m) (hm_le : v.upperVertex.l1Norm + m * v.l1Norm ≤ R)
    (hm_gt : R < v.upperVertex.l1Norm + (m + 1) * v.l1Norm) :
    let c := posRatBoundedIdeal R
    let w := v.posFinAt (m - 1)
    (∃ i : Fin c.m, c.vertex i.castSucc = (v : FareyVertex) ∧
        c.vertex i.succ = (w : FareyVertex)) ∧
      |potentialH (w : FareyVertex) - potentialH (v : FareyVertex)| =
        1 / ((v.l1Norm : ℝ) * (w.l1Norm : ℝ)) ∧
      |potentialH (w : FareyVertex) - potentialH (v : FareyVertex)| ≤
        3 / ((v.l1Norm : ℝ) * ((R : ℝ) + (v.upperVertex.l1Norm : ℝ))) ∧
      (2 ≤ m → let w' := v.posFinAt (m - 2)
        (∃ j : Fin c.m, c.vertex j.castSucc = (w : FareyVertex) ∧
            c.vertex j.succ = (w' : FareyVertex)) ∧
          |potentialH (w' : FareyVertex) - potentialH (w : FareyVertex)| =
            1 / ((w.l1Norm : ℝ) * (w'.l1Norm : ℝ)) ∧
          (3 * v.l1Norm ≤ R →
            |potentialH (w' : FareyVertex) - potentialH (w : FareyVertex)| ≤
              6 / ((R : ℝ) * ((R : ℝ) + (v.l1Norm : ℝ))))) := by
  intro c w
  have hw_l1 : w.l1Norm = v.upperVertex.l1Norm + m * v.l1Norm := by
    simp only [w, PosRatPair.l1Norm_def, PosRatPair.posFinAt_x, PosRatPair.posFinAt_y,
      FareyVertex.l1Norm_def, Nat.sub_add_cancel hm1]; ring
  have hw_mem : w ∈ c := mem_posRatBoundedIdeal.mpr (by rw [hw_l1]; exact hm_le)
  have hvw_edge : IsFareyEdge (v : FareyVertex) (w : FareyVertex) := by
    simpa only [w, PosRatPair.toVertex_posFinAt, PosRatPair.posFinElem_def,
      Nat.sub_add_cancel hm1] using v.isFareyEdge_self_upperVertex.isFareyEdge_addMulLeft m
  have hsucc : (m + 1) * v.l1Norm = m * v.l1Norm + v.l1Norm := by ring
  have hadj := posRatBoundedIdeal_adj_of_no_between hv hw_mem hvw_edge.lt fun z hz ↦
    posRatBoundedIdeal_no_between_of_isFareyEdge hvw_edge
      (by have : v.upperVertex.l1Norm + (m + 1) * v.l1Norm = v.l1Norm + w.l1Norm := by
            rw [hw_l1, hsucc]; ring
          omega) hz
  have hv_pos : (0 : ℝ) < v.l1Norm := by exact_mod_cast v.toVertex.one_le_l1Norm
  have hw_pos : (0 : ℝ) < w.l1Norm := by exact_mod_cast w.toVertex.one_le_l1Norm
  have hgap_eq := abs_potentialH_sub_of_edge hvw_edge
  have h3w : (R : ℝ) + (v.upperVertex.l1Norm : ℝ) ≤ 3 * (w.l1Norm : ℝ) := by
    exact_mod_cast (by
      have : v.l1Norm ≤ w.l1Norm := hw_l1 ▸ le_add_of_le_right (Nat.le_mul_of_pos_left _ hm1)
      have : v.upperVertex.l1Norm ≤ w.l1Norm := by rw [hw_l1]; omega
      linarith [hm_gt, hsucc, hw_l1] : R + v.upperVertex.l1Norm ≤ 3 * w.l1Norm)
  have hgap_le : |potentialH (w : FareyVertex) - potentialH (v : FareyVertex)| ≤
      3 / ((v.l1Norm : ℝ) * ((R : ℝ) + (v.upperVertex.l1Norm : ℝ))) := by
    have hup_pos : (0 : ℝ) < v.upperVertex.l1Norm := by exact_mod_cast v.upperVertex.one_le_l1Norm
    rw [hgap_eq, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  refine ⟨hadj, hgap_eq, hgap_le, fun hm2 ↦ ?_⟩; let w' := v.posFinAt (m - 2)
  have hw'_l1 : w'.l1Norm = v.upperVertex.l1Norm + (m - 1) * v.l1Norm := by
    simp only [w', PosRatPair.l1Norm_def, PosRatPair.posFinAt_x, PosRatPair.posFinAt_y,
      FareyVertex.l1Norm_def, show m - 2 + 1 = m - 1 by omega]; ring
  have hw'_mem : w' ∈ c := mem_posRatBoundedIdeal.mpr (by
    have := Nat.mul_le_mul_right v.l1Norm (Nat.sub_le m 1); rw [hw'_l1]; omega)
  have hww'_edge : IsFareyEdge (w : FareyVertex) (w' : FareyVertex) := by
    rw [isFareyEdge_iff]; simp only [w, w', PosRatPair.toVertex_posFinAt, PosRatPair.posFinElem_x,
      PosRatPair.posFinElem_y, Nat.sub_add_cancel hm1, show m - 2 + 1 = m - 1 by omega]
    have hdet := isFareyEdge_iff.mp v.isFareyEdge_self_upperVertex
    simp only [PosRatPair.toVertex_x, PosRatPair.toVertex_y] at hdet
    push_cast; rw [Int.ofNat_sub hm1]; linear_combination hdet
  have hww'_sum : R < w.l1Norm + w'.l1Norm := by
    have hvw_le : v.l1Norm ≤ w'.l1Norm :=
      hw'_l1 ▸ le_add_of_le_right (Nat.le_mul_of_pos_left _ (by omega : 0 < m - 1))
    have : v.upperVertex.l1Norm + (m + 1) * v.l1Norm ≤ w.l1Norm + w'.l1Norm := by
      rw [hw_l1, hsucc]; omega
    omega
  have hadj' := posRatBoundedIdeal_adj_of_no_between hw_mem hw'_mem hww'_edge.lt
    fun z hz ↦ posRatBoundedIdeal_no_between_of_isFareyEdge hww'_edge hww'_sum hz
  refine ⟨hadj', abs_potentialH_sub_of_edge hww'_edge, fun h3v ↦ ?_⟩
  rw [abs_potentialH_sub_of_edge hww'_edge]
  have hw'_pos : (0 : ℝ) < w'.l1Norm := by exact_mod_cast w'.toVertex.one_le_l1Norm
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hw_gt_R : (2 : ℝ) * (R : ℝ) ≤ 3 * (w.l1Norm : ℝ) :=
    by exact_mod_cast (by linarith [hm_gt, hsucc, hw_l1] : 2 * R ≤ 3 * w.l1Norm)
  have hw'_gt_R : (R : ℝ) + (v.l1Norm : ℝ) ≤ 4 * (w'.l1Norm : ℝ) := by
    have hwm : m * v.l1Norm = (m - 1) * v.l1Norm + v.l1Norm := by
      have := add_mul (m - 1) 1 v.l1Norm; rwa [Nat.sub_add_cancel hm1, one_mul] at this
    have : w.l1Norm = w'.l1Norm + v.l1Norm := by rw [hw_l1, hw'_l1, hwm]; ring
    exact_mod_cast (by linarith [hm_gt, hsucc, hw_l1] : R + v.l1Norm ≤ 4 * w'.l1Norm)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-- Adjacency and spacing bounds along the negative fin $f_v^-$ of an old vertex $v \in c_R$
(`fib.tex:3712-3719`): if $w = v_- + m v$ ($m \ge 1$) is the last element of $f_v^-$ in $c_R$,
then $(w, v)$ is an adjacent edge of $\partial c_R$ with gap
$|H(v) - H(w)| = 1 / (|w|_1 |v|_1) \le 3 / (|v|_1 (R + |v_-|_1))$, while for $m \ge 2$ the
preceding fin element $w' = v_- + (m - 1) v$ satisfies $(w', w) \in \partial c_R$ with
$|H(w) - H(w')| = 1 / (|w'|_1 |w|_1) \le 6 / (R (R + |v|_1))$ whenever $3 |v|_1 \le R$. -/
theorem posRatBoundedIdeal_negFin_spacing {R : ℕ} {v : PosRatPair} (hv : v ∈ posRatBoundedIdeal R)
    {m : ℕ} (hm1 : 1 ≤ m) (hm_le : v.lowerVertex.l1Norm + m * v.l1Norm ≤ R)
    (hm_gt : R < v.lowerVertex.l1Norm + (m + 1) * v.l1Norm) :
    let c := posRatBoundedIdeal R
    let w := v.negFinAt (m - 1)
    (∃ i : Fin c.m, c.vertex i.castSucc = (w : FareyVertex) ∧
        c.vertex i.succ = (v : FareyVertex)) ∧
      |potentialH (v : FareyVertex) - potentialH (w : FareyVertex)| =
        1 / ((w.l1Norm : ℝ) * (v.l1Norm : ℝ)) ∧
      |potentialH (v : FareyVertex) - potentialH (w : FareyVertex)| ≤
        3 / ((v.l1Norm : ℝ) * ((R : ℝ) + (v.lowerVertex.l1Norm : ℝ))) ∧
      (2 ≤ m → let w' := v.negFinAt (m - 2)
        (∃ j : Fin c.m, c.vertex j.castSucc = (w' : FareyVertex) ∧
            c.vertex j.succ = (w : FareyVertex)) ∧
          |potentialH (w : FareyVertex) - potentialH (w' : FareyVertex)| =
            1 / ((w'.l1Norm : ℝ) * (w.l1Norm : ℝ)) ∧
          (3 * v.l1Norm ≤ R →
            |potentialH (w : FareyVertex) - potentialH (w' : FareyVertex)| ≤
              6 / ((R : ℝ) * ((R : ℝ) + (v.l1Norm : ℝ))))) := by
  intro c w
  have hw_l1 : w.l1Norm = v.lowerVertex.l1Norm + m * v.l1Norm := by
    simp only [w, PosRatPair.l1Norm_def, PosRatPair.negFinAt_x, PosRatPair.negFinAt_y,
      FareyVertex.l1Norm_def, Nat.sub_add_cancel hm1]; ring
  have hw_mem : w ∈ c := mem_posRatBoundedIdeal.mpr (by rw [hw_l1]; exact hm_le)
  have hwv_edge : IsFareyEdge (w : FareyVertex) (v : FareyVertex) := by
    simpa only [w, PosRatPair.toVertex_negFinAt, PosRatPair.negFinElem_def,
      Nat.sub_add_cancel hm1] using v.isFareyEdge_lowerVertex_self.isFareyEdge_addMulRight m
  have hsucc : (m + 1) * v.l1Norm = m * v.l1Norm + v.l1Norm := by ring
  have hadj := posRatBoundedIdeal_adj_of_no_between hw_mem hv hwv_edge.lt fun z hz ↦
    posRatBoundedIdeal_no_between_of_isFareyEdge hwv_edge
      (by have : v.lowerVertex.l1Norm + (m + 1) * v.l1Norm = w.l1Norm + v.l1Norm := by
            rw [hw_l1, hsucc]; ring
          omega) hz
  have hv_pos : (0 : ℝ) < v.l1Norm := by exact_mod_cast v.toVertex.one_le_l1Norm
  have hw_pos : (0 : ℝ) < w.l1Norm := by exact_mod_cast w.toVertex.one_le_l1Norm
  have hgap_eq := abs_potentialH_sub_of_edge hwv_edge
  have h3w : (R : ℝ) + (v.lowerVertex.l1Norm : ℝ) ≤ 3 * (w.l1Norm : ℝ) := by
    exact_mod_cast (by
      have : v.l1Norm ≤ w.l1Norm := hw_l1 ▸ le_add_of_le_right (Nat.le_mul_of_pos_left _ hm1)
      have : v.lowerVertex.l1Norm ≤ w.l1Norm := by rw [hw_l1]; omega
      linarith [hm_gt, hsucc, hw_l1] : R + v.lowerVertex.l1Norm ≤ 3 * w.l1Norm)
  have hgap_le : |potentialH (v : FareyVertex) - potentialH (w : FareyVertex)| ≤
      3 / ((v.l1Norm : ℝ) * ((R : ℝ) + (v.lowerVertex.l1Norm : ℝ))) := by
    have hlo_pos : (0 : ℝ) < v.lowerVertex.l1Norm := by exact_mod_cast v.lowerVertex.one_le_l1Norm
    rw [hgap_eq, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  refine ⟨hadj, hgap_eq, hgap_le, fun hm2 ↦ ?_⟩; let w' := v.negFinAt (m - 2)
  have hw'_l1 : w'.l1Norm = v.lowerVertex.l1Norm + (m - 1) * v.l1Norm := by
    simp only [w', PosRatPair.l1Norm_def, PosRatPair.negFinAt_x, PosRatPair.negFinAt_y,
      FareyVertex.l1Norm_def, show m - 2 + 1 = m - 1 by omega]; ring
  have hw'_mem : w' ∈ c := mem_posRatBoundedIdeal.mpr (by
    have := Nat.mul_le_mul_right v.l1Norm (Nat.sub_le m 1); rw [hw'_l1]; omega)
  have hw'w_edge : IsFareyEdge (w' : FareyVertex) (w : FareyVertex) := by
    rw [isFareyEdge_iff]; simp only [w, w', PosRatPair.toVertex_negFinAt, PosRatPair.negFinElem_x,
      PosRatPair.negFinElem_y, Nat.sub_add_cancel hm1, show m - 2 + 1 = m - 1 by omega]
    have hdet := isFareyEdge_iff.mp v.isFareyEdge_lowerVertex_self
    simp only [PosRatPair.toVertex_x, PosRatPair.toVertex_y] at hdet
    push_cast; rw [Int.ofNat_sub hm1]; linear_combination hdet
  have hw'w_sum : R < w'.l1Norm + w.l1Norm := by
    have hvw_le : v.l1Norm ≤ w'.l1Norm :=
      hw'_l1 ▸ le_add_of_le_right (Nat.le_mul_of_pos_left _ (by omega : 0 < m - 1))
    have : v.lowerVertex.l1Norm + (m + 1) * v.l1Norm ≤ w'.l1Norm + w.l1Norm := by
      rw [hw_l1, hsucc]; omega
    omega
  have hadj' := posRatBoundedIdeal_adj_of_no_between hw'_mem hw_mem hw'w_edge.lt
    fun z hz ↦ posRatBoundedIdeal_no_between_of_isFareyEdge hw'w_edge hw'w_sum hz
  refine ⟨hadj', abs_potentialH_sub_of_edge hw'w_edge, fun h3v ↦ ?_⟩
  rw [abs_potentialH_sub_of_edge hw'w_edge]
  have hw'_pos : (0 : ℝ) < w'.l1Norm := by exact_mod_cast w'.toVertex.one_le_l1Norm
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hw_gt_R : (2 : ℝ) * (R : ℝ) ≤ 3 * (w.l1Norm : ℝ) :=
    by exact_mod_cast (by linarith [hm_gt, hsucc, hw_l1] : 2 * R ≤ 3 * w.l1Norm)
  have hw'_gt_R : (R : ℝ) + (v.l1Norm : ℝ) ≤ 4 * (w'.l1Norm : ℝ) := by
    have hwm : m * v.l1Norm = (m - 1) * v.l1Norm + v.l1Norm := by
      have := add_mul (m - 1) 1 v.l1Norm; rwa [Nat.sub_add_cancel hm1, one_mul] at this
    have : w.l1Norm = w'.l1Norm + v.l1Norm := by rw [hw_l1, hw'_l1, hwm]; ring
    exact_mod_cast (by linarith [hm_gt, hsucc, hw_l1] : R + v.l1Norm ≤ 4 * w'.l1Norm)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

end Papers.arxiv_2105_14537
