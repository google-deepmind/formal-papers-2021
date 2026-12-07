module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shai Haran,
"Meditations on the Farey Fractal", arXiv:2105.14537 (v2),
https://arxiv.org/abs/2105.14537. Original paper copyright (c) 2021 Shai Haran,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2105_14537.CoronaDNA
public import Papers.arxiv_2105_14537.CoronaExamples

import Mathlib.Tactic

/-!
# Iterated Linear-Norm Coronas, Boundary Fin Parameters, and Floor Formulas

Formalization of the first half of Section 9 ((9.1)--(9.10),
`fib.tex:3243--3403`) of Shai Haran, *Meditations on the Farey Fractal* (`arXiv:2105.14537v2`),
proved under standard Lean axioms.

## Main declarations

- Equation (9.1): `linearCoronaIter`, `fibNorm_linearNorm`, `mem_linearCoronaIter_fibNorm_iff`,
  `mem_linearCoronaIter_iff`, `mem_linearCoronaIter_pred_iff`, `nonempty_linearCoronaIter_iff`,
  `lt_height_linearCorona_iff`, `linearDnaEntry`, `linearCoronaIter_pred_eq_compVecCorona`.
- Equations (9.2)--(9.5): `FareyVertex.extUpper`, `FareyVertex.extLower`,
  `IsFareyEdge.posFinOffset`, `IsFareyEdge.negFinOffset`, `linearCoronaIter_edge_fin_cases`,
  `posFin_mem_and_fibNorm_bounds`, `negFin_mem_and_fibNorm_bounds`.
- Equations (9.6)--(9.10): `abs_dnaLayer_eq_floor_posFin`, `dnaLayer_eq_floor_negFin`,
  `not_both_edge_thresholds`, `dnaLayer_neg_iff`, `posFin_nonzero_properties`,
  `dnaLayer_pos_iff`, `negFin_nonzero_properties`.

## Source correspondence

- Equation (9.1): `Papers.arxiv_2105_14537.linearCoronaIter`,
  `Papers.arxiv_2105_14537.mem_linearCoronaIter_iff`,
  `Papers.arxiv_2105_14537.mem_linearCoronaIter_pred_iff`,
  `Papers.arxiv_2105_14537.linearDnaEntry`,
  `Papers.arxiv_2105_14537.linearCoronaIter_pred_eq_compVecCorona`.
- Equation (9.2): `Papers.arxiv_2105_14537.linearCoronaIter_edge_fin_cases`.
- Equations (9.3)--(9.5): `Papers.arxiv_2105_14537.posFin_mem_and_fibNorm_bounds`,
  `Papers.arxiv_2105_14537.negFin_mem_and_fibNorm_bounds`.
- Equation (9.6): `Papers.arxiv_2105_14537.abs_dnaLayer_eq_floor_posFin`.
- Equation (9.7): `Papers.arxiv_2105_14537.dnaLayer_eq_floor_negFin`.
- Equations (9.8)--(9.9): `Papers.arxiv_2105_14537.dnaLayer_neg_iff`,
  `Papers.arxiv_2105_14537.posFin_nonzero_properties`.
- Equation (9.10): `Papers.arxiv_2105_14537.dnaLayer_pos_iff`,
  `Papers.arxiv_2105_14537.negFin_nonzero_properties`,
  `Papers.arxiv_2105_14537.not_both_edge_thresholds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_14537

/-! ### Part 1: Iterated Linear-Norm Coronas ((9.1)) -/

/-- Iterated $\Phi$-pullback $c^k = \Phi^k c_R^{(\alpha, \beta)} \in \mathcal{K}$ of the
linear-norm corona ((9.1)). -/
@[expose] noncomputable def linearCoronaIter {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (R : ℝ)
    (k : ℕ) : IdealSet.Corona :=
  (linearCorona hα hβ R).iterPhi k

/-- Definitional unfolding of `linearCoronaIter`. -/
theorem linearCoronaIter_def {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (R : ℝ) (k : ℕ) :
    linearCoronaIter hα hβ R k = (linearCorona hα hβ R).iterPhi k := rfl

/-- Zeroth iterate of `linearCoronaIter`. -/
@[simp] theorem linearCoronaIter_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (R : ℝ) :
    linearCoronaIter hα hβ R 0 = linearCorona hα hβ R := rfl

/-- One-step recursion $c^{k+1} = \Phi(c^k)$ for `linearCoronaIter`. -/
theorem linearCoronaIter_succ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (R : ℝ) (k : ℕ) :
    linearCoronaIter hα hβ R (k + 1) = IdealSet.phiCorona (linearCoronaIter hα hβ R k) :=
  IdealSet.Corona.iterPhi_succ k (linearCorona hα hβ R)

/-- Strict positivity of `linearNorm` for $\alpha, \beta > 0$. -/
theorem linearNorm_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (v : PosRatPair) :
    0 < linearNorm α β v := by
  rw [linearNorm_def]
  exact add_pos (mul_pos hα (Nat.cast_pos.mpr v.x_pos)) (mul_pos hβ (Nat.cast_pos.mpr v.y_pos))

/-- Evaluation $|\underline{0}|_{(\alpha, \beta)} = \alpha$ of `vertexLinearNorm` at
$\underline{0}$. -/
@[simp] theorem vertexLinearNorm_zero_eq (α β : ℝ) :
    vertexLinearNorm α β FareyVertex.zero = α := by
  simp [vertexLinearNorm_def]

/-- Evaluation $|\underline{\infty}|_{(\alpha, \beta)} = \beta$ of `vertexLinearNorm` at
$\underline{\infty}$. -/
@[simp] theorem vertexLinearNorm_infty_eq (α β : ℝ) :
    vertexLinearNorm α β FareyVertex.infty = β := by
  simp [vertexLinearNorm_def]

/-- Compatibility of `vertexLinearNorm` with the coercion $\underline{\mathbb{Q}}^+ \hookrightarrow
\mathcal{G}_0$. -/
@[simp] theorem vertexLinearNorm_coe_eq (α β : ℝ) (v : PosRatPair) :
    vertexLinearNorm α β (v : FareyVertex) = linearNorm α β v := rfl

/-- Evaluation of `linearNorm` on the upper Fibonacci shift `fibUpperShift`. -/
theorem linearNorm_fibUpperShift (α β : ℝ) (v : PosRatPair) (k : ℕ) :
    linearNorm α β (v.fibUpperShift k) =
      (Nat.fib (k + 2) : ℝ) * vertexLinearNorm α β v.upperVertex +
        (Nat.fib (k + 1) : ℝ) * vertexLinearNorm α β v.lowerVertex := by
  simp only [linearNorm_def, vertexLinearNorm_def, PosRatPair.fibUpperShift_x,
    PosRatPair.fibUpperShift_y, Nat.cast_add, Nat.cast_mul]
  ring

/-- Evaluation of `linearNorm` on the lower Fibonacci shift `fibLowerShift`. -/
theorem linearNorm_fibLowerShift (α β : ℝ) (v : PosRatPair) (k : ℕ) :
    linearNorm α β (v.fibLowerShift k) =
      (Nat.fib (k + 1) : ℝ) * vertexLinearNorm α β v.upperVertex +
        (Nat.fib (k + 2) : ℝ) * vertexLinearNorm α β v.lowerVertex := by
  simp only [linearNorm_def, vertexLinearNorm_def, PosRatPair.fibLowerShift_x,
    PosRatPair.fibLowerShift_y, Nat.cast_add, Nat.cast_mul]
  ring

/-- Explicit formula for the $k$-th Fibonacci norm $|v|_k$ associated to a linear norm
(`fib.tex:3248--3251`). -/
theorem fibNorm_linearNorm (α β : ℝ) (k : ℕ) (v : PosRatPair) :
    fibNorm (linearNorm α β) k v =
      max ((Nat.fib (k + 2) : ℝ) * vertexLinearNorm α β v.upperVertex +
          (Nat.fib (k + 1) : ℝ) * vertexLinearNorm α β v.lowerVertex)
        ((Nat.fib (k + 1) : ℝ) * vertexLinearNorm α β v.upperVertex +
          (Nat.fib (k + 2) : ℝ) * vertexLinearNorm α β v.lowerVertex) := by
  rw [fibNorm_def, linearNorm_fibUpperShift, linearNorm_fibLowerShift]

/-- Membership in $\Phi^k c_R^{(\alpha, \beta)}$ in terms of `fibNorm` ((9.1)). -/
theorem mem_linearCoronaIter_fibNorm_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (R : ℝ)
    (k : ℕ) {v : PosRatPair} :
    v ∈ (linearCoronaIter hα hβ R k).1 ↔ fibNorm (linearNorm α β) k v ≤ R := by
  have hpm : IsPointwiseMonotone (posRatNorm (linearProdNorm α β)) :=
    isPointwiseMonotone_posRatNorm (isProdPointwiseMono_linearProdNorm hα.le hβ.le)
  have h := mem_iterate_phiCorona_fundCorona_of_pointwiseMono hpm R (finite_linearNorm hα hβ R)
    k (v := v)
  have hlc : linearCorona hα hβ R =
      fundCorona hpm.isFundMonotone R (finite_linearNorm hα hβ R) := rfl
  have hfn : posRatNorm (linearProdNorm α β) = linearNorm α β := by
    funext u; exact posRatNorm_linearProdNorm α β u
  simpa only [linearCoronaIter_def, IdealSet.Corona.iterPhi_def, hlc, hfn] using h

/-- Explicit Fibonacci-weighted vertex-norm characterization of $c^k = \Phi^k c_R^{(\alpha, \beta)}$
((9.1)). -/
theorem mem_linearCoronaIter_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (R : ℝ) (k : ℕ)
    {v : PosRatPair} :
    v ∈ (linearCoronaIter hα hβ R k).1 ↔
      (Nat.fib (k + 2) : ℝ) * vertexLinearNorm α β v.upperVertex +
          (Nat.fib (k + 1) : ℝ) * vertexLinearNorm α β v.lowerVertex ≤ R ∧
        (Nat.fib (k + 1) : ℝ) * vertexLinearNorm α β v.upperVertex +
          (Nat.fib (k + 2) : ℝ) * vertexLinearNorm α β v.lowerVertex ≤ R := by
  rw [mem_linearCoronaIter_fibNorm_iff hα hβ R k, fibNorm_linearNorm, max_le_iff]

/-- Explicit characterization of $c^{n-1} = \Phi^{n-1} c_R^{(\alpha, \beta)}$ for $n \ge 1$
((9.1), `fib.tex:3248--3249`). -/
theorem mem_linearCoronaIter_pred_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (R : ℝ) {n : ℕ}
    (hn : 1 ≤ n) {v : PosRatPair} :
    v ∈ (linearCoronaIter hα hβ R (n - 1)).1 ↔
      (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β v.upperVertex +
          (Nat.fib n : ℝ) * vertexLinearNorm α β v.lowerVertex ≤ R ∧
        (Nat.fib n : ℝ) * vertexLinearNorm α β v.upperVertex +
          (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β v.lowerVertex ≤ R := by
  rw [mem_linearCoronaIter_iff hα hβ R (n - 1), show n - 1 + 2 = n + 1 by omega,
    show n - 1 + 1 = n by omega]

private lemma idealSet_nonempty_iff_one_mem (c : IdealSet) :
    c.carrier.Nonempty ↔ PosRatPair.one ∈ c :=
  ⟨fun ⟨v, hv⟩ ↦ c.closed_tree hv (PosRatPair.one_treeLE v), fun h ↦ ⟨PosRatPair.one, h⟩⟩

/-- Nonemptiness criterion for $\Phi^k c_R^{(\alpha, \beta)}$ in terms of $(\alpha, \beta, R)$. -/
theorem nonempty_linearCoronaIter_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (R : ℝ) (k : ℕ) :
    (linearCoronaIter hα hβ R k).1.carrier.Nonempty ↔
      (Nat.fib (k + 2) : ℝ) * β + (Nat.fib (k + 1) : ℝ) * α ≤ R ∧
        (Nat.fib (k + 1) : ℝ) * β + (Nat.fib (k + 2) : ℝ) * α ≤ R := by
  rw [idealSet_nonempty_iff_one_mem, mem_linearCoronaIter_iff hα hβ R k,
    PosRatPair.upperVertex_one, PosRatPair.lowerVertex_one, vertexLinearNorm_infty_eq,
    vertexLinearNorm_zero_eq]

/-- Height comparison $k < \mathrm{ht}(c_R^{(\alpha, \beta)})$ is equivalent to nonemptiness of
$\Phi^k c_R^{(\alpha, \beta)}$. -/
theorem lt_height_linearCorona_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (R : ℝ) (k : ℕ) :
    k < (linearCorona hα hβ R).height ↔ (linearCoronaIter hα hβ R k).1.carrier.Nonempty := by
  rw [linearCoronaIter_def, IdealSet.Corona.nonempty_iff_ne_empty, ← not_le,
    IdealSet.Corona.height_le_iff]

/-- Identification of `(linearCorona hα hβ R).layerDeg (n - 1 + 1)` with the degree $m$ of
`linearCoronaIter hα hβ R n` for $n \ge 1$. -/
theorem layerDeg_pred_succ_eq_m {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (R : ℝ) {n : ℕ}
    (hn : 1 ≤ n) :
    (linearCorona hα hβ R).layerDeg (n - 1 + 1) = (linearCoronaIter hα hβ R n).1.m := by
  rw [IdealSet.Corona.layerDeg_def, ← linearCoronaIter_def, show n - 1 + 1 = n by omega]

/-- The $n$-th layer DNA vector $\lambda^n \in \mathbb{Z}\partial(\Phi^n c_R^{(\alpha, \beta)})$
indexed directly over `Fin (linearCoronaIter hα hβ R n).1.m` ((9.1)). -/
@[expose] noncomputable def linearDnaEntry {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (R : ℝ) {n : ℕ}
    (hn : 1 ≤ n) (r : Fin (linearCoronaIter hα hβ R n).1.m) : ℤ :=
  (linearCorona hα hβ R).dnaLayer (n - 1)
    (r.cast (layerDeg_pred_succ_eq_m hα hβ R hn).symm)

/-- Definitional unfolding of `linearDnaEntry`. -/
theorem linearDnaEntry_def {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (R : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (r : Fin (linearCoronaIter hα hβ R n).1.m) :
    linearDnaEntry hα hβ R hn r =
      (linearCorona hα hβ R).dnaLayer (n - 1)
        (r.cast (layerDeg_pred_succ_eq_m hα hβ R hn).symm) := rfl

private lemma compVecCorona_cast_eq {b₁ b₂ : IdealSet.Corona} (hb : b₁ = b₂)
    {ν₁ : Fin b₁.1.m → ℤ} {ν₂ : Fin b₂.1.m → ℤ}
    (hν : ∀ i : Fin b₂.1.m,
      ν₁ (i.cast (congrArg (fun x : IdealSet.Corona ↦ x.1.m) hb.symm)) = ν₂ i) :
    IdealSet.compVecCorona b₁ ν₁ = IdealSet.compVecCorona b₂ ν₂ := by
  subst hb; congr 1; funext i; exact hν i

/-- Layerwise corona factorization $c^{n-1} = c^n \circ \lambda^n$ when $c^{n-1}$ is nonempty
((9.1), `fib.tex:3252`). -/
theorem linearCoronaIter_pred_eq_compVecCorona {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {R : ℝ}
    {n : ℕ} (hn : 1 ≤ n) (hne : (linearCoronaIter hα hβ R (n - 1)).1.carrier.Nonempty) :
    linearCoronaIter hα hβ R (n - 1) =
      IdealSet.compVecCorona (linearCoronaIter hα hβ R n) (linearDnaEntry hα hβ R hn) := by
  have hlt : n - 1 < (linearCorona hα hβ R).height :=
    (lt_height_linearCorona_iff hα hβ R (n - 1)).mpr hne
  have h := IdealSet.Corona.iterPhi_eq_compVecCorona_dnaLayer (linearCorona hα hβ R) hlt
  have hb : (linearCorona hα hβ R).iterPhi (n - 1 + 1) = linearCoronaIter hα hβ R n := by
    rw [← linearCoronaIter_def, show n - 1 + 1 = n by omega]
  rw [linearCoronaIter_def, h]
  exact compVecCorona_cast_eq hb fun i ↦
    congrArg ((linearCorona hα hβ R).dnaLayer (n - 1)) (Fin.ext rfl)

/-! ### Part 2: Extended Farey Partners and Boundary Fins ((9.2)--(9.5)) -/

namespace FareyVertex

/-- Extended upper Farey partner $(u)_+$ on $\mathcal{G}_0$: maps $u \in \underline{\mathbb{Q}}^+$
to $u_+$ and $\underline{0}$ to $\underline{\infty}$ (with fallback $\underline{\infty}$ at
$\underline{\infty}$). -/
@[expose] noncomputable def extUpper (u : FareyVertex) : FareyVertex :=
  if h : 0 < u.x ∧ 0 < u.y then
    (⟨u.x, u.y, h.1, h.2, u.coprime⟩ : PosRatPair).upperVertex
  else FareyVertex.infty

/-- Extended lower Farey partner $(w)_-$ on $\mathcal{G}_0$: maps $w \in \underline{\mathbb{Q}}^+$
to $w_-$ and $\underline{\infty}$ to $\underline{0}$ (with fallback $\underline{0}$ at
$\underline{0}$). -/
@[expose] noncomputable def extLower (w : FareyVertex) : FareyVertex :=
  if h : 0 < w.x ∧ 0 < w.y then
    (⟨w.x, w.y, h.1, h.2, w.coprime⟩ : PosRatPair).lowerVertex
  else FareyVertex.zero

/-- Extended upper partner of $\underline{0}$ is $\underline{\infty}$. -/
@[simp] theorem extUpper_zero : FareyVertex.zero.extUpper = FareyVertex.infty := by
  simp [extUpper]

/-- Extended upper partner of $v \in \underline{\mathbb{Q}}^+$ is $v_+$. -/
@[simp] theorem extUpper_coe (v : PosRatPair) : (v : FareyVertex).extUpper = v.upperVertex := by
  simp only [extUpper, PosRatPair.toVertex_x, PosRatPair.toVertex_y, v.x_pos, v.y_pos, and_self,
    ↓reduceDIte]

/-- Extended lower partner of $\underline{\infty}$ is $\underline{0}$. -/
@[simp] theorem extLower_infty : FareyVertex.infty.extLower = FareyVertex.zero := by
  simp [extLower]

/-- Extended lower partner of $v \in \underline{\mathbb{Q}}^+$ is $v_-$. -/
@[simp] theorem extLower_coe (v : PosRatPair) : (v : FareyVertex).extLower = v.lowerVertex := by
  simp only [extLower, PosRatPair.toVertex_x, PosRatPair.toVertex_y, v.x_pos, v.y_pos, and_self,
    ↓reduceDIte]

/-- Oriented Farey edge $(u, u_+)$ for any $u \ne \underline{\infty}$. -/
theorem isFareyEdge_extUpper {u : FareyVertex} (hu : u ≠ FareyVertex.infty) :
    IsFareyEdge u u.extUpper := by
  by_cases h : 0 < u.x ∧ 0 < u.y
  · let v : PosRatPair := ⟨u.x, u.y, h.1, h.2, u.coprime⟩
    have huv : u = (v : FareyVertex) := by ext <;> rfl
    rw [huv, extUpper_coe]; exact v.isFareyEdge_self_upperVertex
  · have hx : 0 < u.x := Nat.pos_of_ne_zero (mt x_eq_zero_iff.mp hu)
    rw [y_eq_zero_iff.mp (by omega : u.y = 0), extUpper_zero]
    exact isFareyEdge_zero_infty

/-- Oriented Farey edge $(w_-, w)$ for any $w \ne \underline{0}$. -/
theorem isFareyEdge_extLower {w : FareyVertex} (hw : w ≠ FareyVertex.zero) :
    IsFareyEdge w.extLower w := by
  by_cases h : 0 < w.x ∧ 0 < w.y
  · let v : PosRatPair := ⟨w.x, w.y, h.1, h.2, w.coprime⟩
    have hwv : w = (v : FareyVertex) := by ext <;> rfl
    rw [hwv, extLower_coe]; exact v.isFareyEdge_lowerVertex_self
  · have hy : 0 < w.y := Nat.pos_of_ne_zero (mt y_eq_zero_iff.mp hw)
    rw [x_eq_zero_iff.mp (by omega : w.x = 0), extLower_infty]
    exact isFareyEdge_zero_infty

end FareyVertex

namespace IsFareyEdge

private lemma mediant_lower_upper_eq {a b : FareyVertex} (h : IsFareyEdge a b) :
    h.mediant.lowerVertex = a ∧ h.mediant.upperVertex = b := by
  have hsl : h.mediant.toSL2Nat = sl2NatEquivFareyEdge.symm ⟨(a, b), h⟩ := by
    apply sl2NatEquivPosRatPair.injective
    rw [sl2NatEquivPosRatPair_apply, PosRatPair.one_act_toSL2Nat]
    ext <;> apply Int.ofNat_inj.mp <;> simp
  exact ⟨by rw [PosRatPair.lowerVertex_def, hsl, FareyVertex.zero_act,
      sl2NatEquivFareyEdge.apply_symm_apply],
    by rw [PosRatPair.upperVertex_def, hsl, FareyVertex.infty_act,
      sl2NatEquivFareyEdge.apply_symm_apply]⟩

/-- Lower Farey partner of the mediant $a + b$ of an oriented Farey edge $(a, b)$. -/
theorem lowerVertex_mediant {a b : FareyVertex} (h : IsFareyEdge a b) :
    h.mediant.lowerVertex = a :=
  (mediant_lower_upper_eq h).1

/-- Upper Farey partner of the mediant $a + b$ of an oriented Farey edge $(a, b)$. -/
theorem upperVertex_mediant {a b : FareyVertex} (h : IsFareyEdge a b) :
    h.mediant.upperVertex = b :=
  (mediant_lower_upper_eq h).2

private lemma mediant_isFareyEdge_addMulLeft_pred {a b : FareyVertex} (h : IsFareyEdge a b)
    {s : ℕ} (hs : 1 ≤ s) :
    (h.isFareyEdge_addMulLeft (s - 1)).mediant = h.addMulLeftPos hs := by
  apply PosRatPair.toVertex_injective
  rw [toVertex_addMulLeftPos]
  ext <;> simp only [PosRatPair.toVertex_x, PosRatPair.toVertex_y, mediant_x, mediant_y,
    addMulLeft_x, addMulLeft_y]
  · rw [show a.x + (b.x + (s - 1) * a.x) = b.x + (1 + (s - 1)) * a.x by ring,
      show 1 + (s - 1) = s by omega]
  · rw [show a.y + (b.y + (s - 1) * a.y) = b.y + (1 + (s - 1)) * a.y by ring,
      show 1 + (s - 1) = s by omega]

private lemma mediant_isFareyEdge_addMulRight_pred {a b : FareyVertex} (h : IsFareyEdge a b)
    {t : ℕ} (ht : 1 ≤ t) :
    (h.isFareyEdge_addMulRight (t - 1)).mediant = h.addMulRightPos ht := by
  apply PosRatPair.toVertex_injective
  rw [toVertex_addMulRightPos]
  ext <;> simp only [PosRatPair.toVertex_x, PosRatPair.toVertex_y, mediant_x, mediant_y,
    addMulRight_x, addMulRight_y]
  · rw [show a.x + (t - 1) * b.x + b.x = a.x + ((t - 1) + 1) * b.x by ring,
      show t - 1 + 1 = t by omega]
  · rw [show a.y + (t - 1) * b.y + b.y = a.y + ((t - 1) + 1) * b.y by ring,
      show t - 1 + 1 = t by omega]

/-- Lower Farey partner of $b + s \cdot a$ ($s \ge 1$) along $(a, b) \in \mathcal{G}_1$. -/
theorem lowerVertex_addMulLeftPos {a b : FareyVertex} (h : IsFareyEdge a b) {s : ℕ}
    (hs : 1 ≤ s) : (h.addMulLeftPos hs).lowerVertex = a := by
  rw [← h.mediant_isFareyEdge_addMulLeft_pred hs]
  exact (h.isFareyEdge_addMulLeft (s - 1)).lowerVertex_mediant

/-- Upper Farey partner of $b + s \cdot a$ ($s \ge 1$) along $(a, b) \in \mathcal{G}_1$. -/
theorem upperVertex_addMulLeftPos {a b : FareyVertex} (h : IsFareyEdge a b) {s : ℕ}
    (hs : 1 ≤ s) : (h.addMulLeftPos hs).upperVertex = h.addMulLeft (s - 1) := by
  rw [← h.mediant_isFareyEdge_addMulLeft_pred hs]
  exact (h.isFareyEdge_addMulLeft (s - 1)).upperVertex_mediant

/-- Lower Farey partner of $a + t \cdot b$ ($t \ge 1$) along $(a, b) \in \mathcal{G}_1$. -/
theorem lowerVertex_addMulRightPos {a b : FareyVertex} (h : IsFareyEdge a b) {t : ℕ}
    (ht : 1 ≤ t) : (h.addMulRightPos ht).lowerVertex = h.addMulRight (t - 1) := by
  rw [← h.mediant_isFareyEdge_addMulRight_pred ht]
  exact (h.isFareyEdge_addMulRight (t - 1)).lowerVertex_mediant

/-- Upper Farey partner of $a + t \cdot b$ ($t \ge 1$) along $(a, b) \in \mathcal{G}_1$. -/
theorem upperVertex_addMulRightPos {a b : FareyVertex} (h : IsFareyEdge a b) {t : ℕ}
    (ht : 1 ≤ t) : (h.addMulRightPos ht).upperVertex = b := by
  rw [← h.mediant_isFareyEdge_addMulRight_pred ht]
  exact (h.isFareyEdge_addMulRight (t - 1)).upperVertex_mediant

private lemma lowerChild_addMulLeftPos {a b : FareyVertex} (h : IsFareyEdge a b) {s : ℕ}
    (hs : 1 ≤ s) : (h.addMulLeftPos hs).lowerChild = h.addMulLeftPos (Nat.succ_pos s) := by
  have hx := congrArg FareyVertex.x (toVertex_addMulLeftPos h hs)
  have hy := congrArg FareyVertex.y (toVertex_addMulLeftPos h hs)
  have hx' := congrArg FareyVertex.x (toVertex_addMulLeftPos h (Nat.succ_pos s))
  have hy' := congrArg FareyVertex.y (toVertex_addMulLeftPos h (Nat.succ_pos s))
  simp only [PosRatPair.toVertex_x, PosRatPair.toVertex_y, addMulLeft_x, addMulLeft_y,
    Nat.succ_eq_add_one] at hx hy hx' hy'
  ext <;> simp only [PosRatPair.lowerChild_x, PosRatPair.lowerChild_y,
    h.lowerVertex_addMulLeftPos hs, hx, hy, hx', hy'] <;> ring

private lemma upperChild_addMulRightPos {a b : FareyVertex} (h : IsFareyEdge a b) {t : ℕ}
    (ht : 1 ≤ t) : (h.addMulRightPos ht).upperChild = h.addMulRightPos (Nat.succ_pos t) := by
  have hx := congrArg FareyVertex.x (toVertex_addMulRightPos h ht)
  have hy := congrArg FareyVertex.y (toVertex_addMulRightPos h ht)
  have hx' := congrArg FareyVertex.x (toVertex_addMulRightPos h (Nat.succ_pos t))
  have hy' := congrArg FareyVertex.y (toVertex_addMulRightPos h (Nat.succ_pos t))
  simp only [PosRatPair.toVertex_x, PosRatPair.toVertex_y, addMulRight_x, addMulRight_y,
    Nat.succ_eq_add_one] at hx hy hx' hy'
  ext <;> simp only [PosRatPair.upperChild_x, PosRatPair.upperChild_y,
    h.upperVertex_addMulRightPos ht, hx, hy, hx', hy'] <;> ring

/-- Left endpoint of an oriented Farey edge is never $\underline{\infty}$. -/
theorem left_ne_infty {a b : FareyVertex} (h : IsFareyEdge a b) : a ≠ FareyVertex.infty :=
  mt FareyVertex.x_eq_zero_iff.mpr h.x_pos_left.ne'

/-- Right endpoint of an oriented Farey edge is never $\underline{0}$. -/
theorem right_ne_zero {a b : FareyVertex} (h : IsFareyEdge a b) : b ≠ FareyVertex.zero :=
  mt FareyVertex.y_eq_zero_iff.mpr h.y_pos_right.ne'

/-- Unique nonnegative offset $k_0 \in \mathbb{N}$ expressing $b = a_+ + k_0 \cdot a$ along an
oriented Farey edge $(a, b) \in \mathcal{G}_1$ ((9.2)). -/
@[expose] noncomputable def posFinOffset {a b : FareyVertex} (_ : IsFareyEdge a b) : ℕ :=
  (b.x - a.extUpper.x) / a.x

/-- Unique nonnegative offset $k_0 \in \mathbb{N}$ expressing $a = b_- + k_0 \cdot b$ along an
oriented Farey edge $(a, b) \in \mathcal{G}_1$ ((9.2)). -/
@[expose] noncomputable def negFinOffset {a b : FareyVertex} (_ : IsFareyEdge a b) : ℕ :=
  (a.y - b.extLower.y) / b.y

private lemma bezout_offset_coords {p q q₀ : FareyVertex}
    (hdet : (q.x : ℤ) * (p.y : ℤ) - (p.x : ℤ) * (q.y : ℤ) =
      (q₀.x : ℤ) * (p.y : ℤ) - (p.x : ℤ) * (q₀.y : ℤ)) :
    ∃ k : ℤ, (q.x : ℤ) - (q₀.x : ℤ) = k * (p.x : ℤ) ∧
      (q.y : ℤ) - (q₀.y : ℤ) = k * (p.y : ℤ) := by
  obtain ⟨c, d, hbez⟩ := Nat.isCoprime_iff_coprime.mpr p.coprime
  set dx : ℤ := (q.x : ℤ) - (q₀.x : ℤ)
  set dy : ℤ := (q.y : ℤ) - (q₀.y : ℤ)
  have hrel : (p.x : ℤ) * dy = (p.y : ℤ) * dx := by linarith
  refine ⟨c * dx + d * dy, ?_, ?_⟩
  · calc dx = (c * (p.x : ℤ) + d * (p.y : ℤ)) * dx := by rw [hbez, one_mul]
      _ = c * dx * (p.x : ℤ) + d * ((p.y : ℤ) * dx) := by ring
      _ = c * dx * (p.x : ℤ) + d * ((p.x : ℤ) * dy) := by rw [← hrel]
      _ = (c * dx + d * dy) * (p.x : ℤ) := by ring
  · calc dy = (c * (p.x : ℤ) + d * (p.y : ℤ)) * dy := by rw [hbez, one_mul]
      _ = c * ((p.x : ℤ) * dy) + d * dy * (p.y : ℤ) := by ring
      _ = c * ((p.y : ℤ) * dx) + d * dy * (p.y : ℤ) := by rw [hrel]
      _ = (c * dx + d * dy) * (p.y : ℤ) := by ring

/-- Positive-fin offset decomposition $a_+ + k_0 \cdot a = b$ for $(a, b) \in \mathcal{G}_1$. -/
theorem extUpper_addMulLeft_posFinOffset {a b : FareyVertex} (h : IsFareyEdge a b) :
    (FareyVertex.isFareyEdge_extUpper h.left_ne_infty).addMulLeft h.posFinOffset = b := by
  have h0 := FareyVertex.isFareyEdge_extUpper h.left_ne_infty
  obtain ⟨k, hdx, hdy⟩ := bezout_offset_coords (p := a) (q := b) (q₀ := a.extUpper)
    (by linarith [isFareyEdge_iff.mp h, isFareyEdge_iff.mp h0])
  have hk_nonneg : 0 ≤ k := by
    by_contra hk_neg; push Not at hk_neg
    by_cases hxy : 0 < a.x ∧ 0 < a.y
    · let u : PosRatPair := ⟨a.x, a.y, hxy.1, hxy.2, a.coprime⟩
      have hau : a = (u : FareyVertex) := by ext <;> rfl
      have hmed := u.mediant_isFareyEdge_lower_upper
      have hmx : (a.x : ℤ) = (u.lowerVertex.x : ℤ) + (a.extUpper.x : ℤ) := by
        have := congrArg PosRatPair.x hmed; simp only [IsFareyEdge.mediant_x] at this
        rw [hau, FareyVertex.extUpper_coe]; exact_mod_cast this.symm
      have hmy : (a.y : ℤ) = (u.lowerVertex.y : ℤ) + (a.extUpper.y : ℤ) := by
        have := congrArg PosRatPair.y hmed; simp only [IsFareyEdge.mediant_y] at this
        rw [hau, FareyVertex.extUpper_coe]; exact_mod_cast this.symm
      have hbx0 : (b.x : ℤ) + (u.lowerVertex.x : ℤ) ≤ 0 := by nlinarith
      have hby0 : (b.y : ℤ) + (u.lowerVertex.y : ℤ) ≤ 0 := by nlinarith
      have hb1 := b.one_le_l1Norm; rw [FareyVertex.l1Norm_def] at hb1; omega
    · have ha0 : a = FareyVertex.zero :=
        FareyVertex.y_eq_zero_iff.mp (by have := h.x_pos_left; omega)
      rw [ha0, FareyVertex.extUpper_zero] at hdx
      simp only [FareyVertex.zero_x, FareyVertex.infty_x, Nat.cast_one, Nat.cast_zero, sub_zero,
        mul_one] at hdx; omega
  obtain ⟨k₀, hk₀⟩ := Int.eq_ofNat_of_zero_le hk_nonneg
  have hbx : b.x = a.extUpper.x + k₀ * a.x := Int.ofNat_inj.mp (by push_cast; rw [← hk₀]; linarith)
  have hby : b.y = a.extUpper.y + k₀ * a.y := Int.ofNat_inj.mp (by push_cast; rw [← hk₀]; linarith)
  have hk_eq : h.posFinOffset = k₀ := by
    rw [posFinOffset, hbx, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ h.x_pos_left]
  rw [hk_eq]; ext <;> simp [hbx, hby]

/-- Uniqueness of the positive-fin offset $k_0$ along $(a, b) \in \mathcal{G}_1$. -/
theorem extUpper_addMulLeft_eq_iff {a b : FareyVertex} (h : IsFareyEdge a b) (k : ℕ) :
    (FareyVertex.isFareyEdge_extUpper h.left_ne_infty).addMulLeft k = b ↔ k = h.posFinOffset := by
  refine ⟨fun hk ↦ ?_, fun hk ↦ hk ▸ h.extUpper_addMulLeft_posFinOffset⟩
  have h1 := congrArg FareyVertex.x (hk.trans h.extUpper_addMulLeft_posFinOffset.symm)
  simp only [addMulLeft_x, add_right_inj] at h1; exact Nat.mul_right_cancel h.x_pos_left h1

/-- Negative-fin offset decomposition $b_- + k_0 \cdot b = a$ for $(a, b) \in \mathcal{G}_1$. -/
theorem extLower_addMulRight_negFinOffset {a b : FareyVertex} (h : IsFareyEdge a b) :
    (FareyVertex.isFareyEdge_extLower h.right_ne_zero).addMulRight h.negFinOffset = a := by
  have h0 := FareyVertex.isFareyEdge_extLower h.right_ne_zero
  obtain ⟨k, hdx, hdy⟩ := bezout_offset_coords (p := b) (q := a) (q₀ := b.extLower)
    (by linarith [isFareyEdge_iff.mp h, isFareyEdge_iff.mp h0])
  have hk_nonneg : 0 ≤ k := by
    by_contra hk_neg; push Not at hk_neg
    by_cases hxy : 0 < b.x ∧ 0 < b.y
    · let w : PosRatPair := ⟨b.x, b.y, hxy.1, hxy.2, b.coprime⟩
      have hbw : b = (w : FareyVertex) := by ext <;> rfl
      have hmed := w.mediant_isFareyEdge_lower_upper
      have hmx : (b.x : ℤ) = (b.extLower.x : ℤ) + (w.upperVertex.x : ℤ) := by
        have := congrArg PosRatPair.x hmed; simp only [IsFareyEdge.mediant_x] at this
        rw [hbw, FareyVertex.extLower_coe]; exact_mod_cast this.symm
      have hmy : (b.y : ℤ) = (b.extLower.y : ℤ) + (w.upperVertex.y : ℤ) := by
        have := congrArg PosRatPair.y hmed; simp only [IsFareyEdge.mediant_y] at this
        rw [hbw, FareyVertex.extLower_coe]; exact_mod_cast this.symm
      have hax0 : (a.x : ℤ) + (w.upperVertex.x : ℤ) ≤ 0 := by nlinarith
      have hay0 : (a.y : ℤ) + (w.upperVertex.y : ℤ) ≤ 0 := by nlinarith
      have ha1 := a.one_le_l1Norm; rw [FareyVertex.l1Norm_def] at ha1; omega
    · have hb0 : b = FareyVertex.infty :=
        FareyVertex.x_eq_zero_iff.mp (by have := h.y_pos_right; omega)
      rw [hb0, FareyVertex.extLower_infty] at hdy
      simp only [FareyVertex.infty_y, FareyVertex.zero_y, Nat.cast_one, Nat.cast_zero, sub_zero,
        mul_one] at hdy
      omega
  obtain ⟨k₀, hk₀⟩ := Int.eq_ofNat_of_zero_le hk_nonneg
  have hax : a.x = b.extLower.x + k₀ * b.x :=
    Int.ofNat_inj.mp (by push_cast; rw [← hk₀]; linarith)
  have hay : a.y = b.extLower.y + k₀ * b.y :=
    Int.ofNat_inj.mp (by push_cast; rw [← hk₀]; linarith)
  have hk_eq : h.negFinOffset = k₀ := by
    rw [negFinOffset, hay, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ h.y_pos_right]
  rw [hk_eq]; ext <;> simp [hax, hay]

/-- Uniqueness of the negative-fin offset $k_0$ along $(a, b) \in \mathcal{G}_1$. -/
theorem extLower_addMulRight_eq_iff {a b : FareyVertex} (h : IsFareyEdge a b) (k : ℕ) :
    (FareyVertex.isFareyEdge_extLower h.right_ne_zero).addMulRight k = a ↔ k = h.negFinOffset := by
  refine ⟨fun hk ↦ ?_, fun hk ↦ hk ▸ h.extLower_addMulRight_negFinOffset⟩
  have h1 := congrArg FareyVertex.y (hk.trans h.extLower_addMulRight_negFinOffset.symm)
  simp only [addMulRight_y, add_right_inj] at h1; exact Nat.mul_right_cancel h.y_pos_right h1

private lemma addMulLeft_eq_extUpper_addMulLeft {a b : FareyVertex} (h : IsFareyEdge a b) (s : ℕ) :
    h.addMulLeft s =
      (FareyVertex.isFareyEdge_extUpper h.left_ne_infty).addMulLeft (h.posFinOffset + s) := by
  have hb := h.extUpper_addMulLeft_posFinOffset
  have hbx := congrArg FareyVertex.x hb; have hby := congrArg FareyVertex.y hb
  simp only [addMulLeft_x, addMulLeft_y] at hbx hby
  ext <;> simp only [addMulLeft_x, addMulLeft_y, ← hbx, ← hby] <;> ring

private lemma addMulRight_eq_extLower_addMulRight {a b : FareyVertex} (h : IsFareyEdge a b)
    (t : ℕ) :
    h.addMulRight t =
      (FareyVertex.isFareyEdge_extLower h.right_ne_zero).addMulRight (h.negFinOffset + t) := by
  have ha := h.extLower_addMulRight_negFinOffset
  have hax := congrArg FareyVertex.x ha; have hay := congrArg FareyVertex.y ha
  simp only [addMulRight_x, addMulRight_y] at hax hay
  ext <;> simp only [addMulRight_x, addMulRight_y, ← hax, ← hay] <;> ring

private lemma extUpper_addMulLeftPos_succ_posFinOffset {a b : FareyVertex} (h : IsFareyEdge a b) :
    (FareyVertex.isFareyEdge_extUpper h.left_ne_infty).addMulLeftPos
      (Nat.succ_pos h.posFinOffset) = h.mediant := by
  apply PosRatPair.toVertex_injective; rw [toVertex_addMulLeftPos]
  have hd := h.extUpper_addMulLeft_posFinOffset
  have hdx := congrArg FareyVertex.x hd; have hdy := congrArg FareyVertex.y hd
  simp only [addMulLeft_x, addMulLeft_y] at hdx hdy
  ext <;> simp only [PosRatPair.toVertex_x, PosRatPair.toVertex_y, mediant_x, mediant_y,
    addMulLeft_x, addMulLeft_y, Nat.succ_eq_add_one, ← hdx, ← hdy] <;> ring

private lemma extLower_addMulRightPos_succ_negFinOffset {a b : FareyVertex} (h : IsFareyEdge a b) :
    (FareyVertex.isFareyEdge_extLower h.right_ne_zero).addMulRightPos
      (Nat.succ_pos h.negFinOffset) = h.mediant := by
  apply PosRatPair.toVertex_injective; rw [toVertex_addMulRightPos]
  have ha := h.extLower_addMulRight_negFinOffset
  have hax := congrArg FareyVertex.x ha; have hay := congrArg FareyVertex.y ha
  simp only [addMulRight_x, addMulRight_y] at hax hay
  ext <;> simp only [PosRatPair.toVertex_x, PosRatPair.toVertex_y, mediant_x, mediant_y,
    addMulRight_x, addMulRight_y, Nat.succ_eq_add_one, ← hax, ← hay] <;> ring

end IsFareyEdge

/-- Linearity of `vertexLinearNorm` along `IsFareyEdge.addMulLeft`. -/
theorem vertexLinearNorm_addMulLeft (α β : ℝ) {a b : FareyVertex} (h : IsFareyEdge a b) (s : ℕ) :
    vertexLinearNorm α β (h.addMulLeft s) =
      vertexLinearNorm α β b + (s : ℝ) * vertexLinearNorm α β a := by
  simp only [vertexLinearNorm_def, IsFareyEdge.addMulLeft_x, IsFareyEdge.addMulLeft_y,
    Nat.cast_add, Nat.cast_mul]; ring

/-- Linearity of `vertexLinearNorm` along `IsFareyEdge.addMulRight`. -/
theorem vertexLinearNorm_addMulRight (α β : ℝ) {a b : FareyVertex} (h : IsFareyEdge a b) (t : ℕ) :
    vertexLinearNorm α β (h.addMulRight t) =
      vertexLinearNorm α β a + (t : ℝ) * vertexLinearNorm α β b := by
  simp only [vertexLinearNorm_def, IsFareyEdge.addMulRight_x, IsFareyEdge.addMulRight_y,
    Nat.cast_add, Nat.cast_mul]; ring

/-- Dominant branch of `fibNorm` on $b + s \cdot a$ when $s \ge 2$ ((9.4)). -/
theorem fibNorm_addMulLeftPos_of_two_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {a b : FareyVertex}
    (h : IsFareyEdge a b) {s : ℕ} (hs : 2 ≤ s) (k : ℕ) :
    fibNorm (linearNorm α β) k (h.addMulLeftPos (by omega : 1 ≤ s)) =
      (Nat.fib (k + 2) : ℝ) * vertexLinearNorm α β (h.addMulLeft (s - 1)) +
        (Nat.fib (k + 1) : ℝ) * vertexLinearNorm α β a := by
  have hs1 : 1 ≤ s := by omega
  rw [fibNorm_linearNorm, h.upperVertex_addMulLeftPos hs1, h.lowerVertex_addMulLeftPos hs1,
    max_eq_left_iff, vertexLinearNorm_addMulLeft]
  have hfib : (Nat.fib (k + 1) : ℝ) ≤ (Nat.fib (k + 2) : ℝ) := by
    exact_mod_cast Nat.fib_mono (Nat.le_succ (k + 1))
  have ha0 : 0 ≤ vertexLinearNorm α β a := by rw [vertexLinearNorm_def]; positivity
  have hb0 : 0 ≤ vertexLinearNorm α β b := by rw [vertexLinearNorm_def]; positivity
  have hs_ge : (1 : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ s - 1 by omega)
  linarith [mul_nonneg (sub_nonneg.mpr hfib)
    (add_nonneg hb0 (mul_nonneg (sub_nonneg.mpr hs_ge) ha0))]

/-- Dominant branch of `fibNorm` on $a + t \cdot b$ when $t \ge 2$ ((9.4)). -/
theorem fibNorm_addMulRightPos_of_two_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {a b : FareyVertex}
    (h : IsFareyEdge a b) {t : ℕ} (ht : 2 ≤ t) (k : ℕ) :
    fibNorm (linearNorm α β) k (h.addMulRightPos (by omega : 1 ≤ t)) =
      (Nat.fib (k + 2) : ℝ) * vertexLinearNorm α β (h.addMulRight (t - 1)) +
        (Nat.fib (k + 1) : ℝ) * vertexLinearNorm α β b := by
  have ht1 : 1 ≤ t := by omega
  rw [fibNorm_linearNorm, h.upperVertex_addMulRightPos ht1, h.lowerVertex_addMulRightPos ht1]
  have hle : (Nat.fib (k + 2) : ℝ) * vertexLinearNorm α β b +
        (Nat.fib (k + 1) : ℝ) * vertexLinearNorm α β (h.addMulRight (t - 1)) ≤
      (Nat.fib (k + 1) : ℝ) * vertexLinearNorm α β b +
        (Nat.fib (k + 2) : ℝ) * vertexLinearNorm α β (h.addMulRight (t - 1)) := by
    rw [vertexLinearNorm_addMulRight]
    have hfib : (Nat.fib (k + 1) : ℝ) ≤ (Nat.fib (k + 2) : ℝ) := by
      exact_mod_cast Nat.fib_mono (Nat.le_succ (k + 1))
    have ha0 : 0 ≤ vertexLinearNorm α β a := by rw [vertexLinearNorm_def]; positivity
    have hb0 : 0 ≤ vertexLinearNorm α β b := by rw [vertexLinearNorm_def]; positivity
    have ht_ge : (1 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ t - 1 by omega)
    linarith [mul_nonneg (sub_nonneg.mpr hfib)
      (add_nonneg ha0 (mul_nonneg (sub_nonneg.mpr ht_ge) hb0))]
  rw [max_eq_right hle, add_comm]

private lemma act_edgeMat_mem_compVec_iff (b : IdealSet) (ν : Fin b.m → ℤ) (r : Fin b.m)
    (z : PosRatPair) :
    z.act (b.edgeMat r) ∈ b.compVec ν ↔ z ∈ IdealSet.intIdeal (ν r) := by
  have hb := IdealSet.between_edge_of_mem_act b r z
  rw [IdealSet.compVec_def, IdealSet.mem_comp_between_edge_iff b _ r hb.1 hb.2]
  exact ⟨fun ⟨z', hz', heq⟩ ↦
    (PosRatPair.strictMono_act (b.edgeMat r)).injective heq ▸ hz', fun hz ↦ ⟨z, hz, rfl⟩⟩

private lemma compVec_max_posFin (b : IdealSet) (ν : Fin b.m → ℤ) (r : Fin b.m) (hν : ν r ≤ 0) :
    (b.isFareyEdge_vertex r).addMulLeftPos (Nat.succ_pos (ν r).natAbs) ∈ (b.compVec ν).maxSet ∧
      b.vertex r.castSucc <
        ((b.isFareyEdge_vertex r).addMulLeftPos (Nat.succ_pos (ν r).natAbs) : FareyVertex) ∧
      ((b.isFareyEdge_vertex r).addMulLeftPos (Nat.succ_pos (ν r).natAbs) : FareyVertex) <
        b.vertex r.succ := by
  let qmax : PosRatPair :=
    ⟨(ν r).natAbs + 1, 1, Nat.succ_pos _, Nat.one_pos, Nat.coprime_one_right _⟩
  have hqmax : qmax ∈ (IdealSet.intIdeal (ν r)).maxSet := by
    rw [IdealSet.maxSet_intIdeal_nonpos hν, Finset.mem_singleton]
  have hv_act : qmax.act (b.edgeMat r) =
      (b.isFareyEdge_vertex r).addMulLeftPos (Nat.succ_pos (ν r).natAbs) := by
    apply PosRatPair.toVertex_injective; rw [IsFareyEdge.toVertex_addMulLeftPos]
    ext <;> apply Int.ofNat_inj.mp <;>
      simp [IdealSet.edgeMat_00, IdealSet.edgeMat_01, IdealSet.edgeMat_10, IdealSet.edgeMat_11,
        qmax] <;> ring
  rw [IdealSet.mem_maxSet] at hqmax
  rw [← hv_act, IdealSet.mem_maxSet, ← PosRatPair.upperChild_act, ← PosRatPair.lowerChild_act,
    act_edgeMat_mem_compVec_iff, act_edgeMat_mem_compVec_iff, act_edgeMat_mem_compVec_iff]
  exact ⟨hqmax, IdealSet.between_edge_of_mem_act b r qmax⟩

private lemma compVec_max_negFin (b : IdealSet) (ν : Fin b.m → ℤ) (r : Fin b.m) (hν : 0 ≤ ν r) :
    (b.isFareyEdge_vertex r).addMulRightPos (Nat.succ_pos (ν r).natAbs) ∈ (b.compVec ν).maxSet ∧
      b.vertex r.castSucc <
        ((b.isFareyEdge_vertex r).addMulRightPos (Nat.succ_pos (ν r).natAbs) : FareyVertex) ∧
      ((b.isFareyEdge_vertex r).addMulRightPos (Nat.succ_pos (ν r).natAbs) : FareyVertex) <
        b.vertex r.succ := by
  let qmax : PosRatPair :=
    ⟨1, (ν r).natAbs + 1, Nat.one_pos, Nat.succ_pos _, Nat.coprime_one_left _⟩
  have hqmax : qmax ∈ (IdealSet.intIdeal (ν r)).maxSet := by
    rw [IdealSet.maxSet_intIdeal_nonneg hν, Finset.mem_singleton]
  have hv_act : qmax.act (b.edgeMat r) =
      (b.isFareyEdge_vertex r).addMulRightPos (Nat.succ_pos (ν r).natAbs) := by
    apply PosRatPair.toVertex_injective; rw [IsFareyEdge.toVertex_addMulRightPos]
    ext <;> apply Int.ofNat_inj.mp <;>
      simp [IdealSet.edgeMat_00, IdealSet.edgeMat_01, IdealSet.edgeMat_10, IdealSet.edgeMat_11,
        qmax]
  rw [IdealSet.mem_maxSet] at hqmax
  rw [← hv_act, IdealSet.mem_maxSet, ← PosRatPair.upperChild_act, ← PosRatPair.lowerChild_act,
    act_edgeMat_mem_compVec_iff, act_edgeMat_mem_compVec_iff, act_edgeMat_mem_compVec_iff]
  exact ⟨hqmax, IdealSet.between_edge_of_mem_act b r qmax⟩

/-- Boundary-fin decomposition on each edge $[c_{i-1}, c_i]$ of $c^n = \Phi^n c_R^{(\alpha, \beta)}$
for nonempty $c^{n-1}$ ((9.2), `fib.tex:3258--3284`). -/
theorem linearCoronaIter_edge_fin_cases {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {R : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hne : (linearCoronaIter hα hβ R (n - 1)).1.carrier.Nonempty)
    (r : Fin (linearCoronaIter hα hβ R n).1.m) :
    let b := (linearCoronaIter hα hβ R n).1
    let a := b.vertex r.castSucc; let d := b.vertex r.succ
    let he := b.isFareyEdge_vertex r; let lam := linearDnaEntry hα hβ R hn r
    (lam ≤ 0 ∧
      ∃ (k₀ k₁ : ℕ) (v : PosRatPair), k₀ < k₁ ∧
        d = (FareyVertex.isFareyEdge_extUpper he.left_ne_infty).addMulLeft k₀ ∧
        v ∈ (linearCoronaIter hα hβ R (n - 1)).1.maxSet ∧
        a < (v : FareyVertex) ∧ (v : FareyVertex) < d ∧
        (v : FareyVertex) = (FareyVertex.isFareyEdge_extUpper he.left_ne_infty).addMulLeft k₁ ∧
        (∀ u : PosRatPair, a < (u : FareyVertex) → (u : FareyVertex) < d →
          (u ∈ (linearCoronaIter hα hβ R (n - 1)).1 ↔
            ∃ k : ℕ, k₀ < k ∧ k ≤ k₁ ∧
              (u : FareyVertex) =
                (FareyVertex.isFareyEdge_extUpper he.left_ne_infty).addMulLeft k)) ∧
        lam = -((k₁ : ℤ) - (k₀ : ℤ) - 1)) ∨
    (0 ≤ lam ∧
      ∃ (k₀ k₁ : ℕ) (v : PosRatPair), k₀ < k₁ ∧
        a = (FareyVertex.isFareyEdge_extLower he.right_ne_zero).addMulRight k₀ ∧
        v ∈ (linearCoronaIter hα hβ R (n - 1)).1.maxSet ∧
        a < (v : FareyVertex) ∧ (v : FareyVertex) < d ∧
        (v : FareyVertex) = (FareyVertex.isFareyEdge_extLower he.right_ne_zero).addMulRight k₁ ∧
        (∀ u : PosRatPair, a < (u : FareyVertex) → (u : FareyVertex) < d →
          (u ∈ (linearCoronaIter hα hβ R (n - 1)).1 ↔
            ∃ k : ℕ, k₀ < k ∧ k ≤ k₁ ∧
              (u : FareyVertex) =
                (FareyVertex.isFareyEdge_extLower he.right_ne_zero).addMulRight k)) ∧
        lam = (k₁ : ℤ) - (k₀ : ℤ) - 1) := by
  dsimp only; let b := (linearCoronaIter hα hβ R n).1
  set a := (linearCoronaIter hα hβ R n).1.vertex r.castSucc
  set d := (linearCoronaIter hα hβ R n).1.vertex r.succ
  set he := (linearCoronaIter hα hβ R n).1.isFareyEdge_vertex r
  set lam := linearDnaEntry hα hβ R hn r
  have hcast : (linearCoronaIter hα hβ R (n - 1)).1 = b.compVec (linearDnaEntry hα hβ R hn) :=
    congrArg Subtype.val (linearCoronaIter_pred_eq_compVecCorona hα hβ hn hne)
  rcases le_total lam 0 with hnp | hnn
  · left; have hmax := compVec_max_posFin b (linearDnaEntry hα hβ R hn) r hnp
    refine ⟨hnp, he.posFinOffset, he.posFinOffset + lam.natAbs + 1,
      he.addMulLeftPos (Nat.succ_pos lam.natAbs), by omega,
      he.extUpper_addMulLeft_posFinOffset.symm, hcast ▸ hmax.1, hmax.2.1, hmax.2.2, ?_, ?_,
      by omega⟩
    · rw [IsFareyEdge.toVertex_addMulLeftPos, he.addMulLeft_eq_extUpper_addMulLeft, add_assoc]
    · intro u hu1 hu2
      rw [hcast,
        (IdealSet.mem_compVec_between_edge_iff b (linearDnaEntry hα hβ R hn) r hu1 hu2).2.1 hnp]
      refine ⟨fun ⟨s, hs1, hs2, hus⟩ ↦ ⟨he.posFinOffset + s, by omega, by omega,
          by rw [hus, he.addMulLeft_eq_extUpper_addMulLeft]⟩,
        fun ⟨k, hk1, hk2, huk⟩ ↦ ⟨k - he.posFinOffset, by omega, by omega,
          by rw [huk, he.addMulLeft_eq_extUpper_addMulLeft,
            show he.posFinOffset + (k - he.posFinOffset) = k by omega]⟩⟩
  · right
    have hmax := compVec_max_negFin b (linearDnaEntry hα hβ R hn) r hnn
    refine ⟨hnn, he.negFinOffset, he.negFinOffset + lam.natAbs + 1,
      he.addMulRightPos (Nat.succ_pos lam.natAbs), by omega,
      he.extLower_addMulRight_negFinOffset.symm, hcast ▸ hmax.1, hmax.2.1, hmax.2.2, ?_, ?_,
      by omega⟩
    · rw [IsFareyEdge.toVertex_addMulRightPos, he.addMulRight_eq_extLower_addMulRight, add_assoc]
    · intro u hu1 hu2
      rw [hcast,
        (IdealSet.mem_compVec_between_edge_iff b (linearDnaEntry hα hβ R hn) r hu1 hu2).1 hnn]
      refine ⟨fun ⟨t, ht1, ht2, hut⟩ ↦ ⟨he.negFinOffset + t, by omega, by omega,
          by rw [hut, he.addMulRight_eq_extLower_addMulRight]⟩,
        fun ⟨k, hk1, hk2, huk⟩ ↦ ⟨k - he.negFinOffset, by omega, by omega,
          by rw [huk, he.addMulRight_eq_extLower_addMulRight,
            show he.negFinOffset + (k - he.negFinOffset) = k by omega]⟩⟩

private lemma not_mem_between_adjacent_vertices (b : IdealSet) (r : Fin b.m) {u : PosRatPair}
    (h1 : b.vertex r.castSucc < (u : FareyVertex)) (h2 : (u : FareyVertex) < b.vertex r.succ) :
    u ∉ b := by
  intro hu
  obtain ⟨k, hk⟩ := b.mem_range_vertex_iff.mpr (.inr (.inr ⟨u, hu, rfl⟩))
  have hk1 : r.1 < k.1 := b.strictMono_vertex.lt_iff_lt.mp (hk ▸ h1)
  have hk2 : k.1 < r.1 + 1 := b.strictMono_vertex.lt_iff_lt.mp (hk ▸ h2)
  omega

private lemma vertex_posRat_mem_of_coe_eq (b : IdealSet) {j : Fin (b.m + 1)} {w : PosRatPair}
    (hw : (w : FareyVertex) = b.vertex j) : w ∈ b := by
  rcases b.mem_range_vertex_iff.mp ⟨j, hw.symm⟩ with h0 | hi | ⟨w', hw', hw'_eq⟩
  · exact absurd h0 (PosRatPair.toVertex_ne_zero w)
  · exact absurd hi (PosRatPair.toVertex_ne_infty w)
  · rwa [← PosRatPair.toVertex_inj.mp hw'_eq]

/-- Membership, Fibonacci-norm, and linear-norm inequalities for a positive fin $(f_{c_r}^+)$
((9.3)--(9.5), `fib.tex:3285--3326`). -/
theorem posFin_mem_and_fibNorm_bounds {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {R : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hne : (linearCoronaIter hα hβ R (n - 1)).1.carrier.Nonempty)
    (r : Fin (linearCoronaIter hα hβ R n).1.m)
    (hlam : linearDnaEntry hα hβ R hn r ≤ 0) :
    let b := (linearCoronaIter hα hβ R n).1
    let a := b.vertex r.castSucc
    let he := b.isFareyEdge_vertex r
    let he₀ := FareyVertex.isFareyEdge_extUpper he.left_ne_infty
    let k₀ := he.posFinOffset
    let lam := linearDnaEntry hα hβ R hn r
    let k₁ := k₀ + lam.natAbs + 1
    he₀.addMulLeftPos (Nat.succ_pos k₀) ∉ b ∧
      R < fibNorm (linearNorm α β) n (he₀.addMulLeftPos (Nat.succ_pos k₀)) ∧
      (∀ hk₀ : 1 ≤ k₀,
        he₀.addMulLeftPos hk₀ ∈ b ∧
          fibNorm (linearNorm α β) n (he₀.addMulLeftPos hk₀) ≤ R ∧
          (Nat.fib (n + 2) : ℝ) * vertexLinearNorm α β (he₀.addMulLeft (k₀ - 1)) +
            (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β a ≤ R ∧
          R < (Nat.fib (n + 2) : ℝ) * vertexLinearNorm α β (he₀.addMulLeft k₀) +
            (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β a) ∧
      he₀.addMulLeftPos (by omega : 1 ≤ k₁) ∈ (linearCoronaIter hα hβ R (n - 1)).1 ∧
      he₀.addMulLeftPos (Nat.succ_pos k₁) ∉ (linearCoronaIter hα hβ R (n - 1)).1 ∧
      fibNorm (linearNorm α β) (n - 1) (he₀.addMulLeftPos (by omega : 1 ≤ k₁)) ≤ R ∧
      R < fibNorm (linearNorm α β) (n - 1) (he₀.addMulLeftPos (Nat.succ_pos k₁)) ∧
      (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β (he₀.addMulLeft (k₁ - 1)) +
        (Nat.fib n : ℝ) * vertexLinearNorm α β a ≤ R ∧
      R < (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β (he₀.addMulLeft k₁) +
        (Nat.fib n : ℝ) * vertexLinearNorm α β a := by
  dsimp only
  let b := (linearCoronaIter hα hβ R n).1
  set a := (linearCoronaIter hα hβ R n).1.vertex r.castSucc
  set he := (linearCoronaIter hα hβ R n).1.isFareyEdge_vertex r
  set he₀ := FareyVertex.isFareyEdge_extUpper he.left_ne_infty
  set k₀ := he.posFinOffset
  set lam := linearDnaEntry hα hβ R hn r
  set k₁ := k₀ + lam.natAbs + 1
  have hcast : (linearCoronaIter hα hβ R (n - 1)).1 = b.compVec (linearDnaEntry hα hβ R hn) :=
    congrArg Subtype.val (linearCoronaIter_pred_eq_compVecCorona hα hβ hn hne)
  have hmed_not_b : he₀.addMulLeftPos (Nat.succ_pos k₀) ∉ b := by
    rw [he.extUpper_addMulLeftPos_succ_posFinOffset]
    exact not_mem_between_adjacent_vertices b r he.lt_mediant he.mediant_lt
  have hR_lt_med : R < fibNorm (linearNorm α β) n (he₀.addMulLeftPos (Nat.succ_pos k₀)) :=
    lt_of_not_ge (mt (mem_linearCoronaIter_fibNorm_iff hα hβ R n).mpr hmed_not_b)
  have hk0_part : ∀ hk₀ : 1 ≤ k₀,
      he₀.addMulLeftPos hk₀ ∈ b ∧
        fibNorm (linearNorm α β) n (he₀.addMulLeftPos hk₀) ≤ R ∧
        (Nat.fib (n + 2) : ℝ) * vertexLinearNorm α β (he₀.addMulLeft (k₀ - 1)) +
          (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β a ≤ R ∧
        R < (Nat.fib (n + 2) : ℝ) * vertexLinearNorm α β (he₀.addMulLeft k₀) +
          (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β a := fun hk₀ ↦ by
    have hcoe : (he₀.addMulLeftPos hk₀ : FareyVertex) = b.vertex r.succ := by
      rw [IsFareyEdge.toVertex_addMulLeftPos]; exact he.extUpper_addMulLeft_posFinOffset
    have hmem_b : he₀.addMulLeftPos hk₀ ∈ b := vertex_posRat_mem_of_coe_eq b hcoe
    have h1 := ((mem_linearCoronaIter_iff hα hβ R n).mp hmem_b).1
    rw [he₀.upperVertex_addMulLeftPos hk₀, he₀.lowerVertex_addMulLeftPos hk₀] at h1
    have hfn := fibNorm_addMulLeftPos_of_two_le hα.le hβ.le he₀ (s := k₀ + 1) (by omega) n
    exact ⟨hmem_b, (mem_linearCoronaIter_fibNorm_iff hα hβ R n).mp hmem_b, h1,
      by simpa using hR_lt_med.trans_eq hfn⟩
  have hk₁_eq : he₀.addMulLeftPos (by omega : 1 ≤ k₁) =
      he.addMulLeftPos (Nat.succ_pos lam.natAbs) := by
    apply PosRatPair.toVertex_injective
    rw [IsFareyEdge.toVertex_addMulLeftPos, IsFareyEdge.toVertex_addMulLeftPos,
      he.addMulLeft_eq_extUpper_addMulLeft]
    change (FareyVertex.isFareyEdge_extUpper he.left_ne_infty).addMulLeft k₁ = _; congr 1
  have hmax := (compVec_max_posFin b (linearDnaEntry hα hβ R hn) r hlam).1
  have hk₁_mem : he₀.addMulLeftPos (by omega : 1 ≤ k₁) ∈ (linearCoronaIter hα hβ R (n - 1)).1 := by
    rw [hk₁_eq, hcast]; exact IdealSet.maxSet_subset _ hmax
  have hk₁_succ_not :
      he₀.addMulLeftPos (Nat.succ_pos k₁) ∉ (linearCoronaIter hα hβ R (n - 1)).1 := by
    rw [← he₀.lowerChild_addMulLeftPos (by omega : 1 ≤ k₁), hk₁_eq, hcast]
    exact (IdealSet.mem_maxSet.mp hmax).2.2
  have hk₁_succ_fib :
      R < fibNorm (linearNorm α β) (n - 1) (he₀.addMulLeftPos (Nat.succ_pos k₁)) :=
    lt_of_not_ge (mt (mem_linearCoronaIter_fibNorm_iff hα hβ R (n - 1)).mpr hk₁_succ_not)
  have hk₁_low : (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β (he₀.addMulLeft (k₁ - 1)) +
      (Nat.fib n : ℝ) * vertexLinearNorm α β a ≤ R := by
    have h1 := ((mem_linearCoronaIter_pred_iff hα hβ R hn).mp hk₁_mem).1
    rwa [he₀.upperVertex_addMulLeftPos (by omega : 1 ≤ k₁),
      he₀.lowerVertex_addMulLeftPos (by omega : 1 ≤ k₁)] at h1
  have hk₁_up : R < (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β (he₀.addMulLeft k₁) +
      (Nat.fib n : ℝ) * vertexLinearNorm α β a := by
    have hfn := fibNorm_addMulLeftPos_of_two_le hα.le hβ.le he₀ (s := k₁ + 1) (by omega) (n - 1)
    rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega, Nat.add_sub_cancel] at hfn
    exact hk₁_succ_fib.trans_eq hfn
  exact ⟨hmed_not_b, hR_lt_med, hk0_part, hk₁_mem, hk₁_succ_not,
    (mem_linearCoronaIter_fibNorm_iff hα hβ R (n - 1)).mp hk₁_mem, hk₁_succ_fib, hk₁_low, hk₁_up⟩

/-- Symmetric membership, Fibonacci-norm, and linear-norm inequalities for a negative fin
$(f_{c_{r+1}}^-)$ ((9.3)--(9.5)). -/
theorem negFin_mem_and_fibNorm_bounds {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {R : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hne : (linearCoronaIter hα hβ R (n - 1)).1.carrier.Nonempty)
    (r : Fin (linearCoronaIter hα hβ R n).1.m) (hlam : 0 ≤ linearDnaEntry hα hβ R hn r) :
    let b := (linearCoronaIter hα hβ R n).1
    let d := b.vertex r.succ; let he := b.isFareyEdge_vertex r
    let he₀ := FareyVertex.isFareyEdge_extLower he.right_ne_zero
    let k₀ := he.negFinOffset; let lam := linearDnaEntry hα hβ R hn r; let k₁ := k₀ + lam.natAbs + 1
    he₀.addMulRightPos (Nat.succ_pos k₀) ∉ b ∧
      R < fibNorm (linearNorm α β) n (he₀.addMulRightPos (Nat.succ_pos k₀)) ∧
      (∀ hk₀ : 1 ≤ k₀, he₀.addMulRightPos hk₀ ∈ b ∧
        fibNorm (linearNorm α β) n (he₀.addMulRightPos hk₀) ≤ R ∧
        (Nat.fib (n + 2) : ℝ) * vertexLinearNorm α β (he₀.addMulRight (k₀ - 1)) +
          (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β d ≤ R ∧
        R < (Nat.fib (n + 2) : ℝ) * vertexLinearNorm α β (he₀.addMulRight k₀) +
          (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β d) ∧
      he₀.addMulRightPos (by omega : 1 ≤ k₁) ∈ (linearCoronaIter hα hβ R (n - 1)).1 ∧
      he₀.addMulRightPos (Nat.succ_pos k₁) ∉ (linearCoronaIter hα hβ R (n - 1)).1 ∧
      fibNorm (linearNorm α β) (n - 1) (he₀.addMulRightPos (by omega : 1 ≤ k₁)) ≤ R ∧
      R < fibNorm (linearNorm α β) (n - 1) (he₀.addMulRightPos (Nat.succ_pos k₁)) ∧
      (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β (he₀.addMulRight (k₁ - 1)) +
        (Nat.fib n : ℝ) * vertexLinearNorm α β d ≤ R ∧
      R < (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β (he₀.addMulRight k₁) +
        (Nat.fib n : ℝ) * vertexLinearNorm α β d := by
  dsimp only; let b := (linearCoronaIter hα hβ R n).1
  set d := (linearCoronaIter hα hβ R n).1.vertex r.succ
  set he := (linearCoronaIter hα hβ R n).1.isFareyEdge_vertex r
  set he₀ := FareyVertex.isFareyEdge_extLower he.right_ne_zero
  set k₀ := he.negFinOffset; set lam := linearDnaEntry hα hβ R hn r; set k₁ := k₀ + lam.natAbs + 1
  have hcast : (linearCoronaIter hα hβ R (n - 1)).1 = b.compVec (linearDnaEntry hα hβ R hn) :=
    congrArg Subtype.val (linearCoronaIter_pred_eq_compVecCorona hα hβ hn hne)
  have hmed_not_b : he₀.addMulRightPos (Nat.succ_pos k₀) ∉ b := by
    rw [he.extLower_addMulRightPos_succ_negFinOffset]
    exact not_mem_between_adjacent_vertices b r he.lt_mediant he.mediant_lt
  have hR_lt_med : R < fibNorm (linearNorm α β) n (he₀.addMulRightPos (Nat.succ_pos k₀)) :=
    lt_of_not_ge (mt (mem_linearCoronaIter_fibNorm_iff hα hβ R n).mpr hmed_not_b)
  have hk0_part : ∀ hk₀ : 1 ≤ k₀, he₀.addMulRightPos hk₀ ∈ b ∧
      fibNorm (linearNorm α β) n (he₀.addMulRightPos hk₀) ≤ R ∧
      (Nat.fib (n + 2) : ℝ) * vertexLinearNorm α β (he₀.addMulRight (k₀ - 1)) +
        (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β d ≤ R ∧
      R < (Nat.fib (n + 2) : ℝ) * vertexLinearNorm α β (he₀.addMulRight k₀) +
        (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β d := fun hk₀ ↦ by
    have hcoe : (he₀.addMulRightPos hk₀ : FareyVertex) = b.vertex r.castSucc := by
      rw [IsFareyEdge.toVertex_addMulRightPos]; exact he.extLower_addMulRight_negFinOffset
    have hmem_b : he₀.addMulRightPos hk₀ ∈ b := vertex_posRat_mem_of_coe_eq b hcoe
    have h2 := ((mem_linearCoronaIter_iff hα hβ R n).mp hmem_b).2
    rw [he₀.upperVertex_addMulRightPos hk₀, he₀.lowerVertex_addMulRightPos hk₀] at h2
    have hfn := fibNorm_addMulRightPos_of_two_le hα.le hβ.le he₀ (t := k₀ + 1) (by omega) n
    exact ⟨hmem_b, (mem_linearCoronaIter_fibNorm_iff hα hβ R n).mp hmem_b, by linarith,
      by simpa using hR_lt_med.trans_eq hfn⟩
  have hk₁_eq : he₀.addMulRightPos (by omega : 1 ≤ k₁) =
      he.addMulRightPos (Nat.succ_pos lam.natAbs) := by
    apply PosRatPair.toVertex_injective
    rw [IsFareyEdge.toVertex_addMulRightPos, IsFareyEdge.toVertex_addMulRightPos,
      he.addMulRight_eq_extLower_addMulRight]
    change (FareyVertex.isFareyEdge_extLower he.right_ne_zero).addMulRight k₁ = _; congr 1
  have hmax := (compVec_max_negFin b (linearDnaEntry hα hβ R hn) r hlam).1
  have hk₁_mem : he₀.addMulRightPos (by omega : 1 ≤ k₁) ∈ (linearCoronaIter hα hβ R (n - 1)).1 := by
    rw [hk₁_eq, hcast]; exact IdealSet.maxSet_subset _ hmax
  have hk₁_succ_not :
      he₀.addMulRightPos (Nat.succ_pos k₁) ∉ (linearCoronaIter hα hβ R (n - 1)).1 := by
    rw [← he₀.upperChild_addMulRightPos (by omega : 1 ≤ k₁), hk₁_eq, hcast]
    exact (IdealSet.mem_maxSet.mp hmax).2.1
  have hk₁_succ_fib :
      R < fibNorm (linearNorm α β) (n - 1) (he₀.addMulRightPos (Nat.succ_pos k₁)) :=
    lt_of_not_ge (mt (mem_linearCoronaIter_fibNorm_iff hα hβ R (n - 1)).mpr hk₁_succ_not)
  have hk₁_low : (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β (he₀.addMulRight (k₁ - 1)) +
      (Nat.fib n : ℝ) * vertexLinearNorm α β d ≤ R := by
    have h2 := ((mem_linearCoronaIter_pred_iff hα hβ R hn).mp hk₁_mem).2
    rw [he₀.upperVertex_addMulRightPos (by omega : 1 ≤ k₁),
      he₀.lowerVertex_addMulRightPos (by omega : 1 ≤ k₁)] at h2
    linarith
  have hk₁_up : R < (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β (he₀.addMulRight k₁) +
      (Nat.fib n : ℝ) * vertexLinearNorm α β d := by
    have hfn := fibNorm_addMulRightPos_of_two_le hα.le hβ.le he₀ (t := k₁ + 1) (by omega) (n - 1)
    rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega, Nat.add_sub_cancel] at hfn
    exact hk₁_succ_fib.trans_eq hfn
  exact ⟨hmed_not_b, hR_lt_med, hk0_part, hk₁_mem, hk₁_succ_not,
    (mem_linearCoronaIter_fibNorm_iff hα hβ R (n - 1)).mp hk₁_mem, hk₁_succ_fib, hk₁_low, hk₁_up⟩

/-! ### Part 3: Floor Formulas and Nonzero Fins ((9.6)--(9.10)) -/

/-- On any boundary edge $[c_r, c_{r+1}]$ of $c^n$, the positive-fin and negative-fin activation
thresholds cannot hold simultaneously because $c_r + c_{r+1} \notin c^n$ ((9.8),
(9.10)). -/
theorem not_both_edge_thresholds {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (R : ℝ) (n : ℕ)
    (r : Fin (linearCoronaIter hα hβ R n).1.m) :
    ¬ ((Nat.fib (n + 2) : ℝ) *
            vertexLinearNorm α β ((linearCoronaIter hα hβ R n).1.vertex r.castSucc) +
          (Nat.fib (n + 1) : ℝ) *
            vertexLinearNorm α β ((linearCoronaIter hα hβ R n).1.vertex r.succ) ≤ R ∧
        (Nat.fib (n + 2) : ℝ) *
            vertexLinearNorm α β ((linearCoronaIter hα hβ R n).1.vertex r.succ) +
          (Nat.fib (n + 1) : ℝ) *
            vertexLinearNorm α β ((linearCoronaIter hα hβ R n).1.vertex r.castSucc) ≤ R) := by
  rintro ⟨h1, h2⟩; let b := (linearCoronaIter hα hβ R n).1; let he := b.isFareyEdge_vertex r
  have hmem : he.mediant ∈ b := by
    rw [mem_linearCoronaIter_iff hα hβ R n, he.upperVertex_mediant, he.lowerVertex_mediant]
    exact ⟨h2, by linarith⟩
  exact not_mem_between_adjacent_vertices b r he.lt_mediant he.mediant_lt hmem

/-- Floor formulas for $|\lambda_r^n|$ in the positive-fin case $(f_{c_r}^+)$ ((9.6),
`fib.tex:3333--3347`). -/
theorem abs_dnaLayer_eq_floor_posFin {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {R : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hne : (linearCoronaIter hα hβ R (n - 1)).1.carrier.Nonempty)
    (r : Fin (linearCoronaIter hα hβ R n).1.m) (hlam : linearDnaEntry hα hβ R hn r ≤ 0) :
    let b := (linearCoronaIter hα hβ R n).1
    let a := b.vertex r.castSucc; let d := b.vertex r.succ
    let k₀ := (b.isFareyEdge_vertex r).posFinOffset; let lam := linearDnaEntry hα hβ R hn r
    |lam| = ⌊(R - (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β d -
        (Nat.fib n : ℝ) * vertexLinearNorm α β a) /
      ((Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β a)⌋ ∧
    |lam| = ⌊(R - (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β a.extUpper -
        (Nat.fib n : ℝ) * vertexLinearNorm α β a) /
      ((Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β a)⌋ - (k₀ : ℤ) ∧
    (0 < k₀ → |lam| =
      ⌊R / ((Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β a) -
          vertexLinearNorm α β a.extUpper / vertexLinearNorm α β a -
          (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)⌋ -
        ⌊R / ((Nat.fib (n + 2) : ℝ) * vertexLinearNorm α β a) -
          vertexLinearNorm α β a.extUpper / vertexLinearNorm α β a -
          (Nat.fib (n + 1) : ℝ) / (Nat.fib (n + 2) : ℝ)⌋ - 1) := by
  have hbounds := posFin_mem_and_fibNorm_bounds hα hβ hn hne r hlam; dsimp only at hbounds ⊢
  set a := (linearCoronaIter hα hβ R n).1.vertex r.castSucc with ha_def
  set d := (linearCoronaIter hα hβ R n).1.vertex r.succ with hd_def
  set he := (linearCoronaIter hα hβ R n).1.isFareyEdge_vertex r
  set k₀ := he.posFinOffset with hk₀_def; set lam := linearDnaEntry hα hβ R hn r with hlam_def
  obtain ⟨_, _, hk0_part, _, _, _, _, hk₁_low, hk₁_up⟩ := hbounds
  have ha_pos : 0 < vertexLinearNorm α β a := vertexLinearNorm_pos hα hβ a
  have hf1_pos : (0 : ℝ) < (Nat.fib (n + 1) : ℝ) := by
    exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos n)
  have hf2_pos : (0 : ℝ) < (Nat.fib (n + 2) : ℝ) := by
    exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos (n + 1))
  have hden1 : 0 < (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β a := mul_pos hf1_pos ha_pos
  have hden2 : 0 < (Nat.fib (n + 2) : ℝ) * vertexLinearNorm α β a := mul_pos hf2_pos ha_pos
  have hd_norm : vertexLinearNorm α β d =
      vertexLinearNorm α β a.extUpper + (k₀ : ℝ) * vertexLinearNorm α β a := by
    rw [hd_def, ← he.extUpper_addMulLeft_posFinOffset, vertexLinearNorm_addMulLeft, ← hk₀_def,
      ← ha_def]
  rw [Nat.add_sub_cancel, vertexLinearNorm_addMulLeft, Nat.cast_add] at hk₁_low
  rw [vertexLinearNorm_addMulLeft, Nat.cast_add, Nat.cast_add, Nat.cast_one] at hk₁_up
  simp only [← ha_def, ← hk₀_def, ← hlam_def, add_mul, one_mul, mul_add] at hk₁_low hk₁_up
  have hf_eq1 : |lam| = ⌊(R - (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β d -
      (Nat.fib n : ℝ) * vertexLinearNorm α β a) /
    ((Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β a)⌋ := by
    rw [Int.abs_eq_natAbs lam]; symm; rw [Int.floor_eq_iff, Int.cast_natCast]
    exact ⟨(le_div_iff₀ hden1).mpr (by nlinarith), (div_lt_iff₀ hden1).mpr (by nlinarith)⟩
  have hquot1 : (R - (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β d -
        (Nat.fib n : ℝ) * vertexLinearNorm α β a) /
        ((Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β a) =
      (R - (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β a.extUpper -
        (Nat.fib n : ℝ) * vertexLinearNorm α β a) /
        ((Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β a) - ((k₀ : ℤ) : ℝ) := by
    rw [hd_norm, Int.cast_natCast]; field_simp [ha_pos.ne', hf1_pos.ne']; ring
  have hf_eq2 : |lam| = ⌊(R - (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β a.extUpper -
      (Nat.fib n : ℝ) * vertexLinearNorm α β a) /
    ((Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β a)⌋ - (k₀ : ℤ) := by
    rw [hf_eq1, hquot1, Int.floor_sub_intCast]
  refine ⟨hf_eq1, hf_eq2, fun hk₀_pos ↦ ?_⟩
  obtain ⟨_, _, hk0_low, hk0_up⟩ := hk0_part hk₀_pos
  rw [vertexLinearNorm_addMulLeft, Nat.cast_sub hk₀_pos, Nat.cast_one] at hk0_low
  rw [vertexLinearNorm_addMulLeft] at hk0_up
  have hsplit1 : (R - (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β a.extUpper -
        (Nat.fib n : ℝ) * vertexLinearNorm α β a) /
        ((Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β a) =
      R / ((Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β a) -
        vertexLinearNorm α β a.extUpper / vertexLinearNorm α β a -
        (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ) := by field_simp [ha_pos.ne', hf1_pos.ne']
  have hfloor2 : ⌊R / ((Nat.fib (n + 2) : ℝ) * vertexLinearNorm α β a) -
        vertexLinearNorm α β a.extUpper / vertexLinearNorm α β a -
        (Nat.fib (n + 1) : ℝ) / (Nat.fib (n + 2) : ℝ)⌋ = (k₀ : ℤ) - 1 := by
    have hsplit2 : R / ((Nat.fib (n + 2) : ℝ) * vertexLinearNorm α β a) -
          vertexLinearNorm α β a.extUpper / vertexLinearNorm α β a -
          (Nat.fib (n + 1) : ℝ) / (Nat.fib (n + 2) : ℝ) =
        (R - (Nat.fib (n + 2) : ℝ) * vertexLinearNorm α β a.extUpper -
          (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β a) /
          ((Nat.fib (n + 2) : ℝ) * vertexLinearNorm α β a) := by
      field_simp [ha_pos.ne', hf2_pos.ne']
    rw [hsplit2, Int.floor_eq_iff]; push_cast
    exact ⟨(le_div_iff₀ hden2).mpr (by linarith), (div_lt_iff₀ hden2).mpr (by linarith)⟩
  rw [hf_eq2, hsplit1, hfloor2]; ring

/-- Symmetric floor formulas for $\lambda_r^n$ in the negative-fin case $(f_{c_{r+1}}^-)$
((9.7), `fib.tex:3348--3361`). -/
theorem dnaLayer_eq_floor_negFin {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {R : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hne : (linearCoronaIter hα hβ R (n - 1)).1.carrier.Nonempty)
    (r : Fin (linearCoronaIter hα hβ R n).1.m) (hlam : 0 ≤ linearDnaEntry hα hβ R hn r) :
    let b := (linearCoronaIter hα hβ R n).1
    let a := b.vertex r.castSucc; let d := b.vertex r.succ
    let k₀ := (b.isFareyEdge_vertex r).negFinOffset; let lam := linearDnaEntry hα hβ R hn r
    lam = ⌊(R - (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β a -
        (Nat.fib n : ℝ) * vertexLinearNorm α β d) /
      ((Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β d)⌋ ∧
    lam = ⌊(R - (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β d.extLower -
        (Nat.fib n : ℝ) * vertexLinearNorm α β d) /
      ((Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β d)⌋ - (k₀ : ℤ) ∧
    (0 < k₀ → lam =
      ⌊R / ((Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β d) -
          vertexLinearNorm α β d.extLower / vertexLinearNorm α β d -
          (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)⌋ -
        ⌊R / ((Nat.fib (n + 2) : ℝ) * vertexLinearNorm α β d) -
          vertexLinearNorm α β d.extLower / vertexLinearNorm α β d -
          (Nat.fib (n + 1) : ℝ) / (Nat.fib (n + 2) : ℝ)⌋ - 1) := by
  have hbounds := negFin_mem_and_fibNorm_bounds hα hβ hn hne r hlam; dsimp only at hbounds ⊢
  set a := (linearCoronaIter hα hβ R n).1.vertex r.castSucc with ha_def
  set d := (linearCoronaIter hα hβ R n).1.vertex r.succ with hd_def
  set he := (linearCoronaIter hα hβ R n).1.isFareyEdge_vertex r
  set k₀ := he.negFinOffset with hk₀_def; set lam := linearDnaEntry hα hβ R hn r with hlam_def
  obtain ⟨_, _, hk0_part, _, _, _, _, hk₁_low, hk₁_up⟩ := hbounds
  have hd_pos : 0 < vertexLinearNorm α β d := vertexLinearNorm_pos hα hβ d
  have hf1_pos : (0 : ℝ) < (Nat.fib (n + 1) : ℝ) := by
    exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos n)
  have hf2_pos : (0 : ℝ) < (Nat.fib (n + 2) : ℝ) := by
    exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos (n + 1))
  have hden1 : 0 < (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β d := mul_pos hf1_pos hd_pos
  have hden2 : 0 < (Nat.fib (n + 2) : ℝ) * vertexLinearNorm α β d := mul_pos hf2_pos hd_pos
  have ha_norm : vertexLinearNorm α β a =
      vertexLinearNorm α β d.extLower + (k₀ : ℝ) * vertexLinearNorm α β d := by
    rw [ha_def, ← he.extLower_addMulRight_negFinOffset, vertexLinearNorm_addMulRight, ← hk₀_def,
      ← hd_def]
  rw [Nat.add_sub_cancel, vertexLinearNorm_addMulRight, Nat.cast_add] at hk₁_low
  rw [vertexLinearNorm_addMulRight, Nat.cast_add, Nat.cast_add, Nat.cast_one] at hk₁_up
  simp only [← hd_def, ← hk₀_def, ← hlam_def, add_mul, one_mul, mul_add] at hk₁_low hk₁_up
  have hf_eq1 : lam = ⌊(R - (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β a -
      (Nat.fib n : ℝ) * vertexLinearNorm α β d) /
    ((Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β d)⌋ := by
    rw [← Int.natAbs_of_nonneg hlam]; symm; rw [Int.floor_eq_iff, Int.cast_natCast]
    exact ⟨(le_div_iff₀ hden1).mpr (by nlinarith), (div_lt_iff₀ hden1).mpr (by nlinarith)⟩
  have hquot1 : (R - (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β a -
        (Nat.fib n : ℝ) * vertexLinearNorm α β d) /
        ((Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β d) =
      (R - (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β d.extLower -
        (Nat.fib n : ℝ) * vertexLinearNorm α β d) /
        ((Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β d) - ((k₀ : ℤ) : ℝ) := by
    rw [ha_norm, Int.cast_natCast]; field_simp [hd_pos.ne', hf1_pos.ne']; ring
  have hf_eq2 : lam = ⌊(R - (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β d.extLower -
      (Nat.fib n : ℝ) * vertexLinearNorm α β d) /
    ((Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β d)⌋ - (k₀ : ℤ) := by
    rw [hf_eq1, hquot1, Int.floor_sub_intCast]
  refine ⟨hf_eq1, hf_eq2, fun hk₀_pos ↦ ?_⟩
  obtain ⟨_, _, hk0_low, hk0_up⟩ := hk0_part hk₀_pos
  rw [vertexLinearNorm_addMulRight, Nat.cast_sub hk₀_pos, Nat.cast_one] at hk0_low
  rw [vertexLinearNorm_addMulRight] at hk0_up
  have hsplit1 : (R - (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β d.extLower -
        (Nat.fib n : ℝ) * vertexLinearNorm α β d) /
        ((Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β d) =
      R / ((Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β d) -
        vertexLinearNorm α β d.extLower / vertexLinearNorm α β d -
        (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ) := by field_simp [hd_pos.ne', hf1_pos.ne']
  have hfloor2 : ⌊R / ((Nat.fib (n + 2) : ℝ) * vertexLinearNorm α β d) -
        vertexLinearNorm α β d.extLower / vertexLinearNorm α β d -
        (Nat.fib (n + 1) : ℝ) / (Nat.fib (n + 2) : ℝ)⌋ = (k₀ : ℤ) - 1 := by
    have hsplit2 : R / ((Nat.fib (n + 2) : ℝ) * vertexLinearNorm α β d) -
          vertexLinearNorm α β d.extLower / vertexLinearNorm α β d -
          (Nat.fib (n + 1) : ℝ) / (Nat.fib (n + 2) : ℝ) =
        (R - (Nat.fib (n + 2) : ℝ) * vertexLinearNorm α β d.extLower -
          (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β d) /
          ((Nat.fib (n + 2) : ℝ) * vertexLinearNorm α β d) := by
      field_simp [hd_pos.ne', hf2_pos.ne']
    rw [hsplit2, Int.floor_eq_iff]; push_cast
    exact ⟨(le_div_iff₀ hden2).mpr (by linarith), (div_lt_iff₀ hden2).mpr (by linarith)⟩
  rw [hf_eq2, hsplit1, hfloor2]; ring

/-- Activation criterion for a nontrivial positive fin $\lambda_r^n < 0$ ((9.8),
`fib.tex:3362--3370`). -/
theorem dnaLayer_neg_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {R : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hne : (linearCoronaIter hα hβ R (n - 1)).1.carrier.Nonempty)
    (r : Fin (linearCoronaIter hα hβ R n).1.m) :
    (linearDnaEntry hα hβ R hn r < 0 ↔
        1 ≤ (R - (Nat.fib (n + 1) : ℝ) *
                vertexLinearNorm α β ((linearCoronaIter hα hβ R n).1.vertex r.succ) -
              (Nat.fib n : ℝ) *
                vertexLinearNorm α β ((linearCoronaIter hα hβ R n).1.vertex r.castSucc)) /
            ((Nat.fib (n + 1) : ℝ) *
              vertexLinearNorm α β ((linearCoronaIter hα hβ R n).1.vertex r.castSucc))) ∧
      (linearDnaEntry hα hβ R hn r < 0 ↔
        (Nat.fib (n + 2) : ℝ) *
              vertexLinearNorm α β ((linearCoronaIter hα hβ R n).1.vertex r.castSucc) +
            (Nat.fib (n + 1) : ℝ) *
              vertexLinearNorm α β ((linearCoronaIter hα hβ R n).1.vertex r.succ) ≤ R) := by
  have hnot_both := not_both_edge_thresholds hα hβ R n r
  set a := (linearCoronaIter hα hβ R n).1.vertex r.castSucc
  set d := (linearCoronaIter hα hβ R n).1.vertex r.succ
  have ha_pos := vertexLinearNorm_pos hα hβ a; have hd_pos := vertexLinearNorm_pos hα hβ d
  have hf1_pos : (0 : ℝ) < (Nat.fib (n + 1) : ℝ) := by
    exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos n)
  have hden_a := mul_pos hf1_pos ha_pos; have hden_d := mul_pos hf1_pos hd_pos
  have hfib : (Nat.fib (n + 2) : ℝ) = (Nat.fib n : ℝ) + (Nat.fib (n + 1) : ℝ) := by
    exact_mod_cast Nat.fib_add_two
  have hiff_alg : 1 ≤ (R - (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β d -
        (Nat.fib n : ℝ) * vertexLinearNorm α β a) /
        ((Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β a) ↔
      (Nat.fib (n + 2) : ℝ) * vertexLinearNorm α β a +
        (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β d ≤ R := by
    rw [le_div_iff₀ hden_a, hfib]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  suffices hmain : linearDnaEntry hα hβ R hn r < 0 ↔
      1 ≤ (R - (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β d -
            (Nat.fib n : ℝ) * vertexLinearNorm α β a) /
          ((Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β a) from ⟨hmain, hmain.trans hiff_alg⟩
  refine ⟨fun hlt ↦ ?_, fun hge ↦ ?_⟩
  · have hf1 := (abs_dnaLayer_eq_floor_posFin hα hβ hn hne r hlt.le).1
    have habs_ge : (1 : ℤ) ≤ |linearDnaEntry hα hβ R hn r| := by rw [abs_of_neg hlt]; omega
    exact_mod_cast Int.le_floor.mp (hf1 ▸ habs_ge)
  · by_contra hnn; push Not at hnn; rcases eq_or_lt_of_le hnn with h0 | hpos
    · have hf1 := (abs_dnaLayer_eq_floor_posFin hα hβ hn hne r h0.symm.le).1
      have hge1 : (1 : ℤ) ≤ ⌊(R - (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β d -
            (Nat.fib n : ℝ) * vertexLinearNorm α β a) /
          ((Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β a)⌋ := Int.le_floor.mpr (by simpa)
      rw [← hf1, ← h0, abs_zero] at hge1; omega
    · have hf_neg := (dnaLayer_eq_floor_negFin hα hβ hn hne r hpos.le).1
      have hge1_d : (1 : ℝ) ≤ (R - (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β a -
            (Nat.fib n : ℝ) * vertexLinearNorm α β d) /
          ((Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β d) := by
        exact_mod_cast Int.le_floor.mp (hf_neg ▸ (by omega : (1 : ℤ) ≤ linearDnaEntry hα hβ R hn r))
      rw [le_div_iff₀ hden_d] at hge1_d; exact hnot_both ⟨hiff_alg.mp hge, by nlinarith [hfib]⟩

/-- Activation criterion for a nontrivial negative fin $\lambda_r^n > 0$ ((9.10),
`fib.tex:3396--3400`). -/
theorem dnaLayer_pos_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {R : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hne : (linearCoronaIter hα hβ R (n - 1)).1.carrier.Nonempty)
    (r : Fin (linearCoronaIter hα hβ R n).1.m) :
    (0 < linearDnaEntry hα hβ R hn r ↔
        1 ≤ (R - (Nat.fib (n + 1) : ℝ) *
                vertexLinearNorm α β ((linearCoronaIter hα hβ R n).1.vertex r.castSucc) -
              (Nat.fib n : ℝ) *
                vertexLinearNorm α β ((linearCoronaIter hα hβ R n).1.vertex r.succ)) /
            ((Nat.fib (n + 1) : ℝ) *
              vertexLinearNorm α β ((linearCoronaIter hα hβ R n).1.vertex r.succ))) ∧
      (0 < linearDnaEntry hα hβ R hn r ↔
        (Nat.fib (n + 2) : ℝ) *
              vertexLinearNorm α β ((linearCoronaIter hα hβ R n).1.vertex r.succ) +
            (Nat.fib (n + 1) : ℝ) *
              vertexLinearNorm α β ((linearCoronaIter hα hβ R n).1.vertex r.castSucc) ≤ R) := by
  have hnot_both := not_both_edge_thresholds hα hβ R n r
  have hneg_iff := (dnaLayer_neg_iff hα hβ hn hne r).2
  set a := (linearCoronaIter hα hβ R n).1.vertex r.castSucc
  set d := (linearCoronaIter hα hβ R n).1.vertex r.succ
  have hd_pos := vertexLinearNorm_pos hα hβ d
  have hf1_pos : (0 : ℝ) < (Nat.fib (n + 1) : ℝ) := by
    exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos n)
  have hden_d := mul_pos hf1_pos hd_pos
  have hfib : (Nat.fib (n + 2) : ℝ) = (Nat.fib n : ℝ) + (Nat.fib (n + 1) : ℝ) := by
    exact_mod_cast Nat.fib_add_two
  have hiff_alg : 1 ≤ (R - (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β a -
        (Nat.fib n : ℝ) * vertexLinearNorm α β d) /
        ((Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β d) ↔
      (Nat.fib (n + 2) : ℝ) * vertexLinearNorm α β d +
        (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β a ≤ R := by
    rw [le_div_iff₀ hden_d, hfib]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  suffices hmain : 0 < linearDnaEntry hα hβ R hn r ↔
      1 ≤ (R - (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β a -
            (Nat.fib n : ℝ) * vertexLinearNorm α β d) /
          ((Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β d) from ⟨hmain, hmain.trans hiff_alg⟩
  refine ⟨fun hpos ↦ ?_, fun hge ↦ ?_⟩
  · have hf1 := (dnaLayer_eq_floor_negFin hα hβ hn hne r hpos.le).1
    exact_mod_cast Int.le_floor.mp (hf1 ▸ (by omega : (1 : ℤ) ≤ linearDnaEntry hα hβ R hn r))
  · by_contra hnp; push Not at hnp; rcases lt_or_eq_of_le hnp with hlt | h0
    · exact hnot_both ⟨hneg_iff.mp hlt, hiff_alg.mp hge⟩
    · have hf1 := (dnaLayer_eq_floor_negFin hα hβ hn hne r h0.symm.le).1
      have hge1 : (1 : ℤ) ≤ ⌊(R - (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β a -
            (Nat.fib n : ℝ) * vertexLinearNorm α β d) /
          ((Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β d)⌋ := Int.le_floor.mpr (by simpa)
      rw [← hf1, h0] at hge1; omega

/-- Structural consequences of $\lambda_r^n < 0$ in $(f_{c_r}^+)$ ((9.9),
`fib.tex:3371--3395`): $k_0 \ge 1$, $k_1 \ge 3$, $|c_r| < |c_{r+1}|$ (whenever $c_r$ is interior
or $c^n \ne \emptyset$), and every interior left endpoint $c_r = u \in c^n$ lies in
$\Phi^{n+1} c_R^{(\alpha, \beta)}$ (`c_r ∈ (c^n)^{\min}`). -/
theorem posFin_nonzero_properties {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {R : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hne : (linearCoronaIter hα hβ R (n - 1)).1.carrier.Nonempty)
    (r : Fin (linearCoronaIter hα hβ R n).1.m) (hlam : linearDnaEntry hα hβ R hn r < 0) :
    let b := (linearCoronaIter hα hβ R n).1
    let a := b.vertex r.castSucc; let d := b.vertex r.succ
    let k₀ := (b.isFareyEdge_vertex r).posFinOffset
    let k₁ := k₀ + (linearDnaEntry hα hβ R hn r).natAbs + 1
    ((0 < r.1 ∨ b.carrier.Nonempty) →
        1 ≤ k₀ ∧ 3 ≤ k₁ ∧ vertexLinearNorm α β a < vertexLinearNorm α β d) ∧
      (∀ u : PosRatPair, a = (u : FareyVertex) →
        u ∈ (linearCoronaIter hα hβ R (n + 1)).1 ∧ a ∈ b.minSet) := by
  have hthresh := (dnaLayer_neg_iff hα hβ hn hne r).2.mp hlam; dsimp only
  let b := (linearCoronaIter hα hβ R n).1
  set a := (linearCoronaIter hα hβ R n).1.vertex r.castSucc with ha_def
  set d := (linearCoronaIter hα hβ R n).1.vertex r.succ with hd_def
  set he := (linearCoronaIter hα hβ R n).1.isFareyEdge_vertex r
  set k₀ := he.posFinOffset with hk₀_def
  have hfib_le : (Nat.fib (n + 1) : ℝ) ≤ (Nat.fib (n + 2) : ℝ) := by
    exact_mod_cast Nat.fib_mono (Nat.le_succ (n + 1))
  have hk0_of_coe : ∀ u : PosRatPair, a = (u : FareyVertex) → 1 ≤ k₀ := fun u hau ↦ by
    by_contra hk0; have hk0_eq : k₀ = 0 := by omega
    have hd_eq : d = u.upperVertex := by
      have h : d = (FareyVertex.isFareyEdge_extUpper he.left_ne_infty).addMulLeft k₀ :=
        he.extUpper_addMulLeft_posFinOffset.symm
      rw [hk0_eq] at h; simp only [← ha_def, hau, FareyVertex.extUpper_coe] at h
      exact h.trans (by ext <;> simp)
    have hlt_up : vertexLinearNorm α β u.upperVertex < linearNorm α β u := by
      linarith [linearNorm_eq_add_vertices α β u, vertexLinearNorm_pos hα hβ u.lowerVertex]
    have hboth : (Nat.fib (n + 2) : ℝ) * vertexLinearNorm α β he.mediant.upperVertex +
          (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β he.mediant.lowerVertex ≤ R ∧
        (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β he.mediant.upperVertex +
          (Nat.fib (n + 2) : ℝ) * vertexLinearNorm α β he.mediant.lowerVertex ≤ R := by
      rw [he.upperVertex_mediant, he.lowerVertex_mediant, ← hd_def, ← ha_def, hd_eq, hau,
        vertexLinearNorm_coe_eq]
      rw [hau, hd_eq, vertexLinearNorm_coe_eq] at hthresh; exact ⟨by nlinarith, by nlinarith⟩
    exact not_mem_between_adjacent_vertices b r he.lt_mediant he.mediant_lt
      ((mem_linearCoronaIter_iff hα hβ R n).mpr hboth)
  refine ⟨fun hcond ↦ ?_, fun u hau ↦ ?_⟩
  · have hk₀1 : 1 ≤ k₀ := by
      by_cases hr0 : 0 < r.1
      · obtain ⟨u, _, hu_eq⟩ := IdealSet.vertex_posRat_of_interior (c := b) (i := r.castSucc)
          hr0 r.2
        exact hk0_of_coe u hu_eq.symm
      · have hb_ne : b.carrier.Nonempty := hcond.resolve_left hr0
        have hr_zero : r.1 = 0 := by omega
        have ha0 : a = FareyVertex.zero := by
          rw [ha_def, show r.castSucc = 0 from Fin.ext hr_zero, IdealSet.vertex_zero]
        by_contra hk0; have hk0_eq : k₀ = 0 := by omega
        have hd_inf : d = FareyVertex.infty := by
          have h : d = (FareyVertex.isFareyEdge_extUpper he.left_ne_infty).addMulLeft k₀ :=
            he.extUpper_addMulLeft_posFinOffset.symm
          rw [hk0_eq] at h; simp only [← ha_def, ha0, FareyVertex.extUpper_zero] at h
          exact h.trans (by ext <;> simp)
        have hbm : 2 ≤ b.m := IdealSet.nonempty_iff_two_le_m.mp hb_ne
        have hval := congrArg Fin.val (b.vertex_injective (hd_inf.trans b.vertex_last.symm))
        simp only [Fin.val_succ, hr_zero, zero_add, Fin.val_last] at hval; omega
    have hlam_abs : 1 ≤ (linearDnaEntry hα hβ R hn r).natAbs := Int.natAbs_pos.mpr hlam.ne
    have hd_norm : vertexLinearNorm α β d =
        vertexLinearNorm α β a.extUpper + (k₀ : ℝ) * vertexLinearNorm α β a := by
      rw [hd_def, ← he.extUpper_addMulLeft_posFinOffset, vertexLinearNorm_addMulLeft, ← hk₀_def,
        ← ha_def]
    have ha_pos := vertexLinearNorm_pos hα hβ a
    have hup_pos := vertexLinearNorm_pos hα hβ a.extUpper
    have hmul_ge : vertexLinearNorm α β a ≤ (k₀ : ℝ) * vertexLinearNorm α β a :=
      le_mul_of_one_le_left ha_pos.le (by exact_mod_cast hk₀1 : (1 : ℝ) ≤ (k₀ : ℝ))
    exact ⟨hk₀1, by omega, by linarith⟩
  · rw [← ha_def] at hau; have hk₀1 : 1 ≤ k₀ := hk0_of_coe u hau
    have hu_b : u ∈ b := vertex_posRat_mem_of_coe_eq b (ha_def.symm.trans hau).symm
    have hd_norm : vertexLinearNorm α β d =
        vertexLinearNorm α β u.upperVertex + (k₀ : ℝ) * linearNorm α β u := by
      rw [hd_def, ← he.extUpper_addMulLeft_posFinOffset, vertexLinearNorm_addMulLeft, ← hk₀_def,
        ← ha_def, hau, FareyVertex.extUpper_coe, vertexLinearNorm_coe_eq]
    have hu_sum := linearNorm_eq_add_vertices α β u
    have hup_pos := vertexLinearNorm_pos hα hβ u.upperVertex
    have hlo_pos := vertexLinearNorm_pos hα hβ u.lowerVertex
    have hd_ge : vertexLinearNorm α β u.upperVertex + linearNorm α β u ≤
        vertexLinearNorm α β d := by
      rw [hd_norm]; linarith [le_mul_of_one_le_left (linearNorm_pos hα hβ u).le
        (by exact_mod_cast hk₀1 : (1 : ℝ) ≤ (k₀ : ℝ))]
    rw [hau, vertexLinearNorm_coe_eq] at hthresh
    have hf1_pos : (0 : ℝ) < (Nat.fib (n + 1) : ℝ) := by
      exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos n)
    have hup_mem : u.upperChild ∈ b := by
      rw [mem_linearCoronaIter_iff hα hβ R n, PosRatPair.upperVertex_upperChild,
        PosRatPair.lowerVertex_upperChild, vertexLinearNorm_coe_eq]
      exact ⟨by nlinarith, by nlinarith⟩
    have hlo_mem : u.lowerChild ∈ b := by
      rw [mem_linearCoronaIter_iff hα hβ R n, PosRatPair.upperVertex_lowerChild,
        PosRatPair.lowerVertex_lowerChild, vertexLinearNorm_coe_eq]
      exact ⟨by nlinarith, by nlinarith⟩
    have hu_phi : u ∈ b.Phi := IdealSet.mem_Phi.mpr ⟨hu_b, hup_mem, hlo_mem⟩
    have hu_succ : u ∈ (linearCoronaIter hα hβ R (n + 1)).1 := by
      rw [linearCoronaIter_succ]
      exact (IdealSet.mem_phiIdeal
        (IdealSet.isCorona_isStarSet (linearCoronaIter hα hβ R n).2)).mpr hu_phi
    exact ⟨hu_succ, IdealSet.mem_minSet.mpr (.inr (.inr ⟨u, hu_phi, (ha_def.symm.trans hau).symm⟩))⟩

/-- Symmetric consequences of $\lambda_r^n > 0$ in $(f_{c_{r+1}}^-)$ ((9.10),
`fib.tex:3396--3403`): $k_0 \ge 1$, $k_1 \ge 3$, $|c_{r+1}| < |c_r|$ (`|c_{i-1}| > |c_i|`), and
every interior right endpoint $c_{r+1} = w \in c^n$ lies in $\Phi^{n+1} c_R^{(\alpha, \beta)}$
(`c_{r+1} ∈ (c^n)^{\min}`). -/
theorem negFin_nonzero_properties {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {R : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hne : (linearCoronaIter hα hβ R (n - 1)).1.carrier.Nonempty)
    (r : Fin (linearCoronaIter hα hβ R n).1.m) (hlam : 0 < linearDnaEntry hα hβ R hn r) :
    let b := (linearCoronaIter hα hβ R n).1
    let a := b.vertex r.castSucc; let d := b.vertex r.succ
    let k₀ := (b.isFareyEdge_vertex r).negFinOffset
    let k₁ := k₀ + (linearDnaEntry hα hβ R hn r).natAbs + 1
    ((r.1 + 1 < b.m ∨ b.carrier.Nonempty) →
        1 ≤ k₀ ∧ 3 ≤ k₁ ∧ vertexLinearNorm α β d < vertexLinearNorm α β a) ∧
      (∀ w : PosRatPair, d = (w : FareyVertex) →
        w ∈ (linearCoronaIter hα hβ R (n + 1)).1 ∧ d ∈ b.minSet) := by
  have hthresh := (dnaLayer_pos_iff hα hβ hn hne r).2.mp hlam; dsimp only
  let b := (linearCoronaIter hα hβ R n).1
  set a := (linearCoronaIter hα hβ R n).1.vertex r.castSucc with ha_def
  set d := (linearCoronaIter hα hβ R n).1.vertex r.succ with hd_def
  set he := (linearCoronaIter hα hβ R n).1.isFareyEdge_vertex r
  set k₀ := he.negFinOffset with hk₀_def
  have hfib_le : (Nat.fib (n + 1) : ℝ) ≤ (Nat.fib (n + 2) : ℝ) := by
    exact_mod_cast Nat.fib_mono (Nat.le_succ (n + 1))
  have hk0_of_coe : ∀ w : PosRatPair, d = (w : FareyVertex) → 1 ≤ k₀ := fun w hdw ↦ by
    by_contra hk0; have hk0_eq : k₀ = 0 := by omega
    have ha_eq : a = w.lowerVertex := by
      have h : a = (FareyVertex.isFareyEdge_extLower he.right_ne_zero).addMulRight k₀ :=
        he.extLower_addMulRight_negFinOffset.symm
      rw [hk0_eq] at h; simp only [← hd_def, hdw, FareyVertex.extLower_coe] at h
      exact h.trans (by ext <;> simp)
    have hlt_lo : vertexLinearNorm α β w.lowerVertex < linearNorm α β w := by
      linarith [linearNorm_eq_add_vertices α β w, vertexLinearNorm_pos hα hβ w.upperVertex]
    have hboth : (Nat.fib (n + 2) : ℝ) * vertexLinearNorm α β he.mediant.upperVertex +
          (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β he.mediant.lowerVertex ≤ R ∧
        (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β he.mediant.upperVertex +
          (Nat.fib (n + 2) : ℝ) * vertexLinearNorm α β he.mediant.lowerVertex ≤ R := by
      rw [he.upperVertex_mediant, he.lowerVertex_mediant, ← hd_def, ← ha_def, ha_eq, hdw,
        vertexLinearNorm_coe_eq]
      rw [hdw, ha_eq, vertexLinearNorm_coe_eq] at hthresh; exact ⟨by nlinarith, by nlinarith⟩
    exact not_mem_between_adjacent_vertices b r he.lt_mediant he.mediant_lt
      ((mem_linearCoronaIter_iff hα hβ R n).mpr hboth)
  refine ⟨fun hcond ↦ ?_, fun w hdw ↦ ?_⟩
  · have hk₀1 : 1 ≤ k₀ := by
      by_cases hrm : r.1 + 1 < (linearCoronaIter hα hβ R n).1.m
      · obtain ⟨w, _, hw_eq⟩ := IdealSet.vertex_posRat_of_interior (c := b) (i := r.succ)
          (Nat.succ_pos r.1) hrm
        exact hk0_of_coe w hw_eq.symm
      · have hb_ne : b.carrier.Nonempty := hcond.resolve_left hrm
        have hr_last : r.1 + 1 = (linearCoronaIter hα hβ R n).1.m := by have := r.2; omega
        have hd_inf : d = FareyVertex.infty := by
          rw [hd_def, show r.succ = Fin.last _ from Fin.ext hr_last, IdealSet.vertex_last]
        by_contra hk0; have hk0_eq : k₀ = 0 := by omega
        have ha_zero : a = FareyVertex.zero := by
          have h : a = (FareyVertex.isFareyEdge_extLower he.right_ne_zero).addMulRight k₀ :=
            he.extLower_addMulRight_negFinOffset.symm
          rw [hk0_eq] at h; simp only [← hd_def, hd_inf, FareyVertex.extLower_infty] at h
          exact h.trans (by ext <;> simp)
        have hbm : 2 ≤ (linearCoronaIter hα hβ R n).1.m := IdealSet.nonempty_iff_two_le_m.mp hb_ne
        have hval := congrArg Fin.val (b.vertex_injective (ha_zero.trans b.vertex_zero.symm))
        simp only [Fin.val_castSucc, Fin.val_zero] at hval; omega
    have hlam_abs : 1 ≤ (linearDnaEntry hα hβ R hn r).natAbs := Int.natAbs_pos.mpr hlam.ne'
    have ha_norm : vertexLinearNorm α β a =
        vertexLinearNorm α β d.extLower + (k₀ : ℝ) * vertexLinearNorm α β d := by
      rw [ha_def, ← he.extLower_addMulRight_negFinOffset, vertexLinearNorm_addMulRight, ← hk₀_def,
        ← hd_def]
    have hd_pos := vertexLinearNorm_pos hα hβ d
    have hlo_pos := vertexLinearNorm_pos hα hβ d.extLower
    have hmul_ge : vertexLinearNorm α β d ≤ (k₀ : ℝ) * vertexLinearNorm α β d :=
      le_mul_of_one_le_left hd_pos.le (by exact_mod_cast hk₀1 : (1 : ℝ) ≤ (k₀ : ℝ))
    exact ⟨hk₀1, by omega, by linarith⟩
  · rw [← hd_def] at hdw; have hk₀1 : 1 ≤ k₀ := hk0_of_coe w hdw
    have hw_b : w ∈ b := vertex_posRat_mem_of_coe_eq b (hd_def.symm.trans hdw).symm
    have ha_norm : vertexLinearNorm α β a =
        vertexLinearNorm α β w.lowerVertex + (k₀ : ℝ) * linearNorm α β w := by
      rw [ha_def, ← he.extLower_addMulRight_negFinOffset, vertexLinearNorm_addMulRight, ← hk₀_def,
        ← hd_def, hdw, FareyVertex.extLower_coe, vertexLinearNorm_coe_eq]
    have hw_sum := linearNorm_eq_add_vertices α β w
    have hup_pos := vertexLinearNorm_pos hα hβ w.upperVertex
    have hlo_pos := vertexLinearNorm_pos hα hβ w.lowerVertex
    have ha_ge : vertexLinearNorm α β w.lowerVertex + linearNorm α β w ≤
        vertexLinearNorm α β a := by
      rw [ha_norm]; linarith [le_mul_of_one_le_left (linearNorm_pos hα hβ w).le
        (by exact_mod_cast hk₀1 : (1 : ℝ) ≤ (k₀ : ℝ))]
    rw [hdw, vertexLinearNorm_coe_eq] at hthresh
    have hf1_pos : (0 : ℝ) < (Nat.fib (n + 1) : ℝ) := by
      exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos n)
    have hup_mem : w.upperChild ∈ b := by
      rw [mem_linearCoronaIter_iff hα hβ R n, PosRatPair.upperVertex_upperChild,
        PosRatPair.lowerVertex_upperChild, vertexLinearNorm_coe_eq]
      exact ⟨by nlinarith, by nlinarith⟩
    have hlo_mem : w.lowerChild ∈ b := by
      rw [mem_linearCoronaIter_iff hα hβ R n, PosRatPair.upperVertex_lowerChild,
        PosRatPair.lowerVertex_lowerChild, vertexLinearNorm_coe_eq]
      exact ⟨by nlinarith, by nlinarith⟩
    have hw_phi : w ∈ b.Phi := IdealSet.mem_Phi.mpr ⟨hw_b, hup_mem, hlo_mem⟩
    have hw_succ : w ∈ (linearCoronaIter hα hβ R (n + 1)).1 := by
      rw [linearCoronaIter_succ]
      exact (IdealSet.mem_phiIdeal
        (IdealSet.isCorona_isStarSet (linearCoronaIter hα hβ R n).2)).mpr hw_phi
    exact ⟨hw_succ, IdealSet.mem_minSet.mpr (.inr (.inr ⟨w, hw_phi, (hd_def.symm.trans hdw).symm⟩))⟩

end Papers.arxiv_2105_14537

end
