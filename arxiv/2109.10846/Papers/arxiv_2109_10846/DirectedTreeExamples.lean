module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shailesh Trivedi,
   "Bounded point evaluation for operators with the wandering subspace property",
   arXiv:2109.10846 (v2), https://arxiv.org/abs/2109.10846.
   Original paper copyright (c) 2021 Shailesh Trivedi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2109_10846.WeightedShiftBase
public import Papers.arxiv_2109_10846.WeightedShiftExamples

/-!
# Example 3.8: Weighted Shifts on the Rooted Directed Tree $\mathscr{T}_{k,0}$

Formalization under standard Lean axioms of Example 3.8 from Section 3 of Shailesh Trivedi,
*Bounded point evaluation for operators with the wandering subspace property*
(`arXiv:2109.10846v2`):

* Vertex set `Ex38Vertex k = Unit ⊕ (ℕ × Fin k)` modeling the rooted directed tree
  $\mathscr{T}_{k,0}$ ($k \ge 1$ branches), vertex weights `ex38VertexWeight`, root normalization
  `ex38RootNormSq`, and the bounded weighted shift `ex38Op` on $\ell^2(\mathscr{T}_{k,0})$.
* Left-invertibility (`isLeftInvertible_ex38Op`), explicit Cauchy dual action, analyticity of $T'$
  (`isAnalyticOperator_cauchyDual_ex38Op`), and the wandering subspace property
  (`hasWanderingSubspaceProperty_ex38Op`).
* Characterization of $\ker T^*$ (`ker_adjoint_ex38Op_iff`), local spectral radius upper bound on
  $\ker T^*$ (`localSpectralRadius_cauchyDual_ex38Op_le`), spectral radius lower bound
  (`liminf_sup_inv_prod_le_spectralRadius_cauchyDual_ex38Op`), strict disc inclusion
  $\mathbb{D}(0, r(T')^{-1}) \subsetneq \mathbb{D}(0, r) \subseteq \mathrm{abpe}(T)
  \subseteq \mathrm{bpe}(T)$ (`eball_inv_spectralRadius_ex38Op_ssubset`), and verification that
  `ex37Weight` satisfies all hypotheses `(i)`–`(iii)` (`ex37Weight_satisfies_ex38_hypotheses`).

## Main declarations

* `Papers.arxiv_2109_10846.Ex38Vertex`, `Papers.arxiv_2109_10846.ex38VertexWeight`,
  `Papers.arxiv_2109_10846.ex38RootNormSq`, `Papers.arxiv_2109_10846.ex38Op`
* `Papers.arxiv_2109_10846.isLeftInvertible_ex38Op`,
  `Papers.arxiv_2109_10846.isAnalyticOperator_ex38Op`,
  `Papers.arxiv_2109_10846.isAnalyticOperator_cauchyDual_ex38Op`,
  `Papers.arxiv_2109_10846.hasWanderingSubspaceProperty_ex38Op`,
  `Papers.arxiv_2109_10846.ker_adjoint_ex38Op_iff`
* `Papers.arxiv_2109_10846.localSpectralRadius_cauchyDual_ex38Op_le`,
  `Papers.arxiv_2109_10846.liminf_sup_inv_prod_le_spectralRadius_cauchyDual_ex38Op`,
  `Papers.arxiv_2109_10846.eball_inv_spectralRadius_ex38Op_ssubset`,
  `Papers.arxiv_2109_10846.ex37Weight_satisfies_ex38_hypotheses`,
  `Papers.arxiv_2109_10846.ex38Op_ex37Weight_witness`

## Source correspondence

* Section 3, Example 3.8 (`arXiv:2109.10846v2`, `main.tex`, lines 901–994): `Ex38Vertex`,
  `ex38VertexWeight`, `ex38RootNormSq`, `ex38Op`, `isLeftInvertible_ex38Op`,
  `isAnalyticOperator_cauchyDual_ex38Op`, `hasWanderingSubspaceProperty_ex38Op`,
  `ker_adjoint_ex38Op_iff`, `localSpectralRadius_cauchyDual_ex38Op_le`,
  `liminf_sup_inv_prod_le_spectralRadius_cauchyDual_ex38Op`,
  `eball_inv_spectralRadius_ex38Op_ssubset`, `ex37Weight_satisfies_ex38_hypotheses`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_10846

open ContinuousLinearMap Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace BigOperators

section Example38

/-- Vertex set $V = \{(0,0)\} \sqcup (\mathbb{N} \times \mathrm{Fin}\,k)$ of the rooted directed
tree $\mathscr{T}_{k,0}$ (`arXiv:2109.10846v2`, Example 3.8), where `Sum.inl ()` is $(0,0)$ and
`Sum.inr (m, j)` represents $(m+1, j+1)$ for $m \ge 0$ and $0 \le j < k$. -/
abbrev Ex38Vertex (k : ℕ) := Unit ⊕ (ℕ × Fin k)

private noncomputable abbrev L2Tree (k : ℕ) := lp (fun _ : Ex38Vertex k ↦ ℂ) 2

/-- Incoming-edge weight $\lambda_v$ on $\mathscr{T}_{k,0}$: $\lambda_{(m+1, 1)} = w(m+1)$ along
the first branch ($j = 0$) and $1$ on all other branches ($j \ne 0$). -/
noncomputable def ex38VertexWeight {k : ℕ} (w : ℕ → ℝ) : Ex38Vertex k → ℝ
  | Sum.inl () => 1
  | Sum.inr (m, j) => if j.1 = 0 then w (m + 1) else 1

/-- Root normalization $\|T e_{(0,0)}\|^2 = \sum_{j : \mathrm{Fin}\,k} \lambda_{(1, j+1)}^2$
in Example 3.8. -/
noncomputable def ex38RootNormSq (k : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ j : Fin k, ex38VertexWeight w (Sum.inr (0, j)) ^ 2

private lemma ex38VertexWeight_mem_Ioc {k : ℕ} {w : ℕ → ℝ}
    (hw : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1) (v : Ex38Vertex k) :
    0 < ex38VertexWeight w v ∧ ex38VertexWeight w v ≤ 1 := by
  rcases v with _ | ⟨m, j⟩
  · simp [ex38VertexWeight]
  · simp only [ex38VertexWeight]; split_ifs
    · exact hw (m + 1) (by omega)
    · norm_num

private lemma ex38VertexWeight_mul_norm_sq_le {k : ℕ} {w : ℕ → ℝ}
    (hw : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1) (v : Ex38Vertex k) (z : ℂ) :
    ‖(ex38VertexWeight w v : ℂ) * z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  obtain ⟨hlo, hhi⟩ := ex38VertexWeight_mem_Ioc hw v
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlo.le, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)

private lemma ex38_prod_pos {w : ℕ → ℝ} (hw : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1)
    (a b : ℕ) (ha : 1 ≤ a) : 0 < ∏ j ∈ Finset.Icc a b, w j :=
  Finset.prod_pos fun j hj ↦ (hw j (by have := (Finset.mem_Icc.mp hj).1; omega)).1

private lemma ex38_prod_le_one {w : ℕ → ℝ} (hw : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1)
    (a b : ℕ) (ha : 1 ≤ a) : ∏ j ∈ Finset.Icc a b, w j ≤ 1 := by
  by_cases hab : a ≤ b
  · induction b, hab using Nat.le_induction with
    | base => simp [(hw a ha).2]
    | succ k hk ih =>
      rw [Icc_insert_succ (by omega), Finset.prod_insert (by simp)]
      have h1 := hw (k + 1) (by omega); have hp := (ex38_prod_pos hw a k ha).le; nlinarith
  · rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty]

private lemma ex38_pow_le_prod {w : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hwc : ∀ n ≥ 1, c ≤ w n) (n : ℕ) : c ^ n ≤ ∏ j ∈ Finset.Icc 1 n, w j := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Icc_insert_succ (by omega), Finset.prod_insert (by simp)]
    have h1 := hwc (k + 1) (by omega); nlinarith [pow_nonneg hc.le k]

private lemma ex38_summable_of_nonneg {k : ℕ} {f : Ex38Vertex k → ℝ}
    (h0 : ∀ v, 0 ≤ f v) (hrow : ∀ j : Fin k, Summable (fun m : ℕ ↦ f (Sum.inr (m, j)))) :
    Summable f := by
  have hprod : Summable (fun p : Fin k × ℕ ↦ f (Sum.inr (p.2, p.1))) :=
    (summable_prod_of_nonneg fun p ↦ h0 (Sum.inr (p.2, p.1))).mpr ⟨hrow, Summable.of_finite⟩
  exact Summable.sum (f := f) Summable.of_finite
    (((Equiv.prodComm ℕ (Fin k)).summable_iff
      (f := fun p : Fin k × ℕ ↦ f (Sum.inr (p.2, p.1)))).mpr hprod)

private lemma ex38_tsum_nonneg_eq {k : ℕ} {f : Ex38Vertex k → ℝ}
    (h0 : ∀ v, 0 ≤ f v) (hrow : ∀ j : Fin k, Summable (fun m : ℕ ↦ f (Sum.inr (m, j)))) :
    ∑' v : Ex38Vertex k, f v = f (Sum.inl ()) + ∑ j : Fin k, ∑' m : ℕ, f (Sum.inr (m, j)) := by
  have hprod : Summable (fun p : Fin k × ℕ ↦ f (Sum.inr (p.2, p.1))) :=
    (summable_prod_of_nonneg fun p ↦ h0 (Sum.inr (p.2, p.1))).mpr ⟨hrow, Summable.of_finite⟩
  have hinr : Summable (fun p : ℕ × Fin k ↦ f (Sum.inr p)) :=
    ((Equiv.prodComm ℕ (Fin k)).summable_iff
      (f := fun p : Fin k × ℕ ↦ f (Sum.inr (p.2, p.1)))).mpr hprod
  have hcomm : (∑' i : ℕ × Fin k, f (Sum.inr i)) =
      ∑' c : ℕ × Fin k, f (Sum.inr (c.1, c.2)) := rfl
  rw [(Summable.of_finite (f := fun _ : Unit ↦ f (Sum.inl ()))).tsum_sum hinr, tsum_fintype,
    Fintype.sum_unique, PUnit.default_eq_unit, hcomm,
    ((Equiv.prodComm (Fin k) ℕ).tsum_eq (fun c : ℕ × Fin k ↦ f (Sum.inr (c.1, c.2)))).symm]
  dsimp only [Equiv.prodComm_apply, Prod.swap]
  rw [hprod.tsum_prod, tsum_fintype]

private lemma ex38_tsum_complex {k : ℕ} {g : Ex38Vertex k → ℂ} (hg : Summable g) :
    ∑' v : Ex38Vertex k, g v = g (Sum.inl ()) + ∑ j : Fin k, ∑' m : ℕ, g (Sum.inr (m, j)) := by
  have hinl : Summable (g ∘ Sum.inl) := hg.comp_injective Sum.inl_injective
  have hinr : Summable (g ∘ Sum.inr) := hg.comp_injective Sum.inr_injective
  have hprod : Summable (fun p : Fin k × ℕ ↦ g (Sum.inr (p.2, p.1))) :=
    hinr.comp_injective (Equiv.prodComm (Fin k) ℕ).injective
  have hcomm : (∑' i : ℕ × Fin k, g (Sum.inr i)) =
      ∑' c : ℕ × Fin k, g (Sum.inr (c.1, c.2)) := rfl
  rw [hinl.tsum_sum hinr, tsum_fintype, Fintype.sum_unique, PUnit.default_eq_unit, hcomm,
    ((Equiv.prodComm (Fin k) ℕ).tsum_eq (fun c : ℕ × Fin k ↦ g (Sum.inr (c.1, c.2)))).symm]
  dsimp only [Equiv.prodComm_apply, Prod.swap]
  rw [hprod.tsum_prod, tsum_fintype]

private lemma lp2_ex38_row_summable {k : ℕ} (f : L2Tree k) (j : Fin k) :
    Summable (fun m : ℕ ↦ ‖f (Sum.inr (m, j))‖ ^ 2) :=
  (lp2_summable_norm_sq f).comp_injective fun _ _ h ↦ by cases h; rfl

private lemma lp2_ex38_norm_sq {k : ℕ} (f : L2Tree k) : ‖f‖ ^ 2 =
    ‖f (Sum.inl ())‖ ^ 2 + ∑ j : Fin k, ∑' m : ℕ, ‖f (Sum.inr (m, j))‖ ^ 2 := by
  rw [lp2_norm_sq_eq_tsum]
  exact ex38_tsum_nonneg_eq (fun _ ↦ sq_nonneg _) (lp2_ex38_row_summable f)

private noncomputable def ex38Fun {k : ℕ} (w : ℕ → ℝ) (f : Ex38Vertex k → ℂ) : Ex38Vertex k → ℂ
  | Sum.inl () => 0
  | Sum.inr (0, j) => (ex38VertexWeight w (Sum.inr (0, j)) : ℂ) * f (Sum.inl ())
  | Sum.inr (m + 1, j) => (ex38VertexWeight w (Sum.inr (m + 1, j)) : ℂ) * f (Sum.inr (m, j))

private lemma ex38Fun_row_summable {k : ℕ} {w : ℕ → ℝ} (hw : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1)
    (f : L2Tree k) (j : Fin k) :
    Summable (fun m : ℕ ↦ ‖ex38Fun w f (Sum.inr (m, j))‖ ^ 2) := by
  rw [← summable_nat_add_iff 1]
  exact (lp2_ex38_row_summable f j).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun m ↦
    ex38VertexWeight_mul_norm_sq_le hw (Sum.inr (m + 1, j)) _

private lemma ex38Fun_tsum_le {k : ℕ} {w : ℕ → ℝ} (hw : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1)
    (f : L2Tree k) : ∑' v, ‖ex38Fun w f v‖ ^ 2 ≤ (((k + 1 : ℕ) : ℝ) * ‖f‖) ^ 2 := by
  rw [ex38_tsum_nonneg_eq (f := fun v ↦ ‖ex38Fun w f v‖ ^ 2)
    (fun _ ↦ sq_nonneg _) (ex38Fun_row_summable hw f)]
  simp only [ex38Fun, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add]
  have hrow_le : ∀ j : Fin k, ∑' m : ℕ, ‖ex38Fun w f (Sum.inr (m, j))‖ ^ 2 ≤
      ‖f (Sum.inl ())‖ ^ 2 + ∑' m : ℕ, ‖f (Sum.inr (m, j))‖ ^ 2 := fun j ↦ by
    rw [(ex38Fun_row_summable hw f j).tsum_eq_zero_add]
    exact add_le_add (ex38VertexWeight_mul_norm_sq_le hw (Sum.inr (0, j)) _)
      (Summable.tsum_le_tsum (fun m ↦ ex38VertexWeight_mul_norm_sq_le hw (Sum.inr (m + 1, j)) _)
        ((summable_nat_add_iff 1).mpr (ex38Fun_row_summable hw f j)) (lp2_ex38_row_summable f j))
  set S : ℝ := ∑ j : Fin k, ∑' m : ℕ, ‖f (Sum.inr (m, j))‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _
  have hsum_le : ∑ j : Fin k, ∑' m : ℕ, ‖ex38Fun w f (Sum.inr (m, j))‖ ^ 2 ≤
      (k : ℝ) * ‖f (Sum.inl ())‖ ^ 2 + S := (Finset.sum_le_sum fun j _ ↦ hrow_le j).trans_eq
      (by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
  have hnorm_sq : ‖f‖ ^ 2 = ‖f (Sum.inl ())‖ ^ 2 + S := lp2_ex38_norm_sq f
  have h1 : (k : ℝ) * ‖f (Sum.inl ())‖ ^ 2 + S ≤ ((k + 1 : ℕ) : ℝ) * ‖f‖ ^ 2 := by
    rw [hnorm_sq]; push_cast; nlinarith [sq_nonneg ‖f (Sum.inl ())‖]
  have h2 : ((k + 1 : ℕ) : ℝ) * ‖f‖ ^ 2 ≤ (((k + 1 : ℕ) : ℝ) * ‖f‖) ^ 2 := by
    rw [mul_pow, sq]; gcongr; exact_mod_cast Nat.le_self_pow (by omega : 2 ≠ 0) (k + 1)
  exact hsum_le.trans (h1.trans h2)

/-- The weighted shift $T$ on $\ell^2(\mathscr{T}_{k,0})$ of Example 3.8 (`arXiv:2109.10846v2`). -/
noncomputable def ex38Op (k : ℕ) (w : ℕ → ℝ) (hw : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1) :
    lp (fun _ : Ex38Vertex k ↦ ℂ) 2 →L[ℂ] lp (fun _ : Ex38Vertex k ↦ ℂ) 2 :=
  mkLp2Op (ex38Fun w) (fun f g v ↦ by rcases v with _ | ⟨_ | m, j⟩ <;> simp [ex38Fun, mul_add])
    (fun c f v ↦ by
      rcases v with _ | ⟨_ | m, j⟩ <;> simp only [ex38Fun, Pi.smul_apply, smul_eq_mul, mul_zero] <;>
        ring) (fun f ↦ memℓp2_of_summable_norm_sq
      (ex38_summable_of_nonneg (fun _ ↦ sq_nonneg _) (ex38Fun_row_summable hw f)))
    (fun f ↦ lp2_norm_le_of_tsum_sq_le _ (by positivity) (ex38Fun_tsum_le hw f))

@[simp] theorem ex38Op_apply_inl (k : ℕ) {w : ℕ → ℝ} (hw : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1)
    (f : lp (fun _ : Ex38Vertex k ↦ ℂ) 2) : ex38Op k w hw f (Sum.inl ()) = 0 := by
  simp [ex38Op, ex38Fun]

@[simp] theorem ex38Op_apply_inr_zero (k : ℕ) {w : ℕ → ℝ} (hw : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1)
    (f : lp (fun _ : Ex38Vertex k ↦ ℂ) 2) (j : Fin k) : ex38Op k w hw f (Sum.inr (0, j)) =
      (ex38VertexWeight w (Sum.inr (0, j)) : ℂ) * f (Sum.inl ()) := by
  simp [ex38Op, ex38Fun]

@[simp] theorem ex38Op_apply_inr_succ (k : ℕ) {w : ℕ → ℝ} (hw : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1)
    (f : lp (fun _ : Ex38Vertex k ↦ ℂ) 2) (m : ℕ) (j : Fin k) :
    ex38Op k w hw f (Sum.inr (m + 1, j)) =
      (ex38VertexWeight w (Sum.inr (m + 1, j)) : ℂ) * f (Sum.inr (m, j)) := by
  simp [ex38Op, ex38Fun]

private lemma lp_finset_sum_apply {ι α : Type*} (s : Finset ι)
    (f : ι → lp (fun _ : α ↦ ℂ) 2) (v : α) : (∑ j ∈ s, f j) v = ∑ j ∈ s, f j v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, lp_coe_add, ih, Finset.sum_insert ha]

private lemma ex38_sum_single_inr_zero_apply {k : ℕ} (a : Fin k → ℂ) (v : Ex38Vertex k) :
    (∑ j : Fin k, a j • lp.single (E := fun _ : Ex38Vertex k ↦ ℂ) 2 (Sum.inr (0, j)) (1 : ℂ)) v =
      match v with
      | Sum.inl () => 0
      | Sum.inr (0, j) => a j
      | Sum.inr (_ + 1, _) => 0 := by
  rw [lp_finset_sum_apply]; rcases v with _ | ⟨_ | m, j⟩
  · simp
  · simp only [lp_coe_smul, lp.single_apply, Pi.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single j] <;> simp_all [eq_comm]
  · simp

theorem ex38Op_single_inl (k : ℕ) {w : ℕ → ℝ} (hw : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1) :
    ex38Op k w hw (lp.single (E := fun _ : Ex38Vertex k ↦ ℂ) 2 (Sum.inl ()) 1) =
      ∑ j : Fin k, (ex38VertexWeight w (Sum.inr (0, j)) : ℂ) •
        lp.single (E := fun _ : Ex38Vertex k ↦ ℂ) 2 (Sum.inr (0, j)) 1 := by
  refine lp.ext (funext fun v ↦ ?_); rw [ex38_sum_single_inr_zero_apply]
  rcases v with u | ⟨_ | m, j⟩
  · cases u; simp
  · simp
  · simp

theorem ex38Op_single_inr (k : ℕ) {w : ℕ → ℝ} (hw : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1)
    (m : ℕ) (j : Fin k) : ex38Op k w hw (lp.single 2 (Sum.inr (m, j)) 1) =
      (ex38VertexWeight w (Sum.inr (m + 1, j)) : ℂ) • lp.single 2 (Sum.inr (m + 1, j)) 1 := by
  refine lp.ext (funext fun v ↦ ?_)
  change _ = (ex38VertexWeight w (Sum.inr (m + 1, j)) : ℂ) *
    (lp.single (E := fun _ : Ex38Vertex k ↦ ℂ) 2 (Sum.inr (m + 1, j)) 1) v
  rcases v with u | ⟨_ | m', j'⟩
  · cases u; simp
  · simp
  · by_cases h : m' = m ∧ j' = j
    · obtain ⟨rfl, rfl⟩ := h; simp
    · simp [h]

private noncomputable def ex38AdjFun {k : ℕ} (w : ℕ → ℝ) (g : Ex38Vertex k → ℂ) : Ex38Vertex k → ℂ
  | Sum.inl () => ∑ j : Fin k, (ex38VertexWeight w (Sum.inr (0, j)) : ℂ) * g (Sum.inr (0, j))
  | Sum.inr (m, j) => (ex38VertexWeight w (Sum.inr (m + 1, j)) : ℂ) * g (Sum.inr (m + 1, j))

private lemma ex38AdjFun_row_summable {k : ℕ} {w : ℕ → ℝ} (hw : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1)
    (g : L2Tree k) (j : Fin k) : Summable (fun m : ℕ ↦ ‖ex38AdjFun w g (Sum.inr (m, j))‖ ^ 2) :=
  ((summable_nat_add_iff 1).mpr (lp2_ex38_row_summable g j)).of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    fun m ↦ ex38VertexWeight_mul_norm_sq_le hw (Sum.inr (m + 1, j)) _

private lemma ex38AdjFun_tsum_le {k : ℕ} {w : ℕ → ℝ} (hw : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1)
    (g : L2Tree k) : ∑' v, ‖ex38AdjFun w g v‖ ^ 2 ≤ (((k + 1 : ℕ) : ℝ) * ‖g‖) ^ 2 := by
  rw [ex38_tsum_nonneg_eq (f := fun v ↦ ‖ex38AdjFun w g v‖ ^ 2)
    (fun _ ↦ sq_nonneg _) (ex38AdjFun_row_summable hw g)]
  have h0_le : ‖ex38AdjFun w g (Sum.inl ())‖ ^ 2 ≤ ((k : ℝ) * ‖g‖) ^ 2 := by
    have htri : ‖ex38AdjFun w g (Sum.inl ())‖ ≤ (k : ℝ) * ‖g‖ := by
      calc ‖∑ j : Fin k, (ex38VertexWeight w (Sum.inr (0, j)) : ℂ) * g (Sum.inr (0, j))‖
            ≤ ∑ j : Fin k, ‖(ex38VertexWeight w (Sum.inr (0, j)) : ℂ) * g (Sum.inr (0, j))‖ :=
              norm_sum_le _ _
        _ ≤ ∑ _ : Fin k, ‖g‖ := Finset.sum_le_sum fun j _ ↦ by
              rw [norm_mul, Complex.norm_real]
              obtain ⟨hlo, _⟩ := ex38VertexWeight_mem_Ioc hw (Sum.inr (0, j))
              rw [Real.norm_of_nonneg hlo.le]; have hg_le : ‖g (Sum.inr (0, j))‖ ≤ ‖g‖ := by
                simpa using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) g (Sum.inr (0, j))
              nlinarith [norm_nonneg g]
        _ = (k : ℝ) * ‖g‖ := by simp
    nlinarith [norm_nonneg (ex38AdjFun w g (Sum.inl ()))]
  set S : ℝ := ∑ j : Fin k, ∑' m : ℕ, ‖g (Sum.inr (m, j))‖ ^ 2
  have htail_le : ∑ j : Fin k, ∑' m : ℕ, ‖ex38AdjFun w g (Sum.inr (m, j))‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    have hnorm_sq : ‖g‖ ^ 2 = ‖g (Sum.inl ())‖ ^ 2 + S := lp2_ex38_norm_sq g
    have hsum_rows : ∑ j : Fin k, ∑' m : ℕ, ‖ex38AdjFun w g (Sum.inr (m, j))‖ ^ 2 ≤ S := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 : ∑' m : ℕ, ‖ex38AdjFun w g (Sum.inr (m, j))‖ ^ 2 ≤
          ∑' m : ℕ, ‖g (Sum.inr (m + 1, j))‖ ^ 2 :=
        Summable.tsum_le_tsum (fun m ↦ ex38VertexWeight_mul_norm_sq_le hw (Sum.inr (m + 1, j)) _)
          (ex38AdjFun_row_summable hw g j)
          ((summable_nat_add_iff 1).mpr (lp2_ex38_row_summable g j))
      have h2 : ∑' m : ℕ, ‖g (Sum.inr (m + 1, j))‖ ^ 2 ≤ ∑' m : ℕ, ‖g (Sum.inr (m, j))‖ ^ 2 := by
        rw [(lp2_ex38_row_summable g j).tsum_eq_zero_add]; linarith [sq_nonneg ‖g (Sum.inr (0, j))‖]
      exact h1.trans h2
    linarith [sq_nonneg ‖g (Sum.inl ())‖]
  have h1 : ((k : ℝ) * ‖g‖) ^ 2 + ‖g‖ ^ 2 ≤ (((k + 1 : ℕ) : ℝ) ^ 2) * ‖g‖ ^ 2 := by
    rw [mul_pow]; push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg ‖g‖)]
  rw [mul_pow]; linarith

private noncomputable def ex38AdjOp (k : ℕ) (w : ℕ → ℝ) (hw : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1) :
    L2Tree k →L[ℂ] L2Tree k :=
  mkLp2Op (ex38AdjFun w) (fun f g v ↦ by
      rcases v with _ | ⟨m, j⟩
      · simp only [ex38AdjFun, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      · simp only [ex38AdjFun, Pi.add_apply]; ring)
    (fun c f v ↦ by
      rcases v with _ | ⟨m, j⟩
      · simp only [ex38AdjFun, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · simp only [ex38AdjFun, Pi.smul_apply, smul_eq_mul]; ring)
    (fun g ↦ memℓp2_of_summable_norm_sq
      (ex38_summable_of_nonneg (fun _ ↦ sq_nonneg _) (ex38AdjFun_row_summable hw g)))
    (fun g ↦ lp2_norm_le_of_tsum_sq_le _ (by positivity) (ex38AdjFun_tsum_le hw g))

private lemma ex38Op_adjoint_eq (k : ℕ) {w : ℕ → ℝ} (hw : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1) :
    (ex38Op k w hw).adjoint = ex38AdjOp k w hw := by
  refine lp2_adjoint_eq_of_inner (ex38Op k w hw) (ex38AdjOp k w hw) fun f g ↦ ?_
  have hs1 := lp.summable_inner (𝕜 := ℂ) (ex38AdjOp k w hw f) g
  have hs2 := lp.summable_inner (𝕜 := ℂ) f (ex38Op k w hw g)
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ex38_tsum_complex hs1, ex38_tsum_complex hs2,
    ex38Op_apply_inl, inner_zero_right, zero_add]
  have hs_row : ∀ j : Fin k,
      Summable (fun m : ℕ ↦ ⟪f (Sum.inr (m, j)), ex38Op k w hw g (Sum.inr (m, j))⟫_ℂ) :=
    fun j ↦ hs2.comp_injective (i := fun m : ℕ ↦ (Sum.inr (m, j) : Ex38Vertex k))
      fun _ _ h ↦ by cases h; rfl
  simp_rw [fun j ↦ (hs_row j).tsum_eq_zero_add, Finset.sum_add_distrib]; congr 1
  · change ⟪ex38AdjFun w f (Sum.inl ()), g (Sum.inl ())⟫_ℂ = _
    simp only [ex38AdjFun, ex38Op_apply_inr_zero, RCLike.inner_apply, map_sum, map_mul,
      Complex.conj_ofReal, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  · refine Finset.sum_congr rfl fun j _ ↦ tsum_congr fun m ↦ ?_
    change ⟪ex38AdjFun w f (Sum.inr (m, j)), g (Sum.inr (m, j))⟫_ℂ = _
    simp only [ex38AdjFun, ex38Op_apply_inr_succ, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring

@[simp] theorem ex38Op_adjoint_apply_inl (k : ℕ) {w : ℕ → ℝ} (hw : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1)
    (g : lp (fun _ : Ex38Vertex k ↦ ℂ) 2) : (ex38Op k w hw).adjoint g (Sum.inl ()) =
      ∑ j : Fin k, (ex38VertexWeight w (Sum.inr (0, j)) : ℂ) * g (Sum.inr (0, j)) := by
  rw [ex38Op_adjoint_eq]; rfl

@[simp] theorem ex38Op_adjoint_apply_inr (k : ℕ) {w : ℕ → ℝ} (hw : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1)
    (g : lp (fun _ : Ex38Vertex k ↦ ℂ) 2) (m : ℕ) (j : Fin k) :
    (ex38Op k w hw).adjoint g (Sum.inr (m, j)) =
      (ex38VertexWeight w (Sum.inr (m + 1, j)) : ℂ) * g (Sum.inr (m + 1, j)) := by
  rw [ex38Op_adjoint_eq]; rfl

private lemma ex38RootNormSq_pos {k : ℕ} (hk : 0 < k) {w : ℕ → ℝ}
    (hw : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1) : 0 < ex38RootNormSq k w := by
  let j0 : Fin k := ⟨0, hk⟩
  exact lt_of_lt_of_le (sq_pos_of_pos (ex38VertexWeight_mem_Ioc hw (Sum.inr (0, j0))).1)
    (Finset.single_le_sum (f := fun j : Fin k ↦ ex38VertexWeight w (Sum.inr (0, j)) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ j0))

private noncomputable def ex38DiagSeq (k : ℕ) (w : ℕ → ℝ) : Ex38Vertex k → ℂ
  | Sum.inl () => (ex38RootNormSq k w : ℂ)
  | Sum.inr (m, j) => ((ex38VertexWeight w (Sum.inr (m + 1, j)) : ℂ) ^ 2)

private noncomputable def ex38InvDiagSeq (k : ℕ) (w : ℕ → ℝ) : Ex38Vertex k → ℂ
  | Sum.inl () => ((ex38RootNormSq k w)⁻¹ : ℂ)
  | Sum.inr (m, j) => (((ex38VertexWeight w (Sum.inr (m + 1, j))) ^ 2)⁻¹ : ℂ)

private lemma ex38_diag_props {k : ℕ} (hk : 0 < k) {w : ℕ → ℝ}
    (hw1 : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1) {c : ℝ} (hc : 0 < c) (hwc : ∀ n ≥ 1, c ≤ w n) :
    IsLeftInvertible (ex38Op k w hw1) ∧ cauchyDual (ex38Op k w hw1) = (ex38Op k w hw1).comp
        (mkDiagLp2Op (ex38InvDiagSeq k w) (max (ex38RootNormSq k w)⁻¹ (min 1 c ^ 2)⁻¹)
          (le_max_of_le_left (inv_nonneg.mpr (ex38RootNormSq_pos hk hw1).le)) fun v ↦ by
            rcases v with ⟨⟩ | ⟨m, j⟩
            · simp only [ex38InvDiagSeq, norm_inv, Complex.norm_real,
                Real.norm_of_nonneg (ex38RootNormSq_pos hk hw1).le]; exact le_max_left _ _
            · simp only [ex38InvDiagSeq, norm_inv, norm_pow, Complex.norm_real]
              obtain ⟨hlo, _⟩ := ex38VertexWeight_mem_Ioc hw1 (Sum.inr (m + 1, j))
              rw [Real.norm_of_nonneg hlo.le]
              have hmin_le : min 1 c ≤ ex38VertexWeight w (Sum.inr (m + 1, j)) := by
                simp only [ex38VertexWeight]; split_ifs
                · exact (min_le_right 1 c).trans (hwc (m + 2) (by omega))
                · exact min_le_left 1 c
              exact (inv_anti₀ (sq_pos_of_pos (lt_min zero_lt_one hc)) (by gcongr)).trans
                (le_max_right _ _)) := by
  refine isLeftInvertible_and_cauchyDual_of_diag (ex38Op k w hw1) (ex38DiagSeq k w)
    (ex38InvDiagSeq k w) _ _ _ (fun f v ↦ ?_) (fun v ↦ ?_)
  · rcases v with ⟨⟩ | ⟨m, j⟩
    · rw [ex38Op_adjoint_apply_inl]; simp only [ex38Op_apply_inr_zero, ex38RootNormSq,
        ex38DiagSeq, Complex.ofReal_sum, Complex.ofReal_pow, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    · simp only [ex38Op_adjoint_apply_inr, ex38Op_apply_inr_succ, ex38DiagSeq]; ring
  · rcases v with ⟨⟩ | ⟨m, j⟩
    · have hpos := Complex.ofReal_ne_zero.mpr (ex38RootNormSq_pos hk hw1).ne'
      simp only [ex38InvDiagSeq, ex38DiagSeq]; field_simp [hpos]
    · have hpos := Complex.ofReal_ne_zero.mpr
        (ex38VertexWeight_mem_Ioc hw1 (Sum.inr (m + 1, j))).1.ne'
      simp only [ex38InvDiagSeq, ex38DiagSeq]; field_simp [hpos]

/-- The weighted shift `ex38Op` on $\mathscr{T}_{k,0}$ is left-invertible whenever $k \ge 1$ and
$\inf_{n \ge 1} w_n > 0$. -/
theorem isLeftInvertible_ex38Op {k : ℕ} (hk : 0 < k) {w : ℕ → ℝ}
    (hw1 : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1) (hw2 : ∃ c > 0, ∀ n ≥ 1, c ≤ w n) :
    IsLeftInvertible (ex38Op k w hw1) := by
  obtain ⟨c, hc, hwc⟩ := hw2; exact (ex38_diag_props hk hw1 hc hwc).1

@[simp] theorem cauchyDual_ex38Op_apply_inl {k : ℕ} (hk : 0 < k) {w : ℕ → ℝ}
    (hw1 : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1) (hw2 : ∃ c > 0, ∀ n ≥ 1, c ≤ w n)
    (f : lp (fun _ : Ex38Vertex k ↦ ℂ) 2) : cauchyDual (ex38Op k w hw1) f (Sum.inl ()) = 0 := by
  obtain ⟨c, hc, hwc⟩ := hw2; rw [(ex38_diag_props hk hw1 hc hwc).2, comp_apply, ex38Op_apply_inl]

@[simp] theorem cauchyDual_ex38Op_apply_inr_zero {k : ℕ} (hk : 0 < k) {w : ℕ → ℝ}
    (hw1 : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1) (hw2 : ∃ c > 0, ∀ n ≥ 1, c ≤ w n)
    (f : lp (fun _ : Ex38Vertex k ↦ ℂ) 2) (j : Fin k) :
    cauchyDual (ex38Op k w hw1) f (Sum.inr (0, j)) =
      ((ex38VertexWeight w (Sum.inr (0, j)) / ex38RootNormSq k w : ℝ) : ℂ) * f (Sum.inl ()) := by
  obtain ⟨c, hc, hwc⟩ := hw2
  rw [(ex38_diag_props hk hw1 hc hwc).2, comp_apply, ex38Op_apply_inr_zero]
  simp only [mkDiagLp2Op_apply, ex38InvDiagSeq, Complex.ofReal_div]
  ring

@[simp] theorem cauchyDual_ex38Op_apply_inr_succ {k : ℕ} (hk : 0 < k) {w : ℕ → ℝ}
    (hw1 : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1) (hw2 : ∃ c > 0, ∀ n ≥ 1, c ≤ w n)
    (f : lp (fun _ : Ex38Vertex k ↦ ℂ) 2) (m : ℕ) (j : Fin k) :
    cauchyDual (ex38Op k w hw1) f (Sum.inr (m + 1, j)) =
      (((ex38VertexWeight w (Sum.inr (m + 1, j)))⁻¹ : ℝ) : ℂ) * f (Sum.inr (m, j)) := by
  obtain ⟨c, hc, hwc⟩ := hw2
  rw [(ex38_diag_props hk hw1 hc hwc).2, comp_apply, ex38Op_apply_inr_succ]
  simp only [mkDiagLp2Op_apply, ex38InvDiagSeq, Complex.ofReal_inv]
  have hpos := Complex.ofReal_ne_zero.mpr (ex38VertexWeight_mem_Ioc hw1 (Sum.inr (m + 1, j))).1.ne'
  field_simp [hpos]

/-- Explicit action of the Cauchy dual $T'$ on $e_{(0,0)}$ (`arXiv:2109.10846v2`, Example 3.8). -/
theorem cauchyDual_ex38Op_single_inl {k : ℕ} (hk : 0 < k) {w : ℕ → ℝ}
    (hw1 : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1) (hw2 : ∃ c > 0, ∀ n ≥ 1, c ≤ w n) :
    cauchyDual (ex38Op k w hw1) (lp.single 2 (Sum.inl ()) 1) = ∑ j : Fin k,
        ((ex38VertexWeight w (Sum.inr (0, j)) / ex38RootNormSq k w : ℝ) : ℂ) •
          lp.single 2 (Sum.inr (0, j)) 1 := by
  refine lp.ext (funext fun v ↦ ?_); rw [ex38_sum_single_inr_zero_apply]
  rcases v with ⟨⟩ | ⟨_ | m, j⟩
  · simp [cauchyDual_ex38Op_apply_inl hk hw1 hw2]
  · simp [cauchyDual_ex38Op_apply_inr_zero hk hw1 hw2]
  · simp [cauchyDual_ex38Op_apply_inr_succ hk hw1 hw2]

/-- Explicit action of the Cauchy dual $T'$ on $e_{(m+1, j+1)}$
(`arXiv:2109.10846v2`, Example 3.8). -/
theorem cauchyDual_ex38Op_single_inr {k : ℕ} (hk : 0 < k) {w : ℕ → ℝ}
    (hw1 : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1) (hw2 : ∃ c > 0, ∀ n ≥ 1, c ≤ w n) (m : ℕ) (j : Fin k) :
    cauchyDual (ex38Op k w hw1) (lp.single 2 (Sum.inr (m, j)) 1) =
      (((ex38VertexWeight w (Sum.inr (m + 1, j)))⁻¹ : ℝ) : ℂ) •
        lp.single 2 (Sum.inr (m + 1, j)) 1 := by
  refine lp.ext (funext fun v ↦ ?_); rcases v with ⟨⟩ | ⟨_ | m', j'⟩
  · simp [cauchyDual_ex38Op_apply_inl hk hw1 hw2]
  · simp [cauchyDual_ex38Op_apply_inr_zero hk hw1 hw2]
  · rw [cauchyDual_ex38Op_apply_inr_succ hk hw1 hw2]
    by_cases h : m' = m ∧ j' = j
    · obtain ⟨rfl, rfl⟩ := h; simp
    · simp [h]

private lemma cauchyDual_ex38Op_pow_apply_inl_of_pos {k : ℕ} (hk : 0 < k) {w : ℕ → ℝ}
    (hw1 : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1) (hw2 : ∃ c > 0, ∀ n ≥ 1, c ≤ w n)
    (f : L2Tree k) {N : ℕ} (hN : 1 ≤ N) :
    ((cauchyDual (ex38Op k w hw1) ^ N) f) (Sum.inl ()) = 0 := by
  rcases N with _ | N
  · omega
  · rw [pow_succ', mul_apply_eq_comp, cauchyDual_ex38Op_apply_inl hk hw1 hw2]

private lemma cauchyDual_ex38Op_pow_apply_inr_of_gt {k : ℕ} (hk : 0 < k) {w : ℕ → ℝ}
    (hw1 : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1) (hw2 : ∃ c > 0, ∀ n ≥ 1, c ≤ w n)
    (f : L2Tree k) (m : ℕ) (j : Fin k) {N : ℕ} (hN : m + 2 ≤ N) :
    ((cauchyDual (ex38Op k w hw1) ^ N) f) (Sum.inr (m, j)) = 0 := by
  induction m generalizing N with
  | zero =>
    rcases N with _ | N
    · omega
    · rw [pow_succ', mul_apply_eq_comp, cauchyDual_ex38Op_apply_inr_zero hk hw1 hw2,
        cauchyDual_ex38Op_pow_apply_inl_of_pos hk hw1 hw2 f (by omega), mul_zero]
  | succ m ih =>
    rcases N with _ | N
    · omega
    · rw [pow_succ', mul_apply_eq_comp, cauchyDual_ex38Op_apply_inr_succ hk hw1 hw2,
        ih (by omega), mul_zero]

/-- The Cauchy dual $T'$ of `ex38Op` is an analytic operator. -/
theorem isAnalyticOperator_cauchyDual_ex38Op {k : ℕ} (hk : 0 < k) {w : ℕ → ℝ}
    (hw1 : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1) (hw2 : ∃ c > 0, ∀ n ≥ 1, c ≤ w n) :
    IsAnalyticOperator (cauchyDual (ex38Op k w hw1)) := by
  rw [isAnalyticOperator_iff]; intro y hy; rw [lp.ext_iff]; ext v; rcases v with _ | ⟨m, j⟩
  · obtain ⟨f, hf⟩ := hy 1
    have h0 := congrArg (fun g : L2Tree k ↦ g (Sum.inl ())) hf
    rw [cauchyDual_ex38Op_pow_apply_inl_of_pos hk hw1 hw2 f le_rfl] at h0; exact h0.symm
  · obtain ⟨f, hf⟩ := hy (m + 2)
    have hv := congrArg (fun g : L2Tree k ↦ g (Sum.inr (m, j))) hf
    rw [cauchyDual_ex38Op_pow_apply_inr_of_gt hk hw1 hw2 f m j le_rfl] at hv; exact hv.symm

private lemma ex38Op_pow_apply_inl_of_pos {k : ℕ} {w : ℕ → ℝ}
    (hw1 : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1) (f : L2Tree k) {N : ℕ} (hN : 1 ≤ N) :
    ((ex38Op k w hw1 ^ N) f) (Sum.inl ()) = 0 := by
  rcases N with _ | N
  · omega
  · rw [pow_succ', mul_apply_eq_comp, ex38Op_apply_inl]

private lemma ex38Op_pow_apply_inr_of_gt {k : ℕ} {w : ℕ → ℝ}
    (hw1 : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1) (f : L2Tree k) (m : ℕ) (j : Fin k)
    {N : ℕ} (hN : m + 2 ≤ N) :
    ((ex38Op k w hw1 ^ N) f) (Sum.inr (m, j)) = 0 := by
  induction m generalizing N with
  | zero =>
    rcases N with _ | N
    · omega
    · rw [pow_succ', mul_apply_eq_comp, ex38Op_apply_inr_zero,
        ex38Op_pow_apply_inl_of_pos hw1 f (by omega), mul_zero]
  | succ m ih =>
    rcases N with _ | N
    · omega
    · rw [pow_succ', mul_apply_eq_comp, ex38Op_apply_inr_succ, ih (by omega), mul_zero]

/-- The weighted shift `ex38Op` on $\mathscr{T}_{k,0}$ is an analytic operator. -/
theorem isAnalyticOperator_ex38Op {k : ℕ} {w : ℕ → ℝ} (hw1 : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1) :
    IsAnalyticOperator (ex38Op k w hw1) := by
  rw [isAnalyticOperator_iff]; intro y hy; rw [lp.ext_iff]; ext v; rcases v with _ | ⟨m, j⟩
  · obtain ⟨f, hf⟩ := hy 1
    have h0 := congrArg (fun g : L2Tree k ↦ g (Sum.inl ())) hf
    rw [ex38Op_pow_apply_inl_of_pos hw1 f le_rfl] at h0; exact h0.symm
  · obtain ⟨f, hf⟩ := hy (m + 2)
    have hv := congrArg (fun g : L2Tree k ↦ g (Sum.inr (m, j))) hf
    rw [ex38Op_pow_apply_inr_of_gt hw1 f m j le_rfl] at hv; exact hv.symm

/-- The weighted shift `ex38Op` on $\mathscr{T}_{k,0}$ has the wandering subspace property. -/
theorem hasWanderingSubspaceProperty_ex38Op {k : ℕ} (hk : 0 < k) {w : ℕ → ℝ}
    (hw1 : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1) (hw2 : ∃ c > 0, ∀ n ≥ 1, c ≤ w n) :
    HasWanderingSubspaceProperty (ex38Op k w hw1) :=
  (isLeftInvertible_ex38Op hk hw1 hw2).hasWanderingSubspaceProperty_of_isAnalyticOperator_cauchyDual
    (isAnalyticOperator_cauchyDual_ex38Op hk hw1 hw2)

/-- Characterization of $\ker T^*$ for `ex38Op` (`arXiv:2109.10846v2`, Example 3.8):
$g \in \ker T^*$ iff $g$ is orthogonal to $T e_{(0,0)}$ on level $1$ and vanishes at all vertices
of depth $\ge 2$. -/
theorem ker_adjoint_ex38Op_iff (k : ℕ) {w : ℕ → ℝ} (hw1 : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1)
    (g : lp (fun _ : Ex38Vertex k ↦ ℂ) 2) :
    g ∈ LinearMap.ker (ex38Op k w hw1).adjoint.toLinearMap ↔
      (∑ j : Fin k, (ex38VertexWeight w (Sum.inr (0, j)) : ℂ) * g (Sum.inr (0, j)) = 0) ∧
      ∀ (m : ℕ) (j : Fin k), g (Sum.inr (m + 1, j)) = 0 := by
  rw [LinearMap.mem_ker, coe_coe, lp.ext_iff]; constructor
  · intro hg; refine ⟨?_, fun m j ↦ ?_⟩
    · simpa [ex38Op_adjoint_apply_inl] using congrFun hg (Sum.inl ())
    · have hmj := congrFun hg (Sum.inr (m, j))
      rw [ex38Op_adjoint_apply_inr, lp.coeFn_zero, Pi.zero_apply] at hmj
      exact (mul_eq_zero.mp hmj).resolve_left
        (Complex.ofReal_ne_zero.mpr (ex38VertexWeight_mem_Ioc hw1 (Sum.inr (m + 1, j))).1.ne')
  · rintro ⟨h0, htail⟩; ext v; rcases v with _ | ⟨m, j⟩
    · rw [ex38Op_adjoint_apply_inl]; exact h0
    · simp [ex38Op_adjoint_apply_inr, htail m j]

private lemma cauchyDual_ex38Op_pow_inr_formula {k : ℕ} (hk : 0 < k) {w : ℕ → ℝ}
    (hw1 : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1) (hw2 : ∃ c > 0, ∀ n ≥ 1, c ≤ w n)
    (f : L2Tree k) (N : ℕ) (j : Fin k) :
    ((cauchyDual (ex38Op k w hw1) ^ (N + 1)) f) (Sum.inr (N, j)) =
      ((ex38VertexWeight w (Sum.inr (0, j)) / ex38RootNormSq k w : ℝ) : ℂ) *
        ((∏ i ∈ Finset.Icc 1 N, (ex38VertexWeight w (Sum.inr (i, j)))⁻¹ : ℝ) : ℂ) *
        f (Sum.inl ()) := by
  induction N with
  | zero => simp [cauchyDual_ex38Op_apply_inr_zero hk hw1 hw2]
  | succ N ih =>
    rw [pow_succ', mul_apply_eq_comp, cauchyDual_ex38Op_apply_inr_succ hk hw1 hw2, ih,
      Icc_insert_succ (by omega : 1 ≤ N + 1), Finset.prod_insert (by simp)]; push_cast; ring

private lemma cauchyDual_ex38Op_pow_inr_shift {k : ℕ} (hk : 0 < k) {w : ℕ → ℝ}
    (hw1 : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1) (hw2 : ∃ c > 0, ∀ n ≥ 1, c ≤ w n)
    (f : L2Tree k) (m N : ℕ) (j : Fin k) :
    ((cauchyDual (ex38Op k w hw1) ^ N) f) (Sum.inr (m + N, j)) =
      ((∏ i ∈ Finset.Icc 1 N, (ex38VertexWeight w (Sum.inr (m + i, j)))⁻¹ : ℝ) : ℂ) *
        f (Sum.inr (m, j)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show m + (N + 1) = (m + N) + 1 by omega, pow_succ', mul_apply_eq_comp,
      cauchyDual_ex38Op_apply_inr_succ hk hw1 hw2, ih,
      Icc_insert_succ (by omega : 1 ≤ N + 1), Finset.prod_insert (by simp)]; push_cast; ring_nf

private lemma ex38_prod_shift_one (w : ℕ → ℝ) (n : ℕ) :
    ∏ i ∈ Finset.Icc 1 n, w (i + 1) = ∏ i ∈ Finset.Icc 2 (n + 1), w i :=
  Finset.prod_bij (fun i _ ↦ i + 1) (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun b hb ↦ ⟨b - 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hb).1; omega,
      by have := (Finset.mem_Icc.mp hb).2; omega⟩,
      by have := (Finset.mem_Icc.mp hb).1; omega⟩) (fun _ _ ↦ rfl)

private lemma ex38_prod_inv_le_of_branch {k : ℕ} {w : ℕ → ℝ} (hw1 : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1)
    (N : ℕ) (j : Fin k) : ∏ i ∈ Finset.Icc 1 N, (ex38VertexWeight w (Sum.inr (i, j)))⁻¹ ≤
      (∏ i ∈ Finset.Icc 1 (N + 1), w i)⁻¹ := by
  by_cases hj : j.1 = 0
  · have hle : ∏ i ∈ Finset.Icc 1 (N + 1), w i ≤ ∏ i ∈ Finset.Icc 1 N, w (i + 1) := by
      rw [ex38_prod_shift_one, Icc_insert_left (by omega), Finset.prod_insert (by simp)]
      have h1 := hw1 1 le_rfl; have hp := (ex38_prod_pos hw1 2 (N + 1) (by omega)).le; nlinarith
    conv_lhs =>
      rw [Finset.prod_congr rfl fun i _ ↦ show (ex38VertexWeight w (Sum.inr (i, j)))⁻¹ =
        (w (i + 1))⁻¹ by simp [ex38VertexWeight, hj], Finset.prod_inv_distrib]
    exact inv_anti₀ (ex38_prod_pos hw1 1 (N + 1) le_rfl) hle
  · rw [Finset.prod_congr rfl fun i _ ↦ show (ex38VertexWeight w (Sum.inr (i, j)))⁻¹ = 1 by
      simp [ex38VertexWeight, hj], Finset.prod_const_one]
    exact (one_le_inv₀ (ex38_prod_pos hw1 1 (N + 1) le_rfl)).mpr
      (ex38_prod_le_one hw1 1 (N + 1) le_rfl)

/-- Local spectral radius bound on $\ker T^*$ in Example 3.8 (`arXiv:2109.10846v2`):
$r_{T'}(x) \le \limsup_{n \to \infty} (\lambda_1 \cdots \lambda_n)^{-1/n}$ for every
$x \in \ker T^*$. -/
theorem localSpectralRadius_cauchyDual_ex38Op_le {k : ℕ} (hk : 0 < k) {w : ℕ → ℝ}
    (hw1 : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1) (hw2 : ∃ c > 0, ∀ n ≥ 1, c ≤ w n)
    {x : lp (fun _ : Ex38Vertex k ↦ ℂ) 2}
    (hx : x ∈ LinearMap.ker (ex38Op k w hw1).adjoint.toLinearMap) :
    localSpectralRadius (cauchyDual (ex38Op k w hw1)) x ≤ Filter.limsup (fun n : ℕ ↦
        ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n, w j)⁻¹ ^ (1 / (n : ℝ)))) atTop := by
  obtain ⟨c, hc, hwc⟩ := hw2; have htail := (ker_adjoint_ex38Op_iff k hw1 x).mp hx |>.2
  set S0 : ℝ := ex38RootNormSq k w; have hS0_pos : 0 < S0 := ex38RootNormSq_pos hk hw1
  set Cx : ℝ := (k : ℝ) * (‖x (Sum.inl ())‖ / S0) ^ 2 +
    ∑ j : Fin k, (‖x (Sum.inr (0, j))‖ / c) ^ 2
  have hCx_pos : 0 < Cx + 1 := by
    have : 0 ≤ Cx := add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _); linarith
  have hnorm_bound : ∀ N : ℕ, 1 ≤ N → ‖((cauchyDual (ex38Op k w hw1)) ^ N) x‖ ≤
        (Cx + 1) ^ ((1 : ℝ) / 2) * (∏ j ∈ Finset.Icc 1 N, w j)⁻¹ := by
    intro N hN; rcases N with _ | M
    · omega
    · set y := ((cauchyDual (ex38Op k w hw1)) ^ (M + 1)) x
      set P : ℝ := (∏ j ∈ Finset.Icc 1 (M + 1), w j)⁻¹; have hP_pos : 0 < P :=
        lt_of_lt_of_le zero_lt_one ((one_le_inv₀ (ex38_prod_pos hw1 1 (M + 1) le_rfl)).mpr
          (ex38_prod_le_one hw1 1 (M + 1) le_rfl))
      have hrow : ∀ j : Fin k, ∑' m : ℕ, ‖y (Sum.inr (m, j))‖ ^ 2 =
          ‖y (Sum.inr (M, j))‖ ^ 2 + ‖y (Sum.inr (M + 1, j))‖ ^ 2 := fun j ↦ by
        rw [tsum_eq_sum (s := Finset.range (M + 2))]
        · rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have hzero : ∑ m ∈ Finset.range M, ‖y (Sum.inr (m, j))‖ ^ 2 = 0 :=
            Finset.sum_eq_zero fun m hm ↦ by
              have hm_lt : m < M := Finset.mem_range.mp hm
              have hm0 := cauchyDual_ex38Op_pow_apply_inr_of_gt hk hw1 ⟨c, hc, hwc⟩ x
                (N := M + 1) m j (by omega)
              simp [y, hm0]
          rw [hzero, zero_add]
        · intro m hm; rw [Finset.mem_range, not_lt] at hm
          rcases Nat.exists_eq_add_of_le hm with ⟨d, rfl⟩
          have hpow_d : ((cauchyDual (ex38Op k w hw1)) ^ (M + 1)) x
              (Sum.inr ((d + 1) + (M + 1), j)) = 0 := by
            rw [cauchyDual_ex38Op_pow_inr_shift hk hw1 ⟨c, hc, hwc⟩ x (d + 1) (M + 1) j,
              htail d j, mul_zero]
          have : M + 2 + d = (d + 1) + (M + 1) := by omega
          simp [y, this, hpow_d]
      have hM_le : ∀ j : Fin k, ‖y (Sum.inr (M, j))‖ ^ 2 ≤ (‖x (Sum.inl ())‖ / S0) ^ 2 * P ^ 2 := by
        intro j; have hact := cauchyDual_ex38Op_pow_inr_formula hk hw1 ⟨c, hc, hwc⟩ x M j
        have hwt := ex38VertexWeight_mem_Ioc hw1 (Sum.inr (0, j))
        have hprod := ex38_prod_inv_le_of_branch hw1 M j
        have hprod_nn : 0 ≤ ∏ i ∈ Finset.Icc 1 M, (ex38VertexWeight w (Sum.inr (i, j)))⁻¹ :=
          Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr
            (ex38VertexWeight_mem_Ioc hw1 (Sum.inr (i, j))).1.le
        have hnorm_y : ‖y (Sum.inr (M, j))‖ ≤ (‖x (Sum.inl ())‖ / S0) * P := by
          change ‖((cauchyDual (ex38Op k w hw1) ^ (M + 1)) x) (Sum.inr (M, j))‖ ≤ _
          rw [hact, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg hwt.1.le hS0_pos.le), Real.norm_of_nonneg hprod_nn]
          have hdiv_le : ex38VertexWeight w (Sum.inr (0, j)) / S0 ≤ 1 / S0 :=
            div_le_div_of_nonneg_right hwt.2 hS0_pos.le
          calc ex38VertexWeight w (Sum.inr (0, j)) / S0 *
                (∏ i ∈ Finset.Icc 1 M, (ex38VertexWeight w (Sum.inr (i, j)))⁻¹) * ‖x (Sum.inl ())‖
              ≤ (1 / S0) * P * ‖x (Sum.inl ())‖ := by gcongr
            _ = (‖x (Sum.inl ())‖ / S0) * P := by ring
        nlinarith [norm_nonneg (y (Sum.inr (M, j))),
          div_nonneg (norm_nonneg (x (Sum.inl ()))) hS0_pos.le]
      have hM1_le : ∀ j : Fin k,
          ‖y (Sum.inr (M + 1, j))‖ ^ 2 ≤ (‖x (Sum.inr (0, j))‖ / c) ^ 2 * P ^ 2 := by
        intro j; have hact := cauchyDual_ex38Op_pow_inr_shift hk hw1 ⟨c, hc, hwc⟩ x 0 (M + 1) j
        simp only [zero_add] at hact; have hprod := ex38_prod_inv_le_of_branch hw1 (M + 1) j
        have hprod_nn : 0 ≤ ∏ i ∈ Finset.Icc 1 (M + 1), (ex38VertexWeight w (Sum.inr (i, j)))⁻¹ :=
          Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr
            (ex38VertexWeight_mem_Ioc hw1 (Sum.inr (i, j))).1.le
        have hP2_le : (∏ i ∈ Finset.Icc 1 (M + 2), w i)⁻¹ ≤ P / c := by
          rw [Icc_insert_succ (by omega : 1 ≤ M + 1 + 1), Finset.prod_insert (by simp), mul_inv,
            div_eq_mul_inv, mul_comm, show M + 1 + 1 = M + 2 by omega]
          exact mul_le_mul_of_nonneg_left
            ((inv_le_inv₀ (hw1 (M + 2) (by omega)).1 hc).mpr (hwc (M + 2) (by omega))) hP_pos.le
        have hnorm_y : ‖y (Sum.inr (M + 1, j))‖ ≤ (‖x (Sum.inr (0, j))‖ / c) * P := by
          change ‖((cauchyDual (ex38Op k w hw1) ^ (M + 1)) x) (Sum.inr (M + 1, j))‖ ≤ _
          rw [hact, norm_mul, Complex.norm_real, Real.norm_of_nonneg hprod_nn]
          calc (∏ i ∈ Finset.Icc 1 (M + 1), (ex38VertexWeight w (Sum.inr (i, j)))⁻¹) *
                ‖x (Sum.inr (0, j))‖ ≤ (P / c) * ‖x (Sum.inr (0, j))‖ := by
                  gcongr; exact hprod.trans hP2_le
            _ = (‖x (Sum.inr (0, j))‖ / c) * P := by ring
        nlinarith [norm_nonneg (y (Sum.inr (M + 1, j))),
          div_nonneg (norm_nonneg (x (Sum.inr (0, j)))) hc.le]
      have hsq : ‖y‖ ^ 2 ≤ ((Cx + 1) ^ ((1 : ℝ) / 2) * P) ^ 2 := by
        rw [lp2_ex38_norm_sq y,
          cauchyDual_ex38Op_pow_apply_inl_of_pos hk hw1 ⟨c, hc, hwc⟩ x (by omega),
          norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add]
        simp_rw [hrow, Finset.sum_add_distrib]; have hs1 : ∑ j : Fin k, ‖y (Sum.inr (M, j))‖ ^ 2 ≤
            ((k : ℝ) * (‖x (Sum.inl ())‖ / S0) ^ 2) * P ^ 2 :=
          (Finset.sum_le_sum fun j _ ↦ hM_le j).trans_eq (by simp; ring)
        have hs2 : ∑ j : Fin k, ‖y (Sum.inr (M + 1, j))‖ ^ 2 ≤
            (∑ j : Fin k, (‖x (Sum.inr (0, j))‖ / c) ^ 2) * P ^ 2 :=
          (Finset.sum_le_sum fun j _ ↦ hM1_le j).trans_eq (by rw [← Finset.sum_mul])
        rw [mul_pow, ← Real.rpow_natCast ((Cx + 1) ^ ((1 : ℝ) / 2)) 2,
          ← Real.rpow_mul hCx_pos.le]; norm_num; nlinarith [sq_nonneg P]
      have hrhs_nn : 0 ≤ (Cx + 1) ^ ((1 : ℝ) / 2) * P :=
        mul_nonneg (Real.rpow_nonneg hCx_pos.le _) hP_pos.le
      nlinarith [norm_nonneg y]
  rw [localSpectralRadius_def]; refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set L := Filter.limsup (fun n : ℕ ↦
    ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n, w j)⁻¹ ^ (1 / (n : ℝ)))) atTop
  have hL_le : L ≤ ENNReal.ofReal (max 1 c⁻¹) := by
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    refine ENNReal.ofReal_le_ofReal ?_
    have hinv_le : (∏ j ∈ Finset.Icc 1 n, w j)⁻¹ ≤ (c⁻¹) ^ n := by
      rw [inv_pow]; exact inv_anti₀ (pow_pos hc n) (ex38_pow_le_prod hc hwc n)
    calc ((∏ j ∈ Finset.Icc 1 n, w j)⁻¹) ^ (1 / (n : ℝ)) ≤ ((c⁻¹) ^ n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (inv_nonneg.mpr (ex38_prod_pos hw1 1 n le_rfl).le) hinv_le
            (by positivity)
      _ = c⁻¹ := real_pow_rpow_one_div (inv_nonneg.mpr hc.le) (by omega)
      _ ≤ max 1 c⁻¹ := le_max_right _ _
  let M : ℝ := max 1 c⁻¹; have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ' : ℝ := min 1 ((ε : ℝ) / M)
  have hδ'_pos : 0 < δ' := lt_min zero_lt_one (div_pos (NNReal.coe_pos.mpr hε) hM_pos)
  have hbase_pos : 0 < (Cx + 1) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hCx_pos _
  have h1_tend : Tendsto (fun n : ℕ ↦ (Cx + 1) ^ (1 / (2 * (n : ℝ)))) atTop (𝓝 1) :=
    (tendsto_const_rpow_one_div_nat hbase_pos).congr fun n ↦ by
      rw [← Real.rpow_mul hCx_pos.le]; congr 1; ring
  have hev1' : ∀ᶠ n : ℕ in atTop, (Cx + 1) ^ (1 / (2 * (n : ℝ))) ≤ 1 + δ' :=
    h1_tend.eventually (ge_mem_nhds (by linarith : (1 : ℝ) < 1 + δ'))
  have hlimsup_le' : Filter.limsup
      (fun n : ℕ ↦ (‖((cauchyDual (ex38Op k w hw1)) ^ n) x‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop ≤
      ENNReal.ofReal (1 + δ') * L := by
    have hmul_lim : Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (1 + δ') *
        ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n, w j)⁻¹ ^ (1 / (n : ℝ)))) atTop ≤
        ENNReal.ofReal (1 + δ') * L := by
      have hL_lt_top : L < ⊤ := lt_of_le_of_lt hL_le ENNReal.ofReal_lt_top
      refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
      let c0 : ℝ≥0∞ := ENNReal.ofReal (1 + δ')
      have hlt : L < L + ENNReal.ofReal ((η : ℝ) / (1 + δ')) := ENNReal.lt_add_right hL_lt_top.ne
          (ENNReal.ofReal_pos.mpr (div_pos (NNReal.coe_pos.mpr hη) (by linarith))).ne'
      have hev := Filter.eventually_lt_of_limsup_lt hlt (by isBoundedDefault)
      calc Filter.limsup (fun n : ℕ ↦ c0 *
            ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n, w j)⁻¹ ^ (1 / (n : ℝ)))) atTop
          ≤ c0 * (L + ENNReal.ofReal ((η : ℝ) / (1 + δ'))) :=
            Filter.limsup_le_of_le (by isBoundedDefault) (hev.mono fun n hn ↦ by gcongr)
        _ = c0 * L + η := by
            rw [mul_add]; congr 1
            rw [← ENNReal.ofReal_mul (by linarith), mul_div_cancel₀ _ (by linarith),
              ENNReal.ofReal_coe_nnreal]
    refine (Filter.limsup_le_limsup ?_).trans hmul_lim
    filter_upwards [hev1', eventually_ge_atTop (1 : ℕ)] with n hn1 hn
    have hP_nn : 0 ≤ (∏ j ∈ Finset.Icc 1 n, w j)⁻¹ :=
      inv_nonneg.mpr (ex38_prod_pos hw1 1 n le_rfl).le
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine nnnorm_rpow_one_div_le_ofReal _ n ?_
    calc ‖((cauchyDual (ex38Op k w hw1)) ^ n) x‖ ^ (1 / (n : ℝ))
          ≤ ((Cx + 1) ^ ((1 : ℝ) / 2) * (∏ j ∈ Finset.Icc 1 n, w j)⁻¹) ^ (1 / (n : ℝ)) :=
            Real.rpow_le_rpow (norm_nonneg _) (hnorm_bound n hn) (by positivity)
      _ = (Cx + 1) ^ (1 / (2 * (n : ℝ))) * ((∏ j ∈ Finset.Icc 1 n, w j)⁻¹) ^ (1 / (n : ℝ)) := by
            rw [Real.mul_rpow (by positivity) hP_nn, ← Real.rpow_mul hCx_pos.le]; congr 2; ring
      _ ≤ (1 + δ') * ((∏ j ∈ Finset.Icc 1 n, w j)⁻¹) ^ (1 / (n : ℝ)) := by gcongr
  have hδ'_mul : ENNReal.ofReal δ' * L ≤ ε := by
    calc ENNReal.ofReal δ' * L ≤ ENNReal.ofReal ((ε : ℝ) / M) * ENNReal.ofReal M := by
          gcongr; exact min_le_right _ _
      _ = ε := by
          rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hM_pos.ne',
            ENNReal.ofReal_coe_nnreal]
  calc Filter.limsup
        (fun n : ℕ ↦ (‖((cauchyDual (ex38Op k w hw1)) ^ n) x‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop
      ≤ ENNReal.ofReal (1 + δ') * L := hlimsup_le'
    _ = L + ENNReal.ofReal δ' * L := by
          rw [ENNReal.ofReal_add zero_le_one hδ'_pos.le, ENNReal.ofReal_one]; ring
    _ ≤ L + ε := add_le_add_right hδ'_mul L

/-- Lower bound on the spectral radius of $T'$ in Example 3.8 (`arXiv:2109.10846v2`):
$\liminf_{n \to \infty} \big(\sup_{m \in \mathbb{N}}
(\lambda_{m+1} \cdots \lambda_{m+n})^{-1}\big)^{1/n} \le r(T')$. -/
theorem liminf_sup_inv_prod_le_spectralRadius_cauchyDual_ex38Op {k : ℕ} (hk : 0 < k) {w : ℕ → ℝ}
    (hw1 : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1) (hw2 : ∃ c > 0, ∀ n ≥ 1, c ≤ w n) :
    Filter.liminf (fun n : ℕ ↦
      (⨆ m : ℕ, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n, w (m + j))⁻¹)) ^ (1 / (n : ℝ))) atTop ≤
      spectralRadius ℂ (cauchyDual (ex38Op k w hw1)) := by
  let j0 : Fin k := ⟨0, hk⟩; have hbranch : ∀ (m' n : ℕ), 1 ≤ n →
      (∏ j ∈ Finset.Icc 1 n, w ((m' + 1) + j))⁻¹ ≤ ‖(cauchyDual (ex38Op k w hw1)) ^ n‖ := by
    intro m' n hn
    let e0 : L2Tree k := lp.single 2 (Sum.inr (m', j0)) 1
    have hact := cauchyDual_ex38Op_pow_inr_shift hk hw1 hw2 e0 m' n j0
    have hprod_eq : ∏ i ∈ Finset.Icc 1 n, (ex38VertexWeight w (Sum.inr (m' + i, j0)))⁻¹ =
        (∏ i ∈ Finset.Icc 1 n, w ((m' + 1) + i))⁻¹ := by
      rw [Finset.prod_congr rfl fun i _ ↦ show (ex38VertexWeight w (Sum.inr (m' + i, j0)))⁻¹ =
        (w ((m' + 1) + i))⁻¹ by simp [ex38VertexWeight, j0, Nat.add_assoc, Nat.add_comm 1 i],
        ← Finset.prod_inv_distrib]
    rw [hprod_eq] at hact; have hp_nn : 0 ≤ (∏ j ∈ Finset.Icc 1 n, w ((m' + 1) + j))⁻¹ :=
      inv_nonneg.mpr (Finset.prod_nonneg fun j hj ↦
        (hw1 _ (by have := (Finset.mem_Icc.mp hj).1; omega)).1.le)
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    calc (∏ j ∈ Finset.Icc 1 n, w ((m' + 1) + j))⁻¹
          = ‖((cauchyDual (ex38Op k w hw1)) ^ n) e0 (Sum.inr (m' + n, j0))‖ := by
              rw [hact]; simp only [e0, lp.single_apply, Pi.single_apply, ↓reduceIte, mul_one,
                Complex.norm_real, Real.norm_of_nonneg hp_nn]
      _ ≤ ‖((cauchyDual (ex38Op k w hw1)) ^ n) e0‖ := by
            simpa using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
              (((cauchyDual (ex38Op k w hw1)) ^ n) e0) (Sum.inr (m' + n, j0))
      _ ≤ ‖(cauchyDual (ex38Op k w hw1)) ^ n‖ * ‖e0‖ :=
            ((cauchyDual (ex38Op k w hw1)) ^ n).le_opNorm _
      _ = ‖(cauchyDual (ex38Op k w hw1)) ^ n‖ := by rw [he0_norm, mul_one]
  have hw1_pos := (hw1 1 le_rfl).1; have hsup_le : ∀ n : ℕ, 1 ≤ n →
      (⨆ m : ℕ, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n, w (m + j))⁻¹)) ≤
        ENNReal.ofReal ((w 1)⁻¹) * (‖(cauchyDual (ex38Op k w hw1)) ^ n‖₊ : ℝ≥0∞) := by
    intro n hn; refine iSup_le fun m ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases m with _ | m'
    · have hprod_le : w 1 * ∏ j ∈ Finset.Icc 1 n, w (1 + j) ≤ ∏ j ∈ Finset.Icc 1 n, w j := by
        simp_rw [Nat.add_comm 1]
        rw [ex38_prod_shift_one, ← Finset.prod_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 (n + 1)),
          ← Icc_insert_left (by omega), Icc_insert_succ (by omega : 1 ≤ n + 1),
          Finset.prod_insert (by simp), mul_comm]
        have hp_nn := (ex38_prod_pos hw1 1 n le_rfl).le
        have hwn1 := (hw1 (n + 1) (by omega)).2; nlinarith
      have hpos1 : 0 < w 1 * ∏ j ∈ Finset.Icc 1 n, w (1 + j) :=
        mul_pos hw1_pos (Finset.prod_pos fun j hj ↦
          (hw1 _ (by have hj1 := (Finset.mem_Icc.mp hj).1; linarith)).1)
      have hinv1 := inv_anti₀ hpos1 hprod_le; rw [mul_inv] at hinv1
      calc (∏ j ∈ Finset.Icc 1 n, w (0 + j))⁻¹ = (∏ j ∈ Finset.Icc 1 n, w j)⁻¹ := by simp
        _ ≤ (w 1)⁻¹ * (∏ j ∈ Finset.Icc 1 n, w (1 + j))⁻¹ := hinv1
        _ ≤ (w 1)⁻¹ * ‖(cauchyDual (ex38Op k w hw1)) ^ n‖ := by gcongr; exact hbranch 0 n hn
    · have hw1_ge : 1 ≤ (w 1)⁻¹ := (one_le_inv₀ hw1_pos).mpr (hw1 1 le_rfl).2
      have hbr := hbranch m' n hn; have hp_nn : 0 ≤ (∏ j ∈ Finset.Icc 1 n, w ((m' + 1) + j))⁻¹ :=
        inv_nonneg.mpr (Finset.prod_nonneg fun j hj ↦
          (hw1 _ (by have hj1 := (Finset.mem_Icc.mp hj).1; linarith)).1.le)
      nlinarith
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      (ENNReal.ofReal ((w 1)⁻¹) * (‖(cauchyDual (ex38Op k w hw1)) ^ n‖₊ : ℝ≥0∞)) ^ (1 / (n : ℝ)))
      atTop (𝓝 (spectralRadius ℂ (cauchyDual (ex38Op k w hw1)))) := by
    have h1 : Tendsto (fun n : ℕ ↦ (ENNReal.ofReal ((w 1)⁻¹)) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
      have ht' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_rpow_one_div_nat (inv_pos.mpr hw1_pos))
      rw [ENNReal.ofReal_one] at ht'
      refine ht'.congr' ?_; filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
      simp only [Function.comp_apply]; rw [ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hw1_pos)]
    have h2 :=
      spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius (cauchyDual (ex38Op k w hw1))
    have h2_ne_top : spectralRadius ℂ (cauchyDual (ex38Op k w hw1)) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (spectralRadius_le_nnNorm _) ENNReal.coe_lt_top)
    have hmul := ENNReal.Tendsto.mul h1 (Or.inr h2_ne_top) h2 (Or.inr ENNReal.one_ne_top)
    rw [one_mul] at hmul; refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  rw [← hlim_rhs.liminf_eq]; refine Filter.liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact ENNReal.rpow_le_rpow (hsup_le n hn) (by positivity)

/-- Strict open-disc inclusion in Example 3.8 (`arXiv:2109.10846v2`):
$\mathbb{D}(0, r(T')^{-1}) \subsetneq \mathbb{D}(0, r) \subseteq \mathrm{abpe}(T)
\subseteq \mathrm{bpe}(T)$ where $r = \inf_{x \in \ker T^*} r_{T'}(x)^{-1}$. -/
theorem eball_inv_spectralRadius_ex38Op_ssubset {k : ℕ} (hk : 0 < k) {w : ℕ → ℝ}
    (hw1 : ∀ n ≥ 1, 0 < w n ∧ w n ≤ 1) (hw2 : ∃ c > 0, ∀ n ≥ 1, c ≤ w n)
    (hw3 : Filter.limsup (fun n : ℕ ↦
        ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n, w j)⁻¹ ^ (1 / (n : ℝ)))) atTop <
      Filter.liminf (fun n : ℕ ↦
        (⨆ m : ℕ, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n, w (m + j))⁻¹)) ^ (1 / (n : ℝ))) atTop) :
    Metric.eball (0 : ℂ) (spectralRadius ℂ (cauchyDual (ex38Op k w hw1)))⁻¹ ⊂ Metric.eball (0 : ℂ)
        (⨅ x : ↥(LinearMap.ker (ex38Op k w hw1).adjoint.toLinearMap),
          (localSpectralRadius (cauchyDual (ex38Op k w hw1)) x.1)⁻¹) ∧ Metric.eball (0 : ℂ)
        (⨅ x : ↥(LinearMap.ker (ex38Op k w hw1).adjoint.toLinearMap),
          (localSpectralRadius (cauchyDual (ex38Op k w hw1)) x.1)⁻¹) ⊆ abpe (ex38Op k w hw1) ∧
      abpe (ex38Op k w hw1) ⊆ bpe (ex38Op k w hw1) := by
  set T := ex38Op k w hw1; set L := Filter.limsup (fun n : ℕ ↦
    ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n, w j)⁻¹ ^ (1 / (n : ℝ)))) atTop
  set rinf := ⨅ x : ↥(LinearMap.ker T.adjoint.toLinearMap),
    (localSpectralRadius (cauchyDual T) x.1)⁻¹
  have hL_lt_sr : L < spectralRadius ℂ (cauchyDual T) :=
    lt_of_lt_of_le hw3 (liminf_sup_inv_prod_le_spectralRadius_cauchyDual_ex38Op hk hw1 hw2)
  have hL_inv_le_rinf : L⁻¹ ≤ rinf :=
    le_iInf fun x ↦ ENNReal.inv_le_inv.mpr (localSpectralRadius_cauchyDual_ex38Op_le hk hw1 hw2 x.2)
  have hsr_inv_lt_L_inv : (spectralRadius ℂ (cauchyDual T))⁻¹ < L⁻¹ :=
    ENNReal.inv_lt_inv.mpr hL_lt_sr
  have hsub_abpe : Metric.eball (0 : ℂ) rinf ⊆ abpe T := by
    rw [show rinf = invLocalSpectralRadiusInf T from (invLocalSpectralRadiusInf_def T).symm]
    exact (isLeftInvertible_ex38Op hk hw1 hw2).eball_invLocalSpectralRadiusInf_subset_abpe
      (hasWanderingSubspaceProperty_ex38Op hk hw1 hw2)
  exact ⟨ssubset_of_ssubset_of_subset (eball_ssubset_of_inv_lt hsr_inv_lt_L_inv)
    (Metric.eball_subset_eball hL_inv_le_rinf), hsub_abpe, abpe_subset_bpe T⟩

/-- The weight sequence `ex37Weight` of Example 3.7 satisfies conditions (i)–(iii) of Example 3.8
(`arXiv:2109.10846v2`). -/
theorem ex37Weight_satisfies_ex38_hypotheses : (∀ n ≥ 1, 0 < ex37Weight n ∧ ex37Weight n ≤ 1) ∧
    (∃ c > 0, ∀ n ≥ 1, c ≤ ex37Weight n) ∧ Filter.limsup (fun n : ℕ ↦
        ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n, ex37Weight j)⁻¹ ^ (1 / (n : ℝ)))) atTop <
      Filter.liminf (fun n : ℕ ↦
        (⨆ m : ℕ, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n, ex37Weight (m + j))⁻¹)) ^ (1 / (n : ℝ)))
        atTop := by
  refine ⟨fun n _ ↦ ⟨ex37Weight_pos n, (ex37Weight_mem_Icc n).2⟩,
    ⟨1 / 2, by norm_num, fun n _ ↦ (ex37Weight_mem_Icc n).1⟩, ?_⟩
  have hlimsup_le : Filter.limsup (fun n : ℕ ↦
      ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n, ex37Weight j)⁻¹ ^ (1 / (n : ℝ)))) atTop ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((2 : ℝ) / 3)) := by
    set r : ℝ := (2 : ℝ) ^ ((2 : ℝ) / 3)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
    rw [← (@tendsto_ofReal_const_rpow_mul 2 r (by norm_num)).limsup_eq]
    refine Filter.limsup_le_limsup ?_; filter_upwards [eventually_ge_atTop (4 : ℕ)] with N hN4
    have hprod_rel : (∏ j ∈ Finset.Icc 1 N, ex37Weight j)⁻¹ =
        2 * ∏ j ∈ Finset.Icc 1 N, ex37DualWeight j := by
      conv_lhs => rw [← Finset.prod_inv_distrib]
      rw [Icc_insert_left (by omega), Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
      have hcongr : ∀ j ∈ Finset.Icc 2 N, (ex37Weight j)⁻¹ = ex37DualWeight j := fun j hj ↦ by
        have hj2 := (Finset.mem_Icc.mp hj).1; rcases j with _ | _ | d
        · omega
        · omega
        · simp only [ex37DualWeight_add_two]
      rw [Finset.prod_congr rfl hcongr, ex37Weight_eq_one_of_le_four (by norm_num : 1 ≤ 4),
        ex37DualWeight_one]; ring
    have hprod_dual := prod_ex37DualWeight_le_rpow_two_thirds hN4
    have hprod_nn : 0 ≤ ∏ j ∈ Finset.Icc 1 N, ex37DualWeight j :=
      Finset.prod_nonneg fun j _ ↦ (ex37DualWeight_pos j).le
    refine ENNReal.ofReal_le_ofReal ?_
    calc ((∏ j ∈ Finset.Icc 1 N, ex37Weight j)⁻¹) ^ (1 / (N : ℝ))
          = (2 * ∏ j ∈ Finset.Icc 1 N, ex37DualWeight j) ^ (1 / (N : ℝ)) := by rw [hprod_rel]
      _ ≤ (2 * r ^ N) ^ (1 / (N : ℝ)) :=
          Real.rpow_le_rpow (by positivity) (by gcongr) (by positivity)
      _ = (2 : ℝ) ^ (1 / (N : ℝ)) * r := by
          rw [Real.mul_rpow (by norm_num) (by positivity),
            real_pow_rpow_one_div hr_pos.le (by omega)]
  have hliminf_ge : (2 : ℝ≥0∞) ≤ Filter.liminf (fun n : ℕ ↦
      (⨆ m : ℕ, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n, ex37Weight (m + j))⁻¹)) ^ (1 / (n : ℝ)))
      atTop := by
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hblock : (∏ j ∈ Finset.Icc 1 n, ex37Weight (2 ^ (n + 1) + j))⁻¹ = (2 : ℝ) ^ n := by
      have hcongr : ∀ j ∈ Finset.Icc 1 n, ex37Weight (2 ^ (n + 1) + j) = 1 / 2 := fun j hj ↦ by
        obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
        have hn_le : n ≤ 2 ^ n := (Nat.lt_two_pow_self (n := n)).le
        have hpow_eq : 2 ^ (n + 1) = 2 * 2 ^ n := by simp [pow_succ']
        exact ex37Weight_eq_half_of_mem_block (by omega : 2 ≤ n + 1) (by omega)
          (by rw [Nat.add_sub_cancel]; omega)
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Nat.card_Icc,
        show n + 1 - 1 = n by omega, ← inv_pow]; norm_num
    have hle_sup : (2 : ℝ≥0∞) ^ n ≤
        ⨆ m : ℕ, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n, ex37Weight (m + j))⁻¹) := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num), ← hblock]
      exact le_iSup (fun m : ℕ ↦ ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n, ex37Weight (m + j))⁻¹))
        (2 ^ (n + 1))
    calc (2 : ℝ≥0∞) = ((2 : ℝ≥0∞) ^ n) ^ (1 / (n : ℝ)) :=
          (ennreal_pow_rpow_one_div 2 (by omega)).symm
      _ ≤ (⨆ m : ℕ, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n, ex37Weight (m + j))⁻¹)) ^
            (1 / (n : ℝ)) := ENNReal.rpow_le_rpow hle_sup (by positivity)
  have hlt_two : ENNReal.ofReal ((2 : ℝ) ^ ((2 : ℝ) / 3)) < 2 := by
    rw [← ENNReal.ofReal_ofNat]
    refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr ?_
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt
      (by norm_num : (1 : ℝ) < 2) (by norm_num : ((2 : ℝ) / 3) < 1)
  exact lt_of_le_of_lt hlimsup_le (lt_of_lt_of_le hlt_two hliminf_ge)

/-- Concrete nontrivial separable witness showing `IsLeftInvertible`,
`HasWanderingSubspaceProperty`, `IsAnalyticOperator`, and `IsAnalyticOperator (cauchyDual _)` are
jointly inhabited by a nonzero operator (Proposition 2.10 and Shimorin's analytic model). -/
theorem ex38Op_ex37Weight_witness :
    let T := ex38Op 2 ex37Weight ex37Weight_satisfies_ex38_hypotheses.1
    Nontrivial (lp (fun _ : Ex38Vertex 2 ↦ ℂ) 2) ∧
    T ≠ 0 ∧
    IsLeftInvertible T ∧
    HasWanderingSubspaceProperty T ∧
    IsAnalyticOperator T ∧
    IsAnalyticOperator (cauchyDual T) := by
  have hw1 := ex37Weight_satisfies_ex38_hypotheses.1
  have hw2 := ex37Weight_satisfies_ex38_hypotheses.2.1
  have hne0 : (lp.single (E := fun _ : Ex38Vertex 2 ↦ ℂ) 2 (Sum.inl ()) (1 : ℂ)) ≠ 0 := by
    intro h
    have h0 := congrArg (fun f : L2Tree 2 ↦ f (Sum.inl ())) h
    simp at h0
  have hTne0 : ex38Op 2 ex37Weight hw1 ≠ 0 := by
    intro hT
    have h1 := congrArg (fun f : L2Tree 2 ↦ f (Sum.inr (0, 0)))
      (congrArg (· (lp.single (E := fun _ : Ex38Vertex 2 ↦ ℂ) 2 (Sum.inl ()) (1 : ℂ))) hT)
    have h0 : ex37Weight 1 = 0 := by simpa [ex38VertexWeight] using h1
    exact (hw1 1 le_rfl).1.ne' h0
  exact ⟨⟨⟨_, 0, hne0⟩⟩, hTne0,
    isLeftInvertible_ex38Op (by norm_num) hw1 hw2,
    hasWanderingSubspaceProperty_ex38Op (by norm_num) hw1 hw2,
    isAnalyticOperator_ex38Op hw1,
    isAnalyticOperator_cauchyDual_ex38Op (by norm_num) hw1 hw2⟩

end Example38

end Papers.arxiv_2109_10846
