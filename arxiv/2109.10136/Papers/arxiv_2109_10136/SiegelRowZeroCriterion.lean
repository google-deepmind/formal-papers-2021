module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stéphane Fischler, "Linear independence of
   odd zeta values using Siegel's lemma", arXiv:2109.10136 (v3), https://arxiv.org/abs/2109.10136,
   DOI: https://doi.org/10.1112/jlms.70535. Original paper copyright (c) 2026 Stéphane Fischler,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2109_10136.SiegelCriterion

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm

/-!
# Generalized Siegel Criterion under Row-0 Kernel Independence

Generalizes Siegel's linear independence criterion (`SiegelCriterion.lean`) from square
`(p + 1) × (p + 1)` invertible coefficient matrices to rectangular families of integral linear
forms `L n : I n → Fin (p + 1) → K` satisfying row-0 kernel independence
`(∀ u, ∑ i, L n u i * x i = 0) → x 0 = 0` when `θ 0 ≠ 0`. All declarations in this module are
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_10136.siegel_linear_independence_criterion_of_row_zero_indep`:
  generalized Siegel criterion over any number field $K \subset \mathbb{C}$ using row-0 kernel
  independence.
- `Papers.arxiv_2109_10136.siegel_linear_independence_criterion_of_row_zero_indep_exp`:
  exponential specialization with $Q_n = \beta^n$ and $\tau = -\log \alpha / \log \beta$.
- `Papers.arxiv_2109_10136.siegel_linear_independence_criterion_of_row_zero_indep_rat`:
  rational specialization for real tuples and integer linear-form families.

## Source correspondence

- `siegel_arxiv_v3.tex` (`arXiv:2109.10136v3`, Section 2.2,
  Proposition 1, lines 506–568): refined row-0-independent Siegel criterion.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2109_10136

private lemma exists_pos_nat_mul_matrix_isIntegral' {K : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ K] {p d : ℕ} (A : Matrix (Fin (p + 1)) (Fin d) K) :
    ∃ M : ℕ, 0 < M ∧ ∀ i r, IsIntegral ℤ ((M : K) * A i r) := by
  let M : ℕ := ∏ i : Fin (p + 1), ∏ r : Fin d, Algebra.natDenominator (A i r)
  have hden_pos : ∀ i r, 0 < Algebra.natDenominator (A i r) := fun i r ↦
    Nat.pos_of_ne_zero <| Algebra.natDenominator_ne_zero_of_isAlgebraic_rat
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (A i r))
  have hM_pos : 0 < M :=
    Finset.prod_pos fun i _ ↦ Finset.prod_pos fun r _ ↦ hden_pos i r
  refine ⟨M, hM_pos, fun i r ↦ ?_⟩
  have hdvd : Algebra.natDenominator (A i r) ∣ M :=
    (Finset.dvd_prod_of_mem (fun r' ↦ Algebra.natDenominator (A i r')) (Finset.mem_univ r)).trans
      (Finset.dvd_prod_of_mem (fun i' ↦ ∏ r' : Fin d, Algebra.natDenominator (A i' r'))
        (Finset.mem_univ i))
  obtain ⟨k, hk⟩ := hdvd
  have hmul : (M : K) * A i r = (k : K) * ((Algebra.natDenominator (A i r) : K) * A i r) := by
    rw [hk, Nat.cast_mul]; ring
  rw [hmul]; refine IsIntegral.mul (isIntegral_natCast k) ?_
  simpa [nsmul_eq_mul] using Algebra.isIntegral_natDenominator_smul (A i r)

private lemma exists_basis_first_eq {K : Type*} [Field K] {V : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (v₀ : V) (hv₀ : v₀ ≠ 0) :
    ∃ (hd : 0 < Module.finrank K V) (b : Module.Basis (Fin (Module.finrank K V)) K V),
      b ⟨0, hd⟩ = v₀ := by
  classical
  have : Nontrivial V := ⟨⟨v₀, 0, hv₀⟩⟩
  have hd : 0 < Module.finrank K V := Module.finrank_pos
  have hli : LinearIndepOn K id ({v₀} : Set V) := by
    rw [linearIndepOn_singleton_iff]; exact hv₀
  let b0 := Module.Basis.extendLe hli (Set.subset_univ {v₀}) (by simp)
  have hfin : (hli.extend (Set.subset_univ {v₀})).Finite := Module.Finite.finite_basis b0
  let _ : Fintype ↑(hli.extend (Set.subset_univ {v₀})) := hfin.fintype
  have hcard : Fintype.card ↑(hli.extend (Set.subset_univ {v₀})) = Module.finrank K V := by
    rw [← Module.finrank_eq_card_basis b0]
  have hv₀_mem : v₀ ∈ hli.extend (Set.subset_univ {v₀}) :=
    hli.subset_extend _ (Set.mem_singleton v₀)
  let e_base := (Fintype.equivFinOfCardEq hcard).symm
  let e := (Equiv.swap ⟨0, hd⟩ (e_base.symm ⟨v₀, hv₀_mem⟩)).trans e_base
  refine ⟨hd, b0.reindex e.symm, ?_⟩
  simp only [Module.Basis.reindex_apply, Equiv.symm_symm]
  rw [show e ⟨0, hd⟩ = ⟨v₀, hv₀_mem⟩ by simp [e]]
  exact Module.Basis.extendLe_apply_self hli (Set.subset_univ {v₀}) (by simp) ⟨v₀, hv₀_mem⟩

private lemma exists_submatrix_det_ne_zero_of_linearIndependent_row' {K : Type*} [Field K]
    {I : Type*} [Finite I] {d : ℕ} (B : Matrix (Fin d) I K) (hB : LinearIndependent K B.row) :
    ∃ σ : Fin d → I, (B.submatrix id σ).det ≠ 0 := by
  classical
  cases nonempty_fintype I
  have hrank : B.rank = d := by simpa using hB.rank_matrix
  have hspan : ⊤ ≤ Submodule.span K (Set.range B.col) := by
    refine (Submodule.eq_top_of_finrank_eq ?_).ge
    rw [← Matrix.rank_eq_finrank_span_cols, hrank, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  let bc := Module.Basis.ofSpan hspan
  have hfin_set :
      ((linearIndepOn_empty K id).extend (Set.empty_subset (Set.range B.col))).Finite :=
    (Set.finite_range B.col).subset ((linearIndepOn_empty K id).extend_subset _)
  let _ : Fintype ↑((linearIndepOn_empty K id).extend (Set.empty_subset (Set.range B.col))) :=
    hfin_set.fintype
  have hcard :
      Fintype.card ↑((linearIndepOn_empty K id).extend (Set.empty_subset (Set.range B.col))) =
        d := by
    rw [← Module.finrank_eq_card_basis bc, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  have hmem : ∀ s : Fin d, bc (e s) ∈ Set.range B.col := fun s ↦
    Module.Basis.ofSpan_subset hspan ⟨e s, rfl⟩
  choose σ hσ using hmem
  refine ⟨σ, ?_⟩
  let C : Matrix (Fin d) (Fin d) K := B.submatrix id σ
  have hC_col : C.col = bc ∘ e := by ext s r; exact congr_fun (hσ s) r
  have hC_li : LinearIndependent K C.col := by
    rw [hC_col]; exact bc.linearIndependent.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det C).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp hC_li)).ne_zero

private lemma det_updateRow_basis_combination' {d : ℕ} (hd : 0 < d)
    (W : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) :
    (W.updateRow ⟨0, hd⟩ (fun s ↦ ∑ r : Fin d, v r * W r s)).det = v ⟨0, hd⟩ * W.det := by
  have hrow : (fun s : Fin d ↦ ∑ r : Fin d, v r * W r s) = ∑ r : Fin d, v r • W r := by
    ext s; simp [Finset.sum_apply, smul_eq_mul]
  rw [hrow, Matrix.det_updateRow_sum W ⟨0, hd⟩ v, smul_eq_mul]

private lemma norm_det_le_of_updateRow_bounds' {d : ℕ}
    (W : Matrix (Fin d) (Fin d) ℂ) (r₀ : Fin d) {B₀ B₁ : ℝ} (hB₀ : 0 ≤ B₀)
    (hrow : ∀ s : Fin d, ‖W r₀ s‖ ≤ B₀) (hother : ∀ r s : Fin d, r ≠ r₀ → ‖W r s‖ ≤ B₁) :
    ‖W.det‖ ≤ (d.factorial : ℝ) * B₀ * B₁ ^ (d - 1) := by
  rw [Matrix.det_apply]; refine (norm_sum_le _ _).trans ?_
  calc ∑ π : Equiv.Perm (Fin d), ‖Equiv.Perm.sign π • ∏ s : Fin d, W (π s) s‖
      ≤ ∑ _π : Equiv.Perm (Fin d), B₀ * B₁ ^ (d - 1) := by
        refine Finset.sum_le_sum fun π _ ↦ ?_
        rw [Units.smul_def, zsmul_eq_mul, norm_mul, Complex.norm_intCast]
        have hsign : |(Equiv.Perm.sign π : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
        rw [hsign, one_mul, norm_prod]
        let s₀ : Fin d := π.symm r₀
        rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ ‖W (π s) s‖) (Finset.mem_univ s₀)]
        have hπs₀ : π s₀ = r₀ := π.apply_symm_apply r₀
        have hterm0 : ‖W (π s₀) s₀‖ ≤ B₀ := by simpa only [hπs₀] using hrow s₀
        have hrest : ∏ s ∈ Finset.univ.erase s₀, ‖W (π s) s‖ ≤ B₁ ^ (d - 1) := by
          have hcard : (Finset.univ.erase s₀).card = d - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ s₀), Finset.card_univ, Fintype.card_fin]
          rw [← hcard, ← Finset.prod_const]
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun s hs ↦ ?_
          have hne : π s ≠ r₀ := fun heq ↦
            (Finset.mem_erase.mp hs).1 (π.injective (heq.trans hπs₀.symm))
          exact hother (π s) s hne
        exact mul_le_mul hterm0 hrest (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hB₀
    _ = (d.factorial : ℝ) * B₀ * B₁ ^ (d - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        ring

private lemma norm_det_le_of_entry_bound' {d : ℕ} (hd : 0 < d)
    (W : Matrix (Fin d) (Fin d) ℂ) {B : ℝ} (hB : 0 ≤ B) (hW : ∀ r s : Fin d, ‖W r s‖ ≤ B) :
    ‖W.det‖ ≤ (d.factorial : ℝ) * B ^ d := by
  have h := norm_det_le_of_updateRow_bounds' W ⟨0, hd⟩ hB (fun s ↦ hW ⟨0, hd⟩ s)
    (fun r s _ ↦ hW r s)
  have hpow : B * B ^ (d - 1) = B ^ d := by
    conv_rhs => rw [← Nat.sub_add_cancel hd]
    rw [pow_succ']
  rwa [mul_assoc, hpow] at h

private lemma embeddings_subset_card_archDegree' (K : IntermediateField ℚ ℂ) :
    ∃ S : Finset (K →+* ℂ), S.card = archDegree K ∧
      ∀ φ ∈ S, ∀ x : K, ‖φ x‖ = ‖(x : ℂ)‖ := by
  classical
  let valEmb : K →+* ℂ := K.val
  let conjEmb : K →+* ℂ := NumberField.ComplexEmbedding.conjugate valEmb
  have hval : ∀ x : K, ‖valEmb x‖ = ‖(x : ℂ)‖ := fun _ ↦ rfl
  have hconj : ∀ x : K, ‖conjEmb x‖ = ‖(x : ℂ)‖ := fun x ↦ by
    change ‖(starRingEnd ℂ) (x : ℂ)‖ = ‖(x : ℂ)‖; exact Complex.norm_conj (x : ℂ)
  by_cases hreal : ∀ x : K, (x : ℂ).im = 0
  · refine ⟨{valEmb}, ?_, fun φ hφ x ↦ ?_⟩
    · rw [Finset.card_singleton, (archDegree_eq_one_iff K).mpr hreal]
    · rw [Finset.mem_singleton.mp hφ]; exact hval x
  · have hne : conjEmb ≠ valEmb := by
      intro heq; apply hreal; intro x
      have hx := RingHom.congr_fun heq x
      change (starRingEnd ℂ) (x : ℂ) = (x : ℂ) at hx
      exact Complex.conj_eq_iff_im.mp hx
    refine ⟨{valEmb, conjEmb}, ?_, fun φ hφ x ↦ ?_⟩
    · rw [Finset.card_pair hne.symm, (archDegree_eq_two_iff K).mpr]
      push Not at hreal; exact hreal
    · rcases Finset.mem_insert.mp hφ with rfl | hφ'
      · exact hval x
      · rw [Finset.mem_singleton.mp hφ']; exact hconj x

private lemma one_le_prod_norm_embeddings_of_isIntegral' (K : IntermediateField ℚ ℂ)
    [NumberField K] {x : K} (hx : IsIntegral ℤ x) (hx0 : x ≠ 0) :
    (1 : ℝ) ≤ ∏ φ : K →+* ℂ, ‖φ x‖ := by
  have h1 : (1 : ℝ) ≤ |(Algebra.norm ℚ x : ℝ)| :=
    NumberField.RingOfIntegers.one_le_abs_norm (α := ⟨x, hx⟩) fun h ↦
      hx0 (congr_arg Subtype.val h)
  have hnorm_eq : |(Algebra.norm ℚ x : ℝ)| = ∏ φ : K →+* ℂ, ‖φ x‖ := by
    have halg : ((Algebra.norm ℚ x : ℚ) : ℂ) = ∏ τ : K →ₐ[ℚ] ℂ, τ x := by
      simpa only [eq_ratCast] using Algebra.norm_eq_prod_embeddings ℚ ℂ x
    calc |(Algebra.norm ℚ x : ℝ)| = ‖((Algebra.norm ℚ x : ℚ) : ℂ)‖ := by
          rw [Complex.norm_ratCast]
      _ = ‖∏ τ : K →ₐ[ℚ] ℂ, τ x‖ := by rw [halg]
      _ = ‖∏ φ : K →+* ℂ, φ x‖ := by
          congr 1
          exact (Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ)
            (fun φ : K →+* ℂ ↦ φ x) (fun τ : K →ₐ[ℚ] ℂ ↦ τ x) fun _ ↦ rfl).symm
      _ = ∏ φ : K →+* ℂ, ‖φ x‖ := norm_prod _ _
  exact h1.trans_eq hnorm_eq

private lemma false_of_eventually_rpow_neg_bound' {Q : ℕ → ℝ}
    (hQ : Filter.Tendsto Q Filter.atTop Filter.atTop) {Nset : Set ℕ} (hNinf : Nset.Infinite)
    {C₀ exp : ℝ} (hC₀ : 0 < C₀) (hexp : exp < 0)
    (hbd : ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset, 1 ≤ C₀ * (Q n) ^ exp) :
    False := by
  have hneg_exp : 0 < -exp := neg_pos.mpr hexp
  have hQ_large : ∀ᶠ n in Filter.atTop, max 2 (C₀ ^ (1 / (-exp)) + 1) ≤ Q n :=
    hQ.eventually_ge_atTop _
  have hmem : ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset,
      max 2 (C₀ ^ (1 / (-exp)) + 1) ≤ Q n ∧ 1 ≤ C₀ * (Q n) ^ exp :=
    (Filter.eventually_inf_principal.mpr (hQ_large.mono fun _ h _ ↦ h)).and hbd
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_inf_principal.mp hmem)
  obtain ⟨n, hnN, hn_ge⟩ := hNinf.exists_gt N₀
  obtain ⟨hQn_ge, h1_le⟩ := hN₀ n hn_ge.le hnN
  have hQn_gt : C₀ ^ (1 / (-exp)) < Q n :=
    lt_of_lt_of_le (by linarith [le_max_right (2 : ℝ) (C₀ ^ (1 / (-exp)) + 1)]) hQn_ge
  have hpow_gt : C₀ < (Q n) ^ (-exp) := by
    have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hC₀.le _) hQn_gt hneg_exp
    rw [← Real.rpow_mul hC₀.le] at h1
    have hmul1 : 1 / (-exp) * (-exp) = 1 := one_div_mul_cancel hneg_exp.ne'
    rwa [hmul1, Real.rpow_one] at h1
  have hneg_pow_lt : (Q n) ^ exp < C₀⁻¹ := by
    rw [← neg_neg exp, Real.rpow_neg (by linarith [le_max_left (2 : ℝ) (C₀ ^ (1 / (-exp)) + 1)])]
    exact inv_strictAnti₀ hC₀ hpow_gt
  have hlt1 : C₀ * (Q n) ^ exp < 1 :=
    (mul_lt_mul_of_pos_left hneg_pow_lt hC₀).trans_eq (mul_inv_cancel₀ hC₀.ne')
  linarith

private lemma exists_row_zero_weights_of_col0 {K : Type*} [Field K] {I : Type*} [Fintype I]
    {p : ℕ} (L : I → Fin (p + 1) → K)
    (hcol0 : ∀ x : Fin (p + 1) → K, (∀ u : I, ∑ i : Fin (p + 1), L u i * x i = 0) → x 0 = 0) :
    ∃ y : I → K,
      ∀ i : Fin (p + 1), ∑ u : I, y u * L u i = (Pi.single 0 1 : Fin (p + 1) → K) i := by
  classical
  have he0 : Pi.single (0 : Fin (p + 1)) (1 : K) ∈ Submodule.span K (Set.range L) := by
    by_contra hnot
    obtain ⟨φ, hφ_ne, hL_ker⟩ := Submodule.exists_le_ker_of_notMem hnot
    refine hφ_ne (hcol0 (fun i ↦ φ (Pi.single i 1)) fun u ↦ ?_)
    have hφ0 : φ (L u) = 0 := LinearMap.mem_ker.mp (hL_ker (Submodule.subset_span ⟨u, rfl⟩))
    have hpi : L u = ∑ i : Fin (p + 1), L u i • Pi.single i (1 : K) := by
      ext k; simp [Finset.sum_apply, smul_eq_mul, Pi.single_apply]
    rw [hpi, map_sum] at hφ0; simpa [map_smul, smul_eq_mul] using hφ0
  obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp he0
  refine ⟨y, fun i ↦ ?_⟩
  have hi := congr_fun hy i; rw [Finset.sum_apply] at hi; rw [← hi]
  exact Finset.sum_congr rfl fun u _ ↦ by simp [smul_eq_mul]

private lemma exists_col_basis_with_zero {K : Type*} [Field K] {I : Type*} [Fintype I]
    {d : ℕ} (hd : 0 < d) (B : Matrix I (Fin d) K) (y : I → K)
    (hyB : ∀ r : Fin d, ∑ u : I, y u * B u r = (Pi.single ⟨0, hd⟩ 1 : Fin d → K) r) :
    ∃ (d' : ℕ) (hd' : 1 ≤ d') (_ : d' ≤ d) (colIdx : Fin d' → Fin d),
      colIdx ⟨0, hd'⟩ = ⟨0, hd⟩ ∧
      LinearIndependent K (fun s : Fin d' ↦ B.col (colIdx s)) ∧
      ∃ γ : Fin d → Fin d' → K,
        (∀ r : Fin d, ∀ u : I, B u r = ∑ s : Fin d', γ r s * B u (colIdx s)) ∧
        ∀ r : Fin d, γ r ⟨0, hd'⟩ = (Pi.single ⟨0, hd⟩ 1 : Fin d → K) r := by
  classical
  let r₀ : Fin d := ⟨0, hd⟩
  let W : Submodule K (I → K) := Submodule.span K (Set.range B.col)
  have hcol0_ne : B.col r₀ ≠ 0 := fun h0 ↦ by
    have h1 := hyB r₀; simp only [r₀, Pi.single_eq_same] at h1
    have h0' : ∑ u : I, y u * B u r₀ = 0 := Finset.sum_eq_zero fun u _ ↦ by
      have hu := congr_fun h0 u
      simp only [Matrix.col_apply, Pi.zero_apply] at hu; rw [hu, mul_zero]
    exact one_ne_zero (h1.symm.trans h0')
  let v₀ : W := ⟨B.col r₀, Submodule.subset_span ⟨r₀, rfl⟩⟩
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hcol0_ne (congr_arg Subtype.val h0)
  have hW_span : (⊤ : Submodule K W) ≤ Submodule.span K
      (Set.range fun r : Fin d ↦ (⟨B.col r, Submodule.subset_span ⟨r, rfl⟩⟩ : W)) := by
    rw [top_le_iff]; refine Submodule.map_injective_of_injective W.injective_subtype ?_
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]; rfl
  let hsing_li : LinearIndepOn K id ({v₀} : Set W) := by
    rw [linearIndepOn_singleton_iff]; exact hv₀_ne
  let hsing_sub : ({v₀} : Set W) ⊆
      Set.range (fun r : Fin d ↦ (⟨B.col r, Submodule.subset_span ⟨r, rfl⟩⟩ : W)) :=
    Set.singleton_subset_iff.mpr ⟨r₀, rfl⟩
  let bw := Module.Basis.extendLe hsing_li hsing_sub hW_span
  let d' : ℕ := Module.finrank K W
  have hd'_pos : 1 ≤ d' := Nat.succ_le_iff.mpr <|
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨v₀, hv₀_ne⟩
  have hd'_le : d' ≤ d := by
    dsimp only [d']
    let _ : Fintype (Set.range B.col) := Set.fintypeRange B.col
    have hfin := finrank_span_le_card (R := K) (Set.range B.col)
    exact hfin.trans (by
      rw [Set.toFinset_range]; exact Finset.card_image_le.trans_eq (Finset.card_fin d))
  have hfin_set : (hsing_li.extend hsing_sub).Finite :=
    (Set.finite_range _).subset (hsing_li.extend_subset _)
  let _ : Fintype ↑(hsing_li.extend hsing_sub) := hfin_set.fintype
  have hv₀_mem : v₀ ∈ hsing_li.extend hsing_sub := hsing_li.subset_extend _ (Set.mem_singleton v₀)
  let e_base : Fin d' ≃ ↑(hsing_li.extend hsing_sub) := (Fintype.equivFinOfCardEq
    (show Fintype.card _ = d' by rw [← Module.finrank_eq_card_basis bw])).symm
  let e : Fin d' ≃ ↑(hsing_li.extend hsing_sub) :=
    (Equiv.swap ⟨0, hd'_pos⟩ (e_base.symm ⟨v₀, hv₀_mem⟩)).trans e_base
  have he0 : (bw (e ⟨0, hd'_pos⟩) : I → K) = B.col r₀ := by
    rw [show e ⟨0, hd'_pos⟩ = ⟨v₀, hv₀_mem⟩ by simp [e],
      Module.Basis.extendLe_apply_self]
  choose col_raw hcol_raw using fun s : Fin d' ↦
    Module.Basis.extendLe_subset hsing_li hsing_sub hW_span ⟨e s, rfl⟩
  let colIdx : Fin d' → Fin d := fun s ↦ if s = ⟨0, hd'_pos⟩ then r₀ else col_raw s
  have hcolIdx0 : colIdx ⟨0, hd'_pos⟩ = r₀ := by simp [colIdx]
  have hbw_eq : ∀ s : Fin d', B.col (colIdx s) = (bw (e s) : I → K) := fun s ↦ by
    dsimp only [colIdx]; split_ifs with hs0
    · rw [hs0, he0]
    · exact congr_arg Subtype.val (hcol_raw s)
  have hcol_li : LinearIndependent K (fun s : Fin d' ↦ B.col (colIdx s)) := by
    have heq : (fun s : Fin d' ↦ B.col (colIdx s)) = fun s ↦ (bw (e s) : I → K) :=
      funext hbw_eq
    rw [heq]
    exact ((W.subtype.linearIndependent_iff
      (LinearMap.ker_eq_bot.mpr W.injective_subtype)).mpr bw.linearIndependent).comp
      e e.injective
  let γ : Fin d → Fin d' → K := fun r s ↦
    bw.repr ⟨B.col r, Submodule.subset_span ⟨r, rfl⟩⟩ (e s)
  have hB_exp : ∀ r : Fin d, ∀ u : I, B u r = ∑ s : Fin d', γ r s * B u (colIdx s) := fun r u ↦ by
    have hsum : (⟨B.col r, Submodule.subset_span ⟨r, rfl⟩⟩ : W) =
        ∑ s : Fin d', γ r s • bw (e s) := by
      have h1 := (bw.sum_repr ⟨B.col r, Submodule.subset_span ⟨r, rfl⟩⟩).symm
      rw [h1]; symm; exact Fintype.sum_equiv e (fun s ↦ γ r s • bw (e s))
        (fun x ↦ bw.repr ⟨B.col r, Submodule.subset_span ⟨r, rfl⟩⟩ x • bw x) fun _ ↦ rfl
    have hu := congr_fun (congr_arg Subtype.val hsum) u
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hu
    rw [← Matrix.col_apply B r u, hu]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [← hbw_eq s]; rfl
  have hγ0 : ∀ r : Fin d, γ r ⟨0, hd'_pos⟩ = (Pi.single r₀ 1 : Fin d → K) r := fun r ↦ by
    have hinj : Function.Injective colIdx := fun s₁ s₂ heq ↦
      hcol_li.injective (by simp [heq])
    calc γ r ⟨0, hd'_pos⟩
        = ∑ s : Fin d', γ r s * (Pi.single r₀ 1 : Fin d → K) (colIdx s) := by
          rw [Finset.sum_eq_single ⟨0, hd'_pos⟩ (fun s _ hne ↦ by
              have hne' : colIdx s ≠ r₀ := fun heq ↦ hne (hinj (heq.trans hcolIdx0.symm))
              simp [hne']) (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)]
          simp [hcolIdx0]
      _ = ∑ s : Fin d', γ r s * ∑ u : I, y u * B u (colIdx s) := by
          exact Finset.sum_congr rfl fun s _ ↦ by rw [hyB (colIdx s)]
      _ = ∑ u : I, y u * ∑ s : Fin d', γ r s * B u (colIdx s) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
      _ = ∑ u : I, y u * B u r := by
          exact Finset.sum_congr rfl fun u _ ↦ by rw [← hB_exp r u]
      _ = (Pi.single r₀ 1 : Fin d → K) r := hyB r
  refine ⟨d', hd'_pos, hd'_le, colIdx, hcolIdx0, hcol_li, γ, hB_exp, hγ0⟩

private lemma siegel_row_zero_step
    {K : IntermediateField ℚ ℂ} [NumberField K] {p d : ℕ} (hd_pos : 0 < d)
    {θ : Fin (p + 1) → ℂ} (v : Fin d → ℂ) (hvr₀_ne : v ⟨0, hd_pos⟩ ≠ 0)
    (A : Matrix (Fin (p + 1)) (Fin d) K)
    (hθ_expand : ∀ i : Fin (p + 1), θ i = ∑ r : Fin d, ((A i r : K) : ℂ) * v r)
    (hA0 : ∀ r : Fin d, A 0 r = (Pi.single ⟨0, hd_pos⟩ 1 : Fin d → K) r)
    {M : ℕ} (hM_pos : 0 < M) (hM_int : ∀ i r, IsIntegral ℤ ((M : K) * A i r))
    {S : Finset (K →+* ℂ)} (hS_card : S.card = archDegree K)
    (hS_norm : ∀ φ ∈ S, ∀ x : K, ‖φ x‖ = ‖(x : ℂ)‖)
    {M_A : ℝ}
    (hMA_ge : ∀ (φ : K →+* ℂ) (i : Fin (p + 1)) (r : Fin d), ‖φ (A i r)‖ ≤ M_A)
    {I : Type*} [Finite I] {L : I → Fin (p + 1) → K}
    (hint : ∀ u i, IsIntegral ℤ (L u i))
    (hcol0 : ∀ x : Fin (p + 1) → ℂ, (∀ u : I, ∑ i : Fin (p + 1), ((L u i : K) : ℂ) * x i = 0) →
      x 0 = 0)
    {q τ ε : ℝ} (hq1 : 1 ≤ q) (hε : 0 < ε)
    (hhouse_n : ∀ u i, TauCeti.house ((L u i : K) : ℂ) ≤ q ^ (1 + ε))
    (hform_n : ∀ u : I, ‖∑ i : Fin (p + 1), ((L u i : K) : ℂ) * θ i‖ ≤ q ^ (-τ + ε)) :
    let C_entry : ℝ := max 1 ((p + 1 : ℝ) * M_A)
    let C₁_max : ℝ := (max 1 (M : ℝ)) ^ d * ‖v ⟨0, hd_pos⟩‖⁻¹ * (d.factorial : ℝ) * C_entry ^ d
    let C₂_max : ℝ := (max 1 (M : ℝ)) ^ d * (d.factorial : ℝ) * C_entry ^ d
    (1 : ℝ) ≤ C₁_max ^ (archDegree K) * C₂_max ^ (Module.finrank ℚ K - archDegree K) *
      q ^ ((Module.finrank ℚ K : ℝ) * d - (archDegree K : ℝ) * (τ + 1) +
        (Module.finrank ℚ K : ℝ) * d * ε) := by
  classical
  cases nonempty_fintype I
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hcol0_K : ∀ x : Fin (p + 1) → K, (∀ u : I, ∑ i : Fin (p + 1), L u i * x i = 0) →
      x 0 = 0 := fun x hx ↦ by
    have hc : (x 0 : ℂ) = 0 := hcol0 (fun i ↦ (x i : ℂ)) fun u ↦ by
      have hu := congr_arg (fun z : K ↦ (z : ℂ)) (hx u)
      simpa [IntermediateField.coe_sum, IntermediateField.coe_mul] using hu
    exact Subtype.ext hc
  obtain ⟨y, hy⟩ := exists_row_zero_weights_of_col0 L hcol0_K
  let B : Matrix I (Fin d) K := Matrix.of fun u r ↦ ∑ i : Fin (p + 1), L u i * A i r
  have hyB : ∀ r : Fin d, ∑ u : I, y u * B u r =
      (Pi.single ⟨0, hd_pos⟩ 1 : Fin d → K) r := fun r ↦ by
    calc ∑ u : I, y u * B u r
        = ∑ u : I, y u * ∑ i : Fin (p + 1), L u i * A i r := rfl
      _ = ∑ i : Fin (p + 1), (∑ u : I, y u * L u i) * A i r := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ ↦ by ring
      _ = ∑ i : Fin (p + 1), (Pi.single 0 1 : Fin (p + 1) → K) i * A i r :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hy i]
      _ = A 0 r := by
          rw [Finset.sum_eq_single (0 : Fin (p + 1)) (fun i _ hne ↦ by simp [hne])
            (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)]
          simp
      _ = (Pi.single ⟨0, hd_pos⟩ 1 : Fin d → K) r := hA0 r
  obtain ⟨d', hd'_pos, hd'_le, colIdx, _, hcol_li, γ, hB_exp, hγ0⟩ :=
    exists_col_basis_with_zero hd_pos B y hyB
  let B_sub : Matrix (Fin d') I K := Matrix.of fun s u ↦ B u (colIdx s)
  have hB_sub_li : LinearIndependent K B_sub.row := by
    have heq : B_sub.row = fun s : Fin d' ↦ B.col (colIdx s) := rfl
    rw [heq]; exact hcol_li
  obtain ⟨rowIdx, hrow_det⟩ :=
    exists_submatrix_det_ne_zero_of_linearIndependent_row' B_sub hB_sub_li
  let Cmat : Matrix (Fin d') (Fin d') K := B_sub.submatrix id rowIdx
  have hCmat_entry : ∀ s a', Cmat s a' = ∑ i : Fin (p + 1), L (rowIdx a') i * A i (colIdx s) :=
    fun s a' ↦ rfl
  let Δ : K := (M : K) ^ d' * Cmat.det
  have hΔ_ne : Δ ≠ 0 := mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hM_pos.ne')) hrow_det
  have hΔ_int : IsIntegral ℤ Δ := by
    have hsmul : Δ = ((M : K) • Cmat).det := by
      dsimp only [Δ]; rw [Matrix.det_smul, Fintype.card_fin]
    rw [hsmul, Matrix.det_apply]; refine IsIntegral.sum _ fun π _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    refine IsIntegral.mul (isIntegral_intCast _) (IsIntegral.prod _ fun a' _ ↦ ?_)
    simp only [Matrix.smul_apply, smul_eq_mul, hCmat_entry, Finset.mul_sum]
    refine IsIntegral.sum _ fun i _ ↦ ?_
    rw [mul_left_comm]; exact (hint (rowIdx a') i).mul (hM_int i (colIdx (π a')))
  have hL_house : ∀ (φ : K →+* ℂ) u i, ‖φ (L u i)‖ ≤ q ^ (1 + ε) := fun φ u i ↦ by
    have h1 : ‖φ (L u i)‖ ≤ NumberField.house (L u i) := NumberField.norm_embedding_le_house _ _
    have h2 : NumberField.house (L u i) = TauCeti.house ((L u i : K) : ℂ) := by
      rw [← IntermediateField.algebraMap_apply, TauCeti.house_map,
        TauCeti.house_eq_numberField_house]
    exact h1.trans (h2.symm ▸ hhouse_n u i)
  let C_entry : ℝ := max 1 ((p + 1 : ℝ) * M_A)
  have hC_entry_pos : 0 < C_entry := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC_entry_ge : (p + 1 : ℝ) * M_A ≤ C_entry := le_max_right _ _
  have hCmat_emb : ∀ (φ : K →+* ℂ) s a', ‖φ (Cmat s a')‖ ≤ C_entry * q ^ (1 + ε) :=
    fun φ s a' ↦ by
      rw [hCmat_entry, map_sum]; refine (norm_sum_le _ _).trans ?_
      calc ∑ i : Fin (p + 1), ‖φ (L (rowIdx a') i * A i (colIdx s))‖
          = ∑ i : Fin (p + 1), ‖φ (L (rowIdx a') i)‖ * ‖φ (A i (colIdx s))‖ :=
            Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, norm_mul]
        _ ≤ ∑ _i : Fin (p + 1), q ^ (1 + ε) * M_A := Finset.sum_le_sum fun i _ ↦
            mul_le_mul (hL_house φ _ i) (hMA_ge φ i (colIdx s)) (norm_nonneg _) (by positivity)
        _ = ((p + 1 : ℝ) * M_A) * q ^ (1 + ε) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
        _ ≤ C_entry * q ^ (1 + ε) := mul_le_mul_of_nonneg_right hC_entry_ge (by positivity)
  have hrpow1_nn : 0 ≤ q ^ (1 + ε) := (Real.rpow_pos_of_pos hq_pos _).le
  let w : Fin d' → ℂ := fun s ↦ ∑ r : Fin d, ((γ r s : K) : ℂ) * v r
  have hw0 : w ⟨0, hd'_pos⟩ = v ⟨0, hd_pos⟩ := by
    dsimp only [w]
    calc ∑ r : Fin d, ((γ r ⟨0, hd'_pos⟩ : K) : ℂ) * v r
        = ∑ r : Fin d, (((Pi.single ⟨0, hd_pos⟩ 1 : Fin d → K) r : K) : ℂ) * v r :=
          Finset.sum_congr rfl fun r _ ↦ by rw [hγ0 r]
      _ = v ⟨0, hd_pos⟩ := by
          rw [Finset.sum_eq_single ⟨0, hd_pos⟩ (fun r _ hne ↦ by simp [hne])
            (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)]
          simp
  let W : Matrix (Fin d') (Fin d') ℂ := Cmat.map K.val
  let W' : Matrix (Fin d') (Fin d') ℂ :=
    W.updateRow ⟨0, hd'_pos⟩ (fun a' ↦ ∑ s : Fin d', w s * W s a')
  have hW'_det : W'.det = v ⟨0, hd_pos⟩ * W.det := by
    rw [← hw0]; exact det_updateRow_basis_combination' hd'_pos W w
  have hW'_row0 : ∀ a' : Fin d', ‖W' ⟨0, hd'_pos⟩ a'‖ ≤ q ^ (-τ + ε) := fun a' ↦ by
    have hrow_eq : W' ⟨0, hd'_pos⟩ a' = ∑ i : Fin (p + 1), ((L (rowIdx a') i : K) : ℂ) * θ i := by
      simp only [W', Matrix.updateRow_self]
      calc ∑ s : Fin d', w s * W s a'
          = ∑ s : Fin d', (∑ r : Fin d, ((γ r s : K) : ℂ) * v r) * ((Cmat s a' : K) : ℂ) := rfl
        _ = ∑ r : Fin d, (∑ s : Fin d', ((γ r s * B (rowIdx a') (colIdx s) : K) : ℂ)) * v r := by
            calc ∑ s : Fin d', (∑ r : Fin d, ((γ r s : K) : ℂ) * v r) * ((Cmat s a' : K) : ℂ)
                = ∑ s : Fin d', ∑ r : Fin d,
                    ((γ r s : K) : ℂ) * v r * ((Cmat s a' : K) : ℂ) :=
                  Finset.sum_congr rfl fun s _ ↦ Finset.sum_mul _ _ _
              _ = ∑ r : Fin d, ∑ s : Fin d',
                    ((γ r s * B (rowIdx a') (colIdx s) : K) : ℂ) * v r := by
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
                  refine Finset.sum_congr rfl fun s _ ↦ ?_
                  change ((γ r s : K) : ℂ) * v r * ((B (rowIdx a') (colIdx s) : K) : ℂ) = _
                  rw [IntermediateField.coe_mul]; ring
              _ = ∑ r : Fin d,
                    (∑ s : Fin d', ((γ r s * B (rowIdx a') (colIdx s) : K) : ℂ)) * v r :=
                  Finset.sum_congr rfl fun r _ ↦ (Finset.sum_mul _ _ _).symm
        _ = ∑ r : Fin d, ((B (rowIdx a') r : K) : ℂ) * v r :=
            Finset.sum_congr rfl fun r _ ↦ by
              rw [← IntermediateField.coe_sum, hB_exp r (rowIdx a')]
        _ = ∑ r : Fin d, (∑ i : Fin (p + 1), ((L (rowIdx a') i : K) : ℂ) * ((A i r : K) : ℂ)) *
              v r := Finset.sum_congr rfl fun r _ ↦ by
            simp only [B, Matrix.of_apply, IntermediateField.coe_sum, IntermediateField.coe_mul]
        _ = ∑ i : Fin (p + 1), ((L (rowIdx a') i : K) : ℂ) * θ i := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hθ_expand i, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hrow_eq]; exact hform_n (rowIdx a')
  have hW'_other : ∀ s a' : Fin d', s ≠ ⟨0, hd'_pos⟩ → ‖W' s a'‖ ≤ C_entry * q ^ (1 + ε) :=
    fun s a' hs ↦ by
      have hrw : W' s a' = ((Cmat s a' : K) : ℂ) := by
        simp [W', W, Matrix.updateRow_ne hs]
      rw [hrw]; exact hCmat_emb K.val s a'
  have hW'_bd :
      ‖W'.det‖ ≤ (d'.factorial : ℝ) * q ^ (-τ + ε) * (C_entry * q ^ (1 + ε)) ^ (d' - 1) :=
    norm_det_le_of_updateRow_bounds' W' ⟨0, hd'_pos⟩ (Real.rpow_pos_of_pos hq_pos _).le
      hW'_row0 hW'_other
  have hΔ_eq : (Δ : ℂ) = (M : ℂ) ^ d' * (v ⟨0, hd_pos⟩)⁻¹ * W'.det := by
    have hval_Δ : (Δ : ℂ) = (M : ℂ) ^ d' * W.det := by
      change K.val.toRingHom ((M : K) ^ d' * Cmat.det) = (M : ℂ) ^ d' * W.det
      rw [map_mul, map_pow, map_natCast, RingHom.map_det K.val.toRingHom Cmat]
      rfl
    rw [hval_Δ, hW'_det, mul_assoc ((M : ℂ) ^ d'), ← mul_assoc (v ⟨0, hd_pos⟩)⁻¹ _ W.det,
      inv_mul_cancel₀ hvr₀_ne, one_mul]
  let Mmax : ℝ := max 1 (M : ℝ)
  have hM_le : (M : ℝ) ^ d' ≤ Mmax ^ d :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right _ _) d').trans
      (pow_le_pow_right₀ (le_max_left _ _) hd'_le)
  have hfact_le : (d'.factorial : ℝ) ≤ (d.factorial : ℝ) :=
    by exact_mod_cast Nat.factorial_le hd'_le
  have hC1_entry_le : C_entry ^ (d' - 1) ≤ C_entry ^ d :=
    pow_le_pow_right₀ (le_max_left _ _) (by omega)
  have hC2_entry_le : C_entry ^ d' ≤ C_entry ^ d :=
    pow_le_pow_right₀ (le_max_left _ _) hd'_le
  let C₁_max : ℝ := Mmax ^ d * ‖v ⟨0, hd_pos⟩‖⁻¹ * (d.factorial : ℝ) * C_entry ^ d
  let C₂_max : ℝ := Mmax ^ d * (d.factorial : ℝ) * C_entry ^ d
  have hC₁_pos : 0 < C₁_max := by
    have := norm_pos_iff.mpr hvr₀_ne
    have : (0 : ℝ) < Mmax := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    positivity
  have hC₂_pos : 0 < C₂_max := by
    have : (0 : ℝ) < Mmax := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    positivity
  have hΔ_val : ‖(Δ : ℂ)‖ ≤ C₁_max * q ^ ((d' : ℝ) - 1 - τ + (d' : ℝ) * ε) := by
    have hrpow_eq : q ^ (-τ + ε) * (q ^ (1 + ε)) ^ (d' - 1) =
        q ^ ((d' : ℝ) - 1 - τ + (d' : ℝ) * ε) := by
      rw [← Real.rpow_natCast (q ^ (1 + ε)) (d' - 1), ← Real.rpow_mul hq_pos.le,
        ← Real.rpow_add hq_pos, Nat.cast_sub hd'_pos, Nat.cast_one]
      congr 1; ring
    calc ‖(Δ : ℂ)‖ = (M : ℝ) ^ d' * ‖v ⟨0, hd_pos⟩‖⁻¹ * ‖W'.det‖ := by
          rw [hΔ_eq, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, norm_inv]
      _ ≤ (M : ℝ) ^ d' * ‖v ⟨0, hd_pos⟩‖⁻¹ *
            ((d'.factorial : ℝ) * q ^ (-τ + ε) * (C_entry * q ^ (1 + ε)) ^ (d' - 1)) :=
          mul_le_mul_of_nonneg_left hW'_bd (by positivity)
      _ = ((M : ℝ) ^ d' * ‖v ⟨0, hd_pos⟩‖⁻¹ * (d'.factorial : ℝ) * C_entry ^ (d' - 1)) *
            q ^ ((d' : ℝ) - 1 - τ + (d' : ℝ) * ε) := by
          rw [mul_pow, ← hrpow_eq]; ring
      _ ≤ C₁_max * q ^ ((d' : ℝ) - 1 - τ + (d' : ℝ) * ε) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hq_pos.le _)
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hM_le (by positivity)) hfact_le
            (by positivity) (by positivity)) hC1_entry_le (by positivity) (by positivity)
  have hΔ_all : ∀ φ : K →+* ℂ, ‖φ Δ‖ ≤ C₂_max * q ^ ((d' : ℝ) + (d' : ℝ) * ε) := fun φ ↦ by
    have hφΔ : φ Δ = (M : ℂ) ^ d' * (Cmat.map φ).det := by
      simp [Δ, map_mul, map_pow, RingHom.map_det]
    rw [hφΔ, norm_mul, norm_pow, Complex.norm_natCast]
    have hdet_bd : ‖(Cmat.map φ).det‖ ≤ (d'.factorial : ℝ) * (C_entry * q ^ (1 + ε)) ^ d' :=
      norm_det_le_of_entry_bound' hd'_pos (Cmat.map φ) (mul_nonneg hC_entry_pos.le hrpow1_nn)
        fun s a' ↦ hCmat_emb φ s a'
    have hrpow_eq : (q ^ (1 + ε)) ^ d' = q ^ ((d' : ℝ) + (d' : ℝ) * ε) := by
      rw [← Real.rpow_natCast (q ^ (1 + ε)) d', ← Real.rpow_mul hq_pos.le]; congr 1; ring
    calc (M : ℝ) ^ d' * ‖(Cmat.map φ).det‖
        ≤ (M : ℝ) ^ d' * ((d'.factorial : ℝ) * (C_entry * q ^ (1 + ε)) ^ d') :=
          mul_le_mul_of_nonneg_left hdet_bd (by positivity)
      _ = ((M : ℝ) ^ d' * (d'.factorial : ℝ) * C_entry ^ d') * q ^ ((d' : ℝ) + (d' : ℝ) * ε) := by
          rw [mul_pow, hrpow_eq]; ring
      _ ≤ C₂_max * q ^ ((d' : ℝ) + (d' : ℝ) * ε) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hq_pos.le _)
          exact mul_le_mul (mul_le_mul hM_le hfact_le (by positivity) (by positivity))
            hC2_entry_le (by positivity) (by positivity)
  let hdeg : ℕ := Module.finrank ℚ K
  let karch : ℕ := archDegree K
  have hk_le_h : karch ≤ hdeg := by
    dsimp only [karch, hdeg]; rw [← hS_card, ← NumberField.Embeddings.card K ℂ]
    exact Finset.card_le_univ S
  have h1_le_prod : (1 : ℝ) ≤ ∏ φ : K →+* ℂ, ‖φ Δ‖ :=
    one_le_prod_norm_embeddings_of_isIntegral' K hΔ_int hΔ_ne
  have hS_prod : ∏ φ ∈ S, ‖φ Δ‖ ≤ (C₁_max * q ^ ((d' : ℝ) - 1 - τ + (d' : ℝ) * ε)) ^ karch := by
    dsimp only [karch]; rw [← hS_card, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun φ hφ ↦ by
      rw [hS_norm φ hφ Δ]; exact hΔ_val
  have hSc_prod : ∏ φ ∈ Finset.univ \ S, ‖φ Δ‖ ≤
      (C₂_max * q ^ ((d' : ℝ) + (d' : ℝ) * ε)) ^ (hdeg - karch) := by
    have hcard_c : (Finset.univ \ S).card = hdeg - karch := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
        NumberField.Embeddings.card K ℂ, hS_card]
    rw [← hcard_c, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun φ _ ↦ hΔ_all φ
  have hrpow_combine : (q ^ ((d' : ℝ) - 1 - τ + (d' : ℝ) * ε)) ^ karch *
      (q ^ ((d' : ℝ) + (d' : ℝ) * ε)) ^ (hdeg - karch) =
      q ^ ((hdeg : ℝ) * d' - (karch : ℝ) * (τ + 1) + (hdeg : ℝ) * d' * ε) := by
    rw [← Real.rpow_natCast (q ^ ((d' : ℝ) - 1 - τ + (d' : ℝ) * ε)) karch,
      ← Real.rpow_natCast (q ^ ((d' : ℝ) + (d' : ℝ) * ε)) (hdeg - karch),
      ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hq_pos.le, ← Real.rpow_add hq_pos,
      Nat.cast_sub hk_le_h]
    congr 1; ring
  have hrpow_d_le : q ^ ((hdeg : ℝ) * d' - (karch : ℝ) * (τ + 1) + (hdeg : ℝ) * d' * ε) ≤
      q ^ ((hdeg : ℝ) * d - (karch : ℝ) * (τ + 1) + (hdeg : ℝ) * d * ε) := by
    refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
    have hd'_real : (d' : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd'_le
    have hmul : (hdeg : ℝ) * (1 + ε) * (d' : ℝ) ≤ (hdeg : ℝ) * (1 + ε) * (d : ℝ) :=
      mul_le_mul_of_nonneg_left hd'_real (by positivity)
    linarith
  calc (1 : ℝ) ≤ ∏ φ : K →+* ℂ, ‖φ Δ‖ := h1_le_prod
    _ = (∏ φ ∈ S, ‖φ Δ‖) * (∏ φ ∈ Finset.univ \ S, ‖φ Δ‖) :=
        (Finset.prod_mul_prod_compl S (fun φ ↦ ‖φ Δ‖)).symm
    _ ≤ (C₁_max * q ^ ((d' : ℝ) - 1 - τ + (d' : ℝ) * ε)) ^ karch *
          (C₂_max * q ^ ((d' : ℝ) + (d' : ℝ) * ε)) ^ (hdeg - karch) :=
        mul_le_mul hS_prod hSc_prod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
    _ = C₁_max ^ karch * C₂_max ^ (hdeg - karch) *
          q ^ ((hdeg : ℝ) * d' - (karch : ℝ) * (τ + 1) + (hdeg : ℝ) * d' * ε) := by
        rw [mul_pow, mul_pow, ← hrpow_combine]; ring
    _ ≤ C₁_max ^ karch * C₂_max ^ (hdeg - karch) *
          q ^ ((hdeg : ℝ) * d - (karch : ℝ) * (τ + 1) + (hdeg : ℝ) * d * ε) :=
        mul_le_mul_of_nonneg_left hrpow_d_le (by positivity)

/-- **Generalized Siegel linear independence criterion** under row-0 kernel independence:
if `θ 0 ≠ 0` and for infinitely many `n ∈ Nset` a finite family of algebraic-integer linear forms
`L n : I n → Fin (p + 1) → K` admits no kernel vector `x` with `x 0 ≠ 0`, has houses growing at
most `Q n ^ (1 + o(1))`, and produces linear forms in `θ` decaying like `Q n ^ (-τ + o(1))`, then
`dim_K Span_K(θ_0, ..., θ_p) ≥ ([K_∞ : ℝ] / [K : ℚ]) (τ + 1)`. -/
theorem siegel_linear_independence_criterion_of_row_zero_indep
    {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] {p : ℕ}
    {θ : Fin (p + 1) → ℂ} (hθ0 : θ 0 ≠ 0)
    {τ : ℝ} (hτ : 0 < τ)
    {Q : ℕ → ℝ} (hQ : Filter.Tendsto Q Filter.atTop Filter.atTop)
    {Nset : Set ℕ} (hNinf : Nset.Infinite)
    {I : ℕ → Type*} [∀ n, Finite (I n)]
    {L : ∀ n, I n → Fin (p + 1) → K}
    (hint : ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset, ∀ u i, IsIntegral ℤ (L n u i))
    (hcol0 : ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset, ∀ x : Fin (p + 1) → ℂ,
      (∀ u : I n, ∑ i : Fin (p + 1), ((L n u i : K) : ℂ) * x i = 0) → x 0 = 0)
    (hhouse : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset,
      ∀ u i, TauCeti.house ((L n u i : K) : ℂ) ≤ (Q n) ^ (1 + ε))
    (hform : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset,
      ∀ u : I n, ‖∑ i : Fin (p + 1), ((L n u i : K) : ℂ) * θ i‖ ≤ (Q n) ^ (-τ + ε)) :
    ((archDegree K : ℝ) / (Module.finrank ℚ K : ℝ)) * (τ + 1) ≤
      (Module.finrank K (Submodule.span K (Set.range θ)) : ℝ) := by
  classical
  have : NumberField K := ⟨⟩
  let V : Submodule K ℂ := Submodule.span K (Set.range θ)
  have hV_fin : Module.Finite K V := FiniteDimensional.span_of_finite K (Set.finite_range θ)
  let d : ℕ := Module.finrank K V
  let θ₀V : V := ⟨θ 0, Submodule.subset_span ⟨0, rfl⟩⟩
  have hθ₀V : θ₀V ≠ 0 := fun h0 ↦ hθ0 (congr_arg Subtype.val h0)
  obtain ⟨hd_pos, b, hb0⟩ := exists_basis_first_eq (K := K) (V := V) θ₀V hθ₀V
  let v : Fin d → ℂ := fun r ↦ (b r : ℂ)
  have hvr₀_ne : v ⟨0, hd_pos⟩ ≠ 0 := fun h0 ↦ b.ne_zero ⟨0, hd_pos⟩ (Subtype.ext h0)
  let A : Matrix (Fin (p + 1)) (Fin d) K := fun i r ↦
    b.repr ⟨θ i, Submodule.subset_span ⟨i, rfl⟩⟩ r
  have hθ_expand : ∀ i : Fin (p + 1), θ i = ∑ r : Fin d, ((A i r : K) : ℂ) * v r := fun i ↦ by
    calc θ i = ((⟨θ i, Submodule.subset_span ⟨i, rfl⟩⟩ : V) : ℂ) := rfl
      _ = ((∑ r : Fin d, b.repr ⟨θ i, Submodule.subset_span ⟨i, rfl⟩⟩ r • b r : V) : ℂ) :=
          congr_arg Subtype.val (b.sum_repr ⟨θ i, Submodule.subset_span ⟨i, rfl⟩⟩).symm
      _ = ∑ r : Fin d, ((A i r : K) : ℂ) * v r := by
          simp only [Submodule.coe_sum, SetLike.val_smul, Algebra.smul_def,
            IntermediateField.algebraMap_apply]
          exact Finset.sum_congr rfl fun r _ ↦ by rw [mul_comm]
  have hA0 : ∀ r : Fin d, A 0 r = (Pi.single ⟨0, hd_pos⟩ 1 : Fin d → K) r := fun r ↦ by
    change b.repr θ₀V r = (Pi.single ⟨0, hd_pos⟩ 1 : Fin d → K) r
    rw [← hb0, b.repr_self, Finsupp.single_apply, Pi.single_apply]
    simp [eq_comm]
  obtain ⟨M, hM_pos, hM_int⟩ := exists_pos_nat_mul_matrix_isIntegral' A
  obtain ⟨S, hS_card, hS_norm⟩ := embeddings_subset_card_archDegree' K
  let hdeg : ℕ := Module.finrank ℚ K
  let karch : ℕ := archDegree K
  have hh_pos : 0 < hdeg := Module.finrank_pos
  let M_A : ℝ := 1 + ∑ i : Fin (p + 1), ∑ r : Fin d, NumberField.house (A i r)
  have hMA_ge : ∀ (φ : K →+* ℂ) (i : Fin (p + 1)) (r : Fin d), ‖φ (A i r)‖ ≤ M_A := by
    intro φ i r
    have h1 := NumberField.norm_embedding_le_house (A i r) φ
    have h2 : NumberField.house (A i r) ≤ ∑ r' : Fin d, NumberField.house (A i r') :=
      Finset.single_le_sum (f := fun r' ↦ NumberField.house (A i r'))
        (fun r' _ ↦ NumberField.house_nonneg _) (Finset.mem_univ r)
    have h3 : ∑ r' : Fin d, NumberField.house (A i r') ≤
        ∑ i' : Fin (p + 1), ∑ r' : Fin d, NumberField.house (A i' r') :=
      Finset.single_le_sum (f := fun i' ↦ ∑ r' : Fin d, NumberField.house (A i' r'))
        (fun i' _ ↦ Finset.sum_nonneg fun r' _ ↦ NumberField.house_nonneg _)
        (Finset.mem_univ i)
    dsimp only [M_A]; linarith
  let C_entry : ℝ := max 1 ((p + 1 : ℝ) * M_A)
  let C₁_max : ℝ := (max 1 (M : ℝ)) ^ d * ‖v ⟨0, hd_pos⟩‖⁻¹ * (d.factorial : ℝ) * C_entry ^ d
  let C₂_max : ℝ := (max 1 (M : ℝ)) ^ d * (d.factorial : ℝ) * C_entry ^ d
  have hC₁_pos : 0 < C₁_max := by
    have := norm_pos_iff.mpr hvr₀_ne
    have : (0 : ℝ) < max 1 (M : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have : (0 : ℝ) < C_entry := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    positivity
  have hC₂_pos : 0 < C₂_max := by
    have : (0 : ℝ) < max 1 (M : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have : (0 : ℝ) < C_entry := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    positivity
  let C₀ : ℝ := C₁_max ^ karch * C₂_max ^ (hdeg - karch)
  have hC₀_pos : 0 < C₀ := mul_pos (pow_pos hC₁_pos _) (pow_pos hC₂_pos _)
  by_contra hlt; push Not at hlt
  have hlt_mul : (hdeg : ℝ) * (d : ℝ) < (karch : ℝ) * (τ + 1) := by
    have hpos : (0 : ℝ) < (hdeg : ℝ) := Nat.cast_pos.mpr hh_pos
    have h1 : (d : ℝ) * (hdeg : ℝ) < (karch : ℝ) * (τ + 1) :=
      (lt_div_iff₀ hpos).mp (hlt.trans_eq (by dsimp only [karch, hdeg]; ring))
    linarith
  let b_exp : ℝ := (hdeg : ℝ) * (d : ℝ) - (karch : ℝ) * (τ + 1)
  have hb_neg : b_exp < 0 := sub_neg.mpr hlt_mul
  have hneg_b : 0 < -b_exp := neg_pos.mpr hb_neg
  have ha_pos : (0 : ℝ) < (hdeg : ℝ) * (d : ℝ) := by positivity
  let ε : ℝ := min ((-b_exp) / (2 * ((hdeg : ℝ) * (d : ℝ)))) (τ / 2)
  have hε : 0 < ε := lt_min (by positivity) (half_pos hτ)
  have hexp_neg : b_exp + (hdeg : ℝ) * (d : ℝ) * ε < 0 := by
    have h1 : (hdeg : ℝ) * (d : ℝ) * ε ≤ (-b_exp) / 2 := by
      calc (hdeg : ℝ) * (d : ℝ) * ε
          ≤ (hdeg : ℝ) * (d : ℝ) * ((-b_exp) / (2 * ((hdeg : ℝ) * (d : ℝ)))) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) ha_pos.le
        _ = (-b_exp) / 2 := by
            have hh_ne : (hdeg : ℝ) ≠ 0 := by positivity
            have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
            field_simp
    linarith
  refine false_of_eventually_rpow_neg_bound' hQ hNinf hC₀_pos hexp_neg ?_
  have hQ_pos : ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset, 1 ≤ Q n :=
    Filter.eventually_inf_principal.mpr ((hQ.eventually_ge_atTop 1).mono fun _ h _ ↦ h)
  filter_upwards [hint, hcol0, hQ_pos, hhouse ε hε, hform ε hε] with
    n hint_n hcol0_n hQn1 hhouse_n hform_n
  exact siegel_row_zero_step hd_pos v hvr₀_ne A hθ_expand hA0 hM_pos hM_int hS_card hS_norm
    hMA_ge hint_n hcol0_n hQn1 hε hhouse_n hform_n

/-- Exponential specialization of
`Papers.arxiv_2109_10136.siegel_linear_independence_criterion_of_row_zero_indep` with
$Q_n = \beta^n$ and $\tau = -\log \alpha / \log \beta$ for $0 < \alpha < 1 < \beta$. -/
theorem siegel_linear_independence_criterion_of_row_zero_indep_exp
    {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] {p : ℕ}
    {θ : Fin (p + 1) → ℂ} (hθ0 : θ 0 ≠ 0)
    {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : 1 < β)
    {Nset : Set ℕ} (hNinf : Nset.Infinite)
    {I : ℕ → Type*} [∀ n, Finite (I n)]
    {L : ∀ n, I n → Fin (p + 1) → K}
    (hint : ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset, ∀ u i, IsIntegral ℤ (L n u i))
    (hcol0 : ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset, ∀ x : Fin (p + 1) → ℂ,
      (∀ u : I n, ∑ i : Fin (p + 1), ((L n u i : K) : ℂ) * x i = 0) → x 0 = 0)
    (hhouse : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset,
      ∀ u i, TauCeti.house ((L n u i : K) : ℂ) ≤ β ^ ((1 + ε) * n))
    (hform : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset,
      ∀ u : I n, ‖∑ i : Fin (p + 1), ((L n u i : K) : ℂ) * θ i‖ ≤ α ^ ((1 - ε) * n)) :
    ((archDegree K : ℝ) / (Module.finrank ℚ K : ℝ)) * (1 - Real.log α / Real.log β) ≤
      (Module.finrank K (Submodule.span K (Set.range θ)) : ℝ) := by
  have hlogα_neg : Real.log α < 0 := Real.log_neg hα₀ hα₁
  have hlogβ_pos : 0 < Real.log β := Real.log_pos hβ
  let τ : ℝ := -Real.log α / Real.log β
  have hτ : 0 < τ := div_pos (neg_pos.mpr hlogα_neg) hlogβ_pos
  have hβ₀ : 0 < β := zero_lt_one.trans hβ
  have hQ : Filter.Tendsto (fun n : ℕ ↦ β ^ n) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hβ
  have hhouse' : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset,
      ∀ u i, TauCeti.house ((L n u i : K) : ℂ) ≤ (β ^ n) ^ (1 + ε) := fun ε hε ↦ by
    filter_upwards [hhouse ε hε] with n hn u i
    refine (hn u i).trans_eq ?_
    rw [← Real.rpow_natCast β n, ← Real.rpow_mul hβ₀.le, mul_comm (n : ℝ) (1 + ε)]
  have hform' : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset,
      ∀ u : I n, ‖∑ i : Fin (p + 1), ((L n u i : K) : ℂ) * θ i‖ ≤ (β ^ n) ^ (-τ + ε) := by
    intro ε hε
    have hε' : 0 < ε / τ := div_pos hε hτ
    filter_upwards [hform (ε / τ) hε'] with n hn u
    refine (hn u).trans_eq ?_
    have hlogα_eq : Real.log α = -τ * Real.log β := by
      dsimp only [τ]; field_simp [hlogβ_pos.ne']
    rw [Real.rpow_def_of_pos hα₀, ← Real.rpow_natCast β n,
      Real.rpow_def_of_pos (Real.rpow_pos_of_pos hβ₀ _), Real.log_rpow hβ₀]
    congr 1; rw [hlogα_eq]; field_simp [hτ.ne']; ring
  have hcrit := siegel_linear_independence_criterion_of_row_zero_indep hθ0 hτ hQ hNinf
    hint hcol0 hhouse' hform'
  rwa [show τ + 1 = 1 - Real.log α / Real.log β by dsimp only [τ]; ring] at hcrit

/-- Rational specialization of
`Papers.arxiv_2109_10136.siegel_linear_independence_criterion_of_row_zero_indep_exp` for real
tuples and integer linear-form families satisfying row-0 kernel independence. -/
theorem siegel_linear_independence_criterion_of_row_zero_indep_rat
    {p : ℕ} {θ : Fin (p + 1) → ℝ} (hθ0 : θ 0 ≠ 0)
    {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : 1 < β)
    {Nset : Set ℕ} (hNinf : Nset.Infinite)
    {I : ℕ → Type*} [∀ n, Finite (I n)]
    {L : ∀ n, I n → Fin (p + 1) → ℤ}
    (hcol0 : ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset, ∀ x : Fin (p + 1) → ℂ,
      (∀ u : I n, ∑ i : Fin (p + 1), (L n u i : ℂ) * x i = 0) → x 0 = 0)
    (hhouse : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset,
      ∀ u i, |(L n u i : ℝ)| ≤ β ^ ((1 + ε) * n))
    (hform : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset,
      ∀ u : I n, |∑ i : Fin (p + 1), (L n u i : ℝ) * θ i| ≤ α ^ ((1 - ε) * n)) :
    1 - Real.log α / Real.log β ≤
      (Module.finrank ℚ (Submodule.span ℚ (Set.range θ)) : ℝ) := by
  let K : IntermediateField ℚ ℂ := ⊥
  have : FiniteDimensional ℚ K :=
    LinearEquiv.finiteDimensional (IntermediateField.botEquiv ℚ ℂ).symm.toLinearEquiv
  let θC : Fin (p + 1) → ℂ := fun i ↦ (θ i : ℂ)
  have hθC0 : θC 0 ≠ 0 := Complex.ofReal_ne_zero.mpr hθ0
  let LK : ∀ n, I n → Fin (p + 1) → K := fun n u i ↦ (L n u i : K)
  have hint : ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset, ∀ u i, IsIntegral ℤ (LK n u i) :=
    Filter.Eventually.of_forall fun _ _ _ ↦ isIntegral_intCast _
  have hcol0K : ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset, ∀ x : Fin (p + 1) → ℂ,
      (∀ u : I n, ∑ i : Fin (p + 1), ((LK n u i : K) : ℂ) * x i = 0) → x 0 = 0 := by
    filter_upwards [hcol0] with n hn x hx
    exact hn x fun u ↦ by simpa [LK] using hx u
  have hhouseK : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset,
      ∀ u i, TauCeti.house ((LK n u i : K) : ℂ) ≤ β ^ ((1 + ε) * n) := fun ε hε ↦ by
    filter_upwards [hhouse ε hε] with n hn u i
    have hcoe : ((LK n u i : K) : ℂ) = ((L n u i : ℤ) : ℂ) := by simp [LK]
    rw [hcoe, TauCeti.house_intCast]; exact hn u i
  have hformK : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset,
      ∀ u : I n, ‖∑ i : Fin (p + 1), ((LK n u i : K) : ℂ) * θC i‖ ≤ α ^ ((1 - ε) * n) :=
    fun ε hε ↦ by
      filter_upwards [hform ε hε] with n hn u
      have hsum : ∑ i : Fin (p + 1), ((LK n u i : K) : ℂ) * θC i =
          ((∑ i : Fin (p + 1), (L n u i : ℝ) * θ i : ℝ) : ℂ) := by
        push_cast [LK, θC]; rfl
      rw [hsum, Complex.norm_real, Real.norm_eq_abs]; exact hn u
  have hcrit := siegel_linear_independence_criterion_of_row_zero_indep_exp hθC0 hα₀ hα₁ hβ hNinf
    hint hcol0K hhouseK hformK
  have harch : archDegree K = 1 := archDegree_bot
  have hfinK : Module.finrank ℚ K = 1 := by
    rw [(IntermediateField.botEquiv ℚ ℂ).toLinearEquiv.finrank_eq, Module.finrank_self]
  have hspan_eq : Module.finrank K (Submodule.span K (Set.range θC)) =
      Module.finrank ℚ (Submodule.span ℚ (Set.range θ)) := by
    let VQ : Submodule ℚ ℂ := Submodule.span ℚ (Set.range θC)
    let VK : Submodule K ℂ := Submodule.span K (Set.range θC)
    have hres : VK.restrictScalars ℚ = VQ := by
      apply le_antisymm
      · intro x hx; change x ∈ VK at hx
        induction hx using Submodule.span_induction with
        | mem y hy => exact Submodule.subset_span hy
        | zero => exact VQ.zero_mem
        | add _ _ _ _ hx hy => exact VQ.add_mem hx hy
        | smul c y _ hy =>
          obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp c.2
          have hsmul : c • y = q • y := by
            rw [Algebra.smul_def, IntermediateField.algebraMap_apply, ← hq, Rat.smul_def]; rfl
          rw [hsmul]; exact VQ.smul_mem q hy
      · rw [Submodule.span_le]; intro y hy; exact Submodule.subset_span hy
    have hmul := Module.finrank_mul_finrank ℚ K VK; rw [hfinK, one_mul] at hmul
    have hVK_res : Module.finrank ℚ VK = Module.finrank ℚ (VK.restrictScalars ℚ) := rfl
    have hmap : VQ = Submodule.map ((Algebra.linearMap ℝ ℂ).restrictScalars ℚ)
        (Submodule.span ℚ (Set.range θ)) := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    have hequiv := Submodule.equivMapOfInjective
      ((Algebra.linearMap ℝ ℂ).restrictScalars ℚ) Complex.ofReal_injective
      (Submodule.span ℚ (Set.range θ))
    change Module.finrank K VK = Module.finrank ℚ (Submodule.span ℚ (Set.range θ))
    rw [hmul, hVK_res, hres, hmap, hequiv.finrank_eq]
  rw [harch, hfinK, hspan_eq] at hcrit
  simpa only [Nat.cast_one, div_one, one_mul] using hcrit

end Papers.arxiv_2109_10136
