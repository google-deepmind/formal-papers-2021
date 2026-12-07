module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stéphane Fischler, "Linear independence of
   odd zeta values using Siegel's lemma", arXiv:2109.10136 (v3), https://arxiv.org/abs/2109.10136,
   DOI: https://doi.org/10.1112/jlms.70535. Original paper copyright (c) 2026 Stéphane Fischler,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import TauCeti.NumberTheory.Height.House

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm

/-!
# Siegel's Linear Independence Criterion

This module formalizes Siegel's linear independence criterion over a number field
$K \subset \mathbb{C}$ for finite tuples of complex numbers $\theta : \mathrm{Fin}(p + 1) \to
\mathbb{C}$ (covering both real and genuinely complex fields $K$ and tuples $\theta$), together
with its exponential and rational specializations. All declarations in this module are proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_10136.archDegree`, `Papers.arxiv_2109_10136.archDegree_def`,
  `Papers.arxiv_2109_10136.archDegree_eq_one_iff`,
  `Papers.arxiv_2109_10136.archDegree_eq_two_iff`,
  `Papers.arxiv_2109_10136.one_le_archDegree`,
  `Papers.arxiv_2109_10136.archDegree_bot`: the local archimedean degree
  $[K_\infty : \mathbb{R}] \in \{1, 2\}$ of a subfield $K \subset \mathbb{C}$.
- `Papers.arxiv_2109_10136.siegel_linear_independence_criterion`: Siegel's linear independence
  criterion bounding $\dim_K \mathrm{Span}_K(\theta_0, \dots, \theta_p)$ from below by
  $([K_\infty : \mathbb{R}] / [K : \mathbb{Q}]) (\tau + 1)$.
- `Papers.arxiv_2109_10136.siegel_linear_independence_criterion_exp`: exponential specialization
  with $Q_n = \beta^n$ and $\tau = -\log \alpha / \log \beta$ for $0 < \alpha < 1 < \beta$.
- `Papers.arxiv_2109_10136.siegel_linear_independence_criterion_rat`: rational specialization
  for real tuples and integer coefficient matrices.

## Source correspondence

- `siegel_arxiv_v3.tex` (`arXiv:2109.10136v3`, Section 2.2,
  Proposition 1, lines 506–568, and Remark 5 at lines 1842–1843):
  `Papers.arxiv_2109_10136.archDegree`,
  `Papers.arxiv_2109_10136.one_le_archDegree`,
  `Papers.arxiv_2109_10136.siegel_linear_independence_criterion`,
  `Papers.arxiv_2109_10136.siegel_linear_independence_criterion_exp`,
  `Papers.arxiv_2109_10136.siegel_linear_independence_criterion_rat`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2109_10136

/-! ### Archimedean Degree of a Subfield of `ℂ` -/

/-- The local archimedean degree $[K_\infty : \mathbb{R}]$ of a subfield $K \subset \mathbb{C}$,
equal to $1$ if $K \subset \mathbb{R}$ and $2$ otherwise. -/
noncomputable def archDegree (K : IntermediateField ℚ ℂ) : ℕ := by
  classical
  exact if ∀ x : K, (x : ℂ).im = 0 then 1 else 2

/-- Definitional equality for `Papers.arxiv_2109_10136.archDegree`. -/
lemma archDegree_def (K : IntermediateField ℚ ℂ) :
    archDegree K = by classical exact if ∀ x : K, (x : ℂ).im = 0 then 1 else 2 := by
  rfl

/-- `Papers.arxiv_2109_10136.archDegree K = 1` if and only if every element of $K$ is real. -/
theorem archDegree_eq_one_iff (K : IntermediateField ℚ ℂ) :
    archDegree K = 1 ↔ ∀ x : K, (x : ℂ).im = 0 := by
  classical
  rw [archDegree_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- `Papers.arxiv_2109_10136.archDegree K = 2` if and only if $K$ contains an element with
nonzero imaginary part. -/
theorem archDegree_eq_two_iff (K : IntermediateField ℚ ℂ) :
    archDegree K = 2 ↔ ∃ x : K, (x : ℂ).im ≠ 0 := by
  classical
  rw [archDegree_def]
  split_ifs with h
  · refine iff_of_false (by decide) ?_
    push Not
    exact h
  · refine iff_of_true rfl ?_
    push Not at h
    exact h

/-- The local archimedean degree of any subfield $K \subset \mathbb{C}$ is at least $1$. -/
theorem one_le_archDegree (K : IntermediateField ℚ ℂ) : 1 ≤ archDegree K := by
  rw [archDegree_def]
  split_ifs <;> decide

/-- The prime subfield $\mathbb{Q} \subset \mathbb{C}$ has archimedean degree $1$. -/
@[simp]
theorem archDegree_bot : archDegree (⊥ : IntermediateField ℚ ℂ) = 1 := by
  rw [archDegree_eq_one_iff]
  rintro ⟨x, hx⟩
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hx
  simp

/-! ### Linear Algebra and Number-Field Helpers -/

private lemma exists_pos_nat_mul_matrix_isIntegral {K : IntermediateField ℚ ℂ}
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
    rw [hk, Nat.cast_mul]
    ring
  rw [hmul]
  refine IsIntegral.mul (isIntegral_natCast k) ?_
  simpa [nsmul_eq_mul] using Algebra.isIntegral_natDenominator_smul (A i r)

private lemma linearIndependent_transpose_of_span {K : IntermediateField ℚ ℂ} {p d : ℕ}
    {θ : Fin (p + 1) → ℂ} (V : Submodule K ℂ) (hV : V = Submodule.span K (Set.range θ))
    (b : Module.Basis (Fin d) K V) (A : Matrix (Fin (p + 1)) (Fin d) K)
    (hA : ∀ i r, A i r = b.repr ⟨θ i, hV ▸ Submodule.subset_span ⟨i, rfl⟩⟩ r) :
    LinearIndependent K A.transpose.row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc s
  let φ : V →ₗ[K] K := b.constr K c
  let θV : Fin (p + 1) → V := fun i ↦ ⟨θ i, hV ▸ Submodule.subset_span ⟨i, rfl⟩⟩
  have hφ_θ : ∀ i : Fin (p + 1), φ (θV i) = 0 := by
    intro i
    have hsum : θV i = ∑ r : Fin d, A i r • b r := by
      simpa only [hA i] using (b.sum_repr (θV i)).symm
    have hci := congr_fun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, Matrix.transpose_apply,
      smul_eq_mul, Pi.zero_apply] at hci
    calc φ (θV i) = φ (∑ r : Fin d, A i r • b r) := by rw [hsum]
      _ = ∑ r : Fin d, A i r * c r := by simp [φ, map_sum, map_smul, smul_eq_mul]
      _ = ∑ r : Fin d, c r * A i r := Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
      _ = 0 := hci
  have hspan_top : Submodule.span K (Set.range θV) = ⊤ := by
    refine Submodule.map_injective_of_injective V.injective_subtype ?_
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    exact hV.symm
  have hker : LinearMap.ker φ = ⊤ := by
    rw [eq_top_iff, ← hspan_top, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hφ_θ i
  have hbs : b s ∈ LinearMap.ker φ := hker ▸ Submodule.mem_top
  simpa [φ] using hbs

private lemma exists_submatrix_det_ne_zero_of_linearIndependent_row {K : Type*} [Field K]
    {d m : ℕ} (B : Matrix (Fin d) (Fin m) K) (hB : LinearIndependent K B.row) :
    ∃ σ : Fin d → Fin m, (B.submatrix id σ).det ≠ 0 := by
  classical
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
  have hC_col : C.col = bc ∘ e := by
    ext s r
    exact congr_fun (hσ s) r
  have hC_li : LinearIndependent K C.col := by
    rw [hC_col]
    exact bc.linearIndependent.comp e e.injective
  have hC_unit : IsUnit C := Matrix.linearIndependent_col_iff_isUnit.mp hC_li
  exact ((Matrix.isUnit_iff_isUnit_det C).mp hC_unit).ne_zero

private lemma det_updateRow_basis_combination {d : ℕ} (hd : 0 < d)
    (W : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) :
    (W.updateRow ⟨0, hd⟩ (fun s ↦ ∑ r : Fin d, v r * W r s)).det = v ⟨0, hd⟩ * W.det := by
  have hrow : (fun s : Fin d ↦ ∑ r : Fin d, v r * W r s) = ∑ r : Fin d, v r • W r := by
    ext s
    simp [Finset.sum_apply, smul_eq_mul]
  rw [hrow, Matrix.det_updateRow_sum W ⟨0, hd⟩ v, smul_eq_mul]

private lemma norm_det_le_of_updateRow_bounds {d : ℕ}
    (W : Matrix (Fin d) (Fin d) ℂ) (r₀ : Fin d) {B₀ B₁ : ℝ} (hB₀ : 0 ≤ B₀)
    (hrow : ∀ s : Fin d, ‖W r₀ s‖ ≤ B₀) (hother : ∀ r s : Fin d, r ≠ r₀ → ‖W r s‖ ≤ B₁) :
    ‖W.det‖ ≤ (d.factorial : ℝ) * B₀ * B₁ ^ (d - 1) := by
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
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

private lemma norm_det_le_of_entry_bound {d : ℕ} (hd : 0 < d)
    (W : Matrix (Fin d) (Fin d) ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hW : ∀ r s : Fin d, ‖W r s‖ ≤ B) :
    ‖W.det‖ ≤ (d.factorial : ℝ) * B ^ d := by
  have h := norm_det_le_of_updateRow_bounds W ⟨0, hd⟩ hB (fun s ↦ hW ⟨0, hd⟩ s)
    (fun r s _ ↦ hW r s)
  have hpow : B * B ^ (d - 1) = B ^ d := by
    conv_rhs => rw [← Nat.sub_add_cancel hd]
    rw [pow_succ']
  rwa [mul_assoc, hpow] at h

private lemma embeddings_subset_card_archDegree (K : IntermediateField ℚ ℂ) :
    ∃ S : Finset (K →+* ℂ), S.card = archDegree K ∧
      ∀ φ ∈ S, ∀ x : K, ‖φ x‖ = ‖(x : ℂ)‖ := by
  classical
  let valEmb : K →+* ℂ := K.val
  let conjEmb : K →+* ℂ := NumberField.ComplexEmbedding.conjugate valEmb
  have hval : ∀ x : K, ‖valEmb x‖ = ‖(x : ℂ)‖ := fun _ ↦ rfl
  have hconj : ∀ x : K, ‖conjEmb x‖ = ‖(x : ℂ)‖ := fun x ↦ by
    change ‖(starRingEnd ℂ) (x : ℂ)‖ = ‖(x : ℂ)‖
    exact Complex.norm_conj (x : ℂ)
  by_cases hreal : ∀ x : K, (x : ℂ).im = 0
  · refine ⟨{valEmb}, ?_, fun φ hφ x ↦ ?_⟩
    · rw [Finset.card_singleton, (archDegree_eq_one_iff K).mpr hreal]
    · rw [Finset.mem_singleton.mp hφ]
      exact hval x
  · have hne : conjEmb ≠ valEmb := by
      intro heq
      apply hreal
      intro x
      have hx := RingHom.congr_fun heq x
      change (starRingEnd ℂ) (x : ℂ) = (x : ℂ) at hx
      exact Complex.conj_eq_iff_im.mp hx
    refine ⟨{valEmb, conjEmb}, ?_, fun φ hφ x ↦ ?_⟩
    · rw [Finset.card_pair hne.symm, (archDegree_eq_two_iff K).mpr]
      push Not at hreal
      exact hreal
    · rcases Finset.mem_insert.mp hφ with rfl | hφ'
      · exact hval x
      · rw [Finset.mem_singleton.mp hφ']
        exact hconj x

private lemma one_le_prod_norm_embeddings_of_isIntegral (K : IntermediateField ℚ ℂ)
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

private lemma false_of_eventually_rpow_neg_bound {Q : ℕ → ℝ}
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
  have hQn_gt1 : 1 < Q n := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hQn_ge)
  have hQn_gt : C₀ ^ (1 / (-exp)) < Q n :=
    lt_of_lt_of_le (by linarith [le_max_right (2 : ℝ) (C₀ ^ (1 / (-exp)) + 1)]) hQn_ge
  have hpow_gt : C₀ < (Q n) ^ (-exp) := by
    have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hC₀.le _) hQn_gt hneg_exp
    rw [← Real.rpow_mul hC₀.le] at h1
    have hmul1 : 1 / (-exp) * (-exp) = 1 := one_div_mul_cancel hneg_exp.ne'
    rwa [hmul1, Real.rpow_one] at h1
  have hneg_pow_lt : (Q n) ^ exp < C₀⁻¹ := by
    rw [← neg_neg exp, Real.rpow_neg (by linarith)]
    exact inv_strictAnti₀ hC₀ hpow_gt
  have hlt1 : C₀ * (Q n) ^ exp < 1 := by
    calc C₀ * (Q n) ^ exp < C₀ * C₀⁻¹ := mul_lt_mul_of_pos_left hneg_pow_lt hC₀
      _ = 1 := mul_inv_cancel₀ hC₀.ne'
  linarith

/-! ### Main Theorems: Siegel's Linear Independence Criterion -/


private lemma linearIndependent_transpose_mul_of_det_ne_zero {K : Type*} [Field K]
    {p d : ℕ} (A : Matrix (Fin (p + 1)) (Fin d) K) (L : Matrix (Fin (p + 1)) (Fin (p + 1)) K)
    (hAT : LinearIndependent K A.transpose.row) (hL : L.det ≠ 0) :
    LinearIndependent K (A.transpose * L).row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hvec : Matrix.vecMul c (A.transpose * L) = 0 := by
    funext j
    have hj := congr_fun hc j
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
  have hvecA : Matrix.vecMul (Matrix.vecMul c A.transpose) L = 0 := by
    simpa [Matrix.vecMul_vecMul] using hvec
  have hL_inj : Function.Injective L.vecMul :=
    Matrix.vecMul_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hL))
  have hAT_zero : Matrix.vecMul c A.transpose = 0 := hL_inj (by simpa using hvecA)
  refine Fintype.linearIndependent_iff.mp hAT c ?_
  funext i
  simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    congr_fun hAT_zero i

private lemma siegel_step_val_norm_le
    {K : IntermediateField ℚ ℂ} {p d : ℕ} (hd_pos : 0 < d)
    {θ : Fin (p + 1) → ℂ} (v : Fin d → ℂ) (hvr₀_ne : v ⟨0, hd_pos⟩ ≠ 0)
    (A : Matrix (Fin (p + 1)) (Fin d) K)
    (hθ_expand : ∀ i : Fin (p + 1), θ i = ∑ r : Fin d, ((A i r : K) : ℂ) * v r)
    (L : Matrix (Fin (p + 1)) (Fin (p + 1)) K) (σ : Fin d → Fin (p + 1))
    (Cmat : Matrix (Fin d) (Fin d) K)
    (hCmat_entry : ∀ r s, Cmat r s = ∑ i : Fin (p + 1), A i r * L i (σ s))
    {M : ℕ} {q C_entry τ ε : ℝ} (hq_pos : 0 < q)
    (hCmat_val : ∀ r s, ‖((Cmat r s : K) : ℂ)‖ ≤ C_entry * q ^ (1 + ε))
    (hform_n : ∀ j, ‖∑ i : Fin (p + 1), ((L i j : K) : ℂ) * θ i‖ ≤ q ^ (-τ + ε)) :
    ‖(((M : K) ^ d * Cmat.det : K) : ℂ)‖ ≤
      (M : ℝ) ^ d * ‖v ⟨0, hd_pos⟩‖⁻¹ * (d.factorial : ℝ) * C_entry ^ (d - 1) *
        q ^ ((d : ℝ) - 1 - τ + (d : ℝ) * ε) := by
  let r₀ : Fin d := ⟨0, hd_pos⟩
  let valEmb : K →+* ℂ := K.val
  let W : Matrix (Fin d) (Fin d) ℂ := Cmat.map valEmb
  let W' : Matrix (Fin d) (Fin d) ℂ := W.updateRow r₀ (fun s ↦ ∑ r : Fin d, v r * W r s)
  have hW'_det : W'.det = v r₀ * W.det := det_updateRow_basis_combination hd_pos W v
  have hW'_row0 : ∀ s : Fin d, ‖W' r₀ s‖ ≤ q ^ (-τ + ε) := by
    intro s
    have hrow_eq : W' r₀ s = ∑ i : Fin (p + 1), ((L i (σ s) : K) : ℂ) * θ i := by
      simp only [W', Matrix.updateRow_self]
      calc ∑ r : Fin d, v r * W r s
          = ∑ r : Fin d, v r * ∑ i : Fin (p + 1),
              ((A i r : K) : ℂ) * ((L i (σ s) : K) : ℂ) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have hWrs : W r s = ∑ i : Fin (p + 1),
                ((A i r : K) : ℂ) * ((L i (σ s) : K) : ℂ) := by
              change valEmb (Cmat r s) = _
              rw [hCmat_entry, map_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_mul]
              rfl
            rw [hWrs]
        _ = ∑ r : Fin d, ∑ i : Fin (p + 1),
              v r * (((A i r : K) : ℂ) * ((L i (σ s) : K) : ℂ)) := by
            refine Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _
        _ = ∑ i : Fin (p + 1),
              ∑ r : Fin d, v r * (((A i r : K) : ℂ) * ((L i (σ s) : K) : ℂ)) :=
            Finset.sum_comm
        _ = ∑ i : Fin (p + 1), ((L i (σ s) : K) : ℂ) * θ i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hθ_expand i, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            ring
    rw [hrow_eq]
    exact hform_n (σ s)
  have hW'_other : ∀ r s : Fin d, r ≠ r₀ → ‖W' r s‖ ≤ C_entry * q ^ (1 + ε) := by
    intro r s hr
    have hrw : W' r s = ((Cmat r s : K) : ℂ) := by simp [W', Matrix.updateRow_ne hr, W, valEmb]
    rw [hrw]
    exact hCmat_val r s
  have hrpow_form_nonneg : 0 ≤ q ^ (-τ + ε) := (Real.rpow_pos_of_pos hq_pos _).le
  have hrpow1_nonneg : 0 ≤ q ^ (1 + ε) := (Real.rpow_pos_of_pos hq_pos _).le
  have hW'_det_bd : ‖W'.det‖ ≤
      (d.factorial : ℝ) * q ^ (-τ + ε) * (C_entry * q ^ (1 + ε)) ^ (d - 1) :=
    norm_det_le_of_updateRow_bounds W' r₀ hrpow_form_nonneg hW'_row0 hW'_other
  have hΔ_eq : (((M : K) ^ d * Cmat.det : K) : ℂ) = (M : ℂ) ^ d * (v r₀)⁻¹ * W'.det := by
    have hval_Δ : (((M : K) ^ d * Cmat.det : K) : ℂ) = (M : ℂ) ^ d * W.det := by
      change valEmb ((M : K) ^ d * Cmat.det) = (M : ℂ) ^ d * (Cmat.map valEmb).det
      simp only [map_mul, map_pow, map_natCast, RingHom.map_det]
      rfl
    rw [hval_Δ, hW'_det, mul_assoc ((M : ℂ) ^ d), ← mul_assoc (v r₀)⁻¹ (v r₀) W.det,
      inv_mul_cancel₀ hvr₀_ne, one_mul]
  have hrpow_eq : q ^ (-τ + ε) * (q ^ (1 + ε)) ^ (d - 1) =
      q ^ ((d : ℝ) - 1 - τ + (d : ℝ) * ε) := by
    rw [← Real.rpow_natCast (q ^ (1 + ε)) (d - 1), ← Real.rpow_mul hq_pos.le,
      ← Real.rpow_add hq_pos, Nat.cast_sub hd_pos, Nat.cast_one]
    congr 1
    ring
  calc ‖(((M : K) ^ d * Cmat.det : K) : ℂ)‖ = (M : ℝ) ^ d * ‖v r₀‖⁻¹ * ‖W'.det‖ := by
        rw [hΔ_eq, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, norm_inv]
    _ ≤ (M : ℝ) ^ d * ‖v r₀‖⁻¹ *
          ((d.factorial : ℝ) * q ^ (-τ + ε) * (C_entry * q ^ (1 + ε)) ^ (d - 1)) :=
        mul_le_mul_of_nonneg_left hW'_det_bd (by positivity)
    _ = (M : ℝ) ^ d * ‖v r₀‖⁻¹ * (d.factorial : ℝ) * C_entry ^ (d - 1) *
          q ^ ((d : ℝ) - 1 - τ + (d : ℝ) * ε) := by
        rw [mul_pow, ← hrpow_eq]
        ring

private lemma siegel_criterion_step
    {K : IntermediateField ℚ ℂ} [NumberField K] {p d : ℕ} (hd_pos : 0 < d)
    {θ : Fin (p + 1) → ℂ} (v : Fin d → ℂ) (hvr₀_ne : v ⟨0, hd_pos⟩ ≠ 0)
    (A : Matrix (Fin (p + 1)) (Fin d) K)
    (hθ_expand : ∀ i : Fin (p + 1), θ i = ∑ r : Fin d, ((A i r : K) : ℂ) * v r)
    (hAT_li : LinearIndependent K A.transpose.row)
    {M : ℕ} (hM_pos : 0 < M) (hM_int : ∀ i r, IsIntegral ℤ ((M : K) * A i r))
    {S : Finset (K →+* ℂ)} (hS_card : S.card = archDegree K)
    (hS_norm : ∀ φ ∈ S, ∀ x : K, ‖φ x‖ = ‖(x : ℂ)‖)
    {M_A : ℝ} (hMA_pos : 0 < M_A)
    (hMA_ge : ∀ (φ : K →+* ℂ) (i : Fin (p + 1)) (r : Fin d), ‖φ (A i r)‖ ≤ M_A)
    {L : Matrix (Fin (p + 1)) (Fin (p + 1)) K}
    (hint : ∀ i j, IsIntegral ℤ (L i j)) (hdet : L.det ≠ 0)
    {q τ ε : ℝ} (hq_pos : 0 < q)
    (hhouse_n : ∀ i j, TauCeti.house ((L i j : K) : ℂ) ≤ q ^ (1 + ε))
    (hform_n : ∀ j, ‖∑ i : Fin (p + 1), ((L i j : K) : ℂ) * θ i‖ ≤ q ^ (-τ + ε)) :
    (1 : ℝ) ≤
      ((M : ℝ) ^ d * ‖v ⟨0, hd_pos⟩‖⁻¹ * (d.factorial : ℝ) *
          ((p + 1 : ℝ) * M_A) ^ (d - 1)) ^ (archDegree K) *
        ((M : ℝ) ^ d * (d.factorial : ℝ) * ((p + 1 : ℝ) * M_A) ^ d) ^
          (Module.finrank ℚ K - archDegree K) *
        q ^ ((Module.finrank ℚ K : ℝ) * d - (archDegree K : ℝ) * (τ + 1) +
          (Module.finrank ℚ K : ℝ) * d * ε) := by
  classical
  let C_entry : ℝ := (p + 1 : ℝ) * M_A
  have hC_entry_pos : 0 < C_entry := by positivity
  let C₁ : ℝ := (M : ℝ) ^ d * ‖v ⟨0, hd_pos⟩‖⁻¹ * (d.factorial : ℝ) * C_entry ^ (d - 1)
  let C₂ : ℝ := (M : ℝ) ^ d * (d.factorial : ℝ) * C_entry ^ d
  have hC₁_pos : 0 < C₁ := by
    have hvr₀_norm : 0 < ‖v ⟨0, hd_pos⟩‖ := norm_pos_iff.mpr hvr₀_ne
    have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hfact : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    positivity
  have hC₂_pos : 0 < C₂ := by
    have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hfact : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    positivity
  let hdeg : ℕ := Module.finrank ℚ K
  let karch : ℕ := archDegree K
  have hk_le_h : karch ≤ hdeg := by
    dsimp only [karch, hdeg]
    rw [← hS_card, ← NumberField.Embeddings.card K ℂ]
    exact Finset.card_le_univ S
  let Bmat : Matrix (Fin d) (Fin (p + 1)) K := A.transpose * L
  have hBmat_li : LinearIndependent K Bmat.row :=
    linearIndependent_transpose_mul_of_det_ne_zero A L hAT_li hdet
  obtain ⟨σ, hσ_det⟩ := exists_submatrix_det_ne_zero_of_linearIndependent_row Bmat hBmat_li
  let Cmat : Matrix (Fin d) (Fin d) K := Bmat.submatrix id σ
  have hCmat_entry : ∀ r s, Cmat r s = ∑ i : Fin (p + 1), A i r * L i (σ s) := fun r s ↦ by
    simp [Cmat, Bmat, Matrix.submatrix_apply, Matrix.mul_apply]
  let Δ : K := (M : K) ^ d * Cmat.det
  have hΔ_ne : Δ ≠ 0 := mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hM_pos.ne')) hσ_det
  have hΔ_int : IsIntegral ℤ Δ := by
    have hsmul : Δ = ((M : K) • Cmat).det := by
      dsimp only [Δ]
      rw [Matrix.det_smul, Fintype.card_fin]
    rw [hsmul, Matrix.det_apply]
    refine IsIntegral.sum _ fun π _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    refine IsIntegral.mul (isIntegral_intCast _) (IsIntegral.prod _ fun s _ ↦ ?_)
    simp only [Matrix.smul_apply, smul_eq_mul, hCmat_entry, Finset.mul_sum]
    refine IsIntegral.sum _ fun i _ ↦ ?_
    rw [← mul_assoc]
    exact (hM_int i (π s)).mul (hint i (σ s))
  have hL_house : ∀ (φ : K →+* ℂ) (i j), ‖φ (L i j)‖ ≤ q ^ (1 + ε) := by
    intro φ i j
    have h1 : ‖φ (L i j)‖ ≤ NumberField.house (L i j) :=
      NumberField.norm_embedding_le_house _ _
    have h2 : NumberField.house (L i j) = TauCeti.house ((L i j : K) : ℂ) := by
      rw [← IntermediateField.algebraMap_apply, TauCeti.house_map,
        TauCeti.house_eq_numberField_house]
    exact h1.trans (h2.symm ▸ hhouse_n i j)
  have hCmat_emb : ∀ (φ : K →+* ℂ) (r s), ‖φ (Cmat r s)‖ ≤ C_entry * q ^ (1 + ε) := by
    intro φ r s
    rw [hCmat_entry, map_sum]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : Fin (p + 1), ‖φ (A i r * L i (σ s))‖
        = ∑ i : Fin (p + 1), ‖φ (A i r)‖ * ‖φ (L i (σ s))‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, norm_mul]
      _ ≤ ∑ _i : Fin (p + 1), M_A * q ^ (1 + ε) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul (hMA_ge φ i r) (hL_house φ i (σ s)) (norm_nonneg _) hMA_pos.le
      _ = C_entry * q ^ (1 + ε) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [C_entry]
          push_cast
          ring
  have hrpow1_nonneg : 0 ≤ q ^ (1 + ε) := (Real.rpow_pos_of_pos hq_pos _).le
  have hΔ_all : ∀ φ : K →+* ℂ, ‖φ Δ‖ ≤ C₂ * q ^ ((d : ℝ) + (d : ℝ) * ε) := by
    intro φ
    have hφΔ : φ Δ = (M : ℂ) ^ d * (Cmat.map φ).det := by
      simp [Δ, map_mul, map_pow, RingHom.map_det]
    rw [hφΔ, norm_mul, norm_pow, Complex.norm_natCast]
    have hdet_bd : ‖(Cmat.map φ).det‖ ≤ (d.factorial : ℝ) * (C_entry * q ^ (1 + ε)) ^ d :=
      norm_det_le_of_entry_bound hd_pos (Cmat.map φ) (mul_nonneg hC_entry_pos.le hrpow1_nonneg)
        fun r s ↦ hCmat_emb φ r s
    have hrpow_eq : (q ^ (1 + ε)) ^ d = q ^ ((d : ℝ) + (d : ℝ) * ε) := by
      rw [← Real.rpow_natCast (q ^ (1 + ε)) d, ← Real.rpow_mul hq_pos.le]
      congr 1
      ring
    calc (M : ℝ) ^ d * ‖(Cmat.map φ).det‖
        ≤ (M : ℝ) ^ d * ((d.factorial : ℝ) * (C_entry * q ^ (1 + ε)) ^ d) :=
          mul_le_mul_of_nonneg_left hdet_bd (by positivity)
      _ = C₂ * q ^ ((d : ℝ) + (d : ℝ) * ε) := by
          rw [mul_pow, hrpow_eq]
          dsimp only [C₂]
          ring
  have hΔ_val : ‖(Δ : ℂ)‖ ≤ C₁ * q ^ ((d : ℝ) - 1 - τ + (d : ℝ) * ε) :=
    siegel_step_val_norm_le hd_pos v hvr₀_ne A hθ_expand L σ Cmat hCmat_entry hq_pos
      (fun r s ↦ hCmat_emb K.val r s) hform_n
  have hΔ_S : ∀ φ ∈ S, ‖φ Δ‖ ≤ C₁ * q ^ ((d : ℝ) - 1 - τ + (d : ℝ) * ε) := fun φ hφ ↦ by
    rw [hS_norm φ hφ Δ]
    exact hΔ_val
  have h1_le_prod : (1 : ℝ) ≤ ∏ φ : K →+* ℂ, ‖φ Δ‖ :=
    one_le_prod_norm_embeddings_of_isIntegral K hΔ_int hΔ_ne
  have hS_prod : ∏ φ ∈ S, ‖φ Δ‖ ≤ (C₁ * q ^ ((d : ℝ) - 1 - τ + (d : ℝ) * ε)) ^ karch := by
    dsimp only [karch]
    rw [← hS_card, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hΔ_S
  have hSc_prod : ∏ φ ∈ Finset.univ \ S, ‖φ Δ‖ ≤
      (C₂ * q ^ ((d : ℝ) + (d : ℝ) * ε)) ^ (hdeg - karch) := by
    have hcard_c : (Finset.univ \ S).card = hdeg - karch := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
        NumberField.Embeddings.card K ℂ, hS_card]
    rw [← hcard_c, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun φ _ ↦ hΔ_all φ
  have hrpow_combine : (q ^ ((d : ℝ) - 1 - τ + (d : ℝ) * ε)) ^ karch *
      (q ^ ((d : ℝ) + (d : ℝ) * ε)) ^ (hdeg - karch) =
      q ^ ((hdeg : ℝ) * d - (karch : ℝ) * (τ + 1) + (hdeg : ℝ) * d * ε) := by
    rw [← Real.rpow_natCast (q ^ ((d : ℝ) - 1 - τ + (d : ℝ) * ε)) karch,
      ← Real.rpow_natCast (q ^ ((d : ℝ) + (d : ℝ) * ε)) (hdeg - karch),
      ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hq_pos.le, ← Real.rpow_add hq_pos,
      Nat.cast_sub hk_le_h]
    congr 1
    ring
  calc (1 : ℝ) ≤ ∏ φ : K →+* ℂ, ‖φ Δ‖ := h1_le_prod
    _ = (∏ φ ∈ S, ‖φ Δ‖) * (∏ φ ∈ Finset.univ \ S, ‖φ Δ‖) :=
        (Finset.prod_mul_prod_compl S (fun φ ↦ ‖φ Δ‖)).symm
    _ ≤ (C₁ * q ^ ((d : ℝ) - 1 - τ + (d : ℝ) * ε)) ^ karch *
          (C₂ * q ^ ((d : ℝ) + (d : ℝ) * ε)) ^ (hdeg - karch) :=
        mul_le_mul hS_prod hSc_prod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
    _ = C₁ ^ karch * C₂ ^ (hdeg - karch) *
          q ^ ((hdeg : ℝ) * d - (karch : ℝ) * (τ + 1) + (hdeg : ℝ) * d * ε) := by
        rw [mul_pow, mul_pow, ← hrpow_combine]
        ring

private lemma siegel_criterion_core
    {K : IntermediateField ℚ ℂ} [NumberField K] {p d : ℕ} (hd_pos : 0 < d)
    {θ : Fin (p + 1) → ℂ} (v : Fin d → ℂ) (hvr₀_ne : v ⟨0, hd_pos⟩ ≠ 0)
    (A : Matrix (Fin (p + 1)) (Fin d) K)
    (hθ_expand : ∀ i : Fin (p + 1), θ i = ∑ r : Fin d, ((A i r : K) : ℂ) * v r)
    (hAT_li : LinearIndependent K A.transpose.row)
    {τ : ℝ} (hτ : 0 < τ)
    {Q : ℕ → ℝ} (hQ : Filter.Tendsto Q Filter.atTop Filter.atTop)
    {Nset : Set ℕ} (hNinf : Nset.Infinite)
    {L : ℕ → Matrix (Fin (p + 1)) (Fin (p + 1)) K}
    (hint : ∀ n ∈ Nset, ∀ i j, IsIntegral ℤ (L n i j))
    (hdet : ∀ n ∈ Nset, (L n).det ≠ 0)
    (hhouse : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset,
      ∀ i j, TauCeti.house ((L n i j : K) : ℂ) ≤ (Q n) ^ (1 + ε))
    (hform : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset,
      ∀ j, ‖∑ i : Fin (p + 1), ((L n i j : K) : ℂ) * θ i‖ ≤ (Q n) ^ (-τ + ε)) :
    ((archDegree K : ℝ) / (Module.finrank ℚ K : ℝ)) * (τ + 1) ≤ (d : ℝ) := by
  classical
  let r₀ : Fin d := ⟨0, hd_pos⟩
  obtain ⟨M, hM_pos, hM_int⟩ := exists_pos_nat_mul_matrix_isIntegral A
  obtain ⟨S, hS_card, hS_norm⟩ := embeddings_subset_card_archDegree K
  let hdeg : ℕ := Module.finrank ℚ K
  let karch : ℕ := archDegree K
  have hh_pos : 0 < hdeg := Module.finrank_pos
  let M_A : ℝ := 1 + ∑ i : Fin (p + 1), ∑ r : Fin d, NumberField.house (A i r)
  have hMA_pos : 0 < M_A := by
    have hnonneg : 0 ≤ ∑ i : Fin (p + 1), ∑ r : Fin d, NumberField.house (A i r) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ NumberField.house_nonneg _
    dsimp only [M_A]
    linarith
  have hMA_ge : ∀ (φ : K →+* ℂ) (i : Fin (p + 1)) (r : Fin d), ‖φ (A i r)‖ ≤ M_A := by
    intro φ i r
    have h1 : ‖φ (A i r)‖ ≤ NumberField.house (A i r) := NumberField.norm_embedding_le_house _ _
    have h2 : NumberField.house (A i r) ≤ ∑ r' : Fin d, NumberField.house (A i r') :=
      Finset.single_le_sum (f := fun r' ↦ NumberField.house (A i r'))
        (fun r' _ ↦ NumberField.house_nonneg _) (Finset.mem_univ r)
    have h3 : ∑ r' : Fin d, NumberField.house (A i r') ≤
        ∑ i' : Fin (p + 1), ∑ r' : Fin d, NumberField.house (A i' r') :=
      Finset.single_le_sum (f := fun i' ↦ ∑ r' : Fin d, NumberField.house (A i' r'))
        (fun i' _ ↦ Finset.sum_nonneg fun r' _ ↦ NumberField.house_nonneg _) (Finset.mem_univ i)
    dsimp only [M_A]
    linarith
  let C_entry : ℝ := (p + 1 : ℝ) * M_A
  have hC_entry_pos : 0 < C_entry := by positivity
  let C₁ : ℝ := (M : ℝ) ^ d * ‖v r₀‖⁻¹ * (d.factorial : ℝ) * C_entry ^ (d - 1)
  let C₂ : ℝ := (M : ℝ) ^ d * (d.factorial : ℝ) * C_entry ^ d
  have hC₁_pos : 0 < C₁ := by
    have hvr₀_norm : 0 < ‖v r₀‖ := norm_pos_iff.mpr hvr₀_ne
    have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hfact : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    positivity
  have hC₂_pos : 0 < C₂ := by
    have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hfact : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    positivity
  let C₀ : ℝ := C₁ ^ karch * C₂ ^ (hdeg - karch)
  have hC₀_pos : 0 < C₀ := mul_pos (pow_pos hC₁_pos _) (pow_pos hC₂_pos _)
  by_contra hlt
  push Not at hlt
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
  have hε_le : ε ≤ (-b_exp) / (2 * ((hdeg : ℝ) * (d : ℝ))) := min_le_left _ _
  have hexp_neg : b_exp + (hdeg : ℝ) * (d : ℝ) * ε < 0 := by
    have h1 : (hdeg : ℝ) * (d : ℝ) * ε ≤ (-b_exp) / 2 := by
      calc (hdeg : ℝ) * (d : ℝ) * ε
          ≤ (hdeg : ℝ) * (d : ℝ) * ((-b_exp) / (2 * ((hdeg : ℝ) * (d : ℝ)))) :=
            mul_le_mul_of_nonneg_left hε_le ha_pos.le
        _ = (-b_exp) / 2 := by
            field_simp [ha_pos.ne']
    linarith
  refine false_of_eventually_rpow_neg_bound hQ hNinf hC₀_pos hexp_neg ?_
  have hQ_pos : ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset, 1 ≤ Q n :=
    Filter.eventually_inf_principal.mpr ((hQ.eventually_ge_atTop 1).mono fun _ h _ ↦ h)
  filter_upwards [Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun _ hn ↦ hn),
    hQ_pos, hhouse ε hε, hform ε hε] with n hnN hQn1 hhouse_n hform_n
  exact siegel_criterion_step hd_pos v hvr₀_ne A hθ_expand hAT_li hM_pos hM_int hS_card hS_norm
    hMA_pos hMA_ge (hint n hnN) (hdet n hnN) (lt_of_lt_of_le zero_lt_one hQn1) hhouse_n hform_n

/-- **Siegel's linear independence criterion** for complex tuples over a number field
$K \subset \mathbb{C}$: if a family of invertible integral-coefficient matrices over $K$ produces
linear forms in $\theta_0, \dots, \theta_p$ decaying like $Q_n^{-\tau + o(1)}$ with houses growing
at most $Q_n^{1 + o(1)}$ along an infinite subset $\mathcal{N} \subset \mathbb{N}$, then
$\dim_K \mathrm{Span}_K(\theta_0, \dots, \theta_p) \ge
\frac{[K_\infty : \mathbb{R}]}{[K : \mathbb{Q}]}(\tau + 1)$. -/
theorem siegel_linear_independence_criterion
    {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] {p : ℕ}
    {θ : Fin (p + 1) → ℂ} (hθ : ∃ i, θ i ≠ 0)
    {τ : ℝ} (hτ : 0 < τ)
    {Q : ℕ → ℝ} (hQ : Filter.Tendsto Q Filter.atTop Filter.atTop)
    {Nset : Set ℕ} (hNinf : Nset.Infinite)
    {L : ℕ → Matrix (Fin (p + 1)) (Fin (p + 1)) K}
    (hint : ∀ n ∈ Nset, ∀ i j, IsIntegral ℤ (L n i j))
    (hdet : ∀ n ∈ Nset, (L n).det ≠ 0)
    (hhouse : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset,
      ∀ i j, TauCeti.house ((L n i j : K) : ℂ) ≤ (Q n) ^ (1 + ε))
    (hform : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset,
      ∀ j, ‖∑ i : Fin (p + 1), ((L n i j : K) : ℂ) * θ i‖ ≤ (Q n) ^ (-τ + ε)) :
    ((archDegree K : ℝ) / (Module.finrank ℚ K : ℝ)) * (τ + 1) ≤
      (Module.finrank K (Submodule.span K (Set.range θ)) : ℝ) := by
  classical
  have : NumberField K := ⟨⟩
  let V : Submodule K ℂ := Submodule.span K (Set.range θ)
  have hV_fin : Module.Finite K V := FiniteDimensional.span_of_finite K (Set.finite_range θ)
  let d : ℕ := Module.finrank K V
  have hd_pos : 0 < d := by
    obtain ⟨i₀, hi₀⟩ := hθ
    have hmem : (⟨θ i₀, Submodule.subset_span ⟨i₀, rfl⟩⟩ : V) ≠ 0 := fun h0 ↦
      hi₀ (congr_arg Subtype.val h0)
    have : Nontrivial V := ⟨⟨⟨θ i₀, Submodule.subset_span ⟨i₀, rfl⟩⟩, 0, hmem⟩⟩
    exact Module.finrank_pos
  let b : Module.Basis (Fin d) K V := Module.finBasis K V
  let v : Fin d → ℂ := fun r ↦ (b r : ℂ)
  have hvr₀_ne : v ⟨0, hd_pos⟩ ≠ 0 := fun h0 ↦
    b.ne_zero ⟨0, hd_pos⟩ (Subtype.ext h0)
  let A : Matrix (Fin (p + 1)) (Fin d) K := fun i r ↦
    b.repr ⟨θ i, Submodule.subset_span ⟨i, rfl⟩⟩ r
  have hθ_expand : ∀ i : Fin (p + 1), θ i = ∑ r : Fin d, ((A i r : K) : ℂ) * v r := by
    intro i
    calc θ i = ((⟨θ i, Submodule.subset_span ⟨i, rfl⟩⟩ : V) : ℂ) := rfl
      _ = ((∑ r : Fin d, b.repr ⟨θ i, Submodule.subset_span ⟨i, rfl⟩⟩ r • b r : V) : ℂ) :=
          congr_arg Subtype.val (b.sum_repr ⟨θ i, Submodule.subset_span ⟨i, rfl⟩⟩).symm
      _ = ∑ r : Fin d, ((A i r : K) : ℂ) * v r := by
          simp only [Submodule.coe_sum, SetLike.val_smul, Algebra.smul_def,
            IntermediateField.algebraMap_apply]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [mul_comm]
  have hAT_li : LinearIndependent K A.transpose.row :=
    linearIndependent_transpose_of_span V rfl b A fun _ _ ↦ rfl
  exact siegel_criterion_core hd_pos v hvr₀_ne A hθ_expand hAT_li hτ hQ hNinf hint hdet hhouse
    hform

/-- Exponential specialization of `Papers.arxiv_2109_10136.siegel_linear_independence_criterion`
with $Q_n = \beta^n$ and $\tau = -\log \alpha / \log \beta$ for $0 < \alpha < 1 < \beta$. -/
theorem siegel_linear_independence_criterion_exp
    {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] {p : ℕ}
    {θ : Fin (p + 1) → ℂ} (hθ : ∃ i, θ i ≠ 0)
    {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : 1 < β)
    {Nset : Set ℕ} (hNinf : Nset.Infinite)
    {L : ℕ → Matrix (Fin (p + 1)) (Fin (p + 1)) K}
    (hint : ∀ n ∈ Nset, ∀ i j, IsIntegral ℤ (L n i j))
    (hdet : ∀ n ∈ Nset, (L n).det ≠ 0)
    (hhouse : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset,
      ∀ i j, TauCeti.house ((L n i j : K) : ℂ) ≤ β ^ ((1 + ε) * n))
    (hform : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset,
      ∀ j, ‖∑ i : Fin (p + 1), ((L n i j : K) : ℂ) * θ i‖ ≤ α ^ ((1 - ε) * n)) :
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
      ∀ i j, TauCeti.house ((L n i j : K) : ℂ) ≤ (β ^ n) ^ (1 + ε) := by
    intro ε hε
    filter_upwards [hhouse ε hε] with n hn i j
    refine (hn i j).trans_eq ?_
    rw [← Real.rpow_natCast β n, ← Real.rpow_mul hβ₀.le, mul_comm (n : ℝ) (1 + ε)]
  have hform' : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset,
      ∀ j, ‖∑ i : Fin (p + 1), ((L n i j : K) : ℂ) * θ i‖ ≤ (β ^ n) ^ (-τ + ε) := by
    intro ε hε
    have hε' : 0 < ε / τ := div_pos hε hτ
    filter_upwards [hform (ε / τ) hε'] with n hn j
    refine (hn j).trans_eq ?_
    have hlogα_eq : Real.log α = -τ * Real.log β := by
      dsimp only [τ]
      field_simp [hlogβ_pos.ne']
    rw [Real.rpow_def_of_pos hα₀, ← Real.rpow_natCast β n,
      Real.rpow_def_of_pos (Real.rpow_pos_of_pos hβ₀ _), Real.log_rpow hβ₀]
    congr 1
    rw [hlogα_eq]
    field_simp [hτ.ne']
    ring
  have hcrit := siegel_linear_independence_criterion hθ hτ hQ hNinf hint hdet hhouse' hform'
  rwa [show τ + 1 = 1 - Real.log α / Real.log β by dsimp only [τ]; ring] at hcrit

/-- Rational specialization of
`Papers.arxiv_2109_10136.siegel_linear_independence_criterion_exp` for real tuples and integer
coefficient matrices. -/
theorem siegel_linear_independence_criterion_rat
    {p : ℕ} {θ : Fin (p + 1) → ℝ} (hθ : ∃ i, θ i ≠ 0)
    {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : 1 < β)
    {Nset : Set ℕ} (hNinf : Nset.Infinite)
    {L : ℕ → Matrix (Fin (p + 1)) (Fin (p + 1)) ℤ}
    (hdet : ∀ n ∈ Nset, (L n).det ≠ 0)
    (hhouse : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset,
      ∀ i j, |(L n i j : ℝ)| ≤ β ^ ((1 + ε) * n))
    (hform : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset,
      ∀ j, |∑ i : Fin (p + 1), (L n i j : ℝ) * θ i| ≤ α ^ ((1 - ε) * n)) :
    1 - Real.log α / Real.log β ≤
      (Module.finrank ℚ (Submodule.span ℚ (Set.range θ)) : ℝ) := by
  let K : IntermediateField ℚ ℂ := ⊥
  have : FiniteDimensional ℚ K :=
    LinearEquiv.finiteDimensional (IntermediateField.botEquiv ℚ ℂ).symm.toLinearEquiv
  let θC : Fin (p + 1) → ℂ := fun i ↦ (θ i : ℂ)
  have hθC : ∃ i, θC i ≠ 0 := by
    obtain ⟨i, hi⟩ := hθ
    exact ⟨i, Complex.ofReal_ne_zero.mpr hi⟩
  let LK : ℕ → Matrix (Fin (p + 1)) (Fin (p + 1)) K := fun n ↦ (L n).map (Int.castRingHom K)
  have hint : ∀ n ∈ Nset, ∀ i j, IsIntegral ℤ (LK n i j) := fun _ _ _ _ ↦ isIntegral_intCast _
  have hdetK : ∀ n ∈ Nset, (LK n).det ≠ 0 := by
    intro n hn
    have hdet_eq : (LK n).det = ((L n).det : K) := by
      simpa [LK] using ((Int.castRingHom K).map_det (L n)).symm
    rw [hdet_eq]
    exact Int.cast_ne_zero.mpr (hdet n hn)
  have hhouseK : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset,
      ∀ i j, TauCeti.house ((LK n i j : K) : ℂ) ≤ β ^ ((1 + ε) * n) := by
    intro ε hε
    filter_upwards [hhouse ε hε] with n hn i j
    have hcoe : ((LK n i j : K) : ℂ) = ((L n i j : ℤ) : ℂ) := by
      simp [LK]
    rw [hcoe, TauCeti.house_intCast]
    exact hn i j
  have hformK : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset,
      ∀ j, ‖∑ i : Fin (p + 1), ((LK n i j : K) : ℂ) * θC i‖ ≤ α ^ ((1 - ε) * n) := by
    intro ε hε
    filter_upwards [hform ε hε] with n hn j
    have hsum : ∑ i : Fin (p + 1), ((LK n i j : K) : ℂ) * θC i =
        ((∑ i : Fin (p + 1), (L n i j : ℝ) * θ i : ℝ) : ℂ) := by
      push_cast [LK, θC]
      rfl
    rw [hsum, Complex.norm_real, Real.norm_eq_abs]
    exact hn j
  have hcrit := siegel_linear_independence_criterion_exp hθC hα₀ hα₁ hβ hNinf hint hdetK
    hhouseK hformK
  have harch : archDegree K = 1 := archDegree_bot
  have hfinK : Module.finrank ℚ K = 1 := by
    rw [(IntermediateField.botEquiv ℚ ℂ).toLinearEquiv.finrank_eq, Module.finrank_self]
  have hspan_eq : Module.finrank K (Submodule.span K (Set.range θC)) =
      Module.finrank ℚ (Submodule.span ℚ (Set.range θ)) := by
    let VQ : Submodule ℚ ℂ := Submodule.span ℚ (Set.range θC)
    let VK : Submodule K ℂ := Submodule.span K (Set.range θC)
    have hres : VK.restrictScalars ℚ = VQ := by
      apply le_antisymm
      · intro x hx
        change x ∈ VK at hx
        induction hx using Submodule.span_induction with
        | mem y hy => exact Submodule.subset_span hy
        | zero => exact VQ.zero_mem
        | add _ _ _ _ hx hy => exact VQ.add_mem hx hy
        | smul c y _ hy =>
          obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp c.2
          have hsmul : c • y = q • y := by
            rw [Algebra.smul_def, IntermediateField.algebraMap_apply, ← hq, Rat.smul_def]
            rfl
          rw [hsmul]
          exact VQ.smul_mem q hy
      · rw [Submodule.span_le]
        intro y hy
        exact Submodule.subset_span hy
    have hmul := Module.finrank_mul_finrank ℚ K VK
    rw [hfinK, one_mul] at hmul
    have hVK_res : Module.finrank ℚ VK = Module.finrank ℚ (VK.restrictScalars ℚ) := rfl
    have hmap : VQ = Submodule.map ((Algebra.linearMap ℝ ℂ).restrictScalars ℚ)
        (Submodule.span ℚ (Set.range θ)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    have hinj : Function.Injective ((Algebra.linearMap ℝ ℂ).restrictScalars ℚ) :=
      Complex.ofReal_injective
    have hequiv := Submodule.equivMapOfInjective
      ((Algebra.linearMap ℝ ℂ).restrictScalars ℚ) hinj (Submodule.span ℚ (Set.range θ))
    change Module.finrank K VK = Module.finrank ℚ (Submodule.span ℚ (Set.range θ))
    rw [hmul, hVK_res, hres, hmap, hequiv.finrank_eq]
  rw [harch, hfinK, hspan_eq] at hcrit
  simpa only [Nat.cast_one, div_one, one_mul] using hcrit

end Papers.arxiv_2109_10136
