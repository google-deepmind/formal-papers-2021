module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erich Cavalcanti, "Feynman Amplitudes in Periodically Compactified Spaces -- Spin 0",
arXiv:2105.14425 (v2), https://arxiv.org/abs/2105.14425, DOI: 10.1103/PhysRevD.104.085019.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2105_14425.AmplitudeDefs
public import Papers.arxiv_2105_14425.JacobiTheta
public import Papers.arxiv_2105_14425.ProperTimeIntegrals

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Papers.arxiv_2105_14425.SymanzikTrees
import Papers.arxiv_2105_14425.SymanzikTwoTrees

/-!
# Near-Bulk Jacobi-Resummed Parametric Representation

Mathematical results of Section 4 (``) of `arXiv:2105.14425v2` prior to
sectorization for spin-0 Feynman amplitudes on `ℝ^{D - d} × ∏_{α=1}^d S^1_{L_α}`, proved under
standard Lean axioms (sectorization and Bessel-K proper-time integration are proved in
`NearBulkSectorized.lean`):

1. **Jacobi theta modular transformation (``)**: absolute summability of the
   winding-mode lattice series, pointwise identity
   `(compactifiedSimplifiedIntegrand ... u : ℂ) = nearBulkIntegrand ... u` on `(0, ∞)^{L + n}`,
   vanishing imaginary part, and amplitude identity
   `(compactifiedSimplifiedAmplitude ... : ℂ) = nearBulkAmplitude ...`.
2. **Bulk `L_α → ∞` zero-mode recovery**: decomposition into the `(Dnc + d)`-dimensional bulk
   Schwinger integrand plus nonzero winding modes, and pointwise convergence to
   `bulkSchwingerIntegrand` as the compactification radii diverge (`R → ∞`).

## Main declarations

- `Papers.arxiv_2105_14425.summable_norm_nearBulk_series`,
  `Papers.arxiv_2105_14425.summable_nearBulk_series`
- `Papers.arxiv_2105_14425.compactifiedSimplifiedIntegrand_eq_nearBulkIntegrand`,
  `Papers.arxiv_2105_14425.nearBulkIntegrand_im_eq_zero`,
  `Papers.arxiv_2105_14425.compactifiedSimplifiedAmplitude_eq_nearBulkAmplitude`
- `Papers.arxiv_2105_14425.nearBulkIntegrand_eq_bulk_add_nonzero_series`,
  `Papers.arxiv_2105_14425.tendsto_nearBulkIntegrand_atTop_of_tendsto_matsubaraFreq`,
  `Papers.arxiv_2105_14425.tendsto_nearBulkIntegrand_atTop`

## Source correspondence

`CompactifiedParametricRepresentation.tex` (`arXiv:2105.14425v2`):
- Section 4 (``), Eqs. (508)–(569), ``:
  `summable_nearBulk_series`, `compactifiedSimplifiedIntegrand_eq_nearBulkIntegrand`,
  `compactifiedSimplifiedAmplitude_eq_nearBulkAmplitude`.
- Section 4, lines 584–591 (bulk `L_α → ∞` zero-mode limit):
  `nearBulkIntegrand_eq_bulk_add_nonzero_series`, `tendsto_nearBulkIntegrand_atTop`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2105_14425

/-! ### 1. Jacobi Theta Modular Transformation (``) -/

private def nearBulkModeFactor {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (Lα : ℝ) (npα : Fin n → ℤ) (u : Fin (L + n) → ℝ) (a : Fin L → ℤ) : ℂ :=
  Complex.exp
    (- (((Lα ^ 2 / (4 * symanzikU G u) *
          dotProduct (fun ℓ ↦ (a ℓ : ℝ))
            (adjugateLoopMatrix G u *ᵥ fun ℓ ↦ (a ℓ : ℝ))) : ℝ) : ℂ) +
      (2 * Real.pi * Complex.I / (symanzikU G u : ℂ)) *
        ((dotProduct (fun ℓ ↦ (a ℓ : ℝ))
            (adjugateLoopMatrix G u *ᵥ loopLinearVec G u (fun v ↦ (npα v : ℝ))) : ℝ) : ℂ))

private def nearBulkSeriesTerm {d n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (Llen : Fin d → ℝ) (np : Fin d → Fin n → ℤ) (u : Fin (L + n) → ℝ)
    (w : Fin d → Fin L → ℤ) : ℂ :=
  Complex.exp
    (- ((∑ α : Fin d, (Llen α) ^ 2 / (4 * symanzikU G u) *
          dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
            (adjugateLoopMatrix G u *ᵥ fun ℓ ↦ (w α ℓ : ℝ)) : ℝ) : ℂ) +
      (2 * Real.pi * Complex.I / (symanzikU G u : ℂ)) *
        ((∑ α : Fin d,
          dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
            (adjugateLoopMatrix G u *ᵥ
              loopLinearVec G u (fun v ↦ (np α v : ℝ))) : ℝ) : ℂ))

private lemma prod_nearBulkModeFactor_eq {d n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (Llen : Fin d → ℝ) (np : Fin d → Fin n → ℤ) (u : Fin (L + n) → ℝ)
    (w : Fin d → Fin L → ℤ) :
    (∏ α : Fin d, nearBulkModeFactor G (Llen α) (np α) u (w α)) =
      nearBulkSeriesTerm G Llen np u w := by
  simp only [nearBulkModeFactor, nearBulkSeriesTerm, ← Complex.exp_sum]
  congr 1
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    ← Complex.ofReal_sum, ← Complex.ofReal_sum]

private lemma summable_norm_and_tsum_prod_pi {d : ℕ} {ι : Type*}
    (f : Fin d → ι → ℂ) (hf : ∀ α, Summable fun a ↦ ‖f α a‖) :
    (Summable fun w : Fin d → ι ↦ ‖∏ α : Fin d, f α (w α)‖) ∧
      (∑' w : Fin d → ι, ∏ α : Fin d, f α (w α)) = ∏ α : Fin d, ∑' a : ι, f α a := by
  induction d with
  | zero =>
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    rw [tsum_fintype]
    simp [Finset.univ_unique]
  | succ d ih =>
    obtain ⟨htail_norm, htail_eq⟩ := ih (fun j ↦ f j.succ) (fun j ↦ hf j.succ)
    have hf0 : Summable fun a ↦ ‖f 0 a‖ := hf 0
    let e : (ι × (Fin d → ι)) ≃ (Fin (d + 1) → ι) := Fin.consEquiv (fun _ ↦ ι)
    have hprod_eq (p : ι × (Fin d → ι)) :
        (∏ α : Fin (d + 1), f α (e p α)) =
          f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j) := by
      rw [Fin.prod_univ_succ]
      simp [e]
    have hnorm_prod : Summable fun p : ι × (Fin d → ι) ↦
        ‖f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j)‖ :=
      (summable_mul_of_summable_norm
        (f := fun a ↦ ‖f 0 a‖) (g := fun g' ↦ ‖∏ j : Fin d, f j.succ (g' j)‖)
        (by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hf0)
        (by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using htail_norm)).congr
        fun p ↦ (norm_mul _ _).symm
    have hsum_norm : Summable fun w : Fin (d + 1) → ι ↦
        ‖∏ α : Fin (d + 1), f α (w α)‖ := by
      refine e.summable_iff.mp ?_
      refine hnorm_prod.congr fun p ↦ ?_
      dsimp only [Function.comp_apply]
      rw [hprod_eq]
    refine ⟨hsum_norm, ?_⟩
    rw [← e.tsum_eq]
    simp_rw [hprod_eq]
    rw [← tsum_mul_tsum_of_summable_norm hf0 htail_norm, htail_eq, Fin.prod_univ_succ]

private lemma nearBulkModeFactor_eq_inv_quad {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    (Lα : ℝ) (npα : Fin n → ℤ) {u : Fin (L + n) → ℝ} (hu : u ∈ posOrthant (L + n))
    (a : Fin L → ℤ) :
    nearBulkModeFactor G Lα npα u a =
      Complex.exp
        (-((Lα ^ 2 / 4 : ℝ) : ℂ) *
            (dotProduct (fun ℓ ↦ (a ℓ : ℝ))
              ((loopMatrix G u)⁻¹ *ᵥ fun ℓ ↦ (a ℓ : ℝ)) : ℝ) +
          2 * Real.pi * Complex.I *
            (dotProduct (fun ℓ ↦ (a ℓ : ℝ))
              ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (npα v : ℝ))) : ℝ)) := by
  have hu' : ∀ i, 0 < u i := mem_posOrthant.mp hu
  have hconn : (spanningTreeFinset G).Nonempty :=
    ⟨trailingTreeEdges n L, (isTrailingSpanningTree_iff G).mp hT⟩
  have hU_ne : symanzikU G u ≠ 0 := (symanzikU_pos G hconn hu').ne'
  have hU_c : (symanzikU G u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hU_ne
  rw [nearBulkModeFactor, adjugateLoopMatrix_eq_symanzikU_smul_inv G hT hu']
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  push_cast
  field_simp [hU_c]

private lemma norm_nearBulkModeFactor {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    (Lα : ℝ) (npα : Fin n → ℤ) {u : Fin (L + n) → ℝ} (hu : u ∈ posOrthant (L + n))
    (a : Fin L → ℤ) :
    ‖nearBulkModeFactor G Lα npα u a‖ =
      Real.exp (-(Lα ^ 2 / 4) *
        dotProduct (fun ℓ ↦ (a ℓ : ℝ))
          ((loopMatrix G u)⁻¹ *ᵥ fun ℓ ↦ (a ℓ : ℝ))) := by
  rw [nearBulkModeFactor_eq_inv_quad G hT Lα npα hu a, Complex.norm_exp]
  congr 1
  have hsplit :
      (-((Lα ^ 2 / 4 : ℝ) : ℂ) *
          (dotProduct (fun ℓ ↦ (a ℓ : ℝ))
            ((loopMatrix G u)⁻¹ *ᵥ fun ℓ ↦ (a ℓ : ℝ)) : ℝ) +
        2 * Real.pi * Complex.I *
          (dotProduct (fun ℓ ↦ (a ℓ : ℝ))
            ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (npα v : ℝ))) : ℝ)) =
      ((-(Lα ^ 2 / 4) *
          dotProduct (fun ℓ ↦ (a ℓ : ℝ))
            ((loopMatrix G u)⁻¹ *ᵥ fun ℓ ↦ (a ℓ : ℝ)) : ℝ) : ℂ) +
        ((2 * Real.pi *
          dotProduct (fun ℓ ↦ (a ℓ : ℝ))
            ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (npα v : ℝ))) : ℝ) : ℂ) *
          Complex.I := by
    push_cast
    ring
  rw [hsplit, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
    neg_zero, add_zero]

private lemma summable_norm_nearBulkModeFactor {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    {Lα : ℝ} (hLα : 0 < Lα) (npα : Fin n → ℤ) {u : Fin (L + n) → ℝ}
    (hu : u ∈ posOrthant (L + n)) :
    Summable fun a : Fin L → ℤ ↦ ‖nearBulkModeFactor G Lα npα u a‖ := by
  have hu' : ∀ i, 0 < u i := mem_posOrthant.mp hu
  have hYinv : (loopMatrix G u)⁻¹.PosDef := (posDef_loopMatrix G hu').inv
  have ht : 0 < Lα ^ 2 / (4 * Real.pi) := by positivity
  have hc := summable_cexp_neg_quadraticForm hYinv ht 0 0
  have hre := Complex.reCLM.summable hc
  refine hre.congr fun a ↦ ?_
  rw [Complex.reCLM_apply, norm_nearBulkModeFactor G hT Lα npα hu a]
  have harg :
      (-Real.pi * ((Lα ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
          (dotProduct (fun i ↦ (a i : ℝ) + (0 : Fin L → ℝ) i)
            ((loopMatrix G u)⁻¹ *ᵥ fun i ↦ (a i : ℝ) + (0 : Fin L → ℝ) i) : ℝ) +
        2 * Real.pi * Complex.I *
          (dotProduct (0 : Fin L → ℝ) (fun i ↦ (a i : ℝ)) : ℝ)) =
      ((-(Lα ^ 2 / 4) *
        dotProduct (fun ℓ ↦ (a ℓ : ℝ))
          ((loopMatrix G u)⁻¹ *ᵥ fun ℓ ↦ (a ℓ : ℝ)) : ℝ) : ℂ) := by
    simp only [Pi.zero_apply, add_zero, zero_dotProduct, Complex.ofReal_zero, mul_zero]
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re]

/-- Norm-summability of the `Fin d → Fin L → ℤ` winding-mode lattice series in
`nearBulkIntegrand` on `(0, ∞)^{L + n}`. -/
theorem summable_norm_nearBulk_series {d n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α) (np : Fin d → Fin n → ℤ)
    {u : Fin (L + n) → ℝ} (hu : u ∈ posOrthant (L + n)) :
    Summable fun w : Fin d → Fin L → ℤ ↦
      ‖Complex.exp
        (- ((∑ α : Fin d, (Llen α) ^ 2 / (4 * symanzikU G u) *
              dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
                (adjugateLoopMatrix G u *ᵥ fun ℓ ↦ (w α ℓ : ℝ)) : ℝ) : ℂ) +
          (2 * Real.pi * Complex.I / (symanzikU G u : ℂ)) *
            ((∑ α : Fin d,
              dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
                (adjugateLoopMatrix G u *ᵥ
                  loopLinearVec G u (fun v ↦ (np α v : ℝ))) : ℝ) : ℂ))‖ := by
  have hprod := (summable_norm_and_tsum_prod_pi
    (fun α a ↦ nearBulkModeFactor G (Llen α) (np α) u a)
    (fun α ↦ summable_norm_nearBulkModeFactor G hT (hLlen α) (np α) hu)).1
  refine hprod.congr fun w ↦ ?_
  rw [prod_nearBulkModeFactor_eq]
  rfl

/-- Complex summability of the `Fin d → Fin L → ℤ` winding-mode lattice series in
`nearBulkIntegrand` on `(0, ∞)^{L + n}`. -/
theorem summable_nearBulk_series {d n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α) (np : Fin d → Fin n → ℤ)
    {u : Fin (L + n) → ℝ} (hu : u ∈ posOrthant (L + n)) :
    Summable fun w : Fin d → Fin L → ℤ ↦
      Complex.exp
        (- ((∑ α : Fin d, (Llen α) ^ 2 / (4 * symanzikU G u) *
              dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
                (adjugateLoopMatrix G u *ᵥ fun ℓ ↦ (w α ℓ : ℝ)) : ℝ) : ℂ) +
          (2 * Real.pi * Complex.I / (symanzikU G u : ℂ)) *
            ((∑ α : Fin d,
              dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
                (adjugateLoopMatrix G u *ᵥ
                  loopLinearVec G u (fun v ↦ (np α v : ℝ))) : ℝ) : ℂ)) :=
  (summable_norm_nearBulk_series G hT hLlen np hu).of_norm

/-- **Near-Bulk Jacobi-Resummed Integrand Identity (``)**:
for every graph `G` whose trailing `n` edges form a spanning tree, positive compactification
lengths `0 < Llen α`, and positive Schwinger parameters `u ∈ posOrthant (L + n)`,
`(compactifiedSimplifiedIntegrand Dnc C_G G mass Llen p np u : ℂ)` equals
`nearBulkIntegrand Dnc C_G G mass Llen p np u`. -/
theorem compactifiedSimplifiedIntegrand_eq_nearBulkIntegrand (Dnc : ℕ) {d n L : ℕ}
    (C_G : ℝ) (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (hT : IsTrailingSpanningTree G) (mass : Fin (L + n) → ℝ)
    {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    {u : Fin (L + n) → ℝ} (hu : u ∈ posOrthant (L + n)) :
    (compactifiedSimplifiedIntegrand Dnc C_G G mass Llen p np u : ℂ) =
      nearBulkIntegrand Dnc C_G G mass Llen p np u := by
  have hu' : ∀ i, 0 < u i := mem_posOrthant.mp hu
  have hconn : (spanningTreeFinset G).Nonempty :=
    ⟨trailingTreeEdges n L, (isTrailingSpanningTree_iff G).mp hT⟩
  have hU_pos : 0 < symanzikU G u := symanzikU_pos G hconn hu'
  have h4pi : (0 : ℝ) < 4 * Real.pi := by positivity
  have hdet : (loopMatrix G u).det = symanzikU G u :=
    (symanzikU_eq_det_loopMatrix G hT fun i ↦ (hu' i).ne').symm
  have hfactor (α : Fin d) :
      (((1 / (Llen α) ^ L) *
        ∑' w : Fin L → ℤ,
          Real.exp (- (4 * Real.pi ^ 2 / (Llen α) ^ 2) *
            dotProduct
              (fun ℓ ↦ (w ℓ : ℝ) -
                ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (np α v : ℝ))) ℓ)
              (loopMatrix G u *ᵥ
                fun ℓ ↦ (w ℓ : ℝ) -
                  ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (np α v : ℝ))) ℓ)) : ℝ) : ℂ) =
      ((1 / ((4 * Real.pi) ^ ((L : ℝ) / 2) *
          (symanzikU G u) ^ ((1 : ℝ) / 2)) : ℝ) : ℂ) *
        ∑' a : Fin L → ℤ, nearBulkModeFactor G (Llen α) (np α) u a := by
    rw [Complex.ofReal_mul,
      tsum_cexp_neg_matsubara_quadraticForm (posDef_loopMatrix G hu') (hLlen α)
        (loopLinearVec G u (fun v ↦ (np α v : ℝ))),
      hdet, ← mul_assoc, ← Complex.ofReal_mul]
    have hL_ne : (Llen α) ^ L ≠ 0 := pow_ne_zero L (hLlen α).ne'
    have hcancel :
        (1 / (Llen α) ^ L) *
          ((Llen α) ^ L /
            ((4 * Real.pi) ^ ((L : ℝ) / 2) * (symanzikU G u) ^ ((1 : ℝ) / 2))) =
        1 / ((4 * Real.pi) ^ ((L : ℝ) / 2) * (symanzikU G u) ^ ((1 : ℝ) / 2)) := by
      field_simp [hL_ne]
    rw [hcancel]
    congr 1
    exact tsum_congr fun a ↦ (nearBulkModeFactor_eq_inv_quad G hT (Llen α) (np α) hu a).symm
  rw [compactifiedSimplifiedIntegrand_def, nearBulkIntegrand_def,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_prod]
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib,
    ← (summable_norm_and_tsum_prod_pi
      (fun α a ↦ nearBulkModeFactor G (Llen α) (np α) u a)
      (fun α ↦ summable_norm_nearBulkModeFactor G hT (hLlen α) (np α) hu)).2]
  simp_rw [prod_nearBulkModeFactor_eq]
  have hprod_const :
      (∏ _α : Fin d,
        ((1 / ((4 * Real.pi) ^ ((L : ℝ) / 2) *
          (symanzikU G u) ^ ((1 : ℝ) / 2)) : ℝ) : ℂ)) =
      ((1 / ((4 * Real.pi) ^ ((d : ℝ) * (L : ℝ) / 2) *
        (symanzikU G u) ^ ((d : ℝ) / 2)) : ℝ) : ℂ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.ofReal_pow]
    congr 1
    rw [div_pow, one_pow, mul_pow, ← Real.rpow_natCast ((4 * Real.pi) ^ ((L : ℝ) / 2)) d,
      ← Real.rpow_mul h4pi.le, ← Real.rpow_natCast ((symanzikU G u) ^ ((1 : ℝ) / 2)) d,
      ← Real.rpow_mul hU_pos.le]
    ring_nf
  rw [hprod_const]
  have hpref_real :
      C_G *
          (Real.exp (- ∑ i : Fin (L + n), u i * (mass i) ^ 2) /
            (4 * Real.pi) ^ ((Dnc : ℝ) * (L : ℝ) / 2)) *
          (Real.exp (- (symanzikV G u (fullExternalMomentum Llen p np) / symanzikU G u)) /
            (symanzikU G u) ^ ((Dnc : ℝ) / 2)) *
          (1 / ((4 * Real.pi) ^ ((d : ℝ) * (L : ℝ) / 2) *
            (symanzikU G u) ^ ((d : ℝ) / 2))) =
        C_G *
          (Real.exp (- ∑ i : Fin (L + n), u i * (mass i) ^ 2) /
            (4 * Real.pi) ^ (((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2)) *
          (Real.exp (- (symanzikV G u (fullExternalMomentum Llen p np) / symanzikU G u)) /
            (symanzikU G u) ^ (((Dnc + d : ℕ) : ℝ) / 2)) := by
    have hpow4pi :
        (4 * Real.pi) ^ (((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2) =
          (4 * Real.pi) ^ ((Dnc : ℝ) * (L : ℝ) / 2) *
            (4 * Real.pi) ^ ((d : ℝ) * (L : ℝ) / 2) := by
      rw [← Real.rpow_add h4pi]
      congr 1
      push_cast
      ring
    have hpowU :
        (symanzikU G u) ^ (((Dnc + d : ℕ) : ℝ) / 2) =
          (symanzikU G u) ^ ((Dnc : ℝ) / 2) * (symanzikU G u) ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_add hU_pos]
      congr 1
      push_cast
      ring
    rw [hpow4pi, hpowU]
    ring
  have hcast :
      (C_G : ℂ) *
          ((Real.exp (- ∑ i : Fin (L + n), u i * (mass i) ^ 2) /
            (4 * Real.pi) ^ ((Dnc : ℝ) * (L : ℝ) / 2) : ℝ) : ℂ) *
          ((Real.exp (- (symanzikV G u (fullExternalMomentum Llen p np) / symanzikU G u)) /
            (symanzikU G u) ^ ((Dnc : ℝ) / 2) : ℝ) : ℂ) *
          (((1 / ((4 * Real.pi) ^ ((d : ℝ) * (L : ℝ) / 2) *
            (symanzikU G u) ^ ((d : ℝ) / 2)) : ℝ) : ℂ) *
            ∑' w : Fin d → Fin L → ℤ, nearBulkSeriesTerm G Llen np u w) =
        (C_G : ℂ) *
          ((Real.exp (- ∑ i : Fin (L + n), u i * (mass i) ^ 2) /
            (4 * Real.pi) ^ (((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2) : ℝ) : ℂ) *
          ((Real.exp (- (symanzikV G u (fullExternalMomentum Llen p np) / symanzikU G u)) /
            (symanzikU G u) ^ (((Dnc + d : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
          ∑' w : Fin d → Fin L → ℤ, nearBulkSeriesTerm G Llen np u w := by
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      hpref_real, Complex.ofReal_mul, Complex.ofReal_mul]
  simpa [nearBulkSeriesTerm] using hcast

/-- The imaginary part of `nearBulkIntegrand` vanishes identically on `(0, ∞)^{L + n}`. -/
theorem nearBulkIntegrand_im_eq_zero (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    (mass : Fin (L + n) → ℝ) {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    {u : Fin (L + n) → ℝ} (hu : u ∈ posOrthant (L + n)) :
    (nearBulkIntegrand Dnc C_G G mass Llen p np u).im = 0 := by
  rw [← compactifiedSimplifiedIntegrand_eq_nearBulkIntegrand Dnc C_G G hT mass hLlen p np hu]
  exact Complex.ofReal_im _

/-- **Near-Bulk Amplitude Identity (``)**:
`(compactifiedSimplifiedAmplitude Dnc C_G G mass Llen p np : ℂ)` equals
`nearBulkAmplitude Dnc C_G G mass Llen p np` whenever `IsTrailingSpanningTree G` and
`∀ α, 0 < Llen α`. -/
theorem compactifiedSimplifiedAmplitude_eq_nearBulkAmplitude (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    (mass : Fin (L + n) → ℝ) {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ) :
    (compactifiedSimplifiedAmplitude Dnc C_G G mass Llen p np : ℂ) =
      nearBulkAmplitude Dnc C_G G mass Llen p np := by
  rw [compactifiedSimplifiedAmplitude_def, nearBulkAmplitude_def]
  change Complex.ofRealLI (∫ u in posOrthant (L + n),
      compactifiedSimplifiedIntegrand Dnc C_G G mass Llen p np u) = _
  rw [← Complex.ofRealLI.integral_comp_comm]
  exact setIntegral_congr_fun (measurableSet_posOrthant (L + n)) fun u hu ↦
    compactifiedSimplifiedIntegrand_eq_nearBulkIntegrand Dnc C_G G hT mass hLlen p np hu

/-! ### 2. Bulk `L_α → ∞` Zero-Mode Recovery -/

private lemma tsum_split_zero_compl {β : Type*} {E : Type*}
    [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E] [T2Space E]
    [Zero β] {f : β → E} (hf : Summable f) :
    (∑' w : β, f w) = f 0 + ∑' w : {w : β // w ≠ 0}, f w.1 := by
  have hsplit := hf.tsum_subtype_add_tsum_subtype_compl ({0} : Set β)
  rw [← hsplit]
  congr 1
  have hfin : ({0} : Set β) = (({0} : Finset β) : Set β) := by simp
  rw [hfin, Finset.tsum_subtype', Finset.sum_singleton]

private lemma tendsto_finset_sum_aux {α ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} (s : Finset ι) {f : ι → α → E} {g : ι → E}
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Splitting `w : Fin d → Fin L → ℤ` at `w = 0` vs `{w // w ≠ 0}` decomposes
`nearBulkIntegrand` into the `(Dnc + d)`-dimensional `bulkSchwingerIntegrand` at
`fullExternalMomentum Llen p np` plus the nonzero winding-mode series. -/
theorem nearBulkIntegrand_eq_bulk_add_nonzero_series (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    (mass : Fin (L + n) → ℝ) {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    {u : Fin (L + n) → ℝ} (hu : u ∈ posOrthant (L + n)) :
    nearBulkIntegrand Dnc C_G G mass Llen p np u =
      (bulkSchwingerIntegrand Dnc d C_G G mass (fullExternalMomentum Llen p np) u : ℂ) +
        (C_G : ℂ) *
          ((Real.exp (- ∑ i : Fin (L + n), u i * (mass i) ^ 2) /
            (4 * Real.pi) ^ (((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2) : ℝ) : ℂ) *
          ((Real.exp (- (symanzikV G u (fullExternalMomentum Llen p np) / symanzikU G u)) /
            (symanzikU G u) ^ (((Dnc + d : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
          ∑' w : {w : Fin d → Fin L → ℤ // w ≠ 0},
            Complex.exp
              (- ((∑ α : Fin d, (Llen α) ^ 2 / (4 * symanzikU G u) *
                    dotProduct (fun ℓ ↦ (w.1 α ℓ : ℝ))
                      (adjugateLoopMatrix G u *ᵥ fun ℓ ↦ (w.1 α ℓ : ℝ)) : ℝ) : ℂ) +
                (2 * Real.pi * Complex.I / (symanzikU G u : ℂ)) *
                  ((∑ α : Fin d,
                    dotProduct (fun ℓ ↦ (w.1 α ℓ : ℝ))
                      (adjugateLoopMatrix G u *ᵥ
                        loopLinearVec G u (fun v ↦ (np α v : ℝ))) : ℝ) : ℂ)) := by
  rw [nearBulkIntegrand_def, bulkSchwingerIntegrand_def,
    tsum_split_zero_compl (summable_nearBulk_series G hT hLlen np hu)]
  have hzero : nearBulkSeriesTerm G Llen np u 0 = 1 := by
    simp [nearBulkSeriesTerm]
  change _ * (nearBulkSeriesTerm G Llen np u 0 + _) = _
  rw [hzero, mul_add, mul_one]
  push_cast
  rfl

private lemma nearBulk_quad_pos_of_ne_zero {d n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α) {u : Fin (L + n) → ℝ}
    (hu : u ∈ posOrthant (L + n)) {w : Fin d → Fin L → ℤ} (hw : w ≠ 0) :
    0 < ∑ α : Fin d, (Llen α) ^ 2 / (4 * symanzikU G u) *
      dotProduct (fun ℓ ↦ (w α ℓ : ℝ)) (adjugateLoopMatrix G u *ᵥ fun ℓ ↦ (w α ℓ : ℝ)) := by
  have hu' : ∀ i, 0 < u i := mem_posOrthant.mp hu
  have hconn : (spanningTreeFinset G).Nonempty :=
    ⟨trailingTreeEdges n L, (isTrailingSpanningTree_iff G).mp hT⟩
  have hU_ne : symanzikU G u ≠ 0 := (symanzikU_pos G hconn hu').ne'
  have hMinv : (loopMatrix G u)⁻¹.PosDef := (posDef_loopMatrix G hu').inv
  obtain ⟨α₀, hα₀⟩ := Function.ne_iff.mp hw
  obtain ⟨ℓ₀, hℓ₀⟩ := Function.ne_iff.mp hα₀
  have hL0 : 0 < Llen α₀ := hLlen α₀
  have hw_real_ne : (fun ℓ : Fin L ↦ (w α₀ ℓ : ℝ)) ≠ 0 := fun hz ↦
    hℓ₀ (Int.cast_eq_zero.mp (congrFun hz ℓ₀))
  have hrew (α : Fin d) :
      (Llen α) ^ 2 / (4 * symanzikU G u) *
        dotProduct (fun ℓ ↦ (w α ℓ : ℝ)) (adjugateLoopMatrix G u *ᵥ fun ℓ ↦ (w α ℓ : ℝ)) =
      (Llen α) ^ 2 / 4 *
        dotProduct (fun ℓ ↦ (w α ℓ : ℝ)) ((loopMatrix G u)⁻¹ *ᵥ fun ℓ ↦ (w α ℓ : ℝ)) := by
    rw [adjugateLoopMatrix_eq_symanzikU_smul_inv G hT hu', Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul]
    field_simp [hU_ne]
  simp_rw [hrew]
  refine Finset.sum_pos' (fun α _ ↦ mul_nonneg (by positivity) ?_)
    ⟨α₀, Finset.mem_univ _, mul_pos (by positivity) ?_⟩
  · by_cases hz : (fun ℓ : Fin L ↦ (w α ℓ : ℝ)) = 0
    · simp [hz]
    · exact (hMinv.dotProduct_mulVec_pos hz).le
  · exact hMinv.dotProduct_mulVec_pos hw_real_ne

private lemma norm_nearBulkSeriesTerm_eq {d n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (Llen : Fin d → ℝ) (np : Fin d → Fin n → ℤ) (u : Fin (L + n) → ℝ)
    (w : Fin d → Fin L → ℤ) :
    ‖nearBulkSeriesTerm G Llen np u w‖ =
      Real.exp
        (- ∑ α : Fin d, (Llen α) ^ 2 / (4 * symanzikU G u) *
          dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
            (adjugateLoopMatrix G u *ᵥ fun ℓ ↦ (w α ℓ : ℝ))) := by
  simp only [nearBulkSeriesTerm, Complex.norm_exp]
  congr 1
  have h_im :
      ((2 * Real.pi * Complex.I / (symanzikU G u : ℂ)) *
        ((∑ α : Fin d,
          dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
            (adjugateLoopMatrix G u *ᵥ
              loopLinearVec G u (fun v ↦ (np α v : ℝ))) : ℝ) : ℂ)).re = 0 := by
    rw [show (2 * (Real.pi : ℂ) * Complex.I / (symanzikU G u : ℂ)) *
        ((∑ α : Fin d,
          dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
            (adjugateLoopMatrix G u *ᵥ
              loopLinearVec G u (fun v ↦ (np α v : ℝ))) : ℝ) : ℂ) =
        (((2 * Real.pi / symanzikU G u *
          ∑ α : Fin d,
            dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
              (adjugateLoopMatrix G u *ᵥ
                loopLinearVec G u (fun v ↦ (np α v : ℝ))) : ℝ) : ℂ) * Complex.I) by
      push_cast; ring]
    simp
  rw [Complex.add_re, h_im, add_zero, Complex.neg_re, Complex.ofReal_re]

/-- **General Decompactification Limit (`L_α = R * L_{0, α} → ∞`)**:
for any external compact-direction momentum profile `q : Fin d → Fin n → ℝ` approximated by
integer Matsubara modes `np R` with `matsubaraFreq (R * Llen α) (np R α v) → q α v` as `R → ∞`,
`nearBulkIntegrand` converges pointwise on `(0, ∞)^{L + n}` to the `(Dnc + d)`-dimensional bulk
Schwinger integrand at `P_v = (p_v, q_v)`. -/
theorem tendsto_nearBulkIntegrand_atTop_of_tendsto_matsubaraFreq (Dnc : ℕ) {d n L : ℕ}
    (C_G : ℝ) (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (hT : IsTrailingSpanningTree G) (mass : Fin (L + n) → ℝ)
    {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (q : Fin d → Fin n → ℝ)
    (np : ℝ → Fin d → Fin n → ℤ)
    (hq : ∀ α v, Tendsto (fun R : ℝ ↦ matsubaraFreq (R * Llen α) (np R α v)) atTop (𝓝 (q α v)))
    {u : Fin (L + n) → ℝ} (hu : u ∈ posOrthant (L + n)) :
    Tendsto
      (fun R : ℝ ↦ nearBulkIntegrand Dnc C_G G mass (fun α ↦ R * Llen α) p (np R) u)
      atTop
      (𝓝 (bulkSchwingerIntegrand Dnc d C_G G mass
        (fun v ↦ WithLp.toLp 2 (Sum.elim (p v) (fun α ↦ q α v))) u : ℂ)) := by
  let P : Fin n → EuclideanSpace ℝ (Fin Dnc ⊕ Fin d) :=
    fun v ↦ WithLp.toLp 2 (Sum.elim (p v) (fun α ↦ q α v))
  let F : ℝ → {w : Fin d → Fin L → ℤ // w ≠ 0} → ℂ := fun R w ↦
    nearBulkSeriesTerm G (fun α ↦ R * Llen α) (np R) u w.1
  let bound : {w : Fin d → Fin L → ℤ // w ≠ 0} → ℝ := fun w ↦
    ‖nearBulkSeriesTerm G Llen 0 u w.1‖
  have hbound_sum : Summable bound :=
    (summable_norm_nearBulk_series G hT hLlen 0 hu).subtype _
  have hnorm_F (R : ℝ) (w : {w : Fin d → Fin L → ℤ // w ≠ 0}) :
      ‖F R w‖ =
        Real.exp (-(R ^ 2 * ∑ α : Fin d, (Llen α) ^ 2 / (4 * symanzikU G u) *
          dotProduct (fun ℓ ↦ (w.1 α ℓ : ℝ))
            (adjugateLoopMatrix G u *ᵥ fun ℓ ↦ (w.1 α ℓ : ℝ)))) := by
    dsimp only [F]
    rw [norm_nearBulkSeriesTerm_eq]
    congr 2
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  have hF_tendsto (w : {w : Fin d → Fin L → ℤ // w ≠ 0}) :
      Tendsto (fun R : ℝ ↦ F R w) atTop (𝓝 0) := by
    have hc_pos : 0 < ∑ α : Fin d, (Llen α) ^ 2 / (4 * symanzikU G u) *
        dotProduct (fun ℓ ↦ (w.1 α ℓ : ℝ))
          (adjugateLoopMatrix G u *ᵥ fun ℓ ↦ (w.1 α ℓ : ℝ)) :=
      nearBulk_quad_pos_of_ne_zero G hT hLlen hu w.2
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [hnorm_F _ w]
    exact Real.tendsto_exp_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp
        ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_mul_const hc_pos))
  have hF_dom : ∀ᶠ R : ℝ in atTop, ∀ w : {w : Fin d → Fin L → ℤ // w ≠ 0},
      ‖F R w‖ ≤ bound w := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR w
    have hc_nonneg : 0 ≤ ∑ α : Fin d, (Llen α) ^ 2 / (4 * symanzikU G u) *
        dotProduct (fun ℓ ↦ (w.1 α ℓ : ℝ))
          (adjugateLoopMatrix G u *ᵥ fun ℓ ↦ (w.1 α ℓ : ℝ)) :=
      (nearBulk_quad_pos_of_ne_zero G hT hLlen hu w.2).le
    have hR2 : 1 ≤ R ^ 2 := by nlinarith
    dsimp only [bound]
    rw [hnorm_F R w, norm_nearBulkSeriesTerm_eq]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have htsum_zero : Tendsto (fun R : ℝ ↦ ∑' w, F R w) atTop (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence hbound_sum hF_tendsto hF_dom
  have hV_tendsto :
      Tendsto
        (fun R : ℝ ↦
          symanzikV G u (fullExternalMomentum (fun α ↦ R * Llen α) p (np R)))
        atTop (𝓝 (symanzikV G u P)) := by
    have hV_R (R : ℝ) :
        symanzikV G u (fullExternalMomentum (fun α ↦ R * Llen α) p (np R)) =
          symanzikV G u p +
            ∑ α : Fin d, symanzikV G u (fun v ↦ matsubaraFreq (R * Llen α) (np R α v)) :=
      symanzikV_fullExternalMomentum G u (fun α ↦ R * Llen α) p (np R)
    have hV_P : symanzikV G u P = symanzikV G u p + ∑ α : Fin d, symanzikV G u (q α) :=
      symanzikV_sum G u p q
    simp_rw [hV_R, hV_P]
    refine tendsto_const_nhds.add (tendsto_finset_sum_aux _ fun α _ ↦ ?_)
    simp_rw [symanzikV_real]
    refine tendsto_const_nhds.mul (tendsto_finset_sum_aux _ fun v₁ _ ↦
      tendsto_finset_sum_aux _ fun v₂ _ ↦ ?_)
    exact ((hq α v₁).mul (hq α v₂)).mul tendsto_const_nhds
  have hpref_tendsto :
      Tendsto
        (fun R : ℝ ↦
          (C_G : ℂ) *
            ((Real.exp (- ∑ i : Fin (L + n), u i * (mass i) ^ 2) /
              (4 * Real.pi) ^ (((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2) : ℝ) : ℂ) *
            ((Real.exp
                (- (symanzikV G u (fullExternalMomentum (fun α ↦ R * Llen α) p (np R)) /
                  symanzikU G u)) /
              (symanzikU G u) ^ (((Dnc + d : ℕ) : ℝ) / 2) : ℝ) : ℂ))
        atTop
        (𝓝 (bulkSchwingerIntegrand Dnc d C_G G mass P u : ℂ)) := by
    rw [bulkSchwingerIntegrand_def, Complex.ofReal_mul, Complex.ofReal_mul]
    refine tendsto_const_nhds.mul ?_
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((Real.continuous_exp.continuousAt.tendsto.comp
        ((hV_tendsto.div_const (symanzikU G u)).neg)).div_const _)
  have hev_eq :
      (fun R : ℝ ↦ nearBulkIntegrand Dnc C_G G mass (fun α ↦ R * Llen α) p (np R) u) =ᶠ[atTop]
        fun R : ℝ ↦
          (C_G : ℂ) *
            ((Real.exp (- ∑ i : Fin (L + n), u i * (mass i) ^ 2) /
              (4 * Real.pi) ^ (((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2) : ℝ) : ℂ) *
            ((Real.exp
                (- (symanzikV G u (fullExternalMomentum (fun α ↦ R * Llen α) p (np R)) /
                  symanzikU G u)) /
              (symanzikU G u) ^ (((Dnc + d : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
            (1 + ∑' w, F R w) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    have hRL : ∀ α, 0 < R * Llen α := fun α ↦ mul_pos hR (hLlen α)
    rw [nearBulkIntegrand_eq_bulk_add_nonzero_series Dnc C_G G hT mass hRL p (np R) hu,
      bulkSchwingerIntegrand_def, Complex.ofReal_mul, Complex.ofReal_mul]
    change _ + _ * (∑' w, F R w) = _
    ring
  refine Tendsto.congr' hev_eq.symm ?_
  have hmul := hpref_tendsto.mul ((tendsto_const_nhds (x := (1 : ℂ))).add htsum_zero)
  simpa only [add_zero, mul_one] using hmul

/-- **Bulk Zero-Mode Limit (`Eqs. 584–591`)**:
for zero external Matsubara modes `np = 0`, as the compactification scale `R → ∞`
(`L_α(R) = R * Llen α` with `0 < Llen α`), `nearBulkIntegrand` converges pointwise on
`(0, ∞)^{L + n}` to `(bulkSchwingerIntegrand Dnc d C_G G mass p u : ℂ)`. -/
theorem tendsto_nearBulkIntegrand_atTop (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    (mass : Fin (L + n) → ℝ) {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc))
    {u : Fin (L + n) → ℝ} (hu : u ∈ posOrthant (L + n)) :
    Tendsto
      (fun R : ℝ ↦ nearBulkIntegrand Dnc C_G G mass (fun α ↦ R * Llen α) p 0 u)
      atTop
      (𝓝 (bulkSchwingerIntegrand Dnc d C_G G mass p u : ℂ)) := by
  have hlim := tendsto_nearBulkIntegrand_atTop_of_tendsto_matsubaraFreq
    Dnc C_G G hT mass hLlen p (fun _ _ ↦ (0 : ℝ)) (fun _ ↦ 0)
    (fun α v ↦ by simp) hu
  have hbulk_eq :
      bulkSchwingerIntegrand Dnc d C_G G mass
          (fun v ↦ WithLp.toLp 2 (Sum.elim (p v) (fun _ : Fin d ↦ (0 : ℝ)))) u =
        bulkSchwingerIntegrand Dnc d C_G G mass p u := by
    rw [bulkSchwingerIntegrand_def, bulkSchwingerIntegrand_def,
      symanzikV_sum G u p (fun _ _ ↦ (0 : ℝ))]
    have hV0 : symanzikV G u (fun _ : Fin n ↦ (0 : ℝ)) = 0 := by
      simp [symanzikV_real]
    rw [Finset.sum_const, hV0, smul_zero, add_zero]
  rwa [hbulk_eq] at hlim

end Papers.arxiv_2105_14425

end
