module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erich Cavalcanti, "Feynman Amplitudes in Periodically Compactified Spaces -- Spin 0",
arXiv:2105.14425 (v2), https://arxiv.org/abs/2105.14425, DOI: 10.1103/PhysRevD.104.085019.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2105_14425.NearBulkRepresentation

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Papers.arxiv_2105_14425.SymanzikTrees
import Papers.arxiv_2105_14425.SymanzikTwoTrees

/-!
# Near-Bulk Sectorized Proper-Time and Bessel-K Representation

Mathematical results of Section 4.1 (`Change of parametrization`, ``)
of `arXiv:2105.14425v2` for spin-0 Feynman amplitudes on `ℝ^{D - d} × ∏_{α=1}^d S^1_{L_α}`,
proved under standard Lean axioms:

1. **Sectorized integrand and positivity (`Eqs. 607–635`)**: positivity of the sector-averaged
   mass-Symanzik rate `ℳ²(t, m) + V̄(P; t) / Ū(t)` on `(0, 1)^m` and homogeneity cancellation
   yielding `((s^m * sectorJacobian m t : ℝ) : ℂ) * nearBulkIntegrand ... =
   nearBulkSectorIntegrand ...`.
2. **Proper-time Euler Gamma and Macdonald Bessel-K integration (`Eqs. 638–655`,
   ``)**: norm-summability of the nonzero winding-mode Bessel-K
   lattice series `nearBulkBesselSeriesTerm`, radial proper-time integrability of
   `nearBulkSectorIntegrand` on `(0, ∞)`, and evaluation of `∫ s in Ioi 0,
   nearBulkSectorIntegrand ... s t` to `nearBulkAngularIntegrand ... t`.
3. **Full positive-orthant amplitude reduction (``)**: equivalence
   between `nearBulkAmplitude` (and `compactifiedSimplifiedAmplitude`) on `(0, ∞)^{L + n}` and the
   unit-cube angular integral `∫ t in unitCube m, nearBulkAngularIntegrand ... t`.

## Main declarations

- `Papers.arxiv_2105_14425.barredMassSq_pos`,
  `Papers.arxiv_2105_14425.barredV_castEdges_nonneg`,
  `Papers.arxiv_2105_14425.barredMassSq_add_barredV_div_barredU_pos`
- `Papers.arxiv_2105_14425.sectorJacobian_mul_nearBulkIntegrand_eq`
- `Papers.arxiv_2105_14425.summable_norm_nearBulkBesselSeriesTerm`,
  `Papers.arxiv_2105_14425.summable_nearBulkBesselSeriesTerm`
- `Papers.arxiv_2105_14425.integrableOn_nearBulkSectorIntegrand`,
  `Papers.arxiv_2105_14425.integral_nearBulkSectorIntegrand_eq`
- `Papers.arxiv_2105_14425.integrableOn_nearBulkIntegrand`,
  `Papers.arxiv_2105_14425.integrableOn_nearBulkAngularIntegrand`,
  `Papers.arxiv_2105_14425.nearBulkAmplitude_eq_integral_angular`,
  `Papers.arxiv_2105_14425.compactifiedSimplifiedAmplitude_eq_integral_nearBulkAngularIntegrand`

## Source correspondence

`CompactifiedParametricRepresentation.tex` (`arXiv:2105.14425v2`):
- Section 4.1 (``, Change of parametrization), Eqs. (598)–(635):
  `barredMassSq_add_barredV_div_barredU_pos`, `sectorJacobian_mul_nearBulkIntegrand_eq`.
- Section 4.1, Eqs. (638)–(655), ``:
  `summable_nearBulkBesselSeriesTerm`, `integrableOn_nearBulkSectorIntegrand`,
  `integral_nearBulkSectorIntegrand_eq`, `nearBulkAmplitude_eq_integral_angular`,
  `compactifiedSimplifiedAmplitude_eq_integral_nearBulkAngularIntegrand`.

## Formalization Notes

In `nearBulkBesselSeriesTerm` (`AmplitudeDefs.lean`), the prefactor retains the Symanzik power
`barredU ^ ((Dnc + d) / 2)` in the denominator from the sectorized proper-time integral; see
`Errata.lean`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2105_14425

/-! ### 1. Sectorized Positivity and Homogeneity (`Eqs. 607–635`) -/

/-- Strict positivity of `barredMassSq mass t` on `unitCube m` when all propagator masses are
strictly positive. -/
theorem barredMassSq_pos {m : ℕ} {mass : Fin (m + 1) → ℝ} (hmass : ∀ i, 0 < mass i)
    {t : Fin m → ℝ} (ht : t ∈ unitCube m) :
    0 < barredMassSq mass t := by
  rw [barredMassSq_def]
  exact Finset.sum_pos
    (fun i _ ↦ mul_pos (unitSectorCoord_pos m (mem_unitCube.mp ht) i) (sq_pos_of_pos (hmass i)))
    Finset.univ_nonempty

/-- Nonnegativity of `barredV (castEdges hI G) q t` on `unitCube m` when
`IsTrailingSpanningTree G`. -/
theorem barredV_castEdges_nonneg {n L m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    (q : Fin n → E) {t : Fin m → ℝ} (ht : t ∈ unitCube m) :
    0 ≤ barredV (castEdges hI G) q t := by
  have hconn : (spanningTreeFinset (castEdges hI G)).Nonempty :=
    spanningTreeFinset_castEdges_nonempty hI G
      ⟨trailingTreeEdges n L, (isTrailingSpanningTree_iff G).mp hT⟩
  have hu_pos : ∀ i, 0 < unitSectorCoord m t i := unitSectorCoord_pos m (mem_unitCube.mp ht)
  rw [barredV_def, symanzikV_eq_symanzikVTree (castEdges hI G) hconn hu_pos q, symanzikVTree_def]
  exact Finset.sum_nonneg fun K _ ↦
    mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ ↦ (hu_pos i).le)

/-- Strict positivity of `barredMassSq + barredV / barredU` on `unitCube m` for massive graphs
(`∀ i, 0 < mass i`) with `IsTrailingSpanningTree G`. -/
theorem barredMassSq_add_barredV_div_barredU_pos {Dnc d n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    {mass : Fin (L + n) → ℝ} (hmass : ∀ i, 0 < mass i)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    {t : Fin m → ℝ} (ht : t ∈ unitCube m) :
    0 < barredMassSq (fun i ↦ mass (Fin.cast hI.symm i)) t +
      barredV (castEdges hI G) (fullExternalMomentum Llen p np) t /
        barredU (castEdges hI G) t :=
  add_pos_of_pos_of_nonneg (barredMassSq_pos (fun i ↦ hmass (Fin.cast hI.symm i)) ht)
    (div_nonneg (barredV_castEdges_nonneg hI G hT _ ht)
      (barredU_castEdges_pos hI G hT (mem_unitCube.mp ht)).le)

private lemma sum_cast_mul_sq {I₁ I₂ : ℕ} (h : I₁ = I₂) (u : Fin I₂ → ℝ) (mass : Fin I₁ → ℝ) :
    (∑ i : Fin I₁, u (Fin.cast h i) * (mass i) ^ 2) =
      ∑ k : Fin I₂, u k * (mass (Fin.cast h.symm k)) ^ 2 := by
  subst h
  rfl

/-- **Sectorized Near-Bulk Integrand Identity (`Eqs. 607–635`)**:
multiplying `nearBulkIntegrand` at `u_i = sectorCoord m s t i` by `s^m * sectorJacobian m t`
yields `nearBulkSectorIntegrand` on `(0, ∞) × (0, 1)^m`. -/
theorem sectorJacobian_mul_nearBulkIntegrand_eq (Dnc : ℕ) {d n L m : ℕ} (hI : L + n = m + 1)
    (C_G : ℝ) (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (mass : Fin (L + n) → ℝ) (Llen : Fin d → ℝ)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    {s : ℝ} (hs : 0 < s) {t : Fin m → ℝ} (ht : t ∈ unitCube m)
    (hT : IsTrailingSpanningTree G) :
    ((s ^ m * sectorJacobian m t : ℝ) : ℂ) *
        nearBulkIntegrand Dnc C_G G mass Llen p np
          (fun i ↦ sectorCoord m s t (Fin.cast hI i)) =
      nearBulkSectorIntegrand Dnc hI C_G G mass Llen p np s t := by
  let u_st : Fin (L + n) → ℝ := fun i ↦ sectorCoord m s t (Fin.cast hI i)
  let Ubar : ℝ := barredU (castEdges hI G) t
  let Vbar : ℝ := barredV (castEdges hI G) (fullExternalMomentum Llen p np) t
  let Msq : ℝ := barredMassSq (fun i ↦ mass (Fin.cast hI.symm i)) t
  let Abar : Matrix (Fin L) (Fin L) ℝ := barredA hI G t
  have hUbar_pos : 0 < Ubar := barredU_castEdges_pos hI G hT (mem_unitCube.mp ht)
  have hUbar_ne : Ubar ≠ 0 := hUbar_pos.ne'
  have hs_ne : s ≠ 0 := hs.ne'
  have hL_eq : m + 1 - n = L := by omega
  have hU_st : symanzikU G u_st = s ^ L * Ubar := by
    rw [← symanzikU_castEdges hI G (sectorCoord m s t),
      symanzikU_sectorCoord (castEdges hI G) hs_ne (by omega) t, hL_eq]
  have hV_st : symanzikV G u_st (fullExternalMomentum Llen p np) = s ^ (L + 1) * Vbar := by
    rw [← symanzikV_castEdges hI G (sectorCoord m s t),
      symanzikV_sectorCoord (castEdges hI G) hs_ne (by omega) _ t, hL_eq]
  have hmass_st : (∑ i : Fin (L + n), u_st i * (mass i) ^ 2) = s * Msq := by
    dsimp only [u_st, Msq]
    rw [sum_cast_mul_sq hI (sectorCoord m s t) mass, barredMassSq_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [sectorCoord_eq_mul_unitSectorCoord]; ring
  have hVU_ratio :
      -(symanzikV G u_st (fullExternalMomentum Llen p np) / symanzikU G u_st) =
        -s * (Vbar / Ubar) := by
    have hsL_ne : s ^ L ≠ 0 := pow_ne_zero L hs_ne
    rw [hV_st, hU_st, pow_succ]
    field_simp [hsL_ne, hUbar_ne]
  have hU_pow :
      (symanzikU G u_st) ^ (((Dnc + d : ℕ) : ℝ) / 2) =
        s ^ (((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2) * Ubar ^ (((Dnc + d : ℕ) : ℝ) / 2) := by
    rw [hU_st, Real.mul_rpow (pow_nonneg hs.le L) hUbar_pos.le, ← Real.rpow_natCast s L,
      ← Real.rpow_mul hs.le]
    congr 2; ring
  have hquad_w (w : Fin d → Fin L → ℤ) :
      (∑ α : Fin d, (Llen α) ^ 2 / (4 * symanzikU G u_st) *
          dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
            (adjugateLoopMatrix G u_st *ᵥ fun ℓ ↦ (w α ℓ : ℝ))) =
        1 / s * ∑ α : Fin d, (Llen α) ^ 2 / (4 * Ubar) *
          dotProduct (fun ℓ ↦ (w α ℓ : ℝ)) (Abar *ᵥ fun ℓ ↦ (w α ℓ : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    cases L with
    | zero => simp [dotProduct]
    | succ k =>
      have hk_ne : s ^ k ≠ 0 := pow_ne_zero k hs_ne
      dsimp only [u_st, Abar]
      rw [adjugateLoopMatrix_sectorCoord hI G s t, hU_st]
      simp only [Nat.add_sub_cancel, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, pow_succ']
      field_simp [hs_ne, hk_ne, hUbar_ne]
  have hlin_w (w : Fin d → Fin L → ℤ) :
      (2 * Real.pi * Complex.I / (symanzikU G u_st : ℂ)) *
          ((∑ α : Fin d, dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
            (adjugateLoopMatrix G u_st *ᵥ
              loopLinearVec G u_st (fun v ↦ (np α v : ℝ))) : ℝ) : ℂ) =
        (2 * Real.pi * Complex.I / (Ubar : ℂ)) *
          ((∑ α : Fin d, dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
            (Abar *ᵥ barredBtilde hI G (np α) t) : ℝ) : ℂ) := by
    cases L with
    | zero => simp [dotProduct]
    | succ k =>
      have hsk1_c : (s : ℂ) ^ (k + 1) ≠ 0 :=
        pow_ne_zero (k + 1) (Complex.ofReal_ne_zero.mpr hs_ne)
      have hUbar_c : (Ubar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hUbar_ne
      have hsum_s :
          (∑ α : Fin d, dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
              (adjugateLoopMatrix G u_st *ᵥ loopLinearVec G u_st (fun v ↦ (np α v : ℝ)))) =
            s ^ (k + 1) * ∑ α : Fin d, dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
              (Abar *ᵥ barredBtilde hI G (np α) t) := by
        dsimp only [u_st, Abar]
        rw [adjugateLoopMatrix_sectorCoord hI G s t, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [loopLinearVec_sectorCoord hI G s (np α) t]
        simp only [Nat.add_sub_cancel, Matrix.mulVec_smul, Matrix.smul_mulVec, dotProduct_smul,
          smul_eq_mul, pow_succ]
        ring
      rw [hsum_s, hU_st]; push_cast; field_simp [hsk1_c, hUbar_c]
  rw [nearBulkIntegrand_def, nearBulkSectorIntegrand_def]
  change ((s ^ m * sectorJacobian m t : ℝ) : ℂ) *
      ((C_G : ℂ) *
        ((Real.exp (- ∑ i : Fin (L + n), u_st i * (mass i) ^ 2) /
          (4 * Real.pi) ^ (((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2) : ℝ) : ℂ) *
        ((Real.exp (- (symanzikV G u_st (fullExternalMomentum Llen p np) / symanzikU G u_st)) /
          (symanzikU G u_st) ^ (((Dnc + d : ℕ) : ℝ) / 2) : ℝ) : ℂ) * _) = _
  rw [hmass_st, neg_mul, hVU_ratio, hU_pow,
    show (∑' w : Fin d → Fin L → ℤ, _) = ∑' w : Fin d → Fin L → ℤ,
      Complex.exp
        (- ((1 / s * ∑ α : Fin d, (Llen α) ^ 2 / (4 * Ubar) *
              dotProduct (fun ℓ ↦ (w α ℓ : ℝ)) (Abar *ᵥ fun ℓ ↦ (w α ℓ : ℝ)) : ℝ) : ℂ) +
          (2 * Real.pi * Complex.I / (Ubar : ℂ)) *
            ((∑ α : Fin d, dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
              (Abar *ᵥ barredBtilde hI G (np α) t) : ℝ) : ℂ)) from
      tsum_congr fun w ↦ by rw [hquad_w w, hlin_w w],
    ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 2; ring

/-! ### 2. Proper-Time Euler Gamma and Bessel-K Integration (``) -/

private def barredWindingQuad {d n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (Llen : Fin d → ℝ)
    (t : Fin m → ℝ) (w : Fin d → Fin L → ℤ) : ℝ :=
  ∑ α : Fin d, (Llen α) ^ 2 / (4 * barredU (castEdges hI G) t) *
    dotProduct (fun ℓ ↦ (w α ℓ : ℝ)) (barredA hI G t *ᵥ fun ℓ ↦ (w α ℓ : ℝ))

private def barredWindingPhase {d n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (np : Fin d → Fin n → ℤ)
    (t : Fin m → ℝ) (w : Fin d → Fin L → ℤ) : ℂ :=
  Complex.exp
    ((2 * Real.pi * Complex.I / (barredU (castEdges hI G) t : ℂ)) *
      ((∑ α : Fin d, dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
        (barredA hI G t *ᵥ barredBtilde hI G (np α) t) : ℝ) : ℂ))

private lemma norm_barredWindingPhase {d n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (np : Fin d → Fin n → ℤ)
    (t : Fin m → ℝ) (w : Fin d → Fin L → ℤ) :
    ‖barredWindingPhase hI G np t w‖ = 1 := by
  rw [barredWindingPhase,
    show (2 * (Real.pi : ℂ) * Complex.I / (barredU (castEdges hI G) t : ℂ)) *
      ((∑ α : Fin d, dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
        (barredA hI G t *ᵥ barredBtilde hI G (np α) t) : ℝ) : ℂ) =
      (((2 * Real.pi / barredU (castEdges hI G) t *
        ∑ α : Fin d, dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
          (barredA hI G t *ᵥ barredBtilde hI G (np α) t)) : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma barredWindingQuad_pos_of_ne_zero {d n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α) {t : Fin m → ℝ} (ht : t ∈ unitCube m)
    {w : Fin d → Fin L → ℤ} (hw : w ≠ 0) :
    0 < barredWindingQuad hI G Llen t w := by
  have hU_ne : barredU (castEdges hI G) t ≠ 0 :=
    (barredU_castEdges_pos hI G hT (mem_unitCube.mp ht)).ne'
  have hMinv : (barredM hI G t)⁻¹.PosDef := (posDef_barredM hI G (mem_unitCube.mp ht)).inv
  obtain ⟨α₀, hα₀⟩ := Function.ne_iff.mp hw
  obtain ⟨ℓ₀, hℓ₀⟩ := Function.ne_iff.mp hα₀
  have hL0 : 0 < Llen α₀ := hLlen α₀
  have hw_ne : (fun ℓ : Fin L ↦ (w α₀ ℓ : ℝ)) ≠ 0 := fun hz ↦
    hℓ₀ (Int.cast_eq_zero.mp (congrFun hz ℓ₀))
  rw [barredWindingQuad]
  have hrew (α : Fin d) :
      (Llen α) ^ 2 / (4 * barredU (castEdges hI G) t) *
        dotProduct (fun ℓ ↦ (w α ℓ : ℝ)) (barredA hI G t *ᵥ fun ℓ ↦ (w α ℓ : ℝ)) =
      (Llen α) ^ 2 / 4 *
        dotProduct (fun ℓ ↦ (w α ℓ : ℝ)) ((barredM hI G t)⁻¹ *ᵥ fun ℓ ↦ (w α ℓ : ℝ)) := by
    rw [barredA_eq_barredU_smul_inv hI G hT (mem_unitCube.mp ht), Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul]
    field_simp [hU_ne]
  simp_rw [hrew]
  refine Finset.sum_pos' (fun α _ ↦ mul_nonneg (by positivity) ?_)
    ⟨α₀, Finset.mem_univ _, mul_pos (by positivity) ?_⟩
  · by_cases hz : (fun ℓ : Fin L ↦ (w α ℓ : ℝ)) = 0
    · simp [hz]
    · exact (hMinv.dotProduct_mulVec_pos hz).le
  · exact hMinv.dotProduct_mulVec_pos hw_ne

private lemma summable_and_tsum_prod_real_pi {d : ℕ} {ι : Type*}
    (f : Fin d → ι → ℝ) (hf_nn : ∀ α a, 0 ≤ f α a) (hf : ∀ α, Summable (f α)) :
    Summable (fun w : Fin d → ι ↦ ∏ α : Fin d, f α (w α)) ∧
      (∑' w : Fin d → ι, ∏ α : Fin d, f α (w α)) = ∏ α : Fin d, ∑' a : ι, f α a := by
  induction d with
  | zero =>
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    rw [tsum_fintype]; simp [Finset.univ_unique]
  | succ d ih =>
    obtain ⟨htail, htail_eq⟩ := ih (fun j ↦ f j.succ) (fun j ↦ hf_nn j.succ) (fun j ↦ hf j.succ)
    let e : (ι × (Fin d → ι)) ≃ (Fin (d + 1) → ι) := Fin.consEquiv (fun _ ↦ ι)
    have hprod_eq (p : ι × (Fin d → ι)) :
        (∏ α : Fin (d + 1), f α (e p α)) = f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j) := by
      rw [Fin.prod_univ_succ]; simp [e]
    have hf0_norm : Summable fun a ↦ ‖f 0 a‖ :=
      (hf 0).congr fun a ↦ (Real.norm_of_nonneg (hf_nn 0 a)).symm
    have htail_norm : Summable fun g' : Fin d → ι ↦ ‖∏ j : Fin d, f j.succ (g' j)‖ :=
      htail.congr fun g' ↦
        (Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ hf_nn j.succ (g' j))).symm
    have hmul_sum : Summable fun p : ι × (Fin d → ι) ↦ f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j) :=
      summable_mul_of_summable_norm hf0_norm htail_norm
    refine ⟨e.summable_iff.mp (hmul_sum.congr fun p ↦ (hprod_eq p).symm), ?_⟩
    rw [← e.tsum_eq]
    simp_rw [hprod_eq]
    rw [← tsum_mul_tsum_of_summable_norm hf0_norm htail_norm, htail_eq, Fin.prod_univ_succ]

private lemma prod_le_prod_nonneg_aux {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a u))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a u)).trans (hfg a (Finset.mem_insert_self a u)))

private lemma summable_and_tsum_exp_neg_barredWindingQuad_div {d n L m : ℕ}
    (hI : L + n = m + 1) (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (hT : IsTrailingSpanningTree G) {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α)
    {t : Fin m → ℝ} (ht : t ∈ unitCube m) {s : ℝ} (hs : 0 < s) :
    Summable (fun w : Fin d → Fin L → ℤ ↦ Real.exp (- barredWindingQuad hI G Llen t w / s)) ∧
      (∑' w : Fin d → Fin L → ℤ, Real.exp (- barredWindingQuad hI G Llen t w / s)) ≤
        (1 + s ^ ((d : ℝ) * (L : ℝ) / 2)) *
          ∑' w : Fin d → Fin L → ℤ, Real.exp (- barredWindingQuad hI G Llen t w) := by
  let M : Matrix (Fin L) (Fin L) ℝ := barredM hI G t
  have hM : M.PosDef := posDef_barredM hI G (mem_unitCube.mp ht)
  have hMinv : M⁻¹.PosDef := hM.inv
  have hU_ne : barredU (castEdges hI G) t ≠ 0 :=
    (barredU_castEdges_pos hI G hT (mem_unitCube.mp ht)).ne'
  let f : ℝ → Fin d → (Fin L → ℤ) → ℝ := fun r α a ↦
    Real.exp
      (-((Llen α) ^ 2 / (4 * r)) * dotProduct (fun ℓ ↦ (a ℓ : ℝ)) (M⁻¹ *ᵥ fun ℓ ↦ (a ℓ : ℝ)))
  have hf_sum (r : ℝ) (hr : 0 < r) (α : Fin d) : Summable (f r α) := by
    have hLα := hLlen α
    have hτ : 0 < (Llen α) ^ 2 / (4 * r * Real.pi) := by positivity
    refine (summable_cexp_neg_quadraticForm hMinv hτ 0 0).norm.congr fun a ↦ ?_
    rw [Complex.norm_exp]; congr 1
    simp only [Pi.zero_apply, add_zero, zero_dotProduct, Complex.ofReal_zero, mul_zero]
    rw [show (-Real.pi * (((Llen α) ^ 2 / (4 * r * Real.pi) : ℝ) : ℂ) *
        ((dotProduct (fun i ↦ (a i : ℝ)) (M⁻¹ *ᵥ fun i ↦ (a i : ℝ)) : ℝ) : ℂ)) =
        ((-((Llen α) ^ 2 / (4 * r)) *
          dotProduct (fun ℓ ↦ (a ℓ : ℝ)) (M⁻¹ *ᵥ fun ℓ ↦ (a ℓ : ℝ)) : ℝ) : ℂ) by
      push_cast; field_simp [Real.pi_ne_zero], Complex.ofReal_re]
  have hprod_eq (r : ℝ) (hr : 0 < r) (w : Fin d → Fin L → ℤ) :
      Real.exp (- barredWindingQuad hI G Llen t w / r) = ∏ α : Fin d, f r α (w α) := by
    dsimp only [f]
    rw [← Real.exp_sum, barredWindingQuad, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [barredA_eq_barredU_smul_inv hI G hT (mem_unitCube.mp ht), Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul]
    dsimp only [M]
    field_simp [hU_ne, hr.ne']
  have hS_prod (r : ℝ) (hr : 0 < r) :
      Summable (fun w : Fin d → Fin L → ℤ ↦ Real.exp (- barredWindingQuad hI G Llen t w / r)) ∧
        (∑' w : Fin d → Fin L → ℤ, Real.exp (- barredWindingQuad hI G Llen t w / r)) =
          ∏ α : Fin d, ∑' a : Fin L → ℤ, f r α a := by
    obtain ⟨h1, h2⟩ := summable_and_tsum_prod_real_pi (f r)
      (fun _ _ ↦ (Real.exp_pos _).le) (hf_sum r hr)
    exact ⟨h1.congr fun w ↦ (hprod_eq r hr w).symm, by simp_rw [hprod_eq r hr]; exact h2⟩
  refine ⟨(hS_prod s hs).1, ?_⟩
  have hS1_eq : (∑' w : Fin d → Fin L → ℤ, Real.exp (- barredWindingQuad hI G Llen t w)) =
      ∑' w : Fin d → Fin L → ℤ, Real.exp (- barredWindingQuad hI G Llen t w / 1) :=
    tsum_congr fun _ ↦ by rw [div_one]
  rw [hS1_eq]
  have hS1_nn : 0 ≤ ∑' w : Fin d → Fin L → ℤ, Real.exp (- barredWindingQuad hI G Llen t w / 1) :=
    tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  have hpow_nn : 0 ≤ s ^ ((d : ℝ) * (L : ℝ) / 2) := Real.rpow_nonneg hs.le _
  by_cases hs1 : s ≤ 1
  · have h_le :
        (∑' w : Fin d → Fin L → ℤ, Real.exp (- barredWindingQuad hI G Llen t w / s)) ≤
          ∑' w : Fin d → Fin L → ℤ, Real.exp (- barredWindingQuad hI G Llen t w / 1) := by
      refine (hS_prod s hs).1.tsum_le_tsum (fun w ↦ Real.exp_le_exp.mpr ?_) (hS_prod 1 one_pos).1
      have hb : 0 ≤ barredWindingQuad hI G Llen t w := by
        by_cases hw : w = 0
        · simp [hw, barredWindingQuad]
        · exact (barredWindingQuad_pos_of_ne_zero hI G hT hLlen ht hw).le
      rw [div_one, neg_div, neg_le_neg_iff, le_div_iff₀ hs]
      nlinarith
    nlinarith
  · push Not at hs1
    rw [(hS_prod s hs).2, (hS_prod 1 one_pos).2]
    have hfactor_le (α : Fin d) :
        (∑' a : Fin L → ℤ, f s α a) ≤ s ^ ((L : ℝ) / 2) * ∑' a : Fin L → ℤ, f 1 α a := by
      have hLα := hLlen α
      have hjac (r : ℝ) (hr : 0 < r) :
          ((Llen α) ^ L / (r ^ ((L : ℝ) / 2) * (4 * Real.pi) ^ ((L : ℝ) / 2) *
              M.det ^ ((1 : ℝ) / 2))) * (∑' a : Fin L → ℤ, f r α a) =
            ∑' k : Fin L → ℤ, Real.exp (-(4 * Real.pi ^ 2 / (Llen α) ^ 2) *
              (r * dotProduct (fun ℓ ↦ (k ℓ : ℝ)) (M *ᵥ fun ℓ ↦ (k ℓ : ℝ)))) := by
        have hLr : 0 < Llen α / Real.sqrt r := div_pos hLα (Real.sqrt_pos.mpr hr)
        have hid := congrArg Complex.re (tsum_cexp_neg_matsubara_quadraticForm hM hLr 0)
        rw [Complex.ofReal_re] at hid
        have hlhs :
            (∑' w : Fin L → ℤ,
              Real.exp (-(4 * Real.pi ^ 2 / (Llen α / Real.sqrt r) ^ 2) *
                dotProduct (fun ℓ ↦ (w ℓ : ℝ) - (M⁻¹ *ᵥ (0 : Fin L → ℝ)) ℓ)
                  (M *ᵥ fun ℓ ↦ (w ℓ : ℝ) - (M⁻¹ *ᵥ (0 : Fin L → ℝ)) ℓ))) =
            ∑' k : Fin L → ℤ, Real.exp (-(4 * Real.pi ^ 2 / (Llen α) ^ 2) *
              (r * dotProduct (fun ℓ ↦ (k ℓ : ℝ)) (M *ᵥ fun ℓ ↦ (k ℓ : ℝ)))) := by
          refine tsum_congr fun k ↦ ?_
          simp only [Matrix.mulVec_zero, Pi.zero_apply, sub_zero, div_pow, Real.sq_sqrt hr.le]
          congr 1; field_simp [hLα.ne', hr.ne']
        have hrhs_sum :
            (∑' a : Fin L → ℤ,
              Complex.exp (-(((Llen α / Real.sqrt r) ^ 2 / 4 : ℝ) : ℂ) *
                (dotProduct (fun ℓ ↦ (a ℓ : ℝ)) (M⁻¹ *ᵥ fun ℓ ↦ (a ℓ : ℝ)) : ℝ) +
                2 * Real.pi * Complex.I * (dotProduct (fun ℓ ↦ (a ℓ : ℝ)) (M⁻¹ *ᵥ 0) : ℝ))) =
            ((∑' a : Fin L → ℤ, f r α a : ℝ) : ℂ) := by
          rw [Complex.ofReal_tsum]
          refine tsum_congr fun a ↦ ?_
          simp only [Matrix.mulVec_zero, dotProduct_zero, Complex.ofReal_zero, mul_zero, add_zero,
            f]
          rw [Complex.ofReal_exp]
          congr 1
          rw [← Complex.ofReal_neg, ← Complex.ofReal_mul]
          congr 1
          rw [neg_mul, neg_mul]
          congr 1
          congr 1
          rw [div_pow, Real.sq_sqrt hr.le]
          field_simp [hr.ne']
        have hsqrt_pow : (Real.sqrt r) ^ L = r ^ ((L : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]; ring_nf
        rw [hlhs, hrhs_sum, ← Complex.ofReal_mul, Complex.ofReal_re, div_pow, hsqrt_pow] at hid
        rw [hid, div_div, ← mul_assoc]
      have htheta_sum (r : ℝ) (hr : 0 < r) :
          Summable fun k : Fin L → ℤ ↦ Real.exp (-(4 * Real.pi ^ 2 / (Llen α) ^ 2) *
            (r * dotProduct (fun ℓ ↦ (k ℓ : ℝ)) (M *ᵥ fun ℓ ↦ (k ℓ : ℝ)))) := by
        have hτ : 0 < 4 * Real.pi * r / (Llen α) ^ 2 := by positivity
        refine (summable_cexp_neg_quadraticForm hM hτ 0 0).norm.congr fun k ↦ ?_
        rw [Complex.norm_exp]; congr 1
        simp only [Pi.zero_apply, add_zero, zero_dotProduct, Complex.ofReal_zero, mul_zero]
        rw [show (-Real.pi * ((4 * Real.pi * r / (Llen α) ^ 2 : ℝ) : ℂ) *
            ((dotProduct (fun i ↦ (k i : ℝ)) (M *ᵥ fun i ↦ (k i : ℝ)) : ℝ) : ℂ)) =
            ((-(4 * Real.pi ^ 2 / (Llen α) ^ 2) *
              (r * dotProduct (fun ℓ ↦ (k ℓ : ℝ)) (M *ᵥ fun ℓ ↦ (k ℓ : ℝ))) : ℝ) : ℂ) by
          push_cast; ring, Complex.ofReal_re]
      have h_k_le :
          (∑' k : Fin L → ℤ, Real.exp (-(4 * Real.pi ^ 2 / (Llen α) ^ 2) *
              (s * dotProduct (fun ℓ ↦ (k ℓ : ℝ)) (M *ᵥ fun ℓ ↦ (k ℓ : ℝ))))) ≤
            ∑' k : Fin L → ℤ, Real.exp (-(4 * Real.pi ^ 2 / (Llen α) ^ 2) *
              (1 * dotProduct (fun ℓ ↦ (k ℓ : ℝ)) (M *ᵥ fun ℓ ↦ (k ℓ : ℝ)))) := by
        refine (htheta_sum s hs).tsum_le_tsum (fun k ↦ Real.exp_le_exp.mpr ?_)
          (htheta_sum 1 one_pos)
        have hq_nn : 0 ≤ dotProduct (fun ℓ ↦ (k ℓ : ℝ)) (M *ᵥ fun ℓ ↦ (k ℓ : ℝ)) := by
          by_cases hk : (fun ℓ : Fin L ↦ (k ℓ : ℝ)) = 0
          · simp [hk]
          · exact (hM.dotProduct_mulVec_pos hk).le
        have hcq : 0 ≤ (4 * Real.pi ^ 2 / (Llen α) ^ 2) *
            dotProduct (fun ℓ ↦ (k ℓ : ℝ)) (M *ᵥ fun ℓ ↦ (k ℓ : ℝ)) :=
          mul_nonneg (by positivity) hq_nn
        nlinarith
      rw [← hjac s hs, ← hjac 1 one_pos, Real.one_rpow, one_mul] at h_k_le
      have hdet_pos : 0 < M.det := hM.det_pos
      have hc_pos : 0 < (Llen α) ^ L /
          ((4 * Real.pi) ^ ((L : ℝ) / 2) * M.det ^ ((1 : ℝ) / 2)) := by positivity
      have hsL_pos : 0 < s ^ ((L : ℝ) / 2) := Real.rpow_pos_of_pos hs _
      have hmul := mul_le_mul_of_nonneg_left h_k_le (div_pos hsL_pos hc_pos).le
      have h1 : (s ^ ((L : ℝ) / 2) / ((Llen α) ^ L /
            ((4 * Real.pi) ^ ((L : ℝ) / 2) * M.det ^ ((1 : ℝ) / 2)))) *
          (((Llen α) ^ L / (s ^ ((L : ℝ) / 2) * (4 * Real.pi) ^ ((L : ℝ) / 2) *
            M.det ^ ((1 : ℝ) / 2))) * ∑' a : Fin L → ℤ, f s α a) =
          ∑' a : Fin L → ℤ, f s α a := by
        have hL_ne : (Llen α) ^ L ≠ 0 := pow_ne_zero L hLα.ne'
        have h4_ne : (4 * Real.pi) ^ ((L : ℝ) / 2) ≠ 0 := by positivity
        have hd_ne : M.det ^ ((1 : ℝ) / 2) ≠ 0 := by positivity
        field_simp [hsL_pos.ne', hL_ne, h4_ne, hd_ne]
      have h2 : (s ^ ((L : ℝ) / 2) / ((Llen α) ^ L /
            ((4 * Real.pi) ^ ((L : ℝ) / 2) * M.det ^ ((1 : ℝ) / 2)))) *
          (((Llen α) ^ L / ((4 * Real.pi) ^ ((L : ℝ) / 2) *
            M.det ^ ((1 : ℝ) / 2))) * ∑' a : Fin L → ℤ, f 1 α a) =
          s ^ ((L : ℝ) / 2) * ∑' a : Fin L → ℤ, f 1 α a := by
        field_simp [hc_pos.ne']
      linarith
    have hprod_step := prod_le_prod_nonneg_aux Finset.univ
      (fun α _ ↦ tsum_nonneg fun _ ↦ (Real.exp_pos _).le) fun α _ ↦ hfactor_le α
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_natCast (s ^ ((L : ℝ) / 2)) d, ← Real.rpow_mul hs.le,
      show (L : ℝ) / 2 * (d : ℝ) = (d : ℝ) * (L : ℝ) / 2 by ring] at hprod_step
    have hP1_nn : 0 ≤ ∏ α : Fin d, ∑' a : Fin L → ℤ, f 1 α a :=
      Finset.prod_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ (Real.exp_pos _).le
    nlinarith

private lemma tsum_lintegral_radialKernel_lt_top (Dnc : ℕ) {d n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α) {t : Fin m → ℝ} (ht : t ∈ unitCube m)
    {a : ℝ} (ha : 0 < a) (hν : ((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2 < (m + 1 : ℝ)) :
    (∑' w : Fin d → Fin L → ℤ,
      ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal
          (s ^ ((m + 1 : ℝ) - ((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2 - 1) *
            Real.exp (-a * s - barredWindingQuad hI G Llen t w / s))) < ⊤ := by
  let ν : ℝ := (m + 1 : ℝ) - ((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2
  have hν_pos : 0 < ν := sub_pos.mpr hν
  let ν₂ : ℝ := ν + (d : ℝ) * (L : ℝ) / 2
  have hν₂_pos : 0 < ν₂ := add_pos_of_pos_of_nonneg hν_pos (by positivity)
  let g : (Fin d → Fin L → ℤ) → ℝ → ℝ := fun w s ↦
    s ^ (ν - 1) * Real.exp (-a * s - barredWindingQuad hI G Llen t w / s)
  rw [← MeasureTheory.lintegral_tsum fun w ↦ (by fun_prop : Measurable _).aemeasurable]
  let S₁ : ℝ := ∑' w : Fin d → Fin L → ℤ, Real.exp (- barredWindingQuad hI G Llen t w)
  have hS₁_nn : 0 ≤ S₁ := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  let maj : ℝ → ℝ := fun s ↦
    S₁ * (s ^ (ν - 1) * Real.exp (-a * s) + s ^ (ν₂ - 1) * Real.exp (-a * s))
  have hmaj_int : IntegrableOn maj (Ioi 0) :=
    ((integrableOn_Ioi_rpow_sub_one_mul_exp_neg hν_pos ha).add
      (integrableOn_Ioi_rpow_sub_one_mul_exp_neg hν₂_pos ha)).const_mul S₁
  have hmaj_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] maj := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    exact mul_nonneg hS₁_nn (add_nonneg
      (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le)
      (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le))
  have h_ae_le :
      (fun s : ℝ ↦ ∑' w : Fin d → Fin L → ℤ, ENNReal.ofReal (g w s)) ≤ᵐ[volume.restrict (Ioi 0)]
        fun s ↦ ENNReal.ofReal (maj s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    obtain ⟨hsum_s, hbound_s⟩ :=
      summable_and_tsum_exp_neg_barredWindingQuad_div hI G hT hLlen ht hs
    have hg_eq : ∀ w, g w s =
        (s ^ (ν - 1) * Real.exp (-a * s)) *
          Real.exp (- barredWindingQuad hI G Llen t w / s) := fun w ↦ by
      dsimp only [g]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hg_nn : ∀ w, 0 ≤ g w s := fun _ ↦
      mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le
    have hg_sum : Summable (fun w ↦ g w s) := by
      simp_rw [hg_eq]; exact hsum_s.mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg hg_nn hg_sum]
    refine ENNReal.ofReal_le_ofReal ?_
    simp_rw [hg_eq]; rw [tsum_mul_left]
    have hmul := mul_le_mul_of_nonneg_left hbound_s
      (mul_nonneg (Real.rpow_nonneg hs.le (ν - 1)) (Real.exp_pos (-a * s)).le)
    have hpow : s ^ (ν - 1) * s ^ ((d : ℝ) * (L : ℝ) / 2) = s ^ (ν₂ - 1) := by
      rw [← Real.rpow_add hs]; congr 1; dsimp only [ν₂]; ring
    have hrhs : (s ^ (ν - 1) * Real.exp (-a * s)) *
        ((1 + s ^ ((d : ℝ) * (L : ℝ) / 2)) * S₁) = maj s := by
      dsimp only [maj]
      calc (s ^ (ν - 1) * Real.exp (-a * s)) * ((1 + s ^ ((d : ℝ) * (L : ℝ) / 2)) * S₁)
          = S₁ * (s ^ (ν - 1) * Real.exp (-a * s) +
              (s ^ (ν - 1) * s ^ ((d : ℝ) * (L : ℝ) / 2)) * Real.exp (-a * s)) := by ring
        _ = S₁ * (s ^ (ν - 1) * Real.exp (-a * s) + s ^ (ν₂ - 1) * Real.exp (-a * s)) := by
            rw [hpow]
    linarith
  calc (∫⁻ s in Ioi (0 : ℝ), ∑' w : Fin d → Fin L → ℤ, ENNReal.ofReal (g w s))
      ≤ ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (maj s) := lintegral_mono_ae h_ae_le
    _ = ENNReal.ofReal (∫ s in Ioi (0 : ℝ), maj s) :=
        (ofReal_integral_eq_lintegral_ofReal hmaj_int hmaj_nn).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

private lemma summable_of_tsum_ofReal_ne_top {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    (htop : (∑' i, ENNReal.ofReal (f i)) ≠ ⊤) :
    Summable f := by
  refine summable_of_sum_le (c := (∑' i, ENNReal.ofReal (f i)).toReal) hf fun u ↦ ?_
  rw [← ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ hf i)]
  refine ENNReal.toReal_mono htop ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hf i]
  exact sum_le_tsum u

private lemma radialKernel_integral_eq_besselTerm {d n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α) {t : Fin m → ℝ} (ht : t ∈ unitCube m)
    (ν : ℝ) {a : ℝ} (ha : 0 < a) {w : Fin d → Fin L → ℤ} (hw : w ≠ 0) :
    ∫ s in Ioi (0 : ℝ), s ^ (ν - 1) * Real.exp (-a * s - barredWindingQuad hI G Llen t w / s) =
      2 * (((∑ α : Fin d, (Llen α) ^ 2 *
              dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
                (barredA hI G t *ᵥ fun ℓ ↦ (w α ℓ : ℝ))) /
            (4 * barredU (castEdges hI G) t * a)) ^ (ν / 2) *
          Real.besselK ν
            (Real.sqrt
                ((∑ α : Fin d, (Llen α) ^ 2 *
                    dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
                      (barredA hI G t *ᵥ fun ℓ ↦ (w α ℓ : ℝ))) /
                  barredU (castEdges hI G) t) *
              Real.sqrt a)) := by
  let Ubar : ℝ := barredU (castEdges hI G) t
  let Q : ℝ := ∑ α : Fin d, (Llen α) ^ 2 *
    dotProduct (fun ℓ ↦ (w α ℓ : ℝ)) (barredA hI G t *ᵥ fun ℓ ↦ (w α ℓ : ℝ))
  have hUbar_pos : 0 < Ubar := barredU_castEdges_pos hI G hT (mem_unitCube.mp ht)
  have hb_pos : 0 < barredWindingQuad hI G Llen t w :=
    barredWindingQuad_pos_of_ne_zero hI G hT hLlen ht hw
  have hb_eq : barredWindingQuad hI G Llen t w = Q / (4 * Ubar) := by
    rw [barredWindingQuad, Finset.sum_div]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  have hQ_nn : 0 ≤ Q :=
    ((div_pos_iff_of_pos_right (by positivity : 0 < 4 * Ubar)).mp (hb_eq ▸ hb_pos)).le
  rw [integral_Ioi_rpow_sub_one_mul_exp_neg_add_div ν ha hb_pos, hb_eq, div_div]
  have harg : 2 * Real.sqrt (a * (Q / (4 * Ubar))) = Real.sqrt (Q / Ubar) * Real.sqrt a := by
    have h2 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2)]
    rw [h2, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      ← Real.sqrt_mul (div_nonneg hQ_nn hUbar_pos.le)]
    congr 1; field_simp [hUbar_pos.ne']
  rw [harg, mul_assoc]

/-- Norm-summability of the nonzero winding-mode modified Bessel-K series in
`nearBulkBesselSeriesTerm` on `unitCube m`. -/
theorem summable_norm_nearBulkBesselSeriesTerm (Dnc : ℕ) {d n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    {mass : Fin (L + n) → ℝ} (hmass : ∀ i, 0 < mass i)
    {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (hν : ((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2 < (m + 1 : ℝ))
    {t : Fin m → ℝ} (ht : t ∈ unitCube m) :
    Summable fun w : {w : Fin d → Fin L → ℤ // w ≠ 0} ↦
      ‖Complex.exp
          ((2 * Real.pi * Complex.I / (barredU (castEdges hI G) t : ℂ)) *
            ((∑ α : Fin d, dotProduct (fun ℓ ↦ (w.1 α ℓ : ℝ))
              (barredA hI G t *ᵥ barredBtilde hI G (np α) t) : ℝ) : ℂ)) *
        ((((∑ α : Fin d, (Llen α) ^ 2 *
              dotProduct (fun ℓ ↦ (w.1 α ℓ : ℝ))
                (barredA hI G t *ᵥ fun ℓ ↦ (w.1 α ℓ : ℝ))) /
            (4 * barredU (castEdges hI G) t *
              (barredMassSq (fun i ↦ mass (Fin.cast hI.symm i)) t +
                barredV (castEdges hI G) (fullExternalMomentum Llen p np) t /
                  barredU (castEdges hI G) t))) ^
            (((m + 1 : ℝ) - ((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2) / 2) *
          Real.besselK ((m + 1 : ℝ) - ((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2)
            (Real.sqrt ((∑ α : Fin d, (Llen α) ^ 2 *
                dotProduct (fun ℓ ↦ (w.1 α ℓ : ℝ))
                  (barredA hI G t *ᵥ fun ℓ ↦ (w.1 α ℓ : ℝ))) /
              barredU (castEdges hI G) t) *
              Real.sqrt (barredMassSq (fun i ↦ mass (Fin.cast hI.symm i)) t +
                barredV (castEdges hI G) (fullExternalMomentum Llen p np) t /
                  barredU (castEdges hI G) t)) : ℝ) : ℂ)‖ := by
  let ν : ℝ := (m + 1 : ℝ) - ((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2
  let a : ℝ := barredMassSq (fun i ↦ mass (Fin.cast hI.symm i)) t +
    barredV (castEdges hI G) (fullExternalMomentum Llen p np) t / barredU (castEdges hI G) t
  have ha : 0 < a := barredMassSq_add_barredV_div_barredU_pos hI G hT hmass Llen p np ht
  let g : (Fin d → Fin L → ℤ) → ℝ → ℝ := fun w s ↦
    s ^ (ν - 1) * Real.exp (-a * s - barredWindingQuad hI G Llen t w / s)
  have hsub_lt :
      (∑' w : {w : Fin d → Fin L → ℤ // w ≠ 0},
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (g w.1 s)) < ⊤ :=
    (tsum_comp_le_tsum_of_injective Subtype.val_injective
      (fun w ↦ ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (g w s))).trans_lt
      (tsum_lintegral_radialKernel_lt_top Dnc hI G hT hLlen ht ha hν)
  have hI_nn (w : {w : Fin d → Fin L → ℤ // w ≠ 0}) : 0 ≤ ∫ s in Ioi (0 : ℝ), g w.1 s :=
    setIntegral_nonneg measurableSet_Ioi fun s (hs : 0 < s) ↦
      mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le
  have hI_sum : Summable (fun w : {w : Fin d → Fin L → ℤ // w ≠ 0} ↦
      ∫ s in Ioi (0 : ℝ), g w.1 s) := by
    refine summable_of_tsum_ofReal_ne_top hI_nn ?_
    rw [show (∑' w : {w : Fin d → Fin L → ℤ // w ≠ 0},
          ENNReal.ofReal (∫ s in Ioi (0 : ℝ), g w.1 s)) =
        ∑' w : {w : Fin d → Fin L → ℤ // w ≠ 0},
          ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (g w.1 s) from
      tsum_congr fun w ↦ ofReal_integral_eq_lintegral_ofReal
        (integrableOn_Ioi_rpow_sub_one_mul_exp_neg_add_div ν ha
          (barredWindingQuad_pos_of_ne_zero hI G hT hLlen ht w.2)) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
          exact mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le)]
    exact hsub_lt.ne
  refine (hI_sum.mul_left (1 / 2 : ℝ)).congr fun w ↦ ?_
  change (1 / 2 : ℝ) * ∫ s in Ioi (0 : ℝ), g w.1 s = ‖barredWindingPhase hI G np t w.1 * _‖
  rw [norm_mul, norm_barredWindingPhase, one_mul, Complex.norm_real]
  have h_eval := radialKernel_integral_eq_besselTerm hI G hT hLlen ht ν ha w.2
  have h0 : 0 ≤ ∫ s in Ioi (0 : ℝ), g w.1 s := hI_nn w
  dsimp only [g] at h0 ⊢
  rw [Real.norm_of_nonneg (by linarith [h_eval])]
  linarith [h_eval]

/-- Complex summability of the nonzero winding-mode modified Bessel-K series in
`nearBulkBesselSeriesTerm` on `unitCube m`. -/
theorem summable_nearBulkBesselSeriesTerm (Dnc : ℕ) {d n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    {mass : Fin (L + n) → ℝ} (hmass : ∀ i, 0 < mass i)
    {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (hν : ((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2 < (m + 1 : ℝ))
    {t : Fin m → ℝ} (ht : t ∈ unitCube m) :
    Summable fun w : {w : Fin d → Fin L → ℤ // w ≠ 0} ↦
      Complex.exp
        ((2 * Real.pi * Complex.I / (barredU (castEdges hI G) t : ℂ)) *
          ((∑ α : Fin d, dotProduct (fun ℓ ↦ (w.1 α ℓ : ℝ))
            (barredA hI G t *ᵥ barredBtilde hI G (np α) t) : ℝ) : ℂ)) *
      ((((∑ α : Fin d, (Llen α) ^ 2 *
            dotProduct (fun ℓ ↦ (w.1 α ℓ : ℝ))
              (barredA hI G t *ᵥ fun ℓ ↦ (w.1 α ℓ : ℝ))) /
          (4 * barredU (castEdges hI G) t *
            (barredMassSq (fun i ↦ mass (Fin.cast hI.symm i)) t +
              barredV (castEdges hI G) (fullExternalMomentum Llen p np) t /
                barredU (castEdges hI G) t))) ^
          (((m + 1 : ℝ) - ((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2) / 2) *
        Real.besselK ((m + 1 : ℝ) - ((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2)
          (Real.sqrt ((∑ α : Fin d, (Llen α) ^ 2 *
              dotProduct (fun ℓ ↦ (w.1 α ℓ : ℝ))
                (barredA hI G t *ᵥ fun ℓ ↦ (w.1 α ℓ : ℝ))) /
            barredU (castEdges hI G) t) *
            Real.sqrt (barredMassSq (fun i ↦ mass (Fin.cast hI.symm i)) t +
              barredV (castEdges hI G) (fullExternalMomentum Llen p np) t /
                barredU (castEdges hI G) t)) : ℝ) : ℂ) :=
  (summable_norm_nearBulkBesselSeriesTerm Dnc hI G hT hmass hLlen p np hν ht).of_norm

private lemma nearBulkSectorIntegrand_eq_pref_mul_tsum (Dnc : ℕ) {d n L m : ℕ}
    (hI : L + n = m + 1) (C_G : ℝ) (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (mass : Fin (L + n) → ℝ) (Llen : Fin d → ℝ)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    {s : ℝ} (hs : 0 < s) (t : Fin m → ℝ) :
    nearBulkSectorIntegrand Dnc hI C_G G mass Llen p np s t =
      ((C_G * sectorJacobian m t /
          ((4 * Real.pi) ^ (((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2) *
            (barredU (castEdges hI G) t) ^ (((Dnc + d : ℕ) : ℝ) / 2)) : ℝ) : ℂ) *
        ∑' w : Fin d → Fin L → ℤ,
          barredWindingPhase hI G np t w *
            ((s ^ ((m + 1 : ℝ) - ((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2 - 1) *
              Real.exp (-(barredMassSq (fun i ↦ mass (Fin.cast hI.symm i)) t +
                  barredV (castEdges hI G) (fullExternalMomentum Llen p np) t /
                    barredU (castEdges hI G) t) * s -
                barredWindingQuad hI G Llen t w / s) : ℝ) : ℂ) := by
  let D : ℝ := ((Dnc + d : ℕ) : ℝ)
  let Ubar : ℝ := barredU (castEdges hI G) t
  let Vbar : ℝ := barredV (castEdges hI G) (fullExternalMomentum Llen p np) t
  let Msq : ℝ := barredMassSq (fun i ↦ mass (Fin.cast hI.symm i)) t
  let a : ℝ := Msq + Vbar / Ubar
  have hs_pow : s ^ m / s ^ (D * (L : ℝ) / 2) = s ^ ((m + 1 : ℝ) - D * (L : ℝ) / 2 - 1) := by
    rw [← Real.rpow_natCast s m, ← Real.rpow_sub hs]; congr 1; ring
  have hexp_a : Real.exp (-s * Msq) * Real.exp (-s * (Vbar / Ubar)) = Real.exp (-a * s) := by
    rw [← Real.exp_add]; congr 1; dsimp only [a]; ring
  have hpref :
      C_G * s ^ m * sectorJacobian m t *
          (Real.exp (-s * Msq) / (4 * Real.pi) ^ (D * (L : ℝ) / 2)) *
          (Real.exp (-s * (Vbar / Ubar)) / (s ^ (D * (L : ℝ) / 2) * Ubar ^ (D / 2))) =
        (C_G * sectorJacobian m t / ((4 * Real.pi) ^ (D * (L : ℝ) / 2) * Ubar ^ (D / 2))) *
          (s ^ ((m + 1 : ℝ) - D * (L : ℝ) / 2 - 1) * Real.exp (-a * s)) := by
    rw [show C_G * s ^ m * sectorJacobian m t *
          (Real.exp (-s * Msq) / (4 * Real.pi) ^ (D * (L : ℝ) / 2)) *
          (Real.exp (-s * (Vbar / Ubar)) / (s ^ (D * (L : ℝ) / 2) * Ubar ^ (D / 2))) =
        (C_G * sectorJacobian m t / ((4 * Real.pi) ^ (D * (L : ℝ) / 2) * Ubar ^ (D / 2))) *
          ((s ^ m / s ^ (D * (L : ℝ) / 2)) *
            (Real.exp (-s * Msq) * Real.exp (-s * (Vbar / Ubar)))) by ring,
      hs_pow, hexp_a]
  rw [nearBulkSectorIntegrand_def]
  change ((C_G * s ^ m * sectorJacobian m t *
      (Real.exp (-s * Msq) / (4 * Real.pi) ^ (D * (L : ℝ) / 2)) *
      (Real.exp (-s * (Vbar / Ubar)) / (s ^ (D * (L : ℝ) / 2) * Ubar ^ (D / 2))) : ℝ) : ℂ) * _ = _
  rw [hpref, Complex.ofReal_mul, mul_assoc, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun w ↦ ?_
  have hexp_w :
      Complex.exp (- ((1 / s * barredWindingQuad hI G Llen t w : ℝ) : ℂ) +
        (2 * Real.pi * Complex.I / (Ubar : ℂ)) *
          ((∑ α : Fin d, dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
            (barredA hI G t *ᵥ barredBtilde hI G (np α) t) : ℝ) : ℂ)) =
        ((Real.exp (- barredWindingQuad hI G Llen t w / s) : ℝ) : ℂ) *
          barredWindingPhase hI G np t w := by
    rw [Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp, barredWindingPhase]
    congr 2; ring
  change _ * Complex.exp (- ((1 / s * barredWindingQuad hI G Llen t w : ℝ) : ℂ) + _) = _
  rw [hexp_w, ← mul_assoc, ← Complex.ofReal_mul, mul_comm]
  congr 2
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma tsum_split_zero_compl {β E : Type*}
    [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E] [T2Space E]
    [Zero β] {f : β → E} (hf : Summable f) :
    (∑' w : β, f w) = f 0 + ∑' w : {w : β // w ≠ 0}, f w.1 := by
  rw [← hf.tsum_subtype_add_tsum_subtype_compl ({0} : Set β)]
  congr 1
  have hfin : ({0} : Set β) = (({0} : Finset β) : Set β) := by simp
  rw [hfin, Finset.tsum_subtype', Finset.sum_singleton]

/-- Radial proper-time integrability of `nearBulkSectorIntegrand` on `(0, ∞)` at `t ∈ unitCube m`
when `∀ i, 0 < mass i` and `((Dnc + d) * L) / 2 < m + 1`. -/
theorem integrableOn_nearBulkSectorIntegrand (Dnc : ℕ) {d n L m : ℕ} (hI : L + n = m + 1)
    (C_G : ℝ) (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (hT : IsTrailingSpanningTree G) {mass : Fin (L + n) → ℝ} (hmass : ∀ i, 0 < mass i)
    {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (hν : ((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2 < (m + 1 : ℝ))
    {t : Fin m → ℝ} (ht : t ∈ unitCube m) :
    IntegrableOn (fun s ↦ nearBulkSectorIntegrand Dnc hI C_G G mass Llen p np s t) (Ioi 0) := by
  let ν : ℝ := (m + 1 : ℝ) - ((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2
  let a : ℝ := barredMassSq (fun i ↦ mass (Fin.cast hI.symm i)) t +
    barredV (castEdges hI G) (fullExternalMomentum Llen p np) t / barredU (castEdges hI G) t
  have ha : 0 < a := barredMassSq_add_barredV_div_barredU_pos hI G hT hmass Llen p np ht
  let F : (Fin d → Fin L → ℤ) → ℝ → ℂ := fun w s ↦
    barredWindingPhase hI G np t w *
      ((s ^ (ν - 1) * Real.exp (-a * s - barredWindingQuad hI G Llen t w / s) : ℝ) : ℂ)
  have htsum_int : IntegrableOn (fun s ↦ ∑' w, F w s) (Ioi 0) := by
    refine ⟨(Measurable.tsum fun w ↦ by
        dsimp only [F]; fun_prop).aemeasurable.aestronglyMeasurable,
      ?_⟩
    rw [HasFiniteIntegral]
    have h_le :
        (fun s : ℝ ↦ ‖∑' w, F w s‖ₑ) ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
          fun s ↦ ∑' w, ENNReal.ofReal
            (s ^ (ν - 1) * Real.exp (-a * s - barredWindingQuad hI G Llen t w / s)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun w ↦ ?_)
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [F]
      rw [norm_mul, norm_barredWindingPhase, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le)]
    refine (lintegral_mono_ae h_le).trans_lt ?_
    rw [MeasureTheory.lintegral_tsum fun w ↦ (by fun_prop : Measurable _).aemeasurable]
    exact tsum_lintegral_radialKernel_lt_top Dnc hI G hT hLlen ht ha hν
  exact IntegrableOn.congr_fun (htsum_int.const_mul _)
    (fun s (hs : 0 < s) ↦
      (nearBulkSectorIntegrand_eq_pref_mul_tsum Dnc hI C_G G mass Llen p np hs t).symm)
    measurableSet_Ioi

/-- **Proper-Time Euler Gamma and Bessel-K Integration (``)**:
integrating `nearBulkSectorIntegrand` over `s ∈ (0, ∞)` yields `nearBulkAngularIntegrand`
(`nearBulkZeroTerm + nearBulkBesselSeriesTerm`) for every `t ∈ unitCube m`. -/
theorem integral_nearBulkSectorIntegrand_eq (Dnc : ℕ) {d n L m : ℕ} (hI : L + n = m + 1)
    (C_G : ℝ) (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (hT : IsTrailingSpanningTree G) {mass : Fin (L + n) → ℝ} (hmass : ∀ i, 0 < mass i)
    {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (hν : ((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2 < (m + 1 : ℝ))
    {t : Fin m → ℝ} (ht : t ∈ unitCube m) :
    ∫ s in Ioi (0 : ℝ), nearBulkSectorIntegrand Dnc hI C_G G mass Llen p np s t =
      nearBulkAngularIntegrand Dnc hI C_G G mass Llen p np t := by
  let D : ℝ := ((Dnc + d : ℕ) : ℝ)
  let ν : ℝ := (m + 1 : ℝ) - D * (L : ℝ) / 2
  have hν_pos : 0 < ν := sub_pos.mpr hν
  let Ubar : ℝ := barredU (castEdges hI G) t
  let Vbar : ℝ := barredV (castEdges hI G) (fullExternalMomentum Llen p np) t
  let Msq : ℝ := barredMassSq (fun i ↦ mass (Fin.cast hI.symm i)) t
  let a : ℝ := Msq + Vbar / Ubar
  have ha : 0 < a := barredMassSq_add_barredV_div_barredU_pos hI G hT hmass Llen p np ht
  let c_pref : ℝ :=
    C_G * sectorJacobian m t / ((4 * Real.pi) ^ (D * (L : ℝ) / 2) * Ubar ^ (D / 2))
  let F : (Fin d → Fin L → ℤ) → ℝ → ℂ := fun w s ↦
    barredWindingPhase hI G np t w *
      ((s ^ (ν - 1) * Real.exp (-a * s - barredWindingQuad hI G Llen t w / s) : ℝ) : ℂ)
  have hF_meas : ∀ w, AEStronglyMeasurable (F w) (volume.restrict (Ioi (0 : ℝ))) := fun w ↦
    (by fun_prop : Measurable _).aemeasurable.aestronglyMeasurable
  have hF_enorm (w : Fin d → Fin L → ℤ) :
      ∫⁻ s in Ioi (0 : ℝ), ‖F w s‖ₑ =
        ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal
            (s ^ (ν - 1) * Real.exp (-a * s - barredWindingQuad hI G Llen t w / s)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    rw [← ofReal_norm]; dsimp only [F]
    rw [norm_mul, norm_barredWindingPhase, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le)]
  have hF_ne_top : (∑' w, ∫⁻ s in Ioi (0 : ℝ), ‖F w s‖ₑ) ≠ ⊤ := by
    simp_rw [hF_enorm]
    exact (tsum_lintegral_radialKernel_lt_top Dnc hI G hT hLlen ht ha hν).ne
  rw [show ∫ s in Ioi (0 : ℝ), nearBulkSectorIntegrand Dnc hI C_G G mass Llen p np s t =
        (c_pref : ℂ) * ∫ s in Ioi (0 : ℝ), ∑' w, F w s by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦
        nearBulkSectorIntegrand_eq_pref_mul_tsum Dnc hI C_G G mass Llen p np hs t,
    MeasureTheory.integral_tsum hF_meas hF_ne_top]
  let I_w : (Fin d → Fin L → ℤ) → ℂ := fun w ↦ ∫ s in Ioi (0 : ℝ), F w s
  have hIw_sum : Summable I_w := by
    refine Summable.of_norm ?_
    have hnorm_sum : Summable (fun w : Fin d → Fin L → ℤ ↦ ∫ s in Ioi (0 : ℝ), ‖F w s‖) := by
      refine summable_of_tsum_ofReal_ne_top
        (fun _ ↦ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _) ?_
      rw [show (∑' w, ENNReal.ofReal (∫ s in Ioi (0 : ℝ), ‖F w s‖)) =
          ∑' w, ∫⁻ s in Ioi (0 : ℝ), ‖F w s‖ₑ from tsum_congr fun w ↦ by
        have hw_int : IntegrableOn (F w) (Ioi 0) :=
          ⟨hF_meas w, (le_tsum (fun w' ↦ ∫⁻ s in Ioi (0 : ℝ), ‖F w' s‖ₑ) w).trans_lt
            hF_ne_top.lt_top⟩
        rw [ofReal_integral_eq_lintegral_ofReal hw_int.norm
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)]
        exact lintegral_congr fun _ ↦ ofReal_norm _]
      exact hF_ne_top
    exact hnorm_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun _ ↦ norm_integral_le_integral_norm _
  change (c_pref : ℂ) * (∑' w, I_w w) = _
  rw [tsum_split_zero_compl hIw_sum, mul_add, nearBulkAngularIntegrand_def]
  congr 1
  · have hF0 : I_w 0 = ((Real.Gamma ν * a ^ (-ν) : ℝ) : ℂ) := by
      have h0_eq : ∀ s : ℝ, F 0 s = Complex.ofRealLI (s ^ (ν - 1) * Real.exp (-a * s)) :=
        fun _ ↦ by simp [F, barredWindingPhase, barredWindingQuad]
      dsimp only [I_w]; simp_rw [h0_eq]
      rw [Complex.ofRealLI.integral_comp_comm, integral_Ioi_rpow_sub_one_mul_exp_neg hν_pos ha]
      rfl
    rw [hF0, ← Complex.ofReal_mul, nearBulkZeroTerm_def, Real.rpow_neg ha.le]
    congr 1; dsimp only [c_pref, D, ν, Ubar, a, Msq, Vbar]; ring
  · have hFw (w : {w : Fin d → Fin L → ℤ // w ≠ 0}) :
        I_w w.1 = (2 : ℂ) * (barredWindingPhase hI G np t w.1 *
          ((((∑ α : Fin d, (Llen α) ^ 2 *
                dotProduct (fun ℓ ↦ (w.1 α ℓ : ℝ))
                  (barredA hI G t *ᵥ fun ℓ ↦ (w.1 α ℓ : ℝ))) /
              (4 * Ubar * a)) ^ (ν / 2) *
            Real.besselK ν
              (Real.sqrt ((∑ α : Fin d, (Llen α) ^ 2 *
                  dotProduct (fun ℓ ↦ (w.1 α ℓ : ℝ))
                    (barredA hI G t *ᵥ fun ℓ ↦ (w.1 α ℓ : ℝ))) / Ubar) *
                Real.sqrt a) : ℝ) : ℂ)) := by
      dsimp only [I_w, F]
      rw [integral_const_mul, show (∫ s in Ioi (0 : ℝ),
          ((s ^ (ν - 1) * Real.exp (-a * s - barredWindingQuad hI G Llen t w.1 / s) : ℝ) : ℂ)) =
          ((∫ s in Ioi (0 : ℝ),
            s ^ (ν - 1) * Real.exp (-a * s - barredWindingQuad hI G Llen t w.1 / s) : ℝ) : ℂ) from
        Complex.ofRealLI.integral_comp_comm _,
        radialKernel_integral_eq_besselTerm hI G hT hLlen ht ν ha w.2]
      push_cast; ring
    simp_rw [hFw, tsum_mul_left]
    rw [← mul_assoc, nearBulkBesselSeriesTerm_def]
    congr 1
    dsimp only [c_pref, D, Ubar]; push_cast; ring

/-! ### 3. Full Positive-Orthant Amplitude Reduction (``) -/

private lemma posOrthant_cast_integrableOn {I₁ I₂ : ℕ} (h : I₁ = I₂) (g : (Fin I₁ → ℝ) → ℂ) :
    IntegrableOn g (posOrthant I₁) ↔
      IntegrableOn (fun y : Fin I₂ → ℝ ↦ g (fun i ↦ y (Fin.cast h i))) (posOrthant I₂) := by
  subst h; rfl

private lemma posOrthant_cast_integral {I₁ I₂ : ℕ} (h : I₁ = I₂) (g : (Fin I₁ → ℝ) → ℂ) :
    (∫ x in posOrthant I₁, g x) = ∫ y in posOrthant I₂, g (fun i ↦ y (Fin.cast h i)) := by
  subst h; rfl

/-- Integrability of `nearBulkIntegrand` on `posOrthant (L + n)` follows from integrability of
`compactifiedSimplifiedIntegrand` whenever `IsTrailingSpanningTree G` and `∀ α, 0 < Llen α`. -/
theorem integrableOn_nearBulkIntegrand (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    (mass : Fin (L + n) → ℝ) {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (hint : IntegrableOn (compactifiedSimplifiedIntegrand Dnc C_G G mass Llen p np)
      (posOrthant (L + n))) :
    IntegrableOn (nearBulkIntegrand Dnc C_G G mass Llen p np) (posOrthant (L + n)) :=
  IntegrableOn.congr_fun (Complex.ofRealCLM.integrable_comp hint)
    (fun _ hu ↦
      compactifiedSimplifiedIntegrand_eq_nearBulkIntegrand Dnc C_G G hT mass hLlen p np hu)
    (measurableSet_posOrthant (L + n))

/-- Integrability of `nearBulkAngularIntegrand` on `unitCube m` whenever
`compactifiedSimplifiedIntegrand` is integrable on `posOrthant (L + n)`. -/
theorem integrableOn_nearBulkAngularIntegrand (Dnc : ℕ) {d n L m : ℕ} (hI : L + n = m + 1)
    (C_G : ℝ) (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (hT : IsTrailingSpanningTree G) {mass : Fin (L + n) → ℝ} (hmass : ∀ i, 0 < mass i)
    {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (hν : ((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2 < (m + 1 : ℝ))
    (hint : IntegrableOn (compactifiedSimplifiedIntegrand Dnc C_G G mass Llen p np)
      (posOrthant (L + n))) :
    IntegrableOn (nearBulkAngularIntegrand Dnc hI C_G G mass Llen p np) (unitCube m) := by
  let f_m : (Fin (m + 1) → ℝ) → ℂ := fun y ↦
    nearBulkIntegrand Dnc C_G G mass Llen p np (fun i ↦ y (Fin.cast hI i))
  have hfm : IntegrableOn f_m (posOrthant (m + 1)) :=
    (posOrthant_cast_integrableOn hI _).mp
      (integrableOn_nearBulkIntegrand Dnc C_G G hT mass hLlen p np hint)
  have hprod : Integrable
      (fun q : ℝ × (Fin m → ℝ) ↦
        (q.1 ^ m * sectorJacobian m q.2 : ℝ) • f_m (sectorCoord m q.1 q.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (unitCube m))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (integrableOn_sector_iff sectorCoord_zero sectorCoord_succ m f_m).mp hfm
  refine IntegrableOn.congr_fun hprod.integral_prod_right (fun t ht ↦ ?_)
    (measurableSet_unitCube m)
  dsimp only
  rw [show (∫ s in Ioi (0 : ℝ), (s ^ m * sectorJacobian m t : ℝ) • f_m (sectorCoord m s t)) =
      ∫ s in Ioi (0 : ℝ), nearBulkSectorIntegrand Dnc hI C_G G mass Llen p np s t from
    setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ by
      rw [Complex.real_smul]
      exact sectorJacobian_mul_nearBulkIntegrand_eq Dnc hI C_G G mass Llen p np hs ht hT,
    integral_nearBulkSectorIntegrand_eq Dnc hI C_G G hT hmass hLlen p np hν ht]

/-- **Near-Bulk Sectorized Amplitude Representation (``)**:
for massive graphs (`∀ i, 0 < mass i`) satisfying `IsTrailingSpanningTree G`, `∀ α, 0 < Llen α`,
UV proper-time convergence `((Dnc + d) * L) / 2 < m + 1`, and integrability of
`compactifiedSimplifiedIntegrand` on `posOrthant (L + n)`, `nearBulkAmplitude` equals the
unit-cube angular integral of `nearBulkAngularIntegrand`. -/
theorem nearBulkAmplitude_eq_integral_angular (Dnc : ℕ) {d n L m : ℕ} (hI : L + n = m + 1)
    (C_G : ℝ) (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (hT : IsTrailingSpanningTree G) {mass : Fin (L + n) → ℝ} (hmass : ∀ i, 0 < mass i)
    {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (hν : ((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2 < (m + 1 : ℝ))
    (hint : IntegrableOn (compactifiedSimplifiedIntegrand Dnc C_G G mass Llen p np)
      (posOrthant (L + n))) :
    nearBulkAmplitude Dnc C_G G mass Llen p np =
      ∫ t in unitCube m, nearBulkAngularIntegrand Dnc hI C_G G mass Llen p np t := by
  let f_m : (Fin (m + 1) → ℝ) → ℂ := fun y ↦
    nearBulkIntegrand Dnc C_G G mass Llen p np (fun i ↦ y (Fin.cast hI i))
  have hfm : IntegrableOn f_m (posOrthant (m + 1)) :=
    (posOrthant_cast_integrableOn hI _).mp
      (integrableOn_nearBulkIntegrand Dnc C_G G hT mass hLlen p np hint)
  have hprod : Integrable
      (fun q : ℝ × (Fin m → ℝ) ↦
        (q.1 ^ m * sectorJacobian m q.2 : ℝ) • f_m (sectorCoord m q.1 q.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (unitCube m))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (integrableOn_sector_iff sectorCoord_zero sectorCoord_succ m f_m).mp hfm
  rw [nearBulkAmplitude_def, posOrthant_cast_integral hI,
    integral_Ioi_pi_eq_sector sectorCoord_zero sectorCoord_succ hfm,
    ← integral_prod _ hprod, integral_prod_symm _ hprod]
  refine setIntegral_congr_fun (measurableSet_unitCube m) fun t ht ↦ ?_
  rw [show (∫ s in Ioi (0 : ℝ), (s ^ m * sectorJacobian m t : ℝ) • f_m (sectorCoord m s t)) =
      ∫ s in Ioi (0 : ℝ), nearBulkSectorIntegrand Dnc hI C_G G mass Llen p np s t from
    setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ by
      rw [Complex.real_smul]
      exact sectorJacobian_mul_nearBulkIntegrand_eq Dnc hI C_G G mass Llen p np hs ht hT,
    integral_nearBulkSectorIntegrand_eq Dnc hI C_G G hT hmass hLlen p np hν ht]

/-- **Simplified Compactified Amplitude to Near-Bulk Bessel-K Angular Integral
(``)**:
`(compactifiedSimplifiedAmplitude Dnc C_G G mass Llen p np : ℂ)` equals
`∫ t in unitCube m, nearBulkAngularIntegrand Dnc hI C_G G mass Llen p np t`. -/
theorem compactifiedSimplifiedAmplitude_eq_integral_nearBulkAngularIntegrand (Dnc : ℕ)
    {d n L m : ℕ} (hI : L + n = m + 1) (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (hT : IsTrailingSpanningTree G) {mass : Fin (L + n) → ℝ} (hmass : ∀ i, 0 < mass i)
    {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (hν : ((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2 < (m + 1 : ℝ))
    (hint : IntegrableOn (compactifiedSimplifiedIntegrand Dnc C_G G mass Llen p np)
      (posOrthant (L + n))) :
    (compactifiedSimplifiedAmplitude Dnc C_G G mass Llen p np : ℂ) =
      ∫ t in unitCube m, nearBulkAngularIntegrand Dnc hI C_G G mass Llen p np t := by
  rw [compactifiedSimplifiedAmplitude_eq_nearBulkAmplitude Dnc C_G G hT mass hLlen p np,
    nearBulkAmplitude_eq_integral_angular Dnc hI C_G G hT hmass hLlen p np hν hint]

end Papers.arxiv_2105_14425

end
