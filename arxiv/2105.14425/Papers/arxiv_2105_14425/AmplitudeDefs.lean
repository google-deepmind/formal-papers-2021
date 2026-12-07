module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erich Cavalcanti, "Feynman Amplitudes in Periodically Compactified Spaces -- Spin 0",
arXiv:2105.14425 (v2), https://arxiv.org/abs/2105.14425, DOI: 10.1103/PhysRevD.104.085019.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2105_14425.Sectorization
public import Papers.arxiv_2105_14425.TodorovReduction

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Compactified Feynman Amplitude Integrands and Parametric Representations

Canonical integrand and amplitude definitions across all stages of the Schwinger parametric
derivation for spin-0 Feynman graphs on `ℝ^{D - d} × ∏_{α=1}^d S^1_{L_α}` (`arXiv:2105.14425v2`),
under standard Lean axioms:

1. **Full external vertex momenta and real sectorization bridge**: `fullExternalMomentum`,
   `integrableOn_sector_real_iff`, `integral_Ioi_pi_eq_sector_real`.
2. **Momentum-conserving Kronecker-delta and loop-eliminated Schwinger representations**:
   `withDeltasIntegrand`, `withDeltasAmplitude`, `compactifiedIntegrand`, `compactifiedAmplitude`,
   `compactifiedSimplifiedIntegrand`, `compactifiedSimplifiedAmplitude`.
3. **Near-dimensional-reduction sectorized representation**: `barredZtilde`, `barredZ`,
   `nearRedDimZeroTerm`, `nearRedDimSeriesTerm`, `nearRedDimAngularIntegrand`.
4. **Near-bulk Poisson-resummed and sectorized Bessel-K representations**: `bulkSchwingerIntegrand`,
   `bulkSchwingerAmplitude`, `nearBulkIntegrand`, `nearBulkAmplitude`, `nearBulkSectorIntegrand`,
   `nearBulkZeroTerm`, `nearBulkBesselSeriesTerm`, `nearBulkAngularIntegrand`.

## Main declarations

- `Papers.arxiv_2105_14425.fullExternalMomentum`
- `Papers.arxiv_2105_14425.integrableOn_sector_real_iff`,
  `Papers.arxiv_2105_14425.integral_Ioi_pi_eq_sector_real`
- `Papers.arxiv_2105_14425.withDeltasIntegrand`,
  `Papers.arxiv_2105_14425.withDeltasAmplitude`
- `Papers.arxiv_2105_14425.compactifiedIntegrand`,
  `Papers.arxiv_2105_14425.compactifiedAmplitude`
- `Papers.arxiv_2105_14425.compactifiedSimplifiedIntegrand`,
  `Papers.arxiv_2105_14425.compactifiedSimplifiedAmplitude`
- `Papers.arxiv_2105_14425.barredZtilde`, `Papers.arxiv_2105_14425.barredZ`,
  `Papers.arxiv_2105_14425.nearRedDimZeroTerm`,
  `Papers.arxiv_2105_14425.nearRedDimSeriesTerm`,
  `Papers.arxiv_2105_14425.nearRedDimAngularIntegrand`
- `Papers.arxiv_2105_14425.bulkSchwingerIntegrand`,
  `Papers.arxiv_2105_14425.bulkSchwingerAmplitude`,
  `Papers.arxiv_2105_14425.nearBulkIntegrand`,
  `Papers.arxiv_2105_14425.nearBulkAmplitude`,
  `Papers.arxiv_2105_14425.nearBulkSectorIntegrand`,
  `Papers.arxiv_2105_14425.nearBulkZeroTerm`,
  `Papers.arxiv_2105_14425.nearBulkBesselSeriesTerm`,
  `Papers.arxiv_2105_14425.nearBulkAngularIntegrand`

## Source correspondence

`CompactifiedParametricRepresentation.tex` (`arXiv:2105.14425v2`):
- Section 2 (``): `` (`withDeltasIntegrand`,
  `withDeltasAmplitude`), `` (`compactifiedIntegrand`,
  `compactifiedAmplitude`), ``
  (`compactifiedSimplifiedIntegrand`, `compactifiedSimplifiedAmplitude`).
- Section 3 (``): `` (`barredZtilde`,
  `barredZ`, `nearRedDimZeroTerm`, `nearRedDimSeriesTerm`, `nearRedDimAngularIntegrand`).
- Section 4 (``): `` (`nearBulkIntegrand`,
  `nearBulkAmplitude`), bulk zero-mode limit (`bulkSchwingerIntegrand`, `bulkSchwingerAmplitude`),
  sectorized proper-time integrand (`nearBulkSectorIntegrand`), and
  `` (`nearBulkZeroTerm`, `nearBulkBesselSeriesTerm`,
  `nearBulkAngularIntegrand`).

## Formalization Notes

In `nearRedDimZeroTerm` and `nearRedDimSeriesTerm`, the Matsubara quadratic denominator sums over
all compactified directions `α : Fin d` (coinciding with `` when
`d = 1` and repairing the unsummed index `α` when `d ≥ 2`). In `nearBulkBesselSeriesTerm`, the
prefactor retains the Symanzik power `barredU ^ ((Dnc + d) / 2)` in the denominator from the
sectorized proper-time integral (coinciding with the written expression when `barredU = 1`, e.g.
at one loop, and repairing its omission for `L ≥ 2`). Counterexamples are formalized in
`Errata.lean`.
-/

public section

noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2105_14425

/-! ### Full External Vertex Momenta and Real Sectorization Bridge -/

/-- Full `(Dnc + d)`-dimensional external Euclidean momentum `P_v = (p_v, ω_α^{p_v})` at each
non-reference vertex `v : Fin n`. -/
def fullExternalMomentum {Dnc d n : ℕ} (Llen : Fin d → ℝ)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ) :
    Fin n → EuclideanSpace ℝ (Fin Dnc ⊕ Fin d) :=
  fun v ↦ WithLp.toLp 2 (Sum.elim (p v) (fun α ↦ matsubaraFreq (Llen α) (np α v)))

/-- Definitional expansion of `Papers.arxiv_2105_14425.fullExternalMomentum`. -/
theorem fullExternalMomentum_def {Dnc d n : ℕ} (Llen : Fin d → ℝ)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ) :
    fullExternalMomentum Llen p np =
      fun v ↦ WithLp.toLp 2 (Sum.elim (p v) (fun α ↦ matsubaraFreq (Llen α) (np α v))) := by
  rfl

/-- Euclidean norm-squared of `fullExternalMomentum`:
`‖P_v‖² = ‖p_v‖² + ∑ α, (ω_α^{p_v})²`. -/
@[simp]
theorem norm_sq_fullExternalMomentum {Dnc d n : ℕ} (Llen : Fin d → ℝ)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ) (v : Fin n) :
    ‖fullExternalMomentum Llen p np v‖ ^ 2 =
      ‖p v‖ ^ 2 + ∑ α : Fin d, (matsubaraFreq (Llen α) (np α v)) ^ 2 := by
  simp only [fullExternalMomentum_def, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Real.norm_eq_abs, sq_abs]

/-- Decomposition `V(P; u) = V(p; u) + ∑ α, V(ω_α^p; u)` for `fullExternalMomentum`. -/
@[simp]
theorem symanzikV_fullExternalMomentum {Dnc d n I : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) (u : Fin I → ℝ) (Llen : Fin d → ℝ)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ) :
    symanzikV G u (fullExternalMomentum Llen p np) =
      symanzikV G u p + ∑ α : Fin d, symanzikV G u (fun v ↦ matsubaraFreq (Llen α) (np α v)) :=
  symanzikV_sum G u p (fun α v ↦ matsubaraFreq (Llen α) (np α v))

/-- Decomposition `V̄(P; t) = V̄(p; t) + ∑ α, V̄(ω_α^p; t)` for `fullExternalMomentum`. -/
@[simp]
theorem barredV_fullExternalMomentum {Dnc d n m : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (m + 1))) (t : Fin m → ℝ) (Llen : Fin d → ℝ)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ) :
    barredV G (fullExternalMomentum Llen p np) t =
      barredV G p t + ∑ α : Fin d, barredV G (fun v ↦ matsubaraFreq (Llen α) (np α v)) t := by
  simp only [barredV_def, symanzikV_fullExternalMomentum]

/-- Real-valued integrability characterization for sector coordinates `sectorCoord m` on the
positive orthant `(0, ∞)^{m + 1}`. -/
theorem integrableOn_sector_real_iff (m : ℕ) (f : (Fin (m + 1) → ℝ) → ℝ) :
    IntegrableOn f (posOrthant (m + 1)) ↔
      IntegrableOn
        (fun p : ℝ × (Fin m → ℝ) ↦
          (p.1 ^ m * sectorJacobian m p.2) * f (sectorCoord m p.1 p.2))
        (Ioi (0 : ℝ) ×ˢ unitCube m) := by
  have hc := integrableOn_sector_iff sectorCoord_zero sectorCoord_succ m (fun x ↦ (f x : ℂ))
  have h1 : IntegrableOn f (posOrthant (m + 1)) ↔
      IntegrableOn (fun x ↦ (f x : ℂ)) (posOrthant (m + 1)) :=
    ⟨fun h ↦ Complex.ofRealCLM.integrable_comp h,
      fun h ↦ (Complex.reCLM.integrable_comp h).congr (Filter.Eventually.of_forall fun x ↦ by
        simp)⟩
  have h2 :
      IntegrableOn
        (fun p : ℝ × (Fin m → ℝ) ↦
          (p.1 ^ m * sectorJacobian m p.2 : ℝ) • (f (sectorCoord m p.1 p.2) : ℂ))
        (Ioi (0 : ℝ) ×ˢ unitCube m) ↔
      IntegrableOn
        (fun p : ℝ × (Fin m → ℝ) ↦
          (p.1 ^ m * sectorJacobian m p.2) * f (sectorCoord m p.1 p.2))
        (Ioi (0 : ℝ) ×ˢ unitCube m) := by
    refine ⟨fun h ↦ (Complex.reCLM.integrable_comp h).congr
        (Filter.Eventually.of_forall fun p ↦ ?_),
      fun h ↦ (Complex.ofRealCLM.integrable_comp h).congr
        (Filter.Eventually.of_forall fun p ↦ ?_)⟩
    · dsimp only
      rw [map_smul, Complex.reCLM_apply, Complex.ofReal_re, smul_eq_mul]
    · dsimp only
      rw [Complex.ofRealCLM_apply, Complex.ofReal_mul, ← Complex.real_smul]
  exact h1.trans (hc.trans h2)

/-- Real-valued sectorization change-of-variables formula on `(0, ∞)^{m + 1}`. -/
theorem integral_Ioi_pi_eq_sector_real {m : ℕ} {f : (Fin (m + 1) → ℝ) → ℝ}
    (hf : IntegrableOn f (posOrthant (m + 1))) :
    ∫ x in posOrthant (m + 1), f x =
      ∫ s in Ioi (0 : ℝ), ∫ t in unitCube m,
        (s ^ m * sectorJacobian m t) * f (sectorCoord m s t) := by
  have hfc : IntegrableOn (fun x ↦ (f x : ℂ)) (posOrthant (m + 1)) :=
    Complex.ofRealCLM.integrable_comp hf
  have h_eq := integral_Ioi_pi_eq_sector sectorCoord_zero sectorCoord_succ hfc
  have hlhs : ∫ x in posOrthant (m + 1), (f x : ℂ) =
      Complex.ofRealLI (∫ x in posOrthant (m + 1), f x) :=
    Complex.ofRealLI.integral_comp_comm f
  have hrhs :
      (∫ s in Ioi (0 : ℝ), ∫ t in unitCube m,
          (s ^ m * sectorJacobian m t : ℝ) • (f (sectorCoord m s t) : ℂ)) =
        Complex.ofRealLI (∫ s in Ioi (0 : ℝ), ∫ t in unitCube m,
          (s ^ m * sectorJacobian m t) * f (sectorCoord m s t)) := by
    have hinner (s : ℝ) :
        (∫ t in unitCube m,
            (s ^ m * sectorJacobian m t : ℝ) • (f (sectorCoord m s t) : ℂ)) =
          Complex.ofRealLI (∫ t in unitCube m,
            (s ^ m * sectorJacobian m t) * f (sectorCoord m s t)) := by
      have hfun :
          (fun t : Fin m → ℝ ↦
              (s ^ m * sectorJacobian m t : ℝ) • (f (sectorCoord m s t) : ℂ)) =
            fun t : Fin m → ℝ ↦
              Complex.ofRealLI ((s ^ m * sectorJacobian m t) * f (sectorCoord m s t)) := by
        ext t
        simp [Complex.real_smul]
      rw [hfun, Complex.ofRealLI.integral_comp_comm]
    simp_rw [hinner]
    exact Complex.ofRealLI.integral_comp_comm _
  rw [hlhs, hrhs] at h_eq
  exact Complex.ofRealLI.injective h_eq

/-! ### Kronecker-Delta and Loop-Eliminated Schwinger Representations -/

/-- Schwinger integrand over internal proper times `u : Fin (L + n) → ℝ` retaining all `L + n`
Matsubara mode sums constrained by vertex Kronecker deltas. -/
def withDeltasIntegrand (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (u : Fin (L + n) → ℝ) : ℝ :=
  C_G *
    (Real.exp (- ∑ i : Fin (L + n), u i * (mass i) ^ 2) /
      (4 * Real.pi) ^ ((Dnc : ℝ) * (L : ℝ) / 2)) *
    (Real.exp (- (symanzikV G u p / symanzikU G u)) /
      (symanzikU G u) ^ ((Dnc : ℝ) / 2)) *
    ∏ α : Fin d,
      ((1 / (Llen α) ^ (L + n)) *
        ∑' nk : Fin (L + n) → ℤ,
          if ∀ v : Fin n,
              np α v = ∑ i : Fin (L + n), incidenceMatrix G v.castSucc i * nk i then
            Real.exp (- ∑ i : Fin (L + n), u i * (matsubaraFreq (Llen α) (nk i)) ^ 2) *
              (Llen α) ^ n
          else 0)

/-- Definitional expansion of `Papers.arxiv_2105_14425.withDeltasIntegrand`. -/
theorem withDeltasIntegrand_def (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (u : Fin (L + n) → ℝ) :
    withDeltasIntegrand Dnc C_G G mass Llen p np u =
      C_G *
        (Real.exp (- ∑ i : Fin (L + n), u i * (mass i) ^ 2) /
          (4 * Real.pi) ^ ((Dnc : ℝ) * (L : ℝ) / 2)) *
        (Real.exp (- (symanzikV G u p / symanzikU G u)) /
          (symanzikU G u) ^ ((Dnc : ℝ) / 2)) *
        ∏ α : Fin d,
          ((1 / (Llen α) ^ (L + n)) *
            ∑' nk : Fin (L + n) → ℤ,
              if ∀ v : Fin n,
                  np α v = ∑ i : Fin (L + n), incidenceMatrix G v.castSucc i * nk i then
                Real.exp (- ∑ i : Fin (L + n), u i * (matsubaraFreq (Llen α) (nk i)) ^ 2) *
                  (Llen α) ^ n
              else 0) := by
  rfl

/-- Compactified Feynman amplitude defined by integrating `withDeltasIntegrand` over `(0, ∞)^I`. -/
def withDeltasAmplitude (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ) : ℝ :=
  ∫ u in posOrthant (L + n), withDeltasIntegrand Dnc C_G G mass Llen p np u

/-- Definitional expansion of `Papers.arxiv_2105_14425.withDeltasAmplitude`. -/
theorem withDeltasAmplitude_def (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ) :
    withDeltasAmplitude Dnc C_G G mass Llen p np =
      ∫ u in posOrthant (L + n), withDeltasIntegrand Dnc C_G G mass Llen p np u := by
  rfl

/-- Loop-eliminated compactified Schwinger integrand over `u : Fin (L + n) → ℝ` in terms of
`loopMatrix`, `loopLinearVec`, and `treeQuadForm`. -/
def compactifiedIntegrand (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (u : Fin (L + n) → ℝ) : ℝ :=
  C_G *
    (Real.exp (- ∑ i : Fin (L + n), u i * (mass i) ^ 2) /
      (4 * Real.pi) ^ ((Dnc : ℝ) * (L : ℝ) / 2)) *
    (Real.exp (- (symanzikV G u p / symanzikU G u)) /
      (symanzikU G u) ^ ((Dnc : ℝ) / 2)) *
    ∏ α : Fin d,
      ((1 / (Llen α) ^ L) *
        Real.exp (- treeQuadForm G u (fun v ↦ matsubaraFreq (Llen α) (np α v)) +
          dotProduct (loopLinearVec G u (fun v ↦ matsubaraFreq (Llen α) (np α v)))
            ((loopMatrix G u)⁻¹ *ᵥ
              loopLinearVec G u (fun v ↦ matsubaraFreq (Llen α) (np α v)))) *
        ∑' w : Fin L → ℤ,
          Real.exp (- (4 * Real.pi ^ 2 / (Llen α) ^ 2) *
            dotProduct
              (fun ℓ ↦ (w ℓ : ℝ) -
                ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (np α v : ℝ))) ℓ)
              (loopMatrix G u *ᵥ
                fun ℓ ↦ (w ℓ : ℝ) -
                  ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (np α v : ℝ))) ℓ)))

/-- Definitional expansion of `Papers.arxiv_2105_14425.compactifiedIntegrand`. -/
theorem compactifiedIntegrand_def (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (u : Fin (L + n) → ℝ) :
    compactifiedIntegrand Dnc C_G G mass Llen p np u =
      C_G *
        (Real.exp (- ∑ i : Fin (L + n), u i * (mass i) ^ 2) /
          (4 * Real.pi) ^ ((Dnc : ℝ) * (L : ℝ) / 2)) *
        (Real.exp (- (symanzikV G u p / symanzikU G u)) /
          (symanzikU G u) ^ ((Dnc : ℝ) / 2)) *
        ∏ α : Fin d,
          ((1 / (Llen α) ^ L) *
            Real.exp (- treeQuadForm G u (fun v ↦ matsubaraFreq (Llen α) (np α v)) +
              dotProduct (loopLinearVec G u (fun v ↦ matsubaraFreq (Llen α) (np α v)))
                ((loopMatrix G u)⁻¹ *ᵥ
                  loopLinearVec G u (fun v ↦ matsubaraFreq (Llen α) (np α v)))) *
            ∑' w : Fin L → ℤ,
              Real.exp (- (4 * Real.pi ^ 2 / (Llen α) ^ 2) *
                dotProduct
                  (fun ℓ ↦ (w ℓ : ℝ) -
                    ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (np α v : ℝ))) ℓ)
                  (loopMatrix G u *ᵥ
                    fun ℓ ↦ (w ℓ : ℝ) -
                      ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (np α v : ℝ))) ℓ))) := by
  rfl

/-- Compactified Feynman amplitude integrating `compactifiedIntegrand` over `(0, ∞)^I`. -/
def compactifiedAmplitude (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ) : ℝ :=
  ∫ u in posOrthant (L + n), compactifiedIntegrand Dnc C_G G mass Llen p np u

/-- Definitional expansion of `Papers.arxiv_2105_14425.compactifiedAmplitude`. -/
theorem compactifiedAmplitude_def (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ) :
    compactifiedAmplitude Dnc C_G G mass Llen p np =
      ∫ u in posOrthant (L + n), compactifiedIntegrand Dnc C_G G mass Llen p np u := by
  rfl

/-- Simplified compactified Schwinger integrand combining external non-compact and Matsubara
momenta into `symanzikV G u (fullExternalMomentum Llen p np)`. -/
def compactifiedSimplifiedIntegrand (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (u : Fin (L + n) → ℝ) : ℝ :=
  C_G *
    (Real.exp (- ∑ i : Fin (L + n), u i * (mass i) ^ 2) /
      (4 * Real.pi) ^ ((Dnc : ℝ) * (L : ℝ) / 2)) *
    (Real.exp (- (symanzikV G u (fullExternalMomentum Llen p np) / symanzikU G u)) /
      (symanzikU G u) ^ ((Dnc : ℝ) / 2)) *
    ∏ α : Fin d,
      ((1 / (Llen α) ^ L) *
        ∑' w : Fin L → ℤ,
          Real.exp (- (4 * Real.pi ^ 2 / (Llen α) ^ 2) *
            dotProduct
              (fun ℓ ↦ (w ℓ : ℝ) -
                ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (np α v : ℝ))) ℓ)
              (loopMatrix G u *ᵥ
                fun ℓ ↦ (w ℓ : ℝ) -
                  ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (np α v : ℝ))) ℓ)))

/-- Definitional expansion of `Papers.arxiv_2105_14425.compactifiedSimplifiedIntegrand`. -/
theorem compactifiedSimplifiedIntegrand_def (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (u : Fin (L + n) → ℝ) :
    compactifiedSimplifiedIntegrand Dnc C_G G mass Llen p np u =
      C_G *
        (Real.exp (- ∑ i : Fin (L + n), u i * (mass i) ^ 2) /
          (4 * Real.pi) ^ ((Dnc : ℝ) * (L : ℝ) / 2)) *
        (Real.exp (- (symanzikV G u (fullExternalMomentum Llen p np) / symanzikU G u)) /
          (symanzikU G u) ^ ((Dnc : ℝ) / 2)) *
        ∏ α : Fin d,
          ((1 / (Llen α) ^ L) *
            ∑' w : Fin L → ℤ,
              Real.exp (- (4 * Real.pi ^ 2 / (Llen α) ^ 2) *
                dotProduct
                  (fun ℓ ↦ (w ℓ : ℝ) -
                    ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (np α v : ℝ))) ℓ)
                  (loopMatrix G u *ᵥ
                    fun ℓ ↦ (w ℓ : ℝ) -
                      ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (np α v : ℝ))) ℓ))) := by
  rfl

/-- Simplified compactified Feynman amplitude integrating `compactifiedSimplifiedIntegrand` over
`(0, ∞)^I`. -/
def compactifiedSimplifiedAmplitude (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ) : ℝ :=
  ∫ u in posOrthant (L + n), compactifiedSimplifiedIntegrand Dnc C_G G mass Llen p np u

/-- Definitional expansion of `Papers.arxiv_2105_14425.compactifiedSimplifiedAmplitude`. -/
theorem compactifiedSimplifiedAmplitude_def (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ) :
    compactifiedSimplifiedAmplitude Dnc C_G G mass Llen p np =
      ∫ u in posOrthant (L + n), compactifiedSimplifiedIntegrand Dnc C_G G mass Llen p np u := by
  rfl

/-! ### Near-Dimensional-Reduction Sectorized Representation -/

/-- Sectorized dimensionless fractional shift vector `Z̄̃_α(t) = nearRedDimShift G ū(t) (np α)`. -/
def barredZtilde {n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (np : Fin n → ℤ) (t : Fin m → ℝ) :
    Fin L → ℝ :=
  nearRedDimShift G (fun i ↦ unitSectorCoord m t (Fin.cast hI i)) np

/-- Definitional expansion of `Papers.arxiv_2105_14425.barredZtilde`. -/
theorem barredZtilde_def {n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (np : Fin n → ℤ) (t : Fin m → ℝ) :
    barredZtilde hI G np t =
      nearRedDimShift G (fun i ↦ unitSectorCoord m t (Fin.cast hI i)) np := by
  rfl

/-- Sectorized Matsubara-scaled fractional shift vector `Z̄_α(t) = (2π / L_α) Z̄̃_α(t)`. -/
def barredZ {n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (Lα : ℝ) (np : Fin n → ℤ)
    (t : Fin m → ℝ) : Fin L → ℝ :=
  fun ℓ ↦ (2 * Real.pi / Lα) * barredZtilde hI G np t ℓ

/-- Definitional expansion of `Papers.arxiv_2105_14425.barredZ`. -/
theorem barredZ_def {n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (Lα : ℝ) (np : Fin n → ℤ)
    (t : Fin m → ℝ) (ℓ : Fin L) :
    barredZ hI G Lα np t ℓ = (2 * Real.pi / Lα) * barredZtilde hI G np t ℓ := by
  rfl

/-- Leading zero-mode angular integrand on `(0, 1)^m` in the near-dimensional-reduction
representation. -/
def nearRedDimZeroTerm (Dnc : ℕ) {d n L m : ℕ} (hI : L + n = m + 1) (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (t : Fin m → ℝ) : ℝ :=
  let ν : ℝ := (m + 1 : ℝ) - (Dnc : ℝ) * (L : ℝ) / 2
  let Ubar : ℝ := barredU (castEdges hI G) t
  let Vbar : ℝ := barredV (castEdges hI G) (fullExternalMomentum Llen p np) t
  let Msq : ℝ := barredMassSq (fun i ↦ mass (Fin.cast hI.symm i)) t
  let Mbar : Matrix (Fin L) (Fin L) ℝ := barredM hI G t
  (1 / (∏ α : Fin d, Llen α) ^ L) * C_G * sectorJacobian m t *
    (Real.Gamma ν / ((4 * Real.pi) ^ ((Dnc : ℝ) * (L : ℝ) / 2) * Ubar ^ ((Dnc : ℝ) / 2))) *
    (1 / (Msq + Vbar / Ubar +
      ∑ α : Fin d, dotProduct (barredZ hI G (Llen α) (np α) t)
        (Mbar *ᵥ barredZ hI G (Llen α) (np α) t)) ^ ν)

/-- Definitional expansion of `Papers.arxiv_2105_14425.nearRedDimZeroTerm`. -/
theorem nearRedDimZeroTerm_def (Dnc : ℕ) {d n L m : ℕ} (hI : L + n = m + 1) (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (t : Fin m → ℝ) :
    nearRedDimZeroTerm Dnc hI C_G G mass Llen p np t =
      (1 / (∏ α : Fin d, Llen α) ^ L) * C_G * sectorJacobian m t *
        (Real.Gamma ((m + 1 : ℝ) - (Dnc : ℝ) * (L : ℝ) / 2) /
          ((4 * Real.pi) ^ ((Dnc : ℝ) * (L : ℝ) / 2) *
            (barredU (castEdges hI G) t) ^ ((Dnc : ℝ) / 2))) *
        (1 / (barredMassSq (fun i ↦ mass (Fin.cast hI.symm i)) t +
          barredV (castEdges hI G) (fullExternalMomentum Llen p np) t /
            barredU (castEdges hI G) t +
          ∑ α : Fin d, dotProduct (barredZ hI G (Llen α) (np α) t)
            (barredM hI G t *ᵥ barredZ hI G (Llen α) (np α) t)) ^
              ((m + 1 : ℝ) - (Dnc : ℝ) * (L : ℝ) / 2)) := by
  rfl

/-- Subdominant nonzero-mode Epstein-zeta angular series on `(0, 1)^m` in the
near-dimensional-reduction representation. -/
def nearRedDimSeriesTerm (Dnc : ℕ) {d n L m : ℕ} (hI : L + n = m + 1) (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (t : Fin m → ℝ) : ℝ :=
  let ν : ℝ := (m + 1 : ℝ) - (Dnc : ℝ) * (L : ℝ) / 2
  let Ubar : ℝ := barredU (castEdges hI G) t
  let Vbar : ℝ := barredV (castEdges hI G) (fullExternalMomentum Llen p np) t
  let Msq : ℝ := barredMassSq (fun i ↦ mass (Fin.cast hI.symm i)) t
  let Mbar : Matrix (Fin L) (Fin L) ℝ := barredM hI G t
  (1 / (∏ α : Fin d, Llen α) ^ L) * C_G * sectorJacobian m t *
    (Real.Gamma ν / ((4 * Real.pi) ^ ((Dnc : ℝ) * (L : ℝ) / 2) * Ubar ^ ((Dnc : ℝ) / 2))) *
    ∑' w : {w : Fin d → Fin L → ℤ // w ≠ 0},
      1 / (Msq + Vbar / Ubar +
        ∑ α : Fin d,
          dotProduct
            ((fun ℓ ↦ matsubaraFreq (Llen α) (w.1 α ℓ)) - barredZ hI G (Llen α) (np α) t)
            (Mbar *ᵥ
              ((fun ℓ ↦ matsubaraFreq (Llen α) (w.1 α ℓ)) -
                barredZ hI G (Llen α) (np α) t))) ^ ν

/-- Definitional expansion of `Papers.arxiv_2105_14425.nearRedDimSeriesTerm`. -/
theorem nearRedDimSeriesTerm_def (Dnc : ℕ) {d n L m : ℕ} (hI : L + n = m + 1) (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (t : Fin m → ℝ) :
    nearRedDimSeriesTerm Dnc hI C_G G mass Llen p np t =
      (1 / (∏ α : Fin d, Llen α) ^ L) * C_G * sectorJacobian m t *
        (Real.Gamma ((m + 1 : ℝ) - (Dnc : ℝ) * (L : ℝ) / 2) /
          ((4 * Real.pi) ^ ((Dnc : ℝ) * (L : ℝ) / 2) *
            (barredU (castEdges hI G) t) ^ ((Dnc : ℝ) / 2))) *
        ∑' w : {w : Fin d → Fin L → ℤ // w ≠ 0},
          1 / (barredMassSq (fun i ↦ mass (Fin.cast hI.symm i)) t +
            barredV (castEdges hI G) (fullExternalMomentum Llen p np) t /
              barredU (castEdges hI G) t +
            ∑ α : Fin d,
              dotProduct
                ((fun ℓ ↦ matsubaraFreq (Llen α) (w.1 α ℓ)) - barredZ hI G (Llen α) (np α) t)
                (barredM hI G t *ᵥ
                  ((fun ℓ ↦ matsubaraFreq (Llen α) (w.1 α ℓ)) -
                    barredZ hI G (Llen α) (np α) t))) ^
                      ((m + 1 : ℝ) - (Dnc : ℝ) * (L : ℝ) / 2) := by
  rfl

/-- Total sectorized angular integrand on `(0, 1)^m` in the near-dimensional-reduction
representation. -/
def nearRedDimAngularIntegrand (Dnc : ℕ) {d n L m : ℕ} (hI : L + n = m + 1) (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (t : Fin m → ℝ) : ℝ :=
  nearRedDimZeroTerm Dnc hI C_G G mass Llen p np t +
    nearRedDimSeriesTerm Dnc hI C_G G mass Llen p np t

/-- Definitional expansion of `Papers.arxiv_2105_14425.nearRedDimAngularIntegrand`. -/
theorem nearRedDimAngularIntegrand_def (Dnc : ℕ) {d n L m : ℕ} (hI : L + n = m + 1) (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (t : Fin m → ℝ) :
    nearRedDimAngularIntegrand Dnc hI C_G G mass Llen p np t =
      nearRedDimZeroTerm Dnc hI C_G G mass Llen p np t +
        nearRedDimSeriesTerm Dnc hI C_G G mass Llen p np t := by
  rfl

/-! ### Near-Bulk Poisson-Resummed and Sectorized Bessel-K Representations -/

/-- Uncompactified `(Dnc + d)`-dimensional bulk Schwinger integrand recovered in the `L_α → ∞`
limit. -/
def bulkSchwingerIntegrand (Dnc d : ℕ) {n L : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (P : Fin n → E) (u : Fin (L + n) → ℝ) : ℝ :=
  let D : ℝ := ((Dnc + d : ℕ) : ℝ)
  C_G *
    (Real.exp (- ∑ i : Fin (L + n), u i * (mass i) ^ 2) /
      (4 * Real.pi) ^ (D * (L : ℝ) / 2)) *
    (Real.exp (- (symanzikV G u P / symanzikU G u)) /
      (symanzikU G u) ^ (D / 2))

/-- Definitional expansion of `Papers.arxiv_2105_14425.bulkSchwingerIntegrand`. -/
theorem bulkSchwingerIntegrand_def (Dnc d : ℕ) {n L : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (P : Fin n → E) (u : Fin (L + n) → ℝ) :
    bulkSchwingerIntegrand Dnc d C_G G mass P u =
      C_G *
        (Real.exp (- ∑ i : Fin (L + n), u i * (mass i) ^ 2) /
          (4 * Real.pi) ^ (((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2)) *
        (Real.exp (- (symanzikV G u P / symanzikU G u)) /
          (symanzikU G u) ^ (((Dnc + d : ℕ) : ℝ) / 2)) := by
  rfl

/-- Uncompactified `(Dnc + d)`-dimensional bulk Schwinger amplitude over `(0, ∞)^I`. -/
def bulkSchwingerAmplitude (Dnc d : ℕ) {n L : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (P : Fin n → E) : ℝ :=
  ∫ u in posOrthant (L + n), bulkSchwingerIntegrand Dnc d C_G G mass P u

/-- Definitional expansion of `Papers.arxiv_2105_14425.bulkSchwingerAmplitude`. -/
theorem bulkSchwingerAmplitude_def (Dnc d : ℕ) {n L : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (P : Fin n → E) :
    bulkSchwingerAmplitude Dnc d C_G G mass P =
      ∫ u in posOrthant (L + n), bulkSchwingerIntegrand Dnc d C_G G mass P u := by
  rfl

/-- Near-bulk Poisson-resummed Schwinger integrand over `u : Fin (L + n) → ℝ` expressed via
`symanzikU`, `symanzikV`, `adjugateLoopMatrix`, and `loopLinearVec`. -/
def nearBulkIntegrand (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (u : Fin (L + n) → ℝ) : ℂ :=
  let D : ℝ := ((Dnc + d : ℕ) : ℝ)
  (C_G : ℂ) *
    ((Real.exp (- ∑ i : Fin (L + n), u i * (mass i) ^ 2) /
      (4 * Real.pi) ^ (D * (L : ℝ) / 2) : ℝ) : ℂ) *
    ((Real.exp (- (symanzikV G u (fullExternalMomentum Llen p np) / symanzikU G u)) /
      (symanzikU G u) ^ (D / 2) : ℝ) : ℂ) *
    ∑' w : Fin d → Fin L → ℤ,
      Complex.exp
        (- ((∑ α : Fin d, (Llen α) ^ 2 / (4 * symanzikU G u) *
              dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
                (adjugateLoopMatrix G u *ᵥ fun ℓ ↦ (w α ℓ : ℝ)) : ℝ) : ℂ) +
          (2 * Real.pi * Complex.I / (symanzikU G u : ℂ)) *
            ((∑ α : Fin d,
              dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
                (adjugateLoopMatrix G u *ᵥ
                  loopLinearVec G u (fun v ↦ (np α v : ℝ))) : ℝ) : ℂ))

/-- Definitional expansion of `Papers.arxiv_2105_14425.nearBulkIntegrand`. -/
theorem nearBulkIntegrand_def (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (u : Fin (L + n) → ℝ) :
    nearBulkIntegrand Dnc C_G G mass Llen p np u =
      (C_G : ℂ) *
        ((Real.exp (- ∑ i : Fin (L + n), u i * (mass i) ^ 2) /
          (4 * Real.pi) ^ (((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2) : ℝ) : ℂ) *
        ((Real.exp (- (symanzikV G u (fullExternalMomentum Llen p np) / symanzikU G u)) /
          (symanzikU G u) ^ (((Dnc + d : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
        ∑' w : Fin d → Fin L → ℤ,
          Complex.exp
            (- ((∑ α : Fin d, (Llen α) ^ 2 / (4 * symanzikU G u) *
                  dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
                    (adjugateLoopMatrix G u *ᵥ fun ℓ ↦ (w α ℓ : ℝ)) : ℝ) : ℂ) +
              (2 * Real.pi * Complex.I / (symanzikU G u : ℂ)) *
                ((∑ α : Fin d,
                  dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
                    (adjugateLoopMatrix G u *ᵥ
                      loopLinearVec G u (fun v ↦ (np α v : ℝ))) : ℝ) : ℂ)) := by
  rfl

/-- Near-bulk compactified Feynman amplitude integrating `nearBulkIntegrand` over `(0, ∞)^I`. -/
def nearBulkAmplitude (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ) : ℂ :=
  ∫ u in posOrthant (L + n), nearBulkIntegrand Dnc C_G G mass Llen p np u

/-- Definitional expansion of `Papers.arxiv_2105_14425.nearBulkAmplitude`. -/
theorem nearBulkAmplitude_def (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ) :
    nearBulkAmplitude Dnc C_G G mass Llen p np =
      ∫ u in posOrthant (L + n), nearBulkIntegrand Dnc C_G G mass Llen p np u := by
  rfl

/-- Sectorized proper-time and angular integrand on `(0, ∞) × (0, 1)^m` in the near-bulk
representation prior to radial `s`-integration. -/
def nearBulkSectorIntegrand (Dnc : ℕ) {d n L m : ℕ} (hI : L + n = m + 1) (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (s : ℝ) (t : Fin m → ℝ) : ℂ :=
  let D : ℝ := ((Dnc + d : ℕ) : ℝ)
  let Ubar : ℝ := barredU (castEdges hI G) t
  let Vbar : ℝ := barredV (castEdges hI G) (fullExternalMomentum Llen p np) t
  let Msq : ℝ := barredMassSq (fun i ↦ mass (Fin.cast hI.symm i)) t
  let Abar : Matrix (Fin L) (Fin L) ℝ := barredA hI G t
  ((C_G * s ^ m * sectorJacobian m t *
      (Real.exp (- s * Msq) / (4 * Real.pi) ^ (D * (L : ℝ) / 2)) *
      (Real.exp (- s * (Vbar / Ubar)) /
        (s ^ (D * (L : ℝ) / 2) * Ubar ^ (D / 2))) : ℝ) : ℂ) *
    ∑' w : Fin d → Fin L → ℤ,
      Complex.exp
        (- ((1 / s * ∑ α : Fin d, (Llen α) ^ 2 / (4 * Ubar) *
              dotProduct (fun ℓ ↦ (w α ℓ : ℝ)) (Abar *ᵥ fun ℓ ↦ (w α ℓ : ℝ)) : ℝ) : ℂ) +
          (2 * Real.pi * Complex.I / (Ubar : ℂ)) *
            ((∑ α : Fin d,
              dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
                (Abar *ᵥ barredBtilde hI G (np α) t) : ℝ) : ℂ))

/-- Definitional expansion of `Papers.arxiv_2105_14425.nearBulkSectorIntegrand`. -/
theorem nearBulkSectorIntegrand_def (Dnc : ℕ) {d n L m : ℕ} (hI : L + n = m + 1) (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (s : ℝ) (t : Fin m → ℝ) :
    nearBulkSectorIntegrand Dnc hI C_G G mass Llen p np s t =
      ((C_G * s ^ m * sectorJacobian m t *
          (Real.exp (- s * barredMassSq (fun i ↦ mass (Fin.cast hI.symm i)) t) /
            (4 * Real.pi) ^ (((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2)) *
          (Real.exp (- s * (barredV (castEdges hI G) (fullExternalMomentum Llen p np) t /
              barredU (castEdges hI G) t)) /
            (s ^ (((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2) *
              (barredU (castEdges hI G) t) ^ (((Dnc + d : ℕ) : ℝ) / 2))) : ℝ) : ℂ) *
        ∑' w : Fin d → Fin L → ℤ,
          Complex.exp
            (- ((1 / s * ∑ α : Fin d, (Llen α) ^ 2 / (4 * barredU (castEdges hI G) t) *
                  dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
                    (barredA hI G t *ᵥ fun ℓ ↦ (w α ℓ : ℝ)) : ℝ) : ℂ) +
              (2 * Real.pi * Complex.I / (barredU (castEdges hI G) t : ℂ)) *
                ((∑ α : Fin d,
                  dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
                    (barredA hI G t *ᵥ barredBtilde hI G (np α) t) : ℝ) : ℂ)) := by
  rfl

/-- Bulk zero-mode Euler Gamma angular density on `(0, 1)^m` in the near-bulk representation. -/
def nearBulkZeroTerm (Dnc : ℕ) {d n L m : ℕ} (hI : L + n = m + 1) (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (t : Fin m → ℝ) : ℂ :=
  let D : ℝ := ((Dnc + d : ℕ) : ℝ)
  let ν : ℝ := (m + 1 : ℝ) - D * (L : ℝ) / 2
  let Ubar : ℝ := barredU (castEdges hI G) t
  let Vbar : ℝ := barredV (castEdges hI G) (fullExternalMomentum Llen p np) t
  let Msq : ℝ := barredMassSq (fun i ↦ mass (Fin.cast hI.symm i)) t
  ((C_G * sectorJacobian m t *
      (Real.Gamma ν / ((4 * Real.pi) ^ (D * (L : ℝ) / 2) * Ubar ^ (D / 2))) *
      (1 / (Msq + Vbar / Ubar) ^ ν) : ℝ) : ℂ)

/-- Definitional expansion of `Papers.arxiv_2105_14425.nearBulkZeroTerm`. -/
theorem nearBulkZeroTerm_def (Dnc : ℕ) {d n L m : ℕ} (hI : L + n = m + 1) (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (t : Fin m → ℝ) :
    nearBulkZeroTerm Dnc hI C_G G mass Llen p np t =
      ((C_G * sectorJacobian m t *
          (Real.Gamma ((m + 1 : ℝ) - ((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2) /
            ((4 * Real.pi) ^ (((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2) *
              (barredU (castEdges hI G) t) ^ (((Dnc + d : ℕ) : ℝ) / 2))) *
          (1 / (barredMassSq (fun i ↦ mass (Fin.cast hI.symm i)) t +
            barredV (castEdges hI G) (fullExternalMomentum Llen p np) t /
              barredU (castEdges hI G) t) ^
                ((m + 1 : ℝ) - ((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2)) : ℝ) : ℂ) := by
  rfl

/-- Finite-size nonzero-mode Bessel-K angular series on `(0, 1)^m` in the near-bulk
representation, retaining `barredU ^ ((Dnc + d) / 2)` in the denominator. -/
def nearBulkBesselSeriesTerm (Dnc : ℕ) {d n L m : ℕ} (hI : L + n = m + 1) (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (t : Fin m → ℝ) : ℂ :=
  let D : ℝ := ((Dnc + d : ℕ) : ℝ)
  let ν : ℝ := (m + 1 : ℝ) - D * (L : ℝ) / 2
  let Ubar : ℝ := barredU (castEdges hI G) t
  let Vbar : ℝ := barredV (castEdges hI G) (fullExternalMomentum Llen p np) t
  let Msq : ℝ := barredMassSq (fun i ↦ mass (Fin.cast hI.symm i)) t
  let a : ℝ := Msq + Vbar / Ubar
  let Abar : Matrix (Fin L) (Fin L) ℝ := barredA hI G t
  ((2 * C_G * sectorJacobian m t /
      ((4 * Real.pi) ^ (D * (L : ℝ) / 2) * Ubar ^ (D / 2)) : ℝ) : ℂ) *
    ∑' w : {w : Fin d → Fin L → ℤ // w ≠ 0},
      Complex.exp
        ((2 * Real.pi * Complex.I / (Ubar : ℂ)) *
          ((∑ α : Fin d,
            dotProduct (fun ℓ ↦ (w.1 α ℓ : ℝ))
              (Abar *ᵥ barredBtilde hI G (np α) t) : ℝ) : ℂ)) *
        ((((∑ α : Fin d, (Llen α) ^ 2 *
              dotProduct (fun ℓ ↦ (w.1 α ℓ : ℝ)) (Abar *ᵥ fun ℓ ↦ (w.1 α ℓ : ℝ))) /
            (4 * Ubar * a)) ^ (ν / 2) *
          Real.besselK ν
            (Real.sqrt
                ((∑ α : Fin d, (Llen α) ^ 2 *
                    dotProduct (fun ℓ ↦ (w.1 α ℓ : ℝ)) (Abar *ᵥ fun ℓ ↦ (w.1 α ℓ : ℝ))) /
                  Ubar) *
              Real.sqrt a) : ℝ) : ℂ)

/-- Definitional expansion of `Papers.arxiv_2105_14425.nearBulkBesselSeriesTerm`. -/
theorem nearBulkBesselSeriesTerm_def (Dnc : ℕ) {d n L m : ℕ} (hI : L + n = m + 1) (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (t : Fin m → ℝ) :
    nearBulkBesselSeriesTerm Dnc hI C_G G mass Llen p np t =
      ((2 * C_G * sectorJacobian m t /
          ((4 * Real.pi) ^ (((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2) *
            (barredU (castEdges hI G) t) ^ (((Dnc + d : ℕ) : ℝ) / 2)) : ℝ) : ℂ) *
        ∑' w : {w : Fin d → Fin L → ℤ // w ≠ 0},
          Complex.exp
            ((2 * Real.pi * Complex.I / (barredU (castEdges hI G) t : ℂ)) *
              ((∑ α : Fin d,
                dotProduct (fun ℓ ↦ (w.1 α ℓ : ℝ))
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
                (Real.sqrt
                    ((∑ α : Fin d, (Llen α) ^ 2 *
                        dotProduct (fun ℓ ↦ (w.1 α ℓ : ℝ))
                          (barredA hI G t *ᵥ fun ℓ ↦ (w.1 α ℓ : ℝ))) /
                      barredU (castEdges hI G) t) *
                  Real.sqrt
                    (barredMassSq (fun i ↦ mass (Fin.cast hI.symm i)) t +
                      barredV (castEdges hI G) (fullExternalMomentum Llen p np) t /
                        barredU (castEdges hI G) t)) : ℝ) : ℂ) := by
  rfl

/-- Total sectorized angular integrand on `(0, 1)^m` in the near-bulk representation. -/
def nearBulkAngularIntegrand (Dnc : ℕ) {d n L m : ℕ} (hI : L + n = m + 1) (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (t : Fin m → ℝ) : ℂ :=
  nearBulkZeroTerm Dnc hI C_G G mass Llen p np t +
    nearBulkBesselSeriesTerm Dnc hI C_G G mass Llen p np t

/-- Definitional expansion of `Papers.arxiv_2105_14425.nearBulkAngularIntegrand`. -/
theorem nearBulkAngularIntegrand_def (Dnc : ℕ) {d n L m : ℕ} (hI : L + n = m + 1) (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (t : Fin m → ℝ) :
    nearBulkAngularIntegrand Dnc hI C_G G mass Llen p np t =
      nearBulkZeroTerm Dnc hI C_G G mass Llen p np t +
        nearBulkBesselSeriesTerm Dnc hI C_G G mass Llen p np t := by
  rfl

end Papers.arxiv_2105_14425

end
