module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthew E. Levine and Andrew M. Stuart, "A Framework for Machine Learning of Model Error in
Dynamical Systems", arXiv:2107.06658 (v3), https://arxiv.org/abs/2107.06658. Original paper
copyright (c) 2021 Matthew E. Levine and Andrew M. Stuart, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2107_06658.MultiscaleODE

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.ODE.Gronwall

/-!
# Linear-Coupling RNN Lifting, Mollification, and Gronwall (`arXiv:2107.06658`)

Formalizes the block-matrix continuous-time RNN lifting construction `\label{eq:fullapproxsub1}`,
the local-Lipschitz Gronwall bootstrap lemma, and smooth mollification / local-Lipschitz bounds for
`h†` used in Section 8.3 (Appendix, `\label{sec:rnnproof}`) of Matthew E. Levine and
Andrew M. Stuart, *A Framework for Machine Learning of Model Error in Dynamical Systems*
(`arXiv:2107.06658v3`):

1. **Global Lipschitz bounds for hybrid RNN vector fields**:
   `lipschitzWith_entrywiseActivation` and `exists_lipschitzWith_linearCouplingRNN_rhs`.
2. **Block-matrix RNN lifting (`\label{eq:fullapproxsub1}`)**:
   `linearCouplingRNNOfTwoLayer` embeds a pair of two-layer neural networks `(Cg, Bg, Ag, cg)`
   and `(Ch, Bh, Ah, ch)` into a `LinearCouplingRNN dx (Ng + Nh)` whose projected trajectories
   solve `\label{eq:fullapprox}` (`linearCouplingRNNOfTwoLayer_projects_to_approx`).
3. **Local-Lipschitz Gronwall bootstrap (`norm_sub_le_of_local_lipschitz_bootstrap`)**:
   pivots the stability bound on the fixed vector field `v₁` on `closedBall 0 (R + 1)` so that
   the exponential rate `L₁` is completely independent of neural-network weights.
4. **Mollification and local Lipschitz regularity of `h†`**:
   `mollify_lipschitz_contDiff2` (preserving `LipschitzWith Lm` via normalized bump convolution)
   and `local_lipschitz_errorTimeDerivField` (proving continuity and local Lipschitz continuity on
   closed balls for `errorTimeDerivField f₀ mε gDag` assuming only global Lipschitz `f₀, gDag`).

## Main declarations

* `Papers.arxiv_2107_06658.lipschitzWith_entrywiseActivation`: entrywise Lipschitz bound for
  `entrywiseActivation σ₀`.
* `Papers.arxiv_2107_06658.exists_lipschitzWith_linearCouplingRNN_rhs`: global Lipschitz bound
  for `LinearCouplingRNN.rhs`.
* `Papers.arxiv_2107_06658.linearCouplingRNNOfTwoLayer`: explicit block-matrix RNN construction
  `\label{eq:fullapproxsub1}`.
* `Papers.arxiv_2107_06658.linearCouplingRNNOfTwoLayer_projects_to_approx`: exact solution
  projection from the block-matrix RNN to `\label{eq:fullapprox}`.
* `Papers.arxiv_2107_06658.norm_sub_le_of_local_lipschitz_bootstrap`: local-Lipschitz Gronwall
  bootstrap lemma independent of `v₂`'s Lipschitz constant.
* `Papers.arxiv_2107_06658.mollify_lipschitz_contDiff2`: `C²` uniform mollification preserving the
  exact Lipschitz constant `Lm`.
* `Papers.arxiv_2107_06658.local_lipschitz_errorTimeDerivField`: continuity and local Lipschitz
  bound on `closedBall 0 R` for `errorTimeDerivField f₀ mε gDag` when `f₀, gDag` are Lipschitz and
  `mε ∈ C²`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.06658v3`):
* Section 8.3 (Appendix, `\label{sec:rnnproof}`, `\label{eq:fullapproxsub1}`,
  `\label{eq:fullapprox}`):
  `linearCouplingRNNOfTwoLayer`, `linearCouplingRNNOfTwoLayer_projects_to_approx`.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix MeasureTheory Set Topology WithLp
open scoped Convolution ContDiff NNReal

namespace Papers.arxiv_2107_06658

section LinearCouplingLift

variable {dx dy : ℕ}

/-- Entrywise Lipschitz constant of `entrywiseActivation σ₀` when `|σ₀'| ≤ Lσ`. -/
theorem lipschitzWith_entrywiseActivation {p : ℕ} {σ₀ : ℝ → ℝ}
    (hσ_cd : ContDiff ℝ 1 σ₀) {Lσ : ℝ≥0} (hLσ : ∀ t : ℝ, |deriv σ₀ t| ≤ (Lσ : ℝ)) :
    LipschitzWith Lσ
      (entrywiseActivation σ₀ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) := by
  have h1d : LipschitzWith Lσ σ₀ := by
    refine lipschitzWith_of_nnNorm_deriv_le (hσ_cd.differentiable one_ne_zero) fun t ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    exact hLσ t
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  have hsq : ∑ i : Fin p, ‖(entrywiseActivation σ₀ u - entrywiseActivation σ₀ v).ofLp i‖ ^ 2 ≤
      ((Lσ : ℝ) * Real.sqrt (∑ i : Fin p, ‖(u - v).ofLp i‖ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [PiLp.sub_apply, entrywiseActivation_apply, entrywiseActivation_apply, Real.norm_eq_abs,
      PiLp.sub_apply, Real.norm_eq_abs]
    have hi : |σ₀ (u.ofLp i) - σ₀ (v.ofLp i)| ≤ (Lσ : ℝ) * |u.ofLp i - v.ofLp i| := by
      simpa [Real.dist_eq] using h1d.dist_le_mul (u.ofLp i) (v.ofLp i)
    calc
      |σ₀ (u.ofLp i) - σ₀ (v.ofLp i)| ^ 2 ≤ ((Lσ : ℝ) * |u.ofLp i - v.ofLp i|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hi 2
      _ = (Lσ : ℝ) ^ 2 * |u.ofLp i - v.ofLp i| ^ 2 := mul_pow _ _ 2
  have hnn : 0 ≤ (Lσ : ℝ) * Real.sqrt (∑ i : Fin p, ‖(u - v).ofLp i‖ ^ 2) :=
    mul_nonneg Lσ.coe_nonneg (Real.sqrt_nonneg _)
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hnn)

/-- Global Lipschitz bound for `P.rhs f₀ σ₀` of any `LinearCouplingRNN dx dr` when `f₀` is globally
Lipschitz and `σ₀` is `C¹` with bounded derivative. -/
theorem exists_lipschitzWith_linearCouplingRNN_rhs {dr : ℕ}
    {f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)} {Lf₀ : ℝ≥0}
    (hf₀ : LipschitzWith Lf₀ f₀) {σ₀ : ℝ → ℝ} (hσ : IsBoundedMonotoneC1 σ₀)
    (P : LinearCouplingRNN dx dr) :
    ∃ K : ℝ≥0, LipschitzWith K (P.rhs f₀ σ₀) := by
  obtain ⟨Lσ_raw, hLσ_raw⟩ := hσ.bounded_deriv
  let Lσ : ℝ≥0 := ⟨max Lσ_raw 0, le_max_right _ _⟩
  have hσ_lip : LipschitzWith Lσ (entrywiseActivation σ₀ :
      EuclideanSpace ℝ (Fin dr) → EuclideanSpace ℝ (Fin dr)) :=
    lipschitzWith_entrywiseActivation hσ.contDiff fun t ↦
      (hLσ_raw t).trans (le_max_left _ _)
  let Lc := ‖P.C.toEuclideanLin.toContinuousLinearMap‖₊
  let La := ‖P.A.toEuclideanLin.toContinuousLinearMap‖₊
  let Lb := ‖P.B.toEuclideanLin.toContinuousLinearMap‖₊
  have hfst : LipschitzWith 1 (Prod.fst : EuclideanSpace ℝ (Fin dx) ×
      EuclideanSpace ℝ (Fin dr) → EuclideanSpace ℝ (Fin dx)) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by simp [Prod.dist_eq]
  have hsnd : LipschitzWith 1 (Prod.snd : EuclideanSpace ℝ (Fin dx) ×
      EuclideanSpace ℝ (Fin dr) → EuclideanSpace ℝ (Fin dr)) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by simp [Prod.dist_eq]
  have h1 : LipschitzWith (Lf₀ + Lc) (fun u : EuclideanSpace ℝ (Fin dx) ×
      EuclideanSpace ℝ (Fin dr) ↦ f₀ u.1 + P.C.toEuclideanLin u.2) := by
    have ha : LipschitzWith Lf₀ (fun u : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr) ↦
        f₀ u.1) := by
      have h := hf₀.comp hfst
      simpa [Function.comp_def, mul_one] using h
    have hb : LipschitzWith Lc (fun u : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr) ↦
        P.C.toEuclideanLin u.2) := by
      have h := P.C.toEuclideanLin.toContinuousLinearMap.lipschitzWith.comp hsnd
      simpa [Function.comp_def, mul_one] using h
    exact ha.add hb
  have h2 : LipschitzWith (Lσ * (La + Lb)) (fun u : EuclideanSpace ℝ (Fin dx) ×
      EuclideanSpace ℝ (Fin dr) ↦
      entrywiseActivation σ₀ (P.A.toEuclideanLin u.2 + P.B.toEuclideanLin u.1 + P.c)) := by
    have ha : LipschitzWith La (fun u : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr) ↦
        P.A.toEuclideanLin u.2) := by
      have h := P.A.toEuclideanLin.toContinuousLinearMap.lipschitzWith.comp hsnd
      simpa [Function.comp_def, mul_one] using h
    have hb : LipschitzWith Lb (fun u : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr) ↦
        P.B.toEuclideanLin u.1) := by
      have h := P.B.toEuclideanLin.toContinuousLinearMap.lipschitzWith.comp hfst
      simpa [Function.comp_def, mul_one] using h
    have hlin : LipschitzWith (La + Lb) (fun u : EuclideanSpace ℝ (Fin dx) ×
        EuclideanSpace ℝ (Fin dr) ↦ P.A.toEuclideanLin u.2 + P.B.toEuclideanLin u.1 + P.c) := by
      simpa [add_zero] using (ha.add hb).add (LipschitzWith.const P.c)
    exact hσ_lip.comp hlin
  exact ⟨max (Lf₀ + Lc) (Lσ * (La + Lb)), h1.prodMk h2⟩

/-- **Block-matrix continuous-time linear-coupling RNN construction**
(Section 8.3 (Appendix), `\label{eq:fullapproxsub1}`):
given two-layer network parameters `(C_g, B_g, A_g, c_g)` of width `N_g` and
`(C_h, B_h, A_h, c_h)` of width `N_h`, constructs the `LinearCouplingRNN dx (N_g + N_h)` with:
- `C_δ = [0, C_h]`
- `B_δ = [B_g; B_h]`
- `A_δ = [[A_g C_g, 0], [A_h C_g, 0]]`
- `c_δ = [c_g; c_h]`. -/
def linearCouplingRNNOfTwoLayer {Ng Nh : ℕ}
    (Cg : Matrix (Fin dy) (Fin Ng) ℝ) (Bg : Matrix (Fin Ng) (Fin dx) ℝ)
    (Ag : Matrix (Fin Ng) (Fin dy) ℝ) (cg : EuclideanSpace ℝ (Fin Ng))
    (Ch : Matrix (Fin dx) (Fin Nh) ℝ) (Bh : Matrix (Fin Nh) (Fin dx) ℝ)
    (Ah : Matrix (Fin Nh) (Fin dy) ℝ) (ch : EuclideanSpace ℝ (Fin Nh)) :
    LinearCouplingRNN dx (Ng + Nh) where
  A := Matrix.of fun i j ↦
    Fin.addCases
      (fun ig ↦ Fin.addCases (fun jg ↦ (Ag * Cg) ig jg) (fun _ ↦ 0) j)
      (fun ih ↦ Fin.addCases (fun jg ↦ (Ah * Cg) ih jg) (fun _ ↦ 0) j) i
  B := Matrix.of fun i l ↦ Fin.addCases (fun ig ↦ Bg ig l) (fun ih ↦ Bh ih l) i
  C := Matrix.of fun l j ↦ Fin.addCases (fun _ ↦ 0) (fun jh ↦ Ch l jh) j
  c := WithLp.toLp 2 (Fin.append cg.ofLp ch.ofLp)

/-- Exact lifting lemma (Section 8.3 (Appendix), `\label{eq:fullapproxsub1}`):
if `(x_δ, r_δ)` solves the block-matrix `LinearCouplingRNN` with `r_δ = [z_δ; n_δ]`, then setting
`y_δ(t) := C_g z_δ(t)` and `m_δ(t) := C_h n_δ(t)` produces an exact solution `(x_δ, y_δ, m_δ)` of
the approximate augmented ODE `\label{eq:fullapprox}`:
`ẋ_δ = f₀(x_δ) + m_δ`,
`ẏ_δ = C_g σ(B_g x_δ + A_g y_δ + c_g)`,
`ṁ_δ = C_h σ(B_h x_δ + A_h y_δ + c_h)`. -/
theorem linearCouplingRNNOfTwoLayer_projects_to_approx {Ng Nh : ℕ}
    {f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)} {σ₀ : ℝ → ℝ}
    (Cg : Matrix (Fin dy) (Fin Ng) ℝ) (Bg : Matrix (Fin Ng) (Fin dx) ℝ)
    (Ag : Matrix (Fin Ng) (Fin dy) ℝ) (cg : EuclideanSpace ℝ (Fin Ng))
    (Ch : Matrix (Fin dx) (Fin Nh) ℝ) (Bh : Matrix (Fin Nh) (Fin dx) ℝ)
    (Ah : Matrix (Fin Nh) (Fin dy) ℝ) (ch : EuclideanSpace ℝ (Fin Nh))
    {K : ℝ≥0}
    (hLip : LipschitzWith K ((linearCouplingRNNOfTwoLayer Cg Bg Ag cg Ch Bh Ah ch).rhs f₀ σ₀))
    (u₀ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin (Ng + Nh))) (t : ℝ) :
    let P := linearCouplingRNNOfTwoLayer Cg Bg Ag cg Ch Bh Ah ch
    let sol := P.sol f₀ σ₀ hLip u₀
    let projZ : EuclideanSpace ℝ (Fin (Ng + Nh)) →L[ℝ] EuclideanSpace ℝ (Fin Ng) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun r ↦ WithLp.toLp 2 fun i ↦ r.ofLp (Fin.castAdd Nh i)
          map_add' := fun _ _ ↦ by ext; rfl
          map_smul' := fun _ _ ↦ by ext; rfl }
    let projN : EuclideanSpace ℝ (Fin (Ng + Nh)) →L[ℝ] EuclideanSpace ℝ (Fin Nh) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun r ↦ WithLp.toLp 2 fun i ↦ r.ofLp (Fin.natAdd Ng i)
          map_add' := fun _ _ ↦ by ext; rfl
          map_smul' := fun _ _ ↦ by ext; rfl }
    let w : ℝ → (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) ×
        EuclideanSpace ℝ (Fin dx) :=
      fun s ↦ (((sol s).1, Cg.toEuclideanLin (projZ (sol s).2)),
               Ch.toEuclideanLin (projN (sol s).2))
    let Fapprox : (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) ×
        EuclideanSpace ℝ (Fin dx) →
        (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) ×
        EuclideanSpace ℝ (Fin dx) :=
      fun q ↦ ((f₀ q.1.1 + q.2,
                Cg.toEuclideanLin (entrywiseActivation σ₀
                  (Bg.toEuclideanLin q.1.1 + Ag.toEuclideanLin q.1.2 + cg))),
               Ch.toEuclideanLin (entrywiseActivation σ₀
                  (Bh.toEuclideanLin q.1.1 + Ah.toEuclideanLin q.1.2 + ch)))
    HasDerivAt w (Fapprox (w t)) t := by
  intro P sol projZ projN w Fapprox
  have hsol := ODE.hasDerivAt_globalSolution (P.rhs f₀ σ₀) hLip u₀ t
  have hx : HasDerivAt (fun s ↦ (sol s).1) (f₀ (sol t).1 + P.C.toEuclideanLin (sol t).2) t :=
    hsol.fst
  have hr : HasDerivAt (fun s ↦ (sol s).2)
      (entrywiseActivation σ₀
        (P.A.toEuclideanLin (sol t).2 + P.B.toEuclideanLin (sol t).1 + P.c)) t := hsol.snd
  have hC_eq : P.C.toEuclideanLin (sol t).2 = Ch.toEuclideanLin (projN (sol t).2) := by
    ext l
    simp only [P, linearCouplingRNNOfTwoLayer, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.of_apply, projN]
    rw [Fin.sum_univ_add]
    have h0 : ∑ i : Fin Ng, (0 : ℝ) * (sol t).2.ofLp (Fin.castAdd Nh i) = 0 := by simp
    simp only [Fin.addCases_left, Fin.addCases_right]
    rw [h0, zero_add]
    rfl
  have hpre_left (i : Fin Ng) :
      (P.A.toEuclideanLin (sol t).2 + P.B.toEuclideanLin (sol t).1 + P.c).ofLp (Fin.castAdd Nh i) =
      (Bg.toEuclideanLin (sol t).1 + Ag.toEuclideanLin (Cg.toEuclideanLin (projZ (sol t).2)) +
        cg).ofLp i := by
    simp only [PiLp.add_apply, P, linearCouplingRNNOfTwoLayer, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, projZ, Fin.addCases_left,
      Fin.append_left]
    rw [Fin.sum_univ_add]
    have h0 : ∑ j : Fin Nh, (0 : ℝ) * (sol t).2.ofLp (Fin.natAdd Ng j) = 0 := by simp
    simp only [Fin.addCases_left, Fin.addCases_right]
    rw [h0, add_zero]
    have hmul : ∑ j : Fin Ng, (Ag * Cg) i j * (sol t).2.ofLp (Fin.castAdd Nh j) =
        ∑ k : Fin dy, Ag i k * ∑ j : Fin Ng, Cg k j * (sol t).2.ofLp (Fin.castAdd Nh j) := by
      simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, ofLp_toLp]
    rw [hmul]; ring
  have hpre_right (i : Fin Nh) :
      (P.A.toEuclideanLin (sol t).2 + P.B.toEuclideanLin (sol t).1 + P.c).ofLp (Fin.natAdd Ng i) =
      (Bh.toEuclideanLin (sol t).1 + Ah.toEuclideanLin (Cg.toEuclideanLin (projZ (sol t).2)) +
        ch).ofLp i := by
    simp only [PiLp.add_apply, P, linearCouplingRNNOfTwoLayer, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, projZ, Fin.addCases_right,
      Fin.append_right]
    rw [Fin.sum_univ_add]
    have h0 : ∑ j : Fin Nh, (0 : ℝ) * (sol t).2.ofLp (Fin.natAdd Ng j) = 0 := by simp
    simp only [Fin.addCases_left, Fin.addCases_right]
    rw [h0, add_zero]
    have hmul : ∑ j : Fin Ng, (Ah * Cg) i j * (sol t).2.ofLp (Fin.castAdd Nh j) =
        ∑ k : Fin dy, Ah i k * ∑ j : Fin Ng, Cg k j * (sol t).2.ofLp (Fin.castAdd Nh j) := by
      simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, ofLp_toLp]
    rw [hmul]; ring
  have hZ : HasDerivAt (fun s ↦ projZ (sol s).2)
      (entrywiseActivation σ₀ (Bg.toEuclideanLin (sol t).1 +
        Ag.toEuclideanLin (Cg.toEuclideanLin (projZ (sol t).2)) + cg)) t := by
    have h := projZ.hasFDerivAt.comp_hasDerivAt t hr
    have heq : projZ (entrywiseActivation σ₀
        (P.A.toEuclideanLin (sol t).2 + P.B.toEuclideanLin (sol t).1 + P.c)) =
        entrywiseActivation σ₀ (Bg.toEuclideanLin (sol t).1 +
          Ag.toEuclideanLin (Cg.toEuclideanLin (projZ (sol t).2)) + cg) := by
      ext i
      simp only [projZ, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        entrywiseActivation_apply, hpre_left i]
    rwa [heq] at h
  have hN : HasDerivAt (fun s ↦ projN (sol s).2)
      (entrywiseActivation σ₀ (Bh.toEuclideanLin (sol t).1 +
        Ah.toEuclideanLin (Cg.toEuclideanLin (projZ (sol t).2)) + ch)) t := by
    have h := projN.hasFDerivAt.comp_hasDerivAt t hr
    have heq : projN (entrywiseActivation σ₀
        (P.A.toEuclideanLin (sol t).2 + P.B.toEuclideanLin (sol t).1 + P.c)) =
        entrywiseActivation σ₀ (Bh.toEuclideanLin (sol t).1 +
          Ah.toEuclideanLin (Cg.toEuclideanLin (projZ (sol t).2)) + ch) := by
      ext i
      simp only [projN, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        entrywiseActivation_apply, hpre_right i]
    rwa [heq] at h
  have hy : HasDerivAt (fun s ↦ Cg.toEuclideanLin (projZ (sol s).2))
      (Cg.toEuclideanLin (entrywiseActivation σ₀ (Bg.toEuclideanLin (sol t).1 +
        Ag.toEuclideanLin (Cg.toEuclideanLin (projZ (sol t).2)) + cg))) t :=
    Cg.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hZ
  have hm : HasDerivAt (fun s ↦ Ch.toEuclideanLin (projN (sol s).2))
      (Ch.toEuclideanLin (entrywiseActivation σ₀ (Bh.toEuclideanLin (sol t).1 +
        Ah.toEuclideanLin (Cg.toEuclideanLin (projZ (sol t).2)) + ch))) t :=
    Ch.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hN
  rw [hC_eq] at hx
  exact (hx.prodMk hy).prodMk hm

/-- **Local-Lipschitz Gronwall bootstrap lemma**: pivoting the error bound on the locally
Lipschitz exact vector field `v₁` over `closedBall 0 (R + 1)` yields a trajectory bound
`‖w(t) - w_δ(t)‖ ≤ η * T * exp (L₁ * t)` whose exponential constant `L₁` is completely
independent of `v₂`'s Lipschitz constant `K₂`. -/
lemma norm_sub_le_of_local_lipschitz_bootstrap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {v₁ v₂ : E → E} {K₂ : ℝ≥0} (hv₂ : LipschitzWith K₂ v₂)
    {R L₁ T η : ℝ} (hL₁ : 0 ≤ L₁) (hT : 0 < T) (hη : 0 < η)
    (hv₁_lip : ∀ x ∈ Metric.closedBall (0 : E) (R + 1), ∀ y ∈ Metric.closedBall (0 : E) (R + 1),
      ‖v₁ x - v₁ y‖ ≤ L₁ * ‖x - y‖)
    (happrox : ∀ z ∈ Metric.closedBall (0 : E) (R + 1), ‖v₁ z - v₂ z‖ ≤ η)
    (hsmall : η * T * Real.exp (L₁ * T) < 1)
    {w : ℝ → E} {w₀ : E}
    (hw0 : w 0 = w₀) (hw_deriv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt w (v₁ (w t)) t)
    (hw_stay : ∀ t ∈ Icc (0 : ℝ) T, ‖w t‖ ≤ R) :
    ∀ t ∈ Icc (0 : ℝ) T,
      ‖w t - ODE.globalSolution v₂ hv₂ w₀ t‖ ≤ η * T * Real.exp (L₁ * t) := by
  let wδ := ODE.globalSolution v₂ hv₂ w₀
  have hcont_w : ContinuousOn w (Icc 0 T) :=
    fun t ht ↦ (hw_deriv t ht).continuousAt.continuousWithinAt
  have hcont_wδ : Continuous wδ := ODE.continuous_globalSolution_apply v₂ hv₂ w₀
  have hcont_diff : ContinuousOn (fun t ↦ ‖w t - wδ t‖) (Icc 0 T) :=
    (hcont_w.sub hcont_wδ.continuousOn).norm
  have hcomp_lip : ∀ {γ : ℝ → E} {t₀ : ℝ}, t₀ ≤ T → ContinuousOn γ (Icc 0 T) →
      (∀ s ∈ Icc 0 t₀, γ s ∈ Metric.closedBall (0 : E) (R + 1)) →
      ContinuousOn (fun s ↦ v₁ (γ s)) (Icc 0 t₀) := by
    intro γ t₀ ht₀ hcont_γ hball_γ s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht₀⟩
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hcw := hcont_γ s hsT
    rw [Metric.continuousWithinAt_iff] at hcw
    obtain ⟨δc, hδc, hδc_bound⟩ := hcw (ε / (L₁ + 1)) (by positivity)
    refine ⟨δc, hδc, fun r hr hdist ↦ ?_⟩
    have hrT : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans ht₀⟩
    rw [dist_eq_norm]
    calc
      ‖v₁ (γ r) - v₁ (γ s)‖ ≤ L₁ * ‖γ r - γ s‖ :=
        hv₁_lip (γ r) (hball_γ r hr) (γ s) (hball_γ s hs)
      _ ≤ L₁ * (ε / (L₁ + 1)) := by
        have := hδc_bound hrT hdist
        rw [dist_eq_norm] at this
        exact mul_le_mul_of_nonneg_left this.le hL₁
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith
  have hgron_on : ∀ τ ∈ Icc (0 : ℝ) T,
      (∀ s ∈ Icc (0 : ℝ) τ, ‖w s - wδ s‖ ≤ 1) →
      ∀ t ∈ Icc (0 : ℝ) τ, ‖w t - wδ t‖ ≤ η * T * Real.exp (L₁ * t) := by
    intro τ hτ hle1
    have hcont_φ : ContinuousOn (fun t ↦ ‖w t - wδ t‖) (Icc 0 τ) :=
      hcont_diff.mono (Icc_subset_Icc_right hτ.2)
    have hgron : ∀ t ∈ Icc (0 : ℝ) τ,
        ‖w t - wδ t‖ ≤ η * T + L₁ * ∫ s in (0 : ℝ)..t, ‖w s - wδ s‖ := by
      intro t ht
      have hcont_v1w : ContinuousOn (fun s ↦ v₁ (w s)) (uIcc 0 t) := by
        rw [uIcc_of_le ht.1]
        exact hcomp_lip (ht.2.trans hτ.2) hcont_w fun s hs ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]
          linarith [hw_stay s ⟨hs.1, hs.2.trans (ht.2.trans hτ.2)⟩]
      have hcont_v1wδ : ContinuousOn (fun s ↦ v₁ (wδ s)) (uIcc 0 t) := by
        rw [uIcc_of_le ht.1]
        exact hcomp_lip (ht.2.trans hτ.2) hcont_wδ.continuousOn fun s hs ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]
          have hsτ : s ∈ Icc 0 τ := ⟨hs.1, hs.2.trans ht.2⟩
          have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans (ht.2.trans hτ.2)⟩
          have htri : ‖wδ s‖ ≤ ‖w s‖ + ‖w s - wδ s‖ := by
            have : wδ s = w s - (w s - wδ s) := by abel
            calc ‖wδ s‖ = ‖w s - (w s - wδ s)‖ := by rw [← this]
              _ ≤ ‖w s‖ + ‖w s - wδ s‖ := norm_sub_le _ _
          linarith [hw_stay s hsT, hle1 s hsτ]
      have hcont_v2wδ : ContinuousOn (fun s ↦ v₂ (wδ s)) (uIcc 0 t) :=
        (hv₂.continuous.comp hcont_wδ).continuousOn
      have hi1 : IntervalIntegrable (fun s ↦ v₁ (w s)) volume 0 t := hcont_v1w.intervalIntegrable
      have hi2 : IntervalIntegrable (fun s ↦ v₂ (wδ s)) volume 0 t := hcont_v2wδ.intervalIntegrable
      have hw_int : w t - w 0 = ∫ s in (0 : ℝ)..t, v₁ (w s) :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs ↦ hw_deriv s (by
            rw [uIcc_of_le ht.1] at hs
            exact ⟨hs.1, hs.2.trans (ht.2.trans hτ.2)⟩)) hi1).symm
      have hwδ_int : wδ t - w₀ = ∫ s in (0 : ℝ)..t, v₂ (wδ s) := by
        have := ODE.globalSolution_eq_integral v₂ hv₂ w₀ t
        change wδ t = w₀ + ∫ s in (0 : ℝ)..t, v₂ (wδ s) at this
        rw [this]; abel
      have hi_lip : IntervalIntegrable (fun s ↦ v₁ (w s) - v₁ (wδ s)) volume 0 t :=
        (hcont_v1w.sub hcont_v1wδ).intervalIntegrable
      have hi_err : IntervalIntegrable (fun s ↦ v₁ (wδ s) - v₂ (wδ s)) volume 0 t :=
        (hcont_v1wδ.sub hcont_v2wδ).intervalIntegrable
      have hsplit : w t - wδ t = (∫ s in (0 : ℝ)..t, (v₁ (w s) - v₁ (wδ s))) +
          (∫ s in (0 : ℝ)..t, (v₁ (wδ s) - v₂ (wδ s))) := by
        have hsub : w t - wδ t = (w t - w 0) - (wδ t - w₀) := by rw [hw0]; abel
        rw [hsub, hw_int, hwδ_int, ← intervalIntegral.integral_sub hi1 hi2,
          ← intervalIntegral.integral_add hi_lip hi_err]
        refine intervalIntegral.integral_congr fun s _ ↦ by abel
      have hnorm_err : ‖∫ s in (0 : ℝ)..t, (v₁ (wδ s) - v₂ (wδ s))‖ ≤ η * T := by
        have h1 : ‖∫ s in (0 : ℝ)..t, (v₁ (wδ s) - v₂ (wδ s))‖ ≤ η * |t - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
            rw [uIoc_of_le ht.1] at hs
            have hsτ : s ∈ Icc 0 τ := ⟨hs.1.le, hs.2.trans ht.2⟩
            have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans (ht.2.trans hτ.2)⟩
            refine happrox (wδ s) ?_
            rw [Metric.mem_closedBall, dist_zero_right]
            have htri : ‖wδ s‖ ≤ ‖w s‖ + ‖w s - wδ s‖ := by
              have : wδ s = w s - (w s - wδ s) := by abel
              calc ‖wδ s‖ = ‖w s - (w s - wδ s)‖ := by rw [← this]
                _ ≤ ‖w s‖ + ‖w s - wδ s‖ := norm_sub_le _ _
            linarith [hw_stay s hsT, hle1 s hsτ]
        rw [sub_zero, abs_of_nonneg ht.1] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (ht.2.trans hτ.2) hη.le)
      have hnorm_lip : ‖∫ s in (0 : ℝ)..t, (v₁ (w s) - v₁ (wδ s))‖ ≤
          L₁ * ∫ s in (0 : ℝ)..t, ‖w s - wδ s‖ := by
        calc
          ‖∫ s in (0 : ℝ)..t, (v₁ (w s) - v₁ (wδ s))‖
              ≤ ∫ s in (0 : ℝ)..t, ‖v₁ (w s) - v₁ (wδ s)‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht.1
          _ ≤ ∫ s in (0 : ℝ)..t, L₁ * ‖w s - wδ s‖ := by
            refine intervalIntegral.integral_mono_on ht.1
              ((hcont_v1w.sub hcont_v1wδ).norm.intervalIntegrable)
              (((hcont_diff.mono (by
                rw [uIcc_of_le ht.1]
                exact Icc_subset_Icc_right (ht.2.trans hτ.2))).const_mul L₁).intervalIntegrable)
              fun s hs ↦ ?_
            have hsτ : s ∈ Icc 0 τ := ⟨hs.1, hs.2.trans ht.2⟩
            have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans (ht.2.trans hτ.2)⟩
            refine hv₁_lip (w s) ?_ (wδ s) ?_
            · rw [Metric.mem_closedBall, dist_zero_right]; linarith [hw_stay s hsT]
            · rw [Metric.mem_closedBall, dist_zero_right]
              have htri : ‖wδ s‖ ≤ ‖w s‖ + ‖w s - wδ s‖ := by
                have : wδ s = w s - (w s - wδ s) := by abel
                calc ‖wδ s‖ = ‖w s - (w s - wδ s)‖ := by rw [← this]
                  _ ≤ ‖w s‖ + ‖w s - wδ s‖ := norm_sub_le _ _
              linarith [hw_stay s hsT, hle1 s hsτ]
          _ = L₁ * ∫ s in (0 : ℝ)..t, ‖w s - wδ s‖ := intervalIntegral.integral_const_mul _ _
      rw [hsplit]
      exact (norm_add_le _ _).trans (by linarith)
    intro t ht
    simpa only [sub_zero] using
      TauCeti.le_mul_exp_of_le_add_mul_integral hcont_φ hL₁ hgron t ht
  have hall_le1 : ∀ t ∈ Icc (0 : ℝ) T, ‖w t - wδ t‖ ≤ 1 := by
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := {t ∈ Icc (0 : ℝ) T | 1 ≤ ‖w t - wδ t‖}
    have hS_ne : S.Nonempty := by
      obtain ⟨t₁, ht₁, hgt⟩ := hnot
      exact ⟨t₁, ht₁, hgt.le⟩
    have hS_closed : IsClosed S :=
      hcont_diff.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
    let tstar := sInf S
    have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hle_tstar : ∀ s ∈ Icc (0 : ℝ) tstar, ‖w s - wδ s‖ ≤ 1 := by
      intro s hs
      rcases hs.2.eq_or_lt with rfl | hlt
      · rcases eq_or_lt_of_le htstar_mem.1.1 with h0 | hpos
        · rw [← h0, hw0, show wδ 0 = w₀ from ODE.globalSolution_zero v₂ hv₂ w₀, sub_self, norm_zero]
          exact zero_le_one
        · have hleft : ∀ r ∈ Ico (0 : ℝ) tstar, ‖w r - wδ r‖ < 1 := by
            intro r hr
            by_contra hge
            push Not at hge
            have hrS : r ∈ S := ⟨⟨hr.1, hr.2.le.trans htstar_mem.1.2⟩, hge⟩
            exact not_le_of_gt hr.2 (csInf_le hS_bdd hrS)
          have hlim' : Tendsto (fun r ↦ ‖w r - wδ r‖) (𝓝[Ioo 0 tstar] tstar)
              (𝓝 ‖w tstar - wδ tstar‖) :=
            (hcont_diff tstar htstar_mem.1).tendsto.mono_left
              (nhdsWithin_mono tstar fun r hr ↦ ⟨hr.1.le, hr.2.le.trans htstar_mem.1.2⟩)
          have hne : (𝓝[Ioo (0 : ℝ) tstar] tstar).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.mp
              (by rw [closure_Ioo hpos.ne]; exact ⟨hpos.le, le_rfl⟩)
          exact le_of_tendsto hlim' (eventually_nhdsWithin_of_forall fun r hr ↦
            (hleft r ⟨hr.1.le, hr.2⟩).le)
      · by_contra hgt
        push Not at hgt
        have hsS : s ∈ S := ⟨⟨hs.1, hs.2.trans htstar_mem.1.2⟩, hgt.le⟩
        exact not_le_of_gt hlt (csInf_le hS_bdd hsS)
    have hbound := hgron_on tstar htstar_mem.1 hle_tstar tstar ⟨htstar_mem.1.1, le_rfl⟩
    have hexp_le : η * T * Real.exp (L₁ * tstar) ≤ η * T * Real.exp (L₁ * T) := by
      gcongr
      exact htstar_mem.1.2
    linarith [htstar_mem.2, hbound, hexp_le, hsmall]
  exact hgron_on T ⟨hT.le, le_rfl⟩ hall_le1

/-- **Uniform `C²` mollification preserving global Lipschitz constant**:
convolving an `Lm`-Lipschitz function `m : ℝ^{dx} × ℝ^{dy} → ℝ^{dx}` with a normalized smooth
bump function of outer radius `rOut > 0` (against Haar measure on `ℝ^{dx} × ℝ^{dy}`) produces a
`ContDiff ℝ 2` function `m_ε` with the **exact same** Lipschitz constant `Lm` and uniform
approximation error `‖m p - m_ε p‖ ≤ Lm * rOut` on all of `ℝ^{dx} × ℝ^{dy}`. -/
theorem mollify_lipschitz_contDiff2
    (m : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dx))
    {Lm : ℝ≥0} (hm : LipschitzWith Lm m) {rOut : ℝ} (hr : 0 < rOut) :
    ∃ mε : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dx),
      LipschitzWith Lm mε ∧ ContDiff ℝ 2 mε ∧
      ∀ p, ‖m p - mε p‖ ≤ (Lm : ℝ) * rOut := by
  let μ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) := Measure.addHaar
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :=
    { rIn := rOut / 2, rOut := rOut, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let mε := φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] m
  refine ⟨mε, hm.normed_convolution φ, ?_, ?_⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (φ.contDiff_normed) hm.continuous.locallyIntegrable
  · intro p
    rw [norm_sub_rev, ← dist_eq_norm]
    refine φ.dist_normed_convolution_le hm.continuous.aestronglyMeasurable fun q hq ↦ ?_
    rw [Metric.mem_ball] at hq
    exact (hm.dist_le_mul q p).trans (mul_le_mul_of_nonneg_left hq.le Lm.coe_nonneg)

/-- **Continuity and local Lipschitz regularity of `errorTimeDerivField` for `C²` `m_ε`**:
when `f₀` and `g†` are merely globally Lipschitz and `m_ε ∈ C²` is globally Lipschitz,
`h_ε(x, y) = D m_ε(x, y)(f₀(x) + m_ε(x, y), g†(x, y))` is continuous everywhere and Lipschitz
on every closed ball `Metric.closedBall 0 R`, without any differentiability assumption on `f₀` or
`g†`. -/
theorem local_lipschitz_errorTimeDerivField
    {f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)}
    {mε : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dx)}
    {gDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dy)}
    {Lf₀ Lm Lg : ℝ≥0} (hf₀ : LipschitzWith Lf₀ f₀) (hm : LipschitzWith Lm mε)
    (hg : LipschitzWith Lg gDag) (hm_cd : ContDiff ℝ 2 mε) (R : ℝ) :
    Continuous (errorTimeDerivField f₀ mε gDag) ∧
    ∃ Lh : ℝ, 0 ≤ Lh ∧
      ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) R,
      ∀ q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) R,
        ‖errorTimeDerivField f₀ mε gDag p - errorTimeDerivField f₀ mε gDag q‖ ≤
          Lh * ‖p - q‖ := by
  let v : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) →
      EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) :=
    coupledRHS f₀ mε gDag 1
  let L_v_nn : ℝ≥0 := max (Lf₀ + Lm) (‖(1 : ℝ)⁻¹‖₊ * Lg)
  have hv_lip : LipschitzWith L_v_nn v := lipschitzWith_coupledRHS hf₀ hm hg 1
  have hv_eq : ∀ p, v p = (f₀ p.1 + mε p, gDag p) := fun p ↦ by
    simp [v, coupledRHS_def]
  have hh_eq : errorTimeDerivField f₀ mε gDag = fun p ↦ (fderiv ℝ mε p) (v p) := by
    ext p i
    simp [errorTimeDerivField_def, hv_eq]
  have hfd_cd : ContDiff ℝ 1 (fderiv ℝ mε) := hm_cd.fderiv_right (by norm_num)
  have hcont : Continuous (errorTimeDerivField f₀ mε gDag) := by
    rw [hh_eq]
    exact (hm_cd.continuous_fderiv (by norm_num)).clm_apply hv_lip.continuous
  refine ⟨hcont, ?_⟩
  let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) R
  have hK : IsCompact K := isCompact_closedBall 0 R
  obtain ⟨M_Df, hM_Df⟩ := hK.exists_bound_of_continuousOn
    (hm_cd.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨L_Df, hL_Df⟩ := hK.exists_bound_of_continuousOn
    (hfd_cd.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨M_v, hM_v⟩ := hK.exists_bound_of_continuousOn hv_lip.continuous.continuousOn
  let M_Df_nn : ℝ := max M_Df 0
  let L_Df_nn : ℝ := max L_Df 0
  let M_v_nn : ℝ := max M_v 0
  refine ⟨M_Df_nn * (L_v_nn : ℝ) + L_Df_nn * M_v_nn, by positivity, fun p hp q hq ↦ ?_⟩
  rw [hh_eq]
  have hsplit : (fderiv ℝ mε p) (v p) - (fderiv ℝ mε q) (v q) =
      (fderiv ℝ mε p) (v p - v q) + (fderiv ℝ mε p - fderiv ℝ mε q) (v q) := by
    simp only [FunLike.coe_sub, Pi.sub_apply, map_sub]; abel
  rw [hsplit]
  have h1 : ‖(fderiv ℝ mε p) (v p - v q)‖ ≤ M_Df_nn * ((L_v_nn : ℝ) * ‖p - q‖) := by
    have hle := (fderiv ℝ mε p).le_opNorm (v p - v q)
    have hD : ‖fderiv ℝ mε p‖ ≤ M_Df_nn := (hM_Df p hp).trans (le_max_left _ _)
    have hv : ‖v p - v q‖ ≤ (L_v_nn : ℝ) * ‖p - q‖ := by
      simpa only [dist_eq_norm] using hv_lip.dist_le_mul p q
    exact hle.trans (mul_le_mul hD hv (norm_nonneg _) (le_max_right _ _))
  have h2 : ‖(fderiv ℝ mε p - fderiv ℝ mε q) (v q)‖ ≤ (L_Df_nn * ‖p - q‖) * M_v_nn := by
    have hle := (fderiv ℝ mε p - fderiv ℝ mε q).le_opNorm (v q)
    have hconv : Convex ℝ K := convex_closedBall 0 R
    have hD : ‖fderiv ℝ mε p - fderiv ℝ mε q‖ ≤ L_Df_nn * ‖p - q‖ :=
      hconv.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hfd_cd.differentiable one_ne_zero z)
        (fun z hz ↦ (hL_Df z hz).trans (le_max_left _ _)) hq hp
    have hv : ‖v q‖ ≤ M_v_nn := (hM_v q hq).trans (le_max_left _ _)
    exact hle.trans
      (mul_le_mul hD hv (norm_nonneg _) (mul_nonneg (le_max_right _ _) (norm_nonneg _)))
  calc
    ‖(fderiv ℝ mε p) (v p - v q) + (fderiv ℝ mε p - fderiv ℝ mε q) (v q)‖
        ≤ ‖(fderiv ℝ mε p) (v p - v q)‖ + ‖(fderiv ℝ mε p - fderiv ℝ mε q) (v q)‖ :=
      norm_add_le _ _
    _ ≤ M_Df_nn * ((L_v_nn : ℝ) * ‖p - q‖) + (L_Df_nn * ‖p - q‖) * M_v_nn := add_le_add h1 h2
    _ = (M_Df_nn * (L_v_nn : ℝ) + L_Df_nn * M_v_nn) * ‖p - q‖ := by ring

end LinearCouplingLift

end Papers.arxiv_2107_06658
