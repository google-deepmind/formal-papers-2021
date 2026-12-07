module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Mera, Tomoki Ozawa, "Engineering
   geometrically flat Chern bands with Fubini-Study K\"ahler structure", arXiv:2107.09039 (v2),
   https://arxiv.org/abs/2107.09039, DOI: https://doi.org/10.1103/PhysRevB.104.115160. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09039.HamiltonianTruncation
public import Papers.arxiv_2107_09039.FidelityDiscretization

/-!
# Plaquette Wilson Loops and Link Discretization Asymptotics

Formalization of Appendix B link and plaquette Wilson-loop discretization formulas of Mera and
Ozawa (*Engineering geometrically flat Chern bands with Fubini–Study Kähler structure*,
`arXiv:2107.09039v2`), re-exporting Section 6.A (`HamiltonianTruncation`) and the second-order
Bloch fidelity analysis (`FidelityDiscretization`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Plaquette Wilson loop**: `plaquetteWilsonLoop Ψ k ε₁ ε₂`, the four-link product around
   `(k, k + ε₁ e₁, k + ε₁ e₁ + ε₂ e₂, k + ε₂ e₂)`.
2. **Logarithmic link expansions**: `neg_log_fidelity_sq_link1`, `neg_log_fidelity_sq_link2`, and
   `neg_log_fidelity_sq_diag` recovering `g₁₁(k)`, `g₂₂(k)`, and `g₁₂(k)`.
3. **Plaquette Wilson-loop asymptotics**: `plaquetteWilsonLoop_asymptotics`,
   `star_plaquetteWilsonLoop_asymptotics`, and `plaquetteWilsonLoop_im_asymptotics` recovering
   `g₁₁(k)`, `g₂₂(k)`, and the Berry curvature `F₁₂(k)`.
-/

public section
noncomputable section

open Asymptotics ComplexConjugate Filter Finset Matrix
open scoped ContDiff Matrix.Norms.Elementwise Topology UpperHalfPlane

namespace Papers.arxiv_2107_09039

/-! ### 1. Four-Link Plaquette Wilson Loop -/

/-- Elementary 4-link plaquette Wilson loop around
`(k, k + ε₁ e₁, k + ε₁ e₁ + ε₂ e₂, k + ε₂ e₂)` (`main.tex:685–707`). -/
def plaquetteWilsonLoop {n : ℕ} (Ψ : (Fin 2 → ℝ) → Fin n → ℂ) (k : Fin 2 → ℝ)
    (ε₁ ε₂ : ℝ) : ℂ :=
  let k₁ := k
  let k₂ := k + ε₁ • Pi.single 0 1
  let k₃ := k + ε₁ • Pi.single 0 1 + ε₂ • Pi.single 1 1
  let k₄ := k + ε₂ • Pi.single 1 1
  blochInner (Ψ k₁) (Ψ k₂) * blochInner (Ψ k₂) (Ψ k₃) *
    blochInner (Ψ k₃) (Ψ k₄) * blochInner (Ψ k₄) (Ψ k₁)

theorem plaquetteWilsonLoop_def {n : ℕ} :
    plaquetteWilsonLoop (n := n) = fun Ψ k ε₁ ε₂ ↦
      let k₁ := k
      let k₂ := k + ε₁ • Pi.single 0 1
      let k₃ := k + ε₁ • Pi.single 0 1 + ε₂ • Pi.single 1 1
      let k₄ := k + ε₂ • Pi.single 1 1
      blochInner (Ψ k₁) (Ψ k₂) * blochInner (Ψ k₂) (Ψ k₃) *
        blochInner (Ψ k₃) (Ψ k₄) * blochInner (Ψ k₄) (Ψ k₁) := by
  unfold plaquetteWilsonLoop; rfl

@[simp] theorem plaquetteWilsonLoop_apply {n : ℕ} (Ψ : (Fin 2 → ℝ) → Fin n → ℂ)
    (k : Fin 2 → ℝ) (ε₁ ε₂ : ℝ) :
    plaquetteWilsonLoop Ψ k ε₁ ε₂ =
      blochInner (Ψ k) (Ψ (k + ε₁ • Pi.single 0 1)) *
        blochInner (Ψ (k + ε₁ • Pi.single 0 1))
          (Ψ (k + ε₁ • Pi.single 0 1 + ε₂ • Pi.single 1 1)) *
        blochInner (Ψ (k + ε₁ • Pi.single 0 1 + ε₂ • Pi.single 1 1))
          (Ψ (k + ε₂ • Pi.single 1 1)) *
        blochInner (Ψ (k + ε₂ • Pi.single 1 1)) (Ψ k) := by
  unfold plaquetteWilsonLoop; rfl

/-! ### 2. Logarithmic Link Discretization Formulas -/

private lemma neg_log_fidelity_sq_axis {n : ℕ} {Ψ : (Fin 2 → ℝ) → Fin n → ℂ}
    (hΨ : ContDiff ℝ 2 Ψ) (hnorm : ∀ x, blochInner (Ψ x) (Ψ x) = 1) (k : Fin 2 → ℝ) (i : Fin 2) :
    (fun ε : ℝ ↦
      -Real.log (Complex.normSq (blochInner (Ψ k) (Ψ (k + ε • Pi.single i 1)))) -
        quantumMetric (rankOneProj Ψ) k i i * ε ^ 2)
      =o[nhds (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 := by
  have hfid : (fun ε : ℝ ↦
      Complex.normSq (blochInner (Ψ k) (Ψ (k + ε • Pi.single i 1))) -
        (1 - quantumMetric (rankOneProj Ψ) k i i * ε ^ 2))
      =o[nhds (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 := by
    refine (fidelity_sq_asymptotics hΨ hnorm k (Pi.single i 1)).congr'
      (Filter.Eventually.of_forall fun ε ↦ ?_) Filter.EventuallyEq.rfl
    fin_cases i <;> simp [Fin.sum_univ_two]
  refine neg_log_one_sub_compose (by simpa using (continuous_pow 2).tendsto (0 : ℝ)) ?_ hfid
  refine Asymptotics.IsBigO.of_bound |quantumMetric (rankOneProj Ψ) k i i|
    (Filter.Eventually.of_forall fun ε ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]

/-- Logarithmic fidelity expansion along `e₁`:
`-log |⟨Ψ(k) | Ψ(k + ε₁ e₁)⟩|² = g₁₁(k) ε₁² + o(ε₁²)` (`main.tex:691`). -/
theorem neg_log_fidelity_sq_link1 {n : ℕ} {Ψ : (Fin 2 → ℝ) → Fin n → ℂ}
    (hΨ : ContDiff ℝ 2 Ψ) (hnorm : ∀ x, blochInner (Ψ x) (Ψ x) = 1) (k : Fin 2 → ℝ) :
    (fun ε₁ : ℝ ↦
      -Real.log (Complex.normSq (blochInner (Ψ k) (Ψ (k + ε₁ • Pi.single 0 1)))) -
        quantumMetric (rankOneProj Ψ) k 0 0 * ε₁ ^ 2)
      =o[nhds (0 : ℝ)] fun ε₁ : ℝ ↦ ε₁ ^ 2 :=
  neg_log_fidelity_sq_axis hΨ hnorm k 0

/-- Logarithmic fidelity expansion along `e₂`:
`-log |⟨Ψ(k) | Ψ(k + ε₂ e₂)⟩|² = g₂₂(k) ε₂² + o(ε₂²)` (`main.tex:692`). -/
theorem neg_log_fidelity_sq_link2 {n : ℕ} {Ψ : (Fin 2 → ℝ) → Fin n → ℂ}
    (hΨ : ContDiff ℝ 2 Ψ) (hnorm : ∀ x, blochInner (Ψ x) (Ψ x) = 1) (k : Fin 2 → ℝ) :
    (fun ε₂ : ℝ ↦
      -Real.log (Complex.normSq (blochInner (Ψ k) (Ψ (k + ε₂ • Pi.single 1 1)))) -
        quantumMetric (rankOneProj Ψ) k 1 1 * ε₂ ^ 2)
      =o[nhds (0 : ℝ)] fun ε₂ : ℝ ↦ ε₂ ^ 2 :=
  neg_log_fidelity_sq_axis hΨ hnorm k 1

/-- Logarithmic fidelity expansion along `ε₁ e₁ + ε₂ e₂`:
`-log |⟨Ψ(k) | Ψ(k + ε₁ e₁ + ε₂ e₂)⟩|² = g₁₁(k) ε₁² + 2 g₁₂(k) ε₁ ε₂ + g₂₂(k) ε₂² + o(ε₁² + ε₂²)`
(`main.tex:693–695`). -/
theorem neg_log_fidelity_sq_diag {n : ℕ} {Ψ : (Fin 2 → ℝ) → Fin n → ℂ}
    (hΨ : ContDiff ℝ 2 Ψ) (hnorm : ∀ x, blochInner (Ψ x) (Ψ x) = 1) (k : Fin 2 → ℝ) :
    (fun ε : ℝ × ℝ ↦
      -Real.log (Complex.normSq
          (blochInner (Ψ k) (Ψ (k + ε.1 • Pi.single 0 1 + ε.2 • Pi.single 1 1)))) -
        (quantumMetric (rankOneProj Ψ) k 0 0 * ε.1 ^ 2 +
          2 * quantumMetric (rankOneProj Ψ) k 0 1 * ε.1 * ε.2 +
          quantumMetric (rankOneProj Ψ) k 1 1 * ε.2 ^ 2))
      =o[nhds ((0, 0) : ℝ × ℝ)] fun ε : ℝ × ℝ ↦ ε.1 ^ 2 + ε.2 ^ 2 := by
  let vec : ℝ × ℝ → (Fin 2 → ℝ) := fun ε ↦ ε.1 • Pi.single 0 1 + ε.2 • Pi.single 1 1
  have hvec_cont : Continuous vec :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  have hcomp := (normSq_blochInner_shift_taylor2 hΨ hnorm k).comp_tendsto
    ((by simp [vec] : vec (0, 0) = 0) ▸ hvec_cont.tendsto (0, 0))
  have hfid : (fun ε : ℝ × ℝ ↦
      Complex.normSq (blochInner (Ψ k) (Ψ (k + ε.1 • Pi.single 0 1 + ε.2 • Pi.single 1 1))) -
        (1 - (quantumMetric (rankOneProj Ψ) k 0 0 * ε.1 ^ 2 +
          2 * quantumMetric (rankOneProj Ψ) k 0 1 * ε.1 * ε.2 +
          quantumMetric (rankOneProj Ψ) k 1 1 * ε.2 ^ 2)))
      =o[nhds ((0, 0) : ℝ × ℝ)] fun ε : ℝ × ℝ ↦ ε.1 ^ 2 + ε.2 ^ 2 := by
    refine hcomp.congr'
      (Filter.Eventually.of_forall fun ε ↦ ?_) (Filter.Eventually.of_forall fun ε ↦ ?_)
    · dsimp only [Function.comp_def]
      have hv0 : vec ε 0 = ε.1 := by simp [vec]
      have hv1 : vec ε 1 = ε.2 := by simp [vec]
      rw [hv0, hv1]; dsimp only [vec]; rw [← add_assoc]
    · dsimp only [Function.comp_def]; simp [vec]
  refine neg_log_one_sub_compose
    (((continuous_fst.pow 2).add (continuous_snd.pow 2)).tendsto' (0, 0) 0 (by simp))
    ?_ hfid
  set M := |quantumMetric (rankOneProj Ψ) k 0 0| +
    2 * |quantumMetric (rankOneProj Ψ) k 0 1| + |quantumMetric (rankOneProj Ψ) k 1 1|
  refine Asymptotics.IsBigO.of_bound M (Filter.Eventually.of_forall fun ε ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  have hab : |ε.1| * |ε.2| ≤ ε.1 ^ 2 + ε.2 ^ 2 := by
    nlinarith [sq_abs ε.1, sq_abs ε.2, sq_nonneg (|ε.1| - |ε.2|)]
  have htri : |quantumMetric (rankOneProj Ψ) k 0 0 * ε.1 ^ 2 +
      2 * quantumMetric (rankOneProj Ψ) k 0 1 * ε.1 * ε.2 +
      quantumMetric (rankOneProj Ψ) k 1 1 * ε.2 ^ 2| ≤
    |quantumMetric (rankOneProj Ψ) k 0 0| * ε.1 ^ 2 +
      2 * |quantumMetric (rankOneProj Ψ) k 0 1| * (|ε.1| * |ε.2|) +
      |quantumMetric (rankOneProj Ψ) k 1 1| * ε.2 ^ 2 := by
    have h1 : |quantumMetric (rankOneProj Ψ) k 0 0 * ε.1 ^ 2 +
        2 * quantumMetric (rankOneProj Ψ) k 0 1 * ε.1 * ε.2 +
        quantumMetric (rankOneProj Ψ) k 1 1 * ε.2 ^ 2| ≤
      |quantumMetric (rankOneProj Ψ) k 0 0 * ε.1 ^ 2| +
        |2 * quantumMetric (rankOneProj Ψ) k 0 1 * ε.1 * ε.2| +
        |quantumMetric (rankOneProj Ψ) k 1 1 * ε.2 ^ 2| :=
      le_trans (abs_add_le _ _) (add_le_add_left (abs_add_le _ _) _)
    simpa only [abs_mul, abs_sq, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), mul_assoc] using h1
  dsimp only [M]; nlinarith [sq_nonneg ε.1, sq_nonneg ε.2,
    abs_nonneg (quantumMetric (rankOneProj Ψ) k 0 0),
    abs_nonneg (quantumMetric (rankOneProj Ψ) k 0 1),
    abs_nonneg (quantumMetric (rankOneProj Ψ) k 1 1)]

/-! ### 3. Plaquette Wilson-Loop Asymptotics -/

/-- Second-order Taylor approximation for an inner product `⟨Ψ(k + a ε) | Ψ(k + b ε)⟩`. -/
theorem blochInner_pair_taylor2 {n : ℕ} {Ψ : (Fin 2 → ℝ) → Fin n → ℂ}
    (hΨ : ContDiff ℝ 2 Ψ) (k : Fin 2 → ℝ)
    {a b : ℝ × ℝ → (Fin 2 → ℝ)} (ha : Continuous a) (ha0 : a (0, 0) = 0)
    (hb : Continuous b) (hb0 : b (0, 0) = 0)
    (ha_bd : ∀ ε : ℝ × ℝ, a ε 0 ^ 2 + a ε 1 ^ 2 ≤ ε.1 ^ 2 + ε.2 ^ 2)
    (hb_bd : ∀ ε : ℝ × ℝ, b ε 0 ^ 2 + b ε 1 ^ 2 ≤ ε.1 ^ 2 + ε.2 ^ 2) :
    (fun ε : ℝ × ℝ ↦
      blochInner (Ψ (k + a ε)) (Ψ (k + b ε)) -
        blochInner (taylor2Poly Ψ k (a ε)) (taylor2Poly Ψ k (b ε)))
      =o[nhds ((0, 0) : ℝ × ℝ)] fun ε : ℝ × ℝ ↦ ε.1 ^ 2 + ε.2 ^ 2 := by
  have htay := contDiff_taylor2_coords hΨ k
  have hP_cont : Continuous (taylor2Poly Ψ k) := by simp only [taylor2Poly_def]; fun_prop
  have ho_sub {c : ℝ × ℝ → (Fin 2 → ℝ)} (hc : Continuous c) (hc0 : c (0, 0) = 0)
      (hcbd : ∀ ε : ℝ × ℝ, c ε 0 ^ 2 + c ε 1 ^ 2 ≤ ε.1 ^ 2 + ε.2 ^ 2) :
      (fun ε : ℝ × ℝ ↦ Ψ (k + c ε) - taylor2Poly Ψ k (c ε))
        =o[nhds ((0, 0) : ℝ × ℝ)] fun ε : ℝ × ℝ ↦ ε.1 ^ 2 + ε.2 ^ 2 := by
    refine (htay.comp_tendsto (hc0 ▸ hc.tendsto (0, 0))).trans_isBigO
      (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun ε ↦ ?_))
    dsimp only [Function.comp_def]
    rw [Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)),
      Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)), one_mul]
    exact hcbd ε
  have hM1 : ∀ᶠ ε : ℝ × ℝ in nhds (0, 0), ‖Ψ (k + b ε)‖ ≤ ‖Ψ k‖ + 1 := by
    have hlim : Tendsto (fun ε : ℝ × ℝ ↦ ‖Ψ (k + b ε)‖) (nhds (0, 0))
        (nhds ‖Ψ (k + b (0, 0))‖) :=
      (hΨ.continuous.comp (continuous_const.add hb)).norm.tendsto (0, 0)
    rw [hb0, add_zero] at hlim
    exact (hlim.eventually (gt_mem_nhds (by linarith : ‖Ψ k‖ < ‖Ψ k‖ + 1))).mono fun _ h ↦ h.le
  have hM2 : ∀ᶠ ε : ℝ × ℝ in nhds (0, 0), ‖taylor2Poly Ψ k (a ε)‖ ≤ ‖taylor2Poly Ψ k 0‖ + 1 := by
    have hlim : Tendsto (fun ε : ℝ × ℝ ↦ ‖taylor2Poly Ψ k (a ε)‖) (nhds (0, 0))
        (nhds ‖taylor2Poly Ψ k (a (0, 0))‖) :=
      (hP_cont.comp ha).norm.tendsto (0, 0)
    rw [ha0] at hlim
    exact (hlim.eventually (gt_mem_nhds (by linarith :
      ‖taylor2Poly Ψ k 0‖ < ‖taylor2Poly Ψ k 0‖ + 1))).mono fun _ h ↦ h.le
  refine ((blochInner_isLittleO_left (ho_sub ha ha0 ha_bd) hM1).add
    (blochInner_isLittleO_right (ho_sub hb hb0 hb_bd) hM2)).congr'
    (Filter.Eventually.of_forall fun ε ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only; rw [blochInner_sub_left, blochInner_sub_right]; ring

private lemma prod_two_quad_isLittleO {f₁ f₂ α₁ α₂ β₁ β₂ : ℝ × ℝ → ℂ}
    (hα₁ : α₁ =O[nhds ((0, 0) : ℝ × ℝ)] fun ε ↦ Real.sqrt (ε.1 ^ 2 + ε.2 ^ 2))
    (hα₂ : α₂ =O[nhds ((0, 0) : ℝ × ℝ)] fun ε ↦ Real.sqrt (ε.1 ^ 2 + ε.2 ^ 2))
    (hβ₁ : β₁ =O[nhds ((0, 0) : ℝ × ℝ)] fun ε ↦ ε.1 ^ 2 + ε.2 ^ 2)
    (hβ₂ : β₂ =O[nhds ((0, 0) : ℝ × ℝ)] fun ε ↦ ε.1 ^ 2 + ε.2 ^ 2)
    (hf₁ : (fun ε ↦ f₁ ε - (1 + α₁ ε + β₁ ε)) =o[nhds ((0, 0) : ℝ × ℝ)]
      fun ε ↦ ε.1 ^ 2 + ε.2 ^ 2)
    (hf₂ : (fun ε ↦ f₂ ε - (1 + α₂ ε + β₂ ε)) =o[nhds ((0, 0) : ℝ × ℝ)]
      fun ε ↦ ε.1 ^ 2 + ε.2 ^ 2) :
    (fun ε ↦ f₁ ε * f₂ ε - (1 + (α₁ ε + α₂ ε) + (β₁ ε + β₂ ε + α₁ ε * α₂ ε)))
      =o[nhds ((0, 0) : ℝ × ℝ)] fun ε ↦ ε.1 ^ 2 + ε.2 ^ 2 := by
  set L₁ : ℝ × ℝ → ℂ := fun ε ↦ 1 + α₁ ε + β₁ ε
  set L₂ : ℝ × ℝ → ℂ := fun ε ↦ 1 + α₂ ε + β₂ ε
  have hs_0 : Tendsto (fun ε : ℝ × ℝ ↦ ε.1 ^ 2 + ε.2 ^ 2) (nhds (0, 0)) (nhds 0) :=
    ((continuous_fst.pow 2).add (continuous_snd.pow 2)).tendsto' (0, 0) 0 (by simp)
  have hsq_0 :
      Tendsto (fun ε : ℝ × ℝ ↦ Real.sqrt (ε.1 ^ 2 + ε.2 ^ 2)) (nhds (0, 0)) (nhds 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hs_0
  have hL₂_bd : ∀ᶠ ε : ℝ × ℝ in nhds (0, 0), ‖L₂ ε‖ ≤ 2 := by
    have hL₂_1 : Tendsto L₂ (nhds (0, 0)) (nhds 1) := by
      simpa [L₂] using
        (tendsto_const_nhds.add (hα₂.trans_tendsto hsq_0)).add (hβ₂.trans_tendsto hs_0)
    exact (hL₂_1.norm.eventually (gt_mem_nhds (by simp : ‖(1 : ℂ)‖ < 2))).mono fun _ h ↦ h.le
  have hf₁_bd : ∀ᶠ ε : ℝ × ℝ in nhds (0, 0), ‖f₁ ε‖ ≤ 2 := by
    have hL₁_1 : Tendsto L₁ (nhds (0, 0)) (nhds 1) := by
      simpa [L₁] using
        (tendsto_const_nhds.add (hα₁.trans_tendsto hsq_0)).add (hβ₁.trans_tendsto hs_0)
    have hf₁_1 : Tendsto f₁ (nhds (0, 0)) (nhds 1) := by
      simpa [L₁] using (hf₁.isBigO.trans_tendsto hs_0).add hL₁_1
    exact (hf₁_1.norm.eventually (gt_mem_nhds (by simp : ‖(1 : ℂ)‖ < 2))).mono fun _ h ↦ h.le
  have h1 : (fun ε ↦ (f₁ ε - L₁ ε) * L₂ ε) =o[nhds (0, 0)] fun ε ↦ ε.1 ^ 2 + ε.2 ^ 2 := by
    rw [Asymptotics.isLittleO_iff] at hf₁ ⊢; intro c hc
    filter_upwards [hf₁ (show 0 < c / 2 by positivity), hL₂_bd] with ε h1 h2
    calc ‖(f₁ ε - L₁ ε) * L₂ ε‖ = ‖f₁ ε - L₁ ε‖ * ‖L₂ ε‖ := norm_mul _ _
      _ ≤ (c / 2 * ‖ε.1 ^ 2 + ε.2 ^ 2‖) * 2 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = c * ‖ε.1 ^ 2 + ε.2 ^ 2‖ := by ring
  have h2 : (fun ε ↦ f₁ ε * (f₂ ε - L₂ ε)) =o[nhds (0, 0)] fun ε ↦ ε.1 ^ 2 + ε.2 ^ 2 := by
    rw [Asymptotics.isLittleO_iff] at hf₂ ⊢; intro c hc
    filter_upwards [hf₂ (show 0 < c / 2 by positivity), hf₁_bd] with ε h1 h2
    calc ‖f₁ ε * (f₂ ε - L₂ ε)‖ = ‖f₁ ε‖ * ‖f₂ ε - L₂ ε‖ := norm_mul _ _
      _ ≤ 2 * (c / 2 * ‖ε.1 ^ 2 + ε.2 ^ 2‖) := mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
      _ = c * ‖ε.1 ^ 2 + ε.2 ^ 2‖ := by ring
  have hmul_ab {u v : ℝ × ℝ → ℂ}
      (hu : u =O[nhds ((0, 0) : ℝ × ℝ)] fun ε ↦ Real.sqrt (ε.1 ^ 2 + ε.2 ^ 2))
      (hv : v =O[nhds ((0, 0) : ℝ × ℝ)] fun ε ↦ ε.1 ^ 2 + ε.2 ^ 2) :
      (fun ε ↦ u ε * v ε) =o[nhds ((0, 0) : ℝ × ℝ)] fun ε ↦ ε.1 ^ 2 + ε.2 ^ 2 := by
    refine (hu.mul hv).trans_isLittleO (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
    filter_upwards [hsq_0.eventually (gt_mem_nhds hc)] with ε hε
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right hε.le (by positivity)
  have hmul_bb : (fun ε ↦ β₁ ε * β₂ ε) =o[nhds ((0, 0) : ℝ × ℝ)] fun ε ↦ ε.1 ^ 2 + ε.2 ^ 2 := by
    refine (hβ₁.mul hβ₂).trans_isLittleO (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
    filter_upwards [hs_0.eventually (gt_mem_nhds hc)] with ε hε
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right hε.le (by positivity)
  have hpoly := ((hmul_ab hα₁ hβ₂).add (hmul_ab hα₂ hβ₁ |>.congr'
    (Filter.Eventually.of_forall fun ε ↦ mul_comm _ _) Filter.EventuallyEq.rfl)).add hmul_bb
  refine ((h1.add h2).add hpoly).congr'
    (Filter.Eventually.of_forall fun ε ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only [L₁, L₂]; ring

private lemma monomial_2d_isLittleO {a b : ℕ} (hab : 3 ≤ a + b) (c : ℂ) :
    (fun ε : ℝ × ℝ ↦ (ε.1 ^ a * ε.2 ^ b : ℝ) * c)
      =o[nhds ((0, 0) : ℝ × ℝ)] fun ε : ℝ × ℝ ↦ ε.1 ^ 2 + ε.2 ^ 2 := by
  rw [Asymptotics.isLittleO_iff]; intro δ hδ
  set K := ‖c‖ + 1
  have hK : 0 < K := by positivity
  filter_upwards
    [Metric.ball_mem_nhds ((0, 0) : ℝ × ℝ) (by positivity : 0 < min 1 (δ / K))] with ε hε
  rw [Metric.mem_ball, dist_eq_norm, show ((0, 0) : ℝ × ℝ) = 0 from rfl, sub_zero] at hε
  have h1 : |ε.1| ≤ ‖ε‖ := by simpa [Real.norm_eq_abs] using norm_fst_le ε
  have h2 : |ε.2| ≤ ‖ε‖ := by simpa [Real.norm_eq_abs] using norm_snd_le ε
  have hn1 : ‖ε‖ ≤ 1 := (lt_of_lt_of_le hε (min_le_left _ _)).le
  have hnc : ‖ε‖ ≤ δ / K := (lt_of_lt_of_le hε (min_le_right _ _)).le
  have hS : 0 ≤ ε.1 ^ 2 + ε.2 ^ 2 := by positivity
  have hp : |ε.1| ^ a * |ε.2| ^ b ≤ ‖ε‖ * (ε.1 ^ 2 + ε.2 ^ 2) := by
    have hpow : |ε.1| ^ a * |ε.2| ^ b ≤ ‖ε‖ ^ (a + b) := by
      rw [pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1 a)
        (pow_le_pow_left₀ (abs_nonneg _) h2 b) (by positivity) (by positivity)
    have hpow3 : ‖ε‖ ^ (a + b) ≤ ‖ε‖ ^ 3 := pow_le_pow_of_le_one (norm_nonneg _) hn1 hab
    have h3S : ‖ε‖ ^ 3 ≤ ‖ε‖ * (ε.1 ^ 2 + ε.2 ^ 2) := by
      have hmax : ‖ε‖ ^ 2 ≤ ε.1 ^ 2 + ε.2 ^ 2 := by
        have hm : ‖ε‖ ≤ max |ε.1| |ε.2| := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        rcases le_max_iff.mp hm with h1' | h2'
        · nlinarith [sq_abs ε.1, sq_nonneg ε.2, norm_nonneg ε]
        · nlinarith [sq_abs ε.2, sq_nonneg ε.1, norm_nonneg ε]
      calc ‖ε‖ ^ 3 = ‖ε‖ * ‖ε‖ ^ 2 := by ring
        _ ≤ ‖ε‖ * (ε.1 ^ 2 + ε.2 ^ 2) := mul_le_mul_of_nonneg_left hmax (norm_nonneg _)
    linarith
  calc ‖(ε.1 ^ a * ε.2 ^ b : ℝ) * c‖
      = (|ε.1| ^ a * |ε.2| ^ b) * ‖c‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
    _ ≤ (‖ε‖ * (ε.1 ^ 2 + ε.2 ^ 2)) * K :=
        mul_le_mul hp (by dsimp [K]; linarith) (norm_nonneg _) (by positivity)
    _ ≤ (δ / K) * K * (ε.1 ^ 2 + ε.2 ^ 2) := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnc hK.le) hS; linarith
    _ = δ * ‖ε.1 ^ 2 + ε.2 ^ 2‖ := by rw [Real.norm_of_nonneg hS]; field_simp [hK.ne']

/-- Second-order asymptotic expansion of the 4-link plaquette Wilson loop (`main.tex:685–707`). -/
theorem plaquetteWilsonLoop_asymptotics {n : ℕ} {Ψ : (Fin 2 → ℝ) → Fin n → ℂ}
    (hΨ : ContDiff ℝ 2 Ψ) (hnorm : ∀ x, blochInner (Ψ x) (Ψ x) = 1) (k : Fin 2 → ℝ) :
    (fun ε : ℝ × ℝ ↦
      plaquetteWilsonLoop Ψ k ε.1 ε.2 -
        (1 - (((quantumMetric (rankOneProj Ψ) k 0 0 * ε.1 ^ 2 +
          quantumMetric (rankOneProj Ψ) k 1 1 * ε.2 ^ 2 : ℝ) : ℂ)) +
          berryCurvature (rankOneProj Ψ) k * ((ε.1 * ε.2 : ℝ) : ℂ)))
      =o[nhds ((0, 0) : ℝ × ℝ)] fun ε : ℝ × ℝ ↦ ε.1 ^ 2 + ε.2 ^ 2 := by
  obtain ⟨id1, id2, id11, id22, id12⟩ := normalized_bloch_deriv_identities hΨ hnorm k
  set ψ := Ψ k; set ψ₁ := vecDeriv Ψ 0 k; set ψ₂ := vecDeriv Ψ 1 k
  set ψ₁₁ := vecDeriv (vecDeriv Ψ 0) 0 k; set ψ₁₂ := vecDeriv (vecDeriv Ψ 1) 0 k
  set ψ₂₂ := vecDeriv (vecDeriv Ψ 1) 1 k
  let h₁ : ℝ × ℝ → (Fin 2 → ℝ) := fun _ ↦ 0
  let h₂ : ℝ × ℝ → (Fin 2 → ℝ) := fun ε ↦ ε.1 • Pi.single 0 1
  let h₃ : ℝ × ℝ → (Fin 2 → ℝ) := fun ε ↦ ε.1 • Pi.single 0 1 + ε.2 • Pi.single 1 1
  let h₄ : ℝ × ℝ → (Fin 2 → ℝ) := fun ε ↦ ε.2 • Pi.single 1 1
  have hc2 : Continuous h₂ := continuous_fst.smul continuous_const
  have hc4 : Continuous h₄ := continuous_snd.smul continuous_const
  have hc3 : Continuous h₃ := hc2.add hc4
  have ho_lin (c : ℂ) (m : Fin 2) :
      (fun ε : ℝ × ℝ ↦ ((if m = 0 then ε.1 else ε.2 : ℝ) : ℂ) * c)
        =O[nhds ((0, 0) : ℝ × ℝ)] fun ε : ℝ × ℝ ↦ Real.sqrt (ε.1 ^ 2 + ε.2 ^ 2) := by
    refine Asymptotics.IsBigO.of_bound ‖c‖ (Filter.Eventually.of_forall fun ε ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
    split_ifs
    · exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg ε.2])
    · exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg ε.1])
  have ho_b2 (c₂₀ c₁₁ c₀₂ : ℂ) :
      (fun ε : ℝ × ℝ ↦ (ε.1 ^ 2 : ℝ) * c₂₀ + (ε.1 * ε.2 : ℝ) * c₁₁ + (ε.2 ^ 2 : ℝ) * c₀₂)
        =O[nhds ((0, 0) : ℝ × ℝ)] fun ε : ℝ × ℝ ↦ ε.1 ^ 2 + ε.2 ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (‖c₂₀‖ + ‖c₁₁‖ + ‖c₀₂‖)
      (Filter.Eventually.of_forall fun ε ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hab : |ε.1| * |ε.2| ≤ ε.1 ^ 2 + ε.2 ^ 2 := by
      nlinarith [sq_abs ε.1, sq_abs ε.2, sq_nonneg (|ε.1| - |ε.2|)]
    have htri : ‖(ε.1 ^ 2 : ℝ) * c₂₀ + (ε.1 * ε.2 : ℝ) * c₁₁ + (ε.2 ^ 2 : ℝ) * c₀₂‖ ≤
        ‖(ε.1 ^ 2 : ℝ) * c₂₀‖ + ‖(ε.1 * ε.2 : ℝ) * c₁₁‖ + ‖(ε.2 ^ 2 : ℝ) * c₀₂‖ :=
      le_trans (norm_add_le _ _) (add_le_add_left (norm_add_le _ _) _)
    have htri' : ‖(ε.1 ^ 2 : ℝ) * c₂₀ + (ε.1 * ε.2 : ℝ) * c₁₁ + (ε.2 ^ 2 : ℝ) * c₀₂‖ ≤
        ε.1 ^ 2 * ‖c₂₀‖ + |ε.1| * |ε.2| * ‖c₁₁‖ + ε.2 ^ 2 * ‖c₀₂‖ := by
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_sq] using htri
    nlinarith [sq_nonneg ε.1, sq_nonneg ε.2, norm_nonneg c₂₀, norm_nonneg c₁₁, norm_nonneg c₀₂]
  set f₁ : ℝ × ℝ → ℂ := fun ε ↦ blochInner (Ψ (k + h₁ ε)) (Ψ (k + h₂ ε))
  set f₂ : ℝ × ℝ → ℂ := fun ε ↦ blochInner (Ψ (k + h₂ ε)) (Ψ (k + h₃ ε))
  set f₃ : ℝ × ℝ → ℂ := fun ε ↦ blochInner (Ψ (k + h₃ ε)) (Ψ (k + h₄ ε))
  set f₄ : ℝ × ℝ → ℂ := fun ε ↦ blochInner (Ψ (k + h₄ ε)) (Ψ (k + h₁ ε))
  set α₁ : ℝ × ℝ → ℂ := fun ε ↦ (ε.1 : ℂ) * blochInner ψ ψ₁
  set α₂ : ℝ × ℝ → ℂ := fun ε ↦ (ε.2 : ℂ) * blochInner ψ ψ₂
  set α₃ : ℝ × ℝ → ℂ := fun ε ↦ (ε.1 : ℂ) * blochInner ψ₁ ψ
  set α₄ : ℝ × ℝ → ℂ := fun ε ↦ (ε.2 : ℂ) * blochInner ψ₂ ψ
  set β₁ : ℝ × ℝ → ℂ := fun ε ↦ ((1 / 2 : ℝ) * ε.1 ^ 2 : ℝ) * blochInner ψ ψ₁₁
  set β₂ : ℝ × ℝ → ℂ := fun ε ↦
    (ε.1 * ε.2 : ℝ) * (blochInner ψ₁ ψ₂ + blochInner ψ ψ₁₂) +
      ((1 / 2 : ℝ) * ε.2 ^ 2 : ℝ) * blochInner ψ ψ₂₂
  set β₃ : ℝ × ℝ → ℂ := fun ε ↦
    (ε.1 * ε.2 : ℝ) * (blochInner ψ₁ ψ₂ + blochInner ψ₁₂ ψ) +
      ((1 / 2 : ℝ) * ε.1 ^ 2 : ℝ) * blochInner ψ₁₁ ψ
  set β₄ : ℝ × ℝ → ℂ := fun ε ↦ ((1 / 2 : ℝ) * ε.2 ^ 2 : ℝ) * blochInner ψ₂₂ ψ
  have hh1_bd (ε : ℝ × ℝ) : h₁ ε 0 ^ 2 + h₁ ε 1 ^ 2 ≤ ε.1 ^ 2 + ε.2 ^ 2 := by
    simpa [h₁] using add_nonneg (sq_nonneg ε.1) (sq_nonneg ε.2)
  have hh2_bd (ε : ℝ × ℝ) : h₂ ε 0 ^ 2 + h₂ ε 1 ^ 2 ≤ ε.1 ^ 2 + ε.2 ^ 2 := by
    have h20 : h₂ ε 0 = ε.1 := by simp [h₂]
    have h21 : h₂ ε 1 = 0 := by simp [h₂]
    rw [h20, h21]; linarith [sq_nonneg ε.2]
  have hh3_bd (ε : ℝ × ℝ) : h₃ ε 0 ^ 2 + h₃ ε 1 ^ 2 ≤ ε.1 ^ 2 + ε.2 ^ 2 := by simp [h₃]
  have hh4_bd (ε : ℝ × ℝ) : h₄ ε 0 ^ 2 + h₄ ε 1 ^ 2 ≤ ε.1 ^ 2 + ε.2 ^ 2 := by
    have h40 : h₄ ε 0 = 0 := by simp [h₄]
    have h41 : h₄ ε 1 = ε.2 := by simp [h₄]
    rw [h40, h41]; linarith [sq_nonneg ε.1]
  have hf₁ : (fun ε ↦ f₁ ε - (1 + α₁ ε + β₁ ε)) =o[nhds (0, 0)] fun ε ↦ ε.1 ^ 2 + ε.2 ^ 2 := by
    refine (blochInner_pair_taylor2 hΨ k continuous_const rfl hc2 (by simp [h₂])
      hh1_bd hh2_bd).congr' (Filter.Eventually.of_forall fun ε ↦ ?_) Filter.EventuallyEq.rfl
    have htz : taylor2Poly Ψ k (h₁ ε) = Ψ k := by rw [taylor2Poly_apply]; dsimp only [h₁]; simp
    have hb0 : h₂ ε 0 = ε.1 := by simp [h₂]
    have hb1 : h₂ ε 1 = 0 := by simp [h₂]
    dsimp only; rw [htz, taylor2Poly_apply, hb0, hb1]
    dsimp only [f₁, h₁, α₁, β₁, ψ, ψ₁, ψ₁₁]
    simp only [zero_smul, add_zero, zero_pow two_ne_zero, mul_zero,
      blochInner_add_right, blochInner_smul_right, hnorm k]
  have hf₄ : (fun ε ↦ f₄ ε - (1 + α₄ ε + β₄ ε)) =o[nhds (0, 0)] fun ε ↦ ε.1 ^ 2 + ε.2 ^ 2 := by
    refine (blochInner_pair_taylor2 hΨ k hc4 (by simp [h₄]) continuous_const rfl
      hh4_bd hh1_bd).congr' (Filter.Eventually.of_forall fun ε ↦ ?_) Filter.EventuallyEq.rfl
    have htz : taylor2Poly Ψ k (h₁ ε) = Ψ k := by rw [taylor2Poly_apply]; dsimp only [h₁]; simp
    have ha0 : h₄ ε 0 = 0 := by simp [h₄]
    have ha1 : h₄ ε 1 = ε.2 := by simp [h₄]
    dsimp only; rw [taylor2Poly_apply, ha0, ha1, htz]
    dsimp only [f₄, h₁, α₄, β₄, ψ, ψ₂, ψ₂₂]
    simp only [zero_smul, add_zero, zero_pow two_ne_zero, mul_zero, zero_mul,
      blochInner_add_left, blochInner_smul_left, hnorm k]
  have hf₂ : (fun ε ↦ f₂ ε - (1 + α₂ ε + β₂ ε)) =o[nhds (0, 0)] fun ε ↦ ε.1 ^ 2 + ε.2 ^ 2 := by
    have hrem := blochInner_pair_taylor2 hΨ k hc2 (by simp [h₂]) hc3 (by simp [h₃])
      hh2_bd hh3_bd
    have hho := (((monomial_2d_isLittleO (a := 3) (b := 0) (by norm_num)
        ((1 / 2 : ℝ) * blochInner ψ₁₁ ψ₁ + (1 / 2 : ℝ) * blochInner ψ₁ ψ₁₁)).add
      (monomial_2d_isLittleO (a := 2) (b := 1) (by norm_num)
        ((1 / 2 : ℝ) * blochInner ψ₁₁ ψ₂ + blochInner ψ₁ ψ₁₂))).add
      ((monomial_2d_isLittleO (a := 1) (b := 2) (by norm_num)
        ((1 / 2 : ℝ) * blochInner ψ₁ ψ₂₂)).add
      (monomial_2d_isLittleO (a := 4) (b := 0) (by norm_num)
        ((1 / 4 : ℝ) * blochInner ψ₁₁ ψ₁₁)))).add
      ((monomial_2d_isLittleO (a := 3) (b := 1) (by norm_num)
        ((1 / 2 : ℝ) * blochInner ψ₁₁ ψ₁₂)).add
      (monomial_2d_isLittleO (a := 2) (b := 2) (by norm_num)
        ((1 / 4 : ℝ) * blochInner ψ₁₁ ψ₂₂)))
    refine (hrem.add hho).congr' (Filter.Eventually.of_forall fun ε ↦ ?_) Filter.EventuallyEq.rfl
    have ha0 : h₂ ε 0 = ε.1 := by simp [h₂]
    have ha1 : h₂ ε 1 = 0 := by simp [h₂]
    have hb0 : h₃ ε 0 = ε.1 := by simp [h₃]
    have hb1 : h₃ ε 1 = ε.2 := by simp [h₃]
    dsimp only; rw [taylor2Poly_apply, taylor2Poly_apply, ha0, ha1, hb0, hb1]
    dsimp only [f₂, α₂, β₂]
    simp only [zero_smul, add_zero, zero_pow two_ne_zero, mul_zero,
      blochInner_add_left, blochInner_add_right, blochInner_smul_left, blochInner_smul_right,
      hnorm k]
    push_cast; linear_combination -(ε.1 : ℂ) * id1 - ((1 / 2 : ℂ) * (ε.1 : ℂ) ^ 2) * id11
  have hf₃ : (fun ε ↦ f₃ ε - (1 + α₃ ε + β₃ ε)) =o[nhds (0, 0)] fun ε ↦ ε.1 ^ 2 + ε.2 ^ 2 := by
    have hrem := blochInner_pair_taylor2 hΨ k hc3 (by simp [h₃]) hc4 (by simp [h₄])
      hh3_bd hh4_bd
    have hho := (((monomial_2d_isLittleO (a := 2) (b := 1) (by norm_num)
        ((1 / 2 : ℝ) * blochInner ψ₁₁ ψ₂)).add
      (monomial_2d_isLittleO (a := 1) (b := 2) (by norm_num)
        ((1 / 2 : ℝ) * blochInner ψ₁ ψ₂₂ + blochInner ψ₁₂ ψ₂))).add
      ((monomial_2d_isLittleO (a := 0) (b := 3) (by norm_num)
        ((1 / 2 : ℝ) * blochInner ψ₂ ψ₂₂ + (1 / 2 : ℝ) * blochInner ψ₂₂ ψ₂)).add
      (monomial_2d_isLittleO (a := 2) (b := 2) (by norm_num)
        ((1 / 4 : ℝ) * blochInner ψ₁₁ ψ₂₂)))).add
      ((monomial_2d_isLittleO (a := 1) (b := 3) (by norm_num)
        ((1 / 2 : ℝ) * blochInner ψ₁₂ ψ₂₂)).add
      (monomial_2d_isLittleO (a := 0) (b := 4) (by norm_num)
        ((1 / 4 : ℝ) * blochInner ψ₂₂ ψ₂₂)))
    refine (hrem.add hho).congr' (Filter.Eventually.of_forall fun ε ↦ ?_) Filter.EventuallyEq.rfl
    have ha0 : h₃ ε 0 = ε.1 := by simp [h₃]
    have ha1 : h₃ ε 1 = ε.2 := by simp [h₃]
    have hb0 : h₄ ε 0 = 0 := by simp [h₄]
    have hb1 : h₄ ε 1 = ε.2 := by simp [h₄]
    dsimp only; rw [taylor2Poly_apply, taylor2Poly_apply, ha0, ha1, hb0, hb1]
    dsimp only [f₃, α₃, β₃]
    simp only [zero_smul, add_zero, zero_pow two_ne_zero, zero_mul,
      blochInner_add_left, blochInner_add_right, blochInner_smul_left, blochInner_smul_right,
      hnorm k]
    push_cast; linear_combination -(ε.2 : ℂ) * id2 - ((1 / 2 : ℂ) * (ε.2 : ℂ) ^ 2) * id22
  have h12 := prod_two_quad_isLittleO (ho_lin _ 0) (ho_lin _ 1)
    (ho_b2 ((1 / 2 : ℝ) * blochInner ψ ψ₁₁) 0 0 |>.congr'
      (Filter.Eventually.of_forall fun ε ↦ by dsimp only [β₁]; push_cast; ring)
      Filter.EventuallyEq.rfl)
    (ho_b2 0 (blochInner ψ₁ ψ₂ + blochInner ψ ψ₁₂) ((1 / 2 : ℝ) * blochInner ψ ψ₂₂) |>.congr'
      (Filter.Eventually.of_forall fun ε ↦ by dsimp only [β₂]; push_cast; ring)
      Filter.EventuallyEq.rfl)
    hf₁ hf₂
  have h34 := prod_two_quad_isLittleO (ho_lin _ 0) (ho_lin _ 1)
    (ho_b2 ((1 / 2 : ℝ) * blochInner ψ₁₁ ψ) (blochInner ψ₁ ψ₂ + blochInner ψ₁₂ ψ) 0 |>.congr'
      (Filter.Eventually.of_forall fun ε ↦ by dsimp only [β₃]; push_cast; ring)
      Filter.EventuallyEq.rfl)
    (ho_b2 0 0 ((1 / 2 : ℝ) * blochInner ψ₂₂ ψ) |>.congr'
      (Filter.Eventually.of_forall fun ε ↦ by dsimp only [β₄]; push_cast; ring)
      Filter.EventuallyEq.rfl)
    hf₃ hf₄
  have h1234 := prod_two_quad_isLittleO
    ((ho_lin _ 0).add (ho_lin _ 1)) ((ho_lin _ 0).add (ho_lin _ 1))
    ((ho_b2 ((1 / 2 : ℝ) * blochInner ψ ψ₁₁) (blochInner ψ₁ ψ₂ + blochInner ψ ψ₁₂ +
        blochInner ψ ψ₁ * blochInner ψ ψ₂) ((1 / 2 : ℝ) * blochInner ψ ψ₂₂)).congr'
      (Filter.Eventually.of_forall fun ε ↦ by dsimp only [α₁, α₂, β₁, β₂]; push_cast; ring)
      Filter.EventuallyEq.rfl)
    ((ho_b2 ((1 / 2 : ℝ) * blochInner ψ₁₁ ψ) (blochInner ψ₁ ψ₂ + blochInner ψ₁₂ ψ +
        blochInner ψ₁ ψ * blochInner ψ₂ ψ) ((1 / 2 : ℝ) * blochInner ψ₂₂ ψ)).congr'
      (Filter.Eventually.of_forall fun ε ↦ by dsimp only [α₃, α₄, β₃, β₄]; push_cast; ring)
      Filter.EventuallyEq.rfl)
    h12 h34
  refine h1234.congr' (Filter.Eventually.of_forall fun ε ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only
  have him (u v : Fin n → ℂ) : (blochInner u u - blochInner v u * blochInner u v).im = 0 := by
    have h1 : (blochInner u u).im = 0 := by
      rw [blochInner_apply, Complex.im_sum]
      exact Finset.sum_eq_zero fun x _ ↦ by simp [Complex.mul_im]; ring
    have h2 : blochInner u v = star (blochInner v u) := (star_blochInner v u).symm
    rw [Complex.sub_im, h1, h2, Complex.star_def, Complex.mul_conj, Complex.ofReal_im, sub_zero]
  have hg00 : ((quantumMetric (rankOneProj Ψ) k 0 0 : ℝ) : ℂ) =
      blochInner ψ₁ ψ₁ - blochInner ψ ψ₁ * blochInner ψ₁ ψ := by
    rw [quantumMetric_rankOne_unit hΨ hnorm k 0 0]
    exact Complex.ext (by dsimp only [ψ, ψ₁]; simp) (by rw [Complex.ofReal_im, him ψ₁ ψ])
  have hg11 : ((quantumMetric (rankOneProj Ψ) k 1 1 : ℝ) : ℂ) =
      blochInner ψ₂ ψ₂ - blochInner ψ ψ₂ * blochInner ψ₂ ψ := by
    rw [quantumMetric_rankOne_unit hΨ hnorm k 1 1]
    exact Complex.ext (by dsimp only [ψ, ψ₂]; simp) (by rw [Complex.ofReal_im, him ψ₂ ψ])
  have hloop : plaquetteWilsonLoop Ψ k ε.1 ε.2 = f₁ ε * f₂ ε * (f₃ ε * f₄ ε) := by
    dsimp only [f₁, f₂, f₃, f₄, h₁, h₂, h₃, h₄]; rw [plaquetteWilsonLoop_apply]; ring
  rw [hloop, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, hg00, hg11,
    show berryCurvature (rankOneProj Ψ) k = blochInner ψ₁ ψ₂ - blochInner ψ₂ ψ₁ from
      berryCurvature_rankOne_unit hΨ hnorm k]
  dsimp only [α₁, α₂, α₃, α₄, β₁, β₂, β₃, β₄]; push_cast
  linear_combination
    -((ε.1 : ℂ) + (ε.1 : ℂ) * (ε.2 : ℂ) * (blochInner ψ ψ₂ + blochInner ψ₂ ψ)) * id1 -
    (ε.2 : ℂ) * id2 - ((1 / 2 : ℂ) * (ε.1 : ℂ) ^ 2) * id11 -
    ((1 / 2 : ℂ) * (ε.2 : ℂ) ^ 2) * id22 - ((ε.1 : ℂ) * (ε.2 : ℂ)) * id12

/-- Reverse-orientation plaquette Wilson loop expansion `∏_{i=1}^4 ⟨Ψ(k_{i+1}) | Ψ(k_i)⟩`
(`main.tex:706`). -/
theorem star_plaquetteWilsonLoop_asymptotics {n : ℕ} {Ψ : (Fin 2 → ℝ) → Fin n → ℂ}
    (hΨ : ContDiff ℝ 2 Ψ) (hnorm : ∀ x, blochInner (Ψ x) (Ψ x) = 1) (k : Fin 2 → ℝ) :
    (fun ε : ℝ × ℝ ↦
      star (plaquetteWilsonLoop Ψ k ε.1 ε.2) -
        (1 - (((quantumMetric (rankOneProj Ψ) k 0 0 * ε.1 ^ 2 +
          quantumMetric (rankOneProj Ψ) k 1 1 * ε.2 ^ 2 : ℝ) : ℂ)) -
          berryCurvature (rankOneProj Ψ) k * ((ε.1 * ε.2 : ℝ) : ℂ)))
      =o[nhds ((0, 0) : ℝ × ℝ)] fun ε : ℝ × ℝ ↦ ε.1 ^ 2 + ε.2 ^ 2 := by
  obtain ⟨_, _, hP, hP_diff⟩ := rankOneProj_unit_props hΨ hnorm k
  have hF_star : star (berryCurvature (rankOneProj Ψ) k) = -berryCurvature (rankOneProj Ψ) k := by
    rw [berryCurvature_eq_two_mul_I_mul_im hP_diff hP]; simp
  refine ((Complex.conjCLE.isBigO_comp _ (nhds ((0, 0) : ℝ × ℝ))).trans_isLittleO
    (plaquetteWilsonLoop_asymptotics hΨ hnorm k)).congr'
    (Filter.Eventually.of_forall fun ε ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only [Function.comp_def]
  change star (plaquetteWilsonLoop Ψ k ε.1 ε.2 - _) = _
  simp only [star_sub, star_add, star_one, star_mul', hF_star, Complex.star_def,
    Complex.conj_ofReal]
  ring

/-- Imaginary-part extraction of the Berry curvature from the plaquette Wilson loop
(`main.tex:687`). -/
theorem plaquetteWilsonLoop_im_asymptotics {n : ℕ} {Ψ : (Fin 2 → ℝ) → Fin n → ℂ}
    (hΨ : ContDiff ℝ 2 Ψ) (hnorm : ∀ x, blochInner (Ψ x) (Ψ x) = 1) (k : Fin 2 → ℝ) :
    (fun ε : ℝ × ℝ ↦
      (plaquetteWilsonLoop Ψ k ε.1 ε.2).im +
        (Complex.I * berryCurvature (rankOneProj Ψ) k).re * (ε.1 * ε.2))
      =o[nhds ((0, 0) : ℝ × ℝ)] fun ε : ℝ × ℝ ↦ ε.1 ^ 2 + ε.2 ^ 2 := by
  refine ((Complex.imCLM.isBigO_comp _ (nhds ((0, 0) : ℝ × ℝ))).trans_isLittleO
    (plaquetteWilsonLoop_asymptotics hΨ hnorm k)).congr'
    (Filter.Eventually.of_forall fun ε ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only [Function.comp_def, Complex.imCLM_apply]
  simp only [Complex.sub_im, Complex.add_im, Complex.one_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im]
  ring

end Papers.arxiv_2107_09039
