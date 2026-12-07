module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasso A. Okoudjou, Vignon Oussa, "The HRT
   conjecture for two classes of special configurations", arXiv:2110.04053 (v4),
   https://arxiv.org/abs/2110.04053. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_04053.ZakLemma

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Main Theorem and Heil Subconjecture Corollary (`arXiv:2110.04053v4`)

Formalizes Section 2 and Theorem 2 (`hrt.tex:234-249, 306-378`) together with the resolution of
Heil's HRT Subconjecture (`hrt.tex:251`, `\cite[Subconjecture 9.2]{Heil2006}`) for finite
integer-lattice extensions by a node `(α, β)` with
$\dim_{\mathbb{Q}}(\mathbb{Q} + \mathbb{Q}\alpha + \mathbb{Q}\beta) = 3$, proved unconditionally
under standard Lean axioms.

## Main declarations

- Section 2 Zak-domain identities:
  - `latticeTimeFreqFun`, `latticeTimeFreqFun_memWienerCont`, `coeFn_latticeTimeFreqSum_toLp`,
    `latticeTimeFreqFun_eq_timeFreqFun_of_toLp_eq` (`hrt.tex:258-261`).
  - `zakFun_latticeTimeFreqFun`, `zakFun_eq_line3`, `zakFun_eq_line0` (Eqs. (5)--(7),
    `hrt.tex:310-324`).
  - `norm_zakFun_add_step`, `norm_zakFun_add_nsmul` (Eq. (8), `hrt.tex:327-336`).
  - `norm_zakFun_unitSquareShift`, `mapsTo_unitSquareShift_zakZeroSet`,
    `zakFun_eq_zero_on_iUnion_iterate` (`hrt.tex:350-363`).
- Theorem 2 (`hrt.tex:234-249`):
  - `trigPoly_ne_zero` (`hrt.tex:318`).
  - `thm_amalgampertub_part1`, `thm_amalgampertub_part2`, `thm_amalgampertub_part3`,
    `thm_amalgampertub`.
- Heil's HRT Subconjecture (`hrt.tex:251`) and concrete 4-point witnesses:
  - `linearIndependent_gaborSystem_insert_int_lattice`,
    `heil_subconjecture_four_point_triangle`, `heil_subconjecture_one_three`,
    `exp_neg_abs_four_point_linearIndependent`.

## Source correspondence

Corresponds to `arXiv:2110.04053v4` (`hrt.tex`):

- Theorem 2 (`hrt.tex:234-249`): all three parts of Theorem 2.
- Line 251: application to Chris Heil's HRT Subconjecture (`\cite[Subconjecture 9.2]{Heil2006}`).
- Section 2 (`hrt.tex:306-378`): equations (5), (6), (7), (8), invariance of `zero(Zf)`, and the
  $\dim_{\mathbb{Q}} = 2$ and $\dim_{\mathbb{Q}} = 3$ deductions.

## Formalization Notes

None.
-/

public section
noncomputable section
open MeasureTheory Set
open scoped SchwartzMap

namespace Papers.arxiv_2110_04053

section SectionTwoEquations

/-- Pointwise finite integer-lattice time-frequency linear combination
`(J f)(t) = ∑_{k : Fin N} c_k (M_{y_k} T_{x_k} f)(t)`. -/
def latticeTimeFreqFun {N : ℕ} (c : Fin N → ℂ) (x y : Fin N → ℤ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑ k : Fin N, c k * timeFreqFun (y k : ℝ) (x k : ℝ) f t
theorem latticeTimeFreqFun_def {N : ℕ} (c : Fin N → ℂ) (x y : Fin N → ℤ) (f : ℝ → ℂ) (t : ℝ) :
    latticeTimeFreqFun c x y f t = ∑ k : Fin N, c k * timeFreqFun (y k : ℝ) (x k : ℝ) f t := by rfl

/-- `W₀(ℝ)` is closed under finite integer-lattice time-frequency combinations. -/
theorem latticeTimeFreqFun_memWienerCont {N : ℕ} (c : Fin N → ℂ) (x y : Fin N → ℤ)
    {f : ℝ → ℂ} (hf : MemWienerCont f) : MemWienerCont (latticeTimeFreqFun c x y f) := by
  classical
  have hfin : ∀ s : Finset (Fin N),
      MemWienerCont (fun t : ℝ ↦ ∑ k ∈ s, c k * timeFreqFun (y k : ℝ) (x k : ℝ) f t) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact memWienerCont_zero
    | @insert k s hk ih =>
        have hstep :
            (fun t : ℝ ↦ ∑ j ∈ insert k s, c j * timeFreqFun (y j : ℝ) (x j : ℝ) f t) =
              fun t : ℝ ↦ c k * timeFreqFun (y k : ℝ) (x k : ℝ) f t +
                ∑ j ∈ s, c j * timeFreqFun (y j : ℝ) (x j : ℝ) f t :=
          funext fun t ↦ Finset.sum_insert hk
        rw [hstep]
        exact ((hf.timeFreqFun (y k : ℝ) (x k : ℝ)).const_mul (c k)).add ih
  have hfun : latticeTimeFreqFun c x y f =
      fun t : ℝ ↦ ∑ k : Fin N, c k * timeFreqFun (y k : ℝ) (x k : ℝ) f t :=
    funext fun t ↦ latticeTimeFreqFun_def c x y f t
  rw [hfun]; exact hfin Finset.univ

/-- Almost-everywhere representative of `latticeTimeFreqSum c x y hf.toLp`. -/
theorem coeFn_latticeTimeFreqSum_toLp {N : ℕ} (c : Fin N → ℂ) (x y : Fin N → ℤ)
    {f : ℝ → ℂ} (hf : MemWienerCont f) :
    (⇑(latticeTimeFreqSum c x y hf.toLp) : ℝ → ℂ) =ᵐ[volume] latticeTimeFreqFun c x y f := by
  classical
  have htoLp_ae : (⇑hf.toLp : ℝ → ℂ) =ᵐ[volume] f := by
    rw [hf.toLp_def]; exact hf.memLp_two.coeFn_toLp
  have hfin : ∀ s : Finset (Fin N),
      (⇑(∑ k ∈ s, c k • timeFreqOp (y k : ℝ) (x k : ℝ) hf.toLp) : ℝ → ℂ) =ᵐ[volume]
        fun t : ℝ ↦ ∑ k ∈ s, c k * timeFreqFun (y k : ℝ) (x k : ℝ) f t := by
    intro s; induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact Lp.coeFn_zero ℂ 2 volume
    | @insert k s hk ih =>
        rw [Finset.sum_insert hk]
        have hqmp :=
          (measurePreserving_sub_right (volume : Measure ℝ) (x k : ℝ)).quasiMeasurePreserving
        filter_upwards [Lp.coeFn_add (c k • timeFreqOp (y k : ℝ) (x k : ℝ) hf.toLp)
            (∑ j ∈ s, c j • timeFreqOp (y j : ℝ) (x j : ℝ) hf.toLp),
          Lp.coeFn_smul (c k) (timeFreqOp (y k : ℝ) (x k : ℝ) hf.toLp),
          coeFn_timeFreqOp (y k : ℝ) (x k : ℝ) hf.toLp,
          hqmp.ae_eq_comp htoLp_ae, ih] with t hadd hsmul hop hshift hsum
        simp only [Function.comp_apply] at hshift
        rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hop, timeFreqFun_apply,
          hshift, hsum, Finset.sum_insert hk, timeFreqFun_apply]
  rw [latticeTimeFreqSum_def]; exact hfin Finset.univ

/-- For `f ∈ W₀(ℝ)`, the `L²(ℝ)` identity `∑ c_k M_{y_k} T_{x_k} f = M_α T_β f` implies
pointwise equality `latticeTimeFreqFun c x y f = timeFreqFun α β f` everywhere on `ℝ`. -/
theorem latticeTimeFreqFun_eq_timeFreqFun_of_toLp_eq {N : ℕ} (c : Fin N → ℂ) (x y : Fin N → ℤ)
    (α β : ℝ) {f : ℝ → ℂ} (hf : MemWienerCont f)
    (heq : latticeTimeFreqSum c x y hf.toLp = timeFreqOp α β hf.toLp) :
    latticeTimeFreqFun c x y f = timeFreqFun α β f := by
  have htoLp_ae : (⇑hf.toLp : ℝ → ℂ) =ᵐ[volume] f := by
    rw [hf.toLp_def]; exact hf.memLp_two.coeFn_toLp
  have hae : latticeTimeFreqFun c x y f =ᵐ[volume] timeFreqFun α β f := by
    have hqmp := (measurePreserving_sub_right (volume : Measure ℝ) β).quasiMeasurePreserving
    filter_upwards [coeFn_latticeTimeFreqSum_toLp c x y hf, Lp.ext_iff.mp heq,
      coeFn_timeFreqOp α β hf.toLp, hqmp.ae_eq_comp htoLp_ae] with t hJ hL2 hR hshift
    simp only [Function.comp_apply] at hshift
    rw [← hJ, hL2, hR, timeFreqFun_apply, hshift, timeFreqFun_apply]
  exact ((latticeTimeFreqFun_memWienerCont c x y hf).continuous.ae_eq_iff_eq volume
    (hf.timeFreqFun α β).continuous).mp hae

/-- Zak transform of a single integer-lattice shift `M_{y_k} T_{x_k} f` (`(x_k, y_k) ∈ ℤ²`). -/
theorem zakFun_timeFreqFun_int (x y : ℤ) (f : ℝ → ℂ) (t ω : ℝ) :
    zakFun (timeFreqFun (y : ℝ) (x : ℝ) f) t ω =
      Complex.exp (-2 * Real.pi * Complex.I * ((y : ℂ) * (t : ℂ) + (x : ℂ) * (ω : ℂ))) *
        zakFun f t ω := by
  rw [zakFun_timeFreqFun (y : ℝ) (x : ℝ) f t ω, sub_eq_add_neg,
    show -(x : ℝ) = ((-x : ℤ) : ℝ) by push_cast; ring, zakFun_add_int_left,
    zakFun_add_int_right, ← mul_assoc, ← Complex.exp_add]
  have hexp1 : Complex.exp ((-x * y : ℤ) * (2 * Real.pi * Complex.I)) = 1 :=
    Complex.exp_int_mul_two_pi_mul_I (-x * y)
  calc Complex.exp (-2 * Real.pi * Complex.I * ((y : ℝ) : ℂ) * (t : ℂ) +
          2 * Real.pi * (((ω + (y : ℝ)) : ℝ) : ℂ) * ((-x : ℤ) : ℂ) * Complex.I) * zakFun f t ω
      = (Complex.exp ((-x * y : ℤ) * (2 * Real.pi * Complex.I)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((y : ℂ) * (t : ℂ) + (x : ℂ) * (ω : ℂ)))) *
          zakFun f t ω := by
        rw [← Complex.exp_add]; congr 2; push_cast; ring
    _ = Complex.exp (-2 * Real.pi * Complex.I * ((y : ℂ) * (t : ℂ) + (x : ℂ) * (ω : ℂ))) *
          zakFun f t ω := by
        rw [hexp1, one_mul]

/-- Zak transform of `J f` for `f ∈ W₀(ℝ)`: `(Z(J f))(t, ω) = p(t, ω) * (Zf)(t, ω)` everywhere
on `ℝ²` (`hrt.tex:306-324`). -/
theorem zakFun_latticeTimeFreqFun {N : ℕ} (c : Fin N → ℂ) (x y : Fin N → ℤ)
    {f : ℝ → ℂ} (hf : MemWienerCont f) (t ω : ℝ) :
    zakFun (latticeTimeFreqFun c x y f) t ω = trigPoly c x y t ω * zakFun f t ω := by
  rw [zakFun_def, Gabor.zakTransform_def]
  have hsumm : ∀ k ∈ (Finset.univ : Finset (Fin N)),
      Summable (fun m : ℤ ↦
        (c k * timeFreqFun (y k : ℝ) (x k : ℝ) f (t - m)) *
          Complex.exp (2 * Real.pi * Complex.I * m * ω)) := fun k _ ↦ by
    have hs := (memWienerCont_iff.mp (hf.timeFreqFun (y k : ℝ) (x k : ℝ))).memWienerShiftSpace
      |>.summable_zakTerm t ω
    simpa only [mul_assoc] using hs.mul_left (c k)
  have hswap :
      (∑' m : ℤ, latticeTimeFreqFun c x y f (t - m) *
        Complex.exp (2 * Real.pi * Complex.I * m * ω)) =
        ∑ k : Fin N, ∑' m : ℤ,
          (c k * timeFreqFun (y k : ℝ) (x k : ℝ) f (t - m)) *
            Complex.exp (2 * Real.pi * Complex.I * m * ω) := by
    simp_rw [latticeTimeFreqFun_def, Finset.sum_mul]
    exact Summable.tsum_finsetSum hsumm
  rw [hswap, trigPoly_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [mul_assoc (c k)]
  rw [tsum_mul_left, ← Gabor.zakTransform_def, ← zakFun_def,
    zakFun_timeFreqFun_int (x k) (y k) f t ω, mul_assoc]

/-- Equation (5) (`hrt.tex:310-312`): expanded Zak-domain eigenvalue relation for
`f ∈ W₀(ℝ)`. -/
theorem zakFun_eq_line3 {N : ℕ} (c : Fin N → ℂ) (x y : Fin N → ℤ) (α β : ℝ)
    {f : ℝ → ℂ} (hf : MemWienerCont f)
    (heq : latticeTimeFreqSum c x y hf.toLp = timeFreqOp α β hf.toLp) (t ω : ℝ) :
    (∑ k : Fin N, c k *
        Complex.exp (-2 * Real.pi * Complex.I * (y k : ℂ) * (t : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (x k : ℂ) * (ω : ℂ))) * zakFun f t ω =
      Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * (t : ℂ)) *
        zakFun f (t - β) (ω + α) := by
  have hpt := congrFun (latticeTimeFreqFun_eq_timeFreqFun_of_toLp_eq c x y α β hf heq)
  have hZ := congrArg (fun g : ℝ → ℂ ↦ zakFun g t ω) (funext hpt)
  rw [zakFun_latticeTimeFreqFun c x y hf t ω, zakFun_timeFreqFun α β f t ω, trigPoly_def] at hZ
  convert hZ using 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc (c k), ← Complex.exp_add]; congr 2; ring

/-- Equation (6) (`hrt.tex:315-317`): compact Zak-domain eigenvalue relation
`p(t, ω) * (Zf)(t, ω) = e^{-2π i α t} * (Zf)(t - β, ω + α)` everywhere on `ℝ²`. -/
theorem zakFun_eq_line0 {N : ℕ} (c : Fin N → ℂ) (x y : Fin N → ℤ) (α β : ℝ)
    {f : ℝ → ℂ} (hf : MemWienerCont f)
    (heq : latticeTimeFreqSum c x y hf.toLp = timeFreqOp α β hf.toLp) (t ω : ℝ) :
    trigPoly c x y t ω * zakFun f t ω =
      Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * (t : ℂ)) *
        zakFun f (t - β) (ω + α) := by
  have hpt := congrFun (latticeTimeFreqFun_eq_timeFreqFun_of_toLp_eq c x y α β hf heq)
  have hZ := congrArg (fun g : ℝ → ℂ ↦ zakFun g t ω) (funext hpt)
  rwa [zakFun_latticeTimeFreqFun c x y hf t ω, zakFun_timeFreqFun α β f t ω] at hZ

/-- Single-step modulus relation (`hrt.tex:327-328`):
`‖Zf(z + (-β, α))‖ = ‖p(z)‖ * ‖Zf(z)‖` for every `z ∈ ℝ²`. -/
theorem norm_zakFun_add_step {N : ℕ} (c : Fin N → ℂ) (x y : Fin N → ℤ) (α β : ℝ)
    {f : ℝ → ℂ} (hf : MemWienerCont f)
    (heq : latticeTimeFreqSum c x y hf.toLp = timeFreqOp α β hf.toLp) (z : ℝ × ℝ) :
    ‖zakFun f (z + (-β, α)).1 (z + (-β, α)).2‖ =
      ‖trigPoly c x y z.1 z.2‖ * ‖zakFun f z.1 z.2‖ := by
  have h0 := congrArg norm (zakFun_eq_line0 c x y α β hf heq z.1 z.2)
  have hexp : ‖Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * (z.1 : ℂ))‖ = 1 := by
    rw [show -2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (z.1 : ℂ) =
      ((-2 * Real.pi * α * z.1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, norm_mul, hexp, one_mul] at h0
  simpa [sub_eq_add_neg] using h0.symm

/-- Iterated modulus product identity (8) (`hrt.tex:334-336`):
`‖Zf(z + n • (-β, α))‖ = ‖∏ j ∈ range n, p(z + j • (-β, α))‖ * ‖Zf(z)‖`. -/
theorem norm_zakFun_add_nsmul {N : ℕ} (c : Fin N → ℂ) (x y : Fin N → ℤ) (α β : ℝ)
    {f : ℝ → ℂ} (hf : MemWienerCont f)
    (heq : latticeTimeFreqSum c x y hf.toLp = timeFreqOp α β hf.toLp) (z : ℝ × ℝ) (n : ℕ) :
    ‖zakFun f (z + (n : ℝ) • (-β, α)).1 (z + (n : ℝ) • (-β, α)).2‖ =
      ‖∏ j ∈ Finset.range n,
          trigPoly c x y (z + (j : ℝ) • (-β, α)).1 (z + (j : ℝ) • (-β, α)).2‖ *
        ‖zakFun f z.1 z.2‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hstep_pt : z + ((n + 1 : ℕ) : ℝ) • (-β, α) =
          (z + (n : ℝ) • (-β, α)) + (-β, α) := by
        ext <;> simp [Nat.cast_add, add_mul] <;> ring
      rw [hstep_pt, norm_zakFun_add_step c x y α β hf heq, ih, Finset.prod_range_succ, norm_mul]
      ring

private lemma norm_zakFun_add_int_pair (f : ℝ → ℂ) (t ω : ℝ) (j k : ℤ) :
    ‖zakFun f (t + (j : ℝ)) (ω + (k : ℝ))‖ = ‖zakFun f t ω‖ := by
  rw [zakFun_add_int_left, zakFun_add_int_right, norm_mul,
    show 2 * (Real.pi : ℂ) * ((ω + (k : ℝ) : ℝ) : ℂ) * (j : ℂ) * Complex.I =
      ((2 * Real.pi * (ω + (k : ℝ)) * (j : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Torus-reduced modulus relation (`hrt.tex:350-351`):
`‖Zf(α_{(-β, α)}(z))‖ = ‖p(z)‖ * ‖Zf(z)‖` for every `z ∈ ℝ²`. -/
theorem norm_zakFun_unitSquareShift {N : ℕ} (c : Fin N → ℂ) (x y : Fin N → ℤ) (α β : ℝ)
    {f : ℝ → ℂ} (hf : MemWienerCont f)
    (heq : latticeTimeFreqSum c x y hf.toLp = timeFreqOp α β hf.toLp) (z : ℝ × ℝ) :
    ‖zakFun f (unitSquareShift (-β, α) z).1 (unitSquareShift (-β, α) z).2‖ =
      ‖trigPoly c x y z.1 z.2‖ * ‖zakFun f z.1 z.2‖ := by
  obtain ⟨j, k, hjk⟩ := exists_int_add_eq_unitSquareShift (-β, α) z
  have h1 := norm_zakFun_add_step c x y α β hf heq z
  have hfst : (z + (-β, α)).1 = (unitSquareShift (-β, α) z).1 + (j : ℝ) := congrArg Prod.fst hjk
  have hsnd : (z + (-β, α)).2 = (unitSquareShift (-β, α) z).2 + (k : ℝ) := congrArg Prod.snd hjk
  rw [hfst, hsnd, norm_zakFun_add_int_pair] at h1
  exact h1

/-- Forward invariance of `zero(Zf)` under `α_{(-β, α)}` (`hrt.tex:353`). -/
theorem mapsTo_unitSquareShift_zakZeroSet {N : ℕ} (c : Fin N → ℂ) (x y : Fin N → ℤ) (α β : ℝ)
    {f : ℝ → ℂ} (hf : MemWienerCont f)
    (heq : latticeTimeFreqSum c x y hf.toLp = timeFreqOp α β hf.toLp) :
    Set.MapsTo (unitSquareShift (-β, α)) (zakZeroSet f) (zakZeroSet f) := by
  intro z hz
  rw [mem_zakZeroSet_iff] at hz ⊢
  refine ⟨unitSquareShift_mem_unitSquare (-β, α) z, ?_⟩
  have hnorm := norm_zakFun_unitSquareShift c x y α β hf heq z
  rw [hz.2, norm_zero, mul_zero, norm_eq_zero] at hnorm
  exact hnorm

/-- Vanishing of `Zf` on the union of all forward iterates `⋃ n, α_{(-β, α)}^n (zero(Zf))`
(`hrt.tex:356-363`). -/
theorem zakFun_eq_zero_on_iUnion_iterate {N : ℕ} (c : Fin N → ℂ) (x y : Fin N → ℤ) (α β : ℝ)
    {f : ℝ → ℂ} (hf : MemWienerCont f)
    (heq : latticeTimeFreqSum c x y hf.toLp = timeFreqOp α β hf.toLp)
    {z : ℝ × ℝ} (hz : z ∈ ⋃ n : ℕ, (unitSquareShift (-β, α))^[n] '' zakZeroSet f) :
    zakFun f z.1 z.2 = 0 :=
  (mem_zakZeroSet_iff.mp (iUnion_iterate_image_subset_of_mapsTo
    (mapsTo_unitSquareShift_zakZeroSet c x y α β hf heq) hz)).2

end SectionTwoEquations

section MainTheorem

/-- Non-vanishing of the trigonometric polynomial `p(t, ω)` (`hrt.tex:318`) when `0 < N`, the
lattice nodes `(x_k, y_k)` are pairwise distinct, and every coefficient `c_k` is nonzero. -/
theorem trigPoly_ne_zero {N : ℕ} (hN : 0 < N) {c : Fin N → ℂ} (hc : ∀ k : Fin N, c k ≠ 0)
    {x y : Fin N → ℤ} (hinj : Function.Injective (fun k : Fin N ↦ (x k, y k))) :
    trigPoly c x y ≠ 0 := by
  intro hzero
  let g0 : Lp ℂ 2 (volume : Measure ℝ) :=
    (Gabor.memWienerShiftSpace_indicator_Ico.memLp_two).toLp
      (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)))
  have hg0_ne : g0 ≠ 0 := by
    intro h0
    have hae : (⇑g0 : ℝ → ℂ) =ᵐ[volume] 0 := by rw [h0]; exact Lp.coeFn_zero ℂ 2 volume
    have hae2 : Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)) =ᵐ[volume] 0 :=
      (Gabor.memWienerShiftSpace_indicator_Ico.memLp_two.coeFn_toLp).symm.trans hae
    have hnull : volume (Set.Ico (0 : ℝ) 1) = 0 := by
      rw [Filter.EventuallyEq, ae_iff] at hae2
      refine measure_mono_null (fun t ht ↦ ?_) hae2
      simp only [Set.mem_ofPred_eq, Set.indicator_of_mem ht, Pi.zero_apply, one_ne_zero,
        not_false_eq_true]
    rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_one] at hnull
    exact one_ne_zero hnull
  have hli := int_lattice_gaborSystem_linearIndependent
    (Λ := Set.range (fun k : Fin N ↦ ((x k : ℝ), (y k : ℝ))))
    (by rintro _ ⟨k, rfl⟩; exact ⟨x k, y k, rfl⟩) hg0_ne
  let idx : Fin N → ↥(Set.range (fun k : Fin N ↦ ((x k : ℝ), (y k : ℝ)))) :=
    fun k ↦ ⟨((x k : ℝ), (y k : ℝ)), ⟨k, rfl⟩⟩
  have hidx_inj : Function.Injective idx := fun j k hjk ↦ by
    have hpair := Prod.mk.inj (congrArg Subtype.val hjk)
    exact hinj (Prod.ext (Int.cast_injective hpair.1) (Int.cast_injective hpair.2))
  have hli_fin := hli.comp idx hidx_inj
  have hsum_zero : ∑ k : Fin N, c k • timeFreqOp (y k : ℝ) (x k : ℝ) g0 = 0 := by
    apply zakOp.injective; rw [map_zero]; apply Lp.ext
    have hae_sum :
        (⇑(zakOp (∑ k : Fin N, c k • timeFreqOp (y k : ℝ) (x k : ℝ) g0)) : ℝ × ℝ → ℂ)
          =ᵐ[Gabor.unitSquareMeasure] fun p ↦ trigPoly c x y p.1 p.2 * zakOp g0 p := by
      have hfin : ∀ s : Finset (Fin N),
          (⇑(zakOp (∑ k ∈ s, c k • timeFreqOp (y k : ℝ) (x k : ℝ) g0)) : ℝ × ℝ → ℂ)
            =ᵐ[Gabor.unitSquareMeasure] fun p ↦
              (∑ k ∈ s, c k * Complex.exp (-2 * Real.pi * Complex.I *
                ((y k : ℂ) * (p.1 : ℂ) + (x k : ℂ) * (p.2 : ℂ)))) * zakOp g0 p := by
        intro s; induction s using Finset.induction_on with
        | empty =>
            simp only [Finset.sum_empty, map_zero, zero_mul]
            exact Lp.coeFn_zero ℂ 2 Gabor.unitSquareMeasure
        | @insert k s hk ih =>
            rw [Finset.sum_insert hk, map_add, map_smul]
            have hterm :
                (⇑(zakOp (timeFreqOp (y k : ℝ) (x k : ℝ) g0)) : ℝ × ℝ → ℂ)
                  =ᵐ[Gabor.unitSquareMeasure] fun p ↦
                    Complex.exp (-2 * Real.pi * Complex.I *
                      ((y k : ℂ) * (p.1 : ℂ) + (x k : ℂ) * (p.2 : ℂ))) * zakOp g0 p := by
              rw [zakOp_def, timeFreqOp_def, show -(y k : ℝ) = ((-y k : ℤ) : ℝ) by push_cast; ring]
              filter_upwards [Gabor.coeFn_zakTransformLp_timeFreqShiftLp_int (x k) (-y k) g0]
                with p hp
              rw [hp]; congr 2; push_cast; ring
            filter_upwards [Lp.coeFn_add (c k • zakOp (timeFreqOp (y k : ℝ) (x k : ℝ) g0))
                (zakOp (∑ j ∈ s, c j • timeFreqOp (y j : ℝ) (x j : ℝ) g0)),
              Lp.coeFn_smul (c k) (zakOp (timeFreqOp (y k : ℝ) (x k : ℝ) g0)),
              hterm, ih] with p hadd hsmul ht hsum
            rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, ht, hsum,
              Finset.sum_insert hk]
            ring
      simpa [trigPoly_def] using hfin Finset.univ
    filter_upwards [hae_sum, Lp.coeFn_zero ℂ 2 Gabor.unitSquareMeasure] with p hp h0
    have hval := congrFun (congrFun hzero p.1) p.2
    rw [hp, hval]; simp only [Pi.zero_apply, zero_mul]; exact h0.symm
  have hk0 : Fin N := ⟨0, hN⟩
  have hck0 := Fintype.linearIndependent_iff.mp hli_fin c
    (by simpa [idx, gaborSystem_apply] using hsum_zero) hk0
  exact hc hk0 hck0

/-- Theorem 2, part 1 (`hrt.tex:243`):
`α_{(-β, α)} : [0, 1)² → [0, 1)²` is bijective and `zero(Zf)` is `α_{(-β, α)}`-invariant. -/
theorem thm_amalgampertub_part1 {N : ℕ} (c : Fin N → ℂ) (x y : Fin N → ℤ) (α β : ℝ)
    {f : ℝ → ℂ} (hf : MemWienerOrSchwartz f)
    (heq : latticeTimeFreqSum c x y hf.memWienerCont.toLp =
      timeFreqOp α β hf.memWienerCont.toLp) :
    Set.BijOn (unitSquareShift (-β, α)) unitSquare unitSquare ∧
      Set.MapsTo (unitSquareShift (-β, α)) (zakZeroSet f) (zakZeroSet f) :=
  ⟨bijOn_unitSquareShift (-β, α),
    mapsTo_unitSquareShift_zakZeroSet c x y α β hf.memWienerCont heq⟩

/-- Theorem 2, part 2 (`hrt.tex:245`):
if `dim_ℚ(ℚ + ℚ α + ℚ β) = 2`, then `zero(Zf)` cannot be finite. -/
theorem thm_amalgampertub_part2 {N : ℕ} (c : Fin N → ℂ) (x y : Fin N → ℤ) (α β : ℝ)
    {f : ℝ → ℂ} (hf : MemWienerOrSchwartz f)
    (heq : latticeTimeFreqSum c x y hf.memWienerCont.toLp =
      timeFreqOp α β hf.memWienerCont.toLp)
    (hdim : Module.finrank ℚ (ratSpanOnePair α β) = 2) :
    ¬ (zakZeroSet f).Finite :=
  not_finite_of_mapsTo_unitSquareShift_of_finrank_eq_two hdim
    (zakZeroSet_subset_unitSquare f)
    (zakZeroSet_nonempty_of_memWienerOrSchwartz hf)
    (mapsTo_unitSquareShift_zakZeroSet c x y α β hf.memWienerCont heq)

/-- Theorem 2, part 3 (`hrt.tex:247`):
if `dim_ℚ(ℚ + ℚ α + ℚ β) = 3`, then `f` must be the zero function. -/
theorem thm_amalgampertub_part3 {N : ℕ} (c : Fin N → ℂ) (x y : Fin N → ℤ) (α β : ℝ)
    {f : ℝ → ℂ} (hf : MemWienerOrSchwartz f)
    (heq : latticeTimeFreqSum c x y hf.memWienerCont.toLp =
      timeFreqOp α β hf.memWienerCont.toLp)
    (hdim : Module.finrank ℚ (ratSpanOnePair α β) = 3) :
    ∀ t : ℝ, f t = 0 := by
  have hcl : closure (zakZeroSet f) = unitCube :=
    closure_eq_unitCube_of_mapsTo_unitSquareShift_of_finrank_eq_three hdim
      (zakZeroSet_subset_unitSquare f)
      (zakZeroSet_nonempty_of_memWienerOrSchwartz hf)
      (mapsTo_unitSquareShift_zakZeroSet c x y α β hf.memWienerCont heq)
  have hcont := continuous_zakFun_of_memWienerOrSchwartz hf
  have hvanish_cube : ∀ z ∈ unitCube, zakFun f z.1 z.2 = 0 := by
    rw [← hcl]
    exact closure_minimal (fun _ hz ↦ (mem_zakZeroSet_iff.mp hz).2)
      (isClosed_eq hcont continuous_const)
  have hzakOp_zero : zakOp hf.memWienerCont.toLp = 0 := by
    apply Lp.ext
    have hae : (⇑(zakOp hf.memWienerCont.toLp) : ℝ × ℝ → ℂ) =ᵐ[Gabor.unitSquareMeasure]
        fun p ↦ zakFun f p.1 p.2 := by
      rw [hf.memWienerCont.toLp_def, zakOp_def]; simp_rw [zakFun_def]
      exact Gabor.coeFn_zakTransformLp_toLp
        (memWienerCont_iff.mp hf.memWienerCont).memWienerShiftSpace
    have hmem_cube : ∀ᵐ p : ℝ × ℝ ∂Gabor.unitSquareMeasure, p ∈ unitCube := by
      rw [Gabor.unitSquareMeasure_def, unitCube_def, ae_iff]
      have hsub : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ ⊆
          ((Set.Ico (0 : ℝ) 1)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Set.Ico (0 : ℝ) 1)ᶜ) := by
        intro p hp
        by_cases h1 : p.1 ∈ Set.Ico (0 : ℝ) 1
        · right
          refine ⟨trivial, fun h2 ↦ hp ⟨Set.Ico_subset_Icc_self h1, Set.Ico_subset_Icc_self h2⟩⟩
        · left; exact ⟨h1, trivial⟩
      refine measure_mono_null hsub (measure_union_null ?_ ?_)
      · rw [Measure.prod_apply_symm (by measurability)]; simp
      · rw [Measure.prod_apply (by measurability)]; simp
    filter_upwards [hae, hmem_cube, Lp.coeFn_zero ℂ 2 Gabor.unitSquareMeasure] with p hp hpc h0
    rw [hp, hvanish_cube p hpc, h0]; simp
  have htoLp_zero : hf.memWienerCont.toLp = 0 :=
    zakOp.injective (hzakOp_zero.trans (map_zero zakOp).symm)
  intro t
  exact congrFun (hf.memWienerCont.toLp_eq_zero_iff.mp htoLp_zero) t

/-- **Theorem 2** (`hrt.tex:234-249`):
given `0 < N`, pairwise distinct integer-lattice nodes `(x_k, y_k) ∈ ℤ²`, a non-integer node
`(α, β) ∈ ℝ² \ ℤ²`, a window `f ∈ W₀(ℝ) ∪ 𝒮(ℝ)`, and nonzero coefficients `c_1, ..., c_N`
satisfying `∑_{k=1}^N c_k M_{y_k} T_{x_k} f = M_α T_β f`, the trigonometric polynomial
`p(t, ω)` is nonzero and all three conclusions (1), (2), and (3) hold. -/
theorem thm_amalgampertub {N : ℕ} (hN : 0 < N) {x y : Fin N → ℤ}
    (hinj : Function.Injective (fun k : Fin N ↦ (x k, y k)))
    {α β : ℝ} (_hnotInt : ¬ ∃ m n : ℤ, α = (m : ℝ) ∧ β = (n : ℝ))
    {f : ℝ → ℂ} (hf : MemWienerOrSchwartz f)
    {c : Fin N → ℂ} (hc : ∀ k : Fin N, c k ≠ 0)
    (heq : latticeTimeFreqSum c x y hf.memWienerCont.toLp =
      timeFreqOp α β hf.memWienerCont.toLp) :
    trigPoly c x y ≠ 0 ∧
      (Set.BijOn (unitSquareShift (-β, α)) unitSquare unitSquare ∧
        Set.MapsTo (unitSquareShift (-β, α)) (zakZeroSet f) (zakZeroSet f)) ∧
      (Module.finrank ℚ (ratSpanOnePair α β) = 2 → ¬ (zakZeroSet f).Finite) ∧
      (Module.finrank ℚ (ratSpanOnePair α β) = 3 → ∀ t : ℝ, f t = 0) :=
  ⟨trigPoly_ne_zero hN hc hinj,
    thm_amalgampertub_part1 c x y α β hf heq,
    thm_amalgampertub_part2 c x y α β hf heq,
    thm_amalgampertub_part3 c x y α β hf heq⟩

end MainTheorem

section HeilSubconjectureAndWitnesses

/-- **Heil's HRT Subconjecture for arbitrary finite integer-lattice extensions** (`hrt.tex:251`,
`\cite[Subconjecture 9.2]{Heil2006}`): for any finite subset `Λ₀ ⊆ ℤ²`, any `(α, β) ∈ ℝ²` with
`dim_ℚ(ℚ + ℚ α + ℚ β) = 3`, and any nonzero window `f ∈ W₀(ℝ) ∪ 𝒮(ℝ)`, the Gabor system
`𝒢(f, Λ₀ ∪ {(α, β)})` is `ℂ`-linearly independent in `L²(ℝ, ℂ)`. -/
theorem linearIndependent_gaborSystem_insert_int_lattice {Λ₀ : Set (ℝ × ℝ)} (hΛ₀_fin : Λ₀.Finite)
    (hΛ₀ : ∀ p ∈ Λ₀, ∃ k m : ℤ, p = ((k : ℝ), (m : ℝ)))
    {α β : ℝ} (hdim : Module.finrank ℚ (ratSpanOnePair α β) = 3)
    {f : ℝ → ℂ} (hf : MemWienerOrSchwartz f) (hf_ne : f ≠ 0) :
    LinearIndependent ℂ (gaborSystem hf.memWienerCont.toLp (insert (α, β) Λ₀)) := by
  classical
  have hf_toLp_ne : hf.memWienerCont.toLp ≠ 0 :=
    fun h0 ↦ hf_ne (hf.memWienerCont.toLp_eq_zero_iff.mp h0)
  have hli₀ : LinearIndependent ℂ (gaborSystem hf.memWienerCont.toLp Λ₀) :=
    int_lattice_gaborSystem_linearIndependent hΛ₀ hf_toLp_ne
  by_cases hmem : (α, β) ∈ Λ₀
  · rw [Set.insert_eq_of_mem hmem]; exact hli₀
  · let F₀ : Finset (ℝ × ℝ) := hΛ₀_fin.toFinset
    have hF₀_coe : (F₀ : Set (ℝ × ℝ)) = Λ₀ := hΛ₀_fin.coe_toFinset
    have hins_coe : ((insert (α, β) F₀ : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) = insert (α, β) Λ₀ := by
      rw [Finset.coe_insert, hF₀_coe]
    have hfin_ins : Finite ↥(insert (α, β) Λ₀) := (hΛ₀_fin.insert (α, β)).to_subtype
    have hfin_Λ₀ : Finite ↥Λ₀ := hΛ₀_fin.to_subtype
    rw [linearIndependent_iff]; intro l hl
    have h_all :
        ∑ p : ↥(insert (α, β) F₀),
          l ⟨p.1, hins_coe ▸ p.2⟩ •
            gaborSystem hf.memWienerCont.toLp (insert (α, β) Λ₀) ⟨p.1, hins_coe ▸ p.2⟩ = 0 := by
      have h1 :
          ∑ p ∈ (Finset.univ : Finset ↥(insert (α, β) F₀)),
            l ⟨p.1, hins_coe ▸ p.2⟩ •
              gaborSystem hf.memWienerCont.toLp (insert (α, β) Λ₀) ⟨p.1, hins_coe ▸ p.2⟩ =
            (Finsupp.linearCombination ℂ (gaborSystem hf.memWienerCont.toLp (insert (α, β) Λ₀)))
              l := by
        let suppF : Finset ↥(insert (α, β) F₀) :=
          Finset.univ.filter fun p ↦ ⟨p.1, hins_coe ▸ p.2⟩ ∈ l.support
        rw [Finsupp.linearCombination_apply, Finsupp.sum,
          ← Finset.sum_subset (Finset.filter_subset _ Finset.univ) (fun p _ hp ↦ by
            have hnot : ⟨p.1, hins_coe ▸ p.2⟩ ∉ l.support :=
              fun hmem_s ↦ hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_s⟩)
            simp [Finsupp.notMem_support_iff.mp hnot])]
        refine Finset.sum_nbij
          (fun p : ↥(insert (α, β) F₀) ↦ (⟨p.1, hins_coe ▸ p.2⟩ : ↥(insert (α, β) Λ₀)))
          (fun p hp ↦ (Finset.mem_filter.mp hp).2)
          (fun p₁ _ p₂ _ hp ↦ Subtype.ext (congrArg (Subtype.val : ↥(insert (α, β) Λ₀) → _) hp))
          (fun q hq ↦ ⟨⟨q.1, Finset.mem_coe.mp (hins_coe.symm ▸ q.2)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hq⟩, Subtype.ext rfl⟩)
          (fun _ _ ↦ rfl)
      exact h1.trans hl
    let eIns : Option ↥F₀ ≃ ↥(insert (α, β) F₀) :=
      { toFun := fun o ↦ match o with
          | none => ⟨(α, β), Finset.mem_insert_self _ _⟩
          | some q => ⟨q.1, Finset.mem_insert_of_mem q.2⟩
        invFun := fun p ↦ if hp : p.1 = (α, β) then none else
          some ⟨p.1, (Finset.mem_insert.mp p.2).resolve_left hp⟩
        left_inv := fun o ↦ by
          cases o with
          | none => simp
          | some q =>
              have hne : q.1 ≠ (α, β) := fun hq ↦ hmem (hq ▸ hΛ₀_fin.mem_toFinset.mp q.2)
              simp [hne]
        right_inv := fun p ↦ by
          by_cases hp : p.1 = (α, β)
          · simp only [hp, ↓reduceDIte]; exact Subtype.ext hp.symm
          · simp [hp] }
    rw [← Equiv.sum_comp eIns] at h_all
    have hcoeff_top : l ⟨(α, β), Set.mem_insert _ _⟩ = 0 := by
      by_contra hc_top
      let s₀ : Finset (ℝ × ℝ) := F₀.filter fun q : ℝ × ℝ ↦
        ∀ hq : q ∈ Λ₀, l ⟨q, Set.mem_insert_of_mem _ hq⟩ ≠ 0
      let N : ℕ := s₀.card
      let e : Fin N ≃ ↥s₀ := (Fintype.equivFinOfCardEq (Fintype.card_coe s₀)).symm
      choose xZ yZ hxyZ using fun q : ↥Λ₀ ↦ hΛ₀ q.1 q.2
      have hs₀_mem : ∀ q ∈ s₀, q ∈ Λ₀ := fun q hq ↦
        hΛ₀_fin.mem_toFinset.mp (Finset.mem_filter.mp hq).1
      let x : Fin N → ℤ := fun k ↦ xZ ⟨(e k).1, hs₀_mem _ (e k).2⟩
      let y : Fin N → ℤ := fun k ↦ yZ ⟨(e k).1, hs₀_mem _ (e k).2⟩
      let c : Fin N → ℂ := fun k ↦
        -(l ⟨(e k).1, Set.mem_insert_of_mem _ (hs₀_mem _ (e k).2)⟩ /
          l ⟨(α, β), Set.mem_insert _ _⟩)
      have hdecomp : l ⟨(α, β), Set.mem_insert _ _⟩ • timeFreqOp β α hf.memWienerCont.toLp +
          ∑ q : ↥F₀, l ⟨q.1, Set.mem_insert_of_mem _ (hΛ₀_fin.mem_toFinset.mp q.2)⟩ •
            timeFreqOp q.1.2 q.1.1 hf.memWienerCont.toLp = 0 := by
        simpa [Fintype.sum_option, eIns, gaborSystem_apply] using h_all
      have hsub_sum :
          (∑ q : ↥F₀, l ⟨q.1, Set.mem_insert_of_mem _ (hΛ₀_fin.mem_toFinset.mp q.2)⟩ •
            timeFreqOp q.1.2 q.1.1 hf.memWienerCont.toLp) =
            ∑ q ∈ s₀, (fun r : ℝ × ℝ ↦
              if hr : r ∈ Λ₀ then
                l ⟨r, Set.mem_insert_of_mem _ hr⟩ • timeFreqOp r.2 r.1 hf.memWienerCont.toLp
              else 0) q := by
        have hF₀_eq :
            (∑ q : ↥F₀, l ⟨q.1, Set.mem_insert_of_mem _ (hΛ₀_fin.mem_toFinset.mp q.2)⟩ •
              timeFreqOp q.1.2 q.1.1 hf.memWienerCont.toLp) =
              ∑ r ∈ F₀, (fun r : ℝ × ℝ ↦
                if hr : r ∈ Λ₀ then
                  l ⟨r, Set.mem_insert_of_mem _ hr⟩ • timeFreqOp r.2 r.1 hf.memWienerCont.toLp
                else 0) r := by
          rw [← Finset.sum_coe_sort F₀]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp [hΛ₀_fin.mem_toFinset.mp q.2]
        rw [hF₀_eq]
        have hs₀_sub : s₀ ⊆ F₀ := Finset.filter_subset _ _
        rw [← Finset.sum_subset hs₀_sub]
        intro q hqF hq_not
        have hqΛ : q ∈ Λ₀ := hΛ₀_fin.mem_toFinset.mp hqF
        have hq0 : l ⟨q, Set.mem_insert_of_mem _ hqΛ⟩ = 0 := by
          by_contra hne
          exact hq_not (Finset.mem_filter.mpr ⟨hqF, fun _ ↦ hne⟩)
        simp [hqΛ, hq0]
      rw [hsub_sum] at hdecomp
      have hJ_eq : latticeTimeFreqSum c x y hf.memWienerCont.toLp =
          timeFreqOp β α hf.memWienerCont.toLp := by
        have hstep1 :
            timeFreqOp β α hf.memWienerCont.toLp =
              -(l ⟨(α, β), Set.mem_insert _ _⟩)⁻¹ •
                (∑ q ∈ s₀, (fun r : ℝ × ℝ ↦
                  if hr : r ∈ Λ₀ then
                    l ⟨r, Set.mem_insert_of_mem _ hr⟩ • timeFreqOp r.2 r.1 hf.memWienerCont.toLp
                  else 0) q) := by
          have h1 := eq_neg_of_add_eq_zero_left hdecomp
          calc timeFreqOp β α hf.memWienerCont.toLp
              = ((l ⟨(α, β), Set.mem_insert _ _⟩)⁻¹ *
                  l ⟨(α, β), Set.mem_insert _ _⟩) • timeFreqOp β α hf.memWienerCont.toLp := by
                rw [inv_mul_cancel₀ hc_top, one_smul]
            _ = (l ⟨(α, β), Set.mem_insert _ _⟩)⁻¹ •
                  (l ⟨(α, β), Set.mem_insert _ _⟩ • timeFreqOp β α hf.memWienerCont.toLp) :=
                mul_smul _ _ _
            _ = _ := by rw [h1, smul_neg, neg_smul]
        rw [hstep1, latticeTimeFreqSum_def, Finset.smul_sum, ← Finset.sum_coe_sort s₀,
          ← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hqΛ := hs₀_mem (e k).1 (e k).2
        have hq_eq := hxyZ ⟨(e k).1, hqΛ⟩
        have hx_eq : ((x k : ℤ) : ℝ) = (e k).1.1 := (Prod.mk.inj hq_eq).1.symm
        have hy_eq : ((y k : ℤ) : ℝ) = (e k).1.2 := (Prod.mk.inj hq_eq).2.symm
        simp only [hqΛ, ↓reduceDIte, smul_smul, hx_eq, hy_eq]
        congr 1; dsimp only [c]; ring
      have hf_zero := thm_amalgampertub_part3 c x y β α hf hJ_eq
        (by
          have hspan : ratSpanOnePair β α = ratSpanOnePair α β := by
            rw [ratSpanOnePair_def, ratSpanOnePair_def]
            congr 1; ext r; simp [or_comm]
          rwa [hspan])
      exact hf_ne (funext hf_zero)
    have hrest : ∀ q : ↥Λ₀, l ⟨q.1, Set.mem_insert_of_mem _ q.2⟩ = 0 := by
      have hF₀_sum :
          ∑ q : ↥F₀, l ⟨q.1, Set.mem_insert_of_mem _ (hΛ₀_fin.mem_toFinset.mp q.2)⟩ •
            gaborSystem hf.memWienerCont.toLp Λ₀
              ⟨q.1, hΛ₀_fin.mem_toFinset.mp q.2⟩ = 0 := by
        simpa [Fintype.sum_option, eIns, hcoeff_top, gaborSystem_apply] using h_all
      let l₀ : ↥Λ₀ →₀ ℂ :=
        Finsupp.equivFunOnFinite.symm (fun q : ↥Λ₀ ↦ l ⟨q.1, Set.mem_insert_of_mem _ q.2⟩)
      have hl₀_comb :
          Finsupp.linearCombination ℂ (gaborSystem hf.memWienerCont.toLp Λ₀) l₀ = 0 := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum, ← hF₀_sum,
          ← Finset.sum_subset
            (Finset.filter_subset
              (fun q : ↥F₀ ↦ ⟨q.1, hΛ₀_fin.mem_toFinset.mp q.2⟩ ∈ l₀.support) Finset.univ)
            (fun (q : ↥F₀) _ hq ↦ by
              have hnot : ⟨q.1, hΛ₀_fin.mem_toFinset.mp q.2⟩ ∉ l₀.support :=
                fun hmem_s ↦ hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_s⟩)
              have hq0 : l₀ ⟨q.1, hΛ₀_fin.mem_toFinset.mp q.2⟩ = 0 :=
                Finsupp.notMem_support_iff.mp hnot
              have hl0 : l ⟨q.1, Set.mem_insert_of_mem _ (hΛ₀_fin.mem_toFinset.mp q.2)⟩ = 0 := by
                simpa [l₀] using hq0
              simp [hl0])]
        refine Finset.sum_nbij (fun q : ↥Λ₀ ↦ (⟨q.1, hΛ₀_fin.mem_toFinset.mpr q.2⟩ : ↥F₀))
          (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hq⟩)
          (fun q₁ _ q₂ _ hq ↦ Subtype.ext (congrArg (Subtype.val : ↥F₀ → _) hq))
          (fun q hq ↦ ⟨⟨q.1, hΛ₀_fin.mem_toFinset.mp q.2⟩, (Finset.mem_filter.mp hq).2,
            Subtype.ext rfl⟩)
          (fun q _ ↦ ?_)
        simp [l₀]
      have hl₀_zero : l₀ = 0 := linearIndependent_iff.mp hli₀ l₀ hl₀_comb
      intro q
      have hq0 := congrArg (fun f : ↥Λ₀ →₀ ℂ ↦ f q) hl₀_zero
      simpa [l₀] using hq0
    ext p
    rcases Set.mem_insert_iff.mp p.2 with hp | hp
    · have hp_eq : p = ⟨(α, β), Set.mem_insert _ _⟩ := Subtype.ext hp
      rw [hp_eq, hcoeff_top, Finsupp.zero_apply]
    · exact hrest ⟨p.1, hp⟩

/-- **Heil's HRT Subconjecture** (`hrt.tex:251`, `\cite[Subconjecture 9.2]{Heil2006}`) for the
four-point configuration `Λ = {(0, 0), (1, 0), (0, 1), (α, β)}` when
`dim_ℚ(ℚ + ℚ α + ℚ β) = 3` and `0 ≠ f ∈ W₀(ℝ) ∪ 𝒮(ℝ)`. -/
theorem heil_subconjecture_four_point_triangle {α β : ℝ}
    (hdim : Module.finrank ℚ (ratSpanOnePair α β) = 3)
    {f : ℝ → ℂ} (hf : MemWienerOrSchwartz f) (hf_ne : f ≠ 0) :
    LinearIndependent ℂ (gaborSystem hf.memWienerCont.toLp
      ({(α, β), (0, 0), (1, 0), (0, 1)} : Set (ℝ × ℝ))) := by
  let Λ₀ : Set (ℝ × ℝ) := {(0, 0), (1, 0), (0, 1)}
  have hΛ₀_fin : Λ₀.Finite := by simp [Λ₀]
  have hΛ₀ : ∀ p ∈ Λ₀, ∃ k m : ℤ, p = ((k : ℝ), (m : ℝ)) := by
    intro p hp; simp only [Λ₀, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, 0, by simp⟩
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  exact linearIndependent_gaborSystem_insert_int_lattice hΛ₀_fin hΛ₀ hdim hf hf_ne

/-- **Heil's HRT Subconjecture** (`hrt.tex:251`) for the four-point `(1, 3)` configuration
`Λ = {(0, 0), (1, 0), (2, 0), (α, β)}` when `dim_ℚ(ℚ + ℚ α + ℚ β) = 3` and
`0 ≠ f ∈ W₀(ℝ) ∪ 𝒮(ℝ)`. -/
theorem heil_subconjecture_one_three {α β : ℝ}
    (hdim : Module.finrank ℚ (ratSpanOnePair α β) = 3)
    {f : ℝ → ℂ} (hf : MemWienerOrSchwartz f) (hf_ne : f ≠ 0) :
    LinearIndependent ℂ (gaborSystem hf.memWienerCont.toLp
      ({(α, β), (0, 0), (1, 0), (2, 0)} : Set (ℝ × ℝ))) := by
  let Λ₀ : Set (ℝ × ℝ) := {(0, 0), (1, 0), (2, 0)}
  have hΛ₀_fin : Λ₀.Finite := by simp [Λ₀]
  have hΛ₀ : ∀ p ∈ Λ₀, ∃ k m : ℤ, p = ((k : ℝ), (m : ℝ)) := by
    intro p hp; simp only [Λ₀, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, 0, by simp⟩
    · exact ⟨1, 0, by simp⟩
    · exact ⟨2, 0, by simp⟩
  exact linearIndependent_gaborSystem_insert_int_lattice hΛ₀_fin hΛ₀ hdim hf hf_ne

/-- Non-degenerate intended-domain witness: the exponential window `f(t) = exp (-|t|) ∈ W₀(ℝ)` is
nonzero and its 4-point Gabor system over `{(√2, √3), (0, 0), (1, 0), (0, 1)}` is `ℂ`-linearly
independent in `L²(ℝ, ℂ)`. -/
theorem exp_neg_abs_four_point_linearIndependent :
    ∃ (f : ℝ → ℂ) (hf : MemWienerOrSchwartz f),
      f ≠ 0 ∧ LinearIndependent ℂ (gaborSystem hf.memWienerCont.toLp
        ({(√2, √3), (0, 0), (1, 0), (0, 1)} : Set (ℝ × ℝ))) := by
  let f : ℝ → ℂ := fun t ↦ (Real.exp (-|t|) : ℂ)
  have hcont : Continuous f :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_abs.neg)
  have hfW : MemWienerCont f :=
    memWienerCont_iff.mpr (Gabor.memWienerAmalgamCont_iff.mpr
      ⟨hcont, Gabor.memWienerAmalgam_of_memWienerShiftSpace
        (Gabor.memWienerShiftSpace_of_exp_decay
          hcont.aestronglyMeasurable zero_lt_one zero_le_one fun t ↦ by
            dsimp only [f]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; ring_nf
            exact le_rfl)⟩)
  have hf : MemWienerOrSchwartz f := memWienerOrSchwartz_iff.mpr (Or.inl hfW)
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 0; simp [f] at h
  exact ⟨f, hf, hf_ne, heil_subconjecture_four_point_triangle
    finrank_ratSpanOnePair_sqrt_two_sqrt_three hf hf_ne⟩

end HeilSubconjectureAndWitnesses

end Papers.arxiv_2110_04053

end
