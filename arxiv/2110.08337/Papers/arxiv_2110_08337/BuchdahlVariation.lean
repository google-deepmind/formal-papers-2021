module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro F. da Silva Júnior, "On the
   Integrability of Pfaffian Forms on ${\mathbb R}^{n}$", arXiv:2110.08337 (v3),
   https://arxiv.org/abs/2110.08337. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2110_08337.PfaffCurves

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.ODE.SmoothParameter

/-!
# Buchdahl's Variational ODE and Local Horizontal Ball Reachability

This module formalizes Buchdahl's variational integrating-factor derivation along horizontal curves
of a smooth Pfaffian `1`-form `ω` on an open subset `U ⊆ ℝⁿ` and establishes local horizontal ball
reachability around any point `x₀ ∈ U` where `F_k(x₀) ≠ 0` and Clairaut's quantity
`ℜ_{i₀ j₀ k}(x₀) ≠ 0`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2110.08337».buchdahl_first_variation_at` /
  `buchdahl_first_variation_of_linear_perturbation`: linear first-variation equation obtained by
  differentiating the horizontal Pfaff condition with respect to the variation parameter `ν` at `0`.
* `Papers.«arxiv-2110.08337».buchdahlIntegratingFactor`: Buchdahl's Leibniz integrating factor
  `η(t) = exp(∫₀ᵗ F_k(f(s))⁻¹ ∑_{i ≠ k} (∂_k F_i(f(s)) - ∂_i F_k(f(s))) f'_i(s) ds)`.
* `Papers.«arxiv-2110.08337».deriv_buchdahlIntegratingFactor`: differential equation
  `η'(t) F_k(f(t)) = η(t) ∑_{i ≠ k} (∂_k F_i(f(t)) - ∂_i F_k(f(t))) f'_i(t)` satisfied by `η`.
* `Papers.«arxiv-2110.08337».buchdahl_variation_formula`: Buchdahl's explicit integral formula for
  the `k`-th variational displacement `g_k(t')` in terms of `ℜ_{ijk}`.
* `Papers.«arxiv-2110.08337».exists_ball_pfaffReachable_of_clairautTerm_ne_zero`: when
  `pfaffianComponent ω k x₀ ≠ 0` and `clairautTerm ω i₀ j₀ k x₀ ≠ 0` at `x₀ ∈ U`, every point in an
  open ball around `x₀` is horizontally reachable from `x₀` inside `U`.

## Source correspondence

* `arXiv:2110.08337v3`, proof of Theorem 4 (`main.tex:382-421`,
  Equations (31)–(35)): `buchdahl_first_variation_at`,
  `buchdahl_first_variation_of_linear_perturbation`.
* `arXiv:2110.08337v3`, proof of Theorem 4 (`main.tex:433-451`, Equation (39)):
  `buchdahlIntegratingFactor`, `deriv_buchdahlIntegratingFactor`.
* `arXiv:2110.08337v3`, proof of Theorem 4 (`main.tex:455-497`, Equation (45)):
  `buchdahl_variation_formula`.
* `arXiv:2110.08337v3`, proof of Theorem 4 (`main.tex:499-507`, Equation (46)):
  `exists_ball_pfaffReachable_of_clairautTerm_ne_zero`.
-/

public section

namespace Papers.arxiv_2110_08337

open Filter MeasureTheory Set
open scoped Topology

/-! ### Part A: Buchdahl's variational ODE and Leibniz integrating-factor formula -/

private theorem hasDerivAt_comp_euclidean {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ → EuclideanSpace ℝ (Fin n)}
    {w : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    (hF : DifferentiableAt ℝ F (c t₀)) (hc : HasDerivAt c w t₀) :
    HasDerivAt (fun s ↦ F (c s)) (∑ j : Fin n, partialDeriv F j (c t₀) * w j) t₀ := by
  have hcomp : HasDerivAt (fun s ↦ F (c s)) (fderiv ℝ F (c t₀) w) t₀ :=
    hF.hasFDerivAt.comp_hasDerivAt t₀ hc
  have hw : w = ∑ j : Fin n, (w j) • EuclideanSpace.single j (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  have hval : fderiv ℝ F (c t₀) w = ∑ j : Fin n, partialDeriv F j (c t₀) * w j := by
    conv_lhs => rw [hw, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm, partialDeriv_apply]
  rwa [hval] at hcomp

private theorem continuousOn_partialDeriv {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) (j : Fin n) :
    ContinuousOn (partialDeriv F j) U := by
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) (fderivWithin ℝ F U) U :=
    hF.fderivWithin hU.uniqueDiffOn (by simp)
  have hclm : Continuous fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
      L (EuclideanSpace.single j 1) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous
  refine (hclm.comp_continuousOn hf.continuousOn).congr fun x hx ↦ ?_
  simp [partialDeriv_apply, fderivWithin_eq_fderiv (hU.uniqueDiffWithinAt hx)
    ((hF.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]

private theorem continuousOn_clairautTerm {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hω : IsPfaffianFormOn ω U) (i j k : Fin n) :
    ContinuousOn (clairautTerm ω i j k) U := by
  rcases isPfaffianFormOn_iff_components.mp hω with ⟨hU, hc⟩
  have hd : ∀ m l : Fin n, ContinuousOn (partialDeriv (pfaffianComponent ω m) l) U :=
    fun m l ↦ continuousOn_partialDeriv hU (hc m) l
  rw [clairautTerm_def]
  exact ContinuousOn.add (ContinuousOn.add
    ((hc i).continuousOn.mul ((hd k j).sub (hd j k)))
    ((hc j).continuousOn.mul ((hd i k).sub (hd k i))))
    ((hc k).continuousOn.mul ((hd j i).sub (hd i j)))

/-- Differentiating the horizontal condition `ω(c(ν))(v(ν)) = 0` of a one-parameter family of
positions `c(ν)` and velocities `v(ν)` at `ν = 0` yields Buchdahl's linear first-variation
identity `∑ i, F_i(f(t)) g'_i(t) + ∑ i, ∑ j, ∂_j F_i(f(t)) f'_i(t) g_j(t) = 0`. -/
theorem buchdahl_first_variation_at {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {f g : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    {c v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hω : IsPfaffianFormOn ω U) (hfU : f t ∈ U)
    (hc0 : c 0 = f t) (hcd : HasDerivAt c (g t) 0)
    (hv0 : v 0 = deriv f t) (hvd : HasDerivAt v (deriv g t) 0)
    (hhoriz : ∀ᶠ ν in 𝓝 (0 : ℝ), ω (c ν) (fun _ ↦ v ν) = 0) :
    ∑ i : Fin n, pfaffianComponent ω i (f t) * deriv g t i +
      ∑ i : Fin n, ∑ j : Fin n,
        partialDeriv (pfaffianComponent ω i) j (f t) * deriv f t i * g t j = 0 := by
  rcases isPfaffianFormOn_iff_components.mp hω with ⟨hU, hcomp⟩
  have hsum : HasDerivAt (fun ν ↦ ∑ i : Fin n, pfaffianComponent ω i (c ν) * v ν i)
      (∑ i : Fin n, ((∑ j : Fin n, partialDeriv (pfaffianComponent ω i) j (f t) * g t j) *
        deriv f t i + pfaffianComponent ω i (f t) * deriv g t i)) 0 := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hFi : DifferentiableAt ℝ (pfaffianComponent ω i) (c 0) := by
      rw [hc0]; exact ((hcomp i).contDiffAt (hU.mem_nhds hfU)).differentiableAt (by simp)
    have hd1 : HasDerivAt (fun ν ↦ pfaffianComponent ω i (c ν))
        (∑ j : Fin n, partialDeriv (pfaffianComponent ω i) j (f t) * g t j) 0 := by
      simpa [hc0] using hasDerivAt_comp_euclidean hFi hcd
    have hd2 : HasDerivAt (fun ν ↦ v ν i) (deriv g t i) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hvd
    simpa [hc0, hv0] using hd1.fun_mul hd2
  have hzero : HasDerivAt (fun ν ↦ ∑ i : Fin n, pfaffianComponent ω i (c ν) * v ν i) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hhoriz] with ν hν
    rw [oneForm_apply_eq_sum_pfaffianComponent] at hν
    exact hν
  rw [← hsum.unique hzero, Finset.sum_add_distrib, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- First-variation identity for a linear curve perturbation `f(t) + ν • g(t)` solving the Pfaff
equation `ω(f(t) + ν • g(t))(f'(t) + ν • g'(t)) = 0` for `ν` near `0`. -/
theorem buchdahl_first_variation_of_linear_perturbation {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {f g : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hω : IsPfaffianFormOn ω U) (hfU : f t ∈ U)
    (hhoriz : ∀ᶠ ν in 𝓝 (0 : ℝ),
      ω (f t + ν • g t) (fun _ ↦ deriv f t + ν • deriv g t) = 0) :
    ∑ i : Fin n, pfaffianComponent ω i (f t) * deriv g t i +
      ∑ i : Fin n, ∑ j : Fin n,
        partialDeriv (pfaffianComponent ω i) j (f t) * deriv f t i * g t j = 0 := by
  have hc : HasDerivAt (fun ν : ℝ ↦ f t + ν • g t) (g t) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (g t)).const_add (f t)
  have hv : HasDerivAt (fun ν : ℝ ↦ deriv f t + ν • deriv g t) (deriv g t) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (deriv g t)).const_add (deriv f t)
  exact buchdahl_first_variation_at hω hfU (by simp) hc (by simp) hv hhoriz

/-- Buchdahl's Leibniz integrating factor
`η(t) = exp(∫₀ᵗ F_k(f(s))⁻¹ ∑_{i ≠ k} (∂_k F_i(f(s)) - ∂_i F_k(f(s))) f'_i(s) ds)`
along a curve `f : ℝ → ℝⁿ` with distinguished coordinate `k : Fin n`. -/
noncomputable def buchdahlIntegratingFactor {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (k : Fin n) (f : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  Real.exp (∫ s in (0 : ℝ)..t,
    (pfaffianComponent ω k (f s))⁻¹ *
      ∑ i ∈ Finset.univ.erase k,
        (partialDeriv (pfaffianComponent ω i) k (f s) -
          partialDeriv (pfaffianComponent ω k) i (f s)) * deriv f s i)

theorem buchdahlIntegratingFactor_def {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (k : Fin n) (f : ℝ → EuclideanSpace ℝ (Fin n)) :
    buchdahlIntegratingFactor ω k f = fun t ↦
      Real.exp (∫ s in (0 : ℝ)..t,
        (pfaffianComponent ω k (f s))⁻¹ *
          ∑ i ∈ Finset.univ.erase k,
            (partialDeriv (pfaffianComponent ω i) k (f s) -
              partialDeriv (pfaffianComponent ω k) i (f s)) * deriv f s i) := by
  rfl

/-- Pointwise unfolding of `buchdahlIntegratingFactor ω k f t`. -/
theorem buchdahlIntegratingFactor_apply {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (k : Fin n) (f : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    buchdahlIntegratingFactor ω k f t =
      Real.exp (∫ s in (0 : ℝ)..t,
        (pfaffianComponent ω k (f s))⁻¹ *
          ∑ i ∈ Finset.univ.erase k,
            (partialDeriv (pfaffianComponent ω i) k (f s) -
              partialDeriv (pfaffianComponent ω k) i (f s)) * deriv f s i) := by
  rfl

@[simp]
theorem buchdahlIntegratingFactor_zero {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (k : Fin n) (f : ℝ → EuclideanSpace ℝ (Fin n)) :
    buchdahlIntegratingFactor ω k f 0 = 1 := by
  simp [buchdahlIntegratingFactor]

/-- Buchdahl's integrating factor `η(t)` is strictly positive everywhere. -/
theorem buchdahlIntegratingFactor_pos {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (k : Fin n) (f : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    0 < buchdahlIntegratingFactor ω k f t :=
  Real.exp_pos _

/-- Buchdahl's integrating factor `η(t)` is nowhere zero. -/
theorem buchdahlIntegratingFactor_ne_zero {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (k : Fin n) (f : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    buchdahlIntegratingFactor ω k f t ≠ 0 :=
  Real.exp_ne_zero _

private noncomputable def buchdahlIntegrand {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (k : Fin n) (f : ℝ → EuclideanSpace ℝ (Fin n)) (s : ℝ) : ℝ :=
  (pfaffianComponent ω k (f s))⁻¹ *
    ∑ i ∈ Finset.univ.erase k,
      (partialDeriv (pfaffianComponent ω i) k (f s) -
        partialDeriv (pfaffianComponent ω k) i (f s)) * deriv f s i

private theorem buchdahlIntegratingFactor_eq_exp_integral {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (k : Fin n) (f : ℝ → EuclideanSpace ℝ (Fin n)) :
    buchdahlIntegratingFactor ω k f =
      fun t ↦ Real.exp (∫ s in (0 : ℝ)..t, buchdahlIntegrand ω k f s) :=
  rfl

private theorem hasDerivAt_buchdahlIntegratingFactor {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {k : Fin n}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T t : ℝ}
    (hω : IsPfaffianFormOn ω U) (hf : ContDiff ℝ 1 f)
    (hfU : ∀ s ∈ Icc (0 : ℝ) T, f s ∈ U)
    (hFk : ∀ s ∈ Icc (0 : ℝ) T, pfaffianComponent ω k (f s) ≠ 0)
    (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivAt (buchdahlIntegratingFactor ω k f)
      (buchdahlIntegratingFactor ω k f t * buchdahlIntegrand ω k f t) t := by
  rcases isPfaffianFormOn_iff_components.mp hω with ⟨hU, hcomp⟩
  have hU₀ : IsOpen (U ∩ (pfaffianComponent ω k) ⁻¹' {0}ᶜ) :=
    (hcomp k).continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
  let O : Set ℝ := {s | f s ∈ U ∧ pfaffianComponent ω k (f s) ≠ 0}
  have hO : IsOpen O := hU₀.preimage hf.continuous
  have hsub : Icc (0 : ℝ) T ⊆ O := fun s hs ↦ ⟨hfU s hs, hFk s hs⟩
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hQ_contOn : ContinuousOn (buchdahlIntegrand ω k f) O := by
    have hinv : ContinuousOn (fun s ↦ (pfaffianComponent ω k (f s))⁻¹) O :=
      ((hcomp k).continuousOn.comp hf.continuous.continuousOn fun s (hs : s ∈ O) ↦ hs.1).inv₀
        fun s hs ↦ hs.2
    refine hinv.mul (continuousOn_finsetSum _ fun i _ ↦ ?_)
    have hdiff : ContinuousOn (fun r ↦ partialDeriv (pfaffianComponent ω i) k (f r) -
        partialDeriv (pfaffianComponent ω k) i (f r)) O :=
      ((continuousOn_partialDeriv hU (hcomp i) k).comp hf.continuous.continuousOn
        fun r (hr : r ∈ O) ↦ hr.1).sub
      ((continuousOn_partialDeriv hU (hcomp k) i).comp hf.continuous.continuousOn
        fun r (hr : r ∈ O) ↦ hr.1)
    have hderiv_i : ContinuousOn (fun r ↦ deriv f r i) O :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hdf_cont).continuousOn
    exact hdiff.mul hderiv_i
  have htO : t ∈ O := hsub ht
  have hint : IntervalIntegrable (buchdahlIntegrand ω k f) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact hQ_contOn.mono fun s hs ↦ hsub ⟨hs.1, hs.2.trans ht.2⟩
  have hd_int : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, buchdahlIntegrand ω k f s)
      (buchdahlIntegrand ω k f t) t :=
    intervalIntegral.integral_hasDerivAt_right hint
      (ContinuousOn.stronglyMeasurableAtFilter hO hQ_contOn t htO)
      (hQ_contOn.continuousAt (hO.mem_nhds htO))
  rw [buchdahlIntegratingFactor_eq_exp_integral]
  exact ((Real.hasDerivAt_exp _).comp t hd_int).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

/-- Buchdahl's Leibniz integrating-factor differential equation: along a `C¹` curve `f` mapping
`[0, T]` into `U` with `F_k(f(s)) ≠ 0` on `[0, T]`, `η = buchdahlIntegratingFactor ω k f`
satisfies `η'(t) F_k(f(t)) = η(t) ∑_{i ≠ k} (∂_k F_i(f(t)) - ∂_i F_k(f(t))) f'_i(t)` for every
`t ∈ [0, T]`. -/
theorem deriv_buchdahlIntegratingFactor {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {k : Fin n}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T t : ℝ}
    (hω : IsPfaffianFormOn ω U) (hf : ContDiff ℝ 1 f)
    (hfU : ∀ s ∈ Icc (0 : ℝ) T, f s ∈ U)
    (hFk : ∀ s ∈ Icc (0 : ℝ) T, pfaffianComponent ω k (f s) ≠ 0)
    (ht : t ∈ Icc (0 : ℝ) T) :
    deriv (buchdahlIntegratingFactor ω k f) t * pfaffianComponent ω k (f t) =
      buchdahlIntegratingFactor ω k f t *
        ∑ i ∈ Finset.univ.erase k,
          (partialDeriv (pfaffianComponent ω i) k (f t) -
            partialDeriv (pfaffianComponent ω k) i (f t)) * deriv f t i := by
  rw [(hasDerivAt_buchdahlIntegratingFactor hω hf hfU hFk ht).deriv]
  dsimp [buchdahlIntegrand]
  have hne := hFk t ht
  field_simp [hne]

private theorem buchdahl_clairaut_algebraic_step {n : ℕ}
    (F : Fin n → ℝ) (dF : Fin n → Fin n → ℝ) (df g : Fin n → ℝ) (k : Fin n) (η : ℝ)
    (hFk : F k ≠ 0) (hhoriz : ∑ i : Fin n, F i * df i = 0) :
    (η * ((F k)⁻¹ * ∑ i ∈ Finset.univ.erase k, (dF i k - dF k i) * df i)) *
        (∑ m : Fin n, F m * g m) +
      η * (∑ m : Fin n, ∑ i : Fin n, (dF m i - dF i m) * df i * g m) =
      ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k,
        (η * df i * g j / F k) *
          (F i * (dF k j - dF j k) + F j * (dF i k - dF k i) + F k * (dF j i - dF i j)) := by
  have hFk_df : F k * df k = -∑ i ∈ Finset.univ.erase k, F i * df i := by
    linarith [Finset.add_sum_erase Finset.univ (fun i ↦ F i * df i) (Finset.mem_univ k)]
  apply mul_left_cancel₀ hFk
  have h1 : F k * ((η * ((F k)⁻¹ * ∑ i ∈ Finset.univ.erase k, (dF i k - dF k i) * df i)) *
        (∑ m : Fin n, F m * g m)) =
      η * F k * g k * (∑ i ∈ Finset.univ.erase k, (dF i k - dF k i) * df i) +
        ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k,
          η * F j * (dF i k - dF k i) * df i * g j := by
    rw [← Finset.add_sum_erase Finset.univ (fun m ↦ F m * g m) (Finset.mem_univ k)]
    have hc : F k * ((η * ((F k)⁻¹ * ∑ i ∈ Finset.univ.erase k, (dF i k - dF k i) * df i)) *
          (F k * g k + ∑ j ∈ Finset.univ.erase k, F j * g j)) =
        η * F k * g k * (∑ i ∈ Finset.univ.erase k, (dF i k - dF k i) * df i) +
          (∑ i ∈ Finset.univ.erase k, (dF i k - dF k i) * df i) *
            (∑ j ∈ Finset.univ.erase k, η * F j * g j) := by
      have hFk_cancel :
          F k * (η * ((F k)⁻¹ * ∑ i ∈ Finset.univ.erase k, (dF i k - dF k i) * df i)) =
            η * ∑ i ∈ Finset.univ.erase k, (dF i k - dF k i) * df i := by
        rw [mul_left_comm (F k) η, mul_inv_cancel_left₀ hFk]
      rw [← mul_assoc, hFk_cancel, mul_add]
      congr 1
      · ring
      · rw [mul_comm η, mul_assoc, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hc]; congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : F k * (η * ∑ m : Fin n, ∑ i : Fin n, (dF m i - dF i m) * df i * g m) =
      -η * F k * g k * (∑ i ∈ Finset.univ.erase k, (dF i k - dF k i) * df i) +
        ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k,
          η * (F i * (dF k j - dF j k) + F k * (dF j i - dF i j)) * df i * g j := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun m ↦ ∑ i : Fin n, (dF m i - dF i m) * df i * g m) (Finset.mem_univ k)]
    have hmk : F k * (η * ∑ i : Fin n, (dF k i - dF i k) * df i * g k) =
        -η * F k * g k * ∑ i ∈ Finset.univ.erase k, (dF i k - dF k i) * df i := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (dF k i - dF i k) * df i * g k)
        (Finset.mem_univ k)]
      simp only [sub_self, zero_mul, zero_add, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hmj : F k * (η * ∑ j ∈ Finset.univ.erase k, ∑ i : Fin n, (dF j i - dF i j) * df i * g j) =
        ∑ j ∈ Finset.univ.erase k, ∑ i ∈ Finset.univ.erase k,
          η * (F i * (dF k j - dF j k) + F k * (dF j i - dF i j)) * df i * g j := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (dF j i - dF i j) * df i * g j)
        (Finset.mem_univ k)]
      have hik : F k * (η * ((dF j k - dF k j) * df k * g j)) =
          ∑ i ∈ Finset.univ.erase k, η * F i * (dF k j - dF j k) * df i * g j := by
        calc F k * (η * ((dF j k - dF k j) * df k * g j))
            = η * (dF j k - dF k j) * g j * (F k * df k) := by ring
          _ = η * (dF j k - dF k j) * g j * (-∑ i ∈ Finset.univ.erase k, F i * df i) := by
              rw [hFk_df]
          _ = _ := by
              rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [mul_add, mul_add, hik, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [mul_add, mul_add, hmk, hmj, Finset.sum_comm]
  have h3 : F k * (∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k,
        (η * df i * g j / F k) *
          (F i * (dF k j - dF j k) + F j * (dF i k - dF k i) + F k * (dF j i - dF i j))) =
      ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k,
        η * df i * g j *
          (F i * (dF k j - dF j k) + F j * (dF i k - dF k i) + F k * (dF j i - dF i j)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hFk]
  rw [mul_add, h1, h2, h3]
  have hm : (∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k,
        η * F j * (dF i k - dF k i) * df i * g j) +
      (∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k,
        η * (F i * (dF k j - dF j k) + F k * (dF j i - dF i j)) * df i * g j) =
      ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k,
        η * df i * g j *
          (F i * (dF k j - dF j k) + F j * (dF i k - dF k i) + F k * (dF j i - dF i j)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Buchdahl's explicit integral formula for the `k`-th variational component `g_k(t')` along a
`C¹` horizontal base curve `f` (`∑ i, F_i(f(s)) f'_i(s) = 0`, `F_k(f(s)) ≠ 0`) and a `C¹`
first-variation vector field `g` with `g(0) = 0` on `[0, T]`. -/
theorem buchdahl_variation_formula {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {k : Fin n}
    {f g : ℝ → EuclideanSpace ℝ (Fin n)} {T t' : ℝ}
    (hω : IsPfaffianFormOn ω U)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfU : ∀ s ∈ Icc (0 : ℝ) T, f s ∈ U)
    (hFk : ∀ s ∈ Icc (0 : ℝ) T, pfaffianComponent ω k (f s) ≠ 0)
    (hf_horiz : ∀ s ∈ Icc (0 : ℝ) T,
      ∑ i : Fin n, pfaffianComponent ω i (f s) * deriv f s i = 0)
    (hg0 : g 0 = 0)
    (hg_var : ∀ s ∈ Icc (0 : ℝ) T,
      ∑ i : Fin n, pfaffianComponent ω i (f s) * deriv g s i +
        ∑ i : Fin n, ∑ j : Fin n,
          partialDeriv (pfaffianComponent ω i) j (f s) * deriv f s i * g s j = 0)
    (ht' : t' ∈ Icc (0 : ℝ) T) :
    g t' k =
      (buchdahlIntegratingFactor ω k f t' * pfaffianComponent ω k (f t'))⁻¹ *
        (-buchdahlIntegratingFactor ω k f t' *
            ∑ j ∈ Finset.univ.erase k, pfaffianComponent ω j (f t') * g t' j +
          ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k,
            ∫ s in (0 : ℝ)..t',
              (buchdahlIntegratingFactor ω k f s * deriv f s i * g s j /
                pfaffianComponent ω k (f s)) *
                clairautTerm ω i j k (f s)) := by
  rcases isPfaffianFormOn_iff_components.mp hω with ⟨hU, hcomp⟩
  let η : ℝ → ℝ := buchdahlIntegratingFactor ω k f
  let Φ : ℝ → ℝ := fun s ↦ ∑ m : Fin n, pfaffianComponent ω m (f s) * g s m
  let R : Fin n → Fin n → ℝ → ℝ := fun i j s ↦
    (η s * deriv f s i * g s j / pfaffianComponent ω k (f s)) * clairautTerm ω i j k (f s)
  have hsub : Icc (0 : ℝ) t' ⊆ Icc (0 : ℝ) T := fun s hs ↦ ⟨hs.1, hs.2.trans ht'.2⟩
  have hderiv_ηΦ : ∀ s ∈ uIcc (0 : ℝ) t',
      HasDerivAt (fun r ↦ η r * Φ r)
        (∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k, R i j s) s := by
    rw [uIcc_of_le ht'.1]; intro s hs
    have hsT : s ∈ Icc (0 : ℝ) T := hsub hs
    have hdη := hasDerivAt_buchdahlIntegratingFactor hω hf hfU hFk hsT
    have hdΦ_raw : HasDerivAt Φ
        (∑ m : Fin n, ((∑ i : Fin n, partialDeriv (pfaffianComponent ω m) i (f s) * deriv f s i) *
          g s m + pfaffianComponent ω m (f s) * deriv g s m)) s := by
      refine HasDerivAt.fun_sum fun m _ ↦ ?_
      have hFm : DifferentiableAt ℝ (pfaffianComponent ω m) (f s) :=
        ((hcomp m).contDiffAt (hU.mem_nhds (hfU s hsT))).differentiableAt (by simp)
      exact (hasDerivAt_comp_euclidean hFm ((hf.differentiable one_ne_zero s).hasDerivAt)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt.comp_hasDerivAt s
          ((hg.differentiable one_ne_zero s).hasDerivAt))
    have hΦ_simp :
        ∑ m : Fin n, ((∑ i : Fin n, partialDeriv (pfaffianComponent ω m) i (f s) * deriv f s i) *
            g s m + pfaffianComponent ω m (f s) * deriv g s m) =
          ∑ m : Fin n, ∑ i : Fin n,
            (partialDeriv (pfaffianComponent ω m) i (f s) -
              partialDeriv (pfaffianComponent ω i) m (f s)) * deriv f s i * g s m := by
      have hvar := hg_var s hsT
      rw [Finset.sum_comm (f := fun i j ↦
        partialDeriv (pfaffianComponent ω i) j (f s) * deriv f s i * g s j)] at hvar
      rw [Finset.sum_add_distrib]
      have h1 : ∑ m : Fin n,
            (∑ i : Fin n, partialDeriv (pfaffianComponent ω m) i (f s) * deriv f s i) * g s m =
          ∑ m : Fin n, ∑ i : Fin n,
            partialDeriv (pfaffianComponent ω m) i (f s) * deriv f s i * g s m :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
      have h2 : (∑ m : Fin n, ∑ i : Fin n,
              partialDeriv (pfaffianComponent ω m) i (f s) * deriv f s i * g s m) -
            (∑ m : Fin n, ∑ i : Fin n,
              partialDeriv (pfaffianComponent ω i) m (f s) * deriv f s i * g s m) =
          ∑ m : Fin n, ∑ i : Fin n,
            (partialDeriv (pfaffianComponent ω m) i (f s) -
              partialDeriv (pfaffianComponent ω i) m (f s)) * deriv f s i * g s m := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    refine (hdη.mul (hΦ_simp ▸ hdΦ_raw)).congr_deriv ?_
    simpa [η, Φ, R, buchdahlIntegrand, clairautTerm_apply] using
      buchdahl_clairaut_algebraic_step
        (fun m ↦ pfaffianComponent ω m (f s))
        (fun m l ↦ partialDeriv (pfaffianComponent ω m) l (f s))
        (fun i ↦ deriv f s i) (fun m ↦ g s m) k (η s) (hFk s hsT) (hf_horiz s hsT)
  have hη_cont : ContinuousOn η (Icc (0 : ℝ) t') :=
    fun s hs ↦ (hasDerivAt_buchdahlIntegratingFactor hω hf hfU hFk
      (hsub hs)).continuousAt.continuousWithinAt
  have hR_cont : ∀ i j : Fin n, ContinuousOn (R i j) (Icc (0 : ℝ) t') := fun i j ↦ by
    have hdf_i : ContinuousOn (fun s ↦ deriv f s i) (Icc (0 : ℝ) t') :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (hf.continuous_deriv le_rfl)).continuousOn
    have hg_j : ContinuousOn (fun s ↦ g s j) (Icc (0 : ℝ) t') :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hg.continuous).continuousOn
    have hFk_c : ContinuousOn (fun s ↦ pfaffianComponent ω k (f s)) (Icc (0 : ℝ) t') :=
      (hcomp k).continuousOn.comp hf.continuous.continuousOn
        fun s hs ↦ hfU s (hsub hs)
    have hcl_c : ContinuousOn (fun s ↦ clairautTerm ω i j k (f s)) (Icc (0 : ℝ) t') :=
      (continuousOn_clairautTerm hω i j k).comp hf.continuous.continuousOn
        fun s hs ↦ hfU s (hsub hs)
    exact (((hη_cont.mul hdf_i).mul hg_j).div hFk_c fun s hs ↦ hFk s (hsub hs)).mul hcl_c
  have hR_int : ∀ i j : Fin n, IntervalIntegrable (R i j) volume 0 t' := fun i j ↦ by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le ht'.1]; exact hR_cont i j
  have hsum_int : IntervalIntegrable
      (fun s ↦ ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k, R i j s) volume 0 t' := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le ht'.1]
    exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ hR_cont i j
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_ηΦ hsum_int
  have hint_swap :
      (∫ s in (0 : ℝ)..t', ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k, R i j s) =
        ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k, ∫ s in (0 : ℝ)..t', R i j s := by
    rw [intervalIntegral.integral_finsetSum fun i _ ↦ ?_]
    · exact Finset.sum_congr rfl fun i _ ↦
        intervalIntegral.integral_finsetSum fun j _ ↦ hR_int i j
    · apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le ht'.1]
      exact continuousOn_finsetSum _ fun j _ ↦ hR_cont i j
  have hΦ0 : Φ 0 = 0 := by simp [Φ, hg0]
  have hΦ_split : Φ t' = pfaffianComponent ω k (f t') * g t' k +
      ∑ j ∈ Finset.univ.erase k, pfaffianComponent ω j (f t') * g t' j :=
    (Finset.add_sum_erase Finset.univ
      (fun m ↦ pfaffianComponent ω m (f t') * g t' m) (Finset.mem_univ k)).symm
  rw [hΦ0, mul_zero, sub_zero, hint_swap, hΦ_split] at hftc
  have hprod_ne : η t' * pfaffianComponent ω k (f t') ≠ 0 :=
    mul_ne_zero (buchdahlIntegratingFactor_ne_zero ω k f t') (hFk t' ht')
  rw [← inv_mul_cancel_left₀ hprod_ne (g t' k)]
  congr 1; linarith

/-! ### Part B: Smooth `n`-parameter horizontal curve family and local ball reachability -/

private noncomputable def coordSplitCLE {n : ℕ} (k : Fin n) :
    (EuclideanSpace ℝ {m : Fin n // m ≠ k} × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ WithLp.toLp 2 fun m : Fin n ↦
        if h : m = k then p.2 else p.1 ⟨m, h⟩
      invFun := fun x ↦ (WithLp.toLp 2 (fun m : {m : Fin n // m ≠ k} ↦ x m.1), x k)
      map_add' := fun p q ↦ by ext m; by_cases h : m = k <;> simp [h]
      map_smul' := fun c p ↦ by ext m; by_cases h : m = k <;> simp [h]
      left_inv := fun p ↦ by
        ext m
        · simp [m.2]
        · simp
      right_inv := fun x ↦ by
        ext m
        by_cases h : m = k
        · subst h; simp
        · simp [h] }

private theorem coordSplitCLE_apply_eq {n : ℕ} (k : Fin n)
    (x' : EuclideanSpace ℝ {m : Fin n // m ≠ k}) (z : ℝ) :
    coordSplitCLE k (x', z) k = z := by
  simp [coordSplitCLE]

private theorem coordSplitCLE_apply_ne {n : ℕ} (k : Fin n)
    (x' : EuclideanSpace ℝ {m : Fin n // m ≠ k}) (z : ℝ) {m : Fin n} (hm : m ≠ k) :
    coordSplitCLE k (x', z) m = x' ⟨m, hm⟩ := by
  simp [coordSplitCLE, hm]

private theorem coordSplitCLE_reconstruct {n : ℕ} (k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordSplitCLE k (((coordSplitCLE k).symm x).1, x k) = x := by
  have h2 : ((coordSplitCLE k).symm x).2 = x k := rfl
  rw [← h2, Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply]

private theorem integral_buchdahl_polynomial :
    (∫ t in (0 : ℝ)..1, t * (1 - t) * (1 - 2 * t) ^ 2) = 1 / 30 := by
  let P : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - 5 * t ^ 3 / 3 + 2 * t ^ 4 - 4 * t ^ 5 / 5
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt P (t * (1 - t) * (1 - 2 * t) ^ 2) t := fun t _ ↦ by
    have hp := (((((hasDerivAt_pow 2 t).div_const 2).sub
      (((hasDerivAt_pow 3 t).const_mul 5).div_const 3)).add
      ((hasDerivAt_pow 4 t).const_mul 2)).sub
      (((hasDerivAt_pow 5 t).const_mul 4).div_const 5))
    refine hp.congr_deriv ?_; push_cast; ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ t * (1 - t) * (1 - 2 * t) ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ t * (1 - t) * (1 - 2 * t) ^ 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; dsimp [P]; norm_num

private noncomputable def triangularCLE {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] (lam : ℝ) (Dφ : (H × ℝ) →L[ℝ] ℝ)
    (hlam : lam ≠ 0) (hg : Dφ (0, 1) ≠ 0) :
    (H × ℝ) ≃L[ℝ] (H × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q ↦ (lam • q.1, Dφ q)
      invFun := fun y ↦ (lam⁻¹ • y.1, (Dφ (0, 1))⁻¹ * (y.2 - Dφ (lam⁻¹ • y.1, 0)))
      map_add' := fun q₁ q₂ ↦ by simp [smul_add]
      map_smul' := fun c q ↦ by simp [smul_comm lam c]
      left_inv := fun ⟨u, nu⟩ ↦ by
        have hsplit : (u, nu) = (u, (0 : ℝ)) + nu • ((0 : H), (1 : ℝ)) := by ext <;> simp
        have hD : Dφ (u, nu) = Dφ (u, 0) + nu * Dφ (0, 1) := by
          conv_lhs => rw [hsplit, map_add, map_smul, smul_eq_mul]
        ext1; · exact inv_smul_smul₀ hlam u
        dsimp; rw [inv_smul_smul₀ hlam, hD]; field_simp [hg]; ring
      right_inv := fun ⟨w, r⟩ ↦ by
        let c : ℝ := (Dφ (0, 1))⁻¹ * (r - Dφ (lam⁻¹ • w, 0))
        have hsplit : (lam⁻¹ • w, c) = (lam⁻¹ • w, (0 : ℝ)) + c • ((0 : H), (1 : ℝ)) := by
          ext <;> simp
        ext1; · exact smul_inv_smul₀ hlam w
        dsimp
        rw [show (Dφ (0, 1))⁻¹ * (r - Dφ (lam⁻¹ • w, 0)) = c from rfl, hsplit,
          map_add, map_smul, smul_eq_mul]
        dsimp [c]; field_simp [hg]; ring }

/-- Time-reversal uniqueness: if `z` solves `z'(t) = v(t, z(t))` on `(0, 1)` where `v` is odd
under `t ↦ 1 - t` (`-v(1 - t, ζ) = v(t, ζ)`), then `z(1) = z(0)`. -/
private theorem ode_eq_at_one_of_odd_rhs {K : NNReal} {B : Set ℝ} {v : ℝ → ℝ → ℝ} {z : ℝ → ℝ}
    (hv_lip : ∀ t ∈ Ioo (0 : ℝ) 1, LipschitzOnWith K (v t) B)
    (hv_odd : ∀ (t ζ : ℝ), -v (1 - t) ζ = v t ζ)
    (hz_cont : ContinuousOn z (Icc (0 : ℝ) 1))
    (hz_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt z (v t (z t)) t)
    (hz_mem : ∀ t ∈ Ioo (0 : ℝ) 1, z t ∈ B) :
    z 1 = z 0 := by
  let zRev : ℝ → ℝ := fun t ↦ z (1 - t)
  have hzRev_cont : ContinuousOn zRev (Icc (0 : ℝ) 1) :=
    hz_cont.comp (by fun_prop : Continuous fun r : ℝ ↦ 1 - r).continuousOn
      fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hzRev_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt zRev (v t (zRev t)) t := fun t ht ↦ by
    have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hd2 : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    exact ((hz_deriv (1 - t) ht').comp t hd2).congr_deriv (by rw [mul_neg_one, hv_odd])
  have hzRev_mem : ∀ t ∈ Ioo (0 : ℝ) 1, zRev t ∈ B :=
    fun t ht ↦ hz_mem (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have heq := ODE_solution_unique_of_mem_Icc hv_lip
    (show (1 / 2 : ℝ) ∈ Ioo 0 1 by constructor <;> norm_num)
    hz_cont hz_deriv hz_mem hzRev_cont hzRev_deriv hzRev_mem (by dsimp [zRev]; norm_num)
  simpa [zRev] using heq ⟨zero_le_one, le_rfl⟩

/-- Differentiating a smooth 1-parameter Picard solution `(c nu t).2 = z₀ + ∫₀ᵗ h(nu, c nu r) dr`
at `nu = 0` produces a globally `C¹` function `gk` matching `(deriv c 0 t).2` on `[0, 1]`. -/
private theorem exists_c1_picard_param_deriv
    {U_p : Set ℝ} (hU_p : IsOpen U_p) (h0 : (0 : ℝ) ∈ U_p)
    {S_h : Set (ℝ × (ℝ × ℝ))} (hS_h : IsOpen S_h)
    {h_rhs : ℝ × (ℝ × ℝ) → ℝ} (hh_smooth : ContDiffOn ℝ (⊤ : ℕ∞) h_rhs S_h)
    {c : ℝ → C(Icc (0 : ℝ) 1, ℝ × ℝ)} (hc_smooth : ContDiffOn ℝ (⊤ : ℕ∞) c U_p)
    (hmem : ∀ nu ∈ U_p, ∀ τ : Icc (0 : ℝ) 1, (nu, c nu τ) ∈ S_h)
    {z₀ : ℝ} (hpic : ∀ nu ∈ U_p, ∀ t : Icc (0 : ℝ) 1,
      (c nu t).2 = z₀ + ∫ r in (0 : ℝ)..(t : ℝ), h_rhs (nu, c nu (projIcc 0 1 zero_le_one r))) :
    ∃ gk : ℝ → ℝ, ContDiff ℝ 1 gk ∧ gk 0 = 0 ∧
      (∀ t : Icc (0 : ℝ) 1, gk t = (deriv c 0 t).2 ∧
        HasDerivAt (fun nu ↦ (c nu t).2) (gk t) 0) ∧
      (∀ t : Icc (0 : ℝ) 1,
        HasDerivAt (fun nu ↦ h_rhs (nu, c nu t)) (deriv gk t) 0) := by
  have hc_deriv : ∀ nu ∈ U_p, HasDerivAt c (deriv c nu) nu := fun nu hnu ↦
    ((hc_smooth.contDiffAt (hU_p.mem_nhds hnu)).differentiableAt (by simp)).hasDerivAt
  let w : ℝ → ℝ → ℝ := fun nu r ↦
    fderiv ℝ h_rhs (nu, c nu (projIcc 0 1 zero_le_one r))
      (1, deriv c nu (projIcc 0 1 zero_le_one r))
  have hh_deriv : ∀ nu ∈ U_p, ∀ r : ℝ,
      HasDerivAt (fun nu' ↦ h_rhs (nu', c nu' (projIcc 0 1 zero_le_one r))) (w nu r) nu := by
    intro nu hnu r
    let τ := projIcc 0 1 zero_le_one r
    have hdh : DifferentiableAt ℝ h_rhs (nu, c nu τ) :=
      (hh_smooth.contDiffAt (hS_h.mem_nhds (hmem nu hnu τ))).differentiableAt (by simp)
    have hdev1 : HasDerivAt (fun nu' ↦ (c nu' τ).1) ((deriv c nu τ).1) nu :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousMap.evalCLM ℝ τ)).hasFDerivAt.comp_hasDerivAt nu (hc_deriv nu hnu)
    have hdev2 : HasDerivAt (fun nu' ↦ (c nu' τ).2) ((deriv c nu τ).2) nu :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousMap.evalCLM ℝ τ)).hasFDerivAt.comp_hasDerivAt nu (hc_deriv nu hnu)
    have hdev : HasDerivAt (fun nu' ↦ c nu' τ) (deriv c nu τ) nu :=
      hdev1.prodMk hdev2
    exact hdh.hasFDerivAt.comp_hasDerivAt nu ((hasDerivAt_id nu).prodMk hdev)
  have hw_cont : ContinuousOn (Function.uncurry w) (U_p ×ˢ univ) := by
    have hfd : ContinuousOn (fderiv ℝ h_rhs) S_h :=
      hh_smooth.continuousOn_fderiv_of_isOpen hS_h (by simp)
    have hc' : ContinuousOn (deriv c) U_p :=
      hc_smooth.continuousOn_deriv_of_isOpen hU_p (by simp)
    have hpt : ContinuousOn (fun q : ℝ × ℝ ↦ (q.1, c q.1 (projIcc 0 1 zero_le_one q.2)))
        (U_p ×ˢ univ) :=
      continuous_fst.continuousOn.prodMk
        ((continuous_eval (F := C(Icc (0 : ℝ) 1, ℝ × ℝ)) (X := Icc (0 : ℝ) 1)
          (Y := ℝ × ℝ)).comp_continuousOn
          ((hc_smooth.continuousOn.comp continuous_fst.continuousOn fun q (hq : q ∈ U_p ×ˢ univ) ↦
            hq.1).prodMk
            ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp
              continuous_snd).continuousOn))
    have hvec : ContinuousOn (fun q : ℝ × ℝ ↦ ((1 : ℝ), deriv c q.1 (projIcc 0 1 zero_le_one q.2)))
        (U_p ×ˢ univ) :=
      continuousOn_const.prodMk
        ((continuous_eval (F := C(Icc (0 : ℝ) 1, ℝ × ℝ)) (X := Icc (0 : ℝ) 1)
          (Y := ℝ × ℝ)).comp_continuousOn
          ((hc'.comp continuous_fst.continuousOn fun q (hq : q ∈ U_p ×ˢ univ) ↦ hq.1).prodMk
            ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp
              continuous_snd).continuousOn))
    exact ContinuousOn.clm_apply
      (hfd.comp hpt fun q (hq : q ∈ U_p ×ˢ univ) ↦ hmem q.1 hq.1 _) hvec
  have hw0_cont : Continuous (w 0) :=
    continuous_iff_continuousAt.mpr fun r ↦
      (hw_cont.continuousAt ((hU_p.prod isOpen_univ).mem_nhds ⟨h0, mem_univ r⟩)).comp
        (Continuous.prodMk_right 0).continuousAt
  let gk : ℝ → ℝ := fun t ↦ ∫ r in (0 : ℝ)..t, w 0 r
  have hgk_d : ∀ t : ℝ, HasDerivAt gk (w 0 t) t :=
    fun t ↦ (hw0_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
  refine ⟨gk, contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hgk_d t).differentiableAt,
    by rw [show deriv gk = w 0 from funext fun t ↦ (hgk_d t).deriv]; exact hw0_cont⟩,
    by simp [gk], ?_, ?_⟩
  · intro t
    have hdc_t : HasDerivAt (fun nu ↦ (c nu t).2) ((deriv c 0 t).2) 0 :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousMap.evalCLM ℝ t)).hasFDerivAt.comp_hasDerivAt 0 (hc_deriv 0 h0)
    let h_int : ℝ → ℝ → ℝ := fun nu r ↦ h_rhs (nu, c nu (projIcc 0 1 zero_le_one r))
    have hh_cont : ContinuousOn (Function.uncurry h_int) (U_p ×ˢ uIcc 0 (t : ℝ)) := by
      have hpt : ContinuousOn (fun q : ℝ × ℝ ↦ (q.1, c q.1 (projIcc (0 : ℝ) 1 zero_le_one q.2)))
          (U_p ×ˢ uIcc 0 (t : ℝ)) :=
        continuous_fst.continuousOn.prodMk
          ((continuous_eval (F := C(Icc (0 : ℝ) 1, ℝ × ℝ))
              (X := Icc (0 : ℝ) 1) (Y := ℝ × ℝ)).comp_continuousOn
            ((hc_smooth.continuousOn.comp continuous_fst.continuousOn
              fun q (hq : q ∈ U_p ×ˢ uIcc 0 (t : ℝ)) ↦ hq.1).prodMk
              ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp
                continuous_snd).continuousOn))
      exact hh_smooth.continuousOn.comp hpt fun q (hq : q ∈ U_p ×ˢ uIcc 0 (t : ℝ)) ↦ hmem q.1 hq.1 _
    have hh_diff : ∀ r ∈ uIcc 0 (t : ℝ), DifferentiableOn ℝ (fun nu ↦ h_int nu r) U_p :=
      fun r _ nu hnu ↦ (hh_deriv nu hnu r).differentiableAt.differentiableWithinAt
    have hfderiv_cont : ContinuousOn
        (fun q : ℝ × ℝ ↦ fderiv ℝ (fun nu ↦ h_int nu q.2) q.1) (U_p ×ˢ uIcc 0 (t : ℝ)) := by
      refine ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.comp_continuousOn
        (hw_cont.mono (prod_mono_right (subset_univ _)))).congr fun ⟨nu, r⟩ ⟨hnu, _⟩ ↦ ?_
      exact (hh_deriv nu hnu r).hasFDerivAt.fderiv
    have hd_p := (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
      (μ := volume) (hU_p.mem_nhds h0) hh_cont hh_diff hfderiv_cont).hasDerivAt.const_add z₀
    have hint_clm : IntervalIntegrable (fun r ↦ fderiv ℝ (fun nu ↦ h_int nu r) 0) volume 0 t :=
      (hfderiv_cont.comp (Continuous.prodMk_right 0).continuousOn
        fun r hr ↦ ⟨h0, hr⟩).intervalIntegrable
    have hcomm := ContinuousLinearMap.intervalIntegral_apply hint_clm (1 : ℝ)
    have hev_eq : (fun nu ↦ (c nu t).2) =ᶠ[𝓝 0] (fun nu ↦ z₀ + ∫ r in (0 : ℝ)..t, h_int nu r) := by
      filter_upwards [hU_p.mem_nhds h0] with nu hnu using hpic nu hnu t
    have hun := (hdc_t.congr_of_eventuallyEq hev_eq.symm).unique (by simpa [hcomm] using hd_p)
    have hgk_eq : gk t = (deriv c 0 t).2 := by
      rw [hun]
      exact intervalIntegral.integral_congr fun r _ ↦ ((hh_deriv 0 h0 r).deriv).symm
    exact ⟨hgk_eq, hgk_eq ▸ hdc_t⟩
  · intro t
    rw [(hgk_d t).deriv]
    simpa [w, projIcc_val zero_le_one t] using hh_deriv 0 h0 t

private abbrev BuchdahlParam (n : ℕ) (k : Fin n) : Type :=
  ℝ × EuclideanSpace ℝ {m : Fin n // m ≠ k} × ℝ × ℝ

private noncomputable def buchdahlHoriz {n : ℕ} {k : Fin n}
    (x₀' : EuclideanSpace ℝ {m : Fin n // m ≠ k}) (i₀' j₀' : {m : Fin n // m ≠ k})
    (p : BuchdahlParam n k) (s : ℝ) : EuclideanSpace ℝ {m : Fin n // m ≠ k} :=
  x₀' + s • p.2.1 +
    (p.2.2.1 * (p.1 * s - s ^ 2)) • EuclideanSpace.single i₀' (1 : ℝ) +
    (p.2.2.2 * (p.1 ^ 2 * s - 3 * p.1 * s ^ 2 + 2 * s ^ 3)) • EuclideanSpace.single j₀' (1 : ℝ)

private noncomputable def buchdahlHorizVel {n : ℕ} {k : Fin n}
    (i₀' j₀' : {m : Fin n // m ≠ k})
    (p : BuchdahlParam n k) (s : ℝ) : EuclideanSpace ℝ {m : Fin n // m ≠ k} :=
  p.2.1 +
    (p.2.2.1 * (p.1 - 2 * s)) • EuclideanSpace.single i₀' (1 : ℝ) +
    (p.2.2.2 * (p.1 ^ 2 - 6 * p.1 * s + 6 * s ^ 2)) • EuclideanSpace.single j₀' (1 : ℝ)

private theorem hasDerivAt_buchdahlHoriz {n : ℕ} {k : Fin n}
    (x₀' : EuclideanSpace ℝ {m : Fin n // m ≠ k}) (i₀' j₀' : {m : Fin n // m ≠ k})
    (p : BuchdahlParam n k) (s : ℝ) :
    HasDerivAt (buchdahlHoriz x₀' i₀' j₀' p) (buchdahlHorizVel i₀' j₀' p s) s := by
  have hd1 : HasDerivAt (fun r : ℝ ↦ x₀' + r • p.2.1) p.2.1 s := by
    simpa using ((hasDerivAt_id s).smul_const p.2.1).const_add x₀'
  have hp1 : HasDerivAt (fun r : ℝ ↦ p.2.2.1 * (p.1 * r - r ^ 2))
      (p.2.2.1 * (p.1 - 2 * s)) s :=
    ((((hasDerivAt_id s).const_mul p.1).sub (hasDerivAt_pow 2 s)).const_mul
      p.2.2.1).congr_deriv (by push_cast; ring)
  have hp2 : HasDerivAt (fun r : ℝ ↦ p.2.2.2 * (p.1 ^ 2 * r - 3 * p.1 * r ^ 2 + 2 * r ^ 3))
      (p.2.2.2 * (p.1 ^ 2 - 6 * p.1 * s + 6 * s ^ 2)) s :=
    ((((((hasDerivAt_id s).const_mul (p.1 ^ 2)).sub
      ((hasDerivAt_pow 2 s).const_mul (3 * p.1))).add
      ((hasDerivAt_pow 3 s).const_mul 2))).const_mul p.2.2.2).congr_deriv (by push_cast; ring)
  exact ((hd1.add (hp1.smul_const _)).add (hp2.smul_const _)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

/-- If a smooth Pfaffian `1`-form `ω` on an open set `U ⊆ ℝⁿ` satisfies
`pfaffianComponent ω k x₀ ≠ 0` and `clairautTerm ω i₀ j₀ k x₀ ≠ 0` at `x₀ ∈ U`, then there exists
`δ > 0` such that every point `q ∈ Metric.ball x₀ δ` is horizontally reachable from `x₀` inside
`U`. -/
theorem exists_ball_pfaffReachable_of_clairautTerm_ne_zero {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    {i₀ j₀ k : Fin n}
    (hω : IsPfaffianFormOn ω U) (hx₀ : x₀ ∈ U)
    (hFk₀ : pfaffianComponent ω k x₀ ≠ 0)
    (hR₀ : clairautTerm ω i₀ j₀ k x₀ ≠ 0) :
    ∃ δ > 0, ∀ q ∈ Metric.ball x₀ δ, IsPfaffReachable ω U x₀ q := by
  have hi₀k : i₀ ≠ k := fun h ↦ hR₀ (by subst h; exact clairautTerm_self_ik ω i₀ j₀ x₀)
  have hj₀k : j₀ ≠ k := fun h ↦ hR₀ (by subst h; exact clairautTerm_self_jk ω i₀ j₀ x₀)
  rcases isPfaffianFormOn_iff_components.mp hω with ⟨hU, hcomp⟩
  let L := coordSplitCLE k
  let x₀' := (L.symm x₀).1
  let z₀ : ℝ := x₀ k
  have hLx₀ : L (x₀', z₀) = x₀ := coordSplitCLE_reconstruct k x₀
  let i₀' : {m : Fin n // m ≠ k} := ⟨i₀, hi₀k⟩
  let j₀' : {m : Fin n // m ≠ k} := ⟨j₀, hj₀k⟩
  let p₀ : BuchdahlParam n k := (0, 0, 0, 0)
  let y₀ : ℝ × ℝ := (0, z₀)
  let pt : BuchdahlParam n k × (ℝ × ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun q ↦ L (buchdahlHoriz x₀' i₀' j₀' q.1 q.2.1, q.2.2)
  have hbh : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : BuchdahlParam n k × (ℝ × ℝ) ↦ buchdahlHoriz x₀' i₀' j₀' q.1 q.2.1) := by
    unfold buchdahlHoriz; fun_prop
  have hpt_smooth : ContDiff ℝ (⊤ : ℕ∞) pt :=
    L.contDiff.comp (hbh.prodMk contDiff_snd.snd)
  have hvel_smooth : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : BuchdahlParam n k × (ℝ × ℝ) ↦ buchdahlHorizVel i₀' j₀' q.1 q.2.1) := by
    unfold buchdahlHorizVel; fun_prop
  let U₀ : Set (EuclideanSpace ℝ (Fin n)) := U ∩ (pfaffianComponent ω k) ⁻¹' {0}ᶜ
  have hU₀ : IsOpen U₀ := (hcomp k).continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
  let S : Set (BuchdahlParam n k × (ℝ × ℝ)) := pt ⁻¹' U₀
  have hS_open : IsOpen S := hU₀.preimage hpt_smooth.continuous
  have hbase : (p₀, y₀) ∈ S := by
    have hpt0 : pt (p₀, y₀) = x₀ := by dsimp [pt, p₀, y₀, buchdahlHoriz]; simpa using hLx₀
    exact ⟨by simpa [hpt0] using hx₀, by simpa [hpt0] using hFk₀⟩
  let V₂ : BuchdahlParam n k × (ℝ × ℝ) → ℝ := fun q ↦
    -q.1.1 * ∑ m : {m : Fin n // m ≠ k},
      (pfaffianComponent ω m.1 (pt q) / pfaffianComponent ω k (pt q)) *
        buchdahlHorizVel i₀' j₀' q.1 q.2.1 m
  let V : BuchdahlParam n k × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ (q.1.1, V₂ q)
  have hV₂_smooth : ContDiffOn ℝ (⊤ : ℕ∞) V₂ S := by
    refine contDiffOn_fst.fst.neg.mul (ContDiffOn.sum fun m _ ↦ ?_)
    exact (((hcomp m.1).comp hpt_smooth.contDiffOn fun q (hq : q ∈ S) ↦ hq.1).div
      ((hcomp k).comp hpt_smooth.contDiffOn fun q (hq : q ∈ S) ↦ hq.1)
      fun q (hq : q ∈ S) ↦ hq.2).mul
      (((EuclideanSpace.proj (𝕜 := ℝ) m).contDiff.comp hvel_smooth).contDiffOn)
  have hV_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) + 1) V S := by
    have htop : (((⊤ : ℕ∞) + 1 : ℕ∞) : WithTop ℕ∞) = (⊤ : ℕ∞) := by simp
    exact htop ▸ contDiffOn_fst.fst.prodMk hV₂_smooth
  obtain ⟨γ, W_raw, hW_open, hp₀W, hγ_smooth_raw, hγ_base, hγ_prop⟩ :=
    ODE.exists_contDiffOn_picard_solution (n := ⊤) V p₀ y₀ hS_open hbase hV_smooth
      (Eventually.of_forall fun y ↦ by simp [V, V₂, p₀])
  have hγ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) γ W_raw := by simpa using hγ_smooth_raw
  have hγ_contAt : ContinuousAt γ p₀ := hγ_smooth.continuousOn.continuousAt (hW_open.mem_nhds hp₀W)
  obtain ⟨K_lip, S_lip, P_lip, hS_lip_nhds, hP_lip_nhds, hV_lip, _⟩ :=
    TauCeti.ODE.exists_lipschitzOnWith_eventually_path_mem
      ((hV_smooth.contDiffAt (hS_open.mem_nhds hbase)).of_le (by simp)) hγ_contAt hγ_base
  obtain ⟨δ_lip, hδ_lip_pos, hball_lip⟩ := Metric.mem_nhds_iff.mp hS_lip_nhds
  have hev_all : ∀ᶠ p in 𝓝 p₀, p ∈ W_raw ∧ p ∈ P_lip ∧ |p.1| < δ_lip ∧
      ∀ t : Icc (0 : ℝ) 1, (γ p t).2 ∈ Metric.ball z₀ δ_lip := by
    have hnear : ∀ᶠ p in 𝓝 p₀, ∀ t : Icc (0 : ℝ) 1, (γ p t).2 ∈ Metric.ball z₀ δ_lip := by
      filter_upwards [hγ_contAt.eventually (ContinuousMap.eventually_mapsTo isCompact_univ
        (isOpen_univ.prod (Metric.isOpen_ball (x := z₀) (ε := δ_lip)))
        fun _ _ ↦ by simp [hγ_base, y₀, hδ_lip_pos])]
        with p hp t using (hp (mem_univ t)).2
    have hp1 : ∀ᶠ p : BuchdahlParam n k in 𝓝 p₀, |p.1| < δ_lip := by
      filter_upwards [continuous_fst.continuousAt.eventually (Metric.ball_mem_nhds 0 hδ_lip_pos)]
        with p hp using by simpa [p₀, Real.dist_eq] using hp
    filter_upwards [hW_open.mem_nhds hp₀W, hP_lip_nhds, hp1, hnear] with p h1 h2 h3 h4
      using ⟨h1, h2, h3, h4⟩
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hev_all
  let lam : ℝ := r₀ / 4
  have hlam_pos : 0 < lam := by dsimp [lam]; linarith
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
  have hγ_fst : ∀ p ∈ W_raw, ∀ t : Icc (0 : ℝ) 1, (γ p t).1 = p.1 * (t : ℝ) := fun p hp t ↦ by
    have hpath_c : Continuous fun r : ℝ ↦ (p, γ p (projIcc 0 1 zero_le_one r)) :=
      continuous_const.prodMk ((γ p).continuous.comp continuous_projIcc)
    have hint : IntervalIntegrable (fun r ↦ V (p, γ p (projIcc 0 1 zero_le_one r)))
        volume 0 (t : ℝ) :=
      (hV_smooth.continuousOn.comp_continuous hpath_c
        fun r ↦ (hγ_prop p hp).1 _).intervalIntegrable 0 (t : ℝ)
    have hfst := congr_arg Prod.fst ((hγ_prop p hp).2.1 t)
    have hcomm := (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm hint
    dsimp [y₀] at hfst; rw [zero_add] at hfst; rw [hfst]
    change (ContinuousLinearMap.fst ℝ ℝ ℝ) (∫ r in (0 : ℝ)..t, _) = _
    rw [← hcomm]; simp [V, mul_comm]
  let zCurve : BuchdahlParam n k → ℝ → ℝ := fun p t ↦
    z₀ + ∫ r in (0 : ℝ)..t, V₂ (p, γ p (projIcc 0 1 zero_le_one r))
  have hzCurve_eq : ∀ p ∈ W_raw, ∀ t : ℝ, (ht : t ∈ Icc (0 : ℝ) 1) →
      zCurve p t = (γ p ⟨t, ht⟩).2 := fun p hp t ht ↦ by
    have hpath_c : Continuous fun r : ℝ ↦ (p, γ p (projIcc 0 1 zero_le_one r)) :=
      continuous_const.prodMk ((γ p).continuous.comp continuous_projIcc)
    have hint : IntervalIntegrable (fun r ↦ V (p, γ p (projIcc 0 1 zero_le_one r)))
        volume 0 t :=
      (hV_smooth.continuousOn.comp_continuous hpath_c
        fun r ↦ (hγ_prop p hp).1 _).intervalIntegrable 0 t
    have hsnd := congr_arg Prod.snd ((hγ_prop p hp).2.1 ⟨t, ht⟩)
    rw [hsnd]; dsimp [y₀, zCurve]; congr 1
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm hint
  have hzCurve_d : ∀ p ∈ W_raw, ∀ t : ℝ,
      HasDerivAt (zCurve p) (V₂ (p, γ p (projIcc 0 1 zero_le_one t))) t := fun p hp t ↦
    ((hV₂_smooth.continuousOn.comp_continuous
      (continuous_const.prodMk ((γ p).continuous.comp continuous_projIcc))
      fun r ↦ (hγ_prop p hp).1 _).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add z₀
  have hzCurve_c1 : ∀ p ∈ W_raw, ContDiff ℝ 1 (zCurve p) := fun p hp ↦
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hzCurve_d p hp t).differentiableAt, by
      rw [show deriv (zCurve p) = fun t ↦ V₂ (p, γ p (projIcc 0 1 zero_le_one t)) from
        funext fun t ↦ (hzCurve_d p hp t).deriv]
      exact hV₂_smooth.continuousOn.comp_continuous
        (continuous_const.prodMk ((γ p).continuous.comp continuous_projIcc))
        fun r ↦ (hγ_prop p hp).1 _⟩
  let Γ : BuchdahlParam n k → ℝ → EuclideanSpace ℝ (Fin n) := fun p t ↦
    L (buchdahlHoriz x₀' i₀' j₀' p (p.1 * t), zCurve p t)
  have hΓ_pt : ∀ p ∈ W_raw, ∀ t : ℝ, (ht : t ∈ Icc (0 : ℝ) 1) → Γ p t = pt (p, γ p ⟨t, ht⟩) :=
    fun p hp t ht ↦ by dsimp [Γ, pt]; rw [hzCurve_eq p hp t ht, hγ_fst p hp ⟨t, ht⟩]
  have hΓ_d : ∀ p ∈ W_raw, ∀ t : ℝ, HasDerivAt (Γ p)
      (L (p.1 • buchdahlHorizVel i₀' j₀' p (p.1 * t),
        V₂ (p, γ p (projIcc 0 1 zero_le_one t)))) t := fun p hp t ↦ by
    have hl : HasDerivAt (fun r : ℝ ↦ p.1 * r) p.1 t := by
      simpa using (hasDerivAt_id t).const_mul p.1
    exact L.hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_buchdahlHoriz x₀' i₀' j₀' p (p.1 * t)).scomp t hl).prodMk (hzCurve_d p hp t))
  have hΓ_sol : ∀ p ∈ W_raw, IsPfaffSolutionCurve ω U (Γ p) ∧ Γ p 0 = x₀ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, pfaffianComponent ω k (Γ p t) ≠ 0) := fun p hp ↦ by
    have hbh_p : ContDiff ℝ 1 (fun t : ℝ ↦ buchdahlHoriz x₀' i₀' j₀' p (p.1 * t)) := by
      unfold buchdahlHoriz; fun_prop
    have hc1 : ContDiff ℝ 1 (Γ p) :=
      L.contDiff.comp (hbh_p.prodMk (hzCurve_c1 p hp))
    refine ⟨isPfaffSolutionCurve_iff _ _ _ |>.mpr ⟨hc1,
      fun t ht ↦ hΓ_pt p hp t ht ▸ ((hγ_prop p hp).1 ⟨t, ht⟩).1, fun t ht ↦ ?_⟩,
      by dsimp [Γ, zCurve, buchdahlHoriz]; simpa using hLx₀,
      fun t ht ↦ hΓ_pt p hp t ht ▸ ((hγ_prop p hp).1 ⟨t, ht⟩).2⟩
    rw [(hΓ_d p hp t).deriv, oneForm_apply_eq_sum_pfaffianComponent,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
      projIcc_of_mem zero_le_one ht, coordSplitCLE_apply_eq]
    have herase : ∑ m ∈ Finset.univ.erase k, pfaffianComponent ω m (Γ p t) *
          (L (p.1 • buchdahlHorizVel i₀' j₀' p (p.1 * t), V₂ (p, γ p ⟨t, ht⟩))) m =
        ∑ m : {m : Fin n // m ≠ k}, pfaffianComponent ω m.1 (pt (p, γ p ⟨t, ht⟩)) *
          (p.1 * buchdahlHorizVel i₀' j₀' p (p.1 * t) m) := by
      refine Finset.sum_bij (fun m hm ↦ ⟨m, Finset.ne_of_mem_erase hm⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a₁ _ a₂ _ h ↦ congr_arg Subtype.val h)
        (fun b _ ↦ ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
        fun m hm ↦ ?_
      have hmk : m ≠ k := Finset.ne_of_mem_erase hm
      rw [hΓ_pt p hp t ht, coordSplitCLE_apply_ne k _ _ hmk]; simp
    rw [herase]; dsimp [V₂]; rw [hγ_fst p hp ⟨t, ht⟩, hΓ_pt p hp t ht]
    dsimp only
    have hne : pfaffianComponent ω k (pt (p, γ p ⟨t, ht⟩)) ≠ 0 := ((hγ_prop p hp).1 ⟨t, ht⟩).2
    have hmul : pfaffianComponent ω k (pt (p, γ p ⟨t, ht⟩)) *
        (-p.1 * ∑ m : {m : Fin n // m ≠ k},
          (pfaffianComponent ω m.1 (pt (p, γ p ⟨t, ht⟩)) /
            pfaffianComponent ω k (pt (p, γ p ⟨t, ht⟩))) *
            buchdahlHorizVel i₀' j₀' p (p.1 * t) m) =
        -∑ m : {m : Fin n // m ≠ k}, pfaffianComponent ω m.1 (pt (p, γ p ⟨t, ht⟩)) *
          (p.1 * buchdahlHorizVel i₀' j₀' p (p.1 * t) m) := by
      rw [mul_left_comm (pfaffianComponent ω k _) (-p.1), neg_mul]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      field_simp [hne]
    linarith
  have hmem_ball : ∀ (u : EuclideanSpace ℝ {m : Fin n // m ≠ k}) (eps nu : ℝ),
      ‖u‖ < r₀ / 2 → |eps| < r₀ / 2 → |nu| < r₀ / 2 →
      ((lam, u, eps, nu) : BuchdahlParam n k) ∈ Metric.ball p₀ r₀ := fun u eps nu hu he hnu ↦ by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [Real.dist_eq, sub_zero, abs_of_pos hlam_pos]; dsimp [lam]; linarith
    · rw [Prod.dist_eq, max_lt_iff]
      refine ⟨by simpa [p₀] using lt_trans hu (by linarith), ?_⟩
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [p₀, Real.dist_eq] using lt_trans he (by linarith),
        by simpa [p₀, Real.dist_eq] using lt_trans hnu (by linarith)⟩
  have hΓ_symm : ∀ eps : ℝ, |eps| < r₀ / 2 → Γ (lam, 0, eps, 0) 1 = x₀ := fun eps heps ↦ by
    let pe : BuchdahlParam n k := (lam, 0, eps, 0)
    rcases hr₀_sub (hmem_ball 0 eps 0 (by simp; linarith) heps (by simp; linarith)) with
      ⟨hpeW, hpeP, hpe_lam, hpe_z⟩
    have hv_lip : ∀ t ∈ Ioo (0 : ℝ) 1,
        LipschitzOnWith K_lip (fun ζ ↦ V₂ (pe, (lam * t, ζ))) (Metric.ball z₀ δ_lip) := by
      intro t ht ζ₁ hζ₁ ζ₂ hζ₂
      have hlt : |lam * t| < δ_lip := by
        rw [abs_of_pos (mul_pos hlam_pos ht.1)]
        have : lam < δ_lip := by simpa [pe, abs_of_pos hlam_pos] using hpe_lam
        nlinarith [ht.2]
      have hm : ∀ ζ ∈ Metric.ball z₀ δ_lip, (lam * t, ζ) ∈ S_lip := fun ζ hζ ↦
        hball_lip (by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          exact ⟨by simpa [y₀, Real.dist_eq] using hlt, hζ⟩)
      have hle : edist (V₂ (pe, (lam * t, ζ₁))) (V₂ (pe, (lam * t, ζ₂))) ≤
          edist (V (pe, (lam * t, ζ₁))) (V (pe, (lam * t, ζ₂))) := by simp [V, Prod.edist_eq]
      exact hle.trans (by simpa [Prod.edist_eq] using hV_lip pe hpeP (hm ζ₁ hζ₁) (hm ζ₂ hζ₂))
    have hv_odd : ∀ (t ζ : ℝ), -V₂ (pe, (lam * (1 - t), ζ)) = V₂ (pe, (lam * t, ζ)) := by
      intro t ζ
      have hh : buchdahlHoriz x₀' i₀' j₀' pe (lam * (1 - t)) =
          buchdahlHoriz x₀' i₀' j₀' pe (lam * t) := by
        dsimp [buchdahlHoriz, pe]
        rw [show lam * (lam * (1 - t)) - (lam * (1 - t)) ^ 2 =
          lam * (lam * t) - (lam * t) ^ 2 by ring]; simp
      have hvel : buchdahlHorizVel i₀' j₀' pe (lam * (1 - t)) =
          -buchdahlHorizVel i₀' j₀' pe (lam * t) := by
        dsimp [buchdahlHorizVel, pe]
        rw [show eps * (lam - 2 * (lam * (1 - t))) = -(eps * (lam - 2 * (lam * t))) by ring]
        simp [neg_smul]
      dsimp [V₂, pt, pe] at hh hvel ⊢
      rw [hh, hvel]; simp [Finset.sum_neg_distrib]
    have hz_d : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (zCurve pe) (V₂ (pe, (lam * t, zCurve pe t))) t :=
      fun t ht ↦ by
        have hγ_eq : γ pe (projIcc 0 1 zero_le_one t) = (lam * t, zCurve pe t) := by
          rw [projIcc_of_mem zero_le_one ⟨ht.1.le, ht.2.le⟩]
          ext1
          · exact hγ_fst pe hpeW _
          · exact (hzCurve_eq pe hpeW t ⟨ht.1.le, ht.2.le⟩).symm
        simpa [hγ_eq] using hzCurve_d pe hpeW t
    have hz1 : zCurve pe 1 = z₀ := by
      have heq := ode_eq_at_one_of_odd_rhs hv_lip hv_odd
        (hzCurve_c1 pe hpeW).continuous.continuousOn hz_d
        fun t ht ↦ by rw [hzCurve_eq pe hpeW t ⟨ht.1.le, ht.2.le⟩]; exact hpe_z _
      simpa [zCurve] using heq
    dsimp [Γ, pe]; rw [hz1]
    have hh1 : buchdahlHoriz x₀' i₀' j₀' pe lam = x₀' := by
      dsimp [buchdahlHoriz, pe]
      rw [show lam * lam - lam ^ 2 = 0 by ring]; simp
    rw [mul_one, hh1]
    exact hLx₀
  let p_nu : ℝ → ℝ → BuchdahlParam n k := fun eps nu ↦ (lam, 0, eps, nu)
  have hp_nu_smooth : ∀ eps : ℝ, ContDiff ℝ (⊤ : ℕ∞) (p_nu eps) := fun _ ↦ by
    unfold p_nu; fun_prop
  have hdf_eps : ∀ eps : ℝ, p_nu eps 0 ∈ W_raw → ∀ (s : ℝ) {i : Fin n} (hik : i ≠ k),
      deriv (Γ (p_nu eps 0)) s i = if i = i₀ then eps * lam ^ 2 * (1 - 2 * s) else 0 := by
    intro eps hpW s i hik
    rw [(hΓ_d (p_nu eps 0) hpW s).deriv, coordSplitCLE_apply_ne k _ _ hik]
    dsimp [buchdahlHorizVel, p_nu, i₀']
    by_cases hii₀ : i = i₀
    · subst hii₀; simp [Pi.single_eq_same]; ring
    · simp [hii₀]
  let U_eps : Set ℝ := Ioo (-(r₀ / 2)) (r₀ / 2)
  have h0_U_eps : (0 : ℝ) ∈ U_eps := ⟨by linarith, by linarith⟩
  let γ_nu_deriv : ℝ → C(Icc (0 : ℝ) 1, ℝ × ℝ) := fun eps ↦ deriv (fun nu ↦ γ (p_nu eps nu)) 0
  let K_int : ℝ → ℝ := fun eps ↦
    (buchdahlIntegratingFactor ω k (Γ (p_nu eps 0)) 1 * pfaffianComponent ω k x₀)⁻¹ *
      ∫ s in (0 : ℝ)..1,
        (buchdahlIntegratingFactor ω k (Γ (p_nu eps 0)) s *
          (lam ^ 5 * s * (1 - s) * (1 - 2 * s) ^ 2) /
          pfaffianComponent ω k (Γ (p_nu eps 0) s)) *
          clairautTerm ω i₀ j₀ k (Γ (p_nu eps 0) s)
  have hg_k_formula : ∀ eps ∈ U_eps,
      (γ_nu_deriv eps ⟨1, zero_le_one, le_rfl⟩).2 = eps * K_int eps := fun eps heps ↦ by
    have heps_abs : |eps| < r₀ / 2 := abs_lt.mpr heps
    have hp_nu_W : ∀ nu ∈ U_eps, p_nu eps nu ∈ W_raw := fun nu hnu ↦
      (hr₀_sub (hmem_ball 0 eps nu (by simp; linarith) heps_abs (abs_lt.mpr hnu))).1
    let emb_nu : ℝ × (ℝ × ℝ) → BuchdahlParam n k × (ℝ × ℝ) := fun q ↦ (p_nu eps q.1, q.2)
    have hemb_nu_smooth : ContDiff ℝ (⊤ : ℕ∞) emb_nu :=
      ((hp_nu_smooth eps).comp contDiff_fst).prodMk contDiff_snd
    obtain ⟨gk, hgk_c1, hgk_0, hgk_γ', hgk_rhs⟩ := exists_c1_picard_param_deriv
      isOpen_Ioo h0_U_eps (hS_open.preimage hemb_nu_smooth.continuous)
      (hV₂_smooth.comp hemb_nu_smooth.contDiffOn fun _ hq ↦ hq)
      (hγ_smooth.comp (hp_nu_smooth eps).contDiffOn hp_nu_W)
      (fun nu hnu τ ↦ (hγ_prop (p_nu eps nu) (hp_nu_W nu hnu)).1 τ)
      (z₀ := z₀) (fun nu hnu ⟨t, ht⟩ ↦ by
        dsimp only [Function.comp_apply]
        rw [← hzCurve_eq (p_nu eps nu) (hp_nu_W nu hnu) t ht])
    let g_poly : ℝ → ℝ := fun t ↦ lam ^ 2 * (lam * t) - 3 * lam * (lam * t) ^ 2 + 2 * (lam * t) ^ 3
    let g_eps : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
      L (g_poly t • EuclideanSpace.single j₀' (1 : ℝ), gk t)
    have hg_eps_c1 : ContDiff ℝ 1 g_eps :=
      L.contDiff.comp (((by fun_prop : ContDiff ℝ 1 g_poly).smul contDiff_const).prodMk hgk_c1)
    have hg_poly_d : ∀ t : ℝ,
        HasDerivAt g_poly (lam * (lam ^ 2 - 6 * lam * (lam * t) + 6 * (lam * t) ^ 2)) t := by
      intro t
      have hl : HasDerivAt (fun r : ℝ ↦ lam * r) lam t := by
        simpa using (hasDerivAt_id t).const_mul lam
      exact ((((hl.const_mul (lam ^ 2)).sub ((hl.pow 2).const_mul (3 * lam))).add
        ((hl.pow 3).const_mul 2))).congr_deriv (by push_cast; ring)
    have hg_eps_d : ∀ t : ℝ, HasDerivAt g_eps
        (L ((lam * (lam ^ 2 - 6 * lam * (lam * t) + 6 * (lam * t) ^ 2)) •
          EuclideanSpace.single j₀' (1 : ℝ), deriv gk t)) t := fun t ↦
      L.hasFDerivAt.comp_hasDerivAt t
        (((hg_poly_d t).smul_const _).prodMk ((hgk_c1.differentiable one_ne_zero t).hasDerivAt))
    let f_base := Γ (p_nu eps 0)
    obtain ⟨hsol0, _, hf_Fk⟩ := hΓ_sol (p_nu eps 0) (hp_nu_W 0 h0_U_eps)
    rcases (isPfaffSolutionCurve_iff _ _ _).mp hsol0 with ⟨hf_c1, hf_U, hf_pfaff⟩
    have hg_var : ∀ s ∈ Icc (0 : ℝ) 1,
        ∑ i : Fin n, pfaffianComponent ω i (f_base s) * deriv g_eps s i +
          ∑ i : Fin n, ∑ j : Fin n,
            partialDeriv (pfaffianComponent ω i) j (f_base s) * deriv f_base s i * g_eps s j = 0 :=
      fun s hs ↦ by
        let c : ℝ → EuclideanSpace ℝ (Fin n) := fun nu ↦
          L (buchdahlHoriz x₀' i₀' j₀' (p_nu eps nu) (lam * s), (γ (p_nu eps nu) ⟨s, hs⟩).2)
        let v : ℝ → EuclideanSpace ℝ (Fin n) := fun nu ↦
          L (lam • buchdahlHorizVel i₀' j₀' (p_nu eps nu) (lam * s),
            V₂ (p_nu eps nu, γ (p_nu eps nu) ⟨s, hs⟩))
        have hcd : HasDerivAt c (g_eps s) 0 := by
          have hdh : HasDerivAt (fun nu : ℝ ↦ buchdahlHoriz x₀' i₀' j₀' (p_nu eps nu) (lam * s))
              (g_poly s • EuclideanSpace.single j₀' (1 : ℝ)) 0 := by
            dsimp [buchdahlHoriz, p_nu]
            simpa [g_poly] using (((hasDerivAt_id (0 : ℝ)).mul_const (g_poly s)).smul_const
              (EuclideanSpace.single j₀' (1 : ℝ))).const_add
              (x₀' + (eps * (lam * (lam * s) - (lam * s) ^ 2)) •
                EuclideanSpace.single i₀' (1 : ℝ))
          exact L.hasFDerivAt.comp_hasDerivAt 0 (hdh.prodMk (hgk_γ' ⟨s, hs⟩).2)
        have hvd : HasDerivAt v (deriv g_eps s) 0 := by
          rw [(hg_eps_d s).deriv]
          have hdv1 : HasDerivAt (fun nu : ℝ ↦
              lam • buchdahlHorizVel i₀' j₀' (p_nu eps nu) (lam * s))
              ((lam * (lam ^ 2 - 6 * lam * (lam * s) + 6 * (lam * s) ^ 2)) •
                EuclideanSpace.single j₀' (1 : ℝ)) 0 := by
            have hdv0 := (((((hasDerivAt_id (0 : ℝ)).mul_const
              (lam ^ 2 - 6 * lam * (lam * s) + 6 * (lam * s) ^ 2)).smul_const
              (EuclideanSpace.single j₀' (1 : ℝ))).const_add
              (0 + (eps * (lam - 2 * (lam * s))) • EuclideanSpace.single i₀' (1 : ℝ))).const_smul
              lam)
            refine (hdv0.congr_of_eventuallyEq (Eventually.of_forall fun nu ↦ ?_)).congr_deriv ?_
            · dsimp [buchdahlHorizVel, p_nu]
            · simp [smul_smul]
          exact L.hasFDerivAt.comp_hasDerivAt 0 (hdv1.prodMk (hgk_rhs ⟨s, hs⟩))
        have hhoriz_ev : ∀ᶠ nu in 𝓝 (0 : ℝ), ω (c nu) (fun _ ↦ v nu) = 0 := by
          filter_upwards [isOpen_Ioo.mem_nhds h0_U_eps] with nu hnu
          have hc_eq : c nu = Γ (p_nu eps nu) s := by
            dsimp [c, Γ, p_nu]; rw [hzCurve_eq (p_nu eps nu) (hp_nu_W nu hnu) s hs]
          have hv_eq : v nu = deriv (Γ (p_nu eps nu)) s := by
            rw [(hΓ_d (p_nu eps nu) (hp_nu_W nu hnu) s).deriv, projIcc_of_mem zero_le_one hs]
          rw [hc_eq, hv_eq]
          exact ((isPfaffSolutionCurve_iff _ _ _).mp
            (hΓ_sol (p_nu eps nu) (hp_nu_W nu hnu)).1).2.2 s hs
        exact buchdahl_first_variation_at hω (hf_U s hs)
          (by dsimp [c, f_base, Γ, p_nu]; rw [hzCurve_eq _ (hp_nu_W 0 h0_U_eps) s hs]) hcd
          (by rw [(hΓ_d _ (hp_nu_W 0 h0_U_eps) s).deriv, projIcc_of_mem zero_le_one hs])
          hvd hhoriz_ev
    have hformula := buchdahl_variation_formula hω hf_c1 hg_eps_c1 hf_U hf_Fk
      (fun s hs ↦ by
        have h := hf_pfaff s hs
        rw [oneForm_apply_eq_sum_pfaffianComponent] at h
        exact h)
      (by simp [g_eps, g_poly, hgk_0]) hg_var ⟨zero_le_one, le_rfl⟩
    have hgk1 : g_eps 1 k = (γ_nu_deriv eps ⟨1, zero_le_one, le_rfl⟩).2 := by
      rw [coordSplitCLE_apply_eq, (hgk_γ' ⟨1, zero_le_one, le_rfl⟩).1]; rfl
    have hbnd : ∑ j ∈ Finset.univ.erase k, pfaffianComponent ω j (f_base 1) * g_eps 1 j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [coordSplitCLE_apply_ne k _ _ (Finset.ne_of_mem_erase hj),
          show g_poly 1 = 0 by dsimp [g_poly]; ring]
        simp
    rw [hgk1, hbnd, mul_zero, zero_add,
      show Γ (p_nu eps 0) 1 = x₀ from hΓ_symm eps heps_abs] at hformula
    have hg_j : ∀ (s : ℝ) {j : Fin n} (hjk : j ≠ k),
        g_eps s j = if j = j₀ then lam ^ 3 * s * (1 - s) * (1 - 2 * s) else 0 := fun s j hjk ↦ by
      rw [coordSplitCLE_apply_ne k _ _ hjk]; dsimp [g_poly, j₀']
      by_cases hjj₀ : j = j₀
      · subst hjj₀; simp [Pi.single_eq_same]; ring
      · simp [hjj₀]
    have hsum_ij : (∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k,
          ∫ s in (0 : ℝ)..1,
            (buchdahlIntegratingFactor ω k f_base s * deriv f_base s i * g_eps s j /
              pfaffianComponent ω k (f_base s)) * clairautTerm ω i j k (f_base s)) =
        eps * ∫ s in (0 : ℝ)..1,
          (buchdahlIntegratingFactor ω k f_base s *
            (lam ^ 5 * s * (1 - s) * (1 - 2 * s) ^ 2) /
            pfaffianComponent ω k (f_base s)) * clairautTerm ω i₀ j₀ k (f_base s) := by
      have hi₀_m : i₀ ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hi₀k, Finset.mem_univ _⟩
      have hj₀_m : j₀ ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hj₀k, Finset.mem_univ _⟩
      rw [Finset.sum_eq_single i₀, Finset.sum_eq_single j₀]
      · rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [hdf_eps eps (hp_nu_W 0 h0_U_eps) s hi₀k, hg_j s hj₀k]
        simp only [↓reduceIte]; ring
      · intro j hj hjj₀
        have h0 : ∀ s : ℝ, g_eps s j = 0 := fun s ↦ by
          rw [hg_j s (Finset.ne_of_mem_erase hj)]
          simp [hjj₀]
        simp [h0]
      · exact fun h ↦ absurd hj₀_m h
      · intro i hi hii₀
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have h0 : ∀ s : ℝ, deriv f_base s i = 0 := fun s ↦ by
          rw [hdf_eps eps (hp_nu_W 0 h0_U_eps) s (Finset.ne_of_mem_erase hi)]
          simp [hii₀]
        simp [h0]
      · exact fun h ↦ absurd hi₀_m h
    dsimp only [f_base] at hsum_ij
    rw [hsum_ij] at hformula; dsimp [K_int] at hformula ⊢; linarith
  have hf0_const : ∀ s : ℝ, Γ (p_nu 0 0) s = x₀ := fun s ↦ by
    have hz0 : zCurve (p_nu 0 0) s = z₀ := by simp [zCurve, V₂, buchdahlHorizVel, p_nu]
    dsimp [Γ, p_nu, buchdahlHoriz]; rw [hz0]; simpa using hLx₀
  have hK0_ne : K_int 0 ≠ 0 := by
    have hη0 : ∀ s : ℝ, buchdahlIntegratingFactor ω k (Γ (p_nu 0 0)) s = 1 := fun s ↦ by
      have hd0 : deriv (Γ (p_nu 0 0)) = fun _ ↦ 0 := by
        rw [show Γ (p_nu 0 0) = fun _ ↦ x₀ from funext hf0_const]; ext; simp [deriv_const]
      simp [buchdahlIntegratingFactor, hd0]
    have hval : K_int 0 =
        (clairautTerm ω i₀ j₀ k x₀ / (pfaffianComponent ω k x₀) ^ 2) * lam ^ 5 * (1 / 30) := by
      dsimp [K_int]; simp_rw [hη0, hf0_const, one_mul]
      have hc : (∫ s in (0 : ℝ)..1, (lam ^ 5 * s * (1 - s) * (1 - 2 * s) ^ 2 /
            pfaffianComponent ω k x₀) * clairautTerm ω i₀ j₀ k x₀) =
          (lam ^ 5 * clairautTerm ω i₀ j₀ k x₀ / pfaffianComponent ω k x₀) *
            ∫ s in (0 : ℝ)..1, s * (1 - s) * (1 - 2 * s) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hc, integral_buchdahl_polynomial]; field_simp [hFk₀]
    rw [hval]
    exact mul_ne_zero (mul_ne_zero (div_ne_zero hR₀ (pow_ne_zero 2 hFk₀))
      (pow_ne_zero 5 hlam_ne)) (by norm_num)
  have hK_contAt : ContinuousAt K_int 0 := by
    let X_sub := Icc (-(r₀ / 4)) (r₀ / 4)
    have hX_W : ∀ x : X_sub, p_nu x.1 0 ∈ W_raw := fun x ↦
      (hr₀_sub (hmem_ball 0 x.1 0 (by simp; linarith)
        (abs_lt.mpr ⟨by linarith [x.2.1], by linarith [x.2.2]⟩) (by simp; linarith))).1
    let X_pt : X_sub → ℝ → EuclideanSpace ℝ (Fin n) := fun x s ↦
      pt (p_nu x.1 0, γ (p_nu x.1 0) (projIcc 0 1 zero_le_one s))
    have hX_mem : ∀ (x : X_sub) (s : ℝ), X_pt x s ∈ U₀ := fun x s ↦
      (hγ_prop (p_nu x.1 0) (hX_W x)).1 _
    have hp_c : Continuous fun x : X_sub ↦ p_nu x.1 0 := by dsimp [p_nu]; fun_prop
    have hX_cont : Continuous (Function.uncurry X_pt) :=
      hpt_smooth.continuous.comp ((hp_c.comp continuous_fst).prodMk
        ((continuous_eval (F := C(Icc (0 : ℝ) 1, ℝ × ℝ)) (X := Icc (0 : ℝ) 1)
          (Y := ℝ × ℝ)).comp (((hγ_smooth.continuousOn.comp_continuous hp_c hX_W).comp
          continuous_fst).prodMk
          ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp
            continuous_snd))))
    let Q_sub : X_sub → ℝ → ℝ := fun x r ↦
      (pfaffianComponent ω k (X_pt x r))⁻¹ *
        ((partialDeriv (pfaffianComponent ω i₀) k (X_pt x r) -
          partialDeriv (pfaffianComponent ω k) i₀ (X_pt x r)) *
          (x.1 * lam ^ 2 * (1 - 2 * r)))
    have hQ_cont : Continuous (Function.uncurry Q_sub) :=
      (((hcomp k).continuousOn.comp_continuous hX_cont fun q ↦ (hX_mem q.1 q.2).1).inv₀
        fun q ↦ (hX_mem q.1 q.2).2).mul
        ((((continuousOn_partialDeriv hU (hcomp i₀) k).comp_continuous hX_cont
          fun q ↦ (hX_mem q.1 q.2).1).sub
          ((continuousOn_partialDeriv hU (hcomp k) i₀).comp_continuous hX_cont
            fun q ↦ (hX_mem q.1 q.2).1)).mul (by fun_prop))
    let η_sub : X_sub → ℝ → ℝ := fun x s ↦ Real.exp (∫ r in (0 : ℝ)..s, Q_sub x r)
    have hη_cont : Continuous (Function.uncurry η_sub) :=
      Real.continuous_exp.comp
        (intervalIntegral.continuous_parametric_primitive_of_continuous hQ_cont)
    have hη_eq : ∀ (x : X_sub) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
        η_sub x s = buchdahlIntegratingFactor ω k (Γ (p_nu x.1 0)) s := fun x {s} hs ↦ by
      dsimp [η_sub, buchdahlIntegratingFactor]; congr 1
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hs.1] at hr
      have hr01 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans hs.2⟩
      have hX_eq : X_pt x r = Γ (p_nu x.1 0) r := by
        dsimp [X_pt]; rw [projIcc_of_mem zero_le_one hr01, hΓ_pt _ (hX_W x) r hr01]
      dsimp [Q_sub]; rw [hX_eq]; congr 1; symm
      rw [Finset.sum_eq_single i₀]
      · rw [hdf_eps x.1 (hX_W x) r hi₀k]; simp only [↓reduceIte]
      · intro i hi hii₀
        rw [hdf_eps x.1 (hX_W x) r (Finset.ne_of_mem_erase hi)]; simp [hii₀]
      · exact fun h ↦ absurd (Finset.mem_erase.mpr ⟨hi₀k, Finset.mem_univ _⟩) h
    let M_sub : X_sub → ℝ → ℝ := fun x s ↦
      (η_sub x s * (lam ^ 5 * s * (1 - s) * (1 - 2 * s) ^ 2) /
        pfaffianComponent ω k (X_pt x s)) * clairautTerm ω i₀ j₀ k (X_pt x s)
    have hM_cont : Continuous (Function.uncurry M_sub) :=
      (((hη_cont.mul (by fun_prop)).div
        ((hcomp k).continuousOn.comp_continuous hX_cont fun q ↦ (hX_mem q.1 q.2).1)
        fun q ↦ (hX_mem q.1 q.2).2).mul
        ((continuousOn_clairautTerm hω i₀ j₀ k).comp_continuous hX_cont
          fun q ↦ (hX_mem q.1 q.2).1))
    have hK_sub_cont : Continuous (fun x : X_sub ↦ K_int x.1) := by
      have heq : (fun x : X_sub ↦ K_int x.1) = fun x ↦
          (η_sub x 1 * pfaffianComponent ω k x₀)⁻¹ * ∫ s in (0 : ℝ)..1, M_sub x s := by
        ext x; dsimp [K_int]; rw [hη_eq x ⟨zero_le_one, le_rfl⟩]; congr 1
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le zero_le_one] at hs
        have hX_eq : X_pt x s = Γ (p_nu x.1 0) s := by
          dsimp [X_pt]; rw [projIcc_of_mem zero_le_one hs, hΓ_pt _ (hX_W x) s hs]
        dsimp [M_sub]; rw [hη_eq x hs, hX_eq]
      rw [heq]
      exact (((hη_cont.comp (Continuous.prodMk_left 1)).mul continuous_const).inv₀
        fun _ ↦ mul_ne_zero (Real.exp_ne_zero _) hFk₀).mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hM_cont 0 1)
    exact (continuousOn_iff_continuous_domRestrict.mpr hK_sub_cont).continuousAt
      (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨δ_e, hδ_e_pos, hδ_e_ne⟩ := Metric.mem_nhds_iff.mp (hK_contAt.eventually_ne hK0_ne)
  let eps₀ : ℝ := min (r₀ / 8) (δ_e / 2)
  have heps₀_pos : 0 < eps₀ := lt_min (by linarith) (by linarith)
  have heps₀_r2 : |eps₀| < r₀ / 2 := by
    rw [abs_of_pos heps₀_pos]; linarith [min_le_left (r₀ / 8) (δ_e / 2)]
  have hg1_ne : (γ_nu_deriv eps₀ ⟨1, zero_le_one, le_rfl⟩).2 ≠ 0 := by
    rw [hg_k_formula eps₀ (abs_lt.mp heps₀_r2)]
    refine mul_ne_zero (ne_of_gt heps₀_pos) (hδ_e_ne ?_)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos heps₀_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  -- Step 8: Inverse Function Theorem on the endpoint map `(u, nu) ↦ Γ (lam, u, eps₀, nu) 1`
  let E_dom : Set (EuclideanSpace ℝ {m : Fin n // m ≠ k} × ℝ) :=
    Metric.ball 0 (r₀ / 2) ×ˢ Metric.ball (0 : ℝ) (r₀ / 2)
  have hE_dom_open : IsOpen E_dom := Metric.isOpen_ball.prod Metric.isOpen_ball
  have h0_E_dom : ((0 : EuclideanSpace ℝ {m : Fin n // m ≠ k}), (0 : ℝ)) ∈ E_dom :=
    ⟨Metric.mem_ball_self (by linarith), Metric.mem_ball_self (by linarith)⟩
  let emb : EuclideanSpace ℝ {m : Fin n // m ≠ k} × ℝ → BuchdahlParam n k :=
    fun q ↦ (lam, q.1, eps₀, q.2)
  have hemb_smooth : ContDiff ℝ (⊤ : ℕ∞) emb := by unfold emb; fun_prop
  have hE_dom_W : ∀ q ∈ E_dom, emb q ∈ W_raw := fun q hq ↦
    (hr₀_sub (hmem_ball q.1 eps₀ q.2 (by simpa using hq.1) heps₀_r2
      (by simpa [Real.dist_eq] using hq.2))).1
  let ev1 : C(Icc (0 : ℝ) 1, ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousMap.evalCLM ℝ ⟨1, zero_le_one, le_rfl⟩)
  let φ₂ := fun q ↦ ev1 (γ (emb q))
  have hφ₂_at : ContDiffAt ℝ (⊤ : ℕ∞) φ₂ (0, 0) :=
    (ev1.contDiff.comp_contDiffOn
      (hγ_smooth.comp hemb_smooth.contDiffOn hE_dom_W)).contDiffAt (hE_dom_open.mem_nhds h0_E_dom)
  let Dφ₂ := fderiv ℝ φ₂ (0, 0)
  have hφ₂_fd : HasFDerivAt φ₂ Dφ₂ (0, 0) := (hφ₂_at.differentiableAt (by simp)).hasFDerivAt
  have hDφ₂_ne : Dφ₂ (0, 1) ≠ 0 := by
    have hd1 : HasDerivAt (fun nu : ℝ ↦ φ₂ (0, nu)) (Dφ₂ (0, 1)) 0 :=
      hφ₂_fd.comp_hasDerivAt 0 ((hasDerivAt_const (0 : ℝ) 0).prodMk (hasDerivAt_id (0 : ℝ)))
    have hγ_c : ContDiffOn ℝ (⊤ : ℕ∞) (fun nu ↦ γ (p_nu eps₀ nu)) U_eps :=
      hγ_smooth.comp (hp_nu_smooth eps₀).contDiffOn fun nu hnu ↦
        (hr₀_sub (hmem_ball 0 eps₀ nu (by simp; linarith) heps₀_r2 (abs_lt.mpr hnu))).1
    have hd2 : HasDerivAt (fun nu : ℝ ↦ φ₂ (0, nu))
        ((γ_nu_deriv eps₀ ⟨1, zero_le_one, le_rfl⟩).2) 0 :=
      ev1.hasFDerivAt.comp_hasDerivAt 0
        (((hγ_c.contDiffAt (isOpen_Ioo.mem_nhds h0_U_eps)).differentiableAt (by simp)).hasDerivAt)
    rwa [hd1.unique hd2]
  let E_smooth := fun q : EuclideanSpace ℝ {m : Fin n // m ≠ k} × ℝ ↦ L (x₀' + lam • q.1, φ₂ q)
  let E_map := fun q : EuclideanSpace ℝ {m : Fin n // m ≠ k} × ℝ ↦ Γ (emb q) 1
  have hE_ev : E_map =ᶠ[𝓝 (0, 0)] E_smooth := by
    filter_upwards [hE_dom_open.mem_nhds h0_E_dom] with q hq
    dsimp [E_map, E_smooth, Γ, emb, φ₂, ev1]
    rw [hzCurve_eq (emb q) (hE_dom_W q hq) 1 ⟨zero_le_one, le_rfl⟩]; congr 2
    dsimp [buchdahlHoriz, emb]
    rw [show lam * (lam * 1) - (lam * 1) ^ 2 = 0 by ring,
      show lam ^ 2 * (lam * 1) - 3 * lam * (lam * 1) ^ 2 + 2 * (lam * 1) ^ 3 = 0 by ring]
    simp
  have hE_smooth_at : ContDiffAt ℝ (⊤ : ℕ∞) E_smooth (0, 0) :=
    L.contDiff.contDiffAt.comp (0, 0)
      (((contDiffAt_const (c := x₀')).add
        ((contDiffAt_const (c := lam)).smul contDiffAt_fst)).prodMk hφ₂_at)
  have hE_at : ContDiffAt ℝ (⊤ : ℕ∞) E_map (0, 0) :=
    hE_smooth_at.congr_of_eventuallyEq hE_ev
  let eCLE := (triangularCLE lam Dφ₂ hlam_ne hDφ₂_ne).trans L
  have hE_fd : HasFDerivAt E_map (eCLE : _ →L[ℝ] EuclideanSpace ℝ (Fin n)) (0, 0) := by
    have hd1 : HasFDerivAt (fun q : EuclideanSpace ℝ {m : Fin n // m ≠ k} × ℝ ↦ x₀' + lam • q.1)
        (lam • ContinuousLinearMap.fst ℝ _ ℝ) (0, 0) := by
      simpa using ((ContinuousLinearMap.fst ℝ _ ℝ).hasFDerivAt.const_smul lam).const_add x₀'
    have hds := L.hasFDerivAt.comp (0, 0) (hd1.prodMk hφ₂_fd)
    have hclm : L.toContinuousLinearMap.comp ((lam • ContinuousLinearMap.fst ℝ _ ℝ).prod Dφ₂) =
        (eCLE : _ →L[ℝ] EuclideanSpace ℝ (Fin n)) := by
      apply ContinuousLinearMap.ext
      intro q
      simp [eCLE, triangularCLE]
    exact (hclm ▸ hds).congr_of_eventuallyEq hE_ev
  let heo := hE_at.toOpenPartialHomeomorph E_map hE_fd (by simp)
  have hE0 : E_map (0, 0) = x₀ := hΓ_symm eps₀ heps₀_r2
  have hcoe : (heo : _ → EuclideanSpace ℝ (Fin n)) = E_map :=
    hE_at.toOpenPartialHomeomorph_coe hE_fd (by simp)
  have hx₀_V : x₀ ∈ heo.target ∩ heo.symm ⁻¹' E_dom := by
    refine ⟨hE0 ▸ hE_at.image_mem_toOpenPartialHomeomorph_target hE_fd (by simp), ?_⟩
    have hlinv := heo.left_inv (hE_at.mem_toOpenPartialHomeomorph_source hE_fd (by simp))
    rw [hcoe, hE0] at hlinv; simpa [hlinv] using h0_E_dom
  obtain ⟨δ, hδ_pos, hball_V⟩ :=
    Metric.isOpen_iff.mp (heo.isOpen_inter_preimage_symm hE_dom_open) x₀ hx₀_V
  refine ⟨δ, hδ_pos, fun q hq ↦ ?_⟩
  rcases hball_V hq with ⟨hq_tgt, hq_dom⟩
  obtain ⟨hsol, h0, _⟩ := hΓ_sol (emb (heo.symm q)) (hE_dom_W (heo.symm q) hq_dom)
  exact (isPfaffReachable_iff _ _ _ _).mpr
    ⟨Γ (emb (heo.symm q)), hsol, h0, by
      change E_map (heo.symm q) = q
      rw [← hcoe]
      exact heo.right_inv hq_tgt⟩

end Papers.arxiv_2110_08337
