module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ege Coban, Ilmar Gahramanov, Dilara Kosva,
   "Variational symmetries of Lagrangian systems with higher-order derivatives",
   arXiv:2112.13440 (v2), https://arxiv.org/abs/2112.13440, DOI:
   https://doi.org/10.1140/epjp/s13360-023-04241-5. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Papers.arxiv_2112_13440.Prolongation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Infinitesimal Variational Symmetry Conditions and Action Invariance

Infinitesimal variational symmetry conditions for $N$-th order and second-order Lagrangians,
together with their derivation by differentiating the transformed action density equality
with respect to the group parameter at `s = 0`.

## Main declarations

* `Papers.arxiv_2112_13440.variationalSymmetryLHS`,
  `Papers.arxiv_2112_13440.variationalSymmetryLHS2`,
  `Papers.arxiv_2112_13440.variationalSymmetryLHS2_eq_high`,
  `Papers.arxiv_2112_13440.VariationalSymmetryCondHigh`,
  `Papers.arxiv_2112_13440.VariationalSymmetryCond2`,
  `Papers.arxiv_2112_13440.variationalSymmetryCond2_iff_high`,
  `Papers.arxiv_2112_13440.variationalSymmetry_of_actionInvariance`.

## Source correspondence

Read against `varsym.tex` (`arXiv:2112.13440v2`):

* Section 2 (lines 90–106): action invariance  (line 92), variational
  symmetry condition  (line 96), and gauge function (line 105).
* Section 5 (lines 467–470): generalized $N$-th order variational symmetry condition
   (line 469).

## Formalization Notes

None in the general variational symmetry conditions of Sections 2 and 5.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2112_13440

/-! ### 1. Variational Symmetry Condition and Action-Invariance Derivation -/

section VariationalSymmetry

/-- Left-hand side of the $N$-th order infinitesimal variational symmetry equation:
`∑ i, ∑ k = 0..N, (∂L / ∂x_i^{(k)}) * prolongationHigh k + (∂L / ∂t) * ζ + L * dζ/dt`. -/
noncomputable def variationalSymmetryLHS (N : ℕ) {n : ℕ}
    (L : (Fin (N + 1) → Fin n → ℝ) → ℝ → ℝ)
    (η : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (ζ : (Fin n → ℝ) → ℝ → ℝ)
    (x : ℝ → (Fin n → ℝ)) (t : ℝ) : ℝ :=
  (∑ i : Fin n, ∑ k : Fin (N + 1),
      jetPartial L k i (jetVec N x t) t * prolongationHigh (k : ℕ) η ζ x t i) +
    timePartial L (jetVec N x t) t * ζ (x t) t +
    L (jetVec N x t) t * deriv (fun s ↦ ζ (x s) s) t

/-- Definitional unfolding of `variationalSymmetryLHS`. -/
theorem variationalSymmetryLHS_def (N : ℕ) {n : ℕ}
    (L : (Fin (N + 1) → Fin n → ℝ) → ℝ → ℝ)
    (η : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (ζ : (Fin n → ℝ) → ℝ → ℝ)
    (x : ℝ → (Fin n → ℝ)) (t : ℝ) :
    variationalSymmetryLHS N L η ζ x t =
      (∑ i : Fin n, ∑ k : Fin (N + 1),
          jetPartial L k i (jetVec N x t) t * prolongationHigh (k : ℕ) η ζ x t i) +
        timePartial L (jetVec N x t) t * ζ (x t) t +
        L (jetVec N x t) t * deriv (fun s ↦ ζ (x s) s) t := (rfl)

/-- Explicit second-order left-hand side (`N = 2`, eq. `(96)`):
`∑ i, [(∂L/∂x_i) η_i + (∂L/∂x'_i)(η'_i - x'_i ζ') + (∂L/∂x''_i)(η''_i - 2 x''_i ζ' - x'_i ζ'')]
+ (∂L/∂t) ζ + L ζ'`. -/
noncomputable def variationalSymmetryLHS2 {n : ℕ}
    (L : (Fin 3 → Fin n → ℝ) → ℝ → ℝ)
    (η : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (ζ : (Fin n → ℝ) → ℝ → ℝ)
    (x : ℝ → (Fin n → ℝ)) (t : ℝ) : ℝ :=
  (∑ i : Fin n,
    (jetPartial L 0 i (jetVec 2 x t) t * η (x t) t i +
      jetPartial L 1 i (jetVec 2 x t) t *
        (deriv (fun s ↦ η (x s) s i) t -
          deriv (fun s ↦ x s i) t * deriv (fun s ↦ ζ (x s) s) t) +
      jetPartial L 2 i (jetVec 2 x t) t *
        (iteratedDeriv 2 (fun s ↦ η (x s) s i) t -
          2 * iteratedDeriv 2 (fun s ↦ x s i) t * deriv (fun s ↦ ζ (x s) s) t -
          deriv (fun s ↦ x s i) t * iteratedDeriv 2 (fun s ↦ ζ (x s) s) t))) +
    timePartial L (jetVec 2 x t) t * ζ (x t) t +
    L (jetVec 2 x t) t * deriv (fun s ↦ ζ (x s) s) t

/-- Definitional unfolding of `variationalSymmetryLHS2`. -/
theorem variationalSymmetryLHS2_def {n : ℕ}
    (L : (Fin 3 → Fin n → ℝ) → ℝ → ℝ)
    (η : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (ζ : (Fin n → ℝ) → ℝ → ℝ)
    (x : ℝ → (Fin n → ℝ)) (t : ℝ) :
    variationalSymmetryLHS2 L η ζ x t =
      (∑ i : Fin n,
        (jetPartial L 0 i (jetVec 2 x t) t * η (x t) t i +
          jetPartial L 1 i (jetVec 2 x t) t *
            (deriv (fun s ↦ η (x s) s i) t -
              deriv (fun s ↦ x s i) t * deriv (fun s ↦ ζ (x s) s) t) +
          jetPartial L 2 i (jetVec 2 x t) t *
            (iteratedDeriv 2 (fun s ↦ η (x s) s i) t -
              2 * iteratedDeriv 2 (fun s ↦ x s i) t * deriv (fun s ↦ ζ (x s) s) t -
              deriv (fun s ↦ x s i) t * iteratedDeriv 2 (fun s ↦ ζ (x s) s) t))) +
        timePartial L (jetVec 2 x t) t * ζ (x t) t +
        L (jetVec 2 x t) t * deriv (fun s ↦ ζ (x s) s) t := (rfl)

/-- Under `C²` regularity of `η, ζ` and `C³` regularity of `x`, `variationalSymmetryLHS2` equals
`variationalSymmetryLHS 2`. -/
theorem variationalSymmetryLHS2_eq_high {n : ℕ}
    {L : (Fin 3 → Fin n → ℝ) → ℝ → ℝ}
    {η : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {ζ : (Fin n → ℝ) → ℝ → ℝ}
    {x : ℝ → (Fin n → ℝ)} {t : ℝ}
    (hη : ContDiffAt ℝ 2 (Function.uncurry (fun q s ↦ η q s)) (x t, t))
    (hζ : ContDiffAt ℝ 2 (Function.uncurry ζ) (x t, t))
    (hx : ContDiffAt ℝ 3 x t) :
    variationalSymmetryLHS2 L η ζ x t = variationalSymmetryLHS 2 L η ζ x t := by
  rw [variationalSymmetryLHS2_def, variationalSymmetryLHS_def]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, prolongationHigh_zero,
    prolongation1_eq (hη.of_le one_le_two) (hζ.of_le one_le_two) (hx.of_le (by norm_num)) i,
    prolongation2_eq hη hζ hx i]

/-- The $N$-th order variational symmetry condition for `(L, η, ζ, G)` along `x` on `I ⊆ ℝ`. -/
def VariationalSymmetryCondHigh (N : ℕ) {n : ℕ}
    (L : (Fin (N + 1) → Fin n → ℝ) → ℝ → ℝ)
    (η : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (ζ : (Fin n → ℝ) → ℝ → ℝ)
    (G : (Fin N → Fin n → ℝ) → ℝ → ℝ) (I : Set ℝ) (x : ℝ → (Fin n → ℝ)) : Prop :=
  ∀ t ∈ I, variationalSymmetryLHS N L η ζ x t = deriv (fun s ↦ G (jetTrunc N (jetVec N x s)) s) t

/-- Characterization of `VariationalSymmetryCondHigh`. -/
@[simp]
theorem variationalSymmetryCondHigh_iff (N : ℕ) {n : ℕ}
    (L : (Fin (N + 1) → Fin n → ℝ) → ℝ → ℝ)
    (η : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (ζ : (Fin n → ℝ) → ℝ → ℝ)
    (G : (Fin N → Fin n → ℝ) → ℝ → ℝ) (I : Set ℝ) (x : ℝ → (Fin n → ℝ)) :
    VariationalSymmetryCondHigh N L η ζ G I x ↔
      ∀ t ∈ I, variationalSymmetryLHS N L η ζ x t =
        deriv (fun s ↦ G (jetTrunc N (jetVec N x s)) s) t := Iff.rfl

/-- The explicit second-order variational symmetry condition (`N = 2`, eq. `(96)`). -/
def VariationalSymmetryCond2 {n : ℕ}
    (L : (Fin 3 → Fin n → ℝ) → ℝ → ℝ)
    (η : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (ζ : (Fin n → ℝ) → ℝ → ℝ)
    (G : (Fin 2 → Fin n → ℝ) → ℝ → ℝ) (I : Set ℝ) (x : ℝ → (Fin n → ℝ)) : Prop :=
  ∀ t ∈ I, variationalSymmetryLHS2 L η ζ x t = deriv (fun s ↦ G (jetTrunc 2 (jetVec 2 x s)) s) t

/-- Characterization of `VariationalSymmetryCond2`. -/
@[simp]
theorem variationalSymmetryCond2_iff {n : ℕ}
    (L : (Fin 3 → Fin n → ℝ) → ℝ → ℝ)
    (η : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (ζ : (Fin n → ℝ) → ℝ → ℝ)
    (G : (Fin 2 → Fin n → ℝ) → ℝ → ℝ) (I : Set ℝ) (x : ℝ → (Fin n → ℝ)) :
    VariationalSymmetryCond2 L η ζ G I x ↔
      ∀ t ∈ I, variationalSymmetryLHS2 L η ζ x t =
        deriv (fun s ↦ G (jetTrunc 2 (jetVec 2 x s)) s) t := Iff.rfl

/-- Equivalence between `VariationalSymmetryCond2` and `VariationalSymmetryCondHigh 2`. -/
theorem variationalSymmetryCond2_iff_high {n : ℕ}
    {L : (Fin 3 → Fin n → ℝ) → ℝ → ℝ}
    {η : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {ζ : (Fin n → ℝ) → ℝ → ℝ}
    {G : (Fin 2 → Fin n → ℝ) → ℝ → ℝ} {I : Set ℝ} {x : ℝ → (Fin n → ℝ)}
    (hη : ∀ t ∈ I, ContDiffAt ℝ 2 (Function.uncurry (fun q s ↦ η q s)) (x t, t))
    (hζ : ∀ t ∈ I, ContDiffAt ℝ 2 (Function.uncurry ζ) (x t, t))
    (hx : ∀ t ∈ I, ContDiffAt ℝ 3 x t) :
    VariationalSymmetryCond2 L η ζ G I x ↔ VariationalSymmetryCondHigh 2 L η ζ G I x := by
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · rw [← variationalSymmetryLHS2_eq_high (hη t ht) (hζ t ht) (hx t ht)]
    exact h t ht
  · rw [variationalSymmetryLHS2_eq_high (hη t ht) (hζ t ht) (hx t ht)]
    exact h t ht

/-- **Action-invariance derivation of the $N$-th order variational symmetry condition**:
differentiating the transformed action density equality
`L(J'(s, u), T(s, u)) * ∂_u T(s, u) = L(jetVec N x u, u) + d/du F(jetTrunc N (jetVec N x u), u, s)`
with respect to the group parameter `s` at `s = 0` yields `variationalSymmetryLHS = dG/dt`, where
`G(J', u) = ∂_s F(J', u, 0)`. -/
theorem variationalSymmetry_of_actionInvariance {N n : ℕ}
    {L : (Fin (N + 1) → Fin n → ℝ) → ℝ → ℝ}
    {X : ℝ → ℝ → (Fin n → ℝ)} {T : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hX : ContDiffOn ℝ ((N + 2 : ℕ) : WithTop ℕ∞) (Function.uncurry X) Ω)
    (hT : ContDiffOn ℝ ((N + 2 : ℕ) : WithTop ℕ∞) (Function.uncurry T) Ω)
    (hTne : ∀ p ∈ Ω, partialSnd (Function.uncurry T) p ≠ 0)
    {η : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {ζ : (Fin n → ℝ) → ℝ → ℝ}
    {x : ℝ → (Fin n → ℝ)} {t : ℝ} (h0t : (0, t) ∈ Ω)
    (hX0 : ∀ᶠ u in 𝓝 t, X 0 u = x u) (hT0 : ∀ᶠ u in 𝓝 t, T 0 u = u)
    (hdX : ∀ᶠ u in 𝓝 t, partialFst (Function.uncurry X) (0, u) = η (x u) u)
    (hdT : ∀ᶠ u in 𝓝 t, partialFst (Function.uncurry T) (0, u) = ζ (x u) u)
    {DL : (Fin (N + 1) → Fin n → ℝ) × ℝ →L[ℝ] ℝ}
    (hL : HasFDerivAt (Function.uncurry L) DL (jetVec N x t, t))
    {F : (Fin N → Fin n → ℝ) → ℝ → ℝ → ℝ} {G : (Fin N → Fin n → ℝ) → ℝ → ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : ((Fin N → Fin n → ℝ) × ℝ) × ℝ ↦ F p.1.1 p.1.2 p.2)
      ((jetTrunc N (jetVec N x t), t), 0))
    (hG : ∀ J' u, G J' u = deriv (fun s ↦ F J' u s) 0)
    (hinv : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, t),
      L (fun k ↦ reparamIteratedDeriv (k : ℕ) X T p.1 p.2) (T p.1 p.2) *
        partialSnd (Function.uncurry T) p =
      L (jetVec N x p.2) p.2 + deriv (fun u ↦ F (jetTrunc N (jetVec N x u)) u p.1) p.2) :
    variationalSymmetryLHS N L η ζ x t = deriv (fun u ↦ G (jetTrunc N (jetVec N x u)) u) t := by
  have hx_cd : ContDiffAt ℝ ((N + 2 : ℕ) : WithTop ℕ∞) x t :=
    ((hX.contDiffAt (hΩ.mem_nhds h0t)).comp₂ contDiffAt_const contDiffAt_id).congr_of_eventuallyEq
      (hX0.mono fun _ h ↦ h.symm)
  have hζ_cd : ContDiffAt ℝ 1 (fun u ↦ ζ (x u) u) t := by
    have hFT : ContDiffOn ℝ ((N + 1 : ℕ) : WithTop ℕ∞) (partialFst (Function.uncurry T)) Ω :=
      hT.partialFst hΩ
    have hFT1 : ContDiffOn ℝ 1 (partialFst (Function.uncurry T)) Ω :=
      hFT.of_le (by exact_mod_cast (by omega : 1 ≤ N + 1))
    exact ((hFT1.contDiffAt (hΩ.mem_nhds h0t)).comp₂
      contDiffAt_const contDiffAt_id).congr_of_eventuallyEq (hdT.mono fun _ h ↦ h.symm)
  have hJ'_d : HasDerivAt (fun s (k : Fin (N + 1)) ↦ reparamIteratedDeriv (k : ℕ) X T s t)
      (fun k i ↦ prolongationHigh (k : ℕ) η ζ x t i) 0 := by
    refine hasDerivAt_pi.2 fun k ↦ hasDerivAt_pi.2 fun i ↦ ?_
    have hk2 : ((k : ℕ) + 2 : WithTop ℕ∞) ≤ ((N + 2 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast Nat.add_le_add_right (Nat.le_of_lt_succ k.isLt) 2
    exact hasDerivAt_s_reparamIteratedDeriv (k : ℕ) hΩ (hX.of_le hk2) (hT.of_le hk2) hTne
      h0t hX0 hT0 hdX hdT i
  have hT_d : HasDerivAt (fun s ↦ T s t) (ζ (x t) t) 0 := by
    have hT_fst : DifferentiableAt ℝ (fun s ↦ T s t) 0 :=
      (hT.of_le (by exact_mod_cast (by omega : 1 ≤ N + 2))).differentiableAt_fst hΩ le_rfl h0t
    have heq : deriv (fun s ↦ T s t) 0 = ζ (x t) t := by
      simpa [partialFst_def] using mem_of_mem_nhds hdT
    exact heq ▸ hT_fst.hasDerivAt
  have hJ0 : (fun (k : Fin (N + 1)) ↦ reparamIteratedDeriv (k : ℕ) X T 0 t) = jetVec N x t := by
    ext k i
    have h0 := mem_of_mem_nhds (reparamIteratedDeriv_at_zero (k : ℕ)
      (hx_cd.of_le (by exact_mod_cast (by omega : (k : ℕ) + 1 ≤ N + 2))) hX0 hT0)
    rw [jetVec_apply]
    exact congrFun h0 i
  have hT0_t : T 0 t = t := mem_of_mem_nhds hT0
  have hL_comp : HasDerivAt
      (fun s ↦ L (fun (k : Fin (N + 1)) ↦ reparamIteratedDeriv (k : ℕ) X T s t) (T s t))
      (timePartial L (jetVec N x t) t * ζ (x t) t +
        ∑ k : Fin (N + 1), ∑ i : Fin n,
          jetPartial L k i (jetVec N x t) t * prolongationHigh (k : ℕ) η ζ x t i) 0 := by
    have hL' : HasFDerivAt (Function.uncurry L) DL
        ((fun (k : Fin (N + 1)) ↦ reparamIteratedDeriv (k : ℕ) X T 0 t), T 0 t) := by
      rw [hJ0, hT0_t]
      exact hL
    have hc := hL'.comp_hasDerivAt (f := fun s ↦
      ((fun (k : Fin (N + 1)) ↦ reparamIteratedDeriv (k : ℕ) X T s t), T s t)) 0
      (hJ'_d.prodMk hT_d)
    refine hc.congr_deriv ?_
    have hsplit : ((fun (k : Fin (N + 1)) (i : Fin n) ↦ prolongationHigh (k : ℕ) η ζ x t i),
        ζ (x t) t) = ζ (x t) t • ((0 : Fin (N + 1) → Fin n → ℝ), (1 : ℝ)) +
          ∑ k : Fin (N + 1), ∑ i : Fin n,
            prolongationHigh (k : ℕ) η ζ x t i • (basisJet k i, (0 : ℝ)) := by
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_mk, smul_zero, zero_add]
        ext k i
        simp only [Finset.sum_apply, Pi.smul_apply, basisJet_apply, smul_eq_mul]
        rw [Finset.sum_eq_single k
          (fun k' _ hk' ↦ Finset.sum_eq_zero fun i' _ ↦ by simp [hk'.symm])
          (fun hk ↦ absurd (Finset.mem_univ k) hk)]
        rw [Finset.sum_eq_single i
          (fun i' _ hi' ↦ by simp [hi'.symm])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]
        simp
      · simp [Prod.snd_sum]
    rw [hsplit, map_add, map_smul, smul_eq_mul, map_sum, hasFDerivAt_timePartial_eq hL, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, hasFDerivAt_jetPartial_eq hL k i, mul_comm]
  have hdT_snd : HasDerivAt (fun s ↦ partialSnd (Function.uncurry T) (s, t))
      (deriv (fun u ↦ ζ (x u) u) t) 0 := by
    have hT2 : ContDiffOn ℝ 2 (Function.uncurry T) Ω :=
      hT.of_le (by exact_mod_cast (by omega : 2 ≤ N + 2))
    have hSdT_d : DifferentiableAt ℝ (fun s ↦ partialSnd (Function.uncurry T) (s, t)) 0 :=
      (hT2.partialSnd hΩ).differentiableAt_fst hΩ le_rfl h0t
    have heq : deriv (fun s ↦ partialSnd (Function.uncurry T) (s, t)) 0 =
        deriv (fun u ↦ ζ (x u) u) t := by
      rw [← partialFst_def (partialSnd (Function.uncurry T)) (0, t),
        partialFst_partialSnd_eq_partialSnd_partialFst hΩ hT2 h0t, partialSnd_def]
      exact Filter.EventuallyEq.deriv_eq hdT
    exact heq ▸ hSdT_d.hasDerivAt
  have hSdT0 : partialSnd (Function.uncurry T) (0, t) = 1 := by
    rw [partialSnd_def]
    dsimp only [Function.uncurry]
    rw [Filter.EventuallyEq.deriv_eq hT0, deriv_id'']
  have hLHS_d : HasDerivAt
      (fun s ↦ L (fun k ↦ reparamIteratedDeriv (k : ℕ) X T s t) (T s t) *
        partialSnd (Function.uncurry T) (s, t))
      (variationalSymmetryLHS N L η ζ x t) 0 := by
    refine (hL_comp.mul hdT_snd).congr_deriv ?_
    rw [hJ0, hT0_t, hSdT0, mul_one, variationalSymmetryLHS_def, Finset.sum_comm]
    ring
  have hH_cd : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ F (jetTrunc N (jetVec N x p.2)) p.2 p.1) (0, t) := by
    have htrunc : ContDiffAt ℝ 2 (fun u ↦ jetTrunc N (jetVec N x u)) t :=
      contDiffAt_jetTrunc_jetVec (m := 2) hx_cd
    exact hF.comp₂ ((htrunc.comp (0, t) contDiffAt_snd).prodMk contDiffAt_snd) contDiffAt_fst
  obtain ⟨W, hW_nhds, hW_cd⟩ := hH_cd.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨U, hUW, hU_open, h0tU⟩ := mem_nhds_iff.mp hW_nhds
  have hH_on : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ F (jetTrunc N (jetVec N x p.2)) p.2 p.1) U :=
    hW_cd.mono hUW
  have hRHS_d : HasDerivAt
      (fun s ↦ L (jetVec N x t) t + deriv (fun u ↦ F (jetTrunc N (jetVec N x u)) u s) t)
      (deriv (fun u ↦ G (jetTrunc N (jetVec N x u)) u) t) 0 := by
    have hd_snd : HasDerivAt
        (fun s ↦ partialSnd (fun p : ℝ × ℝ ↦ F (jetTrunc N (jetVec N x p.2)) p.2 p.1) (s, t))
        (deriv (fun u ↦ G (jetTrunc N (jetVec N x u)) u) t) 0 := by
      have hd1 : DifferentiableAt ℝ
          (fun s ↦ partialSnd (fun p : ℝ × ℝ ↦ F (jetTrunc N (jetVec N x p.2)) p.2 p.1) (s, t))
          0 :=
        (hH_on.partialSnd hU_open).differentiableAt_fst hU_open le_rfl h0tU
      have heq : deriv (fun s ↦
          partialSnd (fun p : ℝ × ℝ ↦ F (jetTrunc N (jetVec N x p.2)) p.2 p.1) (s, t)) 0 =
          deriv (fun u ↦ G (jetTrunc N (jetVec N x u)) u) t := by
        rw [← partialFst_def
            (partialSnd (fun p : ℝ × ℝ ↦ F (jetTrunc N (jetVec N x p.2)) p.2 p.1)) (0, t),
          partialFst_partialSnd_eq_partialSnd_partialFst hU_open hH_on h0tU, partialSnd_def]
        congr 1 with u
        rw [partialFst_def, hG]
      exact heq ▸ hd1.hasDerivAt
    simpa [partialSnd_def] using hd_snd.const_add (L (jetVec N x t) t)
  have hinv_slice : (fun s ↦ L (fun k ↦ reparamIteratedDeriv (k : ℕ) X T s t) (T s t) *
        partialSnd (Function.uncurry T) (s, t)) =ᶠ[𝓝 (0 : ℝ)]
      fun s ↦ L (jetVec N x t) t + deriv (fun u ↦ F (jetTrunc N (jetVec N x u)) u s) t :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hinv
  exact hLHS_d.unique (hRHS_d.congr_of_eventuallyEq hinv_slice)

end VariationalSymmetry

end Papers.arxiv_2112_13440
