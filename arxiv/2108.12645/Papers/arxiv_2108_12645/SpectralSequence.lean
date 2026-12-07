module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Ekholm, Piotr Kucharski, Pietro
   Longhi, "Knot homologies and generalized quiver partition functions", arXiv:2108.12645 (v2),
   https://arxiv.org/abs/2108.12645. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12645.ToricBrane
public import Papers.arxiv_2108_12645.RedundantPairs
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Omega-Background Index, Bott-Vortex Complexes, `(d, n)`-Grading, and Spectral Sequence

Formalizes the 3d/5d Omega-background refined index conventions, the multiplicity filtration and
Bott-vortex birth/death differential along paths of almost complex structures, the `(d, n)` toric
brane grading and word-inversion combinatorics, and the decreasing spectral sequence differentials
on symmetrically colored HOMFLY-PT homology models, under standard Lean axioms.

## Main declarations

- `OmegaStateCharges`, `supercharge_invariance`, `nekrasov_exponent_eq_fiveDIndex`,
  `qtIndex_spin_rcharge_decoupling`, `qt3dIndexWeight_eq`: Omega-background charges, preserved
  supercharges `Q̃_±` (`eq:Q-tilde-pm`), 5d/3d index conversion (`eq:5d-index`, `eq:3d-index`),
  `(q, t)` basis transformation (`eq:qt-change`, `eq:qt-3d-index`), and spin/R-charge decoupling.
- `vortexFiltrationDeg`, `filtrationSubmodule`, `topFiltration_eq_single`,
  `refinedCoeff_single_topFiltration`, `bottBirthDiff`, `bottBirthHomologyEquiv`: multiplicity
  filtration `C_{0,r}(k)` (`sec:pathcategorification`), top-quotient single-generator factorization,
  Remark 3.10, Bott-vortex birth/death differential `δ_s` with homology invariance, and Remark 3.12.
- `kappaCoeff`, `wordDimVec`, `wordInvCount`, `sum_pow_eq_sum_words_toricBrane`,
  `card_words_eq_kappaCoeff`, `sl1Pair_ZOp_eval_shift`: `q`-multinomial coefficients `κ_n(d)`,
  word-inversion expansion of `(∑_i Z_i)^r`, combinatorial identity `#{w | (d, n)} = κ_n(d)`,
  nonlinear `n`-grading (`eq:2017`), and `sl_1`-pair degree shift (`eq:Q-diff-shifts`).
- `freeGroupSumPow`, `HomologyPage`, `spectralDiffDown`, `spectralDiffDownHomologyEquiv`,
  `spectralDiffMulti`, `spectralDiffMultiHomologyEquiv`, `trefoil_homology_table`: free-group ring
  generator `g_r = (a_1 + ⋯ + a_m)^r` with `m^r` distinct monomials, single-step and `l`-step
  differentials with `d^2 = 0` and canonical homology isomorphisms `H*(H_r, d) ≃ H_{r - l}`,
  spectator/`sl_1`-pair regrading (`eq:Q-diff-regrading`), and the 12-row trefoil degree table.

## Source correspondence and errata

Formalizes Section 2.4, Sections 3.6.2–3.6.3 (Remarks 3.10 and 3.12), Section 5.2, and Sections
5.3, 5.3.1, and 5.3.2 of `arXiv:2108.12645v2`. In Section 5.3 (line 2061), replacing `a_{2i+1}` by
`a_{2i}` at the start of a word shifts `n` to `n - d_{2i}` rather than `n - 2 d_{2i}`
(`spectralDiffDown_deg_shift`); in Section 5.3.2 (lines 2206, 2217, 2229), `(Z_1 + Z_{sl_1})^2`
carries `Z_{sl_1}^2` (`tildePrSeries_step_two`) and `d_{r, l}` leaves `Z_1^l P_{r - l}`
(`prependSpectators`).
-/

public section

namespace Papers.arxiv_2108_12645

open QAnalogue
open MvPowerSeries (coeff monomial coeff_monomial_same)

/-! ### Section 1: §2.4 Omega-Background and 3d Refined Index -/

section OmegaBackground

/-- Doubled spin and R-symmetry charges `(2 J_L^3, 2 J_R^3, 2 J_I^3) ∈ ℤ³` under
`U(1)_L × U(1)_R × U(1)_I` for states in the 5d/3d Omega-background. -/
@[ext]
structure OmegaStateCharges where
  /-- Doubled `U(1)_L` spin charge `2 J_L^3`. -/
  twoJL : ℤ
  /-- Doubled `U(1)_R` spin charge `2 J_R^3`. -/
  twoJR : ℤ
  /-- Doubled `U(1)_I` R-symmetry charge `2 J_I^3`. -/
  twoJI : ℤ
  deriving DecidableEq

/-- Doubled rotation generator `2 J_1 = 2 (J_L^3 + J_R^3)` in the `ℝ²_{ε₁}` plane. -/
def OmegaStateCharges.twoJ1 (c : OmegaStateCharges) : ℤ := c.twoJL + c.twoJR
lemma OmegaStateCharges.twoJ1_def (c : OmegaStateCharges) : c.twoJ1 = c.twoJL + c.twoJR := by rfl

/-- Doubled rotation generator `2 J_2 = 2 (-J_L^3 + J_R^3)` in the `ℝ²_{ε₂}` plane. -/
def OmegaStateCharges.twoJ2 (c : OmegaStateCharges) : ℤ := -c.twoJL + c.twoJR
lemma OmegaStateCharges.twoJ2_def (c : OmegaStateCharges) : c.twoJ2 = -c.twoJL + c.twoJR := by rfl

/-- Fermion number `F = 2 (J_L^3 + J_R^3) = 2 J_1`. -/
def OmegaStateCharges.fermionNumber (c : OmegaStateCharges) : ℤ := c.twoJL + c.twoJR
@[simp] lemma OmegaStateCharges.fermionNumber_eq_twoJ1 (c : OmegaStateCharges) :
    c.fermionNumber = c.twoJ1 := by rfl

/-- Doubled R-charge `2 S_R = -2 J_I^3` matching the convention of Aganagic–Shakirov. -/
def OmegaStateCharges.twoSR (c : OmegaStateCharges) : ℤ := -c.twoJI

/-- Doubled twisted spin `2 S_1' = 2 (S_1 - S_R) = 2 (J_1 + J_I)`. -/
def OmegaStateCharges.twoS1Prime (c : OmegaStateCharges) : ℤ := c.twoJ1 - c.twoSR
lemma OmegaStateCharges.twoS1Prime_eq (c : OmegaStateCharges) :
    c.twoS1Prime = c.twoJ1 + c.twoJI := by
  simp [OmegaStateCharges.twoS1Prime, OmegaStateCharges.twoSR]

/-- Doubled twisted spin `2 S_2' = 2 (S_2 - S_R) = 2 (J_2 + J_I)`. -/
def OmegaStateCharges.twoS2Prime (c : OmegaStateCharges) : ℤ := c.twoJ2 - c.twoSR
lemma OmegaStateCharges.twoS2Prime_eq (c : OmegaStateCharges) :
    c.twoS2Prime = c.twoJ2 + c.twoJI := by
  simp [OmegaStateCharges.twoS2Prime, OmegaStateCharges.twoSR]

/-- Charges `(0, 1/2; -1/2)` of the preserved topological supercharge `Q̃_+`. -/
def superchargePlus : OmegaStateCharges := ⟨0, 1, -1⟩

/-- Charges `(0, -1/2; 1/2)` of the preserved topological supercharge `Q̃_-`. -/
def superchargeMinus : OmegaStateCharges := ⟨0, -1, 1⟩

/-- Invariance of `Q̃_+` and `Q̃_-`: `(2 J_1, 2 J_2, 2 J_I)` equal `(1, 1, -1)` and `(-1, -1, 1)`,
fermion numbers are `±1`, and `J_L^3`, `J_R^3 + J_I^3`, and index exponents `2 S_1'`, `2 S_2'`
all vanish. -/
theorem supercharge_invariance :
    (superchargePlus.twoJ1 = 1 ∧ superchargePlus.twoJ2 = 1 ∧ superchargePlus.twoJI = -1) ∧
    (superchargeMinus.twoJ1 = -1 ∧ superchargeMinus.twoJ2 = -1 ∧ superchargeMinus.twoJI = 1) ∧
    superchargePlus.fermionNumber = 1 ∧ superchargeMinus.fermionNumber = -1 ∧
    superchargePlus.twoJL = 0 ∧ superchargePlus.twoJR + superchargePlus.twoJI = 0 ∧
    superchargeMinus.twoJL = 0 ∧ superchargeMinus.twoJR + superchargeMinus.twoJI = 0 ∧
    superchargePlus.twoS1Prime = 0 ∧ superchargePlus.twoS2Prime = 0 ∧
    superchargeMinus.twoS1Prime = 0 ∧ superchargeMinus.twoS2Prime = 0 := by decide

/-- Equivalence of the 5d Nekrasov exponent and twisted spin index:
`-(ε₁ - ε₂) (2 J_L^3) - (ε₁ + ε₂) (2 J_R^3 + 2 J_I^3) = -ε₁ (2 S_1') - ε₂ (2 S_2')`. -/
theorem nekrasov_exponent_eq_fiveDIndex {R : Type*} [CommRing R] (ε₁ ε₂ : R)
    (c : OmegaStateCharges) :
    -(ε₁ - ε₂) * (c.twoJL : R) - (ε₁ + ε₂) * ((c.twoJR : R) + (c.twoJI : R)) =
      -ε₁ * (c.twoS1Prime : R) - ε₂ * (c.twoS2Prime : R) := by
  rw [c.twoS1Prime_eq, c.twoS2Prime_eq, c.twoJ1_def, c.twoJ2_def]; push_cast; ring

/-- The `q`-exponent `2 (J_1 - J_2)` in the `(q, t)` 3d refined index. -/
def qtIndexQExp (twoJ1 twoJ2 _twoJI : ℤ) : ℤ := twoJ1 - twoJ2

/-- The `t`-exponent `2 (J_2 + J_I)` in the `(q, t)` 3d refined index. -/
def qtIndexTExp (_twoJ1 twoJ2 twoJI : ℤ) : ℤ := twoJ2 + twoJI

/-- Physical decoupling of spin `J_1` and R-charge `J_I` in the `(q, t)` basis:
`qtIndexTExp` is independent of `twoJ1` and `qtIndexQExp` is independent of `twoJI`. -/
theorem qtIndex_spin_rcharge_decoupling (twoJ1₁ twoJ1₂ twoJ2 twoJI₁ twoJI₂ : ℤ) :
    qtIndexTExp twoJ1₁ twoJ2 twoJI₁ = qtIndexTExp twoJ1₂ twoJ2 twoJI₁ ∧
      qtIndexQExp twoJ1₁ twoJ2 twoJI₁ = qtIndexQExp twoJ1₁ twoJ2 twoJI₂ := ⟨rfl, rfl⟩

/-- Single-state weight identity under `q_f^{1/2} = q` and `t_f^{-1/2} = -t q⁻¹`:
`(-1)^F q_f^{S_1'} t_f^{-S_2'} = (-1)^{2 (J_1 + J_2 + J_I)} q^{2 (J_1 - J_2)} t^{2 (J_2 + J_I)}`. -/
theorem qt3dIndexSpinWeight_eq {K : Type*} [Field K] (q t : Kˣ) (twoJ1 twoJ2 twoJI : ℤ) :
    (-1 : K) ^ twoJ1 * (q : K) ^ (twoJ1 + twoJI) *
        (-(t : K) * ((q⁻¹ : Kˣ) : K)) ^ (twoJ2 + twoJI) =
      (-1 : K) ^ (twoJ1 + twoJ2 + twoJI) * (q : K) ^ (twoJ1 - twoJ2) *
        (t : K) ^ (twoJ2 + twoJI) := by
  have hneg : (-(t : K) * ((q⁻¹ : Kˣ) : K)) ^ (twoJ2 + twoJI) =
      (-1 : K) ^ (twoJ2 + twoJI) * (t : K) ^ (twoJ2 + twoJI) * (q : K) ^ (-(twoJ2 + twoJI)) := by
    rw [show -(t : K) * ((q⁻¹ : Kˣ) : K) = ((-1 : K) * (t : K)) * ((q⁻¹ : Kˣ) : K) by ring,
      mul_zpow, mul_zpow, Units.val_inv_eq_inv_val, inv_zpow, zpow_neg]
  rw [hneg, show (-1 : K) ^ (twoJ1 + twoJ2 + twoJI) =
      (-1 : K) ^ twoJ1 * (-1 : K) ^ (twoJ2 + twoJI) by
        rw [← zpow_add₀ (by norm_num : (-1 : K) ≠ 0), add_assoc],
    show (q : K) ^ (twoJ1 - twoJ2) = (q : K) ^ (twoJ1 + twoJI) * (q : K) ^ (-(twoJ2 + twoJI)) by
      rw [← zpow_add₀ q.ne_zero]; congr 1; ring]; ring

/-- Full 3d BPS state weight transformation including global Kähler charge `a^Q` and
topological vortex charge `x^T`. -/
theorem qt3dIndexWeight_eq {K : Type*} [Field K] (q t a x : Kˣ) (c : OmegaStateCharges)
    (qCharge tCharge : ℤ) :
    (-1 : K) ^ c.fermionNumber * (q : K) ^ c.twoS1Prime *
        (-(t : K) * ((q⁻¹ : Kˣ) : K)) ^ c.twoS2Prime * (a : K) ^ qCharge * (x : K) ^ tCharge =
      (-1 : K) ^ (c.twoJ1 + c.twoJ2 + c.twoJI) *
        (q : K) ^ (qtIndexQExp c.twoJ1 c.twoJ2 c.twoJI) *
        (t : K) ^ (qtIndexTExp c.twoJ1 c.twoJ2 c.twoJI) *
        (a : K) ^ qCharge * (x : K) ^ tCharge := by
  rw [c.fermionNumber_eq_twoJ1, c.twoS1Prime_eq, c.twoS2Prime_eq, qtIndexQExp, qtIndexTExp,
    qt3dIndexSpinWeight_eq]

end OmegaBackground

/-! ### Abstract Homology Helper via Chain Contraction -/

/-- Submodule `im d ≤ ker d` viewed inside `ker d` whenever `d ∘ₗ d = 0`. -/
def diffImInKer {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M] (d : Module.End K M)
    (hd : d ∘ₗ d = 0) : Submodule K (LinearMap.ker d) :=
  LinearMap.range (d.codRestrict (LinearMap.ker d) fun x ↦
    LinearMap.mem_ker.mpr (LinearMap.congr_fun hd x))

private def homologyEquivOfContraction {K M N : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (d : Module.End K M) (hd : d ∘ₗ d = 0)
    (π : M →ₗ[K] N) (ι : N →ₗ[K] M) (s : M →ₗ[K] M)
    (hπι : π ∘ₗ ι = LinearMap.id) (hdι : d ∘ₗ ι = 0) (hπd : π ∘ₗ d = 0)
    (hhtpy : ι ∘ₗ π + d ∘ₗ s + s ∘ₗ d = LinearMap.id) :
    (LinearMap.ker d ⧸ diffImInKer d hd) ≃ₗ[K] N :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ (diffImInKer d hd) (π.comp (LinearMap.ker d).subtype) (by
      rintro ⟨x, _⟩ ⟨u, hu⟩
      have hxu : d u = x := congrArg Subtype.val hu
      exact LinearMap.mem_ker.mpr (by simpa [hxu] using LinearMap.congr_fun hπd u)))
    ((Submodule.mkQ (diffImInKer d hd)).comp
      (ι.codRestrict (LinearMap.ker d) fun y ↦
        LinearMap.mem_ker.mpr (LinearMap.congr_fun hdι y)))
    (LinearMap.ext fun y ↦ LinearMap.congr_fun hπι y)
    (LinearMap.ext fun q ↦ Submodule.Quotient.induction_on (diffImInKer d hd) q fun ⟨x, hx⟩ ↦
      (Submodule.Quotient.eq (diffImInKer d hd)).mpr <| by
        refine ⟨-s x, Subtype.ext ?_⟩
        have hh : ι (π x) + d (s x) + s (d x) = x := LinearMap.congr_fun hhtpy x
        rw [LinearMap.mem_ker.mp hx, map_zero, add_zero] at hh
        change d (-s x) = ι (π x) - x
        rw [map_neg, eq_sub_iff_add_eq, neg_add_eq_sub, sub_eq_iff_eq_add]; exact hh.symm)

/-! ### Section 2: §3.6.2–3.6.3 Multiplicity Filtration & Bott-Vortex Birth/Death Complex -/

section MultiplicityFiltration

/-- Total vorticity `∑_i μ_i d_i` (`x`-degree) of a dimension vector `d`. -/
def totalVorticity {m : ℕ} (Q : GeneralizedQuiver m) (d : Fin m →₀ ℕ) : ℕ :=
  ∑ i : Fin m, (Q.mult i : ℕ) * d i
lemma totalVorticity_def {m : ℕ} (Q : GeneralizedQuiver m) (d : Fin m →₀ ℕ) :
    totalVorticity Q d = ∑ i : Fin m, (Q.mult i : ℕ) * d i := by rfl
@[simp] lemma totalVorticity_zero {m : ℕ} (Q : GeneralizedQuiver m) :
    totalVorticity Q 0 = 0 := by simp [totalVorticity_def]
@[simp] lemma totalVorticity_single {m : ℕ} (Q : GeneralizedQuiver m) (j : Fin m) (n : ℕ) :
    totalVorticity Q (Finsupp.single j n) = (Q.mult j : ℕ) * n := by
  classical simp [totalVorticity_def, Finsupp.single_apply]

/-- Multiplicity filtration degree `max_{i : d_i > 0} μ_i` of `x^d`. -/
def vortexFiltrationDeg {m : ℕ} (Q : GeneralizedQuiver m) (d : Fin m →₀ ℕ) : ℕ :=
  d.support.sup fun i ↦ (Q.mult i : ℕ)
lemma vortexFiltrationDeg_def {m : ℕ} (Q : GeneralizedQuiver m) (d : Fin m →₀ ℕ) :
    vortexFiltrationDeg Q d = d.support.sup fun i ↦ (Q.mult i : ℕ) := by rfl
@[simp] lemma vortexFiltrationDeg_zero {m : ℕ} (Q : GeneralizedQuiver m) :
    vortexFiltrationDeg Q 0 = 0 := by simp [vortexFiltrationDeg_def]

/-- Characterization `vortexFiltrationDeg Q d ≤ k ↔ ∀ i ∈ d.support, μ_i ≤ k`. -/
theorem vortexFiltrationDeg_le_iff {m : ℕ} (Q : GeneralizedQuiver m) (d : Fin m →₀ ℕ) (k : ℕ) :
    vortexFiltrationDeg Q d ≤ k ↔ ∀ i ∈ d.support, (Q.mult i : ℕ) ≤ k := Finset.sup_le_iff

/-- Filtration degree is bounded above by total vorticity `∑_i μ_i d_i`. -/
theorem vortexFiltrationDeg_le_totalVorticity {m : ℕ} (Q : GeneralizedQuiver m)
    (d : Fin m →₀ ℕ) : vortexFiltrationDeg Q d ≤ totalVorticity Q d := by
  rw [vortexFiltrationDeg_le_iff]; intro i hi
  have hdi : 1 ≤ d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  exact (mul_one (Q.mult i : ℕ)).symm.trans_le ((Nat.mul_le_mul_left _ hdi).trans
    (Finset.single_le_sum (f := fun k ↦ (Q.mult k : ℕ) * d k)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)))

/-- Formal vector space of quiver vortex monomials `x^d` over `K`. -/
abbrev VortexSpace (K : Type*) [CommRing K] (m : ℕ) : Type _ := (Fin m →₀ ℕ) →₀ K

/-- Level-`r` vortex submodule `C_{0, r}` spanned by monomials `x^d` of total vorticity `r`. -/
noncomputable def levelVortexSubmodule (K : Type*) [CommRing K] {m : ℕ} (Q : GeneralizedQuiver m)
    (r : ℕ) : Submodule K (VortexSpace K m) :=
  Finsupp.supported K K {d : Fin m →₀ ℕ | totalVorticity Q d = r}

/-- Filtered submodule `C_{0, r}(k) ⊆ C_{0, r}` of vorticity `r` and filtration degree `≤ k`. -/
noncomputable def filtrationSubmodule (K : Type*) [CommRing K] {m : ℕ} (Q : GeneralizedQuiver m)
    (r k : ℕ) : Submodule K (VortexSpace K m) :=
  Finsupp.supported K K {d : Fin m →₀ ℕ | totalVorticity Q d = r ∧ vortexFiltrationDeg Q d ≤ k}

/-- Monotonicity `C_{0, r}(k₁) ≤ C_{0, r}(k₂)` for `k₁ ≤ k₂`. -/
theorem filtrationSubmodule_mono (K : Type*) [CommRing K] {m : ℕ} (Q : GeneralizedQuiver m)
    (r : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    filtrationSubmodule K Q r k₁ ≤ filtrationSubmodule K Q r k₂ :=
  Finsupp.supported_mono fun _ h ↦ ⟨h.1, h.2.trans hk⟩

/-- Exhaustiveness: if `∀ i, μ_i ≤ M`, then `C_{0, r}(M) = C_{0, r}`. -/
theorem filtrationSubmodule_eq_level_of_forall_mult_le (K : Type*) [CommRing K] {m : ℕ}
    (Q : GeneralizedQuiver m) (r : ℕ) {M : ℕ} (hM : ∀ i : Fin m, (Q.mult i : ℕ) ≤ M) :
    filtrationSubmodule K Q r M = levelVortexSubmodule K Q r := by
  unfold filtrationSubmodule levelVortexSubmodule; congr 1; ext d
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (vortexFiltrationDeg_le_iff Q d M).mpr fun i _ ↦ hM i⟩⟩

/-- Degree-`r` top-quotient single-generator theorem: any `x^d` of total vorticity `r > 0` with
filtration degree `r` is a single multiplicity-`r` generator `x_j`. -/
theorem topFiltration_eq_single {m : ℕ} (Q : GeneralizedQuiver m) {d : Fin m →₀ ℕ} {r : ℕ}
    (hr : 0 < r) (htot : totalVorticity Q d = r) (hdeg : vortexFiltrationDeg Q d = r) :
    ∃! j : Fin m, d = Finsupp.single j 1 ∧ (Q.mult j : ℕ) = r := by
  have hne : d.support.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [vortexFiltrationDeg_def, hemp] at hdeg; omega
  obtain ⟨j, hj_mem, hj_sup⟩ := Finset.exists_mem_eq_sup d.support hne fun i ↦ (Q.mult i : ℕ)
  have hj_mult : (Q.mult j : ℕ) = r := by rw [← hj_sup, ← vortexFiltrationDeg_def, hdeg]
  have hdj_pos : 1 ≤ d j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj_mem)
  have hsplit : (Q.mult j : ℕ) * d j + ∑ i ∈ Finset.univ.erase j, (Q.mult i : ℕ) * d i = r := by
    rw [Finset.add_sum_erase Finset.univ (fun i ↦ (Q.mult i : ℕ) * d i) (Finset.mem_univ j),
      ← totalVorticity_def, htot]
  have hdj_one : d j = 1 := by
    by_contra hne1; have : 2 ≤ d j := by omega
    nlinarith [Nat.zero_le (∑ i ∈ Finset.univ.erase j, (Q.mult i : ℕ) * d i)]
  have herase_zero : ∀ i : Fin m, i ≠ j → d i = 0 := fun i hij ↦ by
    have hsum0 : ∑ k ∈ Finset.univ.erase j, (Q.mult k : ℕ) * d k = 0 := by
      rw [hj_mult, hdj_one, mul_one] at hsplit; omega
    have hterm0 : (Q.mult i : ℕ) * d i = 0 := Nat.eq_zero_of_le_zero
      (hsum0 ▸ Finset.single_le_sum (f := fun k ↦ (Q.mult k : ℕ) * d k)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩))
    exact (mul_eq_zero.mp hterm0).resolve_left (Q.mult i).ne_zero
  have hd_eq : d = Finsupp.single j 1 := by
    ext i; by_cases hij : i = j
    · subst hij; simp [hdj_one]
    · rw [herase_zero i hij, Finsupp.single_eq_of_ne hij]
  refine ⟨j, ⟨hd_eq, hj_mult⟩, fun k ⟨hk_eq, _⟩ ↦ ?_⟩
  have hk1 : (Finsupp.single k 1 : Fin m →₀ ℕ) j = 1 := by rw [← hk_eq, hdj_one]
  by_contra hkj; rw [Finsupp.single_eq_of_ne (Ne.symm hkj)] at hk1; exact zero_ne_one hk1

/-- Top-quotient refined vortex numerator factorization: for a multiplicity-`r` node `j`,
clearing `(q^2; q^2)_r` from `Q.refinedCoeff q t (Finsupp.single j 1)` produces
`(-1)^{N_{jj}} q^{N_{jj} r} ∏_{1 ≤ k < r} (1 + t^{σ_j} q^{2k})`. -/
theorem refinedCoeff_single_topFiltration {K : Type*} [Field K] {m : ℕ}
    (Q : GeneralizedQuiver m) {q t : Kˣ} (hqt : IsQTGeneric q t) (j : Fin m) {r : ℕ}
    (hj : (Q.mult j : ℕ) = r) :
    Q.refinedCoeff q t (Finsupp.single j 1) * qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) r =
      (-1 : K) ^ (Q.diagWeight j) * (q : K) ^ (Q.quadWeight j j) *
        ∏ k ∈ Finset.Ico 1 r, (1 + (t : K) ^ (Q.signs j : ℤ) * (q : K) ^ (2 * k)) := by
  classical
  rw [GeneralizedQuiver.refinedCoeff_def, Q.diagExp_single, Q.quadExp_single, Nat.cast_one,
    mul_one, one_pow, mul_one,
    Finset.prod_eq_single j (fun i _ hij ↦ by rw [Finsupp.single_eq_of_ne hij, refinedFactor_zero])
      (fun hnot ↦ absurd (Finset.mem_univ j) hnot),
    Finsupp.single_eq_same,
    refinedFactor_eq_prod_div (Q.mult j) (Q.signs j) q t 1
      (qPochhammer_refined_ne_zero_of_isQTGeneric hqt (Q.mult j) (Q.signs j) 1),
    mul_one, hj, mul_assoc,
    div_mul_cancel₀ _ (qPochhammer_sq_ne_zero_of_isQGeneric hqt.isQGeneric r)]
  congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_; rw [qPochhammer_one]; ring

/-- Pure multiplicity-`μ` vortex submodule `D_0(μ)` at vorticity level `n`. -/
noncomputable def multPureLevelSubmodule (K : Type*) [CommRing K] {m : ℕ}
    (Q : GeneralizedQuiver m) (μ n : ℕ) : Submodule K (VortexSpace K m) :=
  Finsupp.supported K K {d : Fin m →₀ ℕ | totalVorticity Q d = n ∧
    ∀ i ∈ d.support, (Q.mult i : ℕ) = μ}

/-- Pure multiplicity-1 coincidence `D_0(1) = C_0(1)` at every vorticity level `n`, and
vanishing `D_0(μ) = 0` at all positive levels `n > 0` whenever `μ` exceeds all node multiplicities.
-/
theorem multPureLevelSubmodule_remark (K : Type*) [CommRing K] {m : ℕ}
    (Q : GeneralizedQuiver m) (n : ℕ) :
    multPureLevelSubmodule K Q 1 n = filtrationSubmodule K Q n 1 ∧
      ∀ {R μ : ℕ}, (∀ i : Fin m, (Q.mult i : ℕ) ≤ R) → R < μ → 0 < n →
        multPureLevelSubmodule K Q μ n = ⊥ := by
  refine ⟨?_, fun {R μ} hR hμ hn ↦ ?_⟩
  · unfold multPureLevelSubmodule filtrationSubmodule; congr 1; ext d
    change (totalVorticity Q d = n ∧ ∀ i ∈ d.support, (Q.mult i : ℕ) = 1) ↔
      (totalVorticity Q d = n ∧ vortexFiltrationDeg Q d ≤ 1)
    rw [vortexFiltrationDeg_le_iff]
    exact and_congr_right fun _ ↦ forall₂_congr fun i _ ↦ by have := (Q.mult i).pos; omega
  · rw [← Finsupp.supported_empty (R := K) (M := K)]
    unfold multPureLevelSubmodule; congr 1; ext d
    change (totalVorticity Q d = n ∧ ∀ i ∈ d.support, (Q.mult i : ℕ) = μ) ↔ False
    simp only [iff_false, not_and]; intro htot hpure
    have hne : d.support.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hemp
      subst hemp; simp at htot; omega
    obtain ⟨i, hi⟩ := hne; have := hpure i hi; have := hR i; omega

/-- Bott-vortex birth/death differential `δ_s : V × W × W → V × W × W`, mapping
`(v, w₀, w₁) ↦ (0, 0, w₀)` from `1 · f_r` to `t · f_r`. -/
def bottBirthDiff (K V W : Type*) [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] : Module.End K (V × W × W) where
  toFun x := (0, 0, x.2.1)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp] lemma bottBirthDiff_apply (K V W : Type*) [CommRing K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (v : V) (w₀ w₁ : W) :
    bottBirthDiff K V W (v, w₀, w₁) = (0, 0, w₀) := by rfl

/-- Nilpotency `δ_s ∘ δ_s = 0` of the Bott-vortex birth/death differential. -/
theorem bottBirthDiff_sq_zero (K V W : Type*) [CommRing K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] :
    (bottBirthDiff K V W) ∘ₗ (bottBirthDiff K V W) = 0 := LinearMap.ext fun ⟨_, _, _⟩ ↦ by simp

/-- Inclusion `im δ_s ≤ ker δ_s` for the Bott-vortex birth/death differential. -/
theorem range_le_ker_bottBirthDiff (K V W : Type*) [CommRing K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] :
    LinearMap.range (bottBirthDiff K V W) ≤ LinearMap.ker (bottBirthDiff K V W) := by
  rintro _ ⟨⟨_, _, _⟩, rfl⟩; simp

/-- Canonical homology `LinearEquiv` `ker δ_s ⧸ im δ_s ≃ₗ[K] V` proving homology invariance under
both birth (`V ↦ V × W × W`) and death (`V × W × W ↦ V`) of a redundant pair. -/
def bottBirthHomologyEquiv (K V W : Type*) [CommRing K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] :
    (LinearMap.ker (bottBirthDiff K V W) ⧸
      diffImInKer (bottBirthDiff K V W) (bottBirthDiff_sq_zero K V W)) ≃ₗ[K] V :=
  homologyEquivOfContraction (bottBirthDiff K V W) (bottBirthDiff_sq_zero K V W)
    (LinearMap.fst K V (W × W)) (LinearMap.inl K V (W × W))
    { toFun := fun x ↦ (0, x.2.2, 0), map_add' := fun _ _ ↦ by ext <;> simp,
      map_smul' := fun _ _ ↦ by ext <;> simp }
    (LinearMap.ext fun _ ↦ rfl) (LinearMap.ext fun _ ↦ rfl)
    (LinearMap.ext fun ⟨_, _, _⟩ ↦ rfl) (LinearMap.ext fun ⟨_, _, _⟩ ↦ by ext <;> simp)

/-- For `μ = 2, r = 1`, converting `(1 + t) / (1 - q^4)` to the standard denominator
`(q^2; q^2)_2 = (1 - q^2)(1 - q^4)` yields `1 + t - q^2 - q^2 t`, introducing negative
coefficients `-1 < 0` on `q^2` and `q^2 t`. -/
theorem bott_vs_standard_denom_neg_coeff {K : Type*} [Field K] (q t : K) (hq2 : 1 - q ^ 2 ≠ 0) :
    (qPochhammer (-t) (q ^ 4) 1 / qPochhammer (q ^ 4) (q ^ 4) 1 =
      (1 + t + (-1 : K) * q ^ 2 + (-1 : K) * (q ^ 2 * t)) / qPochhammer (q ^ 2) (q ^ 2) 2) ∧
    (-1 : ℤ) < 0 := by
  refine ⟨?_, by decide⟩
  have hden : qPochhammer (q ^ 2) (q ^ 2) 2 = (1 - q ^ 2) * (1 - q ^ 4) := by
    rw [qPochhammer_succ_right, qPochhammer_one]; ring
  rw [qPochhammer_one, qPochhammer_one, hden,
    show 1 + t + (-1 : K) * q ^ 2 + (-1 : K) * (q ^ 2 * t) = (1 - q ^ 2) * (1 + t) by ring,
    mul_div_mul_left _ _ hq2, show (1 : K) - -t = 1 + t by ring]

end MultiplicityFiltration

/-! ### Section 3: §5.2 Toric Brane `(d, n)`-Grading, Word Inversions, and `sl_1`-Pair Shifts -/

section ToricBraneGrading

/-- Coefficient `κ_n(d) ∈ ℕ` of `q^{2n}` in `[|d|; d]_{q^2}`. -/
noncomputable def kappaCoeff {m : ℕ} (d : Fin m → ℕ) (n : ℕ) : ℕ :=
  (polyQMultinomial ℕ (∑ i : Fin m, d i) d).coeff n
lemma kappaCoeff_def {m : ℕ} (d : Fin m → ℕ) (n : ℕ) :
    kappaCoeff d n = (polyQMultinomial ℕ (∑ i : Fin m, d i) d).coeff n := by rfl

/-- Polynomial expansion `[r; d]_{q^2} = ∑_n κ_n(d) q^{2n}`. -/
theorem sum_kappaCoeff_mul_pow {R : Type*} [CommSemiring R] (q : R) {m r : ℕ} {d : Fin m → ℕ}
    (hd : ∑ i : Fin m, d i = r) :
    (∑ n ∈ Finset.range ((polyQMultinomial ℕ r d).natDegree + 1),
        (kappaCoeff d n : R) * q ^ (2 * n)) = qMultinomial (q ^ 2) r d := by
  rw [← eval₂_nat_polyQMultinomial (q ^ 2) r d, Polynomial.eval₂_eq_sum_range]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [kappaCoeff_def, hd, pow_mul]; rfl

/-- Word dimension vector `d_i(w) = #{pos | w pos = i}` of a word `w : Fin r → Fin m`. -/
def wordDimVec {m r : ℕ} (w : Fin r → Fin m) : Fin m → ℕ :=
  fun i ↦ (Finset.univ.filter fun pos : Fin r ↦ w pos = i).card
lemma wordDimVec_def {m r : ℕ} (w : Fin r → Fin m) (i : Fin m) :
    wordDimVec w i = (Finset.univ.filter fun pos : Fin r ↦ w pos = i).card := by rfl

/-- Total sum of `wordDimVec w` equals the word length `r`. -/
@[simp] theorem sum_wordDimVec {m r : ℕ} (w : Fin r → Fin m) : ∑ i : Fin m, wordDimVec w i = r := by
  simpa [wordDimVec_def] using (Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Fin r)) (Finset.univ : Finset (Fin m)) w)

/-- Word inversion count `#{(p₁, p₂) | p₁ < p₂ ∧ w p₂ < w p₁}` measuring normal-ordering swaps. -/
def wordInvCount {m r : ℕ} (w : Fin r → Fin m) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin r × Fin r ↦ p.1 < p.2 ∧ w p.2 < w p.1).card
lemma wordInvCount_def {m r : ℕ} (w : Fin r → Fin m) :
    wordInvCount w = ((Finset.univ ×ˢ Finset.univ).filter
      fun p : Fin r × Fin r ↦ p.1 < p.2 ∧ w p.2 < w p.1).card := by rfl

@[simp] lemma wordDimVec_zero {m : ℕ} (w : Fin 0 → Fin m) : wordDimVec w = 0 := by
  ext i; simp [wordDimVec_def]
@[simp] lemma wordInvCount_zero {m : ℕ} (w : Fin 0 → Fin m) : wordInvCount w = 0 := by
  simp [wordInvCount_def]

/-- Prepending `a` increments coordinate `a` of `wordDimVec`. -/
theorem wordDimVec_cons {m r : ℕ} (a : Fin m) (u : Fin r → Fin m) :
    wordDimVec (Fin.cons a u) = Function.update (wordDimVec u) a (wordDimVec u a + 1) := by
  ext i; rw [wordDimVec_def, Fin.univ_succ, Finset.filter_cons]
  by_cases hai : a = i
  · subst hai; simp only [Fin.cons_zero, ↓reduceIte, Finset.card_cons, Finset.filter_map,
      Finset.card_map, Function.update_self]; rfl
  · simp only [Fin.cons_zero, hai, ↓reduceIte, Finset.filter_map, Finset.card_map]
    rw [Function.update_of_ne (Ne.symm hai)]; rfl

/-- Prepending `a` adds `∑_{j < a} d_j(u)` inversions with initial position `0`. -/
theorem wordInvCount_cons {m r : ℕ} (a : Fin m) (u : Fin r → Fin m) :
    wordInvCount (Fin.cons a u) =
      (∑ j ∈ Finset.univ.filter (· < a), wordDimVec u j) + wordInvCount u := by
  let w : Fin (r + 1) → Fin m := Fin.cons a u
  let S := (Finset.univ ×ˢ Finset.univ).filter
    fun p : Fin (r + 1) × Fin (r + 1) ↦ p.1 < p.2 ∧ w p.2 < w p.1
  have hp2_ne : ∀ p ∈ S, p.2 ≠ 0 := fun p hp ↦
    ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) (Finset.mem_filter.mp hp).2.1)
  rw [wordInvCount_def, show _ = S.card from rfl,
    ← Finset.card_filter_add_card_filter_not (fun p : Fin (r + 1) × Fin (r + 1) ↦ p.1 = 0)]
  congr 1
  · have h0 : (S.filter fun p ↦ p.1 = 0).card =
        (Finset.univ.filter fun pos : Fin r ↦ u pos < a).card := by
      refine Finset.card_bij (fun p hp ↦ p.2.pred (hp2_ne p (Finset.mem_filter.mp hp).1))
        (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun pos hpos ↦ ?_)
      · obtain ⟨hpS, hp1⟩ := Finset.mem_filter.mp hp
        have hp2 : p.2 = (p.2.pred (hp2_ne p hpS)).succ := (Fin.succ_pred p.2 _).symm
        have hinv := (Finset.mem_filter.mp hpS).2.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [w] at hinv; rwa [hp1, hp2, Fin.cons_zero, Fin.cons_succ] at hinv
      · simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) (Fin.pred_inj.mp heq)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpos
        exact ⟨(0, pos.succ), by simp [S, w, Fin.succ_pos, hpos], Fin.pred_succ pos⟩
    rw [h0]; simpa [wordDimVec_def] using (Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset (Fin r)) (Finset.univ.filter (· < a)) u).symm
  · rw [wordInvCount_def]
    refine Finset.card_bij
      (fun p hp ↦ (p.1.pred (Finset.mem_filter.mp hp).2,
        p.2.pred (hp2_ne p (Finset.mem_filter.mp hp).1)))
      (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_) (fun q hq ↦ ?_)
    · obtain ⟨hpS, hp1⟩ := Finset.mem_filter.mp hp
      have hp2 := hp2_ne p hpS
      have e1 : (p.1.pred hp1).succ = p.1 := Fin.succ_pred p.1 hp1
      have e2 : (p.2.pred hp2).succ = p.2 := Fin.succ_pred p.2 hp2
      obtain ⟨_, hlt, hinv⟩ := Finset.mem_filter.mp hpS
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        Fin.succ_lt_succ_iff.mp (by rwa [e1, e2]), ?_⟩
      dsimp only [w] at hinv; rwa [← e1, ← e2, Fin.cons_succ, Fin.cons_succ] at hinv
    · obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      exact Prod.ext (Fin.pred_inj.mp h1) (Fin.pred_inj.mp h2)
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq
      exact ⟨(q.1.succ, q.2.succ),
        by simp [S, w, Fin.succ_lt_succ_iff, hq.1, hq.2, Fin.succ_ne_zero], by simp⟩

private lemma toricBrane_mul_pow_of_lt {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    {m : ℕ} {q : K} {Z : Fin m → A} (hZ : IsToricBraneFamily q Z) {i a : Fin m} (hia : i < a)
    (n : ℕ) : Z a * Z i ^ n = (q ^ (2 * n)) • (Z i ^ n * Z a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc (Z i ^ n),
      (isToricBraneFamily_iff q Z).mp hZ i a hia, mul_smul_comm, smul_smul,
      ← mul_assoc (Z i ^ n), ← pow_succ, ← pow_add, show 2 * n + 2 = 2 * (n + 1) by ring]

private lemma toricBrane_mul_orderedMonomial {K A : Type*} [CommSemiring K] [Semiring A]
    [Algebra K A] {m : ℕ} {q : K} {Z : Fin m → A} (hZ : IsToricBraneFamily q Z) (a : Fin m)
    (d : Fin m → ℕ) :
    Z a * orderedMonomial Z d =
      (q ^ (2 * ∑ j ∈ Finset.univ.filter (· < a), d j)) •
        orderedMonomial Z (Function.update d a (d a + 1)) := by
  have hlist : ∀ (l : List (Fin m)), l.Pairwise (· < ·) → a ∈ l →
      Z a * (l.map fun i ↦ Z i ^ d i).prod =
        (q ^ (2 * ((l.filter (· < a)).map d).sum)) •
          (l.map fun i ↦ Z i ^ Function.update d a (d a + 1) i).prod := by
    intro l hl ha; induction l with
    | nil => cases ha
    | cons b t ih =>
      rw [List.pairwise_cons] at hl
      by_cases hba : b = a
      · subst hba
        have hflt : (b :: t).filter (· < b) = [] := List.filter_eq_nil_iff.mpr fun x hx ↦ by
          simp only [decide_eq_true_eq, not_lt]
          rcases List.mem_cons.mp hx with rfl | hxt <;> [exact le_rfl; exact (hl.1 x hxt).le]
        have htail : (t.map fun i ↦ Z i ^ Function.update d b (d b + 1) i) =
            t.map fun i ↦ Z i ^ d i :=
          List.map_congr_left fun i hi ↦ by rw [Function.update_of_ne (ne_of_gt (hl.1 i hi))]
        rw [hflt, List.map_nil, List.sum_nil, mul_zero, pow_zero, one_smul, List.map_cons,
          List.prod_cons, ← mul_assoc, ← pow_succ', List.map_cons, List.prod_cons,
          Function.update_self, htail]
      · have hat : a ∈ t := (List.mem_cons.mp ha).resolve_left (Ne.symm hba)
        have hlt : b < a := hl.1 a hat
        have hflt : ((b :: t).filter (· < a)).map d = d b :: (t.filter (· < a)).map d := by
          rw [List.filter_cons_of_pos (by simpa using hlt), List.map_cons]
        rw [hflt, List.sum_cons, List.map_cons, List.prod_cons, ← mul_assoc,
          toricBrane_mul_pow_of_lt hZ hlt, smul_mul_assoc, mul_assoc (Z b ^ d b), ih hl.2 hat,
          mul_smul_comm, smul_smul, ← pow_add, mul_add, List.map_cons, List.prod_cons,
          Function.update_of_ne hba]
  rw [orderedMonomial_def, orderedMonomial_def,
    hlist (List.finRange m) (List.sortedLT_finRange m).pairwise (List.mem_finRange a)]
  refine congrArg (fun k ↦ (q ^ (2 * k)) • _) ?_
  rw [← List.sum_toFinset d ((List.nodup_finRange m).filter _)]; congr 1; ext j; simp

/-- Normal-ordering identity for any word product in a toric brane family:
`Z_{w 0} ⋯ Z_{w (r - 1)} = q^{2 * wordInvCount w} • orderedMonomial Z (wordDimVec w)`. -/
theorem wordProd_eq_pow_invCount_smul_orderedMonomial {K A : Type*} [CommSemiring K] [Semiring A]
    [Algebra K A] {m r : ℕ} {q : K} {Z : Fin m → A} (hZ : IsToricBraneFamily q Z)
    (w : Fin r → Fin m) :
    (List.ofFn fun pos ↦ Z (w pos)).prod =
      (q ^ (2 * wordInvCount w)) • orderedMonomial Z (wordDimVec w) := by
  induction r with
  | zero =>
    rw [List.ofFn_zero, List.prod_nil, wordInvCount_zero, wordDimVec_zero, mul_zero, pow_zero,
      one_smul, orderedMonomial_def]
    rw [List.map_eq_replicate_iff.mpr fun _ _ ↦ (by simp : _ = (1 : A)), List.prod_replicate,
      one_pow]
  | succ r ih =>
    have hw : w = Fin.cons (w 0) (Fin.tail w) := (Fin.cons_self_tail w).symm
    rw [List.ofFn_succ, List.prod_cons, show (fun i : Fin r ↦ Z (w i.succ)) =
        fun pos ↦ Z (Fin.tail w pos) from rfl, ih (Fin.tail w), mul_smul_comm,
      toricBrane_mul_orderedMonomial hZ (w 0) (wordDimVec (Fin.tail w)), smul_smul, ← pow_add,
      ← mul_add, add_comm (wordInvCount (Fin.tail w)), ← wordInvCount_cons, ← wordDimVec_cons,
      ← hw]

/-- Word expansion of `(∑_i Z_i)^r` over all `m^r` words `w : Fin r → Fin m`. -/
theorem sum_pow_eq_sum_words_toricBrane {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    {m : ℕ} {q : K} {Z : Fin m → A} (hZ : IsToricBraneFamily q Z) (r : ℕ) :
    (∑ i : Fin m, Z i) ^ r =
      ∑ w : Fin r → Fin m, (q ^ (2 * wordInvCount w)) • orderedMonomial Z (wordDimVec w) := by
  induction r with
  | zero =>
    rw [pow_zero, Finset.univ_unique, Finset.sum_singleton,
      ← wordProd_eq_pow_invCount_smul_orderedMonomial hZ]; simp
  | succ r ih =>
    rw [pow_succ', ih, Finset.sum_mul]
    simp_rw [Finset.mul_sum, mul_smul_comm, toricBrane_mul_orderedMonomial hZ, smul_smul,
      ← pow_add, ← mul_add, add_comm (wordInvCount _), ← wordInvCount_cons, ← wordDimVec_cons]
    rw [← Fintype.sum_prod_type']
    exact Finset.sum_equiv (Fin.consEquiv fun _ : Fin (r + 1) ↦ Fin m) (by simp) fun _ _ ↦ rfl

/-- Exact combinatorial interpretation of `q`-multinomial coefficients: the number of words
`w : Fin r → Fin m` with dimension vector `d` and inversion count `n` equals
`(polyQMultinomial ℕ r d).coeff n`. -/
theorem card_words_eq_polyQMultinomial_coeff {m r : ℕ} (d : Fin m → ℕ) (n : ℕ) :
    ((Finset.univ : Finset (Fin r → Fin m)).filter
      fun w ↦ wordDimVec w = d ∧ wordInvCount w = n).card =
      (polyQMultinomial ℕ r d).coeff n := by
  classical
  let G := Multiplicative ℤ
  let R := MonoidAlgebra ℕ G
  let target : G := Multiplicative.ofAdd (2 * (n : ℤ))
  let ev : R →+ ℕ := (Finsupp.lapply target : (G →₀ ℕ) →ₗ[ℕ] ℕ).toAddMonoidHom.comp
    (MonoidAlgebra.coeffLinearEquiv ℕ).toAddMonoidHom
  let q : Rˣ :=
    { val := MonoidAlgebra.single (Multiplicative.ofAdd 1) 1
      inv := MonoidAlgebra.single (Multiplicative.ofAdd (-1)) 1
      val_inv := by rw [MonoidAlgebra.single_mul_single, ← ofAdd_add, add_neg_cancel, mul_one]; rfl
      inv_val := by
        rw [MonoidAlgebra.single_mul_single, ← ofAdd_add, neg_add_cancel, mul_one]; rfl }
  have hq_pow : ∀ k : ℕ, (q : R) ^ k =
      MonoidAlgebra.single (Multiplicative.ofAdd (k : ℤ)) 1 := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, ih, show (q : R) = MonoidAlgebra.single (Multiplicative.ofAdd 1) 1 from rfl,
        MonoidAlgebra.single_mul_single, ← ofAdd_add, mul_one, Nat.cast_succ]
  have hev_single : ∀ (g : G) (c : ℕ),
      ev (MonoidAlgebra.single g c) = if g = target then c else 0 := fun g c ↦ by
    change (Finsupp.single g c) target = _; exact Finsupp.single_apply
  have hword := congrArg (QuantumAffineSpace.coeff d)
    (sum_pow_eq_sum_words_toricBrane (isToricBraneFamily_quantumAffineSpace_gen q m) r)
  rw [toricBrane_quantumAffineSpace_coeff_sum_pow q m r d, map_sum] at hword
  simp only [map_smul, smul_eq_mul, orderedMonomial_quantumAffineSpace_gen,
    QuantumAffineSpace.coeff_basis, mul_ite, mul_one, mul_zero] at hword
  have hlhs : ev (qMultinomial ((q : R) ^ 2) r d) = (polyQMultinomial ℕ r d).coeff n := by
    rw [← eval₂_nat_polyQMultinomial ((q : R) ^ 2) r d, Polynomial.eval₂_eq_sum_range, map_sum]
    have hterm : ∀ k : ℕ, ev (((Nat.castRingHom R) ((polyQMultinomial ℕ r d).coeff k)) *
        ((q : R) ^ 2) ^ k) = if Multiplicative.ofAdd (2 * (k : ℤ)) = target then
        (polyQMultinomial ℕ r d).coeff k else 0 := fun k ↦ by
      rw [← pow_mul, hq_pow]
      change ev (MonoidAlgebra.single (Multiplicative.ofAdd (0 : ℤ)) _ *
        MonoidAlgebra.single (Multiplicative.ofAdd ((2 * k : ℕ) : ℤ)) 1) = _
      rw [MonoidAlgebra.single_mul_single, ← ofAdd_add, zero_add, mul_one, Nat.cast_mul,
        Nat.cast_ofNat, hev_single]
      rfl
    simp_rw [hterm]
    by_cases hle : n ≤ (polyQMultinomial ℕ r d).natDegree
    · rw [Finset.sum_eq_single n
        (fun k _ hkn ↦ ite_eq_right_iff.mpr fun h ↦
          absurd (by have := Multiplicative.ofAdd.injective h; omega : k = n) hkn)
        (fun hn_not ↦ absurd (Finset.mem_range.mpr (by omega)) hn_not),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · rw [Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ by
          have := Multiplicative.ofAdd.injective h; have := Finset.mem_range.mp hk; omega,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hrhs : ev (∑ x : Fin r → Fin m,
      if wordDimVec x = d then (q : R) ^ (2 * wordInvCount x) else 0) =
      ((Finset.univ : Finset (Fin r → Fin m)).filter
        fun w ↦ wordDimVec w = d ∧ wordInvCount w = n).card := by
    rw [map_sum, Finset.card_filter]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hwd : wordDimVec w = d
    · simp only [hwd, ↓reduceIte, true_and, hq_pow, hev_single, Nat.cast_mul, Nat.cast_ofNat]
      by_cases hinv : wordInvCount w = n
      · simp [hinv, target]
      · refine ite_eq_right_iff.mpr (fun h ↦ absurd ?_ hinv) |>.trans (by simp [hinv])
        have := Multiplicative.ofAdd.injective h; omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hwd, map_zero]
      exact (ite_eq_right_iff.mpr fun h : wordDimVec w = d ∧ wordInvCount w = n ↦
        absurd h.1 hwd).symm
  exact (hrhs.symm.trans (congrArg ev hword.symm)).trans hlhs

/-- When `∑ i, d i = r`, exactly `κ_n(d)` words in `Fin r → Fin m` map to degree `(d, n)`. -/
theorem card_words_eq_kappaCoeff {m r : ℕ} {d : Fin m → ℕ} (hd : ∑ i : Fin m, d i = r) (n : ℕ) :
    ((Finset.univ : Finset (Fin r → Fin m)).filter
      fun w ↦ wordDimVec w = d ∧ wordInvCount w = n).card = kappaCoeff d n := by
  rw [card_words_eq_polyQMultinomial_coeff, kappaCoeff_def, hd]

/-- Total `q`-degree `2 n + d · C · d + ∑_i l_i d_i` of a state in `(d, n)`-grading. -/
def qDegOfDimInv {m : ℕ} (C : Matrix (Fin m) (Fin m) ℤ) (l : Fin m → ℤ) (d : Fin m → ℕ)
    (n : ℕ) : ℤ :=
  2 * (n : ℤ) + quadForm C d + ∑ i : Fin m, l i * (d i : ℤ)

/-- Exact recovery of `n`-grading from total `q`-degree. -/
theorem nDeg_recover_from_qDeg {m : ℕ} (C : Matrix (Fin m) (Fin m) ℤ) (l : Fin m → ℤ)
    (d : Fin m → ℕ) (n : ℕ) :
    qDegOfDimInv C l d n - quadForm C d - ∑ i : Fin m, l i * (d i : ℤ) = 2 * (n : ℤ) ∧
      (qDegOfDimInv C l d n - quadForm C d - ∑ i : Fin m, l i * (d i : ℤ)) / 2 = (n : ℤ) := by
  have h : qDegOfDimInv C l d n - quadForm C d - ∑ i : Fin m, l i * (d i : ℤ) = 2 * (n : ℤ) := by
    unfold qDegOfDimInv; ring
  exact ⟨h, by rw [h, Int.mul_ediv_cancel_left _ (by decide)]⟩

/-- `sl_1`-pair degree-shift identity: for `Q = GeneralizedQuiver.ofMatrix C` with
`C (pairSecond i) (pairSecond i) = C (pairFirst i) (pairFirst i) + 1`, evaluating `: Z_{2i+1} x^d :`
vs `: Z_{2i} x^d :` under `x_{2i+1} = x_{2i} a^2 q^{-3} (-t)` shifts the weight by
`a^2 t q^{-2 + 2 d_{2i} + 2 ∑_j d_j (C_{2i+1, j} - C_{2i, j})}`. -/
theorem sl1Pair_ZOp_eval_shift {K : Type*} [Field K] {k : ℕ}
    (C : Matrix (Fin (1 + 2 * k)) (Fin (1 + 2 * k)) ℤ) (i : Fin k)
    (hdiag : C (pairSecond i) (pairSecond i) = C (pairFirst i) (pairFirst i) + 1)
    (a q : Kˣ) (t : K) (xVal : Fin (1 + 2 * k) → K)
    (hx : xVal (pairSecond i) = xVal (pairFirst i) * (a : K) ^ 2 * ((q⁻¹ : Kˣ) : K) ^ 3 * (-t))
    (d : Fin (1 + 2 * k) →₀ ℕ) :
    let Q := GeneralizedQuiver.ofMatrix C
    let d₂ : Fin (1 + 2 * k) →₀ ℕ := d + Finsupp.single (pairSecond i) 1
    let d₁ : Fin (1 + 2 * k) →₀ ℕ := d + Finsupp.single (pairFirst i) 1
    coeff d₂ (ZOp Q q (pairSecond i) (monomial d 1)) * (∏ u : Fin (1 + 2 * k), xVal u ^ (d₂ u)) =
      (a : K) ^ 2 * t *
        (q : K) ^ (-2 + 2 * (d (pairFirst i) : ℤ) +
          2 * ∑ j : Fin (1 + 2 * k), (d j : ℤ) * (C (pairSecond i) j - C (pairFirst i) j)) *
        (coeff d₁ (ZOp Q q (pairFirst i) (monomial d 1)) *
          ∏ u : Fin (1 + 2 * k), xVal u ^ (d₁ u)) := by
  classical
  intro Q d₂ d₁; dsimp only [d₂, d₁]
  rw [ZOp_monomial, ZOp_monomial, coeff_monomial_same, coeff_monomial_same]
  simp only [Q, GeneralizedQuiver.ofMatrix_arrows, mul_one, Units.val_zpow_eq_zpow_val]
  have hprod : ∀ u : Fin (1 + 2 * k),
      (∏ v : Fin (1 + 2 * k), xVal v ^ ((d + Finsupp.single u 1 : Fin (1 + 2 * k) →₀ ℕ) v)) =
        xVal u * ∏ v : Fin (1 + 2 * k), xVal v ^ (d v) := fun u ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
      ← Finset.mul_prod_erase Finset.univ (fun v ↦ xVal v ^ (d v)) (Finset.mem_univ u),
      Finsupp.add_apply, Finsupp.single_eq_same, pow_add, pow_one, mul_comm (xVal u ^ (d u)),
      mul_assoc]
    congr 2; exact Finset.prod_congr rfl fun v hv ↦ by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.mem_erase.mp hv).1, add_zero]
  have hlt_split : (∑ j : Fin (1 + 2 * k),
        (C (pairSecond i) j + if j < pairSecond i then 1 else 0) * (d j : ℤ)) =
      (d (pairFirst i) : ℤ) +
        (∑ j : Fin (1 + 2 * k), (d j : ℤ) * (C (pairSecond i) j - C (pairFirst i) j)) +
        ∑ j : Fin (1 + 2 * k), (C (pairFirst i) j + if j < pairFirst i then 1 else 0) * (d j : ℤ) :=
    by
    have hind : ∀ j : Fin (1 + 2 * k), (if j < pairSecond i then (1 : ℤ) else 0) =
        (if j < pairFirst i then 1 else 0) + (if j = pairFirst i then 1 else 0) := fun j ↦ by
      simp only [Fin.lt_def, Fin.ext_iff, pairFirst_val, pairSecond_val]; split_ifs <;> omega
    trans ∑ j : Fin (1 + 2 * k), ((if j = pairFirst i then (d j : ℤ) else 0) +
        (d j : ℤ) * (C (pairSecond i) j - C (pairFirst i) j) +
        (C (pairFirst i) j + if j < pairFirst i then 1 else 0) * (d j : ℤ))
    · exact Finset.sum_congr rfl fun j _ ↦ by rw [hind j]; split_ifs <;> ring
    · simp_rw [Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq' Finset.univ (pairFirst i),
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h]
  rw [hprod (pairSecond i), hprod (pairFirst i), hx, hdiag,
    zpow_add₀ (neg_ne_zero.mpr q.ne_zero), zpow_one, hlt_split]
  have hqinv : ((q⁻¹ : Kˣ) : K) ^ 3 = (q : K) ^ (-3 : ℤ) := by
    rw [Units.val_inv_eq_inv_val, inv_pow, ← zpow_natCast, ← zpow_neg]; rfl
  have hqexp : (-(q : K)) * ((q⁻¹ : Kˣ) : K) ^ 3 *
      (q : K) ^ (2 * ((d (pairFirst i) : ℤ) +
        (∑ j : Fin (1 + 2 * k), (d j : ℤ) * (C (pairSecond i) j - C (pairFirst i) j)) +
        ∑ j : Fin (1 + 2 * k),
          (C (pairFirst i) j + if j < pairFirst i then 1 else 0) * (d j : ℤ))) =
      (-1 : K) * (q : K) ^ (-2 + 2 * (d (pairFirst i) : ℤ) +
        2 * ∑ j : Fin (1 + 2 * k), (d j : ℤ) * (C (pairSecond i) j - C (pairFirst i) j)) *
      (q : K) ^ (2 * ∑ j : Fin (1 + 2 * k),
        (C (pairFirst i) j + if j < pairFirst i then 1 else 0) * (d j : ℤ)) := by
    rw [hqinv, show -(q : K) = (-1 : K) * (q : K) ^ (1 : ℤ) by simp,
      mul_assoc (-1 : K), ← zpow_add₀ q.ne_zero, mul_assoc (-1 : K), ← zpow_add₀ q.ne_zero,
      mul_assoc (-1 : K), ← zpow_add₀ q.ne_zero]; congr 2; ring
  linear_combination ((-(q : K)) ^ C (pairFirst i) (pairFirst i) * xVal (pairFirst i) *
    (a : K) ^ 2 * (-t) * ∏ v : Fin (1 + 2 * k), xVal v ^ d v) * hqexp

end ToricBraneGrading

/-! ### Section 4: §5.3 Spectral Sequence Differentials and Trefoil Verification -/

section FreeGroupBasis

/-- Map sending a word `w : Fin r → Fin m` to `a_{w 0} ⋯ a_{w (r - 1)}` in `FreeGroup (Fin m)`. -/
def wordToFreeGroup {m r : ℕ} (w : Fin r → Fin m) : FreeGroup (Fin m) :=
  (List.ofFn fun pos ↦ FreeGroup.of (w pos)).prod
lemma wordToFreeGroup_def {m r : ℕ} (w : Fin r → Fin m) :
    wordToFreeGroup w = (List.ofFn fun pos ↦ FreeGroup.of (w pos)).prod := by rfl

private lemma toWord_map_of_prod {α : Type*} [DecidableEq α] (L : List α) :
    ((L.map FreeGroup.of).prod).toWord = L.map fun a ↦ (a, true) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, show FreeGroup.of a = FreeGroup.mk [(a, true)] from rfl,
      FreeGroup.toWord_mk_mul_eq, ih]; cases t <;> simp

/-- All positive generator words `a_{w 0} ⋯ a_{w (r - 1)}` are distinct in `FreeGroup (Fin m)`. -/
theorem wordToFreeGroup_injective {m r : ℕ} :
    Function.Injective (wordToFreeGroup (m := m) (r := r)) := by
  intro w₁ w₂ h
  have hw := congrArg FreeGroup.toWord h
  have hm : ∀ w : Fin r → Fin m,
      (List.ofFn fun pos ↦ FreeGroup.of (w pos)) = (List.ofFn w).map FreeGroup.of :=
    fun w ↦ (List.map_ofFn (f := w) (g := FreeGroup.of)).symm
  rw [wordToFreeGroup_def, wordToFreeGroup_def, hm w₁, hm w₂, toWord_map_of_prod,
    toWord_map_of_prod, List.map_ofFn, List.map_ofFn] at hw
  funext pos
  simpa [Function.comp_def] using congrArg (fun L : List (Fin m × Bool) ↦ L[pos.val]?) hw

/-- Group-ring element `(a_1 + ⋯ + a_m)^r` in `MonoidAlgebra K (FreeMonoid (Fin m))`. -/
noncomputable def freeMonoidSumPow (K : Type*) [Semiring K] (m r : ℕ) :
    MonoidAlgebra K (FreeMonoid (Fin m)) :=
  (∑ i : Fin m, MonoidAlgebra.of K (FreeMonoid (Fin m)) (FreeMonoid.of i)) ^ r

/-- Group-ring element `g_r = (a_1 + ⋯ + a_m)^r` in `MonoidAlgebra K (FreeGroup (Fin m))`. -/
noncomputable def freeGroupSumPow (K : Type*) [Semiring K] (m r : ℕ) :
    MonoidAlgebra K (FreeGroup (Fin m)) :=
  (∑ i : Fin m, MonoidAlgebra.of K (FreeGroup (Fin m)) (FreeGroup.of i)) ^ r
lemma freeGroupSumPow_def (K : Type*) [Semiring K] (m r : ℕ) :
    freeGroupSumPow K m r =
      (∑ i : Fin m, MonoidAlgebra.of K (FreeGroup (Fin m)) (FreeGroup.of i)) ^ r := by rfl

/-- Expansion `g_r = ∑_{w : Fin r → Fin m} wordToFreeGroup w` in `K[F_m]`. -/
theorem freeGroupSumPow_eq_sum_words (K : Type*) [Semiring K] (m r : ℕ) :
    freeGroupSumPow K m r =
      ∑ w : Fin r → Fin m, MonoidAlgebra.single (wordToFreeGroup w) (1 : K) := by
  rw [freeGroupSumPow_def]; induction r with
  | zero =>
    rw [pow_zero, Finset.univ_unique, Finset.sum_singleton,
      show wordToFreeGroup (default : Fin 0 → Fin m) = 1 by simp [wordToFreeGroup_def]]; rfl
  | succ r ih =>
    rw [pow_succ', ih, Finset.sum_mul]
    simp_rw [Finset.mul_sum, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul]
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_equiv (Fin.consEquiv fun _ : Fin (r + 1) ↦ Fin m) (by simp) fun _ _ ↦ ?_
    congr 1; rw [wordToFreeGroup_def, wordToFreeGroup_def, List.ofFn_succ, List.prod_cons]; rfl

/-- Over `ℤ`, `g_r = (a_1 + ⋯ + a_m)^r` is the sum of `m^r` distinct monomials in `ℤ[F_m]`, each
occurring with coefficient `1`. -/
theorem freeGroupSumPow_support_card (m r : ℕ) :
    let wordEmb : (Fin r → Fin m) ↪ FreeGroup (Fin m) :=
      ⟨wordToFreeGroup, wordToFreeGroup_injective⟩
    (freeGroupSumPow ℤ m r).coeff.support = Finset.univ.map wordEmb ∧
      (∀ w : Fin r → Fin m, (freeGroupSumPow ℤ m r).coeff (wordToFreeGroup w) = 1) ∧
      (freeGroupSumPow ℤ m r).coeff.support.card = m ^ r := by
  classical
  intro wordEmb
  let ev (g : FreeGroup (Fin m)) : MonoidAlgebra ℤ (FreeGroup (Fin m)) →+ ℤ :=
    (Finsupp.lapply g : (FreeGroup (Fin m) →₀ ℤ) →ₗ[ℤ] ℤ).toAddMonoidHom.comp
      (MonoidAlgebra.coeffLinearEquiv ℤ).toAddMonoidHom
  have hcoeff : ∀ g : FreeGroup (Fin m), (freeGroupSumPow ℤ m r).coeff g =
      if g ∈ Finset.univ.map wordEmb then 1 else 0 := fun g ↦ by
    change ev g (freeGroupSumPow ℤ m r) = _
    rw [freeGroupSumPow_eq_sum_words, map_sum]
    have hev : ∀ w : Fin r → Fin m, ev g (MonoidAlgebra.single (wordToFreeGroup w) 1) =
        if wordToFreeGroup w = g then 1 else 0 := fun w ↦ by
      change (Finsupp.single (wordToFreeGroup w) 1) g = _; exact Finsupp.single_apply
    simp_rw [hev]
    by_cases hg : g ∈ Finset.univ.map wordEmb
    · obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hg
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hg h]
      dsimp only [wordEmb, Function.Embedding.coeFn_mk]
      rw [Finset.sum_eq_single w
          (fun w' _ hw' ↦ ite_eq_right_iff.mpr fun heq ↦
            absurd (wordToFreeGroup_injective heq) hw')
          (fun hnot ↦ absurd (Finset.mem_univ w) hnot),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hg]
      exact Finset.sum_eq_zero fun w hw ↦ ite_eq_right_iff.mpr fun heq ↦
        absurd (Finset.mem_map.mpr ⟨w, hw, heq⟩) hg
  have hsupp : (freeGroupSumPow ℤ m r).coeff.support = Finset.univ.map wordEmb := by
    ext g; rw [Finsupp.mem_support_iff, hcoeff g]
    by_cases hg : g ∈ Finset.univ.map wordEmb <;> simp [hg]
  refine ⟨hsupp, fun w ↦ ?_, by rw [hsupp, Finset.card_map, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]⟩
  rw [hcoeff]; exact ite_eq_left_iff.mpr fun h ↦
    absurd (Finset.mem_map.mpr ⟨w, Finset.mem_univ w, rfl⟩) h

end FreeGroupBasis

section SpectralSequenceDifferentials

/-- Model `r`-th homology page `H_r` of dimension `(1 + 2k)^r` spanned by words in the spectator
node `0` and `k` `sl_1` pairs `(pairFirst i, pairSecond i)`. -/
abbrev HomologyPage (K : Type*) [CommRing K] (k r : ℕ) : Type _ :=
  (Fin r → Fin (1 + 2 * k)) →₀ K

private def classifyNode {k : ℕ} (v : Fin (1 + 2 * k)) : Option (Fin k ⊕ Fin k) :=
  if hv : v.val = 0 then none
  else if v.val % 2 = 1 then some (Sum.inl ⟨(v.val - 1) / 2, by omega⟩)
  else some (Sum.inr ⟨(v.val - 2) / 2, by omega⟩)

@[simp] private lemma classifyNode_zero {k : ℕ} :
    classifyNode (0 : Fin (1 + 2 * k)) = none := by simp [classifyNode]
@[simp] private lemma classifyNode_pairFirst {k : ℕ} (i : Fin k) :
    classifyNode (pairFirst i) = some (Sum.inl i) := by
  unfold classifyNode; split_ifs with h0 hodd <;>
    [simp [pairFirst_val] at h0; (congr 2; ext; simp [pairFirst_val]);
      (exfalso; simp [pairFirst_val] at hodd)]
@[simp] private lemma classifyNode_pairSecond {k : ℕ} (i : Fin k) :
    classifyNode (pairSecond i) = some (Sum.inr i) := by
  unfold classifyNode; split_ifs with h0 hodd <;>
    [simp [pairSecond_val] at h0; (exfalso; simp [pairSecond_val] at hodd);
      (congr 2; ext; simp [pairSecond_val])]

private lemma fin_one_add_two_mul_cases {k : ℕ} (v : Fin (1 + 2 * k)) :
    v = 0 ∨ (∃ i : Fin k, v = pairFirst i) ∨ (∃ i : Fin k, v = pairSecond i) := by
  by_cases hv0 : v.val = 0
  · exact Or.inl (Fin.ext hv0)
  · by_cases hpar : v.val % 2 = 1
    · exact Or.inr (Or.inl ⟨⟨(v.val - 1) / 2, by omega⟩, Fin.ext (by simp; omega)⟩)
    · exact Or.inr (Or.inr ⟨⟨(v.val - 2) / 2, by omega⟩, Fin.ext (by simp; omega)⟩)

private def downFirstStep {k r : ℕ} (w : Fin (r + 1) → Fin (1 + 2 * k)) :
    Option (Fin (r + 1) → Fin (1 + 2 * k)) :=
  match classifyNode (w 0) with
  | some (Sum.inr i) => some (Fin.cons (pairFirst i) (Fin.tail w))
  | _ => none

private def downHomotopyStep {k r : ℕ} (w : Fin (r + 1) → Fin (1 + 2 * k)) :
    Option (Fin (r + 1) → Fin (1 + 2 * k)) :=
  match classifyNode (w 0) with
  | some (Sum.inl i) => some (Fin.cons (pairSecond i) (Fin.tail w))
  | _ => none

/-- Single-step differential `d_{r + 1} : H_{r + 1} → H_{r + 1}`, acting on `w 0` via `0 ↦ 0`,
`pairFirst i ↦ 0`, and `pairSecond i ↦ pairFirst i`. -/
noncomputable def spectralDiffDown (K : Type*) [CommRing K] (k r : ℕ) :
    Module.End K (HomologyPage K k (r + 1)) :=
  Finsupp.lsum K fun w : Fin (r + 1) → Fin (1 + 2 * k) ↦
    LinearMap.toSpanSingleton K _
      (match downFirstStep w with | some w' => Finsupp.single w' 1 | none => 0)

@[simp] theorem spectralDiffDown_single_zero (K : Type*) [CommRing K] (k r : ℕ)
    (u : Fin r → Fin (1 + 2 * k)) (c : K) :
    spectralDiffDown K k r (Finsupp.single (Fin.cons 0 u) c) = 0 := by
  simp [spectralDiffDown, downFirstStep]

@[simp] theorem spectralDiffDown_single_pairFirst (K : Type*) [CommRing K] (k r : ℕ) (i : Fin k)
    (u : Fin r → Fin (1 + 2 * k)) (c : K) :
    spectralDiffDown K k r (Finsupp.single (Fin.cons (pairFirst i) u) c) = 0 := by
  simp [spectralDiffDown, downFirstStep]

@[simp] theorem spectralDiffDown_single_pairSecond (K : Type*) [CommRing K] (k r : ℕ) (i : Fin k)
    (u : Fin r → Fin (1 + 2 * k)) (c : K) :
    spectralDiffDown K k r (Finsupp.single (Fin.cons (pairSecond i) u) c) =
      Finsupp.single (Fin.cons (pairFirst i) u) c := by
  simp [spectralDiffDown, downFirstStep]

/-- Nilpotency `d_{r + 1}^2 = 0` of the single-step differential. -/
theorem spectralDiffDown_sq_zero (K : Type*) [CommRing K] (k r : ℕ) :
    spectralDiffDown K k r ∘ₗ spectralDiffDown K k r = 0 := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun c ↦ ?_
  rw [← Fin.cons_self_tail w]
  rcases fin_one_add_two_mul_cases (w 0) with h0 | ⟨i, h1⟩ | ⟨i, h2⟩ <;> simp [*]

/-- Exact `(d, n)`-degree shift under `spectralDiffDown`: sending `w = Fin.cons (pairSecond i) u`
to `w' = Fin.cons (pairFirst i) u` shifts `d_{2i} ↦ d_{2i} + 1`, `d_{2i + 1} ↦ d_{2i + 1} - 1`,
and `n ↦ n - d_{2i}`. -/
theorem spectralDiffDown_deg_shift {k r : ℕ} (i : Fin k) (u : Fin r → Fin (1 + 2 * k)) :
    let w := Fin.cons (pairSecond i) u
    let w' := Fin.cons (pairFirst i) u
    wordDimVec w' (pairFirst i) = wordDimVec w (pairFirst i) + 1 ∧
      1 ≤ wordDimVec w (pairSecond i) ∧
      wordDimVec w' (pairSecond i) = wordDimVec w (pairSecond i) - 1 ∧
      (∀ j : Fin (1 + 2 * k), j ≠ pairFirst i → j ≠ pairSecond i →
        wordDimVec w' j = wordDimVec w j) ∧
      wordDimVec w (pairFirst i) ≤ wordInvCount w ∧
      wordInvCount w' = wordInvCount w - wordDimVec w (pairFirst i) := by
  intro w w'
  have hne : pairFirst i ≠ pairSecond i := by simp [Fin.ext_iff, pairFirst_val, pairSecond_val]
  have hw_d := wordDimVec_cons (pairSecond i) u
  have hw'_d := wordDimVec_cons (pairFirst i) u
  have hd_first : wordDimVec w (pairFirst i) = wordDimVec u (pairFirst i) := by
    rw [show w = Fin.cons (pairSecond i) u from rfl, hw_d, Function.update_of_ne hne]
  have hflt : Finset.univ.filter (· < pairSecond i) =
      insert (pairFirst i) (Finset.univ.filter (· < pairFirst i)) := by
    ext j; simp [Fin.lt_def, Fin.ext_iff, pairFirst_val, pairSecond_val]; omega
  have hinv_eq : wordInvCount w = wordDimVec w (pairFirst i) + wordInvCount w' := by
    rw [show w = Fin.cons (pairSecond i) u from rfl, show w' = Fin.cons (pairFirst i) u from rfl,
      wordInvCount_cons, wordInvCount_cons, hflt, Finset.sum_insert (by simp), hd_first, add_assoc]
  refine ⟨by rw [show w' = _ from rfl, hw'_d, Function.update_self, hd_first],
    by rw [show w = _ from rfl, hw_d, Function.update_self]; omega,
    by rw [show w' = _ from rfl, show w = _ from rfl, hw'_d, hw_d,
      Function.update_of_ne hne.symm, Function.update_self]; omega,
    fun j hj1 hj2 ↦ by rw [show w' = _ from rfl, show w = _ from rfl, hw'_d, hw_d,
      Function.update_of_ne hj1, Function.update_of_ne hj2],
    by omega, by omega⟩

/-- Canonical homology isomorphism `H*(H_{r + 1}, d_{r + 1}) ≃ₗ[K] H_r`, identifying homology
classes with spectator-prefixed words `0 :: u`. -/
noncomputable def spectralDiffDownHomologyEquiv (K : Type*) [CommRing K] (k r : ℕ) :
    (LinearMap.ker (spectralDiffDown K k r) ⧸
      diffImInKer (spectralDiffDown K k r) (spectralDiffDown_sq_zero K k r)) ≃ₗ[K]
    HomologyPage K k r :=
  homologyEquivOfContraction (spectralDiffDown K k r) (spectralDiffDown_sq_zero K k r)
    (Finsupp.lsum K fun w : Fin (r + 1) → Fin (1 + 2 * k) ↦
      LinearMap.toSpanSingleton K _ (if w 0 = 0 then Finsupp.single (Fin.tail w) 1 else 0))
    (Finsupp.lsum K fun u : Fin r → Fin (1 + 2 * k) ↦
      LinearMap.toSpanSingleton K _ (Finsupp.single (Fin.cons 0 u) 1))
    (Finsupp.lsum K fun w : Fin (r + 1) → Fin (1 + 2 * k) ↦
      LinearMap.toSpanSingleton K _
        (match downHomotopyStep w with | some w' => Finsupp.single w' 1 | none => 0))
    (Finsupp.lhom_ext' fun _ ↦ LinearMap.ext fun _ ↦ by simp)
    (Finsupp.lhom_ext' fun _ ↦ LinearMap.ext fun _ ↦ by simp)
    (Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun c ↦ by
      rw [← Fin.cons_self_tail w]
      rcases fin_one_add_two_mul_cases (w 0) with h0 | ⟨i, h1⟩ | ⟨i, h2⟩
      · simp [h0]
      · simp [h1]
      · simp [h2, (by simp [Fin.ext_iff, pairFirst_val] : pairFirst i ≠ 0)])
    (Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun c ↦ by
      rw [← Fin.cons_self_tail w]
      rcases fin_one_add_two_mul_cases (w 0) with h0 | ⟨i, h1⟩ | ⟨i, h2⟩
      · simp [h0, downHomotopyStep]
      · simp [h1, (by simp [Fin.ext_iff, pairFirst_val] : pairFirst i ≠ 0), downHomotopyStep]
      · simp [h2, (by simp [Fin.ext_iff, pairSecond_val] : pairSecond i ≠ 0), downHomotopyStep])

private def nonZeroPrefixPositions {k r : ℕ} (l : ℕ) (w : Fin r → Fin (1 + 2 * k)) :
    Finset (Fin r) :=
  Finset.univ.filter fun pos ↦ pos.val < l ∧ w pos ≠ 0

private def firstNonZeroPos {k r : ℕ} (l : ℕ) (w : Fin r → Fin (1 + 2 * k)) : Option (Fin r) :=
  if h : (nonZeroPrefixPositions l w).Nonempty then some ((nonZeroPrefixPositions l w).min' h)
  else none

private lemma firstNonZeroPos_eq_none {k r : ℕ} {l : ℕ} {w : Fin r → Fin (1 + 2 * k)}
    (h0 : ∀ p : Fin r, p.val < l → w p = 0) : firstNonZeroPos l w = none := by
  have hemp : ¬ (nonZeroPrefixPositions l w).Nonempty := fun ⟨p, hp⟩ ↦
    (Finset.mem_filter.mp hp).2.2 (h0 p (Finset.mem_filter.mp hp).2.1)
  simp [firstNonZeroPos, hemp]

private lemma firstNonZeroPos_eq_some {k r : ℕ} {l : ℕ} {w : Fin r → Fin (1 + 2 * k)}
    {pos : Fin r} (hlt : pos.val < l) (hne : w pos ≠ 0)
    (hfirst : ∀ p : Fin r, p < pos → w p = 0) : firstNonZeroPos l w = some pos := by
  have hmem : pos ∈ nonZeroPrefixPositions l w :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hne⟩
  have hnonemp : (nonZeroPrefixPositions l w).Nonempty := ⟨pos, hmem⟩
  have hmin : (nonZeroPrefixPositions l w).min' hnonemp = pos :=
    le_antisymm (Finset.min'_le _ pos hmem) (by
      by_contra hgt
      exact (Finset.mem_filter.mp (Finset.min'_mem _ hnonemp)).2.2 (hfirst _ (lt_of_not_ge hgt)))
  simp [firstNonZeroPos, hnonemp, hmin]

private lemma firstNonZeroPos_spec {k r : ℕ} {l : ℕ} {w : Fin r → Fin (1 + 2 * k)} :
    (firstNonZeroPos l w = none ∧ ∀ p : Fin r, p.val < l → w p = 0) ∨
      ∃ pos : Fin r, firstNonZeroPos l w = some pos ∧ pos.val < l ∧ w pos ≠ 0 ∧
        ∀ p : Fin r, p < pos → w p = 0 := by
  by_cases hne : (nonZeroPrefixPositions l w).Nonempty
  · let pos := (nonZeroPrefixPositions l w).min' hne
    have hmem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
    refine Or.inr ⟨pos, by simp [firstNonZeroPos, hne, pos], hmem.2.1, hmem.2.2, fun p hp ↦ ?_⟩
    by_contra hwp
    exact not_le_of_gt hp (Finset.min'_le _ p
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hp hmem.2.1, hwp⟩))
  · refine Or.inl ⟨by simp [firstNonZeroPos, hne], fun p hp ↦ ?_⟩
    by_contra hwp; exact hne ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hwp⟩⟩

private def multiDiffOnWord {k r : ℕ} (l : ℕ) (w : Fin r → Fin (1 + 2 * k)) :
    Option (Fin r → Fin (1 + 2 * k)) :=
  match firstNonZeroPos l w with
  | some pos =>
    match classifyNode (w pos) with
    | some (Sum.inl i) => some (Function.update w pos (pairSecond i))
    | _ => none
  | none => none

private def multiHomotopyOnWord {k r : ℕ} (l : ℕ) (w : Fin r → Fin (1 + 2 * k)) :
    Option (Fin r → Fin (1 + 2 * k)) :=
  match firstNonZeroPos l w with
  | some pos =>
    match classifyNode (w pos) with
    | some (Sum.inr i) => some (Function.update w pos (pairFirst i))
    | _ => none
  | none => none

/-- Two-step operator expansion `tildePrSeries Q q (r + 2) =
(Z₁^2 + Z₁ Z_{sl_1} + Z_{sl_1} Z₁ + Z_{sl_1}^2) (tildePrSeries Q q r)`. -/
theorem tildePrSeries_step_two {K : Type*} [Field K] {m : ℕ} (Q : GeneralizedQuiver (m + 1))
    (q : Kˣ) (r : ℕ) :
    let Z₁ := ZOp Q q 0
    let Zsl1 := ZTotal Q q - Z₁
    tildePrSeries Q q (r + 2) =
      (Z₁ ^ 2 + Z₁ * Zsl1 + Zsl1 * Z₁ + Zsl1 ^ 2) (tildePrSeries Q q r) := by
  intro Z₁ Zsl1
  have hZ : ZTotal Q q = Z₁ + Zsl1 := by dsimp only [Z₁, Zsl1]; abel
  rw [show r + 2 = 2 + r by omega, tildePrSeries_def, tildePrSeries_def, pow_add,
    mul_apply_eq_comp, hZ, sq, add_mul, mul_add, mul_add, ← sq, ← sq]; congr 1; abel

/-- Multi-step differential `d_{r, l} : H_r → H_r`: inspects the first non-spectator letter among
the first `l` positions of `w`, mapping `pairFirst i` to `pairSecond i` at that position and
vanishing on `pairSecond i` and on `Z_1^l P_{r - l}`. -/
noncomputable def spectralDiffMulti (K : Type*) [CommRing K] (k r l : ℕ) :
    Module.End K (HomologyPage K k r) :=
  Finsupp.lsum K fun w : Fin r → Fin (1 + 2 * k) ↦
    LinearMap.toSpanSingleton K _
      (match multiDiffOnWord l w with | some w' => Finsupp.single w' 1 | none => 0)

/-- At `l = 1`, `spectralDiffMulti` satisfies `0 ↦ 0`, `pairFirst i ↦ pairSecond i`, and
`pairSecond i ↦ 0` on the initial position. -/
theorem spectralDiffMulti_one (K : Type*) [CommRing K] (k r : ℕ) (i : Fin k)
    (u : Fin r → Fin (1 + 2 * k)) (c : K) :
    spectralDiffMulti K k (r + 1) 1 (Finsupp.single (Fin.cons 0 u) c) = 0 ∧
      spectralDiffMulti K k (r + 1) 1 (Finsupp.single (Fin.cons (pairFirst i) u) c) =
        Finsupp.single (Fin.cons (pairSecond i) u) c ∧
      spectralDiffMulti K k (r + 1) 1 (Finsupp.single (Fin.cons (pairSecond i) u) c) = 0 := by
  let w₀ : Fin (r + 1) → Fin (1 + 2 * k) := Fin.cons 0 u
  let w₁ : Fin (r + 1) → Fin (1 + 2 * k) := Fin.cons (pairFirst i) u
  let w₂ : Fin (r + 1) → Fin (1 + 2 * k) := Fin.cons (pairSecond i) u
  have h0 : firstNonZeroPos 1 w₀ = none := firstNonZeroPos_eq_none fun p hp ↦ by
    have hp0 : p = 0 := Fin.ext (Nat.lt_one_iff.mp hp); rw [hp0]; rfl
  have h1 : firstNonZeroPos 1 w₁ = some 0 := firstNonZeroPos_eq_some (by simp)
    (by simp [w₁, Fin.ext_iff, pairFirst_val])
    (fun p hp ↦ absurd hp (not_lt_of_ge (Fin.zero_le p)))
  have h2 : firstNonZeroPos 1 w₂ = some 0 := firstNonZeroPos_eq_some (by simp)
    (by simp [w₂, Fin.ext_iff, pairSecond_val])
    (fun p hp ↦ absurd hp (not_lt_of_ge (Fin.zero_le p)))
  have hupd : Function.update w₁ 0 (pairSecond i) = w₂ := by
    ext p; refine Fin.cases (by simp [w₁, w₂]) (fun _ ↦ by simp [w₁, w₂]) p
  change spectralDiffMulti K k (r + 1) 1 (Finsupp.single w₀ c) = 0 ∧
    spectralDiffMulti K k (r + 1) 1 (Finsupp.single w₁ c) = Finsupp.single w₂ c ∧
    spectralDiffMulti K k (r + 1) 1 (Finsupp.single w₂ c) = 0
  exact ⟨by simp [spectralDiffMulti, multiDiffOnWord, h0],
    by simp [spectralDiffMulti, multiDiffOnWord, h1, w₁, hupd],
    by simp [spectralDiffMulti, multiDiffOnWord, h2, w₂]⟩

/-- Nilpotency `(spectralDiffMulti K k r l)^2 = 0` for all `k, r, l`. -/
theorem spectralDiffMulti_sq_zero (K : Type*) [CommRing K] (k r l : ℕ) :
    spectralDiffMulti K k r l ∘ₗ spectralDiffMulti K k r l = 0 := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun c ↦ ?_
  rcases firstNonZeroPos_spec (l := l) (w := w) with ⟨hnone, _⟩ | ⟨pos, hpos, hlt, hne, hfirst⟩
  · simp [spectralDiffMulti, multiDiffOnWord, hnone]
  · rcases fin_one_add_two_mul_cases (w pos) with h0 | ⟨i, h1⟩ | ⟨i, h2⟩
    · exact absurd h0 hne
    · have hw' : firstNonZeroPos l (Function.update w pos (pairSecond i)) = some pos :=
        firstNonZeroPos_eq_some hlt (by simp [Fin.ext_iff, pairSecond_val])
          (fun p hp ↦ by rw [Function.update_of_ne (ne_of_lt hp), hfirst p hp])
      simp [spectralDiffMulti, multiDiffOnWord, hpos, h1, hw']
    · simp [spectralDiffMulti, multiDiffOnWord, hpos, h2]

/-- Prepend `l` spectator zeros `0` to a word `u : Fin (r - l) → Fin (1 + 2 * k)`. -/
def prependSpectators {k r l : ℕ} (_hl : l ≤ r) (u : Fin (r - l) → Fin (1 + 2 * k)) :
    Fin r → Fin (1 + 2 * k) :=
  fun pos ↦ if h : pos.val < l then 0 else u ⟨pos.val - l, by omega⟩

/-- Drop the first `l` letters of a word `w : Fin r → Fin (1 + 2 * k)` (`l ≤ r`). -/
def dropPrefix {k r l : ℕ} (hl : l ≤ r) (w : Fin r → Fin (1 + 2 * k)) :
    Fin (r - l) → Fin (1 + 2 * k) :=
  fun j ↦ w ⟨l + j.val, by omega⟩

/-- Canonical multi-step homology isomorphism `H*(H_r, d_{r, l}) ≃ₗ[K] H_{r - l}` for all
`l ≤ r`, identifying cohomology with `Z_1^l P_{r - l}`. -/
noncomputable def spectralDiffMultiHomologyEquiv (K : Type*) [CommRing K] (k : ℕ) {r l : ℕ}
    (hl : l ≤ r) :
    (LinearMap.ker (spectralDiffMulti K k r l) ⧸
      diffImInKer (spectralDiffMulti K k r l) (spectralDiffMulti_sq_zero K k r l)) ≃ₗ[K]
    HomologyPage K k (r - l) :=
  homologyEquivOfContraction (spectralDiffMulti K k r l) (spectralDiffMulti_sq_zero K k r l)
    (Finsupp.lsum K fun w : Fin r → Fin (1 + 2 * k) ↦
      LinearMap.toSpanSingleton K (HomologyPage K k (r - l))
        (match firstNonZeroPos l w with | some _ => 0 | none => Finsupp.single (dropPrefix hl w) 1))
    (Finsupp.lsum K fun u : Fin (r - l) → Fin (1 + 2 * k) ↦
      LinearMap.toSpanSingleton K (HomologyPage K k r) (Finsupp.single (prependSpectators hl u) 1))
    (Finsupp.lsum K fun w : Fin r → Fin (1 + 2 * k) ↦
      LinearMap.toSpanSingleton K (HomologyPage K k r)
        (match multiHomotopyOnWord l w with | some w' => Finsupp.single w' 1 | none => 0))
    (Finsupp.lhom_ext' fun u ↦ LinearMap.ext fun c ↦ by
      have hnone := firstNonZeroPos_eq_none (l := l) (w := prependSpectators hl u) fun p hp ↦ by
        simp [prependSpectators, hp]
      have hdrop : dropPrefix hl (prependSpectators hl u) = u := by
        ext j; simp [dropPrefix, prependSpectators]
      simp [hnone, hdrop])
    (Finsupp.lhom_ext' fun u ↦ LinearMap.ext fun c ↦ by
      have hnone := firstNonZeroPos_eq_none (l := l) (w := prependSpectators hl u) fun p hp ↦ by
        simp [prependSpectators, hp]
      simp [spectralDiffMulti, multiDiffOnWord, hnone])
    (Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun c ↦ by
      rcases firstNonZeroPos_spec (l := l) (w := w) with
        ⟨hnone, _⟩ | ⟨pos, hpos, hlt, hne, hfirst⟩
      · simp [spectralDiffMulti, multiDiffOnWord, hnone]
      · rcases fin_one_add_two_mul_cases (w pos) with h0 | ⟨i, h1⟩ | ⟨i, h2⟩
        · exact absurd h0 hne
        · have hw' : firstNonZeroPos l (Function.update w pos (pairSecond i)) = some pos :=
            firstNonZeroPos_eq_some hlt (by simp [Fin.ext_iff, pairSecond_val])
              (fun p hp ↦ by rw [Function.update_of_ne (ne_of_lt hp), hfirst p hp])
          simp [spectralDiffMulti, multiDiffOnWord, hpos, h1, hw']
        · simp [spectralDiffMulti, multiDiffOnWord, hpos, h2])
    (Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun c ↦ by
      rcases firstNonZeroPos_spec (l := l) (w := w) with
        ⟨hnone, h0all⟩ | ⟨pos, hpos, hlt, hne, hfirst⟩
      · have hprep : prependSpectators hl (dropPrefix hl w) = w := by
          funext p; simp only [prependSpectators, dropPrefix]
          split_ifs with hp
          · exact (h0all p hp).symm
          · congr 1; exact Fin.ext (by simp; omega)
        simp [spectralDiffMulti, multiDiffOnWord, multiHomotopyOnWord, hnone, hprep]
      · rcases fin_one_add_two_mul_cases (w pos) with h0 | ⟨i, h1⟩ | ⟨i, h2⟩
        · exact absurd h0 hne
        · have hw' : firstNonZeroPos l (Function.update w pos (pairSecond i)) = some pos :=
            firstNonZeroPos_eq_some hlt (by simp [Fin.ext_iff, pairSecond_val])
              (fun p hp ↦ by rw [Function.update_of_ne (ne_of_lt hp), hfirst p hp])
          simp [spectralDiffMulti, multiDiffOnWord, multiHomotopyOnWord, hpos, h1, hw',
            (by simp [h1] : Function.update (Function.update w pos (pairSecond i)) pos
              (pairFirst i) = w)]
        · have hw'' : firstNonZeroPos l (Function.update w pos (pairFirst i)) = some pos :=
            firstNonZeroPos_eq_some hlt (by simp [Fin.ext_iff, pairFirst_val])
              (fun p hp ↦ by rw [Function.update_of_ne (ne_of_lt hp), hfirst p hp])
          simp [spectralDiffMulti, multiDiffOnWord, multiHomotopyOnWord, hpos, h2, hw'',
            (by simp [h2] : Function.update (Function.update w pos (pairFirst i)) pos
              (pairSecond i) = w)])

end SpectralSequenceDifferentials

section RegradingAndTrefoil

/-- Triple `(a, q, t)` homological degree of a normal-ordered toric brane word
`Z_{w 0} ⋯ Z_{w (r - 1)}` under `x_i = x a^{a_i} q^{l_i} (-t)^{C_{ii}}`. -/
def wordTripleDeg {m r : ℕ} (C : Matrix (Fin m) (Fin m) ℤ) (aDeg lDeg : Fin m → ℤ)
    (w : Fin r → Fin m) : ℤ × ℤ × ℤ :=
  let d := wordDimVec w
  (∑ i : Fin m, aDeg i * (d i : ℤ),
    2 * (wordInvCount w : ℤ) + quadForm C d + ∑ i : Fin m, lDeg i * (d i : ℤ),
    ∑ i : Fin m, C i i * (d i : ℤ))

private lemma wordTripleDeg_cons {m r : ℕ} {C : Matrix (Fin m) (Fin m) ℤ} (hC : C.IsSymm)
    (aDeg lDeg : Fin m → ℤ) (a : Fin m) (u : Fin r → Fin m) :
    let d := wordDimVec u
    let (a₀, q₀, t₀) := wordTripleDeg C aDeg lDeg u
    wordTripleDeg C aDeg lDeg (Fin.cons a u) =
      (a₀ + aDeg a,
        q₀ + lDeg a + C a a + 2 * (∑ j ∈ Finset.univ.filter (· < a), (d j : ℤ)) +
          2 * ∑ j : Fin m, (d j : ℤ) * C a j,
        t₀ + C a a) := by
  have hd_eq : ∀ i : Fin m,
      (wordDimVec (Fin.cons a u) i : ℤ) = (wordDimVec u i : ℤ) + if i = a then 1 else 0 := by
    intro i; rw [wordDimVec_cons]; by_cases hi : i = a
    · subst hi; simp
    · rw [Function.update_of_ne hi, ite_eq_right_iff.mpr fun h ↦ absurd h hi, add_zero]
  have hlin : ∀ f : Fin m → ℤ, ∑ i : Fin m, f i * (wordDimVec (Fin.cons a u) i : ℤ) =
      (∑ i : Fin m, f i * (wordDimVec u i : ℤ)) + f a := fun f ↦ by
    simp_rw [hd_eq, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h]
  have hquad : quadForm C (wordDimVec (Fin.cons a u)) =
      quadForm C (wordDimVec u) + C a a + 2 * ∑ j : Fin m, (wordDimVec u j : ℤ) * C a j := by
    let Q := GeneralizedQuiver.ofMatrix C
    have hSym : Q.IsSymmetric :=
      (GeneralizedQuiver.isSymmetric_iff_arrows_isSymm Q).mpr (by simpa [Q] using hC)
    have hqExp : ∀ v : Fin m → ℕ,
        quadForm C v = Q.quadExp (Finsupp.equivFunOnFinite.symm v) := fun v ↦ by
      simp [quadForm_def, GeneralizedQuiver.quadExp_def, Q,
        GeneralizedQuiver.quadWeight_of_isStandard (GeneralizedQuiver.isStandard_ofMatrix C)]
    have hf : Finsupp.equivFunOnFinite.symm (wordDimVec (Fin.cons a u)) =
        Finsupp.equivFunOnFinite.symm (wordDimVec u) + Finsupp.single a 1 := by
      ext i; simp only [Finsupp.coe_equivFunOnFinite_symm, Finsupp.add_apply, wordDimVec_cons]
      by_cases hi : i = a
      · subst hi; simp
      · rw [Function.update_of_ne hi, Finsupp.single_eq_of_ne hi, add_zero]
    rw [hqExp, hf, Q.quadExp_add_single hSym, ← hqExp]
    simp only [Q, GeneralizedQuiver.quadWeight_of_isStandard
      (GeneralizedQuiver.isStandard_ofMatrix C), GeneralizedQuiver.ofMatrix_arrows,
      Finsupp.coe_equivFunOnFinite_symm]
    congr 2; exact Finset.sum_congr rfl fun j _ ↦ by ring
  dsimp only [wordTripleDeg]
  rw [wordInvCount_cons, Nat.cast_add, Nat.cast_sum, hlin aDeg, hlin lDeg, hlin (fun i ↦ C i i),
    hquad]
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- Spectator regrading theorem: for symmetric `C` with spectator `0` (`aDeg 0 = Σ`, `lDeg 0 = -Σ`),
prepending `0` to `u` shifts `(a, q, t)` by `(Σ, -Σ + C 0 0 + 2 ∑_j d_j C_{0j}, C 0 0)`. -/
theorem wordTripleDeg_cons_spectator {m r : ℕ} {C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ}
    (hC : C.IsSymm) (aDeg lDeg : Fin (m + 1) → ℤ) (Sigma : ℤ)
    (ha0 : aDeg 0 = Sigma) (hl0 : lDeg 0 = -Sigma) (u : Fin r → Fin (m + 1)) :
    let d := wordDimVec u
    let (a₀, q₀, t₀) := wordTripleDeg C aDeg lDeg u
    wordTripleDeg C aDeg lDeg (Fin.cons 0 u) =
      (a₀ + Sigma, q₀ - Sigma + C 0 0 + 2 * ∑ j : Fin (m + 1), (d j : ℤ) * C 0 j, t₀ + C 0 0) := by
  rw [wordTripleDeg_cons hC aDeg lDeg 0 u,
    show (Finset.univ.filter fun j : Fin (m + 1) ↦ j < 0) = ∅ by ext j; simp, Finset.sum_empty,
    ha0, hl0]
  exact Prod.ext (by ring) (Prod.ext (by ring) rfl)

/-- `sl_1`-pair word-degree shift: replacing `pairFirst i` by `pairSecond i` at the front of `u`
shifts `(a, q, t)` by `(2, -2 + 2 d_{2i} + 2 ∑_j d_j (C_{2i+1, j} - C_{2i, j}), 1)`. -/
theorem wordTripleDeg_cons_sl1Pair {k r : ℕ} {C : Matrix (Fin (1 + 2 * k)) (Fin (1 + 2 * k)) ℤ}
    (hC : C.IsSymm) (aDeg lDeg : Fin (1 + 2 * k) → ℤ) (i : Fin k)
    (hdiag : C (pairSecond i) (pairSecond i) = C (pairFirst i) (pairFirst i) + 1)
    (ha : aDeg (pairSecond i) = aDeg (pairFirst i) + 2)
    (hl : lDeg (pairSecond i) = lDeg (pairFirst i) - 3) (u : Fin r → Fin (1 + 2 * k)) :
    let d := wordDimVec u
    let (a₁, q₁, t₁) := wordTripleDeg C aDeg lDeg (Fin.cons (pairFirst i) u)
    wordTripleDeg C aDeg lDeg (Fin.cons (pairSecond i) u) =
      (a₁ + 2, q₁ - 2 + 2 * (d (pairFirst i) : ℤ) +
        2 * ∑ j : Fin (1 + 2 * k), (d j : ℤ) * (C (pairSecond i) j - C (pairFirst i) j),
        t₁ + 1) := by
  have hflt : Finset.univ.filter (· < pairSecond i) =
      insert (pairFirst i) (Finset.univ.filter (· < pairFirst i)) := by
    ext j; simp [Fin.lt_def, Fin.ext_iff, pairFirst_val, pairSecond_val]; omega
  have hsub : (∑ j : Fin (1 + 2 * k), (wordDimVec u j : ℤ) * C (pairSecond i) j) =
      (∑ j : Fin (1 + 2 * k), (wordDimVec u j : ℤ) * C (pairFirst i) j) +
        ∑ j : Fin (1 + 2 * k), (wordDimVec u j : ℤ) * (C (pairSecond i) j - C (pairFirst i) j) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [wordTripleDeg_cons hC aDeg lDeg (pairSecond i) u,
    wordTripleDeg_cons hC aDeg lDeg (pairFirst i) u, hflt, Finset.sum_insert (by simp), hsub,
    hdiag, ha, hl]
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- Trefoil `(a, q, t)` degree assignment for any word `w : Fin r → Fin 3`. -/
def trefoilWordDeg {r : ℕ} (w : Fin r → Fin 3) : ℤ × ℤ × ℤ :=
  wordTripleDeg trefoilQuiverMatrix ![2, 2, 4] ![-2, 0, -3] w

/-- Complete verification of the 12-row trefoil degree table (`H_1` and `H_2`), the 3 `d_2` pairs
`(Z_2 Z_i, Z_3 Z_i)` and their degree shifts, and the 3 surviving cycles
`(Z_1^2, Z_1 Z_2, Z_1 Z_3)` matching the spectator regrading shift of `H_1`. -/
theorem trefoil_homology_table :
    trefoilWordDeg ![0] = (2, -2, 0) ∧ trefoilWordDeg ![1] = (2, 2, 2) ∧
    trefoilWordDeg ![2] = (4, 0, 3) ∧ trefoilWordDeg ![0, 0] = (4, -4, 0) ∧
    trefoilWordDeg ![1, 1] = (4, 8, 4) ∧ trefoilWordDeg ![2, 2] = (8, 6, 6) ∧
    trefoilWordDeg ![0, 1] = (4, 2, 2) ∧ trefoilWordDeg ![1, 0] = (4, 4, 2) ∧
    trefoilWordDeg ![1, 2] = (6, 6, 5) ∧ trefoilWordDeg ![2, 1] = (6, 8, 5) ∧
    trefoilWordDeg ![0, 2] = (6, 0, 3) ∧ trefoilWordDeg ![2, 0] = (6, 2, 3) ∧
    (∀ b : Fin 3, spectralDiffDown ℤ 1 1 (Finsupp.single ![2, b] 1) = Finsupp.single ![1, b] 1) ∧
    (∀ b : Fin 3, spectralDiffDown ℤ 1 1 (Finsupp.single ![0, b] 1) = 0) ∧
    (∀ b : Fin 3, trefoilWordDeg ![2, b] =
      let (a₁, q₁, t₁) := trefoilWordDeg ![1, b]
      (a₁ + 2, q₁ - 2 + (if b = 1 then 2 else 0) + (if b = 2 then 2 else 0), t₁ + 1)) ∧
    (∀ b : Fin 3, trefoilWordDeg ![0, b] =
      let (a₀, q₀, t₀) := trefoilWordDeg ![b]
      (a₀ + 2, q₀ - 2 + (if b = 0 then 0 else 2), t₀)) := by
  have hdeg : ∀ {r : ℕ} (w : Fin r → Fin 3), trefoilWordDeg w =
      (∑ i : Fin 3, (![2, 2, 4] : Fin 3 → ℤ) i * (wordDimVec w i : ℤ),
        2 * (wordInvCount w : ℤ) +
          (∑ u : Fin 3, ∑ v : Fin 3, Matrix.of ![![0, 1, 1], ![1, 2, 2], ![1, 2, 3]] u v *
            (wordDimVec w u : ℤ) * (wordDimVec w v : ℤ)) +
          ∑ i : Fin 3, (![-2, 0, -3] : Fin 3 → ℤ) i * (wordDimVec w i : ℤ),
        ∑ i : Fin 3, Matrix.of ![![0, 1, 1], ![1, 2, 2], ![1, 2, 3]] i i * (wordDimVec w i : ℤ)) :=
    fun _ ↦ by rw [trefoilWordDeg, wordTripleDeg, quadForm_def, trefoilQuiverMatrix_def]
  have hcons : ∀ a b : Fin 3, (![a, b] : Fin 2 → Fin 3) = Fin.cons a ![b] := fun a b ↦ by
    ext i; fin_cases i <;> rfl
  have hp1 : (1 : Fin 3) = pairFirst (0 : Fin 1) := Fin.ext (by simp [pairFirst_val])
  have hp2 : (2 : Fin 3) = pairSecond (0 : Fin 1) := Fin.ext (by simp [pairSecond_val])
  have hpair : ∀ b : Fin 3,
      spectralDiffDown ℤ 1 1 (Finsupp.single ![2, b] 1) = Finsupp.single ![1, b] 1 := fun b ↦ by
    have h := spectralDiffDown_single_pairSecond ℤ 1 1 0 ![b] 1
    rwa [← hp2, ← hp1, ← hcons 2 b, ← hcons 1 b] at h
  have hspec : ∀ b : Fin 3, spectralDiffDown ℤ 1 1 (Finsupp.single ![0, b] 1) = 0 := fun b ↦ by
    rw [hcons 0 b]; exact spectralDiffDown_single_zero ℤ 1 1 ![b] 1
  simp only [hdeg]
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, hpair, hspec, by decide, by decide⟩

end RegradingAndTrefoil

end Papers.arxiv_2108_12645
