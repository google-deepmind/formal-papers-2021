module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonios Mitsopoulos, Michael Tsamparlis,
   "Integrable time-dependent central potentials", arXiv:2111.08624 (v2),
   https://arxiv.org/abs/2111.08624, DOI: https://doi.org/10.1016/j.physleta.2021.127825.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08624.Basic
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Generalized Killing Equations and Inverse Noether Correspondence

Formalization of the Appendix (`con.mot.subsec.killing.2`) and inverse Noether correspondence
(`NP.2`, `NP.4`) of `arXiv:2111.08624v2`:

1. Generalized Noether condition (`app.1`) and its exact equivalence with the generalized Killing
   equations (`con.mot.eq.kil3`, `con.mot.eq.kil4`) via acceleration-independence
   (`app1_iff_generalizedKillingEqs`).
2. The inverse Noether symmetry ansatz (`inverseNoetherXi`, `inverseNoetherEta`,
   `inverseNoetherGauge`), recovery of the QFI as the generalized Noether current
   (`generalizedNoetherCurrent_inverseNoether`), automatic satisfaction of `con.mot.eq.kil4`
   (`inverseNoether_kil4`), and equivalence between `con.mot.eq.kil3` and the direct-method PDEs
   (`inverseNoether_kil3_iff_qfiPdes`).
3. Concrete `n = 2` non-vacuity witnesses on the two-dimensional isotropic harmonic oscillator.

## Main declarations

* Generalized Killing & inverse Noether: `GeneralizedKillingEqOne`, `GeneralizedKillingEqTwo`,
  `generalizedNoetherLHS`, `generalizedNoetherRHS`, `app1_iff_generalizedKillingEqs`,
  `inverseNoetherXi`, `inverseNoetherEta`, `inverseNoetherGauge`, `generalizedNoetherCurrent`,
  `generalizedNoetherCurrent_inverseNoether`, `inverseNoether_kil4`,
  `inverseNoether_kil3_iff_qfiPdes`.
* `n = 2` witnesses: `harmonic2D_angMom_witness`, `harmonic2D_fradkin_witness`.

## Source correspondence

* `NP.2`, `NP.4`: `inverseNoetherXi`, `inverseNoetherEta`, `inverseNoetherGauge`,
  `generalizedNoetherCurrent_inverseNoether`.
* `app.1`, `con.mot.eq.kil3`, `con.mot.eq.kil4`: `generalizedNoetherLHS`, `generalizedNoetherRHS`,
  `GeneralizedKillingEqOne`, `GeneralizedKillingEqTwo`, `app1_iff_generalizedKillingEqs`,
  `inverseNoether_kil4`, `inverseNoether_kil3_iff_qfiPdes`.

## Formalization Notes

None in the sections formalized here.
-/

@[expose] public section

noncomputable section

open Filter Finset Topology

namespace Papers.arxiv_2111_08624

/-! ### 1. Generalized Killing Equations and Inverse Noether Correspondence -/

section GeneralizedKilling

variable {n : ℕ}

/-- First generalized Killing equation. -/
def GeneralizedKillingEqOne
    (L : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (xi : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (eta : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (t : ℝ) (q v : Fin n → ℝ) : Prop :=
  xi t q v * jetTimeDeriv L t q v +
    ∑ i : Fin n, eta t q v i * jetPosDeriv i L t q v +
    ∑ i : Fin n,
      (jetTimeDeriv (fun τ x w ↦ eta τ x w i) t q v +
        ∑ j : Fin n, v j * jetPosDeriv j (fun τ x w ↦ eta τ x w i) t q v -
        v i * jetTimeDeriv xi t q v -
        v i * ∑ j : Fin n, v j * jetPosDeriv j xi t q v) * jetVelDeriv i L t q v +
    L t q v * (jetTimeDeriv xi t q v + ∑ i : Fin n, v i * jetPosDeriv i xi t q v) =
  jetTimeDeriv f t q v + ∑ i : Fin n, v i * jetPosDeriv i f t q v

/-- Characterization of `GeneralizedKillingEqOne`. -/
theorem generalizedKillingEqOne_iff
    {L : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {xi : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {eta : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {t : ℝ} {q v : Fin n → ℝ} :
    GeneralizedKillingEqOne L xi eta f t q v ↔
      xi t q v * jetTimeDeriv L t q v +
        ∑ i : Fin n, eta t q v i * jetPosDeriv i L t q v +
        ∑ i : Fin n,
          (jetTimeDeriv (fun τ x w ↦ eta τ x w i) t q v +
            ∑ j : Fin n, v j * jetPosDeriv j (fun τ x w ↦ eta τ x w i) t q v -
            v i * jetTimeDeriv xi t q v -
            v i * ∑ j : Fin n, v j * jetPosDeriv j xi t q v) * jetVelDeriv i L t q v +
        L t q v * (jetTimeDeriv xi t q v + ∑ i : Fin n, v i * jetPosDeriv i xi t q v) =
      jetTimeDeriv f t q v + ∑ i : Fin n, v i * jetPosDeriv i f t q v :=
  Iff.rfl

/-- Second generalized Killing equation. -/
def GeneralizedKillingEqTwo
    (L : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (xi : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (eta : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (t : ℝ) (q v : Fin n → ℝ) : Prop :=
  ∀ j : Fin n,
    jetVelDeriv j xi t q v * L t q v +
      ∑ i : Fin n,
        (jetVelDeriv j (fun τ x w ↦ eta τ x w i) t q v -
          v i * jetVelDeriv j xi t q v) * jetVelDeriv i L t q v =
    jetVelDeriv j f t q v

/-- Characterization of `GeneralizedKillingEqTwo`. -/
theorem generalizedKillingEqTwo_iff
    {L : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {xi : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {eta : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {t : ℝ} {q v : Fin n → ℝ} :
    GeneralizedKillingEqTwo L xi eta f t q v ↔
      ∀ j : Fin n,
        jetVelDeriv j xi t q v * L t q v +
          ∑ i : Fin n,
            (jetVelDeriv j (fun τ x w ↦ eta τ x w i) t q v -
              v i * jetVelDeriv j xi t q v) * jetVelDeriv i L t q v =
        jetVelDeriv j f t q v :=
  Iff.rfl

/-- Left-hand side $\mathbf{X}^{[1]}(L) + \dot{\xi} L$ of the generalized Noether condition. -/
def generalizedNoetherLHS
    (L : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (xi : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (eta : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (t : ℝ) (q v a : Fin n → ℝ) : ℝ :=
  xi t q v * jetTimeDeriv L t q v +
    ∑ i : Fin n, eta t q v i * jetPosDeriv i L t q v +
    ∑ i : Fin n,
      ((jetTimeDeriv (fun τ x w ↦ eta τ x w i) t q v +
          ∑ j : Fin n, v j * jetPosDeriv j (fun τ x w ↦ eta τ x w i) t q v +
          ∑ j : Fin n, a j * jetVelDeriv j (fun τ x w ↦ eta τ x w i) t q v) -
        v i * (jetTimeDeriv xi t q v +
          ∑ j : Fin n, v j * jetPosDeriv j xi t q v +
          ∑ j : Fin n, a j * jetVelDeriv j xi t q v)) * jetVelDeriv i L t q v +
    L t q v * (jetTimeDeriv xi t q v +
      ∑ i : Fin n, v i * jetPosDeriv i xi t q v +
      ∑ j : Fin n, a j * jetVelDeriv j xi t q v)

/-- Definitional expansion of `generalizedNoetherLHS`. -/
theorem generalizedNoetherLHS_def
    (L : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (xi : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (eta : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (t : ℝ) (q v a : Fin n → ℝ) :
    generalizedNoetherLHS L xi eta t q v a =
      xi t q v * jetTimeDeriv L t q v +
        ∑ i : Fin n, eta t q v i * jetPosDeriv i L t q v +
        ∑ i : Fin n,
          ((jetTimeDeriv (fun τ x w ↦ eta τ x w i) t q v +
              ∑ j : Fin n, v j * jetPosDeriv j (fun τ x w ↦ eta τ x w i) t q v +
              ∑ j : Fin n, a j * jetVelDeriv j (fun τ x w ↦ eta τ x w i) t q v) -
            v i * (jetTimeDeriv xi t q v +
              ∑ j : Fin n, v j * jetPosDeriv j xi t q v +
              ∑ j : Fin n, a j * jetVelDeriv j xi t q v)) * jetVelDeriv i L t q v +
        L t q v * (jetTimeDeriv xi t q v +
          ∑ i : Fin n, v i * jetPosDeriv i xi t q v +
          ∑ j : Fin n, a j * jetVelDeriv j xi t q v) :=
  rfl

/-- Right-hand side $\dot{f}$ of the generalized Noether condition. -/
def generalizedNoetherRHS (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (t : ℝ) (q v a : Fin n → ℝ) : ℝ :=
  jetTimeDeriv f t q v +
    ∑ i : Fin n, v i * jetPosDeriv i f t q v +
    ∑ j : Fin n, a j * jetVelDeriv j f t q v

/-- Definitional expansion of `generalizedNoetherRHS`. -/
theorem generalizedNoetherRHS_def (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (t : ℝ) (q v a : Fin n → ℝ) :
    generalizedNoetherRHS f t q v a =
      jetTimeDeriv f t q v +
        ∑ i : Fin n, v i * jetPosDeriv i f t q v +
        ∑ j : Fin n, a j * jetVelDeriv j f t q v :=
  rfl

/-- **Appendix equivalence**:
the generalized Noether condition holds identically for all accelerations `a` if and only if
both generalized Killing equations hold at `(t, q, v)`. -/
theorem app1_iff_generalizedKillingEqs
    {L xi f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {eta : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ} {t : ℝ} {q v : Fin n → ℝ} :
    (∀ a : Fin n → ℝ,
      generalizedNoetherLHS L xi eta t q v a = generalizedNoetherRHS f t q v a) ↔
      GeneralizedKillingEqOne L xi eta f t q v ∧ GeneralizedKillingEqTwo L xi eta f t q v := by
  let L0 := xi t q v * jetTimeDeriv L t q v + ∑ i : Fin n, eta t q v i * jetPosDeriv i L t q v +
    ∑ i : Fin n, (jetTimeDeriv (fun τ x w ↦ eta τ x w i) t q v +
      ∑ j : Fin n, v j * jetPosDeriv j (fun τ x w ↦ eta τ x w i) t q v -
      v i * jetTimeDeriv xi t q v -
      v i * ∑ j : Fin n, v j * jetPosDeriv j xi t q v) * jetVelDeriv i L t q v +
    L t q v * (jetTimeDeriv xi t q v + ∑ i : Fin n, v i * jetPosDeriv i xi t q v)
  let R0 := jetTimeDeriv f t q v + ∑ i : Fin n, v i * jetPosDeriv i f t q v
  let B : Fin n → ℝ := fun j ↦ (jetVelDeriv j xi t q v * L t q v + ∑ i : Fin n,
    (jetVelDeriv j (fun τ x w ↦ eta τ x w i) t q v - v i * jetVelDeriv j xi t q v) *
    jetVelDeriv i L t q v) - jetVelDeriv j f t q v
  have hdiff : ∀ a : Fin n → ℝ,
      generalizedNoetherLHS L xi eta t q v a - generalizedNoetherRHS f t q v a =
        (L0 - R0) + ∑ j : Fin n, a j * B j := fun a ↦ by
    let dV := fun j i ↦
      jetVelDeriv j (fun τ x w ↦ eta τ x w i) t q v - v i * jetVelDeriv j xi t q v
    have hcomm : (∑ i : Fin n, (∑ j : Fin n, a j * dV j i) * jetVelDeriv i L t q v) =
        ∑ j : Fin n, a j * ∑ i : Fin n, dV j i * jetVelDeriv i L t q v := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsplit : (∑ i : Fin n, ((jetTimeDeriv (fun τ x w ↦ eta τ x w i) t q v +
          ∑ j : Fin n, v j * jetPosDeriv j (fun τ x w ↦ eta τ x w i) t q v +
          ∑ j : Fin n, a j * jetVelDeriv j (fun τ x w ↦ eta τ x w i) t q v) -
          v i * (jetTimeDeriv xi t q v + ∑ j : Fin n, v j * jetPosDeriv j xi t q v +
          ∑ j : Fin n, a j * jetVelDeriv j xi t q v)) * jetVelDeriv i L t q v) =
        (∑ i : Fin n, (jetTimeDeriv (fun τ x w ↦ eta τ x w i) t q v +
          ∑ j : Fin n, v j * jetPosDeriv j (fun τ x w ↦ eta τ x w i) t q v -
          v i * jetTimeDeriv xi t q v -
          v i * ∑ j : Fin n, v j * jetPosDeriv j xi t q v) * jetVelDeriv i L t q v) +
        ∑ i : Fin n, (∑ j : Fin n, a j * dV j i) * jetVelDeriv i L t q v := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hterm : (∑ j : Fin n, a j * dV j i) =
          (∑ j : Fin n, a j * jetVelDeriv j (fun τ x w ↦ eta τ x w i) t q v) -
            v i * ∑ j : Fin n, a j * jetVelDeriv j xi t q v := by
        simp only [dV]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hterm]; ring
    have hLxi : L t q v * (jetTimeDeriv xi t q v + ∑ i : Fin n, v i * jetPosDeriv i xi t q v +
        ∑ j : Fin n, a j * jetVelDeriv j xi t q v) =
        L t q v * (jetTimeDeriv xi t q v + ∑ i : Fin n, v i * jetPosDeriv i xi t q v) +
          ∑ j : Fin n, a j * (jetVelDeriv j xi t q v * L t q v) := by
      rw [mul_add, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hB : (∑ j : Fin n, a j * B j) = ∑ j : Fin n, a j * (jetVelDeriv j xi t q v * L t q v) +
        (∑ j : Fin n, a j * ∑ i : Fin n, dV j i * jetVelDeriv i L t q v) -
        ∑ j : Fin n, a j * jetVelDeriv j f t q v := by
      dsimp only [B, dV]; simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [generalizedNoetherLHS_def, generalizedNoetherRHS_def, hsplit, hcomm, hLxi, hB]
    dsimp only [L0, R0, dV]; ring
  constructor
  · intro ha
    have h0 : L0 - R0 = 0 := by
      have hz := sub_eq_zero.mpr (ha 0); rw [hdiff] at hz; simpa using hz
    refine ⟨sub_eq_zero.mp h0, fun j ↦ ?_⟩
    have hj := sub_eq_zero.mpr (ha (Pi.single j (1 : ℝ)))
    rw [hdiff, h0, zero_add] at hj
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hj
    exact sub_eq_zero.mp hj
  · rintro ⟨hk1, hk2⟩ a
    refine sub_eq_zero.mp ?_
    rw [hdiff, show L0 - R0 = 0 from sub_eq_zero.mpr hk1, zero_add]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [show B j = 0 from sub_eq_zero.mpr (hk2 j), mul_zero]

/-- Inverse Noether time generator `ξ = 0`. -/
def inverseNoetherXi : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun _ _ _ ↦ 0

/-- Definitional expansion of `inverseNoetherXi`. -/
theorem inverseNoetherXi_def : (inverseNoetherXi (n := n)) = fun _ _ _ ↦ 0 := rfl

/-- Evaluation of `inverseNoetherXi`. -/
@[simp]
theorem inverseNoetherXi_apply (t : ℝ) (q v : Fin n → ℝ) : inverseNoetherXi t q v = 0 := rfl

/-- Inverse Noether configuration generator $\eta_a = -2 \sum_b K_{ab}(t, q) v^b - K_a(t, q)$. -/
def inverseNoetherEta (K2 : ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (K1 : ℝ → (Fin n → ℝ) → Fin n → ℝ) (t : ℝ) (q v : Fin n → ℝ) (a : Fin n) : ℝ :=
  -2 * ∑ b : Fin n, K2 t q a b * v b - K1 t q a

/-- Definitional expansion of `inverseNoetherEta`. -/
theorem inverseNoetherEta_def (K2 : ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (K1 : ℝ → (Fin n → ℝ) → Fin n → ℝ) (t : ℝ) (q v : Fin n → ℝ) (a : Fin n) :
    inverseNoetherEta K2 K1 t q v a = -2 * ∑ b : Fin n, K2 t q a b * v b - K1 t q a := rfl

/-- Inverse Noether gauge function $f = -\sum_{a,b} K_{ab}(t, q) v^a v^b + K(t, q)$. -/
def inverseNoetherGauge (K2 : ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (K0 : ℝ → (Fin n → ℝ) → ℝ) (t : ℝ) (q v : Fin n → ℝ) : ℝ :=
  -(∑ a : Fin n, ∑ b : Fin n, K2 t q a b * v a * v b) + K0 t q

/-- Definitional expansion of `inverseNoetherGauge`. -/
theorem inverseNoetherGauge_def (K2 : ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (K0 : ℝ → (Fin n → ℝ) → ℝ) (t : ℝ) (q v : Fin n → ℝ) :
    inverseNoetherGauge K2 K0 t q v =
      -(∑ a : Fin n, ∑ b : Fin n, K2 t q a b * v a * v b) + K0 t q := rfl

/-- Generalized Noether first integral $f - L \xi - \sum_a \frac{\partial L}{\partial v^a}
(\eta^a - \xi v^a)$ associated to `(ξ, η, f)`. -/
def generalizedNoetherCurrent
    (L xi : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (eta : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (t : ℝ) (q v : Fin n → ℝ) : ℝ :=
  f t q v - L t q v * xi t q v -
    ∑ a : Fin n, jetVelDeriv a L t q v * (eta t q v a - xi t q v * v a)

/-- Definitional expansion of `generalizedNoetherCurrent`. -/
theorem generalizedNoetherCurrent_def
    (L xi : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (eta : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (t : ℝ) (q v : Fin n → ℝ) :
    generalizedNoetherCurrent L xi eta f t q v =
      f t q v - L t q v * xi t q v -
        ∑ a : Fin n, jetVelDeriv a L t q v * (eta t q v a - xi t q v * v a) := rfl

private lemma hasDerivAt_coord_single (v : Fin n → ℝ) (j b : Fin n) :
    HasDerivAt (fun τ : ℝ ↦ v b + τ * (Pi.single j (1 : ℝ) : Fin n → ℝ) b)
      ((Pi.single j (1 : ℝ) : Fin n → ℝ) b) 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const _).const_add (v b)

private lemma jetVelDeriv_newtonianLagrangian
    (U : ℝ → (Fin n → ℝ) → ℝ) (t : ℝ) (q v : Fin n → ℝ) (a : Fin n) :
    jetVelDeriv a (newtonianLagrangian U) t q v = v a := by
  rw [jetVelDeriv_def]
  have hsum : HasDerivAt
      (fun τ : ℝ ↦ ∑ b : Fin n, (v b + τ * (Pi.single a (1 : ℝ) : Fin n → ℝ) b) ^ 2)
      (∑ b : Fin n, 2 * (v b + 0 * (Pi.single a (1 : ℝ) : Fin n → ℝ) b) ^ (2 - 1) *
        (Pi.single a (1 : ℝ) : Fin n → ℝ) b) 0 :=
    HasDerivAt.fun_sum fun b _ ↦ (hasDerivAt_coord_single v a b).fun_pow 2
  have hd : HasDerivAt (fun τ : ℝ ↦ (1 / 2 : ℝ) * ∑ b : Fin n,
      (v b + τ • (Pi.single a (1 : ℝ) : Fin n → ℝ) b) ^ 2 - U t q) (v a) 0 := by
    refine ((hsum.const_mul (1 / 2 : ℝ)).sub_const (U t q)).congr_deriv ?_
    simp only [add_zero, Nat.add_one_sub_one, pow_one, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  simpa [newtonianLagrangian_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hd.deriv

private lemma jetTimeDeriv_newtonianLagrangian
    {U : ℝ → (Fin n → ℝ) → ℝ} {t : ℝ} {q v : Fin n → ℝ} :
    jetTimeDeriv (newtonianLagrangian U) t q v = -timeDeriv U t q := by
  rw [jetTimeDeriv_def, timeDeriv_def]; simp_rw [newtonianLagrangian_def]; exact deriv_const_sub _

private lemma jetPosDeriv_newtonianLagrangian
    {U : ℝ → (Fin n → ℝ) → ℝ} {t : ℝ} {q v : Fin n → ℝ} (a : Fin n) :
    jetPosDeriv a (newtonianLagrangian U) t q v = -coordDeriv a U t q := by
  rw [jetPosDeriv_def, coordDeriv_def]; simp_rw [newtonianLagrangian_def]; exact deriv_const_sub _

/-- The generalized Noether conserved quantity of the inverse Noether ansatz equals
`qfiValue K2 K1 K0 t q v` identically. -/
theorem generalizedNoetherCurrent_inverseNoether (U : ℝ → (Fin n → ℝ) → ℝ)
    (K2 : ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (K1 : ℝ → (Fin n → ℝ) → Fin n → ℝ) (K0 : ℝ → (Fin n → ℝ) → ℝ) (t : ℝ) (q v : Fin n → ℝ) :
    generalizedNoetherCurrent (newtonianLagrangian U) inverseNoetherXi
        (inverseNoetherEta K2 K1) (inverseNoetherGauge K2 K0) t q v =
      qfiValue K2 K1 K0 t q v := by
  rw [generalizedNoetherCurrent_def]
  simp only [inverseNoetherXi, mul_zero, sub_zero, zero_mul, inverseNoetherEta_def,
    inverseNoetherGauge_def, jetVelDeriv_newtonianLagrangian, qfiValue_def]
  have h1 : (∑ a : Fin n, v a * (-2 * ∑ b : Fin n, K2 t q a b * v b - K1 t q a)) =
      -2 * ∑ a : Fin n, ∑ b : Fin n, K2 t q a b * v a * v b - ∑ a : Fin n, K1 t q a * v a := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    refine congrArg₂ (· - ·) ?_ (Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← mul_assoc (v a), Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1]; ring

/-- The inverse Noether ansatz automatically satisfies the second generalized Killing
equation whenever `K2` is symmetric. -/
theorem inverseNoether_kil4 (U : ℝ → (Fin n → ℝ) → ℝ)
    {K2 : ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ}
    (K1 : ℝ → (Fin n → ℝ) → Fin n → ℝ) (K0 : ℝ → (Fin n → ℝ) → ℝ)
    {t : ℝ} {q v : Fin n → ℝ} (hK2_sym : ∀ a b, K2 t q a b = K2 t q b a) :
    GeneralizedKillingEqTwo (newtonianLagrangian U) inverseNoetherXi
      (inverseNoetherEta K2 K1) (inverseNoetherGauge K2 K0) t q v := fun j ↦ by
  have hxi : jetVelDeriv j (inverseNoetherXi (n := n)) t q v = 0 := by
    simp [jetVelDeriv_def, inverseNoetherXi]
  have heta : ∀ i : Fin n,
      jetVelDeriv j (fun τ x w ↦ inverseNoetherEta K2 K1 τ x w i) t q v = -2 * K2 t q i j := by
    intro i; rw [jetVelDeriv_def]
    have hsum : HasDerivAt
        (fun τ : ℝ ↦ ∑ b : Fin n, K2 t q i b * (v b + τ * (Pi.single j (1 : ℝ) : Fin n → ℝ) b))
        (∑ b : Fin n, K2 t q i b * (Pi.single j (1 : ℝ) : Fin n → ℝ) b) 0 :=
      HasDerivAt.fun_sum fun b _ ↦ (hasDerivAt_coord_single v j b).const_mul (K2 t q i b)
    have hd : HasDerivAt (fun τ : ℝ ↦ -2 * ∑ b : Fin n,
          K2 t q i b * (v b + τ • (Pi.single j (1 : ℝ) : Fin n → ℝ) b) - K1 t q i)
        (-2 * K2 t q i j) 0 := by
      refine ((hsum.const_mul (-2 : ℝ)).sub_const (K1 t q i)).congr_deriv ?_; simp [Pi.single_apply]
    simpa [inverseNoetherEta_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hd.deriv
  have hf : jetVelDeriv j (inverseNoetherGauge K2 K0) t q v =
      -(∑ b : Fin n, K2 t q j b * v b + ∑ a : Fin n, K2 t q a j * v a) := by
    rw [jetVelDeriv_def]
    have hsum : HasDerivAt
        (fun τ : ℝ ↦ ∑ a : Fin n, ∑ b : Fin n, K2 t q a b *
          (v a + τ * (Pi.single j (1 : ℝ) : Fin n → ℝ) a) *
          (v b + τ * (Pi.single j (1 : ℝ) : Fin n → ℝ) b))
        (∑ a : Fin n, ∑ b : Fin n,
          (K2 t q a b * (Pi.single j (1 : ℝ) : Fin n → ℝ) a * v b +
            K2 t q a b * v a * (Pi.single j (1 : ℝ) : Fin n → ℝ) b)) 0 :=
      HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦
        (((hasDerivAt_coord_single v j a).const_mul (K2 t q a b)).fun_mul
          (hasDerivAt_coord_single v j b)).congr_deriv (by ring)
    have hd : HasDerivAt (fun τ : ℝ ↦ -(∑ a : Fin n, ∑ b : Fin n, K2 t q a b *
            (v a + τ • (Pi.single j (1 : ℝ) : Fin n → ℝ) a) *
            (v b + τ • (Pi.single j (1 : ℝ) : Fin n → ℝ) b)) + K0 t q)
        (-(∑ b : Fin n, K2 t q j b * v b + ∑ a : Fin n, K2 t q a j * v a)) 0 := by
      refine (hsum.fun_neg.add_const (K0 t q)).congr_deriv ?_
      simp only [Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_inj]
      rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simpa [inverseNoetherGauge_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hd.deriv
  simp only [hxi, zero_mul, zero_add, heta, jetVelDeriv_newtonianLagrangian, hf]
  have hsym_sum : (∑ b : Fin n, K2 t q j b * v b) = ∑ i : Fin n, K2 t q i j * v i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hK2_sym j i]
  rw [hsym_sum, ← two_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma jetTimeDeriv_inverseNoetherEta {K2 : ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {K1 : ℝ → (Fin n → ℝ) → Fin n → ℝ} {t : ℝ} {q v : Fin n → ℝ} (i : Fin n)
    (hK2 : ∀ b, DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) ↦ K2 p.1 p.2 i b) (t, q))
    (hK1 : DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) ↦ K1 p.1 p.2 i) (t, q)) :
    jetTimeDeriv (fun τ x w ↦ inverseNoetherEta K2 K1 τ x w i) t q v =
      -2 * ∑ b : Fin n, timeDeriv (fun τ x ↦ K2 τ x i b) t q * v b -
        timeDeriv (fun τ x ↦ K1 τ x i) t q := by
  rw [jetTimeDeriv_def]
  have hsum : HasDerivAt (fun τ : ℝ ↦ ∑ b : Fin n, K2 τ q i b * v b)
      (∑ b : Fin n, timeDeriv (fun τ x ↦ K2 τ x i b) t q * v b) t :=
    HasDerivAt.fun_sum fun b _ ↦
      (hasDerivAt_timeSlice (F := fun τ x ↦ K2 τ x i b) (hK2 b)).mul_const (v b)
  exact ((hsum.const_mul (-2 : ℝ)).fun_sub
    (hasDerivAt_timeSlice (F := fun τ x ↦ K1 τ x i) hK1)).deriv

private lemma jetPosDeriv_inverseNoetherEta {K2 : ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {K1 : ℝ → (Fin n → ℝ) → Fin n → ℝ} {t : ℝ} {q v : Fin n → ℝ} (j i : Fin n)
    (hK2 : ∀ b, DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) ↦ K2 p.1 p.2 i b) (t, q))
    (hK1 : DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) ↦ K1 p.1 p.2 i) (t, q)) :
    jetPosDeriv j (fun τ x w ↦ inverseNoetherEta K2 K1 τ x w i) t q v =
      -2 * ∑ b : Fin n, coordDeriv j (fun τ x ↦ K2 τ x i b) t q * v b -
        coordDeriv j (fun τ x ↦ K1 τ x i) t q := by
  rw [jetPosDeriv_def]
  have hsum : HasDerivAt
      (fun τ : ℝ ↦ ∑ b : Fin n, K2 t (q + τ • Pi.single j (1 : ℝ)) i b * v b)
      (∑ b : Fin n, coordDeriv j (fun τ x ↦ K2 τ x i b) t q * v b) 0 :=
    HasDerivAt.fun_sum fun b _ ↦
      (hasDerivAt_coordSlice j (F := fun τ x ↦ K2 τ x i b) (hK2 b)).mul_const (v b)
  exact ((hsum.const_mul (-2 : ℝ)).fun_sub
    (hasDerivAt_coordSlice j (F := fun τ x ↦ K1 τ x i) hK1)).deriv

private lemma jetTimeDeriv_inverseNoetherGauge {K2 : ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {K0 : ℝ → (Fin n → ℝ) → ℝ} {t : ℝ} {q v : Fin n → ℝ}
    (hK2 : ∀ a b, DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) ↦ K2 p.1 p.2 a b) (t, q))
    (hK0 : DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) ↦ K0 p.1 p.2) (t, q)) :
    jetTimeDeriv (inverseNoetherGauge K2 K0) t q v =
      -(∑ a : Fin n, ∑ b : Fin n, timeDeriv (fun τ x ↦ K2 τ x a b) t q * v a * v b) +
        timeDeriv K0 t q := by
  rw [jetTimeDeriv_def]
  have hsum : HasDerivAt (fun τ : ℝ ↦ ∑ a : Fin n, ∑ b : Fin n, K2 τ q a b * v a * v b)
      (∑ a : Fin n, ∑ b : Fin n, timeDeriv (fun τ x ↦ K2 τ x a b) t q * v a * v b) t :=
    HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦
      ((hasDerivAt_timeSlice (F := fun τ x ↦ K2 τ x a b) (hK2 a b)).mul_const (v a)).mul_const _
  exact (hsum.fun_neg.fun_add (hasDerivAt_timeSlice (F := K0) hK0)).deriv

private lemma jetPosDeriv_inverseNoetherGauge {K2 : ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {K0 : ℝ → (Fin n → ℝ) → ℝ} {t : ℝ} {q v : Fin n → ℝ} (j : Fin n)
    (hK2 : ∀ a b, DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) ↦ K2 p.1 p.2 a b) (t, q))
    (hK0 : DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) ↦ K0 p.1 p.2) (t, q)) :
    jetPosDeriv j (inverseNoetherGauge K2 K0) t q v =
      -(∑ a : Fin n, ∑ b : Fin n, coordDeriv j (fun τ x ↦ K2 τ x a b) t q * v a * v b) +
        coordDeriv j K0 t q := by
  rw [jetPosDeriv_def]
  have hsum : HasDerivAt
      (fun τ : ℝ ↦ ∑ a : Fin n, ∑ b : Fin n, K2 t (q + τ • Pi.single j (1 : ℝ)) a b * v a * v b)
      (∑ a : Fin n, ∑ b : Fin n, coordDeriv j (fun τ x ↦ K2 τ x a b) t q * v a * v b) 0 :=
    HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦
      ((hasDerivAt_coordSlice j (F := fun τ x ↦ K2 τ x a b) (hK2 a b)).mul_const (v a)).mul_const _
  exact (hsum.fun_neg.fun_add (hasDerivAt_coordSlice j (F := K0) hK0)).deriv

/-- **Inverse Noether / Generalized Killing Equivalence**:
under symmetry of `K₂`, the first generalized Killing equation holds for all
velocities `v` if and only if `IsQfiPdeSol` holds. -/
theorem inverseNoether_kil3_iff_qfiPdes (U : ℝ → (Fin n → ℝ) → ℝ)
    {K2 : ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {K1 : ℝ → (Fin n → ℝ) → Fin n → ℝ} {K0 : ℝ → (Fin n → ℝ) → ℝ} {t : ℝ} {q : Fin n → ℝ}
    (hK2_sym : ∀ a b, K2 t q a b = K2 t q b a)
    (hK2_deriv_sym : ∀ c a b,
      coordDeriv c (fun τ x ↦ K2 τ x a b) t q = coordDeriv c (fun τ x ↦ K2 τ x b a) t q)
    (hK2_time_sym : ∀ a b,
      timeDeriv (fun τ x ↦ K2 τ x a b) t q = timeDeriv (fun τ x ↦ K2 τ x b a) t q)
    (hK2 : ∀ a b, DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) ↦ K2 p.1 p.2 a b) (t, q))
    (hK1 : ∀ a, DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) ↦ K1 p.1 p.2 a) (t, q))
    (hK0 : DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) ↦ K0 p.1 p.2) (t, q)) :
    (∀ v : Fin n → ℝ, GeneralizedKillingEqOne (newtonianLagrangian U) inverseNoetherXi
      (inverseNoetherEta K2 K1) (inverseNoetherGauge K2 K0) t q v) ↔
      IsQfiPdeSol K2 K1 K0 U t q := by
  rw [isQfiPdeSol_iff_forall_qfiTotalDerivPoly_eq_zero hK2_deriv_sym hK2_time_sym]
  refine forall_congr' fun v ↦ ?_
  have hxi_t : jetTimeDeriv (inverseNoetherXi (n := n)) t q v = 0 := by
    simp [jetTimeDeriv_def, inverseNoetherXi]
  have hxi_p : ∀ i : Fin n, jetPosDeriv i (inverseNoetherXi (n := n)) t q v = 0 := fun i ↦ by
    simp [jetPosDeriv_def, inverseNoetherXi]
  rw [generalizedKillingEqOne_iff, jetTimeDeriv_newtonianLagrangian,
    jetTimeDeriv_inverseNoetherGauge hK2 hK0]
  simp only [inverseNoetherXi, zero_mul, hxi_t, hxi_p, mul_zero, Finset.sum_const_zero, add_zero,
    zero_add, sub_zero, jetPosDeriv_newtonianLagrangian, jetVelDeriv_newtonianLagrangian,
    jetTimeDeriv_inverseNoetherEta _ (hK2 _) (hK1 _),
    jetPosDeriv_inverseNoetherEta _ _ (hK2 _) (hK1 _),
    jetPosDeriv_inverseNoetherGauge _ hK2 hK0]
  have hid :
      ((-(∑ a : Fin n, ∑ b : Fin n, timeDeriv (fun τ x ↦ K2 τ x a b) t q * v a * v b) +
          timeDeriv K0 t q) +
        ∑ i : Fin n, v i * (-(∑ a : Fin n, ∑ b : Fin n,
            coordDeriv i (fun τ x ↦ K2 τ x a b) t q * v a * v b) + coordDeriv i K0 t q)) -
      (∑ i : Fin n, inverseNoetherEta K2 K1 t q v i * (-coordDeriv i U t q) +
        ∑ i : Fin n, (-2 * ∑ b : Fin n, timeDeriv (fun τ x ↦ K2 τ x i b) t q * v b -
              timeDeriv (fun τ x ↦ K1 τ x i) t q +
            ∑ j : Fin n, v j * (-2 * ∑ b : Fin n, coordDeriv j (fun τ x ↦ K2 τ x i b) t q * v b -
              coordDeriv j (fun τ x ↦ K1 τ x i) t q)) * v i) =
      qfiTotalDerivPoly K2 K1 K0 U t q v := by
    have hK2U : (∑ i : Fin n, inverseNoetherEta K2 K1 t q v i * (-coordDeriv i U t q)) =
        (2 * ∑ a : Fin n, (∑ b : Fin n, K2 t q a b * coordDeriv b U t q) * v a) +
          ∑ a : Fin n, K1 t q a * coordDeriv a U t q := by
      have hitem : ∀ i : Fin n, inverseNoetherEta K2 K1 t q v i * (-coordDeriv i U t q) =
          (2 * ∑ b : Fin n, K2 t q i b * v b * coordDeriv i U t q) +
            K1 t q i * coordDeriv i U t q := fun i ↦ by
        have hc : inverseNoetherEta K2 K1 t q v i * (-coordDeriv i U t q) =
            2 * (∑ b : Fin n, K2 t q i b * v b) * coordDeriv i U t q +
              K1 t q i * coordDeriv i U t q := by rw [inverseNoetherEta_def]; ring
        rw [hc, mul_assoc 2, Finset.sum_mul, Finset.mul_sum]
      simp_rw [hitem, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ rfl
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine congrArg (2 * ·) (Finset.sum_congr rfl fun a _ ↦ ?_)
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by rw [hK2_sym b a]; ring
    have hquad_eta : (∑ i : Fin n, (-2 * ∑ b : Fin n, timeDeriv (fun τ y ↦ K2 τ y i b) t q * v b -
            timeDeriv (fun τ y ↦ K1 τ y i) t q + ∑ j : Fin n, v j * (-2 * ∑ b : Fin n,
              coordDeriv j (fun τ y ↦ K2 τ y i b) t q * v b -
            coordDeriv j (fun τ y ↦ K1 τ y i) t q)) * v i) =
        (-2 * ∑ a : Fin n, ∑ b : Fin n, timeDeriv (fun τ y ↦ K2 τ y a b) t q * v a * v b) -
          (∑ a : Fin n, timeDeriv (fun τ y ↦ K1 τ y a) t q * v a) -
          (2 * ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            coordDeriv c (fun τ y ↦ K2 τ y a b) t q * v a * v b * v c) -
          ∑ a : Fin n, ∑ b : Fin n, coordDeriv b (fun τ y ↦ K1 τ y a) t q * v a * v b := by
      conv_lhs => simp only [add_mul, sub_mul, mul_sub, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      have hc : (∑ i : Fin n, ∑ j : Fin n, ∑ b : Fin n,
            v j * (-2 * (coordDeriv j (fun τ y ↦ K2 τ y i b) t q * v b)) * v i) =
          -2 * ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            coordDeriv c (fun τ y ↦ K2 τ y a b) t q * v a * v b * v c := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have ht : (∑ i : Fin n, ∑ b : Fin n,
            (-2 * (timeDeriv (fun τ y ↦ K2 τ y i b) t q * v b)) * v i) =
          -2 * ∑ a : Fin n, ∑ b : Fin n, timeDeriv (fun τ y ↦ K2 τ y a b) t q * v a * v b := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hk : (∑ i : Fin n, ∑ j : Fin n, v j * coordDeriv j (fun τ y ↦ K1 τ y i) t q * v i) =
          ∑ a : Fin n, ∑ b : Fin n, coordDeriv b (fun τ y ↦ K1 τ y a) t q * v a * v b :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hc, ht, hk]; ring
    have hcub : (∑ i : Fin n, v i * (-(∑ a : Fin n, ∑ b : Fin n,
            coordDeriv i (fun τ y ↦ K2 τ y a b) t q * v a * v b) + coordDeriv i K0 t q)) =
          -(∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
              coordDeriv c (fun τ y ↦ K2 τ y a b) t q * v a * v b * v c) +
            ∑ a : Fin n, coordDeriv a K0 t q * v a := by
      simp_rw [mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      refine congrArg₂ (· + ·) (congrArg Neg.neg ?_) (Finset.sum_congr rfl fun _ _ ↦ by ring)
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        by ring
    rw [hK2U, hquad_eta, hcub, qfiTotalDerivPoly_def]
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h2 : (∑ a : Fin n, (2 * ∑ b : Fin n, K2 t q a b * coordDeriv b U t q) * v a) =
        2 * ∑ a : Fin n, (∑ b : Fin n, K2 t q a b * coordDeriv b U t q) * v a := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h2]; ring
  rw [eq_comm, ← sub_eq_zero, hid]

end GeneralizedKilling

/-! ### 2. Genuine `n = 2` Isotropic Harmonic Oscillator Non-Vacuity Witnesses -/

section Witness2D

private lemma coordDeriv_harmonic2D (t : ℝ) (q : Fin 2 → ℝ) (a : Fin 2) :
    coordDeriv a (fun _ (x : Fin 2 → ℝ) ↦ (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2)) t q = q a := by
  have hsq (i : Fin 2) :
      HasDerivAt (fun τ : ℝ ↦ (q i + τ * (Pi.single a (1 : ℝ) : Fin 2 → ℝ) i) ^ 2)
        (2 * q i * (Pi.single a (1 : ℝ) : Fin 2 → ℝ) i) 0 := by
    have hl : HasDerivAt (fun τ : ℝ ↦ q i + τ * (Pi.single a (1 : ℝ) : Fin 2 → ℝ) i)
        ((Pi.single a (1 : ℝ) : Fin 2 → ℝ) i) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const _).const_add (q i)
    simpa using (hl.fun_pow 2).congr_deriv (by ring)
  have hd : HasDerivAt (fun τ : ℝ ↦ (1 / 2 : ℝ) *
      ((q 0 + τ * (Pi.single a (1 : ℝ) : Fin 2 → ℝ) 0) ^ 2 +
       (q 1 + τ * (Pi.single a (1 : ℝ) : Fin 2 → ℝ) 1) ^ 2)) (q a) 0 := by
    refine (((hsq 0).fun_add (hsq 1)).const_mul (1 / 2 : ℝ)).congr_deriv ?_; fin_cases a <;> simp
  rw [coordDeriv_def]; simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hd.deriv

private lemma harmonic2D_circle_hasDerivAt (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ ![Real.cos τ, Real.sin τ]) ![(-Real.sin t), Real.cos t] t := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · simpa using Real.hasDerivAt_cos t
  · simpa using Real.hasDerivAt_sin t

private lemma harmonic2D_circle_sol :
    IsNewtonianSol (fun _ (x : Fin 2 → ℝ) ↦ (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2))
      (fun τ ↦ ![Real.cos τ, Real.sin τ]) Set.univ := fun t _ ↦ by
  have hq := harmonic2D_circle_hasDerivAt t
  have hdeq : deriv (fun τ : ℝ ↦ ![Real.cos τ, Real.sin τ]) =
      fun τ ↦ ![(-Real.sin τ), Real.cos τ] :=
    funext fun τ ↦ (harmonic2D_circle_hasDerivAt τ).deriv
  refine ⟨hq.deriv ▸ hq, ?_⟩
  rw [hdeq, hasDerivAt_pi]; intro j; rw [coordDeriv_harmonic2D]; fin_cases j
  · simpa using (Real.hasDerivAt_sin t).fun_neg
  · simpa using Real.hasDerivAt_cos t

/-- Concrete `n = 2` LFI witness: angular momentum `L₃ = q₀ v₁ - q₁ v₀` of the 2D isotropic
harmonic oscillator satisfies all direct-method PDEs, generalized Killing
equations, and conservation along `(cos t, sin t)`. -/
theorem harmonic2D_angMom_witness :
    let U : ℝ → (Fin 2 → ℝ) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2)
    let K2 : ℝ → (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ := fun _ _ _ _ ↦ 0
    let K1 : ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ := fun _ x ↦ ![-x 1, x 0]
    let K0 : ℝ → (Fin 2 → ℝ) → ℝ := fun _ _ ↦ 0
    let q : ℝ → Fin 2 → ℝ := fun t ↦ ![Real.cos t, Real.sin t]
    IsNewtonianSol U q Set.univ ∧
      (∀ t q0, IsQfiPdeSol K2 K1 K0 U t q0) ∧
      (∀ t q0 v0, GeneralizedKillingEqOne (newtonianLagrangian U) inverseNoetherXi
        (inverseNoetherEta K2 K1) (inverseNoetherGauge K2 K0) t q0 v0) ∧
      (∀ t, qfiValue K2 K1 K0 t (q t) (deriv q t) = 1) := by
  intro U K2 K1 K0 q
  have hpde : ∀ t q0, IsQfiPdeSol K2 K1 K0 U t q0 := fun t q0 ↦ by
    refine ⟨fun _ _ _ ↦ by simp [coordDeriv_def, K2], fun a b ↦ ?_, fun a ↦ ?_, ?_⟩
    · rw [show timeDeriv (fun τ x ↦ K2 τ x a b) t q0 = 0 by simp [timeDeriv_def, K2], zero_add]
      fin_cases a <;> fin_cases b <;> simp [coordDeriv_def, K1, smul_eq_mul]
    · simp [timeDeriv_def, coordDeriv_def, K1, K0, K2]
    · simp only [qfiScalarEq_iff, timeDeriv_def, K0, deriv_const', zero_sub, neg_eq_zero,
        Fin.sum_univ_two, U, coordDeriv_harmonic2D, K1, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  refine ⟨harmonic2D_circle_sol, hpde, fun t q0 v0 ↦ ?_, fun t ↦ ?_⟩
  · have hK1d : ∀ a, DifferentiableAt ℝ (fun p : ℝ × (Fin 2 → ℝ) ↦ K1 p.1 p.2 a) (t, q0) := by
      intro a; fin_cases a
      · exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
          (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))).differentiableAt).neg
      · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
          (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))).differentiableAt
    exact (inverseNoether_kil3_iff_qfiPdes U (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ ↦ differentiableAt_const _) hK1d (differentiableAt_const _)).mpr (hpde t q0) v0
  · rw [qfiValue_def, (harmonic2D_circle_hasDerivAt t).deriv]
    simp only [K2, zero_mul, Finset.sum_const_zero, zero_add, K0, add_zero, Fin.sum_univ_two,
      q, K1, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination Real.cos_sq_add_sin_sq t

/-- Concrete `n = 2` genuine QFI witness (`K₂ ≠ 0`): the first diagonal component of the
Jauch–Hill–Fradkin tensor `(v₀)² + (q₀)²` of the 2D isotropic harmonic oscillator satisfies all
direct-method PDEs and generalized Killing equations with value `1` along `(cos t, sin t)`. -/
theorem harmonic2D_fradkin_witness :
    let U : ℝ → (Fin 2 → ℝ) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2)
    let K2 : ℝ → (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ :=
      fun _ _ a b ↦ if a = 0 ∧ b = 0 then 1 else 0
    let K1 : ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ := fun _ _ _ ↦ 0
    let K0 : ℝ → (Fin 2 → ℝ) → ℝ := fun _ x ↦ x 0 ^ 2
    let q : ℝ → Fin 2 → ℝ := fun t ↦ ![Real.cos t, Real.sin t]
    (∀ t q0, IsQfiPdeSol K2 K1 K0 U t q0) ∧
      (∀ t q0 v0, GeneralizedKillingEqOne (newtonianLagrangian U) inverseNoetherXi
        (inverseNoetherEta K2 K1) (inverseNoetherGauge K2 K0) t q0 v0) ∧
      (∀ t q0 v0, GeneralizedKillingEqTwo (newtonianLagrangian U) inverseNoetherXi
        (inverseNoetherEta K2 K1) (inverseNoetherGauge K2 K0) t q0 v0) ∧
      (∀ t, qfiValue K2 K1 K0 t (q t) (deriv q t) = 1) := by
  intro U K2 K1 K0 q
  have hK2_sym : ∀ t q0 a b, K2 t q0 a b = K2 t q0 b a := fun _ _ a b ↦ by
    fin_cases a <;> fin_cases b <;> rfl
  have hpde : ∀ t q0, IsQfiPdeSol K2 K1 K0 U t q0 := fun t q0 ↦ by
    refine ⟨fun _ _ _ ↦ by simp [coordDeriv_def, K2],
      fun _ _ ↦ by simp [timeDeriv_def, coordDeriv_def, K2, K1], fun a ↦ ?_,
      by simp [qfiScalarEq_iff, timeDeriv_def, K0, K1]⟩
    have hk0 : coordDeriv a K0 t q0 = if a = 0 then 2 * q0 0 else 0 := by
      rw [coordDeriv_def]; fin_cases a
      · have hd : HasDerivAt (fun τ : ℝ ↦ (q0 0 + τ * 1) ^ 2) (2 * q0 0) 0 := by
          have hl := ((hasDerivAt_id' (0 : ℝ)).mul_const 1).const_add (q0 0)
          simpa using (hl.fun_pow 2).congr_deriv (by ring)
        simpa [K0, smul_eq_mul] using hd.deriv
      · simp [K0]
    rw [show timeDeriv (fun τ x ↦ K1 τ x a) t q0 = 0 by simp [timeDeriv_def, K1], zero_add, hk0]
    dsimp only [U, K2]; simp only [Fin.sum_univ_two, coordDeriv_harmonic2D]; fin_cases a <;> simp
  refine ⟨hpde, fun t q0 v0 ↦ ?_, fun t q0 v0 ↦ inverseNoether_kil4 U K1 K0 (hK2_sym t q0),
    fun t ↦ ?_⟩
  · have hK0d : DifferentiableAt ℝ (fun p : ℝ × (Fin 2 → ℝ) ↦ K0 p.1 p.2) (t, q0) := by
      dsimp only [K0]; fun_prop
    exact (inverseNoether_kil3_iff_qfiPdes U (hK2_sym t q0)
      (fun _ _ _ ↦ by simp [coordDeriv_def, K2]) (fun _ _ ↦ by simp [timeDeriv_def, K2])
      (fun _ _ ↦ differentiableAt_const _) (fun _ ↦ differentiableAt_const _) hK0d).mpr
        (hpde t q0) v0
  · rw [qfiValue_def, (harmonic2D_circle_hasDerivAt t).deriv]
    simp only [Fin.sum_univ_two, K2, K1, K0, q, Fin.isValue, Fin.reduceEq, and_self, false_and,
      and_false, ↓reduceIte, one_mul, Matrix.cons_val_zero]
    linear_combination Real.sin_sq_add_cos_sq t

end Witness2D

end Papers.arxiv_2111_08624
