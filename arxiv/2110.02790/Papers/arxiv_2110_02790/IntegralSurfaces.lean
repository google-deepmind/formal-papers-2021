module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Boldizsár Kalmár,
"Some approximate solutions to the spread of influenza A virus infection",
arXiv:2110.02790 (v2), https://arxiv.org/abs/2110.02790. Original paper copyright (c) 2021
Boldizsár Kalmár, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2110_02790.CompartmentMatrix

/-!
# Influenza PDE System, 2-Distribution, and Integral Surface Equivalence

This file formalizes the coupled influenza A virus infection partial differential equation system
`\eqref{egyenlet0}`, the associated rank-two linear distribution map
$\Phi_{T, E_1, \dots, E_{n_E}, I_1, \dots, I_{n_I}, V, W} : \mathbb{R}^2 \to
\mathbb{R}^{n_E + n_I + 3}$, its hyperplane decomposition in terms of the slice endomorphism
$\varphi$, and the equivalence between integral surfaces $S : \mathbb{R}^2 \to
\mathbb{R}^{n_E + n_I + 3}$ and solutions to `\eqref{egyenlet0}` with constant second spatial
derivative $\partial_{xx} V = a$ (`arXiv:2110.02790v2`, Sections 1, 2, and 3.1).

## Main declarations

* `targetIdx`, `stateEclipseIdx`, `stateInfectiousIdx`, `stateViralIdx`, `stateGradIdx`:
  canonical state-space coordinate embeddings into `Fin (n_E + n_I + 3)`.
* `sliceCoords`: projection of a full state vector in `Fin (n_E + n_I + 3) → ℝ` onto the
  constant-$T$ hyperplane coordinates `Fin (n_E + n_I + 2) → ℝ`.
* `SatisfiesInfluenzaPDE`: the differential system `\eqref{egyenlet0}` together with constant
  spatial curvature $\partial_x W = a$ for a map $S : \mathbb{R}^2 \to \mathbb{R}^{n_E + n_I + 3}$.
* `distributionSpatialCol`, `distributionTemporalCol`, `distributionMatrix`, `distributionMap`:
  the two column vector fields, $(n_E + n_I + 3) \times 2$ matrix, and linear map $\Phi$ defining
  the $2$-distribution in $\mathbb{R}^{n_E + n_I + 3}$.
* `distributionTemporalCol_eq_cons_sliceEndo`: Section 2 decomposition expressing the second
  column of $\Phi$ by extending $\varphi(E, I, V, W) + (0, \dots, 0, D_{PCF} a, \psi)$ with first
  coordinate $-\beta T V$.
* `distributionTemporalCol_zero_eq_cons_noEclipseEndo`: Section 3.1 ($n_E = 0$) affine
  perturbation decomposition $\varphi(I, V, W) + (0, \dots, 0, D_{PCF} a, 0) + (0, \dots, 0, \psi)$
  extended by $-\beta T V$.
* `isIntegralSurface_iff_satisfiesInfluenzaPDE`: equivalence between $S$ being an integral
  surface of $\Phi$ (`fderiv ℝ S (x, t) (dx, dt) = Φ ![dx, dt]`) and $S$ solving
  `\eqref{egyenlet0}` together with the spatial and gradient equations.
* `exampleSpatialCol`, `linearIndependent_exampleSpatialCol_temporalCol`: Section 2 example first
  column $[-r_1 W, r_2 W, \dots, r_{n_E + n_I + 2} W, a]$ and rank-two linear independence.

## Source correspondence

* `virus2.tex` (`arXiv:2110.02790v2`), Section 1, Equation
  `\eqref{egyenlet0}` (lines 154–168): `SatisfiesInfluenzaPDE`.
* `virus2.tex`, Section 1 (lines 189–286): `distributionMatrix`,
  `distributionMap`, and `isIntegralSurface_iff_satisfiesInfluenzaPDE`.
* `virus2.tex`, Section 2 (lines 350–387):
  `distributionTemporalCol_eq_cons_sliceEndo`, `exampleSpatialCol`, and
  `linearIndependent_exampleSpatialCol_temporalCol`.
* `virus2.tex`, Section 3.1 (lines 890–906):
  `distributionTemporalCol_zero_eq_cons_noEclipseEndo`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_02790

/-! ### Full state-space coordinate embeddings in `Fin (n_E + n_I + 3)` -/

/-- Coordinate index of the uninfected target-cell fraction $T$ in `Fin (n_E + n_I + 3)`. -/
def targetIdx (n_E n_I : ℕ) : Fin (n_E + n_I + 3) := ⟨0, by omega⟩

/-- Coordinate index of the $i$-th eclipse-phase compartment $E_{i+1}$ in
`Fin (n_E + n_I + 3)`. -/
def stateEclipseIdx {n_E n_I : ℕ} (i : Fin n_E) : Fin (n_E + n_I + 3) := ⟨i.1 + 1, by omega⟩

/-- Coordinate index of the $j$-th infectious-phase compartment $I_{j+1}$ in
`Fin (n_E + n_I + 3)`. -/
def stateInfectiousIdx {n_E n_I : ℕ} (j : Fin n_I) : Fin (n_E + n_I + 3) :=
  ⟨n_E + j.1 + 1, by omega⟩

/-- Coordinate index of the viral concentration $V$ in `Fin (n_E + n_I + 3)`. -/
def stateViralIdx (n_E n_I : ℕ) : Fin (n_E + n_I + 3) := ⟨n_E + n_I + 1, by omega⟩

/-- Coordinate index of the spatial viral gradient $W = \partial_x V$ in
`Fin (n_E + n_I + 3)`. -/
def stateGradIdx (n_E n_I : ℕ) : Fin (n_E + n_I + 3) := ⟨n_E + n_I + 2, by omega⟩

lemma targetIdx_def (n_E n_I : ℕ) : targetIdx n_E n_I = ⟨0, by omega⟩ := rfl
lemma stateEclipseIdx_def {n_E n_I : ℕ} (i : Fin n_E) :
    stateEclipseIdx (n_I := n_I) i = ⟨i.1 + 1, by omega⟩ := rfl
lemma stateInfectiousIdx_def {n_E n_I : ℕ} (j : Fin n_I) :
    stateInfectiousIdx (n_E := n_E) j = ⟨n_E + j.1 + 1, by omega⟩ := rfl
lemma stateViralIdx_def (n_E n_I : ℕ) : stateViralIdx n_E n_I = ⟨n_E + n_I + 1, by omega⟩ := rfl
lemma stateGradIdx_def (n_E n_I : ℕ) : stateGradIdx n_E n_I = ⟨n_E + n_I + 2, by omega⟩ := rfl

@[simp, grind =] lemma val_targetIdx (n_E n_I : ℕ) : (targetIdx n_E n_I : ℕ) = 0 := rfl
@[simp, grind =] lemma val_stateEclipseIdx {n_E n_I : ℕ} (i : Fin n_E) :
    (stateEclipseIdx (n_I := n_I) i : ℕ) = i.1 + 1 := rfl
@[simp, grind =] lemma val_stateInfectiousIdx {n_E n_I : ℕ} (j : Fin n_I) :
    (stateInfectiousIdx (n_E := n_E) j : ℕ) = n_E + j.1 + 1 := rfl
@[simp, grind =] lemma val_stateViralIdx (n_E n_I : ℕ) :
    (stateViralIdx n_E n_I : ℕ) = n_E + n_I + 1 := rfl
@[simp, grind =] lemma val_stateGradIdx (n_E n_I : ℕ) :
    (stateGradIdx n_E n_I : ℕ) = n_E + n_I + 2 := rfl

@[simp] lemma stateEclipseIdx_succ (n_E n_I : ℕ) (i : Fin n_E) :
    (eclipseIdx (n_I := n_I) i).succ = stateEclipseIdx i := rfl
@[simp] lemma stateInfectiousIdx_succ (n_E n_I : ℕ) (j : Fin n_I) :
    (infectiousIdx (n_E := n_E) j).succ = stateInfectiousIdx j := rfl
@[simp] lemma stateViralIdx_succ (n_E n_I : ℕ) :
    (viralIdx n_E n_I).succ = stateViralIdx n_E n_I := rfl
@[simp] lemma stateGradIdx_succ (n_E n_I : ℕ) :
    (gradIdx n_E n_I).succ = stateGradIdx n_E n_I := rfl

/-- Projection of a state vector $(T, E_1, \dots, E_{n_E}, I_1, \dots, I_{n_I}, V, W)$ onto the
constant-$T$ hyperplane coordinates $(E_1, \dots, E_{n_E}, I_1, \dots, I_{n_I}, V, W)$. -/
def sliceCoords {n_E n_I : ℕ} (u : Fin (n_E + n_I + 3) → ℝ) : Fin (n_E + n_I + 2) → ℝ :=
  fun k ↦ u k.succ

lemma sliceCoords_def {n_E n_I : ℕ} (u : Fin (n_E + n_I + 3) → ℝ) :
    sliceCoords u = fun k ↦ u k.succ := rfl

@[simp, grind =] lemma sliceCoords_cons {n_E n_I : ℕ} (T_val : ℝ)
    (y : Fin (n_E + n_I + 2) → ℝ) : sliceCoords (Fin.cons T_val y) = y := by
  ext k; simp [sliceCoords]

@[simp] lemma cons_target_sliceCoords {n_E n_I : ℕ} (u : Fin (n_E + n_I + 3) → ℝ) :
    Fin.cons (u (targetIdx n_E n_I)) (sliceCoords u) = u := by
  ext k; refine Fin.cases rfl (fun _ ↦ rfl) k

@[simp, grind =] lemma sliceCoords_eclipseIdx {n_E n_I : ℕ} (u : Fin (n_E + n_I + 3) → ℝ)
    (i : Fin n_E) : sliceCoords u (eclipseIdx i) = u (stateEclipseIdx i) := rfl
@[simp, grind =] lemma sliceCoords_infectiousIdx {n_E n_I : ℕ} (u : Fin (n_E + n_I + 3) → ℝ)
    (j : Fin n_I) : sliceCoords u (infectiousIdx j) = u (stateInfectiousIdx j) := rfl
@[simp, grind =] lemma sliceCoords_viralIdx {n_E n_I : ℕ} (u : Fin (n_E + n_I + 3) → ℝ) :
    sliceCoords u (viralIdx n_E n_I) = u (stateViralIdx n_E n_I) := rfl
@[simp, grind =] lemma sliceCoords_gradIdx {n_E n_I : ℕ} (u : Fin (n_E + n_I + 3) → ℝ) :
    sliceCoords u (gradIdx n_E n_I) = u (stateGradIdx n_E n_I) := rfl

/-! ### Partial derivatives and the influenza PDE system `\eqref{egyenlet0}` -/

/-- Spatial partial derivative $\partial_x S(x, t)$ of a surface map
$S : \mathbb{R}^2 \to \mathbb{R}^{n_E + n_I + 3}$. -/
noncomputable def partialX {n_E n_I : ℕ} (S : ℝ × ℝ → (Fin (n_E + n_I + 3) → ℝ))
    (p : ℝ × ℝ) : Fin (n_E + n_I + 3) → ℝ :=
  fderiv ℝ S p (1, 0)

/-- Temporal partial derivative $\partial_t S(x, t)$ of a surface map
$S : \mathbb{R}^2 \to \mathbb{R}^{n_E + n_I + 3}$. -/
noncomputable def partialT {n_E n_I : ℕ} (S : ℝ × ℝ → (Fin (n_E + n_I + 3) → ℝ))
    (p : ℝ × ℝ) : Fin (n_E + n_I + 3) → ℝ :=
  fderiv ℝ S p (0, 1)

lemma partialX_def {n_E n_I : ℕ} (S : ℝ × ℝ → (Fin (n_E + n_I + 3) → ℝ)) (p : ℝ × ℝ) :
    partialX S p = fderiv ℝ S p (1, 0) := rfl

lemma partialT_def {n_E n_I : ℕ} (S : ℝ × ℝ → (Fin (n_E + n_I + 3) → ℝ)) (p : ℝ × ℝ) :
    partialT S p = fderiv ℝ S p (0, 1) := rfl

/-- The influenza A virus infection differential system `\eqref{egyenlet0}` with constant second
spatial derivative $\partial_{xx} V = \partial_x W = a$ on $\mathbb{R}^2$ (`virus2.tex`,
Section 1, lines 154–168). -/
def SatisfiesInfluenzaPDE (n_E n_I : ℕ) (β τ_E τ_I p c D_PCF v_a a : ℝ)
    (S : ℝ × ℝ → (Fin (n_E + n_I + 3) → ℝ)) : Prop :=
  let c_E := eclipseRate n_E τ_E
  let c_I := infectiousRate n_I τ_I
  ∀ q : ℝ × ℝ,
    let u := S q
    let ut := partialT S q
    let ux := partialX S q
    ut (targetIdx n_E n_I) = -β * u (targetIdx n_E n_I) * u (stateViralIdx n_E n_I) ∧
    (∀ hE : 0 < n_E,
      ut (stateEclipseIdx ⟨0, hE⟩) =
        β * u (targetIdx n_E n_I) * u (stateViralIdx n_E n_I) -
          c_E * u (stateEclipseIdx ⟨0, hE⟩)) ∧
    (∀ (i : ℕ) (hi : i + 1 < n_E),
      ut (stateEclipseIdx ⟨i + 1, hi⟩) =
        c_E * u (stateEclipseIdx ⟨i, by omega⟩) - c_E * u (stateEclipseIdx ⟨i + 1, hi⟩)) ∧
    (∀ hI : 0 < n_I,
      ut (stateInfectiousIdx ⟨0, hI⟩) =
        (if hE : 0 < n_E then c_E * u (stateEclipseIdx ⟨n_E - 1, by omega⟩)
          else β * u (targetIdx n_E n_I) * u (stateViralIdx n_E n_I)) -
          c_I * u (stateInfectiousIdx ⟨0, hI⟩)) ∧
    (∀ (j : ℕ) (hj : j + 1 < n_I),
      ut (stateInfectiousIdx ⟨j + 1, hj⟩) =
        c_I * u (stateInfectiousIdx ⟨j, by omega⟩) - c_I * u (stateInfectiousIdx ⟨j + 1, hj⟩)) ∧
    ut (stateViralIdx n_E n_I) =
      p * (∑ j : Fin n_I, u (stateInfectiousIdx j)) - c * u (stateViralIdx n_E n_I) +
        D_PCF * a + v_a * u (stateGradIdx n_E n_I) ∧
    ux (stateViralIdx n_E n_I) = u (stateGradIdx n_E n_I) ∧
    ux (stateGradIdx n_E n_I) = a

/-! ### The 2-distribution linear map $\Phi_{T, E_1, \dots, E_{n_E}, I_1, \dots, I_{n_I}, V, W}$ -/

/-- First (spatial) column vector field
$(\alpha, \gamma_0, \dots, \gamma_{n_E - 1}, \delta_0, \dots, \delta_{n_I - 1}, W, a)$ of the
distribution map $\Phi$ (`virus2.tex`, Section 1, lines 253–265). -/
noncomputable def distributionSpatialCol {n_E n_I : ℕ} (α : ℝ) (γ : Fin n_E → ℝ) (δ : Fin n_I → ℝ)
    (a : ℝ) (u : Fin (n_E + n_I + 3) → ℝ) : Fin (n_E + n_I + 3) → ℝ :=
  fun k ↦
    have hk := k.2
    if hk0 : k.1 = 0 then α
    else if hkE : k.1 < n_E + 1 then γ ⟨k.1 - 1, by omega⟩
    else if hkI : k.1 < n_E + n_I + 1 then δ ⟨k.1 - (n_E + 1), by omega⟩
    else if k.1 = n_E + n_I + 1 then u (stateGradIdx n_E n_I)
    else a

@[simp, grind =] lemma distributionSpatialCol_target {n_E n_I : ℕ} (α : ℝ) (γ : Fin n_E → ℝ)
    (δ : Fin n_I → ℝ) (a : ℝ) (u : Fin (n_E + n_I + 3) → ℝ) :
    distributionSpatialCol α γ δ a u (targetIdx n_E n_I) = α := by
  simp [distributionSpatialCol]

@[simp, grind =] lemma distributionSpatialCol_eclipse {n_E n_I : ℕ} (α : ℝ) (γ : Fin n_E → ℝ)
    (δ : Fin n_I → ℝ) (a : ℝ) (u : Fin (n_E + n_I + 3) → ℝ) (i : Fin n_E) :
    distributionSpatialCol α γ δ a u (stateEclipseIdx i) = γ i := by
  have hi := i.2
  dsimp [distributionSpatialCol, stateEclipseIdx]
  split_ifs <;> first | rfl | omega

@[simp, grind =] lemma distributionSpatialCol_infectious {n_E n_I : ℕ} (α : ℝ) (γ : Fin n_E → ℝ)
    (δ : Fin n_I → ℝ) (a : ℝ) (u : Fin (n_E + n_I + 3) → ℝ) (j : Fin n_I) :
    distributionSpatialCol α γ δ a u (stateInfectiousIdx j) = δ j := by
  have hj := j.2
  dsimp [distributionSpatialCol, stateInfectiousIdx]
  split_ifs <;> first | omega | (congr 1; ext; simp)

@[simp, grind =] lemma distributionSpatialCol_viral {n_E n_I : ℕ} (α : ℝ) (γ : Fin n_E → ℝ)
    (δ : Fin n_I → ℝ) (a : ℝ) (u : Fin (n_E + n_I + 3) → ℝ) :
    distributionSpatialCol α γ δ a u (stateViralIdx n_E n_I) = u (stateGradIdx n_E n_I) := by
  dsimp [distributionSpatialCol, stateViralIdx]
  split_ifs <;> first | rfl | omega

@[simp, grind =] lemma distributionSpatialCol_grad {n_E n_I : ℕ} (α : ℝ) (γ : Fin n_E → ℝ)
    (δ : Fin n_I → ℝ) (a : ℝ) (u : Fin (n_E + n_I + 3) → ℝ) :
    distributionSpatialCol α γ δ a u (stateGradIdx n_E n_I) = a := by
  dsimp [distributionSpatialCol, stateGradIdx]
  split_ifs <;> first | rfl | omega

/-- Second (temporal) column vector field of the distribution map $\Phi$ (`virus2.tex`, Section 1,
lines 253–265), obtained by extending
$\varphi(E, I, V, W) + (0, \dots, 0, D_{PCF} a, \psi)$ with first coordinate $-\beta T V$. -/
noncomputable def distributionTemporalCol {n_E n_I : ℕ}
    (β c_E c_I p c D_PCF v_a a ψ : ℝ) (u : Fin (n_E + n_I + 3) → ℝ) :
    Fin (n_E + n_I + 3) → ℝ :=
  Fin.cons (-β * u (targetIdx n_E n_I) * u (stateViralIdx n_E n_I))
    (influenzaSliceEndo n_E n_I β (u (targetIdx n_E n_I)) c_E c_I p c v_a (sliceCoords u) +
      Pi.single (viralIdx n_E n_I) (D_PCF * a) + Pi.single (gradIdx n_E n_I) ψ)

/-- Section 2 decomposition of the second column of $\Phi$ in terms of $\varphi$ (`virus2.tex`,
Section 2, lines 350–358). -/
theorem distributionTemporalCol_eq_cons_sliceEndo {n_E n_I : ℕ}
    (β c_E c_I p c D_PCF v_a a ψ : ℝ) (u : Fin (n_E + n_I + 3) → ℝ) :
    distributionTemporalCol β c_E c_I p c D_PCF v_a a ψ u =
      Fin.cons (-β * u (targetIdx n_E n_I) * u (stateViralIdx n_E n_I))
        (influenzaSliceEndo n_E n_I β (u (targetIdx n_E n_I)) c_E c_I p c v_a (sliceCoords u) +
          Pi.single (viralIdx n_E n_I) (D_PCF * a) + Pi.single (gradIdx n_E n_I) ψ) := rfl

/-- Section 3.1 ($n_E = 0$) decomposition of the second column of $\Phi$ via the affine
perturbation $\varphi(I, V, W) + (0, \dots, 0, D_{PCF} a, 0) + (0, \dots, 0, \psi)$
(`virus2.tex`, Section 3.1, lines 890–906). -/
theorem distributionTemporalCol_zero_eq_cons_noEclipseEndo {n_I : ℕ}
    (β c_E c_I p c D_PCF v_a a ψ : ℝ) (u : Fin (0 + n_I + 3) → ℝ) :
    distributionTemporalCol (n_E := 0) β c_E c_I p c D_PCF v_a a ψ u =
      Fin.cons (-β * u (targetIdx 0 n_I) * u (stateViralIdx 0 n_I))
        ((noEclipseEquiv n_I).symm
            (noEclipseEndo n_I β (u (targetIdx 0 n_I)) c_I p c v_a
              (noEclipseEquiv n_I (sliceCoords u))) +
          Pi.single (viralIdx 0 n_I) (D_PCF * a) + Pi.single (gradIdx 0 n_I) ψ) := by
  rw [distributionTemporalCol_eq_cons_sliceEndo,
    noEclipseEquiv_symm_noEclipseEndo n_I β (u (targetIdx 0 n_I)) c_E c_I p c v_a,
    (noEclipseEquiv n_I).symm_apply_apply]

@[simp, grind =] lemma distributionTemporalCol_target {n_E n_I : ℕ}
    (β c_E c_I p c D_PCF v_a a ψ : ℝ) (u : Fin (n_E + n_I + 3) → ℝ) :
    distributionTemporalCol β c_E c_I p c D_PCF v_a a ψ u (targetIdx n_E n_I) =
      -β * u (targetIdx n_E n_I) * u (stateViralIdx n_E n_I) := rfl

@[simp, grind =] lemma distributionTemporalCol_eclipse_zero {n_E n_I : ℕ} (hE : 0 < n_E)
    (β c_E c_I p c D_PCF v_a a ψ : ℝ) (u : Fin (n_E + n_I + 3) → ℝ) :
    distributionTemporalCol β c_E c_I p c D_PCF v_a a ψ u (stateEclipseIdx ⟨0, hE⟩) =
      β * u (targetIdx n_E n_I) * u (stateViralIdx n_E n_I) -
        c_E * u (stateEclipseIdx ⟨0, hE⟩) := by
  rw [← stateEclipseIdx_succ n_E n_I ⟨0, hE⟩, distributionTemporalCol, Fin.cons_succ]
  simp [influenzaSliceEndo_apply_eclipse_zero]

@[simp, grind =] lemma distributionTemporalCol_eclipse_succ {n_E n_I : ℕ} (i : ℕ) (hi : i + 1 < n_E)
    (β c_E c_I p c D_PCF v_a a ψ : ℝ) (u : Fin (n_E + n_I + 3) → ℝ) :
    distributionTemporalCol β c_E c_I p c D_PCF v_a a ψ u (stateEclipseIdx ⟨i + 1, hi⟩) =
      c_E * u (stateEclipseIdx ⟨i, by omega⟩) - c_E * u (stateEclipseIdx ⟨i + 1, hi⟩) := by
  rw [← stateEclipseIdx_succ n_E n_I ⟨i + 1, hi⟩, distributionTemporalCol, Fin.cons_succ]
  simp [influenzaSliceEndo_apply_eclipse_succ]

@[simp, grind =] lemma distributionTemporalCol_infectious_zero_of_pos {n_E n_I : ℕ}
    (hE : 0 < n_E) (hI : 0 < n_I) (β c_E c_I p c D_PCF v_a a ψ : ℝ)
    (u : Fin (n_E + n_I + 3) → ℝ) :
    distributionTemporalCol β c_E c_I p c D_PCF v_a a ψ u (stateInfectiousIdx ⟨0, hI⟩) =
      c_E * u (stateEclipseIdx ⟨n_E - 1, by omega⟩) - c_I * u (stateInfectiousIdx ⟨0, hI⟩) := by
  rw [← stateInfectiousIdx_succ n_E n_I ⟨0, hI⟩, distributionTemporalCol, Fin.cons_succ]
  simp [influenzaSliceEndo_apply_infectious_zero_of_pos hE hI]

@[simp, grind =] lemma distributionTemporalCol_infectious_zero_of_zero {n_I : ℕ}
    (hI : 0 < n_I) (β c_E c_I p c D_PCF v_a a ψ : ℝ) (u : Fin (0 + n_I + 3) → ℝ) :
    distributionTemporalCol (n_E := 0) β c_E c_I p c D_PCF v_a a ψ u
        (stateInfectiousIdx (n_E := 0) ⟨0, hI⟩) =
      β * u (targetIdx 0 n_I) * u (stateViralIdx 0 n_I) -
        c_I * u (stateInfectiousIdx (n_E := 0) ⟨0, hI⟩) := by
  rw [← stateInfectiousIdx_succ 0 n_I ⟨0, hI⟩, distributionTemporalCol, Fin.cons_succ]
  simp [influenzaSliceEndo_apply_infectious_zero_of_zero hI]

@[simp, grind =] lemma distributionTemporalCol_infectious_succ {n_E n_I : ℕ} (j : ℕ)
    (hj : j + 1 < n_I) (β c_E c_I p c D_PCF v_a a ψ : ℝ) (u : Fin (n_E + n_I + 3) → ℝ) :
    distributionTemporalCol β c_E c_I p c D_PCF v_a a ψ u (stateInfectiousIdx ⟨j + 1, hj⟩) =
      c_I * u (stateInfectiousIdx ⟨j, by omega⟩) - c_I * u (stateInfectiousIdx ⟨j + 1, hj⟩) := by
  rw [← stateInfectiousIdx_succ n_E n_I ⟨j + 1, hj⟩, distributionTemporalCol, Fin.cons_succ]
  simp [influenzaSliceEndo_apply_infectious_succ]

@[simp, grind =] lemma distributionTemporalCol_viral {n_E n_I : ℕ}
    (β c_E c_I p c D_PCF v_a a ψ : ℝ) (u : Fin (n_E + n_I + 3) → ℝ) :
    distributionTemporalCol β c_E c_I p c D_PCF v_a a ψ u (stateViralIdx n_E n_I) =
      p * (∑ j : Fin n_I, u (stateInfectiousIdx j)) - c * u (stateViralIdx n_E n_I) +
        D_PCF * a + v_a * u (stateGradIdx n_E n_I) := by
  rw [← stateViralIdx_succ n_E n_I, distributionTemporalCol, Fin.cons_succ]
  simp only [Pi.add_apply, influenzaSliceEndo_apply_viral,
    sliceCoords_infectiousIdx, sliceCoords_viralIdx, sliceCoords_gradIdx, stateViralIdx_succ,
    Pi.single_eq_same, Pi.single_eq_of_ne (viralIdx_ne_gradIdx n_E n_I), add_zero]
  ring

@[simp, grind =] lemma distributionTemporalCol_grad {n_E n_I : ℕ}
    (β c_E c_I p c D_PCF v_a a ψ : ℝ) (u : Fin (n_E + n_I + 3) → ℝ) :
    distributionTemporalCol β c_E c_I p c D_PCF v_a a ψ u (stateGradIdx n_E n_I) = ψ := by
  rw [← stateGradIdx_succ n_E n_I, distributionTemporalCol, Fin.cons_succ]
  simp

/-- The $(n_E + n_I + 3) \times 2$ matrix of the distribution map
$\Phi_{T, E_1, \dots, E_{n_E}, I_1, \dots, I_{n_I}, V, W}$ (`virus2.tex`, lines 253–265). -/
noncomputable def distributionMatrix {n_E n_I : ℕ} (β c_E c_I p c D_PCF v_a a : ℝ)
    (α : (Fin (n_E + n_I + 3) → ℝ) → ℝ)
    (γ : (Fin (n_E + n_I + 3) → ℝ) → Fin n_E → ℝ)
    (δ : (Fin (n_E + n_I + 3) → ℝ) → Fin n_I → ℝ)
    (ψ : (Fin (n_E + n_I + 3) → ℝ) → ℝ)
    (u : Fin (n_E + n_I + 3) → ℝ) : Matrix (Fin (n_E + n_I + 3)) (Fin 2) ℝ :=
  Matrix.of fun k j ↦
    if j = 0 then distributionSpatialCol (α u) (γ u) (δ u) a u k
    else distributionTemporalCol β c_E c_I p c D_PCF v_a a (ψ u) u k

/-- The linear map $\Phi_{T, E_1, \dots, E_{n_E}, I_1, \dots, I_{n_I}, V, W} : \mathbb{R}^2 \to
\mathbb{R}^{n_E + n_I + 3}$ defining the $2$-distribution (`virus2.tex`, lines 245–273). -/
noncomputable def distributionMap {n_E n_I : ℕ} (β c_E c_I p c D_PCF v_a a : ℝ)
    (α : (Fin (n_E + n_I + 3) → ℝ) → ℝ)
    (γ : (Fin (n_E + n_I + 3) → ℝ) → Fin n_E → ℝ)
    (δ : (Fin (n_E + n_I + 3) → ℝ) → Fin n_I → ℝ)
    (ψ : (Fin (n_E + n_I + 3) → ℝ) → ℝ)
    (u : Fin (n_E + n_I + 3) → ℝ) :
    (Fin 2 → ℝ) →ₗ[ℝ] (Fin (n_E + n_I + 3) → ℝ) :=
  Matrix.toLin' (distributionMatrix β c_E c_I p c D_PCF v_a a α γ δ ψ u)

lemma distributionMap_apply_eq_add {n_E n_I : ℕ} (β c_E c_I p c D_PCF v_a a : ℝ)
    (α : (Fin (n_E + n_I + 3) → ℝ) → ℝ)
    (γ : (Fin (n_E + n_I + 3) → ℝ) → Fin n_E → ℝ)
    (δ : (Fin (n_E + n_I + 3) → ℝ) → Fin n_I → ℝ)
    (ψ : (Fin (n_E + n_I + 3) → ℝ) → ℝ)
    (u : Fin (n_E + n_I + 3) → ℝ) (dx dt : ℝ) :
    distributionMap β c_E c_I p c D_PCF v_a a α γ δ ψ u ![dx, dt] =
      dx • distributionSpatialCol (α u) (γ u) (δ u) a u +
        dt • distributionTemporalCol β c_E c_I p c D_PCF v_a a (ψ u) u := by
  ext k
  simp only [distributionMap, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    distributionMatrix, Matrix.of_apply, ↓reduceIte, Fin.isValue, Matrix.cons_val_zero,
    one_ne_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Integral-surface condition for $S : \mathbb{R}^2 \to \mathbb{R}^{n_E + n_I + 3}$: at every
$(x_0, t_0) \in \mathbb{R}^2$, the differential $S'(x_0, t_0)$ coincides with
$\Phi_{S(x_0, t_0)}$ (`virus2.tex`, Section 1, lines 230–286). -/
def IsIntegralSurface {n_E n_I : ℕ} (β τ_E τ_I p c D_PCF v_a a : ℝ)
    (α : (Fin (n_E + n_I + 3) → ℝ) → ℝ)
    (γ : (Fin (n_E + n_I + 3) → ℝ) → Fin n_E → ℝ)
    (δ : (Fin (n_E + n_I + 3) → ℝ) → Fin n_I → ℝ)
    (ψ : (Fin (n_E + n_I + 3) → ℝ) → ℝ)
    (S : ℝ × ℝ → (Fin (n_E + n_I + 3) → ℝ)) : Prop :=
  ∀ (q : ℝ × ℝ) (dx dt : ℝ),
    fderiv ℝ S q (dx, dt) =
      distributionMap β (eclipseRate n_E τ_E) (infectiousRate n_I τ_I) p c D_PCF v_a a
        α γ δ ψ (S q) ![dx, dt]

/-- A smooth map $S : \mathbb{R}^2 \to \mathbb{R}^{n_E + n_I + 3}$ is an integral surface of
$\Phi$ if and only if $S$ solves the differential system `\eqref{egyenlet0}` together with the
first-column spatial transport equations $\partial_x T = \alpha, \partial_x E_i = \gamma_{i-1},
\partial_x I_j = \delta_{j-1}, \partial_x W = a$ and $\partial_t W = \psi$. -/
theorem isIntegralSurface_iff_satisfiesInfluenzaPDE {n_E n_I : ℕ}
    (β τ_E τ_I p c D_PCF v_a a : ℝ)
    (α : (Fin (n_E + n_I + 3) → ℝ) → ℝ)
    (γ : (Fin (n_E + n_I + 3) → ℝ) → Fin n_E → ℝ)
    (δ : (Fin (n_E + n_I + 3) → ℝ) → Fin n_I → ℝ)
    (ψ : (Fin (n_E + n_I + 3) → ℝ) → ℝ)
    (S : ℝ × ℝ → (Fin (n_E + n_I + 3) → ℝ)) :
    IsIntegralSurface β τ_E τ_I p c D_PCF v_a a α γ δ ψ S ↔
      SatisfiesInfluenzaPDE n_E n_I β τ_E τ_I p c D_PCF v_a a S ∧
      ∀ q : ℝ × ℝ,
        partialX S q (targetIdx n_E n_I) = α (S q) ∧
        (∀ i : Fin n_E, partialX S q (stateEclipseIdx i) = γ (S q) i) ∧
        (∀ j : Fin n_I, partialX S q (stateInfectiousIdx j) = δ (S q) j) ∧
        partialT S q (stateGradIdx n_E n_I) = ψ (S q) := by
  let c_E := eclipseRate n_E τ_E
  let c_I := infectiousRate n_I τ_I
  constructor
  · intro hS
    have hX : ∀ q : ℝ × ℝ,
        partialX S q = distributionSpatialCol (α (S q)) (γ (S q)) (δ (S q)) a (S q) := by
      intro q
      have h1 := hS q 1 0
      rw [← partialX_def, distributionMap_apply_eq_add, one_smul, zero_smul, add_zero] at h1
      exact h1
    have hT : ∀ q : ℝ × ℝ,
        partialT S q = distributionTemporalCol β c_E c_I p c D_PCF v_a a (ψ (S q)) (S q) := by
      intro q
      have h2 := hS q 0 1
      rw [← partialT_def, distributionMap_apply_eq_add, zero_smul, one_smul, zero_add] at h2
      exact h2
    refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩
    · refine ⟨?_, fun hE ↦ ?_, fun i hi ↦ ?_, fun hI ↦ ?_, fun j hj ↦ ?_, ?_, ?_, ?_⟩
      · rw [hT q]; simp
      · rw [hT q]; simp [c_E]
      · rw [hT q]; simp [c_E]
      · rw [hT q]
        rcases Nat.eq_zero_or_pos n_E with hE0 | hEpos
        · subst hE0; simp [c_I]
        · simp [hEpos, c_E, c_I]
      · rw [hT q]; simp [c_I]
      · rw [hT q]; simp
      · rw [hX q]; simp
      · rw [hX q]; simp
    · refine ⟨?_, fun i ↦ ?_, fun j ↦ ?_, ?_⟩
      · rw [hX q]; simp
      · rw [hX q]; simp
      · rw [hX q]; simp
      · rw [hT q]; simp
  · rintro ⟨hPDE, hTrans⟩ q dx dt
    obtain ⟨hT_eq, hE0_eq, hE_succ, hI0_eq, hI_succ, hV_t, hV_x, hW_x⟩ := hPDE q
    obtain ⟨hT_x, hE_x, hI_x, hW_t⟩ := hTrans q
    have hX : partialX S q = distributionSpatialCol (α (S q)) (γ (S q)) (δ (S q)) a (S q) := by
      ext k
      rcases eq_stateIdx_of_fin k with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
      · simp [hT_x]
      · simp [hE_x]
      · simp [hI_x]
      · simp [hV_x]
      · simp [hW_x]
    have hT : partialT S q =
        distributionTemporalCol β c_E c_I p c D_PCF v_a a (ψ (S q)) (S q) := by
      ext k
      rcases eq_stateIdx_of_fin k with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
      · simp [hT_eq]
      · rcases i with ⟨_ | i, hi⟩
        · simpa [c_E] using hE0_eq hi
        · simpa [c_E] using hE_succ i hi
      · rcases j with ⟨_ | j, hj⟩
        · have h0 := hI0_eq hj
          rcases Nat.eq_zero_or_pos n_E with hE0 | hEpos
          · subst hE0; simpa [c_I] using h0
          · simpa [hEpos, c_E, c_I] using h0
        · simpa [c_I] using hI_succ j hj
      · simp [hV_t]
      · simp [hW_t]
    have hdecomp : (dx, dt) = dx • ((1 : ℝ), (0 : ℝ)) + dt • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hdecomp, map_add, map_smul, map_smul, ← partialX_def, ← partialT_def, hX, hT,
      distributionMap_apply_eq_add]
where
  eq_stateIdx_of_fin {n_E n_I : ℕ} (k : Fin (n_E + n_I + 3)) :
      k = targetIdx n_E n_I ∨
      (∃ i : Fin n_E, k = stateEclipseIdx i) ∨
      (∃ j : Fin n_I, k = stateInfectiousIdx j) ∨
      k = stateViralIdx n_E n_I ∨
      k = stateGradIdx n_E n_I := by
    by_cases hk0 : k.1 = 0
    · exact Or.inl (Fin.ext hk0)
    · by_cases hkE : k.1 < n_E + 1
      · refine Or.inr (Or.inl ⟨⟨k.1 - 1, by omega⟩, Fin.ext ?_⟩)
        simp [stateEclipseIdx]; omega
      · by_cases hkI : k.1 < n_E + n_I + 1
        · refine Or.inr (Or.inr (Or.inl ⟨⟨k.1 - (n_E + 1), by omega⟩, Fin.ext ?_⟩))
          simp [stateInfectiousIdx]; omega
        · by_cases hkV : k.1 = n_E + n_I + 1
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext hkV))))
          · refine Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext ?_))))
            have hk3 := k.2; simp [stateGradIdx]; omega

/-! ### Section 2 example spatial vector field and rank-two linear independence -/

/-- Section 2 example spatial column vector $[-r_1 W, r_2 W, \dots, r_{n_E + n_I + 2} W, a]$ with
$r_{n_E + n_I + 2} = 1$ (`virus2.tex`, Section 2, lines 374–383). -/
noncomputable def exampleSpatialCol {n_E n_I : ℕ} (r : Fin (n_E + n_I + 2) → ℝ) (a : ℝ)
    (u : Fin (n_E + n_I + 3) → ℝ) : Fin (n_E + n_I + 3) → ℝ :=
  distributionSpatialCol (-r ⟨0, by omega⟩ * u (stateGradIdx n_E n_I))
    (fun i ↦ r ⟨i.1 + 1, by omega⟩ * u (stateGradIdx n_E n_I))
    (fun j ↦ r ⟨n_E + j.1 + 1, by omega⟩ * u (stateGradIdx n_E n_I)) a u

/-- When $a \neq 0$ and $\psi = 0$, the Section 2 example spatial vector field and the temporal
vector field of $\Phi$ are linearly independent over $\mathbb{R}$ (so $\Phi$ has rank $2$). -/
theorem linearIndependent_exampleSpatialCol_temporalCol {n_E n_I : ℕ}
    {β c_E c_I p c D_PCF v_a a : ℝ} (ha : a ≠ 0) (r : Fin (n_E + n_I + 2) → ℝ)
    (u : Fin (n_E + n_I + 3) → ℝ)
    (hcol2 : distributionTemporalCol β c_E c_I p c D_PCF v_a a 0 u ≠ 0) :
    LinearIndependent ℝ
      ![exampleSpatialCol r a u, distributionTemporalCol β c_E c_I p c D_PCF v_a a 0 u] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum :
      g 0 • exampleSpatialCol r a u +
        g 1 • distributionTemporalCol β c_E c_I p c D_PCF v_a a 0 u = 0 := by
    simpa [Fin.sum_univ_two] using hg
  have hg0 : g 0 = 0 := by
    have hgrad := congrFun hsum (stateGradIdx n_E n_I)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, exampleSpatialCol,
      distributionSpatialCol_grad, distributionTemporalCol_grad, mul_zero, add_zero] at hgrad
    exact (mul_eq_zero.mp hgrad).resolve_right ha
  have hg1 : g 1 = 0 := by
    rw [hg0, zero_smul, zero_add] at hsum
    exact (smul_eq_zero.mp hsum).resolve_right hcol2
  intro k
  rcases k with ⟨_ | _ | _, hk⟩
  · exact hg0
  · exact hg1
  · omega

end Papers.arxiv_2110_02790
