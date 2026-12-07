module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Paolo Piersanti, Kristen White, Bogdan Dragnea, Roger Temam, "Modelling Virus Contact Mechanics
under Atomic Force Imaging Conditions", arXiv:2112.15340 (v4), https://arxiv.org/abs/2112.15340v4.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2112_15340.Energy

import PaperLib.Optimization.GameTheory.ParametricVariationalInequality

/-!
# Admissible Contact Set, Energy Minimization, and Variational Inequalities

This module formalizes the contact mechanics problem of Section 4 and the irreversible-adhesion
equilibrium restoration problem of Section 6 of `arXiv:2112.15340v4`:

1. **Admissible displacement set $\mathcal{U}$**: the non-penetration constraint set
   $\mathcal{U} = \{V = (\vec{v}_i)_{i=2}^n \in \mathbb{R}^{2n-2} :
   (\overrightarrow{OP_i} + \vec{v}_i) \cdot \vec{e}_2 \ge 0\text{ for all } 2 \le i \le n\}$
   in `DispSpace n` (`EuclideanSpace ℝ (DispIndex n)`), together with proofs that
   $0 \in \mathcal{U}$ (hence $\mathcal{U}$ is nonempty), $\mathcal{U}$ is closed, and
   $\mathcal{U}$ is convex.
2. **Equivalence between quadratic minimization and variational inequalities**: the total
   potential energy functional $\mathcal{E}(V) = J(V) - F^T V$ attains its infimum over
   $\mathcal{U}$ at $U$ (`IsEnergyMinimizer`, equivalently `U ∈ K ∧ IsMinOn ... K U` and
   `IsGLB (totalPotential ... '' K) ...`) if and only if $U \in \mathcal{U}$ satisfies the
   variational inequality
   $((k \Sigma^T \Sigma + \kappa C^2 \Theta^T \Theta) U) \cdot (V - U) \ge F \cdot (V - U)$
   for all $V \in \mathcal{U}$.
3. **Existence and uniqueness of the equilibrium**: existence and uniqueness of both the
   minimizer of $V \mapsto J(V) - F^T V$ over $\mathcal{U}$ and the solution of the equivalent
   variational inequality, proved directly via `PaperLib.Optimization.GameTheory`
   (Lions–Stampacchia strong monotonicity) under standard Lean axioms.
4. **Irreversible-adhesion relaxation (Section 6)**: given any set $I$ of free vertices that
   engaged contact with the substrate under loading, the relaxed admissible set
   $\mathcal{U}_{\mathrm{adh}}(I)$ fixes their vertical coordinate on $\{y = 0\}$ while allowing
   unconstrained horizontal sliding and keeping the remaining free vertices above $\{y = 0\}$.
   We prove that $\mathcal{U}_{\mathrm{adh}}(I)$ is nonempty, closed, and convex, and that the
   unloaded ($F = 0$) relaxation problem admits a unique equilibrium satisfying the corresponding
   variational inequality.
5. **Regular decagon instantiation**: concrete non-degenerate instantiation on the regular decagon
   ($n = 10$, $\ell = 1$, $k = \kappa = 1$) under downward uniform normal load $f = 0.25$
   (Section 5, Figure 2b), verifying that all hypotheses hold jointly and the equilibrium is
   uniquely determined and nontrivial (nonzero displacement).

## Main declarations

* `Papers.arxiv_2112_15340.admissibleSet`: the non-penetration admissible displacement set
  $\mathcal{U} \subseteq \mathbb{R}^{2n-2}$.
* `Papers.arxiv_2112_15340.zero_mem_admissibleSet`,
  `Papers.arxiv_2112_15340.nonempty_admissibleSet`,
  `Papers.arxiv_2112_15340.isClosed_admissibleSet`,
  `Papers.arxiv_2112_15340.convex_admissibleSet`: topological and convexity properties of
  $\mathcal{U}$.
* `Papers.arxiv_2112_15340.totalPotential`: quadratic objective $V \mapsto J(V) - F^T V$.
* `Papers.arxiv_2112_15340.IsEnergyMinimizer`: global minimizer predicate over an admissible set
  $K$, bridged to `IsMinOn` (`isEnergyMinimizer_iff_mem_and_isMinOn`) and `IsGLB`
  (`isGLB_image_totalPotential_of_isEnergyMinimizer`).
* `Papers.arxiv_2112_15340.IsVariationalSol`: variational inequality solution predicate
  $U \in K \land \forall V \in K,\; \langle A U, V - U \rangle \ge \langle F, V - U \rangle$.
* `Papers.arxiv_2112_15340.isEnergyMinimizer_iff_isVariationalSol`: equivalence of energy
  minimization and the variational inequality on any convex set $K$.
* `Papers.arxiv_2112_15340.existsUnique_isEnergyMinimizer_admissibleSet`,
  `Papers.arxiv_2112_15340.existsUnique_isVariationalSol_admissibleSet`: existence and
  uniqueness of the constrained equilibrium under arbitrary body force $F \in \mathbb{R}^{2n-2}$.
* `Papers.arxiv_2112_15340.adhesionAdmissibleSet`,
  `Papers.arxiv_2112_15340.nonempty_adhesionAdmissibleSet`,
  `Papers.arxiv_2112_15340.isClosed_adhesionAdmissibleSet`,
  `Papers.arxiv_2112_15340.convex_adhesionAdmissibleSet`,
  `Papers.arxiv_2112_15340.existsUnique_adhesion_equilibrium`: well-posedness of the
  irreversible-adhesion relaxation problem of Section 6.
* `Papers.arxiv_2112_15340.decagon_equilibrium_existsUnique_and_nontrivial`: concrete
  witness for the regular decagon ($n = 10$, $k = \kappa = 1$, uniform downward load $f = 0.25$).

## Source correspondence

Formalizes Section 4 (lines 192--209), Section 5 (uniform downward load setup, lines 213--217),
and Section 6 (irreversible-adhesion sliding relaxation, lines 236--240) of `arXiv:2112.15340v4`
(`ApplAnMs.tex`):
* Admissible set $\mathcal{U}$ and its nonemptiness ($0 \in \mathcal{U}$), closedness, and
  convexity: `Papers.arxiv_2112_15340.admissibleSet`,
  `Papers.arxiv_2112_15340.zero_mem_admissibleSet`,
  `Papers.arxiv_2112_15340.nonempty_admissibleSet`,
  `Papers.arxiv_2112_15340.isClosed_admissibleSet`,
  `Papers.arxiv_2112_15340.convex_admissibleSet`.
* Existence and uniqueness of the minimizer of $\inf_{V \in \mathcal{U}} (J(V) - F^T V)$:
  `Papers.arxiv_2112_15340.existsUnique_isEnergyMinimizer_admissibleSet`,
  `Papers.arxiv_2112_15340.isEnergyMinimizer_iff_mem_and_isMinOn`,
  `Papers.arxiv_2112_15340.isGLB_image_totalPotential_of_isEnergyMinimizer`.
* Equivalence with the variational inequality
  $((k \Sigma^T \Sigma + \kappa C^2 \Theta^T \Theta) U) \cdot (V - U) \ge F \cdot (V - U)$:
  `Papers.arxiv_2112_15340.isEnergyMinimizer_iff_isVariationalSol`,
  `Papers.arxiv_2112_15340.existsUnique_isVariationalSol_admissibleSet`.
* Irreversible-adhesion relaxation problem (Section 6):
  `Papers.arxiv_2112_15340.adhesionAdmissibleSet`,
  `Papers.arxiv_2112_15340.existsUnique_adhesion_equilibrium`.
-/

public section

open Matrix Set
open scoped Real RealInnerProductSpace

namespace Papers.arxiv_2112_15340

/-! ### Admissible displacement set $\mathcal{U}$ -/

/-- The admissible displacement set
$\mathcal{U} = \{V = (\vec{v}_i)_{i=2}^n \in \mathbb{R}^{2n-2} :
(\overrightarrow{OP_i} + \vec{v}_i) \cdot \vec{e}_2 \ge 0 \text{ for all } 2 \le i \le n\}$
in `DispSpace n`, encoding non-penetration of the flat rigid substrate $\{y = 0\}$. -/
@[expose, nolint defsWithUnderscore]
def admissibleSet {n : ℕ} (poly : Polygon PlanarVec n) : Set (DispSpace n) :=
  {V | ∀ j : Fin (n - 1),
    0 ≤ inner ℝ (poly (freeVertexIdx j) + toNodalDisp V j) e2}

/-- Definitional unfolding of `admissibleSet`. -/
theorem admissibleSet_def {n : ℕ} (poly : Polygon PlanarVec n) :
    admissibleSet poly =
      {V | ∀ j : Fin (n - 1),
        0 ≤ inner ℝ (poly (freeVertexIdx j) + toNodalDisp V j) e2} := rfl

@[simp, grind =]
theorem mem_admissibleSet_iff {n : ℕ} (poly : Polygon PlanarVec n) {V : DispSpace n} :
    V ∈ admissibleSet poly ↔
      ∀ j : Fin (n - 1), 0 ≤ poly (freeVertexIdx j) 1 + V.ofLp (j, 1) := by
  simp [admissibleSet_def]

/-- The zero displacement belongs to $\mathcal{U}$ whenever the undeformed reference polygon lies
in the upper half-plane $\{y \ge 0\}$ (in particular for `regularPolygon n ℓ` with $n \ge 3$ and
$\ell > 0$). -/
theorem zero_mem_admissibleSet {n : ℕ} (hn : 3 ≤ n) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (0 : DispSpace n) ∈ admissibleSet (regularPolygon n ℓ) := by
  rw [mem_admissibleSet_iff]
  intro j
  simpa using regularPolygon_y_nonneg hn hℓ (freeVertexIdx j)

/-- The admissible set $\mathcal{U}$ for the reference regular $n$-gon ($n \ge 3$, $\ell > 0$) is
nonempty. -/
theorem nonempty_admissibleSet {n : ℕ} (hn : 3 ≤ n) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (admissibleSet (regularPolygon n ℓ)).Nonempty :=
  ⟨0, zero_mem_admissibleSet hn hℓ⟩

/-- The admissible set $\mathcal{U}$ is closed in $\mathbb{R}^{2n-2}$. -/
theorem isClosed_admissibleSet {n : ℕ} (poly : Polygon PlanarVec n) :
    IsClosed (admissibleSet poly) := by
  have heq : admissibleSet poly =
      ⋂ j : Fin (n - 1), {V : DispSpace n | 0 ≤ poly (freeVertexIdx j) 1 + V.ofLp (j, 1)} := by
    ext V; simp
  rw [heq]
  exact isClosed_iInter fun j ↦
    isClosed_le continuous_const
      (continuous_const.add
        ((continuous_apply (j, 1)).comp (PiLp.continuous_ofLp 2 fun _ : DispIndex n ↦ ℝ)))

/-- The admissible set $\mathcal{U}$ is convex in $\mathbb{R}^{2n-2}$. -/
theorem convex_admissibleSet {n : ℕ} (poly : Polygon PlanarVec n) :
    Convex ℝ (admissibleSet poly) := by
  intro U hU V hV a b ha hb hab
  rw [mem_admissibleSet_iff] at hU hV ⊢
  intro j
  have h1 := hU j
  have h2 := hV j
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hrew : poly (freeVertexIdx j) 1 + (a * U.ofLp (j, 1) + b * V.ofLp (j, 1)) =
      a * (poly (freeVertexIdx j) 1 + U.ofLp (j, 1)) +
        b * (poly (freeVertexIdx j) 1 + V.ofLp (j, 1)) := by
    calc poly (freeVertexIdx j) 1 + (a * U.ofLp (j, 1) + b * V.ofLp (j, 1))
        = (a + b) * poly (freeVertexIdx j) 1 + (a * U.ofLp (j, 1) + b * V.ofLp (j, 1)) := by
          rw [hab, one_mul]
      _ = a * (poly (freeVertexIdx j) 1 + U.ofLp (j, 1)) +
            b * (poly (freeVertexIdx j) 1 + V.ofLp (j, 1)) := by ring
  rw [hrew]
  exact add_nonneg (mul_nonneg ha h1) (mul_nonneg hb h2)

/-! ### Total potential energy, minimization, and variational inequalities -/

/-- Total potential energy functional $V \mapsto J(V) - F^T V$ on `DispSpace n`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def totalPotential {n : ℕ} (poly : Polygon PlanarVec n)
    (k κ C : ℝ) (F V : DispSpace n) : ℝ :=
  totalEnergy poly k κ C V - inner ℝ F V

/-- Definitional unfolding of `totalPotential`. -/
theorem totalPotential_def {n : ℕ} (poly : Polygon PlanarVec n)
    (k κ C : ℝ) (F V : DispSpace n) :
    totalPotential poly k κ C F V = totalEnergy poly k κ C V - inner ℝ F V := rfl

/-- Coordinate dot-product formula for `totalPotential`:
$\mathcal{E}(V) = J(V) - F^T V$. -/
theorem totalPotential_eq_sub_dotProduct {n : ℕ} (poly : Polygon PlanarVec n)
    (k κ C : ℝ) (F V : DispSpace n) :
    totalPotential poly k κ C F V = totalEnergy poly k κ C V - F.ofLp ⬝ᵥ V.ofLp := by
  rw [totalPotential_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- Predicate stating that $U$ is a global minimizer of $V \mapsto J(V) - F^T V$ over $K$. -/
@[nolint defsWithUnderscore]
def IsEnergyMinimizer {n : ℕ} (poly : Polygon PlanarVec n)
    (k κ C : ℝ) (F : DispSpace n) (K : Set (DispSpace n)) (U : DispSpace n) : Prop :=
  U ∈ K ∧ ∀ V ∈ K, totalPotential poly k κ C F U ≤ totalPotential poly k κ C F V

/-- Definitional unfolding of `IsEnergyMinimizer`. -/
theorem isEnergyMinimizer_def {n : ℕ} (poly : Polygon PlanarVec n)
    (k κ C : ℝ) (F : DispSpace n) (K : Set (DispSpace n)) (U : DispSpace n) :
    IsEnergyMinimizer poly k κ C F K U ↔
      U ∈ K ∧ ∀ V ∈ K, totalPotential poly k κ C F U ≤ totalPotential poly k κ C F V :=
  Iff.rfl

@[simp, grind =]
theorem isEnergyMinimizer_iff {n : ℕ} (poly : Polygon PlanarVec n)
    (k κ C : ℝ) (F : DispSpace n) (K : Set (DispSpace n)) (U : DispSpace n) :
    IsEnergyMinimizer poly k κ C F K U ↔
      U ∈ K ∧ ∀ V ∈ K, totalPotential poly k κ C F U ≤ totalPotential poly k κ C F V :=
  Iff.rfl

/-- Equivalence between `IsEnergyMinimizer` and Mathlib's `IsMinOn` on $K$. -/
theorem isEnergyMinimizer_iff_mem_and_isMinOn {n : ℕ} (poly : Polygon PlanarVec n)
    (k κ C : ℝ) (F : DispSpace n) (K : Set (DispSpace n)) (U : DispSpace n) :
    IsEnergyMinimizer poly k κ C F K U ↔
      U ∈ K ∧ IsMinOn (totalPotential poly k κ C F) K U := by
  rw [isEnergyMinimizer_iff, isMinOn_iff]

/-- Any global minimizer $U$ attains the greatest lower bound $\inf_{V \in K} (J(V) - F^T V)$ of
the image `(totalPotential poly k κ C F) '' K`. -/
theorem isGLB_image_totalPotential_of_isEnergyMinimizer {n : ℕ} {poly : Polygon PlanarVec n}
    {k κ C : ℝ} {F : DispSpace n} {K : Set (DispSpace n)} {U : DispSpace n}
    (hU : IsEnergyMinimizer poly k κ C F K U) :
    IsGLB ((totalPotential poly k κ C F) '' K) (totalPotential poly k κ C F U) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨V, hVK, rfl⟩
    exact hU.2 V hVK
  · intro b hb
    exact hb ⟨U, hU.1, rfl⟩

/-- Euclidean action of the total stiffness matrix
$A = k \Sigma^T \Sigma + \kappa C^2 \Theta^T \Theta$ on a displacement vector
$U \in \mathbb{R}^{2n-2}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def applyStiffness {n : ℕ} (poly : Polygon PlanarVec n)
    (k κ C : ℝ) (U : DispSpace n) : DispSpace n :=
  WithLp.toLp 2 (totalEnergyMatrix poly k κ C *ᵥ U.ofLp)

/-- Definitional unfolding of `applyStiffness`. -/
theorem applyStiffness_def {n : ℕ} (poly : Polygon PlanarVec n)
    (k κ C : ℝ) (U : DispSpace n) :
    applyStiffness poly k κ C U = WithLp.toLp 2 (totalEnergyMatrix poly k κ C *ᵥ U.ofLp) := rfl

@[simp, grind =]
theorem inner_applyStiffness {n : ℕ} (poly : Polygon PlanarVec n)
    (k κ C : ℝ) (U W : DispSpace n) :
    inner ℝ (applyStiffness poly k κ C U) W =
      (totalEnergyMatrix poly k κ C *ᵥ U.ofLp) ⬝ᵥ W.ofLp := by
  rw [applyStiffness_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- Predicate stating that $U \in K$ solves the variational inequality
$\big((k \Sigma^T \Sigma + \kappa C^2 \Theta^T \Theta) U\big) \cdot (V - U) \ge F \cdot (V - U)$
for all $V \in K$. -/
@[nolint defsWithUnderscore]
def IsVariationalSol {n : ℕ} (poly : Polygon PlanarVec n)
    (k κ C : ℝ) (F : DispSpace n) (K : Set (DispSpace n)) (U : DispSpace n) : Prop :=
  U ∈ K ∧ ∀ V ∈ K,
    inner ℝ F (V - U) ≤ inner ℝ (applyStiffness poly k κ C U) (V - U)

/-- Definitional unfolding of `IsVariationalSol`. -/
theorem isVariationalSol_def {n : ℕ} (poly : Polygon PlanarVec n)
    (k κ C : ℝ) (F : DispSpace n) (K : Set (DispSpace n)) (U : DispSpace n) :
    IsVariationalSol poly k κ C F K U ↔
      U ∈ K ∧ ∀ V ∈ K,
        inner ℝ F (V - U) ≤ inner ℝ (applyStiffness poly k κ C U) (V - U) :=
  Iff.rfl

@[simp, grind =]
theorem isVariationalSol_iff {n : ℕ} (poly : Polygon PlanarVec n)
    (k κ C : ℝ) (F : DispSpace n) (K : Set (DispSpace n)) (U : DispSpace n) :
    IsVariationalSol poly k κ C F K U ↔
      U ∈ K ∧ ∀ V ∈ K,
        F.ofLp ⬝ᵥ (V - U).ofLp ≤
          (totalEnergyMatrix poly k κ C *ᵥ U.ofLp) ⬝ᵥ (V - U).ofLp := by
  simp only [isVariationalSol_def, inner_applyStiffness]
  have hinner : ∀ W : DispSpace n, inner ℝ F W = F.ofLp ⬝ᵥ W.ofLp := fun W ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  simp_rw [hinner]

/-- Exact second-order Taylor expansion of the total potential energy:
$\mathcal{E}(V) - \mathcal{E}(U) = (A U - F) \cdot (V - U) + \frac{1}{2} (V - U)^T A (V - U)$. -/
theorem totalPotential_sub_eq {n : ℕ} (hn : 2 ≤ n) (poly : Polygon PlanarVec n)
    (k κ C : ℝ) (F U V : DispSpace n) :
    totalPotential poly k κ C F V - totalPotential poly k κ C F U =
      (inner ℝ (applyStiffness poly k κ C U) (V - U) - inner ℝ F (V - U)) +
        totalEnergy poly k κ C (V - U) := by
  set A := totalEnergyMatrix poly k κ C
  have hsymm : A.IsSymm := isSymm_totalEnergyMatrix hn poly k κ C
  have hsymm_dot : ∀ u v : DispIndex n → ℝ, u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := fun u v ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsymm.eq, dotProduct_comm]
  have hV : V.ofLp = U.ofLp + (V - U).ofLp := by
    rw [WithLp.ofLp_sub, add_sub_cancel]
  rw [totalPotential_eq_sub_dotProduct, totalPotential_eq_sub_dotProduct, inner_applyStiffness,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm (V - U).ofLp F.ofLp]
  simp only [totalEnergy_def]
  have hquad : V.ofLp ⬝ᵥ (A *ᵥ V.ofLp) - U.ofLp ⬝ᵥ (A *ᵥ U.ofLp) =
      2 * ((A *ᵥ U.ofLp) ⬝ᵥ (V - U).ofLp) + (V - U).ofLp ⬝ᵥ (A *ᵥ (V - U).ofLp) := by
    conv_lhs => rw [hV]
    simp only [mulVec_add, add_dotProduct, dotProduct_add]
    rw [hsymm_dot U.ofLp (V - U).ofLp, dotProduct_comm (V - U).ofLp (A *ᵥ U.ofLp)]
    ring
  have hlin : F.ofLp ⬝ᵥ V.ofLp - F.ofLp ⬝ᵥ U.ofLp = F.ofLp ⬝ᵥ (V - U).ofLp := by
    rw [WithLp.ofLp_sub, dotProduct_sub]
  linarith

/-- Equivalence between global minimization of $V \mapsto J(V) - F^T V$ over a convex set $K$ and
the variational inequality $((k \Sigma^T \Sigma + \kappa C^2 \Theta^T \Theta) U) \cdot (V - U)
\ge F \cdot (V - U)$ for all $V \in K$ (Section 4 of `arXiv:2112.15340v4`). -/
theorem isEnergyMinimizer_iff_isVariationalSol {n : ℕ} (hn : 2 ≤ n) (poly : Polygon PlanarVec n)
    {k κ : ℝ} (hk : 0 < k) (hκ : 0 ≤ κ) (C : ℝ) (F : DispSpace n)
    {K : Set (DispSpace n)} (hK : Convex ℝ K) (U : DispSpace n) :
    IsEnergyMinimizer poly k κ C F K U ↔
      IsVariationalSol poly k κ C F K U := by
  have hA : (totalEnergyMatrix poly k κ C).PosDef :=
    posDef_totalEnergyMatrix hn poly hk hκ C
  refine ⟨fun ⟨hUK, hmin⟩ ↦ (isVariationalSol_def poly k κ C F K U).mpr ⟨hUK, fun V hVK ↦ ?_⟩,
    fun hvi ↦ ⟨hvi.1, fun V hVK ↦ ?_⟩⟩
  · by_contra hlt
    push Not at hlt
    set d := inner ℝ F (V - U) - inner ℝ (applyStiffness poly k κ C U) (V - U)
    have hd : 0 < d := sub_pos.mpr hlt
    set q := totalEnergy poly k κ C (V - U)
    have hq_nonneg : 0 ≤ q := by
      rw [show q = (1 / 2) * ((V - U).ofLp ⬝ᵥ (totalEnergyMatrix poly k κ C *ᵥ (V - U).ofLp)) from
        rfl]
      exact mul_nonneg (by norm_num) (hA.posSemidef.dotProduct_mulVec_nonneg (V - U).ofLp)
    set t := min (1 / 2) (d / (q + 1))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hd (by linarith))
    have ht_le : t ≤ 1 / 2 := min_le_left _ _
    have ht_bound : t * (q + 1) ≤ d := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
    have hmem : (1 - t) • U + t • V ∈ K :=
      hK hUK hVK (by linarith) ht_pos.le (sub_add_cancel 1 t)
    have hsub_eq : (1 - t) • U + t • V - U = t • (V - U) := by
      ext p; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    have hle := hmin ((1 - t) • U + t • V) hmem
    have hdiff := totalPotential_sub_eq hn poly k κ C F U ((1 - t) • U + t • V)
    rw [hsub_eq] at hdiff
    have hscale_q : totalEnergy poly k κ C (t • (V - U)) = t ^ 2 * q := by
      simp only [q, totalEnergy_def, WithLp.ofLp_smul, mulVec_smul, dotProduct_smul,
        smul_dotProduct, smul_eq_mul]
      ring
    have hscale_lin :
        inner ℝ (applyStiffness poly k κ C U) (t • (V - U)) - inner ℝ F (t • (V - U)) =
          -(t * d) := by
      rw [real_inner_smul_right, real_inner_smul_right]
      dsimp [d]
      ring
    rw [hscale_q, hscale_lin] at hdiff
    nlinarith
  · have hdiff := totalPotential_sub_eq hn poly k κ C F U V
    have hq_nonneg : 0 ≤ totalEnergy poly k κ C (V - U) := by
      rw [totalEnergy_def]
      exact mul_nonneg (by norm_num) (hA.posSemidef.dotProduct_mulVec_nonneg (V - U).ofLp)
    have hvi_step := ((isVariationalSol_def poly k κ C F K U).mp hvi).2 V hVK
    linarith

/-! ### Existence and uniqueness via Lions–Stampacchia strong monotonicity -/

private lemma exists_pos_coercivity_of_posDef {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∃ α : ℝ, 0 < α ∧ ∀ x : EuclideanSpace ℝ ι,
      α * ‖x‖ ^ 2 ≤ inner ℝ (WithLp.toLp 2 (A *ᵥ WithLp.ofLp x)) x := by
  classical
  by_cases hne : Nonempty ι
  · let μ : ι → ℝ := hA.isHermitian.eigenvalues
    let α : ℝ := Finset.univ.inf' Finset.univ_nonempty μ
    have hα_pos : 0 < α := by
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty μ
      rw [show α = μ i₀ from hi₀]
      exact hA.eigenvalues_pos i₀
    refine ⟨α, hα_pos, fun x ↦ ?_⟩
    have hα_le : ∀ i : ι, α ≤ μ i := fun i ↦ Finset.inf'_le μ (Finset.mem_univ i)
    let b := hA.isHermitian.eigenvectorBasis
    have hdecomp : inner ℝ (WithLp.toLp 2 (A *ᵥ WithLp.ofLp x)) x =
        ∑ i : ι, μ i * (b.repr x i) ^ 2 := by
      have hmul : WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) =
          ∑ i : ι, (μ i * b.repr x i) • b i := by
        have hx : x = ∑ i : ι, b.repr x i • b i := (b.sum_repr x).symm
        conv_lhs => rw [hx]
        have hlin : ∀ (v : EuclideanSpace ℝ ι),
            WithLp.toLp 2 (A *ᵥ WithLp.ofLp v) = Matrix.toEuclideanLin A v := fun _ ↦ rfl
        rw [hlin, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul]
        have heig : Matrix.toEuclideanLin A (b i) = μ i • b i := by
          ext p
          exact congrFun (hA.isHermitian.mulVec_eigenvectorBasis i) p
        rw [heig, smul_smul]
        ring_nf
      rw [hmul, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left]
      have hrepr : inner ℝ (b i) x = b.repr x i := by
        simpa [b] using (OrthonormalBasis.repr_apply_apply b x i).symm
      rw [hrepr, sq]
      ring
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : ι, (b.repr x i) ^ 2 := by
      rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ by simp
    rw [hdecomp, hnorm_sq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hα_le i) (sq_nonneg _)
  · refine ⟨1, one_pos, fun x ↦ ?_⟩
    have : IsEmpty ι := not_nonempty_iff.mp hne
    have hx0 : x = 0 := Subsingleton.elim x 0
    simp [hx0]

private lemma exists_lipschitz_of_matrix {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : EuclideanSpace ℝ ι,
      ‖WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) - WithLp.toLp 2 (A *ᵥ WithLp.ofLp y)‖ ≤
        L * ‖x - y‖ := by
  classical
  let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  refine ⟨‖T‖, norm_nonneg T, fun x y ↦ ?_⟩
  have hsub : WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) - WithLp.toLp 2 (A *ᵥ WithLp.ofLp y) =
      T (x - y) := by
    change Matrix.toEuclideanLin A x - Matrix.toEuclideanLin A y = Matrix.toEuclideanLin A (x - y)
    rw [map_sub]
  rw [hsub]
  exact T.le_opNorm (x - y)

/-- General existence and uniqueness of the variational inequality solution for the discrete
elastic contact energy over any nonempty, closed, convex subset $K \subseteq \mathbb{R}^{2n-2}$. -/
theorem existsUnique_isVariationalSol {n : ℕ} (hn : 2 ≤ n) (poly : Polygon PlanarVec n)
    {k κ : ℝ} (hk : 0 < k) (hκ : 0 ≤ κ) (C : ℝ) (F : DispSpace n)
    {K : Set (DispSpace n)} (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K) :
    ∃! U, IsVariationalSol poly k κ C F K U := by
  classical
  set A := totalEnergyMatrix poly k κ C
  have hA : A.PosDef := posDef_totalEnergyMatrix hn poly hk hκ C
  let G : DispSpace n → DispSpace n := fun x ↦ applyStiffness poly k κ C x - F
  have hK_comp : IsComplete K := hclosed.isComplete
  obtain ⟨α, hα, hcoer⟩ := exists_pos_coercivity_of_posDef hA
  obtain ⟨L₀, _, hlip₀⟩ := exists_lipschitz_of_matrix A
  set L := max α L₀
  have hL : α ≤ L := le_max_left α L₀
  have hstrong : GameTheory.IsStronglyMonotoneOperatorOn K α G := by
    intro x _ y _
    have hdiff : G x - G y = WithLp.toLp 2 (A *ᵥ WithLp.ofLp (x - y)) := by
      ext p
      simp only [G, applyStiffness_def, PiLp.sub_apply, WithLp.ofLp_sub, Matrix.mulVec_sub,
        Pi.sub_apply]
      ring
    rw [hdiff]
    exact hcoer (x - y)
  have hlip : ∀ x ∈ K, ∀ y ∈ K, ‖G x - G y‖ ≤ L * ‖x - y‖ := by
    intro x _ y _
    have hdiff : G x - G y =
        WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) - WithLp.toLp 2 (A *ᵥ WithLp.ofLp y) := by
      ext p
      simp only [G, applyStiffness_def, PiLp.sub_apply]
      ring
    rw [hdiff]
    exact (hlip₀ x y).trans (mul_le_mul_of_nonneg_right (le_max_right α L₀) (norm_nonneg _))
  obtain ⟨x_star, hx_vi, hx_uniq⟩ :=
    GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
      hne hK_comp hconv hα hL hstrong hlip
  have hvi_equiv : ∀ x : DispSpace n,
      GameTheory.IsVariationalInequalitySol K G x ↔
        IsVariationalSol poly k κ C F K x := by
    intro x
    rw [GameTheory.isVariationalInequalitySol_iff, isVariationalSol_def]
    refine ⟨fun ⟨hxK, hvi⟩ ↦ ⟨hxK, fun V hVK ↦ ?_⟩, fun ⟨hxK, hvi⟩ ↦ ⟨hxK, fun V hVK ↦ ?_⟩⟩
    · have h := hvi V hVK
      dsimp [G] at h
      rw [inner_sub_left] at h
      linarith
    · have h := hvi V hVK
      dsimp [G]
      rw [inner_sub_left]
      linarith
  exact ⟨x_star, (hvi_equiv x_star).mp hx_vi, fun U hU ↦ hx_uniq U ((hvi_equiv U).mpr hU)⟩

/-- General existence and uniqueness of the global minimizer of $V \mapsto J(V) - F^T V$ over any
nonempty, closed, convex subset $K \subseteq \mathbb{R}^{2n-2}$. -/
theorem existsUnique_isEnergyMinimizer {n : ℕ} (hn : 2 ≤ n) (poly : Polygon PlanarVec n)
    {k κ : ℝ} (hk : 0 < k) (hκ : 0 ≤ κ) (C : ℝ) (F : DispSpace n)
    {K : Set (DispSpace n)} (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K) :
    ∃! U, IsEnergyMinimizer poly k κ C F K U := by
  obtain ⟨U, hU, huniq⟩ := existsUnique_isVariationalSol hn poly hk hκ C F hne hclosed hconv
  exact ⟨U, (isEnergyMinimizer_iff_isVariationalSol hn poly hk hκ C F hconv U).mpr hU,
    fun V hV ↦ huniq V ((isEnergyMinimizer_iff_isVariationalSol hn poly hk hκ C F hconv V).mp hV)⟩

/-- **Main Well-Posedness Theorem (Energy Minimization Form, Section 4 of `arXiv:2112.15340v4`)**:
For any regular $n$-gon ($n \ge 3$, $\ell > 0$), elastic constants $k > 0$, $\kappa > 0$, and
applied body force $F \in \mathbb{R}^{2n-2}$, the quadratic minimization problem
$\inf_{V \in \mathcal{U}} (J(V) - F^T V)$ over the non-penetration set $\mathcal{U}$ admits a
unique global minimizer. -/
theorem existsUnique_isEnergyMinimizer_admissibleSet {n : ℕ} (hn : 3 ≤ n) {ℓ k κ : ℝ}
    (hℓ : 0 < ℓ) (hk : 0 < k) (hκ : 0 < κ) (F : DispSpace n) :
    ∃! U, IsEnergyMinimizer (regularPolygon n ℓ) k κ (bendingConst n ℓ) F
      (admissibleSet (regularPolygon n ℓ)) U :=
  existsUnique_isEnergyMinimizer (by omega) (regularPolygon n ℓ) hk hκ.le (bendingConst n ℓ) F
    (nonempty_admissibleSet hn hℓ)
    (isClosed_admissibleSet (regularPolygon n ℓ))
    (convex_admissibleSet (regularPolygon n ℓ))

/-- **Main Well-Posedness Theorem (Variational Inequality Form, Section 4 of
`arXiv:2112.15340v4`)**: For any regular $n$-gon ($n \ge 3$, $\ell > 0$), elastic constants
$k > 0$, $\kappa > 0$, and applied body force $F \in \mathbb{R}^{2n-2}$, there exists a unique
$U \in \mathcal{U}$ satisfying
$\big((k \Sigma^T \Sigma + \kappa C^2 \Theta^T \Theta) U\big) \cdot (V - U) \ge F \cdot (V - U)$
for all $V \in \mathcal{U}$, and $U$ is the unique global minimizer of $V \mapsto J(V) - F^T V$
over $\mathcal{U}$. -/
theorem existsUnique_isVariationalSol_admissibleSet {n : ℕ} (hn : 3 ≤ n) {ℓ k κ : ℝ}
    (hℓ : 0 < ℓ) (hk : 0 < k) (hκ : 0 < κ) (F : DispSpace n) :
    ∃! U, IsVariationalSol (regularPolygon n ℓ) k κ (bendingConst n ℓ) F
      (admissibleSet (regularPolygon n ℓ)) U :=
  existsUnique_isVariationalSol (by omega) (regularPolygon n ℓ) hk hκ.le (bendingConst n ℓ) F
    (nonempty_admissibleSet hn hℓ)
    (isClosed_admissibleSet (regularPolygon n ℓ))
    (convex_admissibleSet (regularPolygon n ℓ))

/-! ### Irreversible-adhesion relaxation problem (Section 6) -/

/-- The admissible displacement set $\mathcal{U}_{\mathrm{adh}}(I)$ for the irreversible-adhesion
relaxation problem of Section 6: free vertices $j \in I$ that engaged contact
with the substrate remain pinned on $\{y = 0\}$ while being free to slide horizontally, whereas
non-adhered vertices $j \notin I$ remain constrained to the upper half-plane $\{y \ge 0\}$. -/
@[expose, nolint defsWithUnderscore]
def adhesionAdmissibleSet {n : ℕ} (poly : Polygon PlanarVec n)
    (contactSet : Set (Fin (n - 1))) : Set (DispSpace n) :=
  {V | (∀ j ∈ contactSet, inner ℝ (poly (freeVertexIdx j) + toNodalDisp V j) e2 = 0) ∧
    (∀ j : Fin (n - 1), 0 ≤ inner ℝ (poly (freeVertexIdx j) + toNodalDisp V j) e2)}

/-- Definitional unfolding of `adhesionAdmissibleSet`. -/
theorem adhesionAdmissibleSet_def {n : ℕ} (poly : Polygon PlanarVec n)
    (contactSet : Set (Fin (n - 1))) :
    adhesionAdmissibleSet poly contactSet =
      {V | (∀ j ∈ contactSet, inner ℝ (poly (freeVertexIdx j) + toNodalDisp V j) e2 = 0) ∧
        (∀ j : Fin (n - 1), 0 ≤ inner ℝ (poly (freeVertexIdx j) + toNodalDisp V j) e2)} :=
  rfl

@[simp, grind =]
theorem mem_adhesionAdmissibleSet_iff {n : ℕ} (poly : Polygon PlanarVec n)
    (contactSet : Set (Fin (n - 1))) {V : DispSpace n} :
    V ∈ adhesionAdmissibleSet poly contactSet ↔
      (∀ j ∈ contactSet, poly (freeVertexIdx j) 1 + V.ofLp (j, 1) = 0) ∧
        (∀ j : Fin (n - 1), 0 ≤ poly (freeVertexIdx j) 1 + V.ofLp (j, 1)) := by
  simp [adhesionAdmissibleSet_def]

/-- The adhesion admissible set $\mathcal{U}_{\mathrm{adh}}(I)$ is nonempty for every contact
subset $I \subseteq \mathrm{Fin}\,(n - 1)$ (witnessed by projecting all vertices vertically onto
$\{y = 0\}$). -/
theorem nonempty_adhesionAdmissibleSet {n : ℕ} (poly : Polygon PlanarVec n)
    (contactSet : Set (Fin (n - 1))) :
    (adhesionAdmissibleSet poly contactSet).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun p ↦ if p.2 = 1 then -(poly (freeVertexIdx p.1) 1) else 0), ?_⟩
  rw [mem_adhesionAdmissibleSet_iff]
  constructor
  · intro j _; simp
  · intro j; simp

/-- The adhesion admissible set $\mathcal{U}_{\mathrm{adh}}(I)$ is closed. -/
theorem isClosed_adhesionAdmissibleSet {n : ℕ} (poly : Polygon PlanarVec n)
    (contactSet : Set (Fin (n - 1))) :
    IsClosed (adhesionAdmissibleSet poly contactSet) := by
  have heq : adhesionAdmissibleSet poly contactSet =
      (⋂ j ∈ contactSet, {V : DispSpace n | poly (freeVertexIdx j) 1 + V.ofLp (j, 1) = 0}) ∩
        admissibleSet poly := by
    ext V; simp
  rw [heq]
  refine IsClosed.inter ?_ (isClosed_admissibleSet poly)
  exact isClosed_biInter fun j _ ↦
    isClosed_eq
      (continuous_const.add
        ((continuous_apply (j, 1)).comp (PiLp.continuous_ofLp 2 fun _ : DispIndex n ↦ ℝ)))
      continuous_const

/-- The adhesion admissible set $\mathcal{U}_{\mathrm{adh}}(I)$ is convex. -/
theorem convex_adhesionAdmissibleSet {n : ℕ} (poly : Polygon PlanarVec n)
    (contactSet : Set (Fin (n - 1))) :
    Convex ℝ (adhesionAdmissibleSet poly contactSet) := by
  intro U hU V hV a b ha hb hab
  rw [mem_adhesionAdmissibleSet_iff] at hU hV ⊢
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · have h1 := hU.1 j hj
    have h2 := hV.1 j hj
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc poly (freeVertexIdx j) 1 + (a * U.ofLp (j, 1) + b * V.ofLp (j, 1))
        = (a + b) * poly (freeVertexIdx j) 1 + (a * U.ofLp (j, 1) + b * V.ofLp (j, 1)) := by
          rw [hab, one_mul]
      _ = a * (poly (freeVertexIdx j) 1 + U.ofLp (j, 1)) +
            b * (poly (freeVertexIdx j) 1 + V.ofLp (j, 1)) := by ring
      _ = 0 := by rw [h1, h2]; ring
  · have hconv := convex_admissibleSet poly
    have hU' : U ∈ admissibleSet poly := (mem_admissibleSet_iff poly).mpr hU.2
    have hV' : V ∈ admissibleSet poly := (mem_admissibleSet_iff poly).mpr hV.2
    exact (mem_admissibleSet_iff poly).mp (hconv hU' hV' ha hb hab)

/-- **Well-Posedness of Irreversible-Adhesion Relaxation (Section 6 of `arXiv:2112.15340v4`)**:
After the external body force is removed ($F = 0$), minimizing the total elastic energy $J(V)$
over the adhesion-constrained sliding set $\mathcal{U}_{\mathrm{adh}}(I)$ for a regular $n$-gon
($n \ge 3$, $\ell > 0$) admits a unique equilibrium, equivalently characterized as the unique
solution of the corresponding variational inequality. -/
theorem existsUnique_adhesion_equilibrium {n : ℕ} (hn : 3 ≤ n) {ℓ k κ : ℝ}
    (hℓ : 0 < ℓ) (hk : 0 < k) (hκ : 0 < κ) (contactSet : Set (Fin (n - 1))) :
    ∃! U, IsEnergyMinimizer (regularPolygon n ℓ) k κ (bendingConst n ℓ) 0
        (adhesionAdmissibleSet (regularPolygon n ℓ) contactSet) U ∧
      IsVariationalSol (regularPolygon n ℓ) k κ (bendingConst n ℓ) 0
        (adhesionAdmissibleSet (regularPolygon n ℓ) contactSet) U := by
  have : 0 < bendingConst n ℓ := bendingConst_pos hn hℓ
  have hconv := convex_adhesionAdmissibleSet (regularPolygon n ℓ) contactSet
  obtain ⟨U, hUmin, huniq⟩ :=
    existsUnique_isEnergyMinimizer (by omega) (regularPolygon n ℓ) hk hκ.le (bendingConst n ℓ) 0
      (nonempty_adhesionAdmissibleSet (regularPolygon n ℓ) contactSet)
      (isClosed_adhesionAdmissibleSet (regularPolygon n ℓ) contactSet) hconv
  have hUvi :=
    (isEnergyMinimizer_iff_isVariationalSol (by omega) (regularPolygon n ℓ) hk hκ.le
      (bendingConst n ℓ) 0 hconv U).mp hUmin
  exact ⟨U, ⟨hUmin, hUvi⟩, fun V ⟨hVmin, _⟩ ↦ huniq V hVmin⟩

/-! ### Concrete intended-domain witness: regular decagon under uniform downward pressure -/

/-- Uniform downward normal body force $F = (0, -f, \dots, 0, -f)^T \in \mathbb{R}^{2n-2}$
modelling uniaxial AFM pressure (Section 5 of `arXiv:2112.15340v4`). -/
@[expose, nolint defsWithUnderscore]
def uniformDownwardForce (n : ℕ) (f : ℝ) : DispSpace n :=
  WithLp.toLp 2 (fun p ↦ if p.2 = 1 then -f else 0)

/-- Definitional unfolding of `uniformDownwardForce`. -/
theorem uniformDownwardForce_def (n : ℕ) (f : ℝ) :
    uniformDownwardForce n f = WithLp.toLp 2 (fun p ↦ if p.2 = 1 then -f else 0) := rfl

@[simp, grind =]
theorem uniformDownwardForce_apply (n : ℕ) (f : ℝ) (j : Fin (n - 1)) (c : Fin 2) :
    (uniformDownwardForce n f).ofLp (j, c) = if c = 1 then -f else 0 := rfl

/-- Concrete intended-domain non-vacuity witness matching Figure 2b of Section 5
(`n = 10`, $\ell = 1$, $k = \kappa = 1$, uniform downward load $f = 0.25$): the model admits a
unique equilibrium $U^*$ solving both the minimization problem and the variational inequality,
and $U^* \ne 0$ (the decagon genuinely deforms downward under the load). -/
theorem decagon_equilibrium_existsUnique_and_nontrivial :
    ∃! U : DispSpace 10,
      IsEnergyMinimizer (regularPolygon 10 1) 1 1 (bendingConst 10 1)
          (uniformDownwardForce 10 (1 / 4))
          (admissibleSet (regularPolygon 10 1)) U ∧
        IsVariationalSol (regularPolygon 10 1) 1 1 (bendingConst 10 1)
          (uniformDownwardForce 10 (1 / 4))
          (admissibleSet (regularPolygon 10 1)) U ∧
        U ≠ 0 := by
  have hconv := convex_admissibleSet (regularPolygon 10 1)
  obtain ⟨U, hUmin, huniq⟩ :=
    existsUnique_isEnergyMinimizer_admissibleSet (n := 10) (by omega) one_pos one_pos one_pos
      (uniformDownwardForce 10 (1 / 4))
  have hUvi :=
    (isEnergyMinimizer_iff_isVariationalSol (by omega) (regularPolygon 10 1) one_pos zero_le_one
      (bendingConst 10 1) (uniformDownwardForce 10 (1 / 4)) hconv U).mp hUmin
  have hUne : U ≠ 0 := by
    intro h0
    subst h0
    have hypos : 0 < regularPolygon 10 1 (freeVertexIdx (0 : Fin 9)) 1 :=
      regularPolygon_y_pos_of_ne_zero (by omega) one_pos (by decide)
    set ε := regularPolygon 10 1 (freeVertexIdx (0 : Fin 9)) 1 / 2 with hε_def
    have hε_pos : 0 < ε := by positivity
    let V : DispSpace 10 := WithLp.toLp 2 (fun p ↦ if p = (0, 1) then -ε else 0)
    have hVmem : V ∈ admissibleSet (regularPolygon 10 1) := by
      rw [mem_admissibleSet_iff]
      intro j
      by_cases hj : j = 0
      · subst hj
        simp only [V, ↓reduceIte]
        linarith [hε_def]
      · have hne : (j, (1 : Fin 2)) ≠ ((0 : Fin 9), (1 : Fin 2)) := by
          intro h; exact hj (Prod.mk.inj h).1
        simp only [V, hne, ↓reduceIte, add_zero]
        exact regularPolygon_y_nonneg (by omega) one_pos _
    have hviV := ((isVariationalSol_iff (regularPolygon 10 1) 1 1 (bendingConst 10 1)
      (uniformDownwardForce 10 (1 / 4)) (admissibleSet (regularPolygon 10 1)) 0).mp hUvi).2 V hVmem
    simp only [WithLp.ofLp_zero, Matrix.mulVec_zero, zero_dotProduct, sub_zero] at hviV
    have hFV : (uniformDownwardForce 10 (1 / 4)).ofLp ⬝ᵥ V.ofLp = (1 / 4) * ε := by
      rw [dotProduct, Finset.sum_eq_single ((0 : Fin 9), (1 : Fin 2))]
      · rw [uniformDownwardForce_apply]
        simp only [Fin.isValue, ↓reduceIte, V]
        ring
      · intro p _ hp; simp [V, hp]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hFV] at hviV
    linarith
  exact ⟨U, ⟨hUmin, hUvi, hUne⟩, fun V ⟨hVmin, _, _⟩ ↦ huniq V hVmin⟩

end Papers.arxiv_2112_15340
