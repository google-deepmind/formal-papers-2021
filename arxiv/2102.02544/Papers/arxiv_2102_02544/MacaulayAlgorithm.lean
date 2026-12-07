module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magali Bardet, Rocco Mora, Jean-Pierre
   Tillich, "Decoding Reed-Solomon codes by solving a bilinear system with a Gr\"obner basis
   approach", arXiv:2102.02544 (v3), https://arxiv.org/abs/2102.02544. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02544.MacaulayMatrix

/-!
# Constructive $D$-Gröbner Basis Algorithm and Coefficient-Wise Ideal Membership

This module formalizes Lazard's Macaulay row-echelon Gröbner basis theorem
(`exists_echelonPolys_isGroebnerBasis`), the constructive $D$-Gröbner basis iteration
(`dGroebnerBasis`, `dGroebnerSpan`) corresponding to Algorithm 1 of Bardet, Mora, and Tillich
(`arXiv:2102.02544v3`), its invariance under span-preserving changes of generators, and
coefficient-wise ideal membership and ground-field Euclidean division for univariate polynomials
over multivariate polynomial rings.

## Main declarations

- **Constructive $D$-Gröbner bases**: `Papers.«arxiv-2102.02544».dGroebnerBasisLoop`,
  `Papers.«arxiv-2102.02544».dGroebnerBasisLoop_def`,
  `Papers.«arxiv-2102.02544».dGroebnerBasis`,
  `Papers.«arxiv-2102.02544».dGroebnerBasis_def`,
  `Papers.«arxiv-2102.02544».dGroebnerSpan`,
  `Papers.«arxiv-2102.02544».dGroebnerSpan_def`,
  `Papers.«arxiv-2102.02544».ne_zero_of_mem_dGroebnerBasis`,
  `Papers.«arxiv-2102.02544».totalDegree_le_of_mem_dGroebnerBasis`,
  `Papers.«arxiv-2102.02544».pairwise_dGroebnerBasis`,
  `Papers.«arxiv-2102.02544».mem_dGroebnerSpan_of_mem`,
  `Papers.«arxiv-2102.02544».totalDegree_le_of_mem_dGroebnerSpan`,
  `Papers.«arxiv-2102.02544».mul_mem_dGroebnerSpan`,
  `Papers.«arxiv-2102.02544».dGroebnerSpan_eq_of_span_eq`,
  `Papers.«arxiv-2102.02544».dGroebnerSpan_mono_degree`,
  `Papers.«arxiv-2102.02544».exists_echelonPolys_isGroebnerBasis`,
  `Papers.«arxiv-2102.02544».exists_dGroebnerBasis_isGroebnerBasis`.
- **Coefficient-wise ideal membership and ground-field division**:
  `Papers.«arxiv-2102.02544».coeffInIdeal`, `Papers.«arxiv-2102.02544».coeffInIdeal_def`,
  `Papers.«arxiv-2102.02544».coeffTotalDegreeLE`,
  `Papers.«arxiv-2102.02544».coeffTotalDegreeLE_def`,
  `Papers.«arxiv-2102.02544».coeff_modByMonic_map_mem_span`,
  `Papers.«arxiv-2102.02544».coeff_divByMonic_map_mem_span`,
  `Papers.«arxiv-2102.02544».coeffInIdeal.modByMonic_map_C`,
  `Papers.«arxiv-2102.02544».coeffInIdeal.divByMonic_map_C`,
  `Papers.«arxiv-2102.02544».coeffTotalDegreeLE.modByMonic_map_C`,
  `Papers.«arxiv-2102.02544».coeffTotalDegreeLE.divByMonic_map_C`,
  `Papers.«arxiv-2102.02544».coeffTotalDegreeLE.mul`,
  `Papers.«arxiv-2102.02544».coeffInIdeal.mul_of_coeffTotalDegreeLE`,
  `Papers.«arxiv-2102.02544».coeffInIdeal.mul_of_coeffTotalDegreeLE_left`.

## Source correspondence

- `main.tex` (`arXiv:2102.02544v3`):
  - Section 2, Macaulay row-echelon Gröbner basis and Algorithm 1 (`\label{algo:simpleGrobner}`,
    $D$-Gröbner basis and $\mathcal{I}_D = \langle \mathcal{S} \rangle_{\mathbb{F}_q}$):
    `Papers.«arxiv-2102.02544».exists_echelonPolys_isGroebnerBasis`,
    `Papers.«arxiv-2102.02544».dGroebnerBasis`, `Papers.«arxiv-2102.02544».dGroebnerSpan`,
    `Papers.«arxiv-2102.02544».mem_dGroebnerSpan_of_mem`,
    `Papers.«arxiv-2102.02544».totalDegree_le_of_mem_dGroebnerSpan`,
    `Papers.«arxiv-2102.02544».mul_mem_dGroebnerSpan`,
    `Papers.«arxiv-2102.02544».dGroebnerSpan_eq_of_span_eq`,
    `Papers.«arxiv-2102.02544».exists_dGroebnerBasis_isGroebnerBasis`.
  - Section 3.2 (coefficient-wise membership $P \in_{\mathrm{coef}} \mathcal{I}_v$ and
    ground-field polynomial division): `Papers.«arxiv-2102.02544».coeffInIdeal`,
    `Papers.«arxiv-2102.02544».coeffTotalDegreeLE`,
    `Papers.«arxiv-2102.02544».coeff_modByMonic_map_mem_span`,
    `Papers.«arxiv-2102.02544».coeff_divByMonic_map_mem_span`,
    `Papers.«arxiv-2102.02544».coeffInIdeal.modByMonic_map_C`,
    `Papers.«arxiv-2102.02544».coeffInIdeal.divByMonic_map_C`,
    `Papers.«arxiv-2102.02544».coeffTotalDegreeLE.modByMonic_map_C`,
    `Papers.«arxiv-2102.02544».coeffTotalDegreeLE.divByMonic_map_C`,
    `Papers.«arxiv-2102.02544».coeffTotalDegreeLE.mul`,
    `Papers.«arxiv-2102.02544».coeffInIdeal.mul_of_coeffTotalDegreeLE`,
    `Papers.«arxiv-2102.02544».coeffInIdeal.mul_of_coeffTotalDegreeLE_left`.

## Formalization Notes

In Algorithm 1 (`\label{algo:simpleGrobner}`), the repeat-until loop updates
$\mathcal{S} \gets \texttt{Pol}(\texttt{EchelonForm}(%
\mathcal{M}^{\mathrm{acaulay}}_D(\mathcal{S})))$
until $\dim_{\mathbb{F}_q} \mathcal{S}$ stops increasing relative to the previous iterate. If the
input set $\mathcal{S}$ consists of degree-$D$ polynomials whose linear combinations expose a
strictly lower-degree polynomial without increasing the vector-space dimension on the first step
(for instance, $\mathcal{S} = \{X_0^2 + X_1, X_0^2 + X_2\}$ at $D = 2$, which reduces in one
step to $\{X_0^2 + X_2, X_1 - X_2\}$ of the same dimension $2$), terminating after a single pass
omits degree-$\le D$ multiples such as $X_0(X_1 - X_2)$ and violates invariance of
$\mathcal{I}_D$ under span-preserving changes of generators
(`Papers.«arxiv-2102.02544».dGroebnerSpan_eq_of_span_eq`). Starting the dimension-monotone iteration
from `echelonPolys m D S` (`Papers.«arxiv-2102.02544».dGroebnerBasis`) ensures that the output is a
fixed point of `Submodule.span F ∘ echelonPolys m D`, securing both
`Papers.«arxiv-2102.02544».mul_mem_dGroebnerSpan` and
`Papers.«arxiv-2102.02544».dGroebnerSpan_eq_of_span_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2102_02544

open scoped MonomialOrder

/-! ### Part 1: Constructive $D$-Gröbner Basis Algorithm -/

section DGroebnerBasis

/-- Dimension-monotone reduction loop iterating `echelonPolys m D` until the `F`-dimension of
the spanned subspace stabilizes. -/
noncomputable def dGroebnerBasisLoop {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) (S : List (MvPolynomial σ F)) :
    List (MvPolynomial σ F) :=
  let next := echelonPolys m D S
  if Module.finrank F (Submodule.span F {f | f ∈ S}) <
      Module.finrank F (Submodule.span F {f | f ∈ next}) then
    dGroebnerBasisLoop m D next
  else
    S
termination_by (sortedMonomialsDegLE m D).length -
  Module.finrank F (Submodule.span F {f | f ∈ S})
decreasing_by
  rename_i h
  exact Nat.sub_lt_sub_left (h.trans_le (finrank_span_echelonPolys_le m D S)) h

/-- Equation lemma for one step of `dGroebnerBasisLoop`. -/
theorem dGroebnerBasisLoop_def {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) (S : List (MvPolynomial σ F)) :
    dGroebnerBasisLoop m D S =
      let next := echelonPolys m D S
      if Module.finrank F (Submodule.span F {f | f ∈ S}) <
          Module.finrank F (Submodule.span F {f | f ∈ next}) then
        dGroebnerBasisLoop m D next
      else
        S := by
  conv_lhs => rw [dGroebnerBasisLoop]

/-- Constructive $D$-Gröbner basis of `S` with respect to monomial order `m`, iterating
`echelonPolys m D` from `echelonPolys m D S` until the `F`-dimension of the spanned subspace
stops strictly increasing. -/
noncomputable def dGroebnerBasis {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) (S : List (MvPolynomial σ F)) :
    List (MvPolynomial σ F) :=
  dGroebnerBasisLoop m D (echelonPolys m D S)

/-- Defining formula for `dGroebnerBasis`. -/
theorem dGroebnerBasis_def {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) (S : List (MvPolynomial σ F)) :
    dGroebnerBasis m D S = dGroebnerBasisLoop m D (echelonPolys m D S) :=
  rfl

/-- The `F`-subspace $\mathcal{I}_D = \langle \mathcal{S} \rangle_{\mathbb{F}_q}$ spanned by the
output of `dGroebnerBasis m D S`. -/
noncomputable def dGroebnerSpan {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) (S : List (MvPolynomial σ F)) :
    Submodule F (MvPolynomial σ F) :=
  Submodule.span F {g | g ∈ dGroebnerBasis m D S}

theorem dGroebnerSpan_def {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) (S : List (MvPolynomial σ F)) :
    dGroebnerSpan m D S = Submodule.span F {g | g ∈ dGroebnerBasis m D S} :=
  rfl

private theorem span_le_dGroebnerBasisLoop {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) (S : List (MvPolynomial σ F))
    (hdeg : ∀ f ∈ S, f.totalDegree ≤ D) :
    Submodule.span F {f | f ∈ S} ≤ Submodule.span F {g | g ∈ dGroebnerBasisLoop m D S} := by
  induction S using dGroebnerBasisLoop.induct m D with
  | case1 S next hlt ih =>
    rw [dGroebnerBasisLoop, ite_eq_left hlt]
    exact (span_le_span_echelonPolys m D hdeg).trans
      (ih (fun g hg ↦ totalDegree_le_of_mem_echelonPolys m D S hg))
  | case2 S next hnot =>
    rw [dGroebnerBasisLoop, ite_eq_right hnot]

private theorem mem_dGroebnerBasisLoop_props {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) (S : List (MvPolynomial σ F))
    (hne0 : ∀ f ∈ S, f ≠ 0) (hdeg : ∀ f ∈ S, f.totalDegree ≤ D)
    (hpair : S.Pairwise fun g₁ g₂ ↦ m.degree g₂ ≺[m] m.degree g₁) :
    (∀ g ∈ dGroebnerBasisLoop m D S, g ≠ 0) ∧
      (∀ g ∈ dGroebnerBasisLoop m D S, g.totalDegree ≤ D) ∧
      ((dGroebnerBasisLoop m D S).Pairwise fun g₁ g₂ ↦ m.degree g₂ ≺[m] m.degree g₁) ∧
      Submodule.span F {g | g ∈ echelonPolys m D (dGroebnerBasisLoop m D S)} =
        Submodule.span F {g | g ∈ dGroebnerBasisLoop m D S} := by
  induction S using dGroebnerBasisLoop.induct m D with
  | case1 S next hlt ih =>
    rw [dGroebnerBasisLoop, ite_eq_left hlt]
    exact ih (fun g hg ↦ ne_zero_of_mem_echelonPolys m D S hg)
      (fun g hg ↦ totalDegree_le_of_mem_echelonPolys m D S hg)
      (pairwise_echelonPolys m D S)
  | case2 S next hnot =>
    rw [dGroebnerBasisLoop, ite_eq_right hnot]
    refine ⟨hne0, hdeg, hpair, ?_⟩
    have hfin : Module.Finite F (Submodule.span F {g | g ∈ next}) :=
      Module.Finite.span_of_finite F (List.finite_toSet next)
    exact (@Submodule.eq_of_le_of_finrank_le _ _ _ _ _ _ _ hfin
      (span_le_span_echelonPolys m D hdeg) (not_lt.mp hnot)).symm

private theorem span_dGroebnerBasisLoop_le {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) (S : List (MvPolynomial σ F))
    {W : Submodule F (MvPolynomial σ F)} (hSW : Submodule.span F {f | f ∈ S} ≤ W)
    (hmul : ∀ f ∈ W, ∀ t : σ →₀ ℕ,
      f ≠ 0 → t.degree + f.totalDegree ≤ D → MvPolynomial.monomial t 1 * f ∈ W) :
    Submodule.span F {g | g ∈ dGroebnerBasisLoop m D S} ≤ W := by
  induction S using dGroebnerBasisLoop.induct m D with
  | case1 S next hlt ih =>
    rw [dGroebnerBasisLoop, ite_eq_left hlt]
    refine ih ?_
    rw [span_echelonPolys_eq]
    refine Submodule.span_le.mpr ?_
    rintro p ⟨f, hfS, t, hf0, hdeg, rfl⟩
    exact hmul f (hSW (Submodule.subset_span hfS)) t hf0 hdeg
  | case2 S next hnot =>
    rw [dGroebnerBasisLoop, ite_eq_right hnot]
    exact hSW

/-- Every polynomial in `dGroebnerBasis m D S` is nonzero. -/
theorem ne_zero_of_mem_dGroebnerBasis {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) (S : List (MvPolynomial σ F))
    {g : MvPolynomial σ F} (hg : g ∈ dGroebnerBasis m D S) : g ≠ 0 :=
  (mem_dGroebnerBasisLoop_props m D (echelonPolys m D S)
    (fun _ h ↦ ne_zero_of_mem_echelonPolys m D S h)
    (fun _ h ↦ totalDegree_le_of_mem_echelonPolys m D S h)
    (pairwise_echelonPolys m D S)).1 g hg

/-- Every polynomial in `dGroebnerBasis m D S` has total degree at most `D`. -/
theorem totalDegree_le_of_mem_dGroebnerBasis {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) (S : List (MvPolynomial σ F))
    {g : MvPolynomial σ F} (hg : g ∈ dGroebnerBasis m D S) : g.totalDegree ≤ D :=
  (mem_dGroebnerBasisLoop_props m D (echelonPolys m D S)
    (fun _ h ↦ ne_zero_of_mem_echelonPolys m D S h)
    (fun _ h ↦ totalDegree_le_of_mem_echelonPolys m D S h)
    (pairwise_echelonPolys m D S)).2.1 g hg

/-- The `m`-leading monomials of `dGroebnerBasis m D S` strictly decrease along the list (and hence
are pairwise distinct). -/
theorem pairwise_dGroebnerBasis {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) (S : List (MvPolynomial σ F)) :
    (dGroebnerBasis m D S).Pairwise fun g₁ g₂ ↦ m.degree g₂ ≺[m] m.degree g₁ :=
  (mem_dGroebnerBasisLoop_props m D (echelonPolys m D S)
    (fun _ h ↦ ne_zero_of_mem_echelonPolys m D S h)
    (fun _ h ↦ totalDegree_le_of_mem_echelonPolys m D S h)
    (pairwise_echelonPolys m D S)).2.2.1

/-- Every element `f ∈ S` of total degree at most `D` belongs to `dGroebnerSpan m D S`. -/
theorem mem_dGroebnerSpan_of_mem {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) {S : List (MvPolynomial σ F)} {f : MvPolynomial σ F}
    (hf : f ∈ S) (hdeg : f.totalDegree ≤ D) : f ∈ dGroebnerSpan m D S := by
  by_cases hf0 : f = 0
  · rw [hf0]
    exact zero_mem _
  · have h1 : f ∈ Submodule.span F {g | g ∈ echelonPolys m D S} := by
      rw [span_echelonPolys_eq]
      exact Submodule.subset_span ⟨f, hf, 0, hf0, by simpa using hdeg, by simp⟩
    exact span_le_dGroebnerBasisLoop m D (echelonPolys m D S)
      (fun _ h ↦ totalDegree_le_of_mem_echelonPolys m D S h) h1

/-- Every polynomial in `dGroebnerSpan m D S` has total degree at most `D`. -/
theorem totalDegree_le_of_mem_dGroebnerSpan {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) (S : List (MvPolynomial σ F))
    {g : MvPolynomial σ F} (hg : g ∈ dGroebnerSpan m D S) : g.totalDegree ≤ D := by
  rw [← MvPolynomial.mem_restrictTotalDegree σ D]
  refine (Submodule.span_le.mpr fun q hq ↦ ?_) hg
  exact (MvPolynomial.mem_restrictTotalDegree σ D q).mpr
    (totalDegree_le_of_mem_dGroebnerBasis m D S hq)

private theorem monomial_mul_mem_dGroebnerSpan {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    {m : MonomialOrder σ} (hm : IsGradedMonomialOrder m) (D : ℕ) (S : List (MvPolynomial σ F))
    {f : MvPolynomial σ F} (hf : f ∈ dGroebnerSpan m D S) (t : σ →₀ ℕ)
    (hdeg : f = 0 ∨ t.degree + f.totalDegree ≤ D) :
    MvPolynomial.monomial t (1 : F) * f ∈ dGroebnerSpan m D S := by
  classical
  rcases hdeg with rfl | hdeg
  · simp
  · by_cases hf0 : f = 0
    · simp [hf0]
    have hprops := mem_dGroebnerBasisLoop_props m D (echelonPolys m D S)
      (fun _ h ↦ ne_zero_of_mem_echelonPolys m D S h)
      (fun _ h ↦ totalDegree_le_of_mem_echelonPolys m D S h)
      (pairwise_echelonPolys m D S)
    have hf_span : f ∈ Submodule.span F
        ((dGroebnerBasis m D S).toFinset : Set (MvPolynomial σ F)) := by
      simpa [dGroebnerSpan] using hf
    obtain ⟨c, _, rfl⟩ := Submodule.mem_span_finset.mp hf_span
    have hdist : Set.Pairwise ((dGroebnerBasis m D S).toFinset : Set (MvPolynomial σ F))
        fun q₁ q₂ ↦ m.degree q₁ ≠ m.degree q₂ := by
      have hp : (dGroebnerBasisLoop m D (echelonPolys m D S)).Pairwise
          fun q₁ q₂ ↦ m.degree q₁ ≠ m.degree q₂ :=
        hprops.2.2.1.imp fun {a b} hlt heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt
      have : Std.Symm (fun q₁ q₂ : MvPolynomial σ F ↦ m.degree q₁ ≠ m.degree q₂) :=
        ⟨fun _ _ h ↦ h.symm⟩
      intro q₁ hq₁ q₂ hq₂ hne
      exact hp.forall (List.mem_toFinset.mp hq₁) (List.mem_toFinset.mp hq₂) hne
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun q hq ↦ ?_
    by_cases hcq : c q = 0
    · simp [hcq]
    · have hq_deg : q.totalDegree ≤
          (∑ q' ∈ (dGroebnerBasis m D S).toFinset, c q' • q').totalDegree :=
        totalDegree_le_of_mem_span_distinct_leading hm (dGroebnerBasis m D S).toFinset c id
          (fun q' hq' ↦ hprops.1 q' (List.mem_toFinset.mp hq')) hdist hq hcq
      have hmul_in : MvPolynomial.monomial t (1 : F) * q ∈ dGroebnerSpan m D S := by
        change MvPolynomial.monomial t (1 : F) * q ∈
          Submodule.span F {p | p ∈ dGroebnerBasisLoop m D (echelonPolys m D S)}
        rw [← hprops.2.2.2, span_echelonPolys_eq]
        exact Submodule.subset_span ⟨q, List.mem_toFinset.mp hq, t,
          hprops.1 q (List.mem_toFinset.mp hq), (Nat.add_le_add_left hq_deg _).trans hdeg, rfl⟩
      rw [Algebra.mul_smul_comm]
      exact Submodule.smul_mem _ (c q) hmul_in

/-- `dGroebnerSpan m D S` is closed under multiplication by `h` whenever `h = 0`, `g = 0`, or
`h.totalDegree + g.totalDegree ≤ D`. -/
theorem mul_mem_dGroebnerSpan {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    {m : MonomialOrder σ} (hm : IsGradedMonomialOrder m) (D : ℕ) (S : List (MvPolynomial σ F))
    {g : MvPolynomial σ F} (hg : g ∈ dGroebnerSpan m D S) (h : MvPolynomial σ F)
    (hdeg : h = 0 ∨ g = 0 ∨ h.totalDegree + g.totalDegree ≤ D) :
    h * g ∈ dGroebnerSpan m D S := by
  classical
  rcases hdeg with rfl | rfl | hdeg
  · simp
  · simp
  · nth_rw 1 [h.as_sum]
    rw [Finset.sum_mul]
    refine Submodule.sum_mem _ fun t ht ↦ ?_
    have ht_deg : t.degree + g.totalDegree ≤ D :=
      (Nat.add_le_add_right (MvPolynomial.le_totalDegree ht) _).trans hdeg
    have hmon : MvPolynomial.monomial t (h.coeff t) =
        h.coeff t • MvPolynomial.monomial t (1 : F) := by
      simp [MvPolynomial.smul_monomial]
    rw [hmon, Algebra.smul_mul_assoc]
    exact Submodule.smul_mem _ (h.coeff t)
      (monomial_mul_mem_dGroebnerSpan hm D S hg t (Or.inr ht_deg))

/-- If two lists `S₁` and `S₂` have the same `F`-linear span and every element of `S₁` and `S₂`
has total degree at most `D`, then `dGroebnerSpan m D S₁ = dGroebnerSpan m D S₂`. -/
theorem dGroebnerSpan_eq_of_span_eq {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    {m : MonomialOrder σ} (hm : IsGradedMonomialOrder m) (D : ℕ)
    {S₁ S₂ : List (MvPolynomial σ F)}
    (hspan : Submodule.span F {f | f ∈ S₁} = Submodule.span F {f | f ∈ S₂})
    (hdeg₁ : ∀ f ∈ S₁, f.totalDegree ≤ D) (hdeg₂ : ∀ f ∈ S₂, f.totalDegree ≤ D) :
    dGroebnerSpan m D S₁ = dGroebnerSpan m D S₂ := by
  have hle : ∀ {A B : List (MvPolynomial σ F)},
      Submodule.span F {f | f ∈ A} = Submodule.span F {f | f ∈ B} →
      (∀ f ∈ B, f.totalDegree ≤ D) →
      dGroebnerSpan m D A ≤ dGroebnerSpan m D B := by
    intro A B hAB hB
    have hsub : Submodule.span F {f | f ∈ A} ≤ dGroebnerSpan m D B := by
      rw [hAB]
      exact Submodule.span_le.mpr fun f hf ↦ mem_dGroebnerSpan_of_mem m D hf (hB f hf)
    refine span_dGroebnerBasisLoop_le m D (echelonPolys m D A) ?_
      fun f hf t _ hdeg ↦ monomial_mul_mem_dGroebnerSpan hm D B hf t (Or.inr hdeg)
    rw [span_echelonPolys_eq]
    refine Submodule.span_le.mpr ?_
    rintro p ⟨f, hfA, t, _, hdeg, rfl⟩
    exact monomial_mul_mem_dGroebnerSpan hm D B (hsub (Submodule.subset_span hfA)) t (Or.inr hdeg)
  exact le_antisymm (hle hspan hdeg₂) (hle hspan.symm hdeg₁)

/-- Monotonicity of `dGroebnerSpan` in the degree bound `D`: if `D₁ ≤ D₂` and every generator in
`S` has total degree at most `D₁`, then `dGroebnerSpan m D₁ S ≤ dGroebnerSpan m D₂ S`. -/
theorem dGroebnerSpan_mono_degree {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    {m : MonomialOrder σ} (hm : IsGradedMonomialOrder m) {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂)
    {S : List (MvPolynomial σ F)} (hdeg : ∀ f ∈ S, f.totalDegree ≤ D₁) :
    dGroebnerSpan m D₁ S ≤ dGroebnerSpan m D₂ S := by
  have hsub : Submodule.span F {f | f ∈ S} ≤ dGroebnerSpan m D₂ S :=
    Submodule.span_le.mpr fun f hf ↦ mem_dGroebnerSpan_of_mem m D₂ hf ((hdeg f hf).trans hD)
  refine span_dGroebnerBasisLoop_le m D₁ (echelonPolys m D₁ S) ?_
    fun f hf t _ htd ↦ monomial_mul_mem_dGroebnerSpan hm D₂ S hf t (Or.inr (htd.trans hD))
  rw [span_echelonPolys_eq]
  refine Submodule.span_le.mpr ?_
  rintro p ⟨f, hfS, t, _, htd, rfl⟩
  exact monomial_mul_mem_dGroebnerSpan hm D₂ S (hsub (Submodule.subset_span hfS)) t
    (Or.inr (htd.trans hD))

private theorem isGroebnerBasis_of_pairwise_span {σ F : Type*} [Field F]
    (m : MonomialOrder σ) {I : Ideal (MvPolynomial σ F)}
    {L : List (MvPolynomial σ F)} (hne : ∀ q ∈ L, q ≠ 0)
    (hpair : L.Pairwise fun q₁ q₂ ↦ m.degree q₂ ≺[m] m.degree q₁)
    (hsubI : ∀ q ∈ L, q ∈ I)
    {G : Set (MvPolynomial σ F)} (hG : m.IsGroebnerBasis G I)
    (hG_mem : ∀ g ∈ G, g ∈ Submodule.span F {q | q ∈ L}) :
    m.IsGroebnerBasis {q | q ∈ L} I := by
  classical
  refine (MonomialOrder.isGroebnerBasis_iff_forall_exists_degree_le_degree
    fun g _ hg0 ↦ m.isUnit_leadingCoeff.mpr hg0).mpr ⟨hsubI, fun p hp hp0 ↦ ?_⟩
  obtain ⟨g, hgG, hg0, hgp⟩ := hG.exists_degree_le_degree hp hp0
  have hg_span : g ∈ Submodule.span F (L.toFinset : Set (MvPolynomial σ F)) := by
    simpa using hG_mem g hgG
  obtain ⟨a, -, rfl⟩ := Submodule.mem_span_finset.mp hg_span
  let B := L.toFinset
  let s' := B.filter fun q ↦ a q ≠ 0
  have hs'_ne : s'.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hg0
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hnot : q ∉ s' := hempty ▸ Finset.notMem_empty q
    have ha0 : a q = 0 := by
      by_contra hane
      exact hnot (Finset.mem_filter.mpr ⟨hq, hane⟩)
    simp [ha0]
  obtain ⟨q₀, hq₀s', hq₀max⟩ := s'.exists_max_image (fun q ↦ m.toSyn (m.degree q)) hs'_ne
  have hq₀B : q₀ ∈ B := (Finset.mem_filter.mp hq₀s').1
  have haq₀ : a q₀ ≠ 0 := (Finset.mem_filter.mp hq₀s').2
  have hq₀_mem : q₀ ∈ L := List.mem_toFinset.mp hq₀B
  have hq₀_ne : q₀ ≠ 0 := hne q₀ hq₀_mem
  have hdist : Set.Pairwise (B : Set (MvPolynomial σ F))
      fun q₁ q₂ ↦ m.degree q₁ ≠ m.degree q₂ := by
    have hp' : L.Pairwise fun q₁ q₂ ↦ m.degree q₁ ≠ m.degree q₂ :=
      hpair.imp fun {x y} hlt heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt
    have : Std.Symm (fun q₁ q₂ : MvPolynomial σ F ↦ m.degree q₁ ≠ m.degree q₂) :=
      ⟨fun _ _ h ↦ h.symm⟩
    intro q₁ hq₁ q₂ hq₂ hne'
    exact hp'.forall (List.mem_toFinset.mp hq₁) (List.mem_toFinset.mp hq₂) hne'
  have hcoeff_ne : (∑ q ∈ B, a q • q).coeff (m.degree q₀) ≠ 0 := by
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single q₀]
    · rw [MvPolynomial.coeff_smul, smul_eq_mul]
      exact mul_ne_zero haq₀ (m.leadingCoeff_ne_zero_iff.mpr hq₀_ne)
    · intro q hqB hqq₀
      by_cases haq : a q = 0
      · simp [haq]
      · have hqs' : q ∈ s' := Finset.mem_filter.mpr ⟨hqB, haq⟩
        have hlt : m.degree q ≺[m] m.degree q₀ :=
          lt_of_le_of_ne (hq₀max q hqs') (m.toSyn.injective.ne (hdist hqB hq₀B hqq₀))
        rw [MvPolynomial.coeff_smul, m.coeff_eq_zero_of_lt hlt, smul_zero]
    · exact fun h ↦ absurd hq₀B h
  have hdeg_le : m.toSyn (m.degree q₀) ≤ m.toSyn (m.degree (∑ q ∈ B, a q • q)) :=
    m.le_degree (MvPolynomial.mem_support_iff.mpr hcoeff_ne)
  have hdeg_ge : m.toSyn (m.degree (∑ q ∈ B, a q • q)) ≤ m.toSyn (m.degree q₀) := by
    have hsupp : m.degree (∑ q ∈ B, a q • q) ∈ (∑ q ∈ B, a q • q).support :=
      m.degree_mem_support hg0
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hsupp
    obtain ⟨q, hqB, hq_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsupp
    have haq : a q ≠ 0 := fun ha0 ↦ by simp [ha0] at hq_ne
    have hqs' : q ∈ s' := Finset.mem_filter.mpr ⟨hqB, haq⟩
    have hu_supp : m.degree (∑ q ∈ B, a q • q) ∈ q.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0
      rw [MvPolynomial.coeff_smul, h0, smul_zero] at hq_ne
      exact hq_ne rfl
    exact (m.le_degree hu_supp).trans (hq₀max q hqs')
  have hdeg_eq : m.degree q₀ = m.degree (∑ q ∈ B, a q • q) :=
    m.toSyn.injective (le_antisymm hdeg_le hdeg_ge)
  exact ⟨q₀, hq₀_mem, hq₀_ne, hdeg_eq ▸ hgp⟩

/-- For any monomial order `m` on finitely many variables `σ` and any finite generating list `S`,
there exists a degree bound `D : ℕ` such that a single Macaulay row-echelon pass
`echelonPolys m D S` forms a Gröbner basis of `Ideal.span {f | f ∈ S}`. -/
theorem exists_echelonPolys_isGroebnerBasis {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (S : List (MvPolynomial σ F)) :
    ∃ D : ℕ, m.IsGroebnerBasis {q | q ∈ echelonPolys m D S} (Ideal.span {f | f ∈ S}) := by
  classical
  let I : Ideal (MvPolynomial σ F) := Ideal.span {f | f ∈ S}
  obtain ⟨G, hG⟩ := m.exists_isReducedGroebnerBasis I
  let Gfin : Finset (MvPolynomial σ F) := hG.finite.toFinset
  have hmemI : ∀ g : Gfin, g.1 ∈ I := fun g ↦
    hG.isGroebnerBasis.subset (hG.finite.mem_toFinset.mp g.2)
  choose c hc using fun g : Gfin ↦
    (Finsupp.mem_span_iff_linearCombination (MvPolynomial σ F) {f | f ∈ S} g.1).mp (hmemI g)
  let D : ℕ := Gfin.attach.sup fun g ↦
    (c g).support.sup fun f ↦ (c g f).totalDegree + (f : MvPolynomial σ F).totalDegree
  have hsubI : Submodule.span F {q | q ∈ echelonPolys m D S} ≤ I.restrictScalars F := by
    rw [span_echelonPolys_eq]
    refine Submodule.span_le.mpr ?_
    rintro p ⟨f, hfS, t, _, _, rfl⟩
    exact I.mul_mem_left _ (Ideal.subset_span hfS)
  refine ⟨D, isGroebnerBasis_of_pairwise_span m (fun _ ↦ ne_zero_of_mem_echelonPolys m D S)
    (pairwise_echelonPolys m D S) (fun q hq ↦ hsubI (Submodule.subset_span hq))
    hG.isGroebnerBasis fun g hg ↦ ?_⟩
  let g' : Gfin := ⟨g, hG.finite.mem_toFinset.mpr hg⟩
  have hsum : g = ∑ f ∈ (c g').support, c g' f * (f : MvPolynomial σ F) := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] using (hc g').symm
  rw [hsum, span_echelonPolys_eq]
  refine Submodule.sum_mem _ fun f hf ↦ ?_
  by_cases hf0 : (f : MvPolynomial σ F) = 0
  · simp [hf0]
  · have hmul_deg : (c g' f).totalDegree + (f : MvPolynomial σ F).totalDegree ≤ D := by
      have h1 : (c g' f).totalDegree + (f : MvPolynomial σ F).totalDegree ≤
          (c g').support.sup fun f' ↦
            (c g' f').totalDegree + (f' : MvPolynomial σ F).totalDegree :=
        Finset.le_sup
          (f := fun f' : {p | p ∈ S} ↦ (c g' f').totalDegree + (f' : MvPolynomial σ F).totalDegree)
          hf
      have h2 : ((c g').support.sup fun f' ↦
            (c g' f').totalDegree + (f' : MvPolynomial σ F).totalDegree) ≤ D :=
        Finset.le_sup
          (f := fun g : Gfin ↦ (c g).support.sup fun f' ↦
            (c g f').totalDegree + (f' : MvPolynomial σ F).totalDegree)
          (Finset.mem_attach Gfin g')
      exact h1.trans h2
    nth_rw 1 [(c g' f).as_sum]
    rw [Finset.sum_mul]
    refine Submodule.sum_mem _ fun t ht ↦ ?_
    have ht_deg : t.degree + (f : MvPolynomial σ F).totalDegree ≤ D :=
      (Nat.add_le_add_right (MvPolynomial.le_totalDegree ht) _).trans hmul_deg
    have hmon : MvPolynomial.monomial t ((c g' f).coeff t) =
        (c g' f).coeff t • MvPolynomial.monomial t (1 : F) := by
      simp [MvPolynomial.smul_monomial]
    rw [hmon, Algebra.smul_mul_assoc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, f.2, t, hf0, ht_deg, rfl⟩)

/-- For any graded monomial order `m` on finitely many variables `σ` and any finite generating
list `S`, there exists `D : ℕ` such that `dGroebnerBasis m D S` is a Gröbner basis of
`Ideal.span {f | f ∈ S}`. -/
theorem exists_dGroebnerBasis_isGroebnerBasis {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    {m : MonomialOrder σ} (hm : IsGradedMonomialOrder m) (S : List (MvPolynomial σ F)) :
    ∃ D : ℕ, m.IsGroebnerBasis {q | q ∈ dGroebnerBasis m D S} (Ideal.span {f | f ∈ S}) := by
  classical
  let I : Ideal (MvPolynomial σ F) := Ideal.span {f | f ∈ S}
  obtain ⟨G, hG⟩ := m.exists_isReducedGroebnerBasis I
  let Gfin : Finset (MvPolynomial σ F) := hG.finite.toFinset
  have hmemI : ∀ g : Gfin, g.1 ∈ I := fun g ↦
    hG.isGroebnerBasis.subset (hG.finite.mem_toFinset.mp g.2)
  choose c hc using fun g : Gfin ↦
    (Finsupp.mem_span_iff_linearCombination (MvPolynomial σ F) {f | f ∈ S} g.1).mp (hmemI g)
  let D₁ : ℕ := S.toFinset.sup MvPolynomial.totalDegree
  let D₂ : ℕ := Gfin.attach.sup fun g ↦
    (c g).support.sup fun f ↦ (c g f).totalDegree + (f : MvPolynomial σ F).totalDegree
  let D : ℕ := max D₁ D₂
  have hsubI : dGroebnerSpan m D S ≤ I.restrictScalars F := by
    refine span_dGroebnerBasisLoop_le m D (echelonPolys m D S) ?_
      fun f hf t _ _ ↦ I.mul_mem_left _ hf
    rw [span_echelonPolys_eq]
    refine Submodule.span_le.mpr ?_
    rintro p ⟨f, hfS, t, _, _, rfl⟩
    exact I.mul_mem_left _ (Ideal.subset_span hfS)
  refine ⟨D, isGroebnerBasis_of_pairwise_span m (fun _ ↦ ne_zero_of_mem_dGroebnerBasis m D S)
    (pairwise_dGroebnerBasis m D S) (fun q hq ↦ hsubI (Submodule.subset_span hq))
    hG.isGroebnerBasis fun g hg ↦ ?_⟩
  let g' : Gfin := ⟨g, hG.finite.mem_toFinset.mpr hg⟩
  have hsum : g = ∑ f ∈ (c g').support, c g' f * (f : MvPolynomial σ F) := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] using (hc g').symm
  rw [hsum, ← dGroebnerSpan_def]
  refine Submodule.sum_mem _ fun f hf ↦ ?_
  have hfS : (f : MvPolynomial σ F) ∈ S := f.2
  have hf_deg : (f : MvPolynomial σ F).totalDegree ≤ D :=
    (Finset.le_sup (List.mem_toFinset.mpr hfS)).trans (le_max_left D₁ D₂)
  have hmul_deg : (c g' f).totalDegree + (f : MvPolynomial σ F).totalDegree ≤ D := by
    have h1 : (c g' f).totalDegree + (f : MvPolynomial σ F).totalDegree ≤
        (c g').support.sup fun f' ↦
          (c g' f').totalDegree + (f' : MvPolynomial σ F).totalDegree :=
      Finset.le_sup
        (f := fun f' : {p | p ∈ S} ↦ (c g' f').totalDegree + (f' : MvPolynomial σ F).totalDegree)
        hf
    have h2 : ((c g').support.sup fun f' ↦
          (c g' f').totalDegree + (f' : MvPolynomial σ F).totalDegree) ≤ D₂ :=
      Finset.le_sup
        (f := fun g : Gfin ↦ (c g).support.sup fun f' ↦
          (c g f').totalDegree + (f' : MvPolynomial σ F).totalDegree)
        (Finset.mem_attach Gfin g')
    exact (h1.trans h2).trans (le_max_right D₁ D₂)
  exact mul_mem_dGroebnerSpan hm D S (mem_dGroebnerSpan_of_mem m D hfS hf_deg) (c g' f)
    (Or.inr (Or.inr hmul_deg))

end DGroebnerBasis

/-! ### Part 2: Coefficient-Wise Ideal Membership and Ground-Field Division -/

section CoeffInIdeal

/-- Coefficient-wise membership $P \in_{\mathrm{coef}} I$: every coefficient of `P` belongs to the
`F`-subspace `I`. -/
def coeffInIdeal {σ F : Type*} [CommSemiring F] (P : Polynomial (MvPolynomial σ F))
    (I : Submodule F (MvPolynomial σ F)) : Prop :=
  ∀ d : ℕ, P.coeff d ∈ I

theorem coeffInIdeal_def {σ F : Type*} [CommSemiring F] (P : Polynomial (MvPolynomial σ F))
    (I : Submodule F (MvPolynomial σ F)) :
    coeffInIdeal P I = (∀ d : ℕ, P.coeff d ∈ I) :=
  rfl

@[simp]
theorem coeffInIdeal_zero {σ F : Type*} [CommSemiring F]
    (I : Submodule F (MvPolynomial σ F)) : coeffInIdeal (0 : Polynomial (MvPolynomial σ F)) I :=
  fun _ ↦ by simp

/-- Sum of two polynomials in `coeffInIdeal · I` remains in `coeffInIdeal · I`. -/
theorem coeffInIdeal.add {σ F : Type*} [CommSemiring F]
    {P Q : Polynomial (MvPolynomial σ F)} {I : Submodule F (MvPolynomial σ F)}
    (hP : coeffInIdeal P I) (hQ : coeffInIdeal Q I) : coeffInIdeal (P + Q) I :=
  fun d ↦ by simpa using add_mem (hP d) (hQ d)

/-- Difference of two polynomials in `coeffInIdeal · I` remains in `coeffInIdeal · I`. -/
theorem coeffInIdeal.sub {σ F : Type*} [CommRing F]
    {P Q : Polynomial (MvPolynomial σ F)} {I : Submodule F (MvPolynomial σ F)}
    (hP : coeffInIdeal P I) (hQ : coeffInIdeal Q I) : coeffInIdeal (P - Q) I :=
  fun d ↦ by simpa using sub_mem (hP d) (hQ d)

/-- Negation of a polynomial in `coeffInIdeal · I` remains in `coeffInIdeal · I`. -/
theorem coeffInIdeal.neg {σ F : Type*} [CommRing F]
    {P : Polynomial (MvPolynomial σ F)} {I : Submodule F (MvPolynomial σ F)}
    (hP : coeffInIdeal P I) : coeffInIdeal (-P) I :=
  fun d ↦ by simpa using neg_mem (hP d)

/-- Scalar multiple of a polynomial in `coeffInIdeal · I` remains in `coeffInIdeal · I`. -/
theorem coeffInIdeal.smul {σ F : Type*} [CommSemiring F]
    {P : Polynomial (MvPolynomial σ F)} {I : Submodule F (MvPolynomial σ F)}
    (c : F) (hP : coeffInIdeal P I) : coeffInIdeal (c • P) I :=
  fun d ↦ by simpa using Submodule.smul_mem I c (hP d)

/-- Coefficient-wise total degree bound: every coefficient of `P` has total degree at most `d`. -/
def coeffTotalDegreeLE {σ F : Type*} [CommSemiring F] (d : ℕ)
    (P : Polynomial (MvPolynomial σ F)) : Prop :=
  ∀ i : ℕ, (P.coeff i).totalDegree ≤ d

theorem coeffTotalDegreeLE_def {σ F : Type*} [CommSemiring F] (d : ℕ)
    (P : Polynomial (MvPolynomial σ F)) :
    coeffTotalDegreeLE d P = (∀ i : ℕ, (P.coeff i).totalDegree ≤ d) :=
  rfl

/-- `coeffTotalDegreeLE d P` is equivalent to
`coeffInIdeal P (MvPolynomial.restrictTotalDegree σ F d)`. -/
theorem coeffInIdeal_restrictTotalDegree_iff {σ F : Type*} [CommSemiring F] (d : ℕ)
    (P : Polynomial (MvPolynomial σ F)) :
    coeffInIdeal P (MvPolynomial.restrictTotalDegree σ F d) ↔ coeffTotalDegreeLE d P := by
  simp [coeffInIdeal, coeffTotalDegreeLE, MvPolynomial.mem_restrictTotalDegree]

private lemma poly_eq_sum_smul_map_X_pow {F A : Type*} [CommRing F] [CommRing A] [Algebra F A]
    (Q : Polynomial A) :
    Q = ∑ i ∈ Q.support, Q.coeff i • ((Polynomial.X ^ i : Polynomial F).map (algebraMap F A)) := by
  conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Algebra.smul_def, Polynomial.map_pow]

/-- Every coefficient of `Q %ₘ H.map (algebraMap F A)` for a monic ground-field polynomial
`H : F[X]` lies in the `F`-span of the coefficients of `Q`. -/
theorem coeff_modByMonic_map_mem_span {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    (Q : Polynomial A) {H : Polynomial F} (hH : H.Monic) (d : ℕ) :
    (Q %ₘ H.map (algebraMap F A)).coeff d ∈ Submodule.span F (Set.range Q.coeff) := by
  classical
  let f := algebraMap F A
  have hmod : Q %ₘ H.map f =
      ∑ i ∈ Q.support, Q.coeff i • (((Polynomial.X ^ i : Polynomial F) %ₘ H).map f) := by
    conv_lhs => rw [poly_eq_sum_smul_map_X_pow (F := F) Q]
    change Polynomial.modByMonicHom (H.map f) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.modByMonicHom_apply, Polynomial.smul_modByMonic,
      ← Polynomial.map_modByMonic f hH]
  rw [hmod]
  change (Polynomial.lcoeff A d)
      (∑ i ∈ Q.support, Q.coeff i • (((Polynomial.X ^ i : Polynomial F) %ₘ H).map f)) ∈ _
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [map_smul, Polynomial.lcoeff_apply, smul_eq_mul, Polynomial.coeff_map]
  rw [mul_comm, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Every coefficient of `Q /ₘ H.map (algebraMap F A)` for a monic ground-field polynomial
`H : F[X]` lies in the `F`-span of the coefficients of `Q`. -/
theorem coeff_divByMonic_map_mem_span {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    (Q : Polynomial A) {H : Polynomial F} (hH : H.Monic) (d : ℕ) :
    (Q /ₘ H.map (algebraMap F A)).coeff d ∈ Submodule.span F (Set.range Q.coeff) := by
  classical
  let f := algebraMap F A
  have hdiv : Q /ₘ H.map f =
      ∑ i ∈ Q.support, Q.coeff i • (((Polynomial.X ^ i : Polynomial F) /ₘ H).map f) := by
    conv_lhs => rw [poly_eq_sum_smul_map_X_pow (F := F) Q]
    change Polynomial.divByMonicHom (H.map f) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.divByMonicHom_apply, Polynomial.smul_divByMonic,
      ← Polynomial.map_divByMonic f hH]
  rw [hdiv]
  change (Polynomial.lcoeff A d)
      (∑ i ∈ Q.support, Q.coeff i • (((Polynomial.X ^ i : Polynomial F) /ₘ H).map f)) ∈ _
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [map_smul, Polynomial.lcoeff_apply, smul_eq_mul, Polynomial.coeff_map]
  rw [mul_comm, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Remainder modulo a monic ground-field polynomial preserves `coeffInIdeal`. -/
theorem coeffInIdeal.modByMonic_map_C {σ F : Type*} [Field F]
    {P : Polynomial (MvPolynomial σ F)} {I : Submodule F (MvPolynomial σ F)}
    (hP : coeffInIdeal P I) {H : Polynomial F} (hH : H.Monic) :
    coeffInIdeal (P %ₘ H.map MvPolynomial.C) I := by
  intro d
  have hspan : Submodule.span F (Set.range P.coeff) ≤ I := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact hP i
  rw [← MvPolynomial.algebraMap_eq]
  exact hspan (coeff_modByMonic_map_mem_span P hH d)

/-- Quotient modulo a monic ground-field polynomial preserves `coeffInIdeal`. -/
theorem coeffInIdeal.divByMonic_map_C {σ F : Type*} [Field F]
    {P : Polynomial (MvPolynomial σ F)} {I : Submodule F (MvPolynomial σ F)}
    (hP : coeffInIdeal P I) {H : Polynomial F} (hH : H.Monic) :
    coeffInIdeal (P /ₘ H.map MvPolynomial.C) I := by
  intro d
  have hspan : Submodule.span F (Set.range P.coeff) ≤ I := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact hP i
  rw [← MvPolynomial.algebraMap_eq]
  exact hspan (coeff_divByMonic_map_mem_span P hH d)

/-- Remainder modulo a monic ground-field polynomial preserves `coeffTotalDegreeLE`. -/
theorem coeffTotalDegreeLE.modByMonic_map_C {σ F : Type*} [Field F] {d : ℕ}
    {P : Polynomial (MvPolynomial σ F)} (hP : coeffTotalDegreeLE d P)
    {H : Polynomial F} (hH : H.Monic) :
    coeffTotalDegreeLE d (P %ₘ H.map MvPolynomial.C) :=
  (coeffInIdeal_restrictTotalDegree_iff d _).mp
    ((coeffInIdeal_restrictTotalDegree_iff d P).mpr hP |>.modByMonic_map_C hH)

/-- Quotient modulo a monic ground-field polynomial preserves `coeffTotalDegreeLE`. -/
theorem coeffTotalDegreeLE.divByMonic_map_C {σ F : Type*} [Field F] {d : ℕ}
    {P : Polynomial (MvPolynomial σ F)} (hP : coeffTotalDegreeLE d P)
    {H : Polynomial F} (hH : H.Monic) :
    coeffTotalDegreeLE d (P /ₘ H.map MvPolynomial.C) :=
  (coeffInIdeal_restrictTotalDegree_iff d _).mp
    ((coeffInIdeal_restrictTotalDegree_iff d P).mpr hP |>.divByMonic_map_C hH)

/-- Product of univariate polynomials with coefficient-wise total degrees bounded by `d₁` and
`d₂` has coefficient-wise total degree bounded by `d₁ + d₂`. -/
theorem coeffTotalDegreeLE.mul {σ F : Type*} [CommSemiring F] {d₁ d₂ : ℕ}
    {P Q : Polynomial (MvPolynomial σ F)}
    (hP : coeffTotalDegreeLE d₁ P) (hQ : coeffTotalDegreeLE d₂ Q) :
    coeffTotalDegreeLE (d₁ + d₂) (P * Q) := by
  intro k
  rw [Polynomial.coeff_mul]
  refine MvPolynomial.totalDegree_finsetSum_le fun x _ ↦ ?_
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hP x.1) (hQ x.2))

/-- If `P` has all coefficients in `dGroebnerSpan m D S` and coefficient-wise total degree at
most `d₁`, and `Q` has coefficient-wise total degree at most `d₂` with `d₁ + d₂ ≤ D`, then
`P * Q` has all coefficients in `dGroebnerSpan m D S`. -/
theorem coeffInIdeal.mul_of_coeffTotalDegreeLE {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    {m : MonomialOrder σ} (hm : IsGradedMonomialOrder m) (D : ℕ) (S : List (MvPolynomial σ F))
    {d₁ d₂ : ℕ} {P Q : Polynomial (MvPolynomial σ F)}
    (hP_mem : coeffInIdeal P (dGroebnerSpan m D S))
    (hP_deg : coeffTotalDegreeLE d₁ P) (hQ_deg : coeffTotalDegreeLE d₂ Q)
    (hd : d₁ + d₂ ≤ D) :
    coeffInIdeal (P * Q) (dGroebnerSpan m D S) := by
  intro k
  rw [Polynomial.coeff_mul]
  refine Submodule.sum_mem _ fun x _ ↦ ?_
  rw [mul_comm]
  refine mul_mem_dGroebnerSpan hm D S (hP_mem x.1) (Q.coeff x.2) (Or.inr (Or.inr ?_))
  exact (Nat.add_le_add (hQ_deg x.2) (hP_deg x.1)).trans ((add_comm d₂ d₁).le.trans hd)

/-- Left-multiplication variant of `coeffInIdeal.mul_of_coeffTotalDegreeLE`: `Q * P` also has all
coefficients in `dGroebnerSpan m D S`. -/
theorem coeffInIdeal.mul_of_coeffTotalDegreeLE_left {σ F : Type*} [Field F] [Fintype σ]
    [DecidableEq σ] {m : MonomialOrder σ} (hm : IsGradedMonomialOrder m) (D : ℕ)
    (S : List (MvPolynomial σ F)) {d₁ d₂ : ℕ} {P Q : Polynomial (MvPolynomial σ F)}
    (hP_mem : coeffInIdeal P (dGroebnerSpan m D S))
    (hP_deg : coeffTotalDegreeLE d₁ P) (hQ_deg : coeffTotalDegreeLE d₂ Q)
    (hd : d₁ + d₂ ≤ D) :
    coeffInIdeal (Q * P) (dGroebnerSpan m D S) := by
  rw [mul_comm]
  exact hP_mem.mul_of_coeffTotalDegreeLE hm D S hP_deg hQ_deg hd

end CoeffInIdeal

end Papers.arxiv_2102_02544
