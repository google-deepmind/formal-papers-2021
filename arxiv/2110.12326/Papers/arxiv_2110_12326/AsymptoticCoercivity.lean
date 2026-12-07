module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Xu, Chao Zheng, "Prescribing discrete
   Gaussian curvature on polyhedral surfaces", arXiv:2110.12326v1,
   https://arxiv.org/abs/2110.12326v1. Original paper copyright (c) 2021 Xu Xu, Chao Zheng,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12326.AlphaCurvature
public import PaperLib.Geometry.Discrete.DiscreteConformal.DiscreteUniformizationCorollaries

import PaperLib.Geometry.DiscreteConformal.DelaunayAsymptotics

/-!
# Kouřimská Convention, Asymptotic Energy Coercivity, and α-Curvature Uniqueness

This module formalizes Section 4 (Convention 4.3, Kouřimská Lemmas 4.4–4.5, and Theorem 4.2 on
asymptotic energy coercivity along unbounded sequences in $\mathcal{A}, \mathcal{B}, \mathcal{C}$)
and Section 1 Remark 2 (uniqueness of prescribed combinatorial $\alpha$-curvature when
$\alpha \overline{R} \le 0$) of Xu Xu and Chao Zheng, *Prescribing discrete Gaussian curvature on
polyhedral surfaces* (`arXiv:2110.12326v1`).

## Main declarations

- `Papers.arxiv_2110_12326.SatisfiesKourimskaConvention`,
  `Papers.arxiv_2110_12326.satisfiesKourimskaConvention_def`,
  `Papers.arxiv_2110_12326.satisfiesKourimskaConvention_iff`,
  `Papers.arxiv_2110_12326.satisfiesKourimskaConvention_fin2_witness`,
  `Papers.arxiv_2110_12326.not_satisfiesKourimskaConvention_fin2_witness`
- `Papers.arxiv_2110_12326.kourimska_triangle_two_convergent`,
  `Papers.arxiv_2110_12326.kourimska_energy_decomposition`,
  `Papers.arxiv_2110_12326.subsequence_satisfiesKourimskaConvention_of_not_isBounded`
- `Papers.arxiv_2110_12326.tendsto_energy_atTop_of_convention_constraintSetA`,
  `Papers.arxiv_2110_12326.tendsto_energy_atTop_of_convention_constraintSetB`,
  `Papers.arxiv_2110_12326.tendsto_energy_atTop_of_convention_constraintSetC`
- `Papers.arxiv_2110_12326.exists_subseq_energy_tendsto_atTop_constraintSetA`,
  `Papers.arxiv_2110_12326.exists_subseq_energy_tendsto_atTop_constraintSetB`,
  `Papers.arxiv_2110_12326.exists_subseq_energy_tendsto_atTop_constraintSetC`,
  `Papers.arxiv_2110_12326.exists_subseq_energy_tendsto_atTop_of_pennerCover`,
  `Papers.arxiv_2110_12326.glsw_exists_subseq_energy_tendsto_atTop`
- `Papers.arxiv_2110_12326.eq_add_const_of_alphaCurvature_eq_of_nonpos`,
  `Papers.arxiv_2110_12326.eq_of_alphaCurvature_eq_of_nonpos_of_exists_neg`,
  `Papers.arxiv_2110_12326.isMarkedIsometric_scale_of_alphaCurvature_eq_of_nonpos`,
  `Papers.arxiv_2110_12326.isMarkedIsometric_of_alphaCurvature_eq_of_nonpos_of_exists_neg`,
  `Papers.arxiv_2110_12326.glsw_alphaCurvature_uniqueness`

## Source correspondence

- Source file: `main.tex`
- Section 1 Remark 2 (lines 280–285, $\alpha \overline{R} \le 0$ uniqueness):
  `Papers.arxiv_2110_12326.eq_add_const_of_alphaCurvature_eq_of_nonpos`,
  `Papers.arxiv_2110_12326.eq_of_alphaCurvature_eq_of_nonpos_of_exists_neg`,
  `Papers.arxiv_2110_12326.isMarkedIsometric_scale_of_alphaCurvature_eq_of_nonpos`,
  `Papers.arxiv_2110_12326.isMarkedIsometric_of_alphaCurvature_eq_of_nonpos_of_exists_neg`,
  `Papers.arxiv_2110_12326.glsw_alphaCurvature_uniqueness`
- Section 4 Convention 4.3 (lines 787–799):
  `Papers.arxiv_2110_12326.SatisfiesKourimskaConvention`,
  `Papers.arxiv_2110_12326.satisfiesKourimskaConvention_def`,
  `Papers.arxiv_2110_12326.satisfiesKourimskaConvention_iff`,
  `Papers.arxiv_2110_12326.satisfiesKourimskaConvention_fin2_witness`,
  `Papers.arxiv_2110_12326.not_satisfiesKourimskaConvention_fin2_witness`,
  `Papers.arxiv_2110_12326.subsequence_satisfiesKourimskaConvention_of_not_isBounded`
- Section 4 Lemma 4.4 (lines 801–803):
  `Papers.arxiv_2110_12326.kourimska_triangle_two_convergent`
- Section 4 Lemma 4.5 (lines 805–810):
  `Papers.arxiv_2110_12326.kourimska_energy_decomposition`
- Section 4 Theorem 4.2 (lines 769–778 and proof lines 814–928):
  `Papers.arxiv_2110_12326.tendsto_energy_atTop_of_convention_constraintSetA`,
  `Papers.arxiv_2110_12326.tendsto_energy_atTop_of_convention_constraintSetB`,
  `Papers.arxiv_2110_12326.tendsto_energy_atTop_of_convention_constraintSetC`,
  `Papers.arxiv_2110_12326.exists_subseq_energy_tendsto_atTop_constraintSetA`,
  `Papers.arxiv_2110_12326.exists_subseq_energy_tendsto_atTop_constraintSetB`,
  `Papers.arxiv_2110_12326.exists_subseq_energy_tendsto_atTop_constraintSetC`,
  `Papers.arxiv_2110_12326.exists_subseq_energy_tendsto_atTop_of_pennerCover`,
  `Papers.arxiv_2110_12326.glsw_exists_subseq_energy_tendsto_atTop`

## Formalization notes

None.
-/

public section
noncomputable section

open DiscreteConformal PaperLib.DiscreteConformal Filter Metric Real Set Topology
open scoped ContDiff

namespace Papers.arxiv_2110_12326

/-! ### Part 1: Kouřimská Convention, Subsequence Extraction, and Energy Decomposition -/

/-- Kouřimská asymptotic sequence convention relative to a cell `cellA : Set (V → ℝ)` and a
minimum-achieving vertex `vStar : V`:
1. every iterate `u n` lies in `cellA`;
2. `u n vStar ≤ u n v` for all `n : ℕ` and `v : V`;
3. each coordinate sequence `n ↦ u n v` converges in `ℝ`, diverges to `+∞`, or diverges to `-∞`;
4. each difference sequence `n ↦ u n v - u n vStar` converges in `ℝ` or diverges to `+∞`. -/
def SatisfiesKourimskaConvention {V : Type*}
    (cellA : Set (V → ℝ)) (u : ℕ → V → ℝ) (vStar : V) : Prop :=
  (∀ n : ℕ, u n ∈ cellA) ∧
  (∀ (n : ℕ) (v : V), u n vStar ≤ u n v) ∧
  (∀ v : V, (∃ c : ℝ, Tendsto (fun n ↦ u n v) atTop (𝓝 c)) ∨
    Tendsto (fun n ↦ u n v) atTop atTop ∨
    Tendsto (fun n ↦ u n v) atTop atBot) ∧
  (∀ v : V, (∃ c : ℝ, Tendsto (fun n ↦ u n v - u n vStar) atTop (𝓝 c)) ∨
    Tendsto (fun n ↦ u n v - u n vStar) atTop atTop)

/-- Definitional unfolding of `SatisfiesKourimskaConvention`. -/
theorem satisfiesKourimskaConvention_def {V : Type*}
    (cellA : Set (V → ℝ)) (u : ℕ → V → ℝ) (vStar : V) :
    SatisfiesKourimskaConvention cellA u vStar =
      ((∀ n : ℕ, u n ∈ cellA) ∧
      (∀ (n : ℕ) (v : V), u n vStar ≤ u n v) ∧
      (∀ v : V, (∃ c : ℝ, Tendsto (fun n ↦ u n v) atTop (𝓝 c)) ∨
        Tendsto (fun n ↦ u n v) atTop atTop ∨
        Tendsto (fun n ↦ u n v) atTop atBot) ∧
      (∀ v : V, (∃ c : ℝ, Tendsto (fun n ↦ u n v - u n vStar) atTop (𝓝 c)) ∨
        Tendsto (fun n ↦ u n v - u n vStar) atTop atTop)) := by rfl

/-- Equivalence unfolding `SatisfiesKourimskaConvention cellA u vStar` into cell membership,
minimal-vertex normalization, coordinatewise convergence/divergence, and relative-difference
convergence/divergence. -/
@[simp, grind =]
theorem satisfiesKourimskaConvention_iff {V : Type*}
    (cellA : Set (V → ℝ)) (u : ℕ → V → ℝ) (vStar : V) :
    SatisfiesKourimskaConvention cellA u vStar ↔
      (∀ n : ℕ, u n ∈ cellA) ∧
      (∀ (n : ℕ) (v : V), u n vStar ≤ u n v) ∧
      (∀ v : V, (∃ c : ℝ, Tendsto (fun n ↦ u n v) atTop (𝓝 c)) ∨
        Tendsto (fun n ↦ u n v) atTop atTop ∨
        Tendsto (fun n ↦ u n v) atTop atBot) ∧
      (∀ v : V, (∃ c : ℝ, Tendsto (fun n ↦ u n v - u n vStar) atTop (𝓝 c)) ∨
        Tendsto (fun n ↦ u n v - u n vStar) atTop atTop) := by rfl

/-- Positive `[Nontrivial (Fin 2)]` witness for `SatisfiesKourimskaConvention`: the unbounded
sequence `n ↦ ![(0 : ℝ), (n : ℝ)]` in `Set.univ` satisfies `SatisfiesKourimskaConvention` at
`vStar = 0`, with coordinate `0` converging to `0` and coordinate `1` diverging to `+∞`. -/
theorem satisfiesKourimskaConvention_fin2_witness :
    let u : ℕ → Fin 2 → ℝ := fun n ↦ ![0, (n : ℝ)]
    SatisfiesKourimskaConvention Set.univ u 0 ∧ ¬ Bornology.IsBounded (Set.range u) := by
  intro u; refine ⟨?_, ?_⟩
  · rw [satisfiesKourimskaConvention_iff]
    refine ⟨fun _ ↦ Set.mem_univ _, fun n v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
    · fin_cases v <;> simp [u, Nat.cast_nonneg]
    · fin_cases v
      · exact Or.inl ⟨0, by simp [u]⟩
      · exact Or.inr (Or.inl (by simpa [u] using tendsto_natCast_atTop_atTop))
    · fin_cases v
      · exact Or.inl ⟨0, by simp [u]⟩
      · exact Or.inr (by simpa [u] using tendsto_natCast_atTop_atTop)
  · intro hbdd
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hbdd
    obtain ⟨n, hn⟩ := exists_nat_gt B
    have h1 : |(u n) 1| ≤ ‖u n‖ := norm_le_pi_norm (u n) 1
    have h2 : ‖u n‖ ≤ B := hB (u n) ⟨n, rfl⟩
    have h3 : |(u n) 1| = (n : ℝ) := by simp [u]
    linarith

/-- Negative `[Nontrivial (Fin 2)]` witnesses for `SatisfiesKourimskaConvention`: the constant
sequence `n ↦ ![(1 : ℝ), 0]` fails at `vStar = 0` by violating minimality, while the bounded
oscillating sequence `n ↦ ![0, if n % 2 = 0 then 0 else 1]` lies in `Set.univ` and achieves its
minimum at `0` yet violates coordinate convergence/divergence trichotomy. -/
theorem not_satisfiesKourimskaConvention_fin2_witness :
    ¬ SatisfiesKourimskaConvention Set.univ (fun _ : ℕ ↦ ![(1 : ℝ), 0]) 0 ∧
      (∀ (n : ℕ) (v : Fin 2),
        (![0, if n % 2 = 0 then (0 : ℝ) else 1] : Fin 2 → ℝ) 0 ≤
          (![0, if n % 2 = 0 then (0 : ℝ) else 1] : Fin 2 → ℝ) v) ∧
      ¬ SatisfiesKourimskaConvention Set.univ
        (fun n : ℕ ↦ ![0, if n % 2 = 0 then (0 : ℝ) else 1]) 0 := by
  refine ⟨fun h ↦ ?_, fun n v ↦ ?_, fun h ↦ ?_⟩
  · have hmin := h.2.1 0 1
    norm_num at hmin
  · fin_cases v
    · simp
    · dsimp
      split_ifs <;> norm_num
  · rcases h.2.2.2 1 with ⟨c, hc⟩ | hatTop
    · have heven : Tendsto (fun k : ℕ ↦ (if (2 * k) % 2 = 0 then (0 : ℝ) else 1) - 0)
          atTop (𝓝 c) :=
        hc.comp (strictMono_mul_left_of_pos (by decide : 0 < 2)).tendsto_atTop
      have hodd : Tendsto (fun k : ℕ ↦ (if (2 * k + 1) % 2 = 0 then (0 : ℝ) else 1) - 0)
          atTop (𝓝 c) :=
        hc.comp ((strictMono_mul_left_of_pos (by decide : 0 < 2)).add_const 1).tendsto_atTop
      have heven' : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 c) :=
        heven.congr fun k ↦ by
          have hmod : (2 * k) % 2 = 0 := by omega
          simp [hmod]
      have hodd' : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 c) :=
        hodd.congr fun k ↦ by
          have hmod : (2 * k + 1) % 2 = 1 := by omega
          simp [hmod]
      have hc0 : (0 : ℝ) = c := tendsto_nhds_unique tendsto_const_nhds heven'
      have hc1 : (1 : ℝ) = c := tendsto_nhds_unique tendsto_const_nhds hodd'
      linarith
    · obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_atTop.mp hatTop) 2)
      have hle := hN (2 * N) (by omega)
      have hmod : (2 * N) % 2 = 0 := by omega
      simp [hmod] at hle
      linarith

private lemma exists_strictMono_norm_ge_of_not_isBounded {E : Type*} [SeminormedAddCommGroup E]
    {u : ℕ → E} (hunb : ¬ Bornology.IsBounded (Set.range u)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k : ℕ, (k : ℝ) ≤ ‖u (ψ k)‖ := by
  have hex : ∀ (N : ℕ) (R : ℝ), ∃ n : ℕ, N < n ∧ R ≤ ‖u n‖ := fun N R ↦ by
    by_contra! hlt
    let S : Finset ℝ := (Finset.range (N + 1)).image (fun m ↦ ‖u m‖)
    have hSne : S.Nonempty :=
      ⟨‖u 0‖, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
    let B : ℝ := max (S.max' hSne) (max R 0)
    refine hunb (isBounded_iff_forall_norm_le.mpr ⟨B, ?_⟩)
    rintro _ ⟨n, rfl⟩
    by_cases hn : n ≤ N
    · exact (Finset.le_max' S _ (Finset.mem_image.mpr
        ⟨n, Finset.mem_range.mpr (by omega), rfl⟩)).trans (le_max_left _ _)
    · exact (hlt n (by omega)).le.trans ((le_max_left R 0).trans (le_max_right _ _))
  let ψ : ℕ → ℕ := fun k ↦
    Nat.recOn k 0 fun m prev ↦ Classical.choose (hex prev ((m + 1 : ℕ) : ℝ))
  have hstep : ∀ k : ℕ, ψ k < ψ (k + 1) ∧ ((k + 1 : ℕ) : ℝ) ≤ ‖u (ψ (k + 1))‖ := fun k ↦
    Classical.choose_spec (hex (ψ k) ((k + 1 : ℕ) : ℝ))
  refine ⟨ψ, strictMono_nat_of_lt_succ fun k ↦ (hstep k).1, fun k ↦ ?_⟩
  cases k with
  | zero => simp
  | succ m => exact (hstep m).2

private lemma not_isBounded_range_comp_of_norm_ge {E : Type*} [SeminormedAddCommGroup E]
    {u : ℕ → E} {ψ φ : ℕ → ℕ} (hnorm : ∀ k : ℕ, (k : ℝ) ≤ ‖u (ψ k)‖) (hφ : StrictMono φ) :
    ¬ Bornology.IsBounded (Set.range (u ∘ (ψ ∘ φ))) := by
  intro hbdd
  obtain ⟨B, hB⟩ := (isBounded_iff_forall_norm_le (E := E)).mp hbdd
  obtain ⟨m, hm⟩ := exists_nat_gt B
  have h1 : (m : ℝ) ≤ (φ m : ℝ) := Nat.cast_le.mpr (hφ.id_le m)
  have h2 : (φ m : ℝ) ≤ ‖u (ψ (φ m))‖ := hnorm (φ m)
  have h3 : ‖u (ψ (φ m))‖ ≤ B := hB _ ⟨m, rfl⟩
  linarith

/-- On any Penner polyhedral cone `cellA` where `T` is admissible relative to `refPt`, along any
sequence `u : ℕ → V → ℝ` satisfying `SatisfiesKourimskaConvention cellA u vStar`, in every
triangle dart `d : T.G.D` at least two of the three corner difference sequences
`n ↦ u n (T.vertEquiv (triCornerVert T.G d i)) - u n vStar` converge in `ℝ`. -/
theorem kourimska_triangle_two_convergent
    {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S}
    {refMetric : PolyhedralMetric S embed} (T : GeodesicTriangulation refMetric)
    {cellA : Set (V → ℝ)} {refPt : V → ℝ}
    (hcone : IsPennerPolyhedralCone cellA)
    (hadm : ∀ {w : V → ℝ}, w ∈ cellA → T.IsAdmissible (w - refPt))
    {u : ℕ → V → ℝ} {vStar : V}
    (hconv : SatisfiesKourimskaConvention cellA u vStar)
    (d : T.G.D) :
    ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧
      (∃ c₁ : ℝ, Tendsto
        (fun n ↦ u n (T.vertEquiv (triCornerVert T.G d i₁)) - u n vStar) atTop (𝓝 c₁)) ∧
      (∃ c₂ : ℝ, Tendsto
        (fun n ↦ u n (T.vertEquiv (triCornerVert T.G d i₂)) - u n vStar) atTop (𝓝 c₂)) := by
  let diff : ℕ → V → ℝ := fun n v ↦ u n v - u n vStar
  have hdiff_mem : ∀ n : ℕ, diff n ∈ cellA := fun n ↦ by
    have heq : diff n = fun v ↦ u n v + (-u n vStar) := by ext v; dsimp [diff]; ring
    rw [heq]
    exact hcone.add_const_mem (hconv.1 n) (-u n vStar)
  let w : ℕ → V → ℝ := fun n ↦ diff n - refPt
  have hw_adm : ∀ n : ℕ, T.IsAdmissible (w n) := fun n ↦ hadm (hdiff_mem n)
  have hw_dich : ∀ v : V, (∃ c : ℝ, Tendsto (fun n ↦ w n v) atTop (𝓝 c)) ∨
      Tendsto (fun n ↦ w n v) atTop atTop := fun v ↦ by
    rcases hconv.2.2.2 v with ⟨c, hc⟩ | hatTop
    · exact Or.inl ⟨c - refPt v, hc.sub_const (refPt v)⟩
    · right
      exact (tendsto_atTop_add_const_right atTop (-refPt v) hatTop).congr fun n ↦ by
        dsimp [w, diff]; ring
  have hconv₀ : ∃ v₀ : V, ∃ c₀ : ℝ, Tendsto (fun n ↦ w n v₀) atTop (𝓝 c₀) :=
    ⟨vStar, -refPt vStar, by simp [w, diff]⟩
  obtain ⟨idx, c₁, c₂, hc₁, hc₂⟩ := T.kourimska_face_two_convergent hw_adm hw_dich hconv₀ d
  let v₁ := T.vertEquiv (triCornerVert T.G d (idx + 1))
  let v₂ := T.vertEquiv (triCornerVert T.G d (idx + 2))
  refine ⟨idx + 1, idx + 2, by fin_cases idx <;> decide, ?_, ?_⟩
  · exact ⟨c₁ + refPt v₁, (hc₁.add_const (refPt v₁)).congr fun n ↦ by dsimp [w, diff, v₁]; ring⟩
  · exact ⟨c₂ + refPt v₂, (hc₂.add_const (refPt v₂)).congr fun n ↦ by dsimp [w, diff, v₂]; ring⟩

/-- On any Penner polyhedral cone `cellA` on which `T` is admissible and Delaunay relative to
`refPt`, `energy` agrees up to an additive constant with `T.luoSurfaceEnergy (· - refPt)`, and
`energy` satisfies the topological Gauss–Bonnet shift law, every sequence `u : ℕ → V → ℝ`
satisfying `SatisfiesKourimskaConvention cellA u vStar` admits a convergent sequence `C : ℕ → ℝ`
(`Tendsto C atTop (𝓝 L)`) such that
`energy (u n) = C n + 2π (u n vStar * χ(S) + ∑ v, (u n v - u n vStar))`. -/
theorem kourimska_energy_decomposition
    {S : Type} [TopologicalSpace S] [TauCeti.FiniteCWType S]
    {V : Type*} [Fintype V] {embed : V ↪ S}
    {energy : (V → ℝ) → ℝ} {cellA : Set (V → ℝ)} {refPt : V → ℝ}
    {refMetric : PolyhedralMetric S embed} (T : GeodesicTriangulation refMetric)
    (hcone : IsPennerPolyhedralCone cellA)
    (hcell : ∀ {w : V → ℝ}, w ∈ cellA →
      T.IsAdmissible (w - refPt) ∧
      T.IsDelaunayAt (w - refPt) ∧
      energy w - T.luoSurfaceEnergy (w - refPt) = energy refPt)
    (hshift : ∀ (w : V → ℝ) (c : ℝ),
      energy (fun v ↦ w v + c) = energy w + 2 * Real.pi * (TauCeti.eulerChar S : ℝ) * c)
    {u : ℕ → V → ℝ} {vStar : V}
    (hconv : SatisfiesKourimskaConvention cellA u vStar) :
    ∃ (C : ℕ → ℝ) (L : ℝ),
      Tendsto C atTop (𝓝 L) ∧
      ∀ n : ℕ, energy (u n) =
        C n + 2 * Real.pi *
          (u n vStar * (TauCeti.eulerChar S : ℝ) + ∑ v : V, (u n v - u n vStar)) := by
  let diff : ℕ → V → ℝ := fun n v ↦ u n v - u n vStar
  have hdiff_mem : ∀ n : ℕ, diff n ∈ cellA := fun n ↦ by
    have heq : diff n = fun v ↦ u n v + (-u n vStar) := by ext v; dsimp [diff]; ring
    rw [heq]
    exact hcone.add_const_mem (hconv.1 n) (-u n vStar)
  let w : ℕ → V → ℝ := fun n ↦ diff n - refPt
  have hw_adm : ∀ n : ℕ, T.IsAdmissible (w n) := fun n ↦ (hcell (hdiff_mem n)).1
  have hw_del : ∀ n : ℕ, T.IsDelaunayAt (w n) := fun n ↦ (hcell (hdiff_mem n)).2.1
  have hw_en : ∀ n : ℕ, energy (diff n) - T.luoSurfaceEnergy (w n) = energy refPt :=
    fun n ↦ (hcell (hdiff_mem n)).2.2
  have hw_dich : ∀ v : V, (∃ c : ℝ, Tendsto (fun n ↦ w n v) atTop (𝓝 c)) ∨
      Tendsto (fun n ↦ w n v) atTop atTop := fun v ↦ by
    rcases hconv.2.2.2 v with ⟨c, hc⟩ | hatTop
    · exact Or.inl ⟨c - refPt v, hc.sub_const (refPt v)⟩
    · right
      exact (tendsto_atTop_add_const_right atTop (-refPt v) hatTop).congr fun n ↦ by
        dsimp [w, diff]; ring
  have hconv₀ : ∃ v₀ : V, ∃ c₀ : ℝ, Tendsto (fun n ↦ w n v₀) atTop (𝓝 c₀) :=
    ⟨vStar, -refPt vStar, by simp [w, diff]⟩
  obtain ⟨LF, hLF⟩ :=
    T.kourimska_sum_faceEnergy_tendsto_of_isDelaunayAt hw_adm hw_del hw_dich hconv₀
  let C : ℕ → ℝ := fun n ↦
    energy refPt + (∑ f : T.G.Face, T.faceEnergy f (w n)) - 2 * Real.pi * ∑ v : V, refPt v
  let L : ℝ := energy refPt + LF - 2 * Real.pi * ∑ v : V, refPt v
  have hC : Tendsto C atTop (𝓝 L) :=
    (hLF.const_add (energy refPt)).sub_const (2 * Real.pi * ∑ v : V, refPt v)
  refine ⟨C, L, hC, fun n ↦ ?_⟩
  have hshift_n := hshift (diff n) (u n vStar)
  have hdiff_add : (fun v ↦ diff n v + u n vStar) = u n := by ext v; dsimp [diff]; ring
  rw [hdiff_add] at hshift_n
  have hluo := T.luoSurfaceEnergy_def (w n)
  have hsum_w : (∑ v : V, w n v) = (∑ v : V, diff n v) - ∑ v : V, refPt v := by
    dsimp [w]; rw [Finset.sum_sub_distrib]
  rw [hsum_w] at hluo
  have hen_n := hw_en n
  dsimp only [C, diff] at hshift_n hen_n hluo ⊢
  linarith

/-- Given a finite cover of `V → ℝ` (`[Fintype V] [Nonempty V]`) by Penner polyhedral Delaunay
cones `cell j` on which `energy` agrees up to constants with `(cellTri j).luoSurfaceEnergy` and
satisfies the topological Gauss–Bonnet shift law, every unbounded sequence `u : ℕ → V → ℝ` admits
a strictly monotone subsequence `φ` whose range remains unbounded and satisfies
`SatisfiesKourimskaConvention (cell j) (u ∘ φ) vStar`, two-of-three corner convergence, and the
asymptotic energy decomposition. -/
theorem subsequence_satisfiesKourimskaConvention_of_not_isBounded
    {S : Type} [TopologicalSpace S] [TauCeti.FiniteCWType S]
    {V : Type*} [Fintype V] [Nonempty V] {embed : V ↪ S}
    {energy : (V → ℝ) → ℝ} {k : ℕ} {cell : Fin k → Set (V → ℝ)} {refPt : Fin k → (V → ℝ)}
    {refMetric : Fin k → PolyhedralMetric S embed}
    (cellTri : ∀ j : Fin k, GeodesicTriangulation (refMetric j))
    (hcover : (⋃ j : Fin k, cell j) = Set.univ)
    (hcone : ∀ j : Fin k, IsPennerPolyhedralCone (cell j))
    (hcell : ∀ (j : Fin k) {w : V → ℝ}, w ∈ cell j →
      (cellTri j).IsAdmissible (w - refPt j) ∧
      (cellTri j).IsDelaunayAt (w - refPt j) ∧
      energy w - (cellTri j).luoSurfaceEnergy (w - refPt j) = energy (refPt j))
    (hshift : ∀ (w : V → ℝ) (c : ℝ),
      energy (fun v ↦ w v + c) = energy w + 2 * Real.pi * (TauCeti.eulerChar S : ℝ) * c)
    {u : ℕ → V → ℝ} (hunb : ¬ Bornology.IsBounded (Set.range u)) :
    ∃ (φ : ℕ → ℕ) (vStar : V) (j : Fin k) (C : ℕ → ℝ) (L : ℝ),
      StrictMono φ ∧
      ¬ Bornology.IsBounded (Set.range (u ∘ φ)) ∧
      SatisfiesKourimskaConvention (cell j) (u ∘ φ) vStar ∧
      (∀ d : (cellTri j).G.D, ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧
        (∃ c₁ : ℝ, Tendsto
          (fun m ↦ u (φ m) ((cellTri j).vertEquiv (triCornerVert (cellTri j).G d i₁)) -
            u (φ m) vStar) atTop (𝓝 c₁)) ∧
        (∃ c₂ : ℝ, Tendsto
          (fun m ↦ u (φ m) ((cellTri j).vertEquiv (triCornerVert (cellTri j).G d i₂)) -
            u (φ m) vStar) atTop (𝓝 c₂))) ∧
      Tendsto C atTop (𝓝 L) ∧
      (∀ m : ℕ, energy (u (φ m)) =
        C m + 2 * Real.pi *
          (u (φ m) vStar * (TauCeti.eulerChar S : ℝ) +
            ∑ v : V, (u (φ m) v - u (φ m) vStar))) := by
  obtain ⟨ψ, hψ, hnorm⟩ := exists_strictMono_norm_ge_of_not_isBounded hunb
  obtain ⟨φ₁, vStar, j, C, L, hφ₁, hmem, hmin, htri_u, hd_dich, hface_two, hC, hen⟩ :=
    subsequence_kourimska_energy_decomposition cellTri hcover hcone hcell hshift (fun m ↦ u (ψ m))
  exact ⟨ψ ∘ φ₁, vStar, j, C, L, hψ.comp hφ₁,
    not_isBounded_range_comp_of_norm_ge hnorm hφ₁,
    ⟨hmem, hmin, htri_u, hd_dich⟩, hface_two, hC, hen⟩

/-! ### Part 2: Standard Lean axioms Asymptotic Coercivity Engine and Theorem 4.2 -/

private lemma sum_mul_exp_sub_eq {V : Type*} [Fintype V] (Rbar u : V → ℝ) (α : ℝ) (vStar : V) :
    Real.exp (-α * u vStar) * ∑ v : V, Rbar v * Real.exp (α * u v) =
      ∑ v : V, Rbar v * Real.exp (α * (u v - u vStar)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [show Real.exp (-α * u vStar) * (Rbar v * Real.exp (α * u v)) =
      Rbar v * (Real.exp (-α * u vStar) * Real.exp (α * u v)) by ring,
    ← Real.exp_add]
  congr 2
  ring

private lemma tendsto_energy_atTop_of_mul_eulerChar_bddBelow {V : Type*} [Fintype V]
    {cellA : Set (V → ℝ)} {u : ℕ → V → ℝ} {vStar : V}
    {energy : (V → ℝ) → ℝ} {C : ℕ → ℝ} {L χ : ℝ}
    (hunb : ¬ Bornology.IsBounded (Set.range u))
    (hconv : SatisfiesKourimskaConvention cellA u vStar)
    (hC : Tendsto C atTop (𝓝 L))
    (hen : ∀ n : ℕ, energy (u n) =
      C n + 2 * Real.pi * (u n vStar * χ + ∑ v : V, (u n v - u n vStar)))
    (hχ : χ ≠ 0)
    (hbdd : ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, B ≤ u n vStar * χ) :
    Tendsto (fun n ↦ energy (u n)) atTop atTop := by
  suffices hcore : Tendsto (fun n ↦ u n vStar * χ + ∑ v : V, (u n v - u n vStar)) atTop atTop by
    exact (hC.add_atTop (Tendsto.const_mul_atTop (by positivity) hcore)).congr
      fun n ↦ (hen n).symm
  obtain ⟨B, hB⟩ := hbdd
  by_cases hall : ∀ v : V, ∃ c : ℝ, Tendsto (fun n ↦ u n v - u n vStar) atTop (𝓝 c)
  · choose c hc using hall
    have hprod_top : Tendsto (fun n ↦ u n vStar * χ) atTop atTop := by
      rcases hconv.2.2.1 vStar with ⟨c₀, hc₀⟩ | hatTop | hatBot
      · exfalso
        have hlim : Tendsto u atTop (𝓝 (fun v ↦ c v + c₀)) :=
          tendsto_pi_nhds.mpr fun v ↦
            ((hc v).add hc₀).congr fun n ↦ sub_add_cancel (u n v) (u n vStar)
        exact hunb (Metric.isBounded_range_of_tendsto u hlim)
      · rcases lt_or_gt_of_ne hχ with hχ_neg | hχ_pos
        · exfalso
          have hneg_top : Tendsto (fun n ↦ u n vStar * (-χ)) atTop atTop :=
            hatTop.atTop_mul_const (neg_pos.mpr hχ_neg)
          have hev := ((tendsto_atTop.mp hneg_top) (1 - B)).and hB
          obtain ⟨n, hn1, hn2⟩ := hev.exists
          linarith
        · exact hatTop.atTop_mul_const hχ_pos
      · have hneg_u : Tendsto (fun n ↦ -u n vStar) atTop atTop :=
          tendsto_neg_atBot_atTop.comp hatBot
        rcases lt_or_gt_of_ne hχ with hχ_neg | hχ_pos
        · exact (hneg_u.atTop_mul_const (neg_pos.mpr hχ_neg)).congr fun n ↦ by ring
        · exfalso
          have hneg_top : Tendsto (fun n ↦ (-u n vStar) * χ) atTop atTop :=
            hneg_u.atTop_mul_const hχ_pos
          have hev := ((tendsto_atTop.mp hneg_top) (1 - B)).and hB
          obtain ⟨n, hn1, hn2⟩ := hev.exists
          linarith
    refine tendsto_atTop_mono (fun n ↦ ?_) hprod_top
    have hsum_nn : 0 ≤ ∑ v : V, (u n v - u n vStar) :=
      Finset.sum_nonneg fun v _ ↦ sub_nonneg.mpr (hconv.2.1 n v)
    linarith
  · push Not at hall
    obtain ⟨v₁, hv₁⟩ := hall
    have hv₁_top : Tendsto (fun n ↦ u n v₁ - u n vStar) atTop atTop :=
      (hconv.2.2.2 v₁).resolve_left fun ⟨c, hc⟩ ↦ hv₁ c hc
    have hsum_top : Tendsto (fun n ↦ ∑ v : V, (u n v - u n vStar)) atTop atTop :=
      tendsto_atTop_mono
        (fun n ↦ Finset.single_le_sum (fun v _ ↦ sub_nonneg.mpr (hconv.2.1 n v))
          (Finset.mem_univ v₁))
        hv₁_top
    refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_left atTop B hsum_top)
    filter_upwards [hB] with n hn
    linarith

section ConventionCoercivity

variable {S : Type} [TopologicalSpace S] [TauCeti.FiniteCWType S]
  {V : Type*} [Fintype V] {cellA : Set (V → ℝ)} {u : ℕ → V → ℝ} {vStar : V}
  {energy : (V → ℝ) → ℝ} {C : ℕ → ℝ} {L α : ℝ} {Rbar : V → ℝ}

/-- Standard Lean axioms asymptotic coercivity on `constraintSetA S α Rbar` when `0 < α`: along any
  unbounded
sequence `u : ℕ → V → ℝ` in `constraintSetA S α Rbar` satisfying `SatisfiesKourimskaConvention`
and the asymptotic energy decomposition, `energy (u n)` diverges to `+∞`. -/
theorem tendsto_energy_atTop_of_convention_constraintSetA
    (hα : 0 < α) (huA : ∀ n : ℕ, u n ∈ constraintSetA S α Rbar)
    (hunb : ¬ Bornology.IsBounded (Set.range u))
    (hconv : SatisfiesKourimskaConvention cellA u vStar) (hC : Tendsto C atTop (𝓝 L))
    (hen : ∀ n : ℕ, energy (u n) = C n + 2 * Real.pi *
      (u n vStar * (TauCeti.eulerChar S : ℝ) + ∑ v : V, (u n v - u n vStar))) :
    Tendsto (fun n ↦ energy (u n)) atTop atTop := by
  let χ : ℝ := (TauCeti.eulerChar S : ℝ)
  have hχ : χ < 0 := Int.cast_lt_zero.mpr (eulerChar_neg_of_mem_constraintSetA (huA 0))
  obtain ⟨-, -, hR_le, v₀, hv₀_ne⟩ := mem_constraintSetA.mp (huA 0)
  have hv₀_lt : Rbar v₀ < 0 := lt_of_le_of_ne (hR_le v₀) hv₀_ne
  have h2πχ_neg : 2 * Real.pi * χ < 0 := mul_neg_of_pos_of_neg (by positivity) hχ
  let q : ℝ := Rbar v₀ / (2 * Real.pi * χ)
  have hq_pos : 0 < q := div_pos_of_neg_of_neg hv₀_lt h2πχ_neg
  refine tendsto_energy_atTop_of_mul_eulerChar_bddBelow hunb hconv hC hen hχ.ne
    ⟨(-Real.log q / α) * χ, Eventually.of_forall fun n ↦ ?_⟩
  have hscale_le : 2 * Real.pi * χ * Real.exp (-α * u n vStar) ≤
      ∑ v : V, Rbar v * Real.exp (α * (u n v - u n vStar)) := by
    have hm := mul_le_mul_of_nonneg_left (mem_constraintSetA.mp (huA n)).2.1
      (Real.exp_pos (-α * u n vStar)).le
    rw [sum_mul_exp_sub_eq] at hm; linarith
  have hsum_le_v₀ : ∑ v : V, Rbar v * Real.exp (α * (u n v - u n vStar)) ≤ Rbar v₀ := by
    have hsingle : -Rbar v₀ * Real.exp (α * (u n v₀ - u n vStar)) ≤
        ∑ v : V, -(Rbar v * Real.exp (α * (u n v - u n vStar))) := by
      rw [show -Rbar v₀ * Real.exp (α * (u n v₀ - u n vStar)) =
        -(Rbar v₀ * Real.exp (α * (u n v₀ - u n vStar))) by ring]
      exact Finset.single_le_sum
        (f := fun v : V ↦ -(Rbar v * Real.exp (α * (u n v - u n vStar))))
        (fun v _ ↦ neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hR_le v) (Real.exp_pos _).le))
        (Finset.mem_univ v₀)
    rw [Finset.sum_neg_distrib] at hsingle
    nlinarith [Real.one_le_exp (mul_nonneg hα.le (sub_nonneg.mpr (hconv.2.1 n v₀)))]
  have hq_le_exp : q ≤ Real.exp (-α * u n vStar) := by
    nlinarith [hscale_le.trans hsum_le_v₀, mul_div_cancel₀ (Rbar v₀) h2πχ_neg.ne]
  have hlog_le : Real.log q ≤ -α * u n vStar := (Real.log_le_iff_le_exp hq_pos).mpr hq_le_exp
  exact mul_le_mul_of_nonpos_right ((le_div_iff₀ hα).mpr (by linarith)) hχ.le

/-- Standard Lean axioms asymptotic coercivity on `constraintSetB S α Rbar` when `α < 0`: along any
  unbounded
sequence `u : ℕ → V → ℝ` in `constraintSetB S α Rbar` satisfying `SatisfiesKourimskaConvention`
and the asymptotic energy decomposition, `energy (u n)` diverges to `+∞`. -/
theorem tendsto_energy_atTop_of_convention_constraintSetB
    (hα : α < 0) (huB : ∀ n : ℕ, u n ∈ constraintSetB S α Rbar)
    (hunb : ¬ Bornology.IsBounded (Set.range u))
    (hconv : SatisfiesKourimskaConvention cellA u vStar) (hC : Tendsto C atTop (𝓝 L))
    (hen : ∀ n : ℕ, energy (u n) = C n + 2 * Real.pi *
      (u n vStar * (TauCeti.eulerChar S : ℝ) + ∑ v : V, (u n v - u n vStar))) :
    Tendsto (fun n ↦ energy (u n)) atTop atTop := by
  let χ : ℝ := (TauCeti.eulerChar S : ℝ)
  have hχ : 0 < χ := Int.cast_pos.mpr (eulerChar_pos_of_mem_constraintSetB (huB 0))
  have hR_pos : ∀ v : V, 0 < Rbar v := (mem_constraintSetB.mp (huB 0)).2.2
  have h2πχ_pos : 0 < 2 * Real.pi * χ := by positivity
  let q : ℝ := Rbar vStar / (2 * Real.pi * χ)
  have hq_pos : 0 < q := div_pos (hR_pos vStar) h2πχ_pos
  refine tendsto_energy_atTop_of_mul_eulerChar_bddBelow hunb hconv hC hen hχ.ne'
    ⟨(Real.log q / (-α)) * χ, Eventually.of_forall fun n ↦ ?_⟩
  have hscale_le : ∑ v : V, Rbar v * Real.exp (α * (u n v - u n vStar)) ≤
      2 * Real.pi * χ * Real.exp (-α * u n vStar) := by
    have hm := mul_le_mul_of_nonneg_left (mem_constraintSetB.mp (huB n)).2.1
      (Real.exp_pos (-α * u n vStar)).le
    rw [sum_mul_exp_sub_eq] at hm; linarith
  have hvStar_le : Rbar vStar ≤ ∑ v : V, Rbar v * Real.exp (α * (u n v - u n vStar)) := by
    rw [show Rbar vStar = Rbar vStar * Real.exp (α * (u n vStar - u n vStar)) by simp]
    exact Finset.single_le_sum (f := fun v : V ↦ Rbar v * Real.exp (α * (u n v - u n vStar)))
      (fun v _ ↦ mul_nonneg (hR_pos v).le (Real.exp_pos _).le) (Finset.mem_univ vStar)
  have hlog_le : Real.log q ≤ -α * u n vStar :=
    (Real.log_le_iff_le_exp hq_pos).mpr ((div_le_iff₀ h2πχ_pos).mpr (by linarith))
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (neg_pos.mpr hα)).mpr (by linarith)) hχ.le

/-- Standard Lean axioms asymptotic coercivity on `constraintSetC S α Rbar` when `α < 0`: along any
  unbounded
sequence `u : ℕ → V → ℝ` in `constraintSetC S α Rbar` satisfying `SatisfiesKourimskaConvention`
and the asymptotic energy decomposition, `energy (u n)` diverges to `+∞`. -/
theorem tendsto_energy_atTop_of_convention_constraintSetC
    (hα : α < 0) (huC : ∀ n : ℕ, u n ∈ constraintSetC S α Rbar)
    (hunb : ¬ Bornology.IsBounded (Set.range u))
    (hconv : SatisfiesKourimskaConvention cellA u vStar) (hC : Tendsto C atTop (𝓝 L))
    (hen : ∀ n : ℕ, energy (u n) = C n + 2 * Real.pi *
      (u n vStar * (TauCeti.eulerChar S : ℝ) + ∑ v : V, (u n v - u n vStar))) :
    Tendsto (fun n ↦ energy (u n)) atTop atTop := by
  let χ : ℝ := (TauCeti.eulerChar S : ℝ)
  have hχ : χ < 0 := Int.cast_lt_zero.mpr (eulerChar_neg_of_mem_constraintSetC (huC 0))
  have h2πχ_neg : 2 * Real.pi * χ < 0 := mul_neg_of_pos_of_neg (by positivity) hχ
  have hterm_conv : ∀ v : V, ∃ ev : ℝ,
      Tendsto (fun n ↦ Rbar v * Real.exp (α * (u n v - u n vStar))) atTop (𝓝 ev) := fun v ↦ by
    rcases hconv.2.2.2 v with ⟨c, hc⟩ | hatTop
    · exact ⟨Rbar v * Real.exp (α * c),
        (Real.continuous_exp.tendsto (α * c)).comp (hc.const_mul α) |>.const_mul (Rbar v)⟩
    · have hexp0 : Tendsto (fun n ↦ Real.exp (α * (u n v - u n vStar))) atTop (𝓝 0) := by
        have hbot : Tendsto (fun n ↦ α * (u n v - u n vStar)) atTop atBot :=
          (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop (neg_pos.mpr hα) hatTop)).congr
            fun n ↦ by dsimp only [Function.comp_apply]; ring
        exact Real.tendsto_exp_atBot.comp hbot
      exact ⟨0, by simpa using hexp0.const_mul (Rbar v)⟩
  choose ev hev using hterm_conv
  let Sseq : ℕ → ℝ := fun n ↦ ∑ v : V, Rbar v * Real.exp (α * (u n v - u n vStar))
  let Slim : ℝ := ∑ v : V, ev v
  have hS_lim : Tendsto Sseq atTop (𝓝 Slim) := by
    classical
    have hsum : ∀ s : Finset V,
        Tendsto (fun n ↦ ∑ v ∈ s, Rbar v * Real.exp (α * (u n v - u n vStar))) atTop
          (𝓝 (∑ v ∈ s, ev v)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hev a).add ih
    exact hsum Finset.univ
  have hS_le : ∀ n : ℕ, Sseq n ≤ 2 * Real.pi * χ * Real.exp (-α * u n vStar) := fun n ↦ by
    have hm := mul_le_mul_of_nonneg_left (mem_constraintSetC.mp (huC n)).1
      (Real.exp_pos (-α * u n vStar)).le
    rw [sum_mul_exp_sub_eq] at hm; dsimp only [Sseq]; linarith
  have hrhs_neg : ∀ n : ℕ, 2 * Real.pi * χ * Real.exp (-α * u n vStar) < 0 := fun n ↦
    mul_neg_of_neg_of_pos h2πχ_neg (Real.exp_pos _)
  have hSlim_le : Slim ≤ 0 := le_of_tendsto' hS_lim fun n ↦ ((hS_le n).trans_lt (hrhs_neg n)).le
  rcases hSlim_le.eq_or_lt with hSlim0 | hSlim_neg
  · have hrhs_lim : Tendsto (fun n ↦ 2 * Real.pi * χ * Real.exp (-α * u n vStar)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le (hSlim0 ▸ hS_lim) tendsto_const_nhds hS_le
        fun n ↦ (hrhs_neg n).le
    have hexp_lim : Tendsto (fun n ↦ Real.exp (-α * u n vStar)) atTop (𝓝 0) := by
      have hd := hrhs_lim.div_const (2 * Real.pi * χ)
      rw [zero_div] at hd
      exact hd.congr fun n ↦ mul_div_cancel_left₀ _ h2πχ_neg.ne
    refine tendsto_energy_atTop_of_mul_eulerChar_bddBelow hunb hconv hC hen hχ.ne ⟨0, ?_⟩
    filter_upwards [hexp_lim.eventually (isOpen_Iio.mem_nhds zero_lt_one)] with n hn
    have hneg_prod : -α * u n vStar < 0 := Real.exp_lt_one_iff.mp hn
    exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) hχ.le
  · have hπχ_neg : Real.pi * χ < 0 := mul_neg_of_pos_of_neg Real.pi_pos hχ
    let q : ℝ := Slim / (Real.pi * χ)
    have hq_pos : 0 < q := div_pos_of_neg_of_neg hSlim_neg hπχ_neg
    refine tendsto_energy_atTop_of_mul_eulerChar_bddBelow hunb hconv hC hen hχ.ne
      ⟨(Real.log q / (-α)) * χ, ?_⟩
    filter_upwards [hS_lim.eventually (isOpen_Ioi.mem_nhds (by linarith : 2 * Slim < Slim))]
      with n hn
    have hexp_le_q : Real.exp (-α * u n vStar) ≤ q := by
      have h1 : (Real.pi * χ) * q = Slim := mul_div_cancel₀ Slim hπχ_neg.ne
      nlinarith [(le_of_lt hn).trans (hS_le n)]
    have hlog_ge : -α * u n vStar ≤ Real.log q := (Real.le_log_iff_exp_le hq_pos).mpr hexp_le_q
    exact mul_le_mul_of_nonpos_right ((le_div_iff₀ (neg_pos.mpr hα)).mpr (by linarith)) hχ.le

end ConventionCoercivity

section PennerCoverCoercivity

variable {S : Type} [TopologicalSpace S] [TauCeti.FiniteCWType S]
  {V : Type*} [Fintype V] {embed : V ↪ S}
  {energy : (V → ℝ) → ℝ} {k : ℕ} {cell : Fin k → Set (V → ℝ)} {refPt : Fin k → (V → ℝ)}
  {refMetric : Fin k → PolyhedralMetric S embed}

/-- Given a finite cover of `V → ℝ` by Penner polyhedral Delaunay cones `cell j` on which `energy`
agrees up to constants with `(cellTri j).luoSurfaceEnergy` and satisfies the topological
Gauss–Bonnet shift law, if `0 < α` and `u : ℕ → V → ℝ` is an unbounded sequence in
`constraintSetA S α Rbar`, there exists a strictly monotone subsequence `φ` with
`Tendsto (fun m ↦ energy (u (φ m))) atTop atTop`. -/
theorem exists_subseq_energy_tendsto_atTop_constraintSetA
    (cellTri : ∀ j : Fin k, GeodesicTriangulation (refMetric j))
    (hcover : (⋃ j : Fin k, cell j) = Set.univ)
    (hcone : ∀ j : Fin k, IsPennerPolyhedralCone (cell j))
    (hcell : ∀ (j : Fin k) {w : V → ℝ}, w ∈ cell j → (cellTri j).IsAdmissible (w - refPt j) ∧
      (cellTri j).IsDelaunayAt (w - refPt j) ∧
      energy w - (cellTri j).luoSurfaceEnergy (w - refPt j) = energy (refPt j))
    (hshift : ∀ (w : V → ℝ) (c : ℝ),
      energy (fun v ↦ w v + c) = energy w + 2 * Real.pi * (TauCeti.eulerChar S : ℝ) * c)
    {α : ℝ} {Rbar : V → ℝ} {u : ℕ → V → ℝ}
    (hα : 0 < α) (huA : ∀ n : ℕ, u n ∈ constraintSetA S α Rbar)
    (hunb : ¬ Bornology.IsBounded (Set.range u)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun m ↦ energy (u (φ m))) atTop atTop := by
  let _ : Nonempty V := nonempty_of_mem_constraintSetA (huA 0)
  obtain ⟨φ, vStar, _, C, L, hφ, hunb_φ, hconv, -, hC, hen⟩ :=
    subsequence_satisfiesKourimskaConvention_of_not_isBounded cellTri hcover hcone hcell hshift hunb
  exact ⟨φ, hφ, tendsto_energy_atTop_of_convention_constraintSetA hα (fun m ↦ huA (φ m))
    hunb_φ hconv hC hen⟩

/-- Given a finite cover of `V → ℝ` by Penner polyhedral Delaunay cones `cell j` on which `energy`
agrees up to constants with `(cellTri j).luoSurfaceEnergy` and satisfies the topological
Gauss–Bonnet shift law, if `α < 0` and `u : ℕ → V → ℝ` is an unbounded sequence in
`constraintSetB S α Rbar`, there exists a strictly monotone subsequence `φ` with
`Tendsto (fun m ↦ energy (u (φ m))) atTop atTop`. -/
theorem exists_subseq_energy_tendsto_atTop_constraintSetB
    (cellTri : ∀ j : Fin k, GeodesicTriangulation (refMetric j))
    (hcover : (⋃ j : Fin k, cell j) = Set.univ)
    (hcone : ∀ j : Fin k, IsPennerPolyhedralCone (cell j))
    (hcell : ∀ (j : Fin k) {w : V → ℝ}, w ∈ cell j → (cellTri j).IsAdmissible (w - refPt j) ∧
      (cellTri j).IsDelaunayAt (w - refPt j) ∧
      energy w - (cellTri j).luoSurfaceEnergy (w - refPt j) = energy (refPt j))
    (hshift : ∀ (w : V → ℝ) (c : ℝ),
      energy (fun v ↦ w v + c) = energy w + 2 * Real.pi * (TauCeti.eulerChar S : ℝ) * c)
    {α : ℝ} {Rbar : V → ℝ} {u : ℕ → V → ℝ}
    (hα : α < 0) (huB : ∀ n : ℕ, u n ∈ constraintSetB S α Rbar)
    (hunb : ¬ Bornology.IsBounded (Set.range u)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun m ↦ energy (u (φ m))) atTop atTop := by
  let _ : Nonempty V := nonempty_of_mem_constraintSetB (huB 0)
  obtain ⟨φ, vStar, _, C, L, hφ, hunb_φ, hconv, -, hC, hen⟩ :=
    subsequence_satisfiesKourimskaConvention_of_not_isBounded cellTri hcover hcone hcell hshift hunb
  exact ⟨φ, hφ, tendsto_energy_atTop_of_convention_constraintSetB hα (fun m ↦ huB (φ m))
    hunb_φ hconv hC hen⟩

/-- Given a finite cover of `V → ℝ` by Penner polyhedral Delaunay cones `cell j` on which `energy`
agrees up to constants with `(cellTri j).luoSurfaceEnergy` and satisfies the topological
Gauss–Bonnet shift law, if `α < 0` and `u : ℕ → V → ℝ` is an unbounded sequence in
`constraintSetC S α Rbar`, there exists a strictly monotone subsequence `φ` with
`Tendsto (fun m ↦ energy (u (φ m))) atTop atTop`. -/
theorem exists_subseq_energy_tendsto_atTop_constraintSetC
    (cellTri : ∀ j : Fin k, GeodesicTriangulation (refMetric j))
    (hcover : (⋃ j : Fin k, cell j) = Set.univ)
    (hcone : ∀ j : Fin k, IsPennerPolyhedralCone (cell j))
    (hcell : ∀ (j : Fin k) {w : V → ℝ}, w ∈ cell j → (cellTri j).IsAdmissible (w - refPt j) ∧
      (cellTri j).IsDelaunayAt (w - refPt j) ∧
      energy w - (cellTri j).luoSurfaceEnergy (w - refPt j) = energy (refPt j))
    (hshift : ∀ (w : V → ℝ) (c : ℝ),
      energy (fun v ↦ w v + c) = energy w + 2 * Real.pi * (TauCeti.eulerChar S : ℝ) * c)
    {α : ℝ} {Rbar : V → ℝ} {u : ℕ → V → ℝ}
    (hα : α < 0) (huC : ∀ n : ℕ, u n ∈ constraintSetC S α Rbar)
    (hunb : ¬ Bornology.IsBounded (Set.range u)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun m ↦ energy (u (φ m))) atTop atTop := by
  let _ : Nonempty V := nonempty_of_mem_constraintSetC (huC 0)
  obtain ⟨φ, vStar, _, C, L, hφ, hunb_φ, hconv, -, hC, hen⟩ :=
    subsequence_satisfiesKourimskaConvention_of_not_isBounded cellTri hcover hcone hcell hshift hunb
  exact ⟨φ, hφ, tendsto_energy_atTop_of_convention_constraintSetC hα (fun m ↦ huC (φ m))
    hunb_φ hconv hC hen⟩

/-- Unified three-branch asymptotic coercivity theorem for any Penner-cone cover and potential
`energy`: whenever `u : ℕ → V → ℝ` is unbounded and satisfies
`(0 < α ∧ ∀ n, u n ∈ constraintSetA S α Rbar) ∨ (α < 0 ∧ ∀ n, u n ∈ constraintSetB S α Rbar) ∨
(α < 0 ∧ ∀ n, u n ∈ constraintSetC S α Rbar)`, there exists a strictly monotone subsequence `φ`
such that `Tendsto (fun m ↦ energy (u (φ m))) atTop atTop`. -/
theorem exists_subseq_energy_tendsto_atTop_of_pennerCover
    (cellTri : ∀ j : Fin k, GeodesicTriangulation (refMetric j))
    (hcover : (⋃ j : Fin k, cell j) = Set.univ)
    (hcone : ∀ j : Fin k, IsPennerPolyhedralCone (cell j))
    (hcell : ∀ (j : Fin k) {w : V → ℝ}, w ∈ cell j → (cellTri j).IsAdmissible (w - refPt j) ∧
      (cellTri j).IsDelaunayAt (w - refPt j) ∧
      energy w - (cellTri j).luoSurfaceEnergy (w - refPt j) = energy (refPt j))
    (hshift : ∀ (w : V → ℝ) (c : ℝ),
      energy (fun v ↦ w v + c) = energy w + 2 * Real.pi * (TauCeti.eulerChar S : ℝ) * c)
    {α : ℝ} {Rbar : V → ℝ} {u : ℕ → V → ℝ}
    (hunb : ¬ Bornology.IsBounded (Set.range u))
    (hcases : (0 < α ∧ ∀ n : ℕ, u n ∈ constraintSetA S α Rbar) ∨
      (α < 0 ∧ ∀ n : ℕ, u n ∈ constraintSetB S α Rbar) ∨
      (α < 0 ∧ ∀ n : ℕ, u n ∈ constraintSetC S α Rbar)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun m ↦ energy (u (φ m))) atTop atTop := by
  rcases hcases with ⟨hα, huA⟩ | ⟨hα, huB⟩ | ⟨hα, huC⟩
  · exact exists_subseq_energy_tendsto_atTop_constraintSetA cellTri hcover hcone hcell hshift hα
      huA hunb
  · exact exists_subseq_energy_tendsto_atTop_constraintSetB cellTri hcover hcone hcell hshift hα
      huB hunb
  · exact exists_subseq_energy_tendsto_atTop_constraintSetC cellTri hcover hcone hcell hshift hα
      huC hunb

end PennerCoverCoercivity

/-- On a compact, Hausdorff, connected marked surface `(S, embed)` of finite CW type with a
polyhedral metric `g` admitting a geodesic triangulation, the Gu–Luo–Sun–Wu global $C^2$ convex
variational potential `energy` (whose gradient is discrete Gaussian curvature across the discrete
conformal parameterization `metricAt`) satisfies asymptotic subsequence coercivity
`Tendsto (fun m ↦ energy (u (φ m))) atTop atTop` along every unbounded sequence `u : ℕ → V → ℝ` in
`constraintSetA S α Rbar` (`0 < α`), `constraintSetB S α Rbar` (`α < 0`), or
`constraintSetC S α Rbar` (`α < 0`). -/
theorem glsw_exists_subseq_energy_tendsto_atTop
    {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
    [TauCeti.FiniteCWType S] {V : Type*} [Fintype V] [Nonempty V] {embed : V ↪ S}
    (g : PolyhedralMetric S embed) (htri : Nonempty (GeodesicTriangulation g)) :
    ∃ (metricAt : (V → ℝ) → PolyhedralMetric S embed) (energy : (V → ℝ) → ℝ),
      metricAt 0 = g ∧
      (∀ w : V → ℝ, IsDiscreteConformal g (metricAt w)) ∧
      (∀ g' : PolyhedralMetric S embed, IsDiscreteConformal g g' →
        ∃! w : V → ℝ, IsMarkedIsometric g' (metricAt w)) ∧
      (∀ (w : V → ℝ) (c : ℝ),
        IsMarkedIsometric (metricAt (fun v ↦ w v + c))
          ((metricAt w).scale (Real.exp c) (Real.exp_pos c))) ∧
      ContDiff ℝ 2 energy ∧
      ConvexOn ℝ Set.univ energy ∧
      StrictConvexOn ℝ {w : V → ℝ | ∑ v : V, w v = 0} energy ∧
      energy 0 = 0 ∧
      (∀ w : V → ℝ, HasFDerivAt energy
        (∑ v : V, (metricAt w).vertexCurvature v •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v) w) ∧
      (∀ (w : V → ℝ) (c : ℝ),
        energy (fun v ↦ w v + c) =
          energy w + 2 * Real.pi * (TauCeti.eulerChar S : ℝ) * c) ∧
      (∀ {α : ℝ} {Rbar : V → ℝ} {u : ℕ → V → ℝ},
        ¬ Bornology.IsBounded (Set.range u) →
        ((0 < α ∧ ∀ n : ℕ, u n ∈ constraintSetA S α Rbar) ∨
          (α < 0 ∧ ∀ n : ℕ, u n ∈ constraintSetB S α Rbar) ∨
          (α < 0 ∧ ∀ n : ℕ, u n ∈ constraintSetC S α Rbar)) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun m ↦ energy (u (φ m))) atTop atTop) := by
  obtain ⟨metricAt, energy, k, cell, refPt, cellTri, h0, hdc, hparam, hscale, _, hcover, _, _,
    hcone, _, hcell, _, hc2, hconv, hsconv, he0, hfderiv, hshift, _⟩ :=
    glsw_discrete_uniformization_variational g htri
  refine ⟨metricAt, energy, h0, fun w ↦ (hdc w).1, hparam, hscale, hc2, hconv, hsconv, he0,
    hfderiv, hshift, fun hunb hcases ↦ ?_⟩
  exact exists_subseq_energy_tendsto_atTop_of_pennerCover cellTri hcover hcone
    (fun j _ hw ↦ ⟨(hcell j hw).1, (hcell j hw).2.1, (hcell j hw).2.2.2⟩) hshift hunb hcases

/-! ### Part 3: Uniqueness of Prescribed α-Curvature when $\alpha \overline{R} \le 0$ -/

private lemma fderiv_sub_le_of_convexOn_univ {V : Type*} [Finite V] {E : (V → ℝ) → ℝ}
    (hconv : ConvexOn ℝ Set.univ E) {L : (V → ℝ) →L[ℝ] ℝ} {u₁ u₂ : V → ℝ}
    (hu₁ : HasFDerivAt E L u₁) :
    L (u₂ - u₁) ≤ E u₂ - E u₁ := by
  cases nonempty_fintype V
  let γ : ℝ → (V → ℝ) := fun t ↦ u₁ + t • (u₂ - u₁)
  have hγ : HasDerivAt γ (u₂ - u₁) 0 := by
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 0 := hasDerivAt_id (0 : ℝ)
    simpa [γ] using (hid.smul_const (u₂ - u₁)).const_add u₁
  have hγ0 : γ 0 = u₁ := by simp [γ]
  have hd := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (0 : ℝ) (hγ0 ▸ hu₁) hγ
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (E (γ t) - E u₁)) (𝓝[>] 0) (𝓝 (L (u₂ - u₁))) := by
    simpa [Function.comp_apply, hγ0, smul_eq_mul] using hd.tendsto_slope_zero_right
  have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (E (γ t) - E u₁) ≤ E u₂ - E u₁ := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
    have hseg : (1 - t) • u₁ + t • u₂ = γ t := by ext v; simp [γ]; ring
    have hc := hconv.2 (Set.mem_univ u₁) (Set.mem_univ u₂) ht1 ht0.le (by ring)
    rw [hseg] at hc
    rw [inv_mul_le_iff₀ ht0]
    simp only [smul_eq_mul] at hc
    linarith
  exact le_of_tendsto hslope hle_ev

private lemma sub_fderiv_nonneg_of_convexOn_univ {V : Type*} [Finite V] {E : (V → ℝ) → ℝ}
    (hconv : ConvexOn ℝ Set.univ E) {L₁ L₂ : (V → ℝ) →L[ℝ] ℝ} {u₁ u₂ : V → ℝ}
    (hu₁ : HasFDerivAt E L₁ u₁) (hu₂ : HasFDerivAt E L₂ u₂) :
    0 ≤ (L₂ - L₁) (u₂ - u₁) := by
  have h1 := fderiv_sub_le_of_convexOn_univ hconv (u₂ := u₂) hu₁
  have h2 := fderiv_sub_le_of_convexOn_univ hconv (u₂ := u₁) hu₂
  have hmap : L₂ (u₁ - u₂) = -L₂ (u₂ - u₁) := by
    rw [show u₁ - u₂ = -(u₂ - u₁) by abel, map_neg]
  rw [sub_apply]
  linarith

private lemma mul_exp_sub_mul_sub_nonpos_of_mul_nonpos {α r : ℝ} (hαr : α * r ≤ 0) (x₁ x₂ : ℝ) :
    r * (Real.exp (α * x₂) - Real.exp (α * x₁)) * (x₂ - x₁) ≤ 0 := by
  rcases lt_trichotomy α 0 with hα_neg | rfl | hα_pos
  · have hr : 0 ≤ r := by nlinarith
    rcases le_total x₁ x₂ with hx | hx
    · have hexp : Real.exp (α * x₂) - Real.exp (α * x₁) ≤ 0 :=
        sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith))
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hr hexp)
        (sub_nonneg.mpr hx)
    · have hexp : 0 ≤ Real.exp (α * x₂) - Real.exp (α * x₁) :=
        sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr hexp) (sub_nonpos.mpr hx)
  · simp
  · have hr : r ≤ 0 := by nlinarith
    rcases le_total x₁ x₂ with hx | hx
    · have hexp : 0 ≤ Real.exp (α * x₂) - Real.exp (α * x₁) :=
        sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hr hexp)
        (sub_nonneg.mpr hx)
    · have hexp : Real.exp (α * x₂) - Real.exp (α * x₁) ≤ 0 :=
        sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith))
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos hr hexp)
        (sub_nonpos.mpr hx)

section AlphaCurvatureUniqueness

variable {S : Type} [TopologicalSpace S] {V : Type*} [Fintype V] {embed : V ↪ S}
  {metricAt : (V → ℝ) → PolyhedralMetric S embed} {E : (V → ℝ) → ℝ} {a : ℝ}

private lemma alphaCurvature_term_eq_zero_of_nonpos
    (hconv : ConvexOn ℝ Set.univ E)
    (hfderiv : ∀ w : V → ℝ, HasFDerivAt E
      (∑ v : V, (metricAt w).vertexCurvature v •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v) w)
    {α : ℝ} {Rbar u₁ u₂ : V → ℝ} (hsign : ∀ v : V, α * Rbar v ≤ 0)
    (hR₁ : alphaCurvature (metricAt u₁) α u₁ = Rbar)
    (hR₂ : alphaCurvature (metricAt u₂) α u₂ = Rbar) :
    ∀ v : V, Rbar v * (Real.exp (α * u₂ v) - Real.exp (α * u₁ v)) * (u₂ v - u₁ v) = 0 := by
  have hK₁ := (alphaCurvature_eq_iff (metricAt u₁) α u₁ Rbar).mp hR₁
  have hK₂ := (alphaCurvature_eq_iff (metricAt u₂) α u₂ Rbar).mp hR₂
  have hmono := sub_fderiv_nonneg_of_convexOn_univ hconv (hfderiv u₁) (hfderiv u₂)
  simp only [sub_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.sub_apply,
    smul_eq_mul, ← Finset.sum_sub_distrib] at hmono
  have hsum_eq :
      (∑ v : V, ((metricAt u₂).vertexCurvature v * (u₂ v - u₁ v) -
        (metricAt u₁).vertexCurvature v * (u₂ v - u₁ v))) =
      ∑ v : V, Rbar v * (Real.exp (α * u₂ v) - Real.exp (α * u₁ v)) * (u₂ v - u₁ v) :=
    Finset.sum_congr rfl fun v _ ↦ by rw [hK₁ v, hK₂ v]; ring
  rw [hsum_eq] at hmono
  have hterm_le : ∀ v : V,
      Rbar v * (Real.exp (α * u₂ v) - Real.exp (α * u₁ v)) * (u₂ v - u₁ v) ≤ 0 := fun v ↦
    mul_exp_sub_mul_sub_nonpos_of_mul_nonpos (hsign v) (u₁ v) (u₂ v)
  have hsum_zero :
      ∑ v : V, -(Rbar v * (Real.exp (α * u₂ v) - Real.exp (α * u₁ v)) * (u₂ v - u₁ v)) = 0 := by
    rw [Finset.sum_neg_distrib]
    linarith [Finset.sum_nonpos fun v (_ : v ∈ Finset.univ) ↦ hterm_le v]
  intro v
  exact neg_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    fun w _ ↦ neg_nonneg.mpr (hterm_le w)).mp hsum_zero v (Finset.mem_univ v))

/-- Standard Lean axioms coordinate shift-uniqueness of prescribed combinatorial `α`-curvature when
`∀ v : V, α * Rbar v ≤ 0`: for any convex potential `E` on `V → ℝ` (`[Fintype V] [Nonempty V]`)
strictly convex on `{w | ∑ v, w v = 0}`, satisfying a uniform additive shift law, and having
gradient `(metricAt w).vertexCurvature`, any two conformal factors `u₁, u₂` realizing
`alphaCurvature (metricAt u) α u = Rbar` differ by a uniform additive constant. -/
theorem eq_add_const_of_alphaCurvature_eq_of_nonpos [Nonempty V]
    (hconv : ConvexOn ℝ Set.univ E)
    (hsconv : StrictConvexOn ℝ {w : V → ℝ | ∑ v : V, w v = 0} E)
    (hshift : ∀ (w : V → ℝ) (c : ℝ), E (fun v ↦ w v + c) = E w + a * c)
    (hfderiv : ∀ w : V → ℝ, HasFDerivAt E
      (∑ v : V, (metricAt w).vertexCurvature v •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v) w)
    {α : ℝ} {Rbar u₁ u₂ : V → ℝ} (hsign : ∀ v : V, α * Rbar v ≤ 0)
    (hR₁ : alphaCurvature (metricAt u₁) α u₁ = Rbar)
    (hR₂ : alphaCurvature (metricAt u₂) α u₂ = Rbar) :
    ∃ c : ℝ, u₂ = fun v ↦ u₁ v + c := by
  have hzero := alphaCurvature_term_eq_zero_of_nonpos hconv hfderiv hsign hR₁ hR₂
  have hK₁ := (alphaCurvature_eq_iff (metricAt u₁) α u₁ Rbar).mp hR₁
  have hK₂ := (alphaCurvature_eq_iff (metricAt u₂) α u₂ Rbar).mp hR₂
  have hK_eq : (metricAt u₁).vertexCurvature = (metricAt u₂).vertexCurvature := by
    ext v; rw [hK₁ v, hK₂ v]
    rcases mul_eq_zero.mp (hzero v) with hleft | hsub
    · linarith [show Rbar v * Real.exp (α * u₂ v) - Rbar v * Real.exp (α * u₁ v) =
        Rbar v * (Real.exp (α * u₂ v) - Real.exp (α * u₁ v)) by ring]
    · rw [sub_eq_zero.mp hsub]
  exact eq_add_const_of_hasFDerivAt_eq_of_strictConvexOn_zeroMean hconv hsconv hshift
    (hfderiv u₁) (hK_eq ▸ hfderiv u₂)

/-- Standard Lean axioms strict coordinate uniqueness of prescribed combinatorial `α`-curvature when
`∀ v : V, α * Rbar v ≤ 0` and `∃ v₀ : V, α * Rbar v₀ < 0`: under the hypotheses of
`eq_add_const_of_alphaCurvature_eq_of_nonpos`, any two conformal factors `u₁, u₂` realizing
`alphaCurvature (metricAt u) α u = Rbar` are strictly equal (`u₁ = u₂`). -/
theorem eq_of_alphaCurvature_eq_of_nonpos_of_exists_neg
    (hconv : ConvexOn ℝ Set.univ E)
    (hsconv : StrictConvexOn ℝ {w : V → ℝ | ∑ v : V, w v = 0} E)
    (hshift : ∀ (w : V → ℝ) (c : ℝ), E (fun v ↦ w v + c) = E w + a * c)
    (hfderiv : ∀ w : V → ℝ, HasFDerivAt E
      (∑ v : V, (metricAt w).vertexCurvature v •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v) w)
    {α : ℝ} {Rbar u₁ u₂ : V → ℝ} (hsign : ∀ v : V, α * Rbar v ≤ 0)
    (hneg : ∃ v₀ : V, α * Rbar v₀ < 0)
    (hR₁ : alphaCurvature (metricAt u₁) α u₁ = Rbar)
    (hR₂ : alphaCurvature (metricAt u₂) α u₂ = Rbar) :
    u₁ = u₂ := by
  obtain ⟨v₀, hv₀⟩ := hneg
  let _ : Nonempty V := ⟨v₀⟩
  obtain ⟨c, hc⟩ := eq_add_const_of_alphaCurvature_eq_of_nonpos hconv hsconv hshift hfderiv hsign
    hR₁ hR₂
  have hzero := alphaCurvature_term_eq_zero_of_nonpos hconv hfderiv hsign hR₁ hR₂ v₀
  have hα_ne : α ≠ 0 := fun h0 ↦ by simp [h0] at hv₀
  have hR_ne : Rbar v₀ ≠ 0 := fun h0 ↦ by simp [h0] at hv₀
  have hv₀_eq : u₂ v₀ = u₁ v₀ := by
    rcases mul_eq_zero.mp hzero with hleft | hsub
    · exact mul_left_cancel₀ hα_ne (Real.exp_injective
        (sub_eq_zero.mp ((mul_eq_zero.mp hleft).resolve_left hR_ne)))
    · exact sub_eq_zero.mp hsub
  have hc0 : c = 0 := by linarith [congrFun hc v₀]
  ext v; linarith [congrFun hc v]

/-- Standard Lean axioms metric-level uniqueness up to positive scaling when `∀ v : V, α * Rbar v ≤
  0`: if
`g₁, g₂` are marked-isometric to `metricAt u₁, metricAt u₂` and have combinatorial `α`-curvature
`Rbar`, then `g₂` is marked-isometric to `g₁.scale c hc` for some `c > 0`. -/
theorem isMarkedIsometric_scale_of_alphaCurvature_eq_of_nonpos [Nonempty V]
    (hscale : ∀ (w : V → ℝ) (c : ℝ), IsMarkedIsometric (metricAt (fun v ↦ w v + c))
      ((metricAt w).scale (Real.exp c) (Real.exp_pos c)))
    (hconv : ConvexOn ℝ Set.univ E)
    (hsconv : StrictConvexOn ℝ {w : V → ℝ | ∑ v : V, w v = 0} E)
    (hshift : ∀ (w : V → ℝ) (c : ℝ), E (fun v ↦ w v + c) = E w + a * c)
    (hfderiv : ∀ w : V → ℝ, HasFDerivAt E
      (∑ v : V, (metricAt w).vertexCurvature v •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v) w)
    {α : ℝ} {Rbar u₁ u₂ : V → ℝ} {g₁ g₂ : PolyhedralMetric S embed}
    (hsign : ∀ v : V, α * Rbar v ≤ 0)
    (hiso₁ : IsMarkedIsometric g₁ (metricAt u₁)) (hiso₂ : IsMarkedIsometric g₂ (metricAt u₂))
    (hR₁ : alphaCurvature g₁ α u₁ = Rbar) (hR₂ : alphaCurvature g₂ α u₂ = Rbar) :
    ∃ (c : ℝ) (hc : 0 < c), IsMarkedIsometric g₂ (g₁.scale c hc) := by
  obtain ⟨t, rfl⟩ := eq_add_const_of_alphaCurvature_eq_of_nonpos hconv hsconv hshift hfderiv hsign
    ((alphaCurvature_eq_of_isMarkedIsometric hiso₁ α u₁).symm.trans hR₁)
    ((alphaCurvature_eq_of_isMarkedIsometric hiso₂ α u₂).symm.trans hR₂)
  exact ⟨Real.exp t, Real.exp_pos t,
    (hiso₂.trans (hscale u₁ t)).trans (IsMarkedIsometric.scale hiso₁.symm (Real.exp_pos t))⟩

/-- Standard Lean axioms strict metric-level uniqueness (`IsMarkedIsometric g₁ g₂`) when
`∀ v : V, α * Rbar v ≤ 0` and `∃ v₀ : V, α * Rbar v₀ < 0`. -/
theorem isMarkedIsometric_of_alphaCurvature_eq_of_nonpos_of_exists_neg
    (hconv : ConvexOn ℝ Set.univ E)
    (hsconv : StrictConvexOn ℝ {w : V → ℝ | ∑ v : V, w v = 0} E)
    (hshift : ∀ (w : V → ℝ) (c : ℝ), E (fun v ↦ w v + c) = E w + a * c)
    (hfderiv : ∀ w : V → ℝ, HasFDerivAt E
      (∑ v : V, (metricAt w).vertexCurvature v •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v) w)
    {α : ℝ} {Rbar u₁ u₂ : V → ℝ} {g₁ g₂ : PolyhedralMetric S embed}
    (hsign : ∀ v : V, α * Rbar v ≤ 0) (hneg : ∃ v₀ : V, α * Rbar v₀ < 0)
    (hiso₁ : IsMarkedIsometric g₁ (metricAt u₁)) (hiso₂ : IsMarkedIsometric g₂ (metricAt u₂))
    (hR₁ : alphaCurvature g₁ α u₁ = Rbar) (hR₂ : alphaCurvature g₂ α u₂ = Rbar) :
    IsMarkedIsometric g₁ g₂ := by
  have heq := eq_of_alphaCurvature_eq_of_nonpos_of_exists_neg hconv hsconv hshift hfderiv hsign
    hneg ((alphaCurvature_eq_of_isMarkedIsometric hiso₁ α u₁).symm.trans hR₁)
    ((alphaCurvature_eq_of_isMarkedIsometric hiso₂ α u₂).symm.trans hR₂)
  subst heq
  exact hiso₁.trans hiso₂.symm

end AlphaCurvatureUniqueness

/-- Surface-level coordinate and metric uniqueness of prescribed combinatorial `α`-curvature across
the Gu–Luo–Sun–Wu discrete conformal class when `∀ v : V, α * Rbar v ≤ 0`: any two realizations
agree up to uniform coordinate shift and positive metric rescaling, and when additionally
`∃ v₀ : V, α * Rbar v₀ < 0` they have strictly equal conformal factors (`u₁ = u₂`) and are
marked-isometric (`IsMarkedIsometric g₁ g₂`) without rescaling. -/
theorem glsw_alphaCurvature_uniqueness
    {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
    [TauCeti.FiniteCWType S] {V : Type*} [Finite V] [Nonempty V] {embed : V ↪ S}
    (g : PolyhedralMetric S embed) (htri : Nonempty (GeodesicTriangulation g)) :
    ∃ metricAt : (V → ℝ) → PolyhedralMetric S embed,
      metricAt 0 = g ∧
      (∀ u : V → ℝ, IsDiscreteConformal g (metricAt u)) ∧
      (∀ g' : PolyhedralMetric S embed, IsDiscreteConformal g g' →
        ∃! u : V → ℝ, IsMarkedIsometric g' (metricAt u)) ∧
      (∀ (u : V → ℝ) (c : ℝ),
        IsMarkedIsometric (metricAt (fun v ↦ u v + c))
          ((metricAt u).scale (Real.exp c) (Real.exp_pos c))) ∧
      (∀ {α : ℝ} {Rbar u₁ u₂ : V → ℝ}, (∀ v : V, α * Rbar v ≤ 0) →
        alphaCurvature (metricAt u₁) α u₁ = Rbar →
        alphaCurvature (metricAt u₂) α u₂ = Rbar →
        ∃ c : ℝ, u₂ = fun v ↦ u₁ v + c) ∧
      (∀ {α : ℝ} {Rbar u₁ u₂ : V → ℝ},
        (∀ v : V, α * Rbar v ≤ 0) → (∃ v₀ : V, α * Rbar v₀ < 0) →
        alphaCurvature (metricAt u₁) α u₁ = Rbar →
        alphaCurvature (metricAt u₂) α u₂ = Rbar →
        u₁ = u₂) ∧
      (∀ {α : ℝ} {Rbar u₁ u₂ : V → ℝ} {g₁ g₂ : PolyhedralMetric S embed},
        (∀ v : V, α * Rbar v ≤ 0) →
        IsMarkedIsometric g₁ (metricAt u₁) → IsMarkedIsometric g₂ (metricAt u₂) →
        alphaCurvature g₁ α u₁ = Rbar → alphaCurvature g₂ α u₂ = Rbar →
        ∃ (c : ℝ) (hc : 0 < c), IsMarkedIsometric g₂ (g₁.scale c hc)) ∧
      (∀ {α : ℝ} {Rbar u₁ u₂ : V → ℝ} {g₁ g₂ : PolyhedralMetric S embed},
        (∀ v : V, α * Rbar v ≤ 0) → (∃ v₀ : V, α * Rbar v₀ < 0) →
        IsMarkedIsometric g₁ (metricAt u₁) → IsMarkedIsometric g₂ (metricAt u₂) →
        alphaCurvature g₁ α u₁ = Rbar → alphaCurvature g₂ α u₂ = Rbar →
        IsMarkedIsometric g₁ g₂) := by
  cases nonempty_fintype V
  obtain ⟨metricAt, energy, _, _, _, _, h0, hdc, hparam, hscale, _, _, _, _, _, _, _, _, _,
    hconv, hsconv, _, hfderiv, hshift, _⟩ := glsw_discrete_uniformization_variational g htri
  exact ⟨metricAt, h0, fun u ↦ (hdc u).1, hparam, hscale,
    fun hsign hR₁ hR₂ ↦
      eq_add_const_of_alphaCurvature_eq_of_nonpos hconv hsconv hshift hfderiv hsign hR₁ hR₂,
    fun hsign hneg hR₁ hR₂ ↦
      eq_of_alphaCurvature_eq_of_nonpos_of_exists_neg hconv hsconv hshift hfderiv hsign hneg
        hR₁ hR₂,
    fun hsign hiso₁ hiso₂ hR₁ hR₂ ↦
      isMarkedIsometric_scale_of_alphaCurvature_eq_of_nonpos hscale hconv hsconv hshift hfderiv
        hsign hiso₁ hiso₂ hR₁ hR₂,
    fun hsign hneg hiso₁ hiso₂ hR₁ hR₂ ↦
      isMarkedIsometric_of_alphaCurvature_eq_of_nonpos_of_exists_neg hconv hsconv hshift hfderiv
        hsign hneg hiso₁ hiso₂ hR₁ hR₂⟩

end Papers.arxiv_2110_12326

end
