module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxime Bombar, Alain Couvreur, "Right-hand
   side decoding of Gabidulin code and applications", arXiv:2112.07322 (v2),
   https://arxiv.org/abs/2112.07322. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_07322.InterleavedDecoding

/-!
# Formalized Counterexamples for Minor Prose Slips in `arXiv:2112.07322v2`

Formalizes the two counterexamples documented in `README.md#formalization-notes`:
1. `erratum_zero_vector_no_monic_interpolator_lt` (`main.tex:402-404`): for the zero received
   vector $y = 0 \in L^n$, the unique interpolator $Y \in \mathcal{L}_{< n}$ is $Y = 0$, which has
   leading coefficient $0 \neq 1$ and is therefore not monic.
2. `erratum_commonLocatorPolynomial_requires_coInterpolator_when_lt` (`main.tex:567-573`, Lemma 1):
   when $n < m = [L:K]$ (specifically $n = 1 < 2 \le m$, $u = 1$, $t = 1$, $g = (1)$,
   $\mathbf{E} = (1)$, $E_1 = 1$), no nonzero $\Lambda \in \mathcal{L}_{\le 1}$ satisfies
   $E_1 \circ \Lambda \equiv 0 \pmod{X^{q^m} - X}$ without first multiplying $E_1$ on the right by
   the co-interpolator $G \in \mathcal{L}_{\le m - n}$ of Proposition 3.
-/

@[expose] public section

noncomputable section

open TauCeti.OreExtension RankMetric

namespace Papers.arxiv_2112_07322

section Errata

variable (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- **Counterexample 1 (`main.tex:402-404`, Section 2.2)**:
For any $n \in \mathbb{N}$ and any $K$-linearly independent evaluation points $g \in L^n$, the zero
vector $y = 0 \in L^n$ admits no monic interpolator $Y \in \mathcal{L}_{< n}$ (its unique
interpolator in $\mathcal{L}_{< n}$ is $Y = 0$, whose leading coefficient is $0 \neq 1$). -/
theorem erratum_zero_vector_no_monic_interpolator_lt {n : ℕ}
    {g : Fin n → L} (hg : LinearIndependent K g) :
    ¬ ∃ Y : QPoly K L, Y ∈ qPolyLT K L n ∧ IsInterpolator K L g 0 Y ∧ Y.leadingCoeff = 1 := by
  rintro ⟨Y, hY_lt, hY_int, hY_monic⟩
  obtain ⟨_, _, huniq⟩ := exists_unique_interpolator_lt K L hg (0 : Fin n → L)
  have h0_lt : (0 : QPoly K L) ∈ qPolyLT K L n := Submodule.zero_mem _
  have h0_int : IsInterpolator K L g 0 0 := fun i ↦ by simp
  have hY0 : Y = 0 := (huniq Y ⟨hY_lt, hY_int⟩).trans (huniq 0 ⟨h0_lt, h0_int⟩).symm
  simp [hY0] at hY_monic

/-- **Counterexample 2 (`main.tex:567-573`, Lemma 1 when $n < m$)**:
Over any finite extension $L/K$ with $m = [L:K] \ge 2$, take $n = 1 < m$, $u = 1$,
$g = (1) \in L^1$, error matrix $\mathbf{E} = (1) \in \mathcal{M}_{1 \times 1}(L)$ of $K$-rank
$t = 1$, and row interpolator $E_1 = 1 \in \mathcal{L}_{< 1}$. Then no nonzero
$\Lambda \in \mathcal{L}_{\le 1}$ satisfies $\mathrm{ev}(E_1 \circ \Lambda) = 0$
(i.e. $E_1 \circ \Lambda \equiv 0 \pmod{X^{q^m} - X}$); rather, as shown in
`exists_commonLocatorPolynomial_punctured`, one must compose on the right with a co-interpolator
$G \in \mathcal{L}_{\le m - n}$. -/
theorem erratum_commonLocatorPolynomial_requires_coInterpolator_when_lt
    (hm : 2 ≤ Module.finrank K L) :
    let g : Fin 1 → L := fun _ ↦ 1
    let E : Matrix (Fin 1) (Fin 1) L := 1
    let Epoly : Fin 1 → QPoly K L := fun _ ↦ 1
    LinearIndependent K g ∧
      interleavedRankWeight K L E = 1 ∧
      (∀ i : Fin 1, IsInterpolator K L g (E i) (Epoly i)) ∧
      ¬ ∃ Λ : QPoly K L, Λ ≠ 0 ∧ Λ ∈ qPolyLE K L 1 ∧
        ∀ i : Fin 1, evalQPoly K L (Epoly i * Λ) = 0 := by
  have : Fintype L := Module.fintypeOfFintype (Module.finBasis K L)
  let g : Fin 1 → L := fun _ ↦ 1
  let E : Matrix (Fin 1) (Fin 1) L := 1
  let Epoly : Fin 1 → QPoly K L := fun _ ↦ 1
  have hg : LinearIndependent K g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    simpa [g] using hc
  have hE_rk : interleavedRankWeight K L E = 1 := by
    have hsup : (iSup (α := Submodule K (Fin 1 → K)) fun i : Fin 1 ↦ rowSupport K L (E i)) =
        rowSupport K L (E 0) :=
      le_antisymm (iSup_le fun i ↦ by fin_cases i; exact le_rfl)
        (le_iSup (fun i : Fin 1 ↦ rowSupport K L (E i)) 0)
    rw [interleavedRankWeight_def, hsup, ← rankWeight_eq_finrank_rowSupport K L (E 0),
      rankWeight_def, colSupport_def]
    have hrange : Set.range (E 0) = ({1} : Set L) := by
      ext x
      simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i; simpa [E] using hi.symm,
        fun hx ↦ ⟨0, by simp [E, hx]⟩⟩
    rw [hrange, finrank_span_singleton (one_ne_zero : (1 : L) ≠ 0)]
  have hE_int : ∀ i : Fin 1, IsInterpolator K L g (E i) (Epoly i) := by
    intro i j
    fin_cases i
    fin_cases j
    simp only [E, Epoly, g, Matrix.one_apply_eq, map_one]
    rfl
  refine ⟨hg, hE_rk, hE_int, ?_⟩
  rintro ⟨Λ, hΛ_ne, hΛ_le, hEΛ⟩
  have h0 := hEΛ 0
  simp only [one_mul] at h0
  have hker_top : LinearMap.ker (evalQPoly K L Λ) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    simp [h0]
  have hker_dim : Module.finrank K (LinearMap.ker (evalQPoly K L Λ)) = Module.finrank K L := by
    rw [hker_top, finrank_top]
  have hle_deg := finrank_ker_evalQPoly_le K L hΛ_ne
  rw [mem_qPolyLE_iff] at hΛ_le
  omega

end Errata

end Papers.arxiv_2112_07322
