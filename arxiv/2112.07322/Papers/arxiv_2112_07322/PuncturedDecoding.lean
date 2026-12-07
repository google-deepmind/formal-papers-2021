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

public import Papers.arxiv_2112_07322.FullLengthDecoding

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Non-Full-Length Right-Hand Side Decoding of Gabidulin Codes ($n < m$)

Formalizes Section 2.2 of Maxime Bombar and Alain Couvreur, *Right-hand side decoding of
Gabidulin code and applications* (`arXiv:2112.07322v2`):
* `exists_coInterpolator` and `coInterpolator_via_traceAdjoint`: Proposition 3
  (`prop:co-interpolator`), existence and trace-adjoint construction of a $q$-polynomial
  $G \in \mathcal{L}_{\le m - n}$ whose image equals $\mathrm{Span}_K(g_1, \dots, g_n)$.
* `punctured_reformulation_properties`: reformulated decoding equation `(3)`
  (`\eqref{eq:new_decoding_pb}`), proving $Y \circ G = C \circ G + E \circ G$ with
  $\deg_q(C \circ G) < k + m - n$ and $\mathrm{rk}_K(E \circ G) = t$.
* `punctured_right_wb_decoding`: reduction of non-full-length $[n, k]$ decoding to length-$m$,
  dimension-$(k + m - n)$ right-hand side decoding up to $\lfloor \frac{n-k}{2} \rfloor$,
  recovering $C$ via two right Euclidean divisions (by $\Lambda$ and then by $G$).
-/

@[expose] public section

noncomputable section

open TauCeti.OreExtension RankMetric

namespace Papers.arxiv_2112_07322

section Punctured

variable (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- **Proposition 3 (`prop:co-interpolator`, `main.tex:411-414`)**:
Given $K$-linearly independent evaluation points $g = (g_1, \dots, g_n) \in L^n$ with
$n \le m = [L:K]$, there exists a nonzero $q$-polynomial $G \in \mathcal{L}_{\le m - n}$ whose
image equals $\mathrm{Span}_K(g_1, \dots, g_n)$ (`colSupport K L g`). -/
theorem exists_coInterpolator {n : ℕ} {g : Fin n → L} (hg : LinearIndependent K g) :
    ∃ G : QPoly K L, G ≠ 0 ∧ G ∈ qPolyLE K L (Module.finrank K L - n) ∧
      LinearMap.range (evalQPoly K L G) = colSupport K L g := by
  obtain ⟨G, hG_monic, hG_deg, hG_rng⟩ := exists_monic_range_eq_subspace K L (colSupport K L g)
  have hG_ne : G ≠ 0 := fun h0 ↦ by simp [h0] at hG_monic
  have hspan_dim : Module.finrank K (colSupport K L g) = n := by
    rw [colSupport_def, finrank_span_eq_card hg, Fintype.card_fin]
  refine ⟨G, hG_ne, ?_, hG_rng⟩
  rw [mem_qPolyLE_iff, hG_deg, hspan_dim]

/-- Explicit trace-adjoint construction in the proof of Proposition 3 (`main.tex:416-428`):
for $0 < n \le m = [L:K]$, if $G_0 \in \mathcal{L}_{\le m - n}$ has kernel equal to
$V^\perp = (\mathrm{Span}_K(g_1, \dots, g_n))^\perp$ with respect to the trace form, then
$G_1 \coloneqq X^n \circ G_0$ has kernel $V^\perp$ and is supported in $\{n, \dots, m\}$, so its
adjoint $G \coloneqq G_1^\vee$ belongs to $\mathcal{L}_{\le m - n}$ and satisfies
$\mathrm{Im}(\mathrm{ev}(G)) = V$. -/
theorem coInterpolator_via_traceAdjoint {n : ℕ} (hn_pos : 0 < n)
    (hn_le : n ≤ Module.finrank K L) {g : Fin n → L}
    {G₀ : QPoly K L} (hG₀_deg : G₀ ∈ qPolyLE K L (Module.finrank K L - n))
    (hG₀_ker : LinearMap.ker (evalQPoly K L G₀) =
      LinearMap.BilinForm.orthogonal (Algebra.traceForm K L) (colSupport K L g)) :
    let G₁ : QPoly K L := X ^ n * G₀
    let G : QPoly K L := qPolyAdjoint K L G₁
    G ∈ qPolyLE K L (Module.finrank K L - n) ∧
      LinearMap.range (evalQPoly K L G) = colSupport K L g := by
  have : Fintype L := Module.fintypeOfFintype (Module.finBasis K L)
  let m := Module.finrank K L
  let V := colSupport K L g
  let G₁ : QPoly K L := X ^ n * G₀
  let G : QPoly K L := qPolyAdjoint K L G₁
  have hσ_inj : Function.Injective (FiniteField.frobeniusAlgHom K L) :=
    (FiniteField.frobeniusAlgHom K L).injective
  have hG₁_supp : ∀ i, coeff G₁ i ≠ 0 → n ≤ i ∧ i ≤ m := by
    intro i hci
    have hcoeff : ∀ (r : ℕ) (j : ℕ), coeff ((X : QPoly K L) ^ r * G₀) j =
        if r ≤ j then (FiniteField.frobeniusAlgHom K L : L → L)^[r] (coeff G₀ (j - r))
        else 0 := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        intro j
        rw [pow_succ', mul_assoc]
        cases j with
        | zero =>
          rw [coeff_X_mul_zero]
          simp
        | succ j =>
          rw [coeff_X_mul_succ, ih j]
          simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]
          split_ifs with hrj
          · rw [Function.iterate_succ_apply']
            simp
          · simp
    rw [show G₁ = (X : QPoly K L) ^ n * G₀ from rfl, hcoeff n i] at hci
    split_ifs at hci with hni
    · refine ⟨hni, ?_⟩
      by_contra hgt
      push Not at hgt
      rw [mem_qPolyLE_iff] at hG₀_deg
      have h0 : coeff G₀ (i - n) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0, iterate_map_zero] at hci
      exact hci rfl
    · exact (hci rfl).elim
  have hG_deg : G ∈ qPolyLE K L (m - n) := by
    rw [mem_qPolyLE_iff]
    exact natDegree_qPolyAdjoint_le K L hn_pos hn_le hG₁_supp
  have hG₁_ker : LinearMap.ker (evalQPoly K L G₁) = LinearMap.ker (evalQPoly K L G₀) := by
    ext x
    simp only [G₁, LinearMap.mem_ker, map_mul, mul_apply_eq_comp, evalQPoly_X_pow]
    exact ⟨fun h ↦ (hσ_inj.iterate n).eq_iff.mp (h.trans (iterate_map_zero _ n).symm),
      fun h ↦ by rw [h, iterate_map_zero]⟩
  have hnd := traceForm_nondegenerate K L
  have hrefl : (Algebra.traceForm K L).IsRefl := by
    intro x y h
    rw [Algebra.traceForm_apply, mul_comm, ← Algebra.traceForm_apply] at h
    exact h
  have horth_top : LinearMap.BilinForm.orthogonal (Algebra.traceForm K L) ⊤ = ⊥ := by
    ext x
    simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_top, forall_true_left,
      Submodule.mem_bot]
    exact ⟨fun h ↦ hnd.2 x h, fun hx y ↦ by subst hx; simp⟩
  have horth_orth :
      LinearMap.BilinForm.orthogonal (Algebra.traceForm K L)
        (LinearMap.BilinForm.orthogonal (Algebra.traceForm K L) V) = V := by
    have hle : V ≤ LinearMap.BilinForm.orthogonal (Algebra.traceForm K L)
        (LinearMap.BilinForm.orthogonal (Algebra.traceForm K L) V) := by
      intro v hv x hx
      exact hrefl v x (hx v hv)
    have h1 := (Algebra.traceForm K L).finrank_add_finrank_orthogonal hrefl V
    have h2 := (Algebra.traceForm K L).finrank_add_finrank_orthogonal hrefl
      (LinearMap.BilinForm.orthogonal (Algebra.traceForm K L) V)
    rw [horth_top, inf_bot_eq, finrank_bot, add_zero] at h1 h2
    exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
  refine ⟨hG_deg, ?_⟩
  rw [range_evalQPoly_qPolyAdjoint, hG₁_ker, hG₀_ker, horth_orth]

omit [FiniteDimensional K L] in
/-- **Reformulated Decoding Problem `(3)` (`\eqref{eq:new_decoding_pb}`, `main.tex:430-449`)**:
Given $Y = C + E$ with $C \in \mathcal{L}_{< k}$, $\mathrm{ev}(E)(g_i) = e_i$ for an error vector
$e \in L^n$ of rank weight $t = \mathrm{rk}_K(e)$, and $G \in \mathcal{L}_{\le m - n}$ with
$\mathrm{Im}(\mathrm{ev}(G)) = \mathrm{Span}_K(g_1, \dots, g_n)$, the right-multiplied problem
$Y \circ G = C \circ G + E \circ G$ satisfies $\deg_q(C \circ G) < k + m - n$ and
$\mathrm{rk}_K(E \circ G) = t$. -/
theorem punctured_reformulation_properties {n k : ℕ}
    {g e : Fin n → L} {Y C E G : QPoly K L}
    (hY : Y = C + E) (hC : C ∈ qPolyLT K L k)
    (he_int : IsInterpolator K L g e E)
    (hG_deg : G ∈ qPolyLE K L (Module.finrank K L - n))
    (hG_rng : LinearMap.range (evalQPoly K L G) = colSupport K L g) :
    Y * G = C * G + E * G ∧
      C * G ∈ qPolyLT K L (k + (Module.finrank K L - n)) ∧
      qPolyRank K L (E * G) = rankWeight K L e := by
  have heq : Y * G = C * G + E * G := by rw [hY, add_mul]
  have hCG_lt : C * G ∈ qPolyLT K L (k + (Module.finrank K L - n)) := by
    rw [mem_qPolyLT_iff] at hC ⊢
    intro i hi
    by_cases hk0 : k = 0
    · subst hk0
      have hC0 : C = 0 := TauCeti.OreExtension.ext fun j ↦ by rw [hC j (Nat.zero_le j), coeff_zero]
      simp [hC0]
    · have hC_deg : C.natDegree ≤ k - 1 := natDegree_le_iff.mpr fun j hj ↦ hC j (by omega)
      rw [mem_qPolyLE_iff] at hG_deg
      have hmul_deg : (C * G).natDegree ≤ (k - 1) + (Module.finrank K L - n) :=
        (natDegree_mul_le C G).trans (Nat.add_le_add hC_deg hG_deg)
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hEG_rng : LinearMap.range (evalQPoly K L (E * G)) = colSupport K L e := by
    have hcomp : LinearMap.range (evalQPoly K L (E * G)) =
        (LinearMap.range (evalQPoly K L G)).map (evalQPoly K L E) := by
      ext z
      simp only [map_mul, LinearMap.mem_range, mul_apply_eq_comp, Submodule.mem_map]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨evalQPoly K L G x, ⟨x, rfl⟩, hx⟩,
        fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨x, hx⟩⟩
    rw [hcomp, hG_rng, colSupport_def, colSupport_def, Submodule.map_span]
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, (he_int i) ▸ hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, (he_int i).symm ▸ hi⟩⟩
  have hEG_rk : qPolyRank K L (E * G) = rankWeight K L e := by
    rw [qPolyRank_def, rankWeight_def, hEG_rng]
  exact ⟨heq, hCG_lt, hEG_rk⟩

/-- **Non-Full-Length Right-Hand Side Decoding (`main.tex:442-449`)**:
For an $[n, k]$ Gabidulin code ($k < n \le m = [L:K]$) with $K$-linearly independent evaluation
vector $g \in L^n$, received word $y = c + e$ where $c = (C(g_i))_{i}$ for $C \in \mathcal{L}_{< k}$
and $\mathrm{rk}_K(e) = t \le \lfloor \frac{n-k}{2} \rfloor$ (i.e. $2 t \le n - k$), let $Y$
interpolate $y$ at $g$ and $G \in \mathcal{L}_{\le m - n} \setminus \{0\}$ satisfy
$\mathrm{Im}(\mathrm{ev}(G)) = \mathrm{Span}_K(g_1, \dots, g_n)$. For any $K$-basis
$g_{\mathrm{full}} \in L^m$ of $L$ and any nonzero solution $(\Lambda, N)$ of the full-length
linearized system `(2)` for $(Y \circ G, t, k + m - n)$:
1. $\Lambda \neq 0$ and right Euclidean division of $N$ by $\Lambda$ yields quotient $C \circ G$
   and remainder $0$;
2. Right Euclidean division of $C \circ G$ by $G$ yields quotient $C$ and remainder $0$. -/
theorem punctured_right_wb_decoding {n k : ℕ} (hkn : k < n)
    (hnm : n ≤ Module.finrank K L)
    {g : Fin n → L} (_hg : LinearIndependent K g)
    {g_full : Fin (Module.finrank K L) → L} (hg_full : LinearIndependent K g_full)
    {y e : Fin n → L} {Y C G : QPoly K L}
    (hy_int : IsInterpolator K L g y Y)
    (hC : C ∈ qPolyLT K L k)
    (hy_decomp : ∀ i : Fin n, y i = evalQPoly K L C (g i) + e i)
    (ht_rad : 2 * rankWeight K L e ≤ n - k)
    (hG_ne : G ≠ 0)
    (hG_deg : G ∈ qPolyLE K L (Module.finrank K L - n))
    (hG_rng : LinearMap.range (evalQPoly K L G) = colSupport K L g)
    {Λ N : QPoly K L}
    (hsol : IsRightWBSLSolution K L g_full (Y * G) (rankWeight K L e)
      (k + (Module.finrank K L - n)) Λ N)
    (hne : Λ ≠ 0 ∨ N ≠ 0) :
    Λ ≠ 0 ∧
      (∀ Q₁ R₁ : QPoly K L, N = Q₁ * Λ + R₁ →
        (R₁ = 0 ∨ R₁.natDegree < Λ.natDegree) → Q₁ = C * G ∧ R₁ = 0) ∧
      (∀ Q₂ R₂ : QPoly K L, C * G = Q₂ * G + R₂ →
        (R₂ = 0 ∨ R₂.natDegree < G.natDegree) → Q₂ = C ∧ R₂ = 0) := by
  let E : QPoly K L := Y - C
  have hY_eq : Y = C + E := by simp [E]
  have he_int : IsInterpolator K L g e E := by
    intro i
    simp only [E, map_sub, LinearMap.sub_apply]
    have hyi := hy_int i
    rw [hy_decomp i] at hyi
    linear_combination hyi
  obtain ⟨hYG_eq, hCG_lt, hEG_rk⟩ :=
    punctured_reformulation_properties K L hY_eq hC he_int hG_deg hG_rng
  have hk_full : k + (Module.finrank K L - n) ≤ Module.finrank K L := by omega
  have hrad_full : 2 * rankWeight K L e ≤
      Module.finrank K L - (k + (Module.finrank K L - n)) := by omega
  obtain ⟨hΛ_ne, hdiv1⟩ :=
    right_wb_fullLength_decoding K L hk_full rfl hg_full hYG_eq hCG_lt hEG_rk hrad_full hsol hne
  refine ⟨hΛ_ne, hdiv1, fun Q₂ R₂ hdecomp₂ hR₂ ↦ ?_⟩
  have heq₂ : Q₂ * G + R₂ = C * G + 0 := by rw [← hdecomp₂, add_zero]
  exact rightDivMod_unique K L hG_ne heq₂ hR₂ (Or.inl rfl)

end Punctured

end Papers.arxiv_2112_07322
