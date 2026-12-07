module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bálint Farkas, Béla Nagy, Szilárd Gy.
   Révész, "On the weighted Bojanov-Chebyshev Problem and the sum of translates method of
   Fenton", arXiv:2112.10169, https://arxiv.org/abs/2112.10169, DOI:
   https://doi.org/10.4213/sm9714e. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.IsLocalHomeomorph
public import Papers.arxiv_2112_10169.FieldEnvelope

import PaperLib.Topology.Covering.ProperHomeomorph
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Difference Map Homeomorphism Theorem for Sum of Translates

This module establishes the global locally bi-Lipschitz homeomorphism property of the interval
maxima difference map $\Phi : Y \to \mathbb{R}^n$ associated with weighted sum-of-translates
functions on $[0, 1]$ for `arXiv:2112.10169v3`.

Given a singular, strictly monotone kernel function $K$, an arbitrary external $n$-field function
$J$, and strictly positive weights $r_1, \dots, r_n > 0$:

1. **Upper semicontinuous reduction and uniform node avoidance**: Passing to the upper
   semicontinuous envelope $J^*$ preserves $Y$, all interval maxima $m_j$, and $\Phi$ on
   $\overline{S}_n$, while guaranteeing exact maximizers $w_j(\mathbf{x}) \in I_j(\mathbf{x})$
   that stay uniformly bounded away from all nodes $x_i, y_i$ on small balls in $Y$.
2. **Local Lipschitz and local co-Lipschitz bounds**: Concave secant estimates away from $0$ prove
   that $\Phi$ is locally Lipschitz on $Y$ for any singular kernel $K$. When $K$ is also strictly
   monotone, summation by parts against coordinatewise signs together with four-point concave chord
   monotonicity yields a local co-Lipschitz bound on small balls in $Y$.
3. **Invariance of domain, properness, and global homeomorphism**: Brouwer's invariance of domain
   upgrades local injectivity and continuity of $\Phi|_Y$ to `IsLocalHomeomorph`. Compactness of
   $\overline{S}_n$, extended continuity of $m_j$ and $\overline{m}$, and boundary blow-up on
   $\partial S_n$ establish `IsProperMap`. Since $Y$ is Hausdorff and path-connected and
   $\mathbb{R}^n$ is simply connected, Ho's theorem upgrades $\Phi|_Y$ to a locally bi-Lipschitz
   homeomorphism `diffMapHomeomorph : regularitySet K J r ≃ₜ (Fin n → ℝ)`, implying in particular
   that $Y$ is simply connected and every difference vector $\mathbf{v} \in \mathbb{R}^n$ has a
   unique preimage in $Y$.

## Main declarations

- `Papers.arxiv_2112_10169.diffMapRestrict`,
  `Papers.arxiv_2112_10169.continuous_diffMapRestrict`,
  `Papers.arxiv_2112_10169.locallyLipschitzOn_diffMap_regularitySet`,
  `Papers.arxiv_2112_10169.locallyLipschitz_diffMapRestrict`: restriction $\Phi|_Y : Y \to
  \mathbb{R}^n$
  and its continuity and local Lipschitz regularity.
- `Papers.arxiv_2112_10169.isProperMap_diffMapRestrict`,
  `Papers.arxiv_2112_10169.isLocalHomeomorph_diffMapRestrict`: properness and local homeomorphism
  property
  of $\Phi|_Y$.
- `Papers.arxiv_2112_10169.diffMapHomeomorph`,
  `Papers.arxiv_2112_10169.diffMapHomeomorph_apply`,
  `Papers.arxiv_2112_10169.diffMap_diffMapHomeomorph_symm`,
  `Papers.arxiv_2112_10169.diffMapHomeomorph_symm_diffMap`: global homeomorphism $Y
  \simeq_{\mathrm{t}}
  \mathbb{R}^n$ induced by $\Phi$.
- `Papers.arxiv_2112_10169.locallyLipschitz_diffMapHomeomorph`,
  `Papers.arxiv_2112_10169.locallyLipschitz_diffMapHomeomorph_symm`: local bi-Lipschitz regularity
  of
  `diffMapHomeomorph` and its inverse.
- `Papers.arxiv_2112_10169.bijective_diffMapRestrict`,
  `Papers.arxiv_2112_10169.injOn_diffMap_regularitySet`,
  `Papers.arxiv_2112_10169.surjOn_diffMap_regularitySet`,
  `Papers.arxiv_2112_10169.existsUnique_mem_regularitySet_diffMap_eq`,
  `Papers.arxiv_2112_10169.isSimplyConnected_regularitySet`: bijectivity, unique preimage
  existence on $Y$,
  and simple connectedness of $Y$.

## Source correspondence

Corresponds to `vegtelen-revision-arxiv.tex` (`arXiv:2112.10169v3`),
Section 2 (`\label{thm:homeo3}` and the subsequent topological remark, lines 469–482).

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2112_10169

/-! ### 1. Restriction of the Difference Map to the Regularity Set -/

/-- Restriction of the interval maxima difference map $\Phi$ to the regularity set $Y$. -/
noncomputable def diffMapRestrict {n : ℕ} (K J : ℝ → WithBot ℝ) (r : Fin n → ℝ)
    (y : regularitySet K J r) : Fin n → ℝ :=
  diffMap K J r y.1

theorem diffMapRestrict_def {n : ℕ} (K J : ℝ → WithBot ℝ) (r : Fin n → ℝ) :
    diffMapRestrict K J r = fun y ↦ diffMap K J r y.1 := by rfl

@[simp, grind =]
theorem diffMapRestrict_apply {n : ℕ} (K J : ℝ → WithBot ℝ) (r : Fin n → ℝ)
    (y : regularitySet K J r) : diffMapRestrict K J r y = diffMap K J r y.1 := by rfl

/-- For any singular kernel $K$, $n$-field function $J$, and positive weights $r_i > 0$, the
restricted difference map $\Phi|_Y : Y \to \mathbb{R}^n$ is continuous. -/
theorem continuous_diffMapRestrict {n : ℕ} {K J : ℝ → WithBot ℝ} {r : Fin n → ℝ}
    (hK_sing : IsSingularKernel K) (hJ : IsFieldFunction n J) (hr : ∀ i, 0 < r i) :
    Continuous (diffMapRestrict K J r) := by
  exact continuousOn_iff_continuous_domRestrict.mp (continuousOn_diffMap hK_sing hJ hr)

/-! ### 2. Concave Secant Monotonicity and Finite Difference Identities -/

private lemma secant_symm (k : ℝ → ℝ) (a b : ℝ) :
    (k b - k a) / (b - a) = (k a - k b) / (a - b) := by
  rw [← neg_div_neg_eq]; congr 1 <;> ring

private lemma concaveOn_secant_anti {s : Set ℝ} {k : ℝ → ℝ} (hk : ConcaveOn ℝ s k)
    {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : u₁ ∈ s) (hv₁ : v₁ ∈ s) (hu₂ : u₂ ∈ s) (hv₂ : v₂ ∈ s)
    (hne₁ : u₁ ≠ v₁) (hne₂ : u₂ ≠ v₂) (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    (k u₂ - k v₂) / (u₂ - v₂) ≤ (k u₁ - k v₁) / (u₁ - v₁) := by
  by_cases huv : u₂ = v₁
  · subst huv
    have h := hk.slope_anti_adjacent hu₁ hv₂ (lt_of_le_of_ne hu hne₁) (lt_of_le_of_ne hv hne₂)
    rwa [secant_symm k u₂ v₂, secant_symm k u₁ u₂] at h
  · have h1 := hk.neg.secant_mono hv₁ hu₁ hu₂ hne₁ huv hu
    have h2 := hk.neg.secant_mono hu₂ hv₁ hv₂ (Ne.symm huv) hne₂.symm hv
    simp only [Pi.neg_apply] at h1 h2
    have h1' : (k u₂ - k v₁) / (u₂ - v₁) ≤ (k u₁ - k v₁) / (u₁ - v₁) := by
      have eq1 : (-k u₁ - -k v₁) / (u₁ - v₁) = -((k u₁ - k v₁) / (u₁ - v₁)) := by ring
      have eq2 : (-k u₂ - -k v₁) / (u₂ - v₁) = -((k u₂ - k v₁) / (u₂ - v₁)) := by ring
      linarith
    have h2' : (k u₂ - k v₂) / (u₂ - v₂) ≤ (k u₂ - k v₁) / (u₂ - v₁) := by
      have eq1 : (-k v₁ - -k u₂) / (v₁ - u₂) = -((k v₁ - k u₂) / (v₁ - u₂)) := by ring
      have eq2 : (-k v₂ - -k u₂) / (v₂ - u₂) = -((k v₂ - k u₂) / (v₂ - u₂)) := by ring
      rw [secant_symm k u₂ v₁] at eq1; rw [secant_symm k u₂ v₂] at eq2; linarith
    exact h2'.trans h1'

private lemma concaveOn_secant_bounds_Icc {p q a₀ a b b₀ : ℝ} {k : ℝ → ℝ}
    (hk : ConcaveOn ℝ (Set.Ioo p q) k) (hpa₀ : p < a₀) (ha₀a : a₀ < a)
    (hbb₀ : b < b₀) (hb₀q : b₀ < q) {u v : ℝ} (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b)
    (huv : u ≠ v) :
    (k b₀ - k b) / (b₀ - b) ≤ (k u - k v) / (u - v) ∧
      (k u - k v) / (u - v) ≤ (k a - k a₀) / (a - a₀) := by
  have ha₀_mem : a₀ ∈ Set.Ioo p q := ⟨hpa₀, by linarith [hu.1, hu.2]⟩
  have ha_mem : a ∈ Set.Ioo p q := ⟨by linarith, by linarith [hu.1, hu.2]⟩
  have hb_mem : b ∈ Set.Ioo p q := ⟨by linarith [hu.1, hu.2], by linarith⟩
  have hb₀_mem : b₀ ∈ Set.Ioo p q := ⟨by linarith [hu.1, hu.2], hb₀q⟩
  have hu_mem : u ∈ Set.Ioo p q := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hv_mem : v ∈ Set.Ioo p q := ⟨by linarith [hv.1], by linarith [hv.2]⟩
  refine ⟨?_, ?_⟩
  · have h := concaveOn_secant_anti hk hu_mem hv_mem hb_mem hb₀_mem huv hbb₀.ne hu.2
      (hv.2.trans hbb₀.le)
    rwa [secant_symm k b₀ b] at h
  · have h := concaveOn_secant_anti hk ha₀_mem ha_mem hu_mem hv_mem ha₀a.ne huv
      (ha₀a.le.trans hu.1) hv.1
    rwa [secant_symm k a a₀] at h

private lemma concaveOn_abs_sub_le_Icc {p q a₀ a b b₀ : ℝ} {k : ℝ → ℝ}
    (hk : ConcaveOn ℝ (Set.Ioo p q) k) (hpa₀ : p < a₀) (ha₀a : a₀ < a)
    (hbb₀ : b < b₀) (hb₀q : b₀ < q) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, |k u - k v| ≤ L * |u - v| := by
  let L := max (|(k b₀ - k b) / (b₀ - b)|) (|(k a - k a₀) / (a - a₀)|)
  refine ⟨L, le_trans (abs_nonneg _) (le_max_left _ _), fun u hu v hv ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; simp
  · obtain ⟨hlo, hhi⟩ := concaveOn_secant_bounds_Icc hk hpa₀ ha₀a hbb₀ hb₀q hu hv huv
    have h1 : -L ≤ (k u - k v) / (u - v) := by
      linarith [neg_abs_le ((k b₀ - k b) / (b₀ - b)),
        le_max_left (|(k b₀ - k b) / (b₀ - b)|) (|(k a - k a₀) / (a - a₀)|)]
    have h2 : (k u - k v) / (u - v) ≤ L := hhi.trans ((le_abs_self _).trans (le_max_right _ _))
    have heq : k u - k v = ((k u - k v) / (u - v)) * (u - v) :=
      (div_mul_cancel₀ _ (sub_ne_zero.mpr huv)).symm
    rw [heq, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨h1, h2⟩) (abs_nonneg _)

private lemma fin_sum_succ_sub_castSucc {n : ℕ} (q : Fin (n + 1) → ℝ) :
    (∑ i : Fin n, (q i.succ - q i.castSucc)) = q (Fin.last n) - q 0 := by
  rw [Finset.sum_sub_distrib]; linarith [Fin.sum_univ_succ q, Fin.sum_univ_castSucc q]

private lemma sum_by_parts_fin {n : ℕ} (σ : Fin n → ℝ) (g : Fin (n + 1) → ℝ) :
    let σExt : Fin (n + 2) → ℝ := Fin.cases 0 (Fin.lastCases 0 σ)
    (∑ i : Fin n, σ i * (g i.succ - g i.castSucc)) =
      ∑ j : Fin (n + 1), (σExt j.castSucc - σExt j.succ) * g j := by
  intro σExt
  have hcast : ∀ i : Fin n, σExt i.succ.castSucc = σ i := fun i ↦ by
    rw [← Fin.succ_castSucc]; simp [σExt]
  have hsucc : ∀ i : Fin n, σExt i.castSucc.succ = σ i := fun i ↦ by simp [σExt]
  have h0 : σExt (0 : Fin (n + 1)).castSucc = 0 := by simp [σExt]
  have hlast : σExt (Fin.last n).succ = 0 := by
    dsimp [σExt]; rw [← Fin.succ_last, Fin.cases_succ, Fin.lastCases_last]
  have hsum1 : (∑ j : Fin (n + 1), σExt j.castSucc * g j) = ∑ i : Fin n, σ i * g i.succ := by
    rw [Fin.sum_univ_succ, h0, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun i _ ↦ hcast i ▸ rfl
  have hsum2 : (∑ j : Fin (n + 1), σExt j.succ * g j) = ∑ i : Fin n, σ i * g i.castSucc := by
    rw [Fin.sum_univ_castSucc, hlast, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ hsucc i ▸ rfl
  simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, hsum1, hsum2]

private lemma coe_finset_sum_withBot {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, (f i : WithBot ℝ)) = ((∑ i ∈ s, f i : ℝ) : WithBot ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp only [Finset.sum_insert ha, ih, WithBot.coe_add]

/-! ### 3. Uniform Node-Avoidance and Maximizer Stability on Small Balls -/

private lemma exists_lower_bound_intervalMax_of_isCompact {n : ℕ} {K J' : ℝ → WithBot ℝ}
    {r : Fin n → ℝ} (hK_sing : IsSingularKernel K) (hJ' : IsFieldFunction n J')
    (hr : ∀ i, 0 < r i) {C : Set (Fin n → ℝ)} (hC_comp : IsCompact C) (hC_ne : C.Nonempty)
    (hCY : C ⊆ regularitySet K J' r) :
    ∃ L₀ : ℝ, ∀ y ∈ C, ∀ j : Fin (n + 1), (L₀ : WithBot ℝ) ≤ intervalMax K J' r y j := by
  have hC_cl : C ⊆ closedSimplex n := fun y hy ↦
    openSimplex_subset_closedSimplex n (mem_regularitySet_iff.mp (hCY hy)).1
  have hmin_each : ∀ j : Fin (n + 1), ∃ L : ℝ, ∀ y ∈ C,
      L ≤ realVal (intervalMax K J' r y j) := fun j ↦ by
    have hcont : ContinuousOn (fun y ↦ realVal (intervalMax K J' r y j)) C := fun y hy ↦
      (WithBot.tendsto_unbotD 0 ((mem_regularitySet_iff.mp (hCY hy)).2 j)).comp
        ((continuousOn_intervalMax hK_sing hJ' hr j).mono hC_cl y hy)
    obtain ⟨y_min, _, hmin⟩ := hC_comp.exists_isMinOn hC_ne hcont
    exact ⟨realVal (intervalMax K J' r y_min j), fun y hy ↦ hmin hy⟩
  choose L hL using hmin_each
  refine ⟨Finset.univ.inf' Finset.univ_nonempty L, fun y hy j ↦ ?_⟩
  rw [← coe_realVal_of_ne_bot ((mem_regularitySet_iff.mp (hCY hy)).2 j), WithBot.coe_le_coe]
  exact (Finset.inf'_le L (Finset.mem_univ j)).trans (hL j y hy)

private lemma exists_node_avoidance_eta {n : ℕ} (hn : 0 < n) {K J' : ℝ → WithBot ℝ}
    {r : Fin n → ℝ} (hK_sing : IsSingularKernel K) (hJ' : IsFieldFunction n J')
    (hr : ∀ i, 0 < r i) (L₀ : ℝ) :
    ∃ η₀ > 0, ∀ y ∈ closedSimplex n, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (L₀ : WithBot ℝ) ≤ sumOfTranslates K J' r y t → ∀ i : Fin n, η₀ < |t - y i| := by
  rcases hK_sing.toIsKernelFunction.exists_upper_bound with ⟨MK, hMK⟩
  rcases hJ'.exists_upper_bound with ⟨MJ, hMJ⟩
  let MK' : ℝ := max MK 0; let R_max : ℝ := MJ + ∑ i : Fin n, r i * MK'
  let r_min : ℝ := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r
  have hr_min_pos : 0 < r_min :=
    (Finset.lt_inf'_iff ⟨⟨0, hn⟩, Finset.mem_univ _⟩).mpr fun i _ ↦ hr i
  let BK : ℝ := min (-1) ((L₀ - R_max - 1) / r_min)
  have hBK_neg : BK < 0 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hcont0 : ContinuousAt K 0 := continuousAt_iff_continuous_left'_right'.mpr
    ⟨hK_sing.tendsto_zero_left, hK_sing.tendsto_zero_right⟩
  obtain ⟨η₁, hη₁, hball⟩ := Metric.mem_nhds_iff.mp
    (hcont0.preimage_mem_nhds (Iio_mem_nhds (hK_sing.zero_eq_bot ▸ WithBot.bot_lt_coe BK)))
  refine ⟨η₁ / 2, half_pos hη₁, fun y hy t ht hge i₀ ↦ ?_⟩
  by_contra! hle
  have hK_lt : K (t - y i₀) < (BK : WithBot ℝ) :=
    hball (by simpa [Metric.mem_ball, Real.dist_eq] using (by linarith : |t - y i₀| < η₁))
  have hterm : posMulWithBot (r i₀) (K (t - y i₀)) ≤ ((L₀ - R_max - 1 : ℝ) : WithBot ℝ) := by
    have h1 := mul_le_mul_of_nonpos_right (Finset.inf'_le r (Finset.mem_univ i₀)) hBK_neg.le
    have h2 := mul_le_mul_of_nonneg_left (min_le_right (-1) ((L₀ - R_max - 1) / r_min))
      hr_min_pos.le
    have h3 : r_min * ((L₀ - R_max - 1) / r_min) = L₀ - R_max - 1 :=
      mul_div_cancel₀ _ hr_min_pos.ne'
    exact (posMulWithBot_mono (hr i₀).le hK_lt.le).trans
      (by rw [posMulWithBot_coe, WithBot.coe_le_coe]; linarith)
  have hrest : J' t + ∑ i ∈ Finset.univ.erase i₀, posMulWithBot (r i) (K (t - y i)) ≤
      (R_max : WithBot ℝ) := by
    have hsub_each : ∀ i : Fin n, t - y i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by
      have hyi := (mem_closedSimplex_iff.mp hy).1 i
      exact ⟨by linarith [ht.1, hyi.2], by linarith [ht.2, hyi.1]⟩
    calc
      J' t + ∑ i ∈ Finset.univ.erase i₀, posMulWithBot (r i) (K (t - y i))
        ≤ (MJ : WithBot ℝ) + ∑ i ∈ Finset.univ.erase i₀, ((r i * MK' : ℝ) : WithBot ℝ) :=
            add_le_add (hMJ t ht) (Finset.sum_le_sum fun i _ ↦ by
              simpa only [posMulWithBot_coe] using posMulWithBot_mono (hr i).le
                ((hMK _ (hsub_each i)).trans (WithBot.coe_le_coe.mpr (le_max_left MK 0))))
      _ = ((MJ + ∑ i ∈ Finset.univ.erase i₀, r i * MK' : ℝ) : WithBot ℝ) := by
            rw [coe_finset_sum_withBot, WithBot.coe_add]
      _ ≤ (R_max : WithBot ℝ) := by
            rw [WithBot.coe_le_coe]
            have herase : ∑ i ∈ Finset.univ.erase i₀, r i * MK' ≤ ∑ i : Fin n, r i * MK' :=
              Finset.sum_le_univ_sum_of_nonneg fun i ↦ mul_nonneg (hr i).le (le_max_right MK 0)
            dsimp [R_max]; linarith
  have htot : sumOfTranslates K J' r y t ≤ ((L₀ - 1 : ℝ) : WithBot ℝ) := by
    rw [sumOfTranslates_def, pureSumOfTranslates_def,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), add_left_comm]
    exact (add_le_add hterm hrest).trans_eq (by rw [← WithBot.coe_add]; congr 1; ring)
  exact not_le_of_gt (htot.trans_lt (WithBot.coe_lt_coe.mpr (by linarith))) hge

private lemma exists_ball_uniform_margin {n : ℕ} (hn : 0 < n) {K J : ℝ → WithBot ℝ}
    {r y₀ : Fin n → ℝ} (hK_sing : IsSingularKernel K) (hJ : IsFieldFunction n J)
    (hr : ∀ i, 0 < r i) (hy₀ : y₀ ∈ regularitySet K J r) :
    ∃ (δ γ η : ℝ), 0 < δ ∧ 0 < γ ∧ γ ≤ 1 / 4 ∧ 0 < η ∧ η ≤ γ / 2 ∧
      Metric.ball y₀ δ ⊆ regularitySet K (uscEnvelope J) r ∧
      ∀ x ∈ Metric.ball y₀ δ, ∀ y ∈ Metric.ball y₀ δ, ∀ j : Fin (n + 1),
        ∀ w ∈ nodeInterval x j,
          sumOfTranslates K (uscEnvelope J) r x w = intervalMax K (uscEnvelope J) r x j →
            w ∈ nodeInterval y j ∧ uscEnvelope J w ≠ ⊥ ∧
            (∀ i : Fin n, j.1 ≤ i.1 →
              w - x i ∈ Set.Icc (-(1 - γ)) (-η) ∧ w - y i ∈ Set.Icc (-(1 - γ)) (-η)) ∧
            (∀ i : Fin n, i.1 < j.1 →
              w - x i ∈ Set.Icc η (1 - γ) ∧ w - y i ∈ Set.Icc η (1 - γ)) := by
  let J' := uscEnvelope J
  have hJ' : IsFieldFunction n J' := isFieldFunction_uscEnvelope hJ
  have hy₀' : y₀ ∈ regularitySet K J' r := (regularitySet_uscEnvelope_eq hK_sing hJ hr).symm ▸ hy₀
  obtain ⟨hy₀_bounds, hy₀_strict⟩ := mem_openSimplex_iff.mp (mem_regularitySet_iff.mp hy₀).1
  obtain ⟨δ₁, hδ₁, hball₁⟩ :=
    Metric.isOpen_iff.mp (isOpen_regularitySet hK_sing hJ' (fun i ↦ (hr i).le)) y₀ hy₀'
  let i_first : Fin n := ⟨0, hn⟩
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let γ : ℝ := min (min (y₀ i_first) (1 - y₀ i_last) / 2) (1 / 4)
  have hγ_pos : 0 < γ := lt_min
    (half_pos (lt_min (hy₀_bounds i_first).1 (by linarith [(hy₀_bounds i_last).2]))) (by norm_num)
  have hy₀_margin : ∀ i : Fin n, 2 * γ ≤ y₀ i ∧ y₀ i ≤ 1 - 2 * γ := fun i ↦ by
    have hfirst_le : y₀ i_first ≤ y₀ i := hy₀_strict.monotone (Nat.zero_le i.1)
    have hle_last : y₀ i ≤ y₀ i_last := hy₀_strict.monotone (Nat.le_sub_one_of_lt i.2)
    have hγ_le_half : γ ≤ min (y₀ i_first) (1 - y₀ i_last) / 2 := min_le_left _ _
    have hmin1 := min_le_left (y₀ i_first) (1 - y₀ i_last)
    have hmin2 := min_le_right (y₀ i_first) (1 - y₀ i_last)
    exact ⟨by linarith, by linarith⟩
  let δ₀ : ℝ := min (δ₁ / 2) (γ / 2); let C := Metric.closedBall y₀ δ₀
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hδ₁) (half_pos hγ_pos)
  have hCY : C ⊆ regularitySet K J' r := fun z hz ↦ hball₁ (Metric.mem_ball.mpr
    (lt_of_le_of_lt (Metric.mem_closedBall.mp hz)
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁))))
  have hC_comp : IsCompact C := (isCompact_closedSimplex n).of_isClosed_subset
    Metric.isClosed_closedBall fun z hz ↦
      openSimplex_subset_closedSimplex n (mem_regularitySet_iff.mp (hCY hz)).1
  obtain ⟨L₀, hL₀⟩ := exists_lower_bound_intervalMax_of_isCompact hK_sing hJ' hr
    hC_comp (Metric.nonempty_closedBall.mpr hδ₀_pos.le) hCY
  obtain ⟨η₀, hη₀_pos, hη₀_avoid⟩ := exists_node_avoidance_eta hn hK_sing hJ' hr L₀
  let η : ℝ := min (η₀ / 2) (γ / 2); let δ : ℝ := min δ₀ (η / 2)
  have hη_pos : 0 < η := lt_min (half_pos hη₀_pos) (half_pos hγ_pos)
  have hU_sub_C : Metric.ball y₀ δ ⊆ C := fun z hz ↦
    Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hz).le.trans (min_le_left _ _))
  refine ⟨δ, γ, η, lt_min hδ₀_pos (half_pos hη_pos), hγ_pos, min_le_right _ _, hη_pos,
    min_le_right _ _, hU_sub_C.trans hCY, fun x hx y hy j w hw hmax ↦ ?_⟩
  have hxC : x ∈ C := hU_sub_C hx; have hyC : y ∈ C := hU_sub_C hy
  have hx_cl := openSimplex_subset_closedSimplex n (mem_regularitySet_iff.mp (hCY hxC)).1
  have hw_Icc : w ∈ Set.Icc (0 : ℝ) 1 := nodeInterval_subset_Icc hx_cl j hw
  have hw_ne_bot : sumOfTranslates K J' r x w ≠ ⊥ :=
    hmax ▸ (mem_regularitySet_iff.mp (hCY hxC)).2 j
  have havoid : ∀ i : Fin n, 2 * η < |w - x i| := fun i ↦
    lt_of_le_of_lt (by linarith [min_le_left (η₀ / 2) (γ / 2)])
      (hη₀_avoid x hx_cl w hw_Icc (hmax ▸ hL₀ x hxC j) i)
  have hxy_lt : ∀ i : Fin n, |x i - y i| < η := fun i ↦ by
    have hdist : dist x y < 2 * δ := (dist_triangle_right x y y₀).trans_lt
      (by rw [two_mul]; exact add_lt_add (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hy))
    exact (Real.dist_eq (x i) (y i) ▸ dist_le_pi_dist x y i).trans_lt
      (hdist.trans_le (by linarith [min_le_right δ₀ (η / 2)]))
  have hmargin : ∀ z ∈ C, ∀ i : Fin n, γ < z i ∧ z i < 1 - γ := fun z hz i ↦ by
    have hzi := abs_le.mp ((Real.dist_eq (z i) (y₀ i) ▸ dist_le_pi_dist z y₀ i).trans
      ((Metric.mem_closedBall.mp hz).trans (min_le_right _ _)))
    exact ⟨by linarith [(hy₀_margin i).1, hzi.1], by linarith [(hy₀_margin i).2, hzi.2]⟩
  have hmono_x := mem_closedSimplex_iff_extNode_mono.mp hx_cl
  have hleft_case : ∀ i : Fin n, j.1 ≤ i.1 →
      w - x i ∈ Set.Icc (-(1 - γ)) (-η) ∧ w - y i ∈ Set.Icc (-(1 - γ)) (-η) := fun i hij ↦ by
    have hw_le_xi : w ≤ x i := (mem_nodeInterval_iff.mp hw).2.trans
      ((hmono_x (show j.1 + 1 ≤ i.1 + 1 by omega)).trans_eq (extNode_castSucc_succ x i))
    have habs : |w - x i| = x i - w := by rw [abs_of_nonpos (by linarith)]; ring
    have hwx : w - x i < -2 * η := by linarith [havoid i, habs]
    have hwy : w - y i < -η := by linarith [(abs_lt.mp (hxy_lt i)).2]
    exact ⟨⟨by linarith [hw_Icc.1, (hmargin x hxC i).2], by linarith⟩,
      ⟨by linarith [hw_Icc.1, (hmargin y hyC i).2], hwy.le⟩⟩
  have hright_case : ∀ i : Fin n, i.1 < j.1 →
      w - x i ∈ Set.Icc η (1 - γ) ∧ w - y i ∈ Set.Icc η (1 - γ) := fun i hij ↦ by
    have hxi_le_w : x i ≤ w := ((extNode_castSucc_succ x i).symm.trans_le
      (hmono_x (show i.1 + 1 ≤ j.1 by omega))).trans (mem_nodeInterval_iff.mp hw).1
    have hwx : 2 * η < w - x i := by linarith [havoid i, abs_of_nonneg (by linarith : 0 ≤ w - x i)]
    have hwy : η < w - y i := by linarith [(abs_lt.mp (hxy_lt i)).1]
    exact ⟨⟨by linarith, by linarith [hw_Icc.2, (hmargin x hxC i).1]⟩,
      ⟨hwy.le, by linarith [hw_Icc.2, (hmargin y hyC i).1]⟩⟩
  refine ⟨mem_nodeInterval_iff.mpr ⟨?_, ?_⟩,
    fun hb ↦ hw_ne_bot (sumOfTranslates_eq_bot_iff.mpr (Or.inl hb)), hleft_case, hright_case⟩
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
    · simpa using hw_Icc.1
    · rw [extNode_succ_castSucc]; linarith [(hright_case i (Nat.lt_succ_self i.1)).2.1]
  · rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
    · rw [extNode_castSucc_succ]; linarith [(hleft_case i le_rfl).2.2]
    · simpa [Fin.succ_last] using hw_Icc.2

private lemma kernel_sub_ne_bot_of_margin {n : ℕ} {K : ℝ → WithBot ℝ} {z : Fin n → ℝ}
    {γ η w : ℝ} {j : Fin (n + 1)} (hK_sing : IsSingularKernel K) (hγ : 0 < γ)
    (hη : 0 < η) (hleft : ∀ i : Fin n, j.1 ≤ i.1 → w - z i ∈ Set.Icc (-(1 - γ)) (-η))
    (hright : ∀ i : Fin n, i.1 < j.1 → w - z i ∈ Set.Icc η (1 - γ)) (i : Fin n) :
    K (w - z i) ≠ ⊥ := by
  by_cases hij : j.1 ≤ i.1
  · have hm := hleft i hij
    exact hK_sing.ne_bot_on_neg _ ⟨by linarith [hm.1], by linarith [hm.2]⟩
  · have hm := hright i (not_le.mp hij)
    exact hK_sing.ne_bot_on_pos _ ⟨by linarith [hm.1], by linarith [hm.2]⟩

private lemma sumOfTranslates_eq_coe_of_ne_bot {n : ℕ} {K J' : ℝ → WithBot ℝ}
    {r z : Fin n → ℝ} {w : ℝ} (hJw : J' w ≠ ⊥) (hKw : ∀ i, K (w - z i) ≠ ⊥) :
    sumOfTranslates K J' r z w =
      ((realVal (J' w) + ∑ i : Fin n, r i * realVal (K (w - z i)) : ℝ) : WithBot ℝ) := by
  have hsum : (∑ i : Fin n, posMulWithBot (r i) (K (w - z i))) =
      ((∑ i : Fin n, r i * realVal (K (w - z i)) : ℝ) : WithBot ℝ) := by
    rw [← coe_finset_sum_withBot]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [← coe_realVal_of_ne_bot (hKw i)]
    rw [posMulWithBot_coe]
  conv_lhs =>
    rw [sumOfTranslates_def, pureSumOfTranslates_def, ← coe_realVal_of_ne_bot hJw, hsum,
      ← WithBot.coe_add]

private lemma intervalMax_sub_le_of_maximizer {n : ℕ} {K J' : ℝ → WithBot ℝ}
    {r x y : Fin n → ℝ} {j : Fin (n + 1)} {w : ℝ}
    (hK : IsKernelFunction K) (hJ' : IsFieldFunction n J') (hr : ∀ i, 0 < r i)
    (hy : y ∈ regularitySet K J' r) (hw_yj : w ∈ nodeInterval y j)
    (hmax : sumOfTranslates K J' r x w = intervalMax K J' r x j)
    (hJw : J' w ≠ ⊥) (hKx : ∀ i, K (w - x i) ≠ ⊥) (hKy : ∀ i, K (w - y i) ≠ ⊥) :
    realVal (intervalMax K J' r x j) - realVal (intervalMax K J' r y j) ≤
      ∑ i : Fin n, r i * (realVal (K (w - x i)) - realVal (K (w - y i))) := by
  have hx_val : realVal (intervalMax K J' r x j) =
      realVal (J' w) + ∑ i : Fin n, r i * realVal (K (w - x i)) := by
    rw [← hmax, sumOfTranslates_eq_coe_of_ne_bot hJw hKx, realVal_coe]
  have hy_cl : y ∈ closedSimplex n :=
    openSimplex_subset_closedSimplex n (mem_regularitySet_iff.mp hy).1
  have hy_le : realVal (J' w) + (∑ i : Fin n, r i * realVal (K (w - y i))) ≤
      realVal (intervalMax K J' r y j) := by
    have h1 := le_intervalMax hK hJ' (fun i ↦ (hr i).le) hy_cl hw_yj
    rwa [sumOfTranslates_eq_coe_of_ne_bot hJw hKy,
      ← coe_realVal_of_ne_bot ((mem_regularitySet_iff.mp hy).2 j), WithBot.coe_le_coe] at h1
  calc
    realVal (intervalMax K J' r x j) - realVal (intervalMax K J' r y j)
      ≤ (∑ i : Fin n, r i * realVal (K (w - x i))) -
          ∑ i : Fin n, r i * realVal (K (w - y i)) := by linarith
    _ = ∑ i : Fin n, r i * (realVal (K (w - x i)) - realVal (K (w - y i))) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]

/-! ### 4. Local Lipschitz and Local Co-Lipschitz Estimates on the Regularity Set -/

private lemma exists_ball_lipschitzOnWith_diffMap {n : ℕ} (hn : 0 < n) {K J : ℝ → WithBot ℝ}
    {r y₀ : Fin n → ℝ} (hK_sing : IsSingularKernel K) (hJ : IsFieldFunction n J)
    (hr : ∀ i, 0 < r i) (hy₀ : y₀ ∈ regularitySet K J r) :
    ∃ δ > 0, Metric.ball y₀ δ ⊆ regularitySet K J r ∧
      ∃ K_lip : ℝ≥0, LipschitzOnWith K_lip (diffMap K J r) (Metric.ball y₀ δ) := by
  obtain ⟨δ, γ, η, hδ, hγ, hγ_le, hη, hη_le, hU_sub', hmargin⟩ :=
    exists_ball_uniform_margin hn hK_sing hJ hr hy₀
  have hU_sub : Metric.ball y₀ δ ⊆ regularitySet K J r :=
    (regularitySet_uscEnvelope_eq hK_sing hJ hr) ▸ hU_sub'
  let k : ℝ → ℝ := fun t ↦ realVal (K t)
  obtain ⟨L_neg, hL_neg0, hL_neg⟩ := concaveOn_abs_sub_le_Icc hK_sing.concaveOn_neg
    (a₀ := -(1 - γ / 2)) (a := -(1 - γ)) (b := -η) (b₀ := -η / 2)
    (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨L_pos, _, hL_pos⟩ := concaveOn_abs_sub_le_Icc hK_sing.concaveOn_pos
    (a₀ := η / 2) (a := η) (b := 1 - γ) (b₀ := 1 - γ / 2)
    (by linarith) (by linarith) (by linarith) (by linarith)
  let LK : ℝ := max L_neg L_pos
  have hLK0 : 0 ≤ LK := hL_neg0.trans (le_max_left _ _)
  let Rsum : ℝ := ∑ i : Fin n, r i
  have hJ' : IsFieldFunction n (uscEnvelope J) := isFieldFunction_uscEnvelope hJ
  have husc : UpperSemicontinuousOn (uscEnvelope J) (Set.Icc (0 : ℝ) 1) :=
    upperSemicontinuousOn_uscEnvelope hJ
  have h_each_max : ∀ j : Fin (n + 1), ∀ x ∈ Metric.ball y₀ δ, ∀ y ∈ Metric.ball y₀ δ,
      realVal (intervalMax K J r x j) ≤
        realVal (intervalMax K J r y j) + (Rsum * LK) * dist x y := by
    intro j x hx y hy
    have hx_cl : x ∈ closedSimplex n :=
      openSimplex_subset_closedSimplex n (mem_regularitySet_iff.mp (hU_sub hx)).1
    have hy_cl : y ∈ closedSimplex n :=
      openSimplex_subset_closedSimplex n (mem_regularitySet_iff.mp (hU_sub hy)).1
    obtain ⟨w, hw_xj, _, hmax⟩ :=
      exists_isMaxOn_nodeInterval hK_sing.toIsKernelFunction hr husc hx_cl j
    obtain ⟨hw_yj, hJw, hleft, hright⟩ := hmargin x hx y hy j w hw_xj hmax
    have hsub := intervalMax_sub_le_of_maximizer hK_sing.toIsKernelFunction hJ' hr
      (hU_sub' hy) hw_yj hmax hJw
      (kernel_sub_ne_bot_of_margin hK_sing hγ hη (fun i h ↦ (hleft i h).1)
        (fun i h ↦ (hright i h).1))
      (kernel_sub_ne_bot_of_margin hK_sing hγ hη (fun i h ↦ (hleft i h).2)
        (fun i h ↦ (hright i h).2))
    rw [intervalMax_uscEnvelope_eq hK_sing hJ hr hx_cl j,
      intervalMax_uscEnvelope_eq hK_sing hJ hr hy_cl j] at hsub
    have hsum_le : (∑ i : Fin n, r i * (k (w - x i) - k (w - y i))) ≤
        (Rsum * LK) * dist x y := by
      calc
        (∑ i : Fin n, r i * (k (w - x i) - k (w - y i)))
          ≤ ∑ i : Fin n, r i * (LK * dist x y) := Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (by
                have hk_abs : |k (w - x i) - k (w - y i)| ≤ LK * |(w - x i) - (w - y i)| := by
                  by_cases hij : j.1 ≤ i.1
                  · exact (hL_neg _ (hleft i hij).1 _ (hleft i hij).2).trans
                      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
                  · exact (hL_pos _ (hright i (not_le.mp hij)).1 _
                      (hright i (not_le.mp hij)).2).trans
                      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
                have hdiff_eq : |(w - x i) - (w - y i)| = dist (x i) (y i) := by
                  rw [Real.dist_eq, show (w - x i) - (w - y i) = -(x i - y i) by ring, abs_neg]
                exact (le_abs_self _).trans (hk_abs.trans (by
                  rw [hdiff_eq]; exact mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) hLK0)))
                (hr i).le
        _ = (Rsum * LK) * dist x y := by rw [← Finset.sum_mul, mul_assoc]
    linarith
  let Cm : ℝ≥0 := Real.toNNReal (Rsum * LK)
  have hlip_m : ∀ j : Fin (n + 1),
      LipschitzOnWith Cm (fun z ↦ realVal (intervalMax K J r z j)) (Metric.ball y₀ δ) :=
    fun j ↦ LipschitzOnWith.of_le_add_mul' (Rsum * LK) (h_each_max j)
  refine ⟨δ, hδ, hU_sub, 2 * Cm, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [dist_pi_le_iff (by positivity)]
  intro i
  rw [diffMap_apply, diffMap_apply, Real.dist_eq]
  have h1 := (hlip_m i.succ).dist_le_mul x hx y hy
  have h2 := (hlip_m i.castSucc).dist_le_mul x hx y hy
  rw [Real.dist_eq] at h1 h2
  have htri := abs_sub (realVal (intervalMax K J r x i.succ) -
    realVal (intervalMax K J r y i.succ))
    (realVal (intervalMax K J r x i.castSucc) - realVal (intervalMax K J r y i.castSucc))
  have heq : (realVal (intervalMax K J r x i.succ) - realVal (intervalMax K J r x i.castSucc)) -
      (realVal (intervalMax K J r y i.succ) - realVal (intervalMax K J r y i.castSucc)) =
      (realVal (intervalMax K J r x i.succ) - realVal (intervalMax K J r y i.succ)) -
        (realVal (intervalMax K J r x i.castSucc) - realVal (intervalMax K J r y i.castSucc)) := by
    ring
  rw [heq]; push_cast; linarith

/-- For any singular kernel $K$, $n$-field function $J$, and positive weights $r_i > 0$, the
interval maxima difference map $\Phi$ is locally Lipschitz on $Y$. -/
theorem locallyLipschitzOn_diffMap_regularitySet {n : ℕ} {K J : ℝ → WithBot ℝ} {r : Fin n → ℝ}
    (hK_sing : IsSingularKernel K) (hJ : IsFieldFunction n J) (hr : ∀ i, 0 < r i) :
    LocallyLipschitzOn (regularitySet K J r) (diffMap K J r) := by
  intro y hy
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, Set.univ, Filter.univ_mem, LipschitzOnWith.of_dist_le_mul fun x₁ _ x₂ _ ↦ ?_⟩
    simp [Subsingleton.elim x₁ x₂]
  · obtain ⟨δ, hδ, _, K_lip, hlip⟩ := exists_ball_lipschitzOnWith_diffMap hn hK_sing hJ hr hy
    exact ⟨K_lip, Metric.ball y δ, nhdsWithin_le_nhds (Metric.ball_mem_nhds y hδ), hlip⟩

/-- For any singular kernel $K$, $n$-field function $J$, and positive weights $r_i > 0$, the
restricted difference map $\Phi|_Y : Y \to \mathbb{R}^n$ is locally Lipschitz. -/
theorem locallyLipschitz_diffMapRestrict {n : ℕ} {K J : ℝ → WithBot ℝ} {r : Fin n → ℝ}
    (hK_sing : IsSingularKernel K) (hJ : IsFieldFunction n J) (hr : ∀ i, 0 < r i) :
    LocallyLipschitz (diffMapRestrict K J r) := by
  intro y
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, Set.univ, Filter.univ_mem, LipschitzOnWith.of_dist_le_mul fun x₁ _ x₂ _ ↦ ?_⟩
    simp [Subsingleton.elim x₁ x₂]
  · obtain ⟨δ, hδ, _, K_lip, hlip⟩ := exists_ball_lipschitzOnWith_diffMap hn hK_sing hJ hr y.2
    let V : Set (regularitySet K J r) :=
      ((↑) : regularitySet K J r → Fin n → ℝ) ⁻¹' Metric.ball y.1 δ
    exact ⟨K_lip, V, (isOpen_induced Metric.isOpen_ball).mem_nhds (Metric.mem_ball_self hδ),
      LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ hlip.dist_le_mul z₁.1 hz₁ z₂.1 hz₂⟩

private lemma inner_chord_sum_ge {n : ℕ} {K : ℝ → WithBot ℝ} {x y : Fin n → ℝ} {γ η : ℝ}
    (hK_sing : IsSingularKernel K) (hη : 0 < η) (hη_le : η ≤ γ / 2) {w : Fin (n + 1) → ℝ}
    (hleft : ∀ (j : Fin (n + 1)) (i : Fin n), j.1 ≤ i.1 →
      w j - x i ∈ Set.Icc (-(1 - γ)) (-η) ∧ w j - y i ∈ Set.Icc (-(1 - γ)) (-η))
    (hright : ∀ (j : Fin (n + 1)) (i : Fin n), i.1 < j.1 →
      w j - x i ∈ Set.Icc η (1 - γ) ∧ w j - y i ∈ Set.Icc η (1 - γ))
    (l : Fin n) :
    let k : ℝ → ℝ := fun t ↦ realVal (K t)
    let κ_pos : ℝ := (k (1 - γ / 2) - k (1 - γ)) / (γ / 2)
    let κ_neg : ℝ := (k (-(1 - γ / 2)) - k (-(1 - γ))) / (γ / 2)
    let σ : Fin n → ℝ := fun i ↦ if 0 ≤ x i - y i then (-1 : ℝ) else 1
    let Δ : Fin (n + 1) → ℝ := fun j ↦ k (w j - x l) - k (w j - y l)
    (κ_pos + κ_neg) * |x l - y l| ≤ ∑ i : Fin n, σ i * (Δ i.succ - Δ i.castSucc) := by
  intro k κ_pos κ_neg σ Δ
  by_cases hxl : x l = y l
  · simp [Δ, hxl]
  · let s : ℝ := -(x l - y l)
    have hs_ne : s ≠ 0 := neg_ne_zero.mpr (sub_ne_zero.mpr hxl)
    let q : Fin (n + 1) → ℝ := fun j ↦ Δ j / s
    have hΔ_eq : ∀ j : Fin (n + 1), Δ j = s * q j := fun j ↦ (mul_div_cancel₀ (Δ j) hs_ne).symm
    have hsub_eq : ∀ j : Fin (n + 1), (w j - x l) - (w j - y l) = s := fun j ↦ by dsimp [s]; ring
    have hw_lt : ∀ i : Fin n, w i.castSucc < w i.succ := fun i ↦ by
      linarith [(hleft i.castSucc i le_rfl).1.2, (hright i.succ i (Nat.lt_succ_self i.1)).1.1]
    have hσ_le : ∀ i : Fin n, σ i * s ≤ |x l - y l| := fun i ↦ by
      dsimp [σ, s]; split_ifs <;> [linarith [le_abs_self (x l - y l)];
        linarith [neg_le_abs (x l - y l)]]
    have hσ_eq_l : σ l * s = |x l - y l| := by
      dsimp [σ, s]; split_ifs with h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_neg (not_le.mp h)]; ring
    have hterm_ge : ∀ i : Fin n,
        |x l - y l| * (q i.succ - q i.castSucc) ≤ σ i * (Δ i.succ - Δ i.castSucc) := fun i ↦ by
      have hrhs : σ i * (Δ i.succ - Δ i.castSucc) = (σ i * s) * (q i.succ - q i.castSucc) := by
        rw [hΔ_eq i.succ, hΔ_eq i.castSucc]; ring
      rw [hrhs]
      by_cases hil : i = l
      · subst hil; rw [hσ_eq_l]
      · have hq_le : q i.succ ≤ q i.castSucc := by
          have hw_step := hw_lt i
          have hne_c : w i.castSucc - x l ≠ w i.castSucc - y l :=
            sub_ne_zero.mp (hsub_eq i.castSucc ▸ hs_ne)
          have hne_s : w i.succ - x l ≠ w i.succ - y l :=
            sub_ne_zero.mp (hsub_eq i.succ ▸ hs_ne)
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hil) with hlt | hgt
          · have hc := hleft i.castSucc l hlt.le
            have hs' := hleft i.succ l (Nat.succ_le_of_lt hlt)
            simpa only [q, Δ, hsub_eq] using concaveOn_secant_anti hK_sing.concaveOn_neg
              ⟨by linarith [hc.1.1], by linarith [hc.1.2]⟩
              ⟨by linarith [hc.2.1], by linarith [hc.2.2]⟩
              ⟨by linarith [hs'.1.1], by linarith [hs'.1.2]⟩
              ⟨by linarith [hs'.2.1], by linarith [hs'.2.2]⟩
              hne_c hne_s (by linarith) (by linarith)
          · have hc := hright i.castSucc l hgt
            have hs' := hright i.succ l (Nat.lt_succ_of_lt hgt)
            simpa only [q, Δ, hsub_eq] using concaveOn_secant_anti hK_sing.concaveOn_pos
              ⟨by linarith [hc.1.1], by linarith [hc.1.2]⟩
              ⟨by linarith [hc.2.1], by linarith [hc.2.2]⟩
              ⟨by linarith [hs'.1.1], by linarith [hs'.1.2]⟩
              ⟨by linarith [hs'.2.1], by linarith [hs'.2.2]⟩
              hne_c hne_s (by linarith) (by linarith)
        exact mul_le_mul_of_nonpos_right (hσ_le i) (by linarith)
    have hqn : κ_pos ≤ q (Fin.last n) := by
      have hm := hright (Fin.last n) l l.2
      have hne : w (Fin.last n) - x l ≠ w (Fin.last n) - y l :=
        sub_ne_zero.mp (hsub_eq (Fin.last n) ▸ hs_ne)
      have hb := (concaveOn_secant_bounds_Icc hK_sing.concaveOn_pos
        (a₀ := η / 2) (a := η) (b := 1 - γ) (b₀ := 1 - γ / 2)
        (by linarith) (by linarith) (by linarith) (by linarith) hm.1 hm.2 hne).1
      simpa only [q, Δ, hsub_eq, κ_pos, show (1 - γ / 2) - (1 - γ) = γ / 2 by ring] using hb
    have hq0 : q 0 ≤ -κ_neg := by
      have hm := hleft 0 l (Nat.zero_le l.1)
      have hne : w 0 - x l ≠ w 0 - y l := sub_ne_zero.mp (hsub_eq 0 ▸ hs_ne)
      have hb := (concaveOn_secant_bounds_Icc hK_sing.concaveOn_neg
        (a₀ := -(1 - γ / 2)) (a := -(1 - γ)) (b := -η) (b₀ := -η / 2)
        (by linarith) (by linarith) (by linarith) (by linarith) hm.1 hm.2 hne).2
      have hrhs : (k (-(1 - γ)) - k (-(1 - γ / 2))) / (-(1 - γ) - -(1 - γ / 2)) = -κ_neg := by
        dsimp [κ_neg]; rw [show -(1 - γ) - -(1 - γ / 2) = γ / 2 by ring]; ring
      simpa only [q, Δ, hsub_eq, hrhs, k] using hb
    calc
      (κ_pos + κ_neg) * |x l - y l|
        ≤ (q (Fin.last n) - q 0) * |x l - y l| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ = |x l - y l| * ∑ i : Fin n, (q i.succ - q i.castSucc) := by
            rw [fin_sum_succ_sub_castSucc, mul_comm]
      _ = ∑ i : Fin n, |x l - y l| * (q i.succ - q i.castSucc) := Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin n, σ i * (Δ i.succ - Δ i.castSucc) := Finset.sum_le_sum fun i _ ↦ hterm_ge i

private lemma exists_mixed_maximizer_family {n : ℕ} {K J : ℝ → WithBot ℝ}
    {r y₀ x y : Fin n → ℝ} {δ γ η : ℝ}
    (hK_sing : IsSingularKernel K) (hJ : IsFieldFunction n J) (hr : ∀ i, 0 < r i)
    (hγ : 0 < γ) (hη : 0 < η)
    (hU_sub' : Metric.ball y₀ δ ⊆ regularitySet K (uscEnvelope J) r)
    (hmargin : ∀ x ∈ Metric.ball y₀ δ, ∀ y ∈ Metric.ball y₀ δ, ∀ j : Fin (n + 1),
      ∀ w ∈ nodeInterval x j,
        sumOfTranslates K (uscEnvelope J) r x w = intervalMax K (uscEnvelope J) r x j →
          w ∈ nodeInterval y j ∧ uscEnvelope J w ≠ ⊥ ∧
          (∀ i : Fin n, j.1 ≤ i.1 →
            w - x i ∈ Set.Icc (-(1 - γ)) (-η) ∧ w - y i ∈ Set.Icc (-(1 - γ)) (-η)) ∧
          (∀ i : Fin n, i.1 < j.1 →
            w - x i ∈ Set.Icc η (1 - γ) ∧ w - y i ∈ Set.Icc η (1 - γ)))
    (hx : x ∈ Metric.ball y₀ δ) (hy : y ∈ Metric.ball y₀ δ) (c : Fin (n + 1) → ℝ) :
    ∃ w : Fin (n + 1) → ℝ,
      (∀ (j : Fin (n + 1)) (i : Fin n), j.1 ≤ i.1 →
        w j - x i ∈ Set.Icc (-(1 - γ)) (-η) ∧ w j - y i ∈ Set.Icc (-(1 - γ)) (-η)) ∧
      (∀ (j : Fin (n + 1)) (i : Fin n), i.1 < j.1 →
        w j - x i ∈ Set.Icc η (1 - γ) ∧ w j - y i ∈ Set.Icc η (1 - γ)) ∧
      ∀ j : Fin (n + 1),
        c j * (∑ l : Fin n, r l * (realVal (K (w j - x l)) - realVal (K (w j - y l)))) ≤
          c j * (realVal (intervalMax K (uscEnvelope J) r x j) -
            realVal (intervalMax K (uscEnvelope J) r y j)) := by
  have hJ' : IsFieldFunction n (uscEnvelope J) := isFieldFunction_uscEnvelope hJ
  have husc := upperSemicontinuousOn_uscEnvelope hJ
  have hx_cl := openSimplex_subset_closedSimplex n (mem_regularitySet_iff.mp (hU_sub' hx)).1
  have hy_cl := openSimplex_subset_closedSimplex n (mem_regularitySet_iff.mp (hU_sub' hy)).1
  choose wx hwx_mem _ hwx_max using
    exists_isMaxOn_nodeInterval hK_sing.toIsKernelFunction hr husc hx_cl
  choose wy hwy_mem _ hwy_max using
    exists_isMaxOn_nodeInterval hK_sing.toIsKernelFunction hr husc hy_cl
  let w : Fin (n + 1) → ℝ := fun j ↦ if 0 ≤ c j then wy j else wx j
  have hw_each : ∀ j : Fin (n + 1),
      (∀ i : Fin n, j.1 ≤ i.1 →
        w j - x i ∈ Set.Icc (-(1 - γ)) (-η) ∧ w j - y i ∈ Set.Icc (-(1 - γ)) (-η)) ∧
      (∀ i : Fin n, i.1 < j.1 →
        w j - x i ∈ Set.Icc η (1 - γ) ∧ w j - y i ∈ Set.Icc η (1 - γ)) ∧
      c j * (∑ l : Fin n, r l * (realVal (K (w j - x l)) - realVal (K (w j - y l)))) ≤
        c j * (realVal (intervalMax K (uscEnvelope J) r x j) -
          realVal (intervalMax K (uscEnvelope J) r y j)) := fun j ↦ by
    by_cases hcj : 0 ≤ c j
    · have hw_eq : w j = wy j := by simp [w, hcj]
      obtain ⟨hw_xj, hJw, hleft, hright⟩ := hmargin y hy x hx j (wy j) (hwy_mem j) (hwy_max j)
      have hsub := intervalMax_sub_le_of_maximizer hK_sing.toIsKernelFunction hJ' hr
        (hU_sub' hx) hw_xj (hwy_max j) hJw
        (kernel_sub_ne_bot_of_margin hK_sing hγ hη (fun i h ↦ (hleft i h).1)
          (fun i h ↦ (hright i h).1))
        (kernel_sub_ne_bot_of_margin hK_sing hγ hη (fun i h ↦ (hleft i h).2)
          (fun i h ↦ (hright i h).2))
      have hgd : (∑ l : Fin n, r l * (realVal (K (w j - x l)) - realVal (K (w j - y l)))) ≤
          realVal (intervalMax K (uscEnvelope J) r x j) -
            realVal (intervalMax K (uscEnvelope J) r y j) := by
        have hneg : -(realVal (intervalMax K (uscEnvelope J) r x j) -
            realVal (intervalMax K (uscEnvelope J) r y j)) ≤
            -(∑ l : Fin n, r l * (realVal (K (w j - x l)) - realVal (K (w j - y l)))) := by
          rw [hw_eq]; convert hsub using 1
          · ring
          · rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        linarith
      exact ⟨fun i hij ↦ hw_eq ▸ ⟨(hleft i hij).2, (hleft i hij).1⟩,
        fun i hij ↦ hw_eq ▸ ⟨(hright i hij).2, (hright i hij).1⟩,
        mul_le_mul_of_nonneg_left hgd hcj⟩
    · have hw_eq : w j = wx j := by simp [w, hcj]
      obtain ⟨hw_yj, hJw, hleft, hright⟩ := hmargin x hx y hy j (wx j) (hwx_mem j) (hwx_max j)
      have hsub := intervalMax_sub_le_of_maximizer hK_sing.toIsKernelFunction hJ' hr
        (hU_sub' hy) hw_yj (hwx_max j) hJw
        (kernel_sub_ne_bot_of_margin hK_sing hγ hη (fun i h ↦ (hleft i h).1)
          (fun i h ↦ (hright i h).1))
        (kernel_sub_ne_bot_of_margin hK_sing hγ hη (fun i h ↦ (hleft i h).2)
          (fun i h ↦ (hright i h).2))
      exact ⟨fun i hij ↦ hw_eq ▸ hleft i hij, fun i hij ↦ hw_eq ▸ hright i hij,
        mul_le_mul_of_nonpos_left (hw_eq ▸ hsub) (le_of_lt (not_le.mp hcj))⟩
  exact ⟨w, fun j i h ↦ (hw_each j).1 i h, fun j i h ↦ (hw_each j).2.1 i h,
    fun j ↦ (hw_each j).2.2⟩

private lemma exists_ball_antilipschitz_diffMap {n : ℕ} (hn : 0 < n) {K J : ℝ → WithBot ℝ}
    {r y₀ : Fin n → ℝ} (hK_sing : IsSingularKernel K) (hK_sm : IsStrictlyMonotoneKernel K)
    (hJ : IsFieldFunction n J) (hr : ∀ i, 0 < r i) (hy₀ : y₀ ∈ regularitySet K J r) :
    ∃ δ > 0, Metric.ball y₀ δ ⊆ regularitySet K J r ∧
      ∃ C : ℝ≥0, ∀ x ∈ Metric.ball y₀ δ, ∀ y ∈ Metric.ball y₀ δ,
        dist x y ≤ C * dist (diffMap K J r x) (diffMap K J r y) := by
  obtain ⟨δ, γ, η, hδ, hγ, hγ_le, hη, hη_le, hU_sub', hmargin⟩ :=
    exists_ball_uniform_margin hn hK_sing hJ hr hy₀
  have hU_sub : Metric.ball y₀ δ ⊆ regularitySet K J r :=
    (regularitySet_uscEnvelope_eq hK_sing hJ hr) ▸ hU_sub'
  let k : ℝ → ℝ := fun t ↦ realVal (K t)
  let κ_pos : ℝ := (k (1 - γ / 2) - k (1 - γ)) / (γ / 2)
  let κ_neg : ℝ := (k (-(1 - γ / 2)) - k (-(1 - γ))) / (γ / 2)
  have hκ_pos : 0 < κ_pos := by
    have hlt_K : K (1 - γ) < K (1 - γ / 2) :=
      hK_sm.strictMonoOn_pos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hne1 : K (1 - γ) ≠ ⊥ := hK_sing.ne_bot_on_pos _ ⟨by linarith, by linarith⟩
    have hne2 : K (1 - γ / 2) ≠ ⊥ := hK_sing.ne_bot_on_pos _ ⟨by linarith, by linarith⟩
    rw [← coe_realVal_of_ne_bot hne1, ← coe_realVal_of_ne_bot hne2, WithBot.coe_lt_coe] at hlt_K
    exact div_pos (sub_pos.mpr hlt_K) (half_pos hγ)
  have hκ_neg : 0 < κ_neg := by
    have hlt_K : K (-(1 - γ)) < K (-(1 - γ / 2)) :=
      hK_sm.strictAntiOn_neg ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hne1 : K (-(1 - γ)) ≠ ⊥ := hK_sing.ne_bot_on_neg _ ⟨by linarith, by linarith⟩
    have hne2 : K (-(1 - γ / 2)) ≠ ⊥ := hK_sing.ne_bot_on_neg _ ⟨by linarith, by linarith⟩
    rw [← coe_realVal_of_ne_bot hne1, ← coe_realVal_of_ne_bot hne2, WithBot.coe_lt_coe] at hlt_K
    exact div_pos (sub_pos.mpr hlt_K) (half_pos hγ)
  let r_min : ℝ := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r
  have hr_min : 0 < r_min := (Finset.lt_inf'_iff ⟨⟨0, hn⟩, Finset.mem_univ _⟩).mpr fun i _ ↦ hr i
  let c₀ : ℝ := r_min * (κ_pos + κ_neg)
  have hc₀ : 0 < c₀ := mul_pos hr_min (add_pos hκ_pos hκ_neg)
  let C : ℝ≥0 := Real.toNNReal ((n : ℝ) / c₀)
  have hC_eq : (C : ℝ) = (n : ℝ) / c₀ := Real.coe_toNNReal _ (by positivity)
  refine ⟨δ, hδ, hU_sub, C, fun x hx y hy ↦ ?_⟩
  have hx_cl := openSimplex_subset_closedSimplex n (mem_regularitySet_iff.mp (hU_sub hx)).1
  have hy_cl := openSimplex_subset_closedSimplex n (mem_regularitySet_iff.mp (hU_sub hy)).1
  let σ : Fin n → ℝ := fun i ↦ if 0 ≤ x i - y i then (-1 : ℝ) else 1
  let σExt : Fin (n + 2) → ℝ := Fin.cases 0 (Fin.lastCases 0 σ)
  let c : Fin (n + 1) → ℝ := fun j ↦ σExt j.castSucc - σExt j.succ
  obtain ⟨w, hleft, hright, hc_ineq⟩ :=
    exists_mixed_maximizer_family hK_sing hJ hr hγ hη hU_sub' hmargin hx hy c
  let d : Fin (n + 1) → ℝ := fun j ↦
    realVal (intervalMax K (uscEnvelope J) r x j) - realVal (intervalMax K (uscEnvelope J) r y j)
  let g' : Fin (n + 1) → ℝ := fun j ↦ ∑ l : Fin n, r l * (k (w j - x l) - k (w j - y l))
  have hlhs_bound : (∑ i : Fin n, σ i * (d i.succ - d i.castSucc)) ≤
      (n : ℝ) * dist (diffMap K J r x) (diffMap K J r y) := by
    refine (Finset.sum_le_sum (g := fun _ ↦ dist (diffMap K J r x) (diffMap K J r y))
      fun i _ ↦ ?_).trans_eq (by simp)
    have hdiff_i : d i.succ - d i.castSucc = diffMap K J r x i - diffMap K J r y i := by
      dsimp [d]
      rw [intervalMax_uscEnvelope_eq hK_sing hJ hr hx_cl i.succ,
        intervalMax_uscEnvelope_eq hK_sing hJ hr hy_cl i.succ,
        intervalMax_uscEnvelope_eq hK_sing hJ hr hx_cl i.castSucc,
        intervalMax_uscEnvelope_eq hK_sing hJ hr hy_cl i.castSucc, diffMap_apply, diffMap_apply]
      ring
    have hσ_abs : |σ i| = 1 := by dsimp [σ]; split_ifs <;> norm_num
    rw [hdiff_i]; refine (le_abs_self _).trans ?_
    rw [abs_mul, hσ_abs, one_mul, ← Real.dist_eq]
    exact dist_le_pi_dist (diffMap K J r x) (diffMap K J r y) i
  have hrhs_chain : (∑ l : Fin n, r l *
      (∑ i : Fin n, σ i * ((k (w i.succ - x l) - k (w i.succ - y l)) -
        (k (w i.castSucc - x l) - k (w i.castSucc - y l))))) ≤
      ∑ i : Fin n, σ i * (d i.succ - d i.castSucc) := by
    have hswap : (∑ l : Fin n, r l *
        (∑ i : Fin n, σ i * ((k (w i.succ - x l) - k (w i.succ - y l)) -
          (k (w i.castSucc - x l) - k (w i.castSucc - y l))))) =
        ∑ i : Fin n, σ i * (g' i.succ - g' i.castSucc) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [g']; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hswap, sum_by_parts_fin σ g', sum_by_parts_fin σ d]
    exact Finset.sum_le_sum fun j _ ↦ hc_ineq j
  rw [dist_pi_le_iff (by positivity)]
  intro l₀
  have hsingle : c₀ * dist (x l₀) (y l₀) ≤
      (n : ℝ) * dist (diffMap K J r x) (diffMap K J r y) := by
    calc
      c₀ * dist (x l₀) (y l₀)
        = r_min * ((κ_pos + κ_neg) * |x l₀ - y l₀|) := by rw [Real.dist_eq]; dsimp [c₀]; ring
      _ ≤ r l₀ * ((κ_pos + κ_neg) * |x l₀ - y l₀|) :=
            mul_le_mul_of_nonneg_right (Finset.inf'_le r (Finset.mem_univ l₀))
              (mul_nonneg (add_pos hκ_pos hκ_neg).le (abs_nonneg _))
      _ ≤ ∑ l : Fin n, r l * ((κ_pos + κ_neg) * |x l - y l|) :=
            Finset.single_le_sum (f := fun l : Fin n ↦ r l * ((κ_pos + κ_neg) * |x l - y l|))
              (fun l _ ↦ mul_nonneg (hr l).le
                (mul_nonneg (add_pos hκ_pos hκ_neg).le (abs_nonneg _))) (Finset.mem_univ l₀)
      _ ≤ ∑ l : Fin n, r l * (∑ i : Fin n, σ i * ((k (w i.succ - x l) - k (w i.succ - y l)) -
            (k (w i.castSucc - x l) - k (w i.castSucc - y l)))) :=
            Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
              (inner_chord_sum_ge hK_sing hη hη_le hleft hright l) (hr l).le
      _ ≤ (n : ℝ) * dist (diffMap K J r x) (diffMap K J r y) := hrhs_chain.trans hlhs_bound
  rw [hC_eq, div_mul_eq_mul_div, le_div_iff₀ hc₀]; linarith

/-! ### 5. Properness, Invariance of Domain, and the Global Homeomorphism -/

private lemma abs_sub_le_two_mul_of_succ_sub_le {n : ℕ} {m : Fin (n + 1) → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hstep : ∀ k : Fin n, |m k.succ - m k.castSucc| ≤ R)
    (i j : Fin (n + 1)) : |m i - m j| ≤ 2 * (n : ℝ) * R := by
  have hzero : ∀ l : Fin (n + 1), |m l - m 0| ≤ (l.1 : ℝ) * R := by
    refine Fin.induction (by simp) fun k ih ↦ ?_
    have htri : |m k.succ - m 0| ≤ |m k.succ - m k.castSucc| + |m k.castSucc - m 0| := by
      rw [show m k.succ - m 0 = (m k.succ - m k.castSucc) + (m k.castSucc - m 0) by ring]
      exact abs_add_le _ _
    have hval : (k.succ.1 : ℝ) * R = R + (k.castSucc.1 : ℝ) * R := by
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
    linarith [hstep k]
  have hi_le := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ i.2)) hR
  have hj_le := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ j.2)) hR
  have htri : |m i - m j| ≤ |m i - m 0| + |m j - m 0| := by
    rw [show m i - m j = (m i - m 0) - (m j - m 0) by ring]; exact abs_sub _ _
  linarith [hzero i, hzero j]

/-- For any singular kernel $K$, $n$-field function $J$, and positive weights $r_i > 0$, the
restricted difference map $\Phi|_Y : Y \to \mathbb{R}^n$ is a proper map. -/
theorem isProperMap_diffMapRestrict {n : ℕ} {K J : ℝ → WithBot ℝ} {r : Fin n → ℝ}
    (hK_sing : IsSingularKernel K) (hJ : IsFieldFunction n J) (hr : ∀ i, 0 < r i) :
    IsProperMap (diffMapRestrict K J r) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨continuous_diffMapRestrict hK_sing hJ hr, fun {C} hC ↦ ?_⟩
  let Q : Set (Fin n → ℝ) := {y ∈ regularitySet K J r | diffMap K J r y ∈ C}
  have hQ_img : (((↑) : regularitySet K J r → Fin n → ℝ) '' (diffMapRestrict K J r ⁻¹' C)) = Q := by
    ext y; exact ⟨by rintro ⟨z, hz, rfl⟩; exact ⟨z.2, hz⟩, fun ⟨hy, hCy⟩ ↦ ⟨⟨y, hy⟩, hCy, rfl⟩⟩
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, hQ_img]
  have hQ_cl : Q ⊆ closedSimplex n := fun y hy ↦
    openSimplex_subset_closedSimplex n (mem_regularitySet_iff.mp hy.1).1
  refine (isCompact_closedSimplex n).of_isClosed_subset (closure_subset_iff_isClosed.mp ?_) hQ_cl
  obtain ⟨R', hR'⟩ := hC.isBounded.subset_closedBall (0 : Fin n → ℝ)
  let R : ℝ := max R' 0; have hR0 : 0 ≤ R := le_max_right R' 0
  have hC_bound : ∀ v ∈ C, ∀ k : Fin n, |v k| ≤ R := fun v hv k ↦
    (Real.norm_eq_abs (v k) ▸ norm_le_pi_norm v k).trans
      ((mem_closedBall_zero_iff.mp (hR' hv)).trans (le_max_left R' 0))
  intro y₀ hy₀_cl
  have hy₀_simplex := closure_minimal hQ_cl (isClosed_closedSimplex n) hy₀_cl
  have hQ_ineq : ∀ y ∈ Q, ∀ j : Fin (n + 1),
      ((maxIntervalMaxReal K J r y - 2 * (n : ℝ) * R : ℝ) : WithBot ℝ) ≤
        intervalMax K J r y j := by
    intro y ⟨hyY, hyC⟩ j
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : Fin (n + 1) ↦ intervalMax K J r y i)
    have hm_max : realVal (intervalMax K J r y i₀) = maxIntervalMaxReal K J r y := by
      rw [maxIntervalMaxReal_def, maxIntervalMax_def, hi₀]
    have hdiff := abs_sub_le_two_mul_of_succ_sub_le (m := fun l ↦ realVal (intervalMax K J r y l))
      hR0 (fun k ↦ diffMap_apply K J r y k ▸ hC_bound (diffMap K J r y) hyC k) i₀ j
    rw [← coe_realVal_of_ne_bot ((mem_regularitySet_iff.mp hyY).2 j), WithBot.coe_le_coe]
    linarith [le_abs_self (realVal (intervalMax K J r y i₀) - realVal (intervalMax K J r y j))]
  have hne_nhds : (𝓝[Q] y₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy₀_cl
  have hy₀_ineq : ∀ j : Fin (n + 1),
      ((maxIntervalMaxReal K J r y₀ - 2 * (n : ℝ) * R : ℝ) : WithBot ℝ) ≤
        intervalMax K J r y₀ j := fun j ↦
    le_of_tendsto_of_tendsto
      ((WithBot.continuous_coe.comp_continuousOn
        ((continuousOn_maxIntervalMaxReal hK_sing hJ hr).sub continuousOn_const) y₀
        hy₀_simplex).mono hQ_cl)
      (((continuousOn_intervalMax hK_sing hJ hr j) y₀ hy₀_simplex).mono hQ_cl)
      (eventually_mem_nhdsWithin.mono fun z hz ↦ hQ_ineq z hz j)
  have hy₀_ne_bot : ∀ j : Fin (n + 1), intervalMax K J r y₀ j ≠ ⊥ := fun j ↦
    ne_bot_of_le_ne_bot WithBot.coe_ne_bot (hy₀_ineq j)
  have hy₀_open : y₀ ∈ openSimplex n := by
    by_contra hnot; obtain ⟨j, hj⟩ := hK_sing.exists_intervalMax_eq_bot_of_mem_degenerateSimplex J r
      (mem_degenerateSimplex_iff.mpr ⟨hy₀_simplex, hnot⟩); exact hy₀_ne_bot j hj
  have hy₀_reg : y₀ ∈ regularitySet K J r := mem_regularitySet_iff.mpr ⟨hy₀_open, hy₀_ne_bot⟩
  have ht_diff : Tendsto (diffMap K J r) (𝓝[Q] y₀) (𝓝 (diffMap K J r y₀)) :=
    ((continuousOn_diffMap hK_sing hJ hr) y₀ hy₀_reg).mono fun _ hy ↦ hy.1
  exact ⟨hy₀_reg, hC.isClosed.mem_of_tendsto ht_diff
    (eventually_mem_nhdsWithin.mono fun _ hz ↦ hz.2)⟩

/-- For any singular, strictly monotone kernel $K$, $n$-field function $J$, and positive weights
$r_i > 0$, the restricted difference map $\Phi|_Y : Y \to \mathbb{R}^n$ is a local homeomorphism. -/
theorem isLocalHomeomorph_diffMapRestrict {n : ℕ} {K J : ℝ → WithBot ℝ} {r : Fin n → ℝ}
    (hK_sing : IsSingularKernel K) (hK_sm : IsStrictlyMonotoneKernel K)
    (hJ : IsFieldFunction n J) (hr : ∀ i, 0 < r i) :
    IsLocalHomeomorph (diffMapRestrict K J r) := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]; intro y
  have hloc_inj : ∃ U : Set (Fin n → ℝ), IsOpen U ∧ y.1 ∈ U ∧ U ⊆ regularitySet K J r ∧
      Set.InjOn (diffMap K J r) U := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨regularitySet K J r, isOpen_regularitySet hK_sing hJ (fun i ↦ (hr i).le), y.2,
        Subset.rfl, fun x₁ _ x₂ _ _ ↦ Subsingleton.elim x₁ x₂⟩
    · obtain ⟨δ, hδ, hU_sub, C, hanti⟩ :=
        exists_ball_antilipschitz_diffMap hn hK_sing hK_sm hJ hr y.2
      refine ⟨Metric.ball y.1 δ, Metric.isOpen_ball, Metric.mem_ball_self hδ, hU_sub,
        fun x₁ hx₁ x₂ hx₂ heq ↦ dist_le_zero.mp ?_⟩
      have hd := hanti x₁ hx₁ x₂ hx₂; rwa [heq, dist_self, mul_zero] at hd
  obtain ⟨U, hU_open, hyU, hUY, hinj⟩ := hloc_inj
  have hembU := hU_open.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn (E := Fin n → ℝ)
    (F := Fin n → ℝ) ((continuousOn_diffMap hK_sing hJ hr).mono hUY) hinj rfl
  let V : Set (regularitySet K J r) := ((↑) : regularitySet K J r → Fin n → ℝ) ⁻¹' U
  let eVU : V ≃ₜ U :=
    { toFun := fun z ↦ ⟨z.1.1, z.2⟩, invFun := fun u ↦ ⟨⟨u.1, hUY u.2⟩, u.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact ⟨V, (isOpen_induced hU_open).mem_nhds hyU, hembU.comp eVU.isOpenEmbedding⟩

/-- The interval maxima difference map $\Phi$ restricted to the regularity set $Y$ as a global
homeomorphism $Y \simeq_{\mathrm{t}} \mathbb{R}^n$ for any singular, strictly monotone kernel $K$,
$n$-field function $J$, and positive weights $r_i > 0$. -/
noncomputable def diffMapHomeomorph {n : ℕ} {K J : ℝ → WithBot ℝ} {r : Fin n → ℝ}
    (hK_sing : IsSingularKernel K) (hK_sm : IsStrictlyMonotoneKernel K)
    (hJ : IsFieldFunction n J) (hr : ∀ i, 0 < r i) : regularitySet K J r ≃ₜ (Fin n → ℝ) :=
  let _ := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_regularitySet hK_sing hJ (fun i ↦ (hr i).le))
  (isLocalHomeomorph_diffMapRestrict hK_sing hK_sm hJ hr).toHomeomorphOfIsProperMap
    (isProperMap_diffMapRestrict hK_sing hJ hr)

theorem diffMapHomeomorph_def {n : ℕ} {K J : ℝ → WithBot ℝ} {r : Fin n → ℝ}
    (hK_sing : IsSingularKernel K) (hK_sm : IsStrictlyMonotoneKernel K)
    (hJ : IsFieldFunction n J) (hr : ∀ i, 0 < r i) :
    ⇑(diffMapHomeomorph hK_sing hK_sm hJ hr) = diffMapRestrict K J r := by rfl

@[simp, grind =]
theorem diffMapHomeomorph_apply {n : ℕ} {K J : ℝ → WithBot ℝ} {r : Fin n → ℝ}
    (hK_sing : IsSingularKernel K) (hK_sm : IsStrictlyMonotoneKernel K)
    (hJ : IsFieldFunction n J) (hr : ∀ i, 0 < r i) (y : regularitySet K J r) :
    diffMapHomeomorph hK_sing hK_sm hJ hr y = diffMap K J r y.1 := by rfl

@[simp, grind =]
theorem diffMap_diffMapHomeomorph_symm {n : ℕ} {K J : ℝ → WithBot ℝ} {r : Fin n → ℝ}
    (hK_sing : IsSingularKernel K) (hK_sm : IsStrictlyMonotoneKernel K)
    (hJ : IsFieldFunction n J) (hr : ∀ i, 0 < r i) (v : Fin n → ℝ) :
    diffMap K J r ((diffMapHomeomorph hK_sing hK_sm hJ hr).symm v).1 = v :=
  (diffMapHomeomorph hK_sing hK_sm hJ hr).apply_symm_apply v

@[simp]
theorem diffMapHomeomorph_symm_diffMap {n : ℕ} {K J : ℝ → WithBot ℝ} {r : Fin n → ℝ}
    (hK_sing : IsSingularKernel K) (hK_sm : IsStrictlyMonotoneKernel K)
    (hJ : IsFieldFunction n J) (hr : ∀ i, 0 < r i) (y : regularitySet K J r) :
    (diffMapHomeomorph hK_sing hK_sm hJ hr).symm (diffMap K J r y.1) = y :=
  (diffMapHomeomorph hK_sing hK_sm hJ hr).symm_apply_apply y

/-- For any singular, strictly monotone kernel $K$, $n$-field function $J$, and positive weights
$r_i > 0$, `diffMapHomeomorph` is locally Lipschitz. -/
theorem locallyLipschitz_diffMapHomeomorph {n : ℕ} {K J : ℝ → WithBot ℝ} {r : Fin n → ℝ}
    (hK_sing : IsSingularKernel K) (hK_sm : IsStrictlyMonotoneKernel K)
    (hJ : IsFieldFunction n J) (hr : ∀ i, 0 < r i) :
    LocallyLipschitz (diffMapHomeomorph hK_sing hK_sm hJ hr) :=
  locallyLipschitz_diffMapRestrict hK_sing hJ hr

/-- For any singular, strictly monotone kernel $K$, $n$-field function $J$, and positive weights
$r_i > 0$, the inverse homeomorphism
`(diffMapHomeomorph hK_sing hK_sm hJ hr).symm : (Fin n → ℝ) → regularitySet K J r`
is locally Lipschitz. -/
theorem locallyLipschitz_diffMapHomeomorph_symm {n : ℕ} {K J : ℝ → WithBot ℝ} {r : Fin n → ℝ}
    (hK_sing : IsSingularKernel K) (hK_sm : IsStrictlyMonotoneKernel K)
    (hJ : IsFieldFunction n J) (hr : ∀ i, 0 < r i) :
    LocallyLipschitz (diffMapHomeomorph hK_sing hK_sm hJ hr).symm := by
  let e := diffMapHomeomorph hK_sing hK_sm hJ hr
  intro v
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, Set.univ, Filter.univ_mem, LipschitzOnWith.of_dist_le_mul fun v₁ _ v₂ _ ↦ ?_⟩
    simp [Subsingleton.elim v₁ v₂]
  · let y : regularitySet K J r := e.symm v
    obtain ⟨δ, hδ, _, C, hanti⟩ := exists_ball_antilipschitz_diffMap hn hK_sing hK_sm hJ hr y.2
    let W : Set (Fin n → ℝ) :=
      e.symm ⁻¹' (((↑) : regularitySet K J r → Fin n → ℝ) ⁻¹' Metric.ball y.1 δ)
    have hW_open : IsOpen W := (isOpen_induced Metric.isOpen_ball).preimage e.symm.continuous
    refine ⟨C, W, hW_open.mem_nhds (Metric.mem_ball_self hδ),
      LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
    have hd := hanti (e.symm u₁).1 hu₁ (e.symm u₂).1 hu₂
    dsimp only [e] at hd
    rwa [diffMap_diffMapHomeomorph_symm, diffMap_diffMapHomeomorph_symm, ← Subtype.dist_eq] at hd

/-! ### 6. Bijectivity, Unique Preimages, and Simple Connectedness Corollaries -/

/-- For any singular, strictly monotone kernel $K$, $n$-field function $J$, and positive weights
$r_i > 0$, the restricted difference map $\Phi|_Y : Y \to \mathbb{R}^n$ is bijective. -/
theorem bijective_diffMapRestrict {n : ℕ} {K J : ℝ → WithBot ℝ} {r : Fin n → ℝ}
    (hK_sing : IsSingularKernel K) (hK_sm : IsStrictlyMonotoneKernel K)
    (hJ : IsFieldFunction n J) (hr : ∀ i, 0 < r i) :
    Function.Bijective (diffMapRestrict K J r) :=
  (diffMapHomeomorph hK_sing hK_sm hJ hr).bijective

/-- For any singular, strictly monotone kernel $K$, $n$-field function $J$, and positive weights
$r_i > 0$, the difference map $\Phi$ is injective on the regularity set $Y$. -/
theorem injOn_diffMap_regularitySet {n : ℕ} {K J : ℝ → WithBot ℝ} {r : Fin n → ℝ}
    (hK_sing : IsSingularKernel K) (hK_sm : IsStrictlyMonotoneKernel K)
    (hJ : IsFieldFunction n J) (hr : ∀ i, 0 < r i) :
    Set.InjOn (diffMap K J r) (regularitySet K J r) := fun x hx y hy heq ↦
  congrArg Subtype.val ((diffMapHomeomorph hK_sing hK_sm hJ hr).injective (a₁ := ⟨x, hx⟩)
    (a₂ := ⟨y, hy⟩) heq)

/-- For any singular, strictly monotone kernel $K$, $n$-field function $J$, and positive weights
$r_i > 0$, the difference map $\Phi$ maps $Y$ surjectively onto $\mathbb{R}^n$. -/
theorem surjOn_diffMap_regularitySet {n : ℕ} {K J : ℝ → WithBot ℝ} {r : Fin n → ℝ}
    (hK_sing : IsSingularKernel K) (hK_sm : IsStrictlyMonotoneKernel K)
    (hJ : IsFieldFunction n J) (hr : ∀ i, 0 < r i) :
    Set.SurjOn (diffMap K J r) (regularitySet K J r) Set.univ := fun v _ ↦
  ⟨((diffMapHomeomorph hK_sing hK_sm hJ hr).symm v).1,
    ((diffMapHomeomorph hK_sing hK_sm hJ hr).symm v).2,
    diffMap_diffMapHomeomorph_symm hK_sing hK_sm hJ hr v⟩

/-- For any singular, strictly monotone kernel $K$, $n$-field function $J$, positive weights
$r_i > 0$, and target vector $\mathbf{v} \in \mathbb{R}^n$, there exists a unique node system
$\mathbf{w} \in Y$ such that $\Phi(\mathbf{w}) = \mathbf{v}$. -/
theorem existsUnique_mem_regularitySet_diffMap_eq {n : ℕ} {K J : ℝ → WithBot ℝ} {r : Fin n → ℝ}
    (hK_sing : IsSingularKernel K) (hK_sm : IsStrictlyMonotoneKernel K)
    (hJ : IsFieldFunction n J) (hr : ∀ i, 0 < r i) (v : Fin n → ℝ) :
    ∃! w ∈ regularitySet K J r, diffMap K J r w = v := by
  let e := diffMapHomeomorph hK_sing hK_sm hJ hr
  refine ⟨(e.symm v).1, ⟨(e.symm v).2, diffMap_diffMapHomeomorph_symm hK_sing hK_sm hJ hr v⟩, ?_⟩
  rintro w ⟨hw, rfl⟩
  exact congrArg Subtype.val (diffMapHomeomorph_symm_diffMap hK_sing hK_sm hJ hr ⟨w, hw⟩).symm

/-- For any singular kernel $K$, $n$-field function $J$, and nonnegative weights $r_i \ge 0$, the
regularity set $Y$ is simply connected. -/
theorem isSimplyConnected_regularitySet {n : ℕ} {K J : ℝ → WithBot ℝ} {r : Fin n → ℝ}
    (hK_sing : IsSingularKernel K) (hJ : IsFieldFunction n J) (hr : ∀ i, 0 ≤ r i) :
    IsSimplyConnected (regularitySet K J r) := by
  rw [(regularitySet_eq_interlacingSet hK_sing hJ hr).trans
    (regularitySet_eq_interlacingSet isSingularKernel_logKernel hJ (fun _ ↦ zero_le_one)).symm]
  exact (diffMapHomeomorph isSingularKernel_logKernel isStrictlyMonotoneKernel_logKernel hJ
    (fun _ ↦ zero_lt_one)).toHomotopyEquiv.simplyConnectedSpace

end Papers.arxiv_2112_10169

end
