module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Bielawski, Thiparat Chotibut,
   Fryderyk Falniowski, Grzegorz Kosiorowski, Michał Misiurewicz, Georgios Piliouras,
   "Follow-the-Regularized-Leader Routes to Chaos in Routing Games", arXiv:2102.07974 (v2),
   https://arxiv.org/abs/2102.07974. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Interval.PiecewiseMonotone
public import PaperLib.Dynamics.TopologicalEntropy.IterateProduct
public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy

import Mathlib.Analysis.Convex.Basic
import Mathlib.Dynamics.TopologicalEntropy.NetEntropy

/-!
# Misiurewicz–Szlenk Topological Entropy Theorem for Piecewise Monotone Interval Maps

This module formalizes Section 5, Theorem 5.2 (Misiurewicz–Szlenk, 1980) of
*Follow-the-Regularized-Leader Routes to Chaos in Routing Games* (Bielawski, Chotibut, Falniowski,
Kosiorowski, Misiurewicz, and Piliouras, arXiv:2102.07974v2), under standard Lean axioms:
for any continuous piecewise monotone self-map $f : \mathbb{R} \to \mathbb{R}$ of a compact
interval $[u, v]$, the Bowen–Dinaburg / Adler–Konheim–McAndrew topological entropy
`Dynamics.coverEntropy f (Set.Icc u v)` equals both the limit and the infimum of the normalized
logarithmic lap counts $\frac{1}{n} \log \ell(f^{[n]}; [u, v])$.

## Main declarations

* `Papers.arxiv_2102_07974.misiurewicz_szlenk_lapGrowthRate`: convergence of
  $\frac{1}{n} \log \ell(f^{[n]}; [u, v])$ to the infimum `Dynamics.lapGrowthRate f u v`.
* `Papers.arxiv_2102_07974.misiurewicz_szlenk_topologicalEntropy`: equality of topological
  entropy `Dynamics.coverEntropy f (Set.Icc u v)` with
  `((Dynamics.lapGrowthRate f u v : ℝ) : EReal)`.
* `Papers.arxiv_2102_07974.misiurewicz_szlenk_theorem`: combined Theorem 5.2 equating
  `Dynamics.coverEntropy f (Set.Icc u v)`, `Dynamics.lapGrowthRate f u v`, the limit
  $\lim_{n \to \infty} \frac{1}{n} \log \ell(f^{[n]}; [u, v])$, and
  $\inf_{n \ge 1} \frac{1}{n} \log \ell(f^{[n]}; [u, v])$.

## Source correspondence

* Section 5 (`\label{ssec:chaos}`), Theorem 5.2 (Misiurewicz–Szlenk):
  `misiurewicz_szlenk_lapGrowthRate`, `misiurewicz_szlenk_topologicalEntropy`,
  `misiurewicz_szlenk_theorem`.
-/

@[expose] public section

namespace Papers.arxiv_2102_07974

open Set Function Filter Topology
open scoped ENNReal Uniformity

/-- **Misiurewicz–Szlenk lap growth convergence**: for a continuous piecewise monotone self-map
$f : \mathbb{R} \to \mathbb{R}$ of $[u, v]$, the normalized logarithmic minimal monotone partition
cardinality $\frac{1}{n} \log \ell(f^{[n]}; [u, v])$ converges as $n \to \infty$ to
$\inf_{n \ge 1} \frac{1}{n} \log \ell(f^{[n]}; [u, v])$. -/
theorem misiurewicz_szlenk_lapGrowthRate {f : ℝ → ℝ} {u v : ℝ}
    (hf_pm : Dynamics.IsPiecewiseMonotoneOnIcc f u v)
    (hf_cont : ContinuousOn f (Icc u v))
    (hmaps : MapsTo f (Icc u v) (Icc u v)) :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.log (Dynamics.lapNumber (f^[n]) u v : ℝ) / (n : ℝ))
      Filter.atTop (nhds (Dynamics.lapGrowthRate f u v)) ∧
    Dynamics.lapGrowthRate f u v =
      sInf ((fun n : ℕ ↦ Real.log (Dynamics.lapNumber (f^[n]) u v : ℝ) / (n : ℝ)) '' Ici 1) :=
  ⟨Dynamics.tendsto_log_lapNumber_div_atTop hf_pm hf_cont hmaps,
    Dynamics.lapGrowthRate_def f u v⟩

private lemma convex_preimage_Icc_of_isMonotoneOnSet {C : Set ℝ} {h : ℝ → ℝ} {a b : ℝ}
    (hC : Convex ℝ C) (hh : Dynamics.IsMonotoneOnSet h C) :
    Convex ℝ {x ∈ C | h x ∈ Icc a b} := by
  intro x hx y hy t₁ t₂ ht₁ ht₂ ht12
  refine ⟨hC hx.1 hy.1 ht₁ ht₂ ht12, ?_⟩
  rcases le_total x y with hxy | hyx
  · have hxz : x ≤ t₁ • x + t₂ • y := by
      rw [smul_eq_mul, smul_eq_mul]
      have h1 : t₁ = 1 - t₂ := by linarith
      have h2 : 0 ≤ t₂ * (y - x) := mul_nonneg ht₂ (sub_nonneg.mpr hxy)
      have h3 : (1 - t₂) * x + t₂ * y - x = t₂ * (y - x) := by ring
      rw [h1]; linarith
    have hzy : t₁ • x + t₂ • y ≤ y := by
      rw [smul_eq_mul, smul_eq_mul]
      have h1 : t₂ = 1 - t₁ := by linarith
      have h2 : 0 ≤ t₁ * (y - x) := mul_nonneg ht₁ (sub_nonneg.mpr hxy)
      have h3 : y - (t₁ * x + (1 - t₁) * y) = t₁ * (y - x) := by ring
      rw [h1]; linarith
    rcases hh with hmono | hanti
    · exact ⟨hx.2.1.trans (hmono hx.1 (hC hx.1 hy.1 ht₁ ht₂ ht12) hxz),
        (hmono (hC hx.1 hy.1 ht₁ ht₂ ht12) hy.1 hzy).trans hy.2.2⟩
    · exact ⟨hy.2.1.trans (hanti (hC hx.1 hy.1 ht₁ ht₂ ht12) hy.1 hzy),
        (hanti hx.1 (hC hx.1 hy.1 ht₁ ht₂ ht12) hxz).trans hx.2.2⟩
  · have hyz : y ≤ t₁ • x + t₂ • y := by
      rw [smul_eq_mul, smul_eq_mul]
      have h1 : t₂ = 1 - t₁ := by linarith
      have h2 : 0 ≤ t₁ * (x - y) := mul_nonneg ht₁ (sub_nonneg.mpr hyx)
      have h3 : (t₁ * x + (1 - t₁) * y) - y = t₁ * (x - y) := by ring
      rw [h1]; linarith
    have hzx : t₁ • x + t₂ • y ≤ x := by
      rw [smul_eq_mul, smul_eq_mul]
      have h1 : t₁ = 1 - t₂ := by linarith
      have h2 : 0 ≤ t₂ * (x - y) := mul_nonneg ht₂ (sub_nonneg.mpr hyx)
      have h3 : x - ((1 - t₂) * x + t₂ * y) = t₂ * (x - y) := by ring
      rw [h1]; linarith
    rcases hh with hmono | hanti
    · exact ⟨hy.2.1.trans (hmono hy.1 (hC hx.1 hy.1 ht₁ ht₂ ht12) hyz),
        (hmono (hC hx.1 hy.1 ht₁ ht₂ ht12) hx.1 hzx).trans hx.2.2⟩
    · exact ⟨hx.2.1.trans (hanti (hC hx.1 hy.1 ht₁ ht₂ ht12) hx.1 hzx),
        (hanti hy.1 (hC hx.1 hy.1 ht₁ ht₂ ht12) hyz).trans hy.2.2⟩

private lemma isMonotoneOnSet_comp_of_mapsTo {S T : Set ℝ} {f g : ℝ → ℝ}
    (hf : Dynamics.IsMonotoneOnSet f S) (hmaps : MapsTo f S T)
    (hg : Dynamics.IsMonotoneOnSet g T) :
    Dynamics.IsMonotoneOnSet (g ∘ f) S := by
  rcases hf with hf_m | hf_a <;> rcases hg with hg_m | hg_a
  · exact Or.inl fun x hx y hy hxy ↦ hg_m (hmaps hx) (hmaps hy) (hf_m hx hy hxy)
  · exact Or.inr fun x hx y hy hxy ↦ hg_a (hmaps hx) (hmaps hy) (hf_m hx hy hxy)
  · exact Or.inr fun x hx y hy hxy ↦ hg_m (hmaps hy) (hmaps hx) (hf_a hx hy hxy)
  · exact Or.inl fun x hx y hy hxy ↦ hg_a (hmaps hy) (hmaps hx) (hf_a hx hy hxy)

private lemma lapCylinder_convex_and_monotone {g : ℝ → ℝ} {u v : ℝ} {M : ℕ}
    {s : Fin (M + 1) → ℝ} (hs : Dynamics.IsLapSubdivision g u v s) :
    ∀ (k : ℕ) (i : Fin k → Fin M),
      Convex ℝ {x ∈ Icc u v | ∀ t : Fin k, g^[t.1] x ∈ Icc (s (i t).castSucc) (s (i t).succ)} ∧
      (∀ t : Fin k, Dynamics.IsMonotoneOnSet (g^[t.1])
        {x ∈ Icc u v | ∀ r : Fin k, g^[r.1] x ∈ Icc (s (i r).castSucc) (s (i r).succ)}) ∧
      Dynamics.IsMonotoneOnSet (g^[k])
        {x ∈ Icc u v | ∀ r : Fin k, g^[r.1] x ∈ Icc (s (i r).castSucc) (s (i r).succ)}
  | 0, i => by
    have hC0 : {x ∈ Icc u v | ∀ t : Fin 0,
        g^[t.1] x ∈ Icc (s (i t).castSucc) (s (i t).succ)} = Icc u v := by
      ext x; simp
    rw [hC0]
    exact ⟨convex_Icc u v, fun t ↦ Fin.elim0 t, Or.inl monotoneOn_id⟩
  | k + 1, i => by
    obtain ⟨hC_conv, hC_prev, hC_gk⟩ := lapCylinder_convex_and_monotone hs k (Fin.init i)
    set Ck := {x ∈ Icc u v | ∀ t : Fin k,
      g^[t.1] x ∈ Icc (s (Fin.init i t).castSucc) (s (Fin.init i t).succ)}
    set Ck1 := {x ∈ Icc u v | ∀ t : Fin (k + 1),
      g^[t.1] x ∈ Icc (s (i t).castSucc) (s (i t).succ)}
    have hCk1_eq : Ck1 = {x ∈ Ck | g^[k] x ∈ Icc (s (i (Fin.last k)).castSucc)
        (s (i (Fin.last k)).succ)} := by
      ext x
      simp only [Ck1, Ck, mem_ofPred_eq, Fin.forall_fin_succ', Fin.init_def]
      tauto
    have hsub : Ck1 ⊆ Ck := by rw [hCk1_eq]; exact fun _ hx ↦ hx.1
    refine ⟨?_, ?_, ?_⟩
    · rw [hCk1_eq]
      exact convex_preimage_Icc_of_isMonotoneOnSet hC_conv hC_gk
    · intro t
      refine Fin.lastCases ?_ ?_ t
      · exact hC_gk.mono hsub
      · intro j
        simpa [Fin.init_def] using (hC_prev j).mono hsub
    · have hmaps_last : MapsTo (g^[k]) Ck1
          (Icc (s (i (Fin.last k)).castSucc) (s (i (Fin.last k)).succ)) := by
        rw [hCk1_eq]; exact fun _ hx ↦ hx.2
      rw [Function.iterate_succ']
      exact isMonotoneOnSet_comp_of_mapsTo (hC_gk.mono hsub) hmaps_last
        (hs.isMonotoneOnSet (i (Fin.last k)))

private lemma nat_jumps_le_of_monotone {m K : ℕ} (hK : 1 ≤ K)
    {φ : Fin m → ℕ} (hbd : ∀ a : Fin m, φ a < K) (hm : Monotone φ) :
    (Finset.univ.filter (fun j : Fin (m - 1) ↦
      φ ⟨j.1, by omega⟩ ≠ φ ⟨j.1 + 1, by omega⟩)).card ≤ K := by
  cases m with
  | zero => simp
  | succ d =>
    have hsum : (∑ j : Fin d, (φ ⟨j.1 + 1, by omega⟩ - φ ⟨j.1, by omega⟩)) < K := by
      have htel : ∀ r : ℕ, (hr : r ≤ d) →
          (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < r),
            (φ ⟨j.1 + 1, by omega⟩ - φ ⟨j.1, by omega⟩)) =
            φ ⟨r, Nat.lt_succ_of_le hr⟩ - φ ⟨0, Nat.zero_lt_succ d⟩ := by
        intro r
        induction r with
        | zero => intro _; simp
        | succ r ih =>
          intro hr
          have hsplit : Finset.univ.filter (fun j : Fin d ↦ j.1 < r + 1) =
              insert ⟨r, by omega⟩ (Finset.univ.filter (fun j : Fin d ↦ j.1 < r)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]
            omega
          rw [hsplit, Finset.sum_insert (by simp), ih (by omega)]
          have hle1 : φ ⟨0, Nat.zero_lt_succ d⟩ ≤ φ ⟨r, by omega⟩ :=
            hm (Fin.mk_le_mk.mpr (Nat.zero_le r))
          have hle2 : φ ⟨r, by omega⟩ ≤ φ ⟨r + 1, Nat.lt_succ_of_le hr⟩ :=
            hm (Fin.mk_le_mk.mpr (Nat.le_succ r))
          exact Nat.sub_add_sub_cancel hle2 hle1
      have hall : Finset.univ.filter (fun j : Fin d ↦ j.1 < d) = Finset.univ := by
        ext j; simp
      have h := htel d le_rfl
      rw [hall] at h
      have hlt := hbd ⟨d, Nat.lt_succ_self d⟩
      omega
    have hle_sum : (Finset.univ.filter (fun j : Fin d ↦
        φ ⟨j.1, by omega⟩ ≠ φ ⟨j.1 + 1, by omega⟩)).card ≤
        ∑ j : Fin d, (φ ⟨j.1 + 1, by omega⟩ - φ ⟨j.1, by omega⟩) := by
      rw [Finset.card_eq_sum_ones]
      calc
        (∑ _j ∈ Finset.univ.filter (fun j : Fin d ↦
            φ ⟨j.1, by omega⟩ ≠ φ ⟨j.1 + 1, by omega⟩), 1)
          ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦
              φ ⟨j.1, by omega⟩ ≠ φ ⟨j.1 + 1, by omega⟩),
              (φ ⟨j.1 + 1, by omega⟩ - φ ⟨j.1, by omega⟩) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hne := (Finset.mem_filter.mp hj).2
            have hle : φ ⟨j.1, by omega⟩ ≤ φ ⟨j.1 + 1, by omega⟩ :=
              hm (Fin.mk_le_mk.mpr (Nat.le_succ j.1))
            exact Nat.succ_le_of_lt (Nat.sub_pos_of_lt (lt_of_le_of_ne hle hne))
        _ ≤ ∑ j : Fin d, (φ ⟨j.1 + 1, by omega⟩ - φ ⟨j.1, by omega⟩) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    exact (hle_sum.trans_lt hsum).le

private lemma nat_jumps_le_of_monotone_or_antitone {m K : ℕ} (hK : 1 ≤ K)
    {φ : Fin m → ℕ} (hbd : ∀ a : Fin m, φ a < K)
    (hmono : Monotone φ ∨ Antitone φ) :
    (Finset.univ.filter (fun j : Fin (m - 1) ↦
      φ ⟨j.1, by omega⟩ ≠ φ ⟨j.1 + 1, by omega⟩)).card ≤ K := by
  rcases hmono with hm | ha
  · exact nat_jumps_le_of_monotone hK hbd hm
  · let ψ : Fin m → ℕ := fun a ↦ K - 1 - φ a
    have hψ_bd : ∀ a : Fin m, ψ a < K := fun a ↦ by dsimp [ψ]; omega
    have hψ_mono : Monotone ψ := fun a b hab ↦ by
      dsimp [ψ]; have := ha hab; omega
    have heq : (Finset.univ.filter (fun j : Fin (m - 1) ↦
        φ ⟨j.1, by omega⟩ ≠ φ ⟨j.1 + 1, by omega⟩)) =
        (Finset.univ.filter (fun j : Fin (m - 1) ↦
        ψ ⟨j.1, by omega⟩ ≠ ψ ⟨j.1 + 1, by omega⟩)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ψ]
      have h1 := hbd ⟨j.1, by omega⟩
      have h2 := hbd ⟨j.1 + 1, by omega⟩
      omega
    rw [heq]
    exact nat_jumps_le_of_monotone hK hψ_bd hψ_mono

private lemma card_image_tuple_le_of_monotone {C : Set ℝ} {n K : ℕ} (hK : 1 ≤ K)
    {r : ℝ → Fin n → Fin K}
    (hr : ∀ t : Fin n, MonotoneOn (fun x ↦ (r x t).1) C ∨ AntitoneOn (fun x ↦ (r x t).1) C)
    {F : Finset ℝ} (hFC : (F : Set ℝ) ⊆ C) :
    (F.image r).card ≤ n * K + 1 := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · simp
  · set m := F.card
    have hm : 1 ≤ m := Finset.card_pos.mpr hFne
    let e : Fin m ↪o ℝ := F.orderEmbOfFin rfl
    have he_mem : ∀ a : Fin m, e a ∈ C := fun a ↦ hFC (Finset.orderEmbOfFin_mem F rfl a)
    let Bt : Fin n → Finset (Fin (m - 1)) := fun t ↦
      Finset.univ.filter (fun j : Fin (m - 1) ↦
        (r (e ⟨j.1, by omega⟩) t).1 ≠ (r (e ⟨j.1 + 1, by omega⟩) t).1)
    have hBt_le : ∀ t : Fin n, (Bt t).card ≤ K := fun t ↦ by
      refine nat_jumps_le_of_monotone_or_antitone hK (fun a ↦ (r (e a) t).2) ?_
      rcases hr t with hm_t | ha_t
      · exact Or.inl fun a b hab ↦ hm_t (he_mem a) (he_mem b) (e.monotone hab)
      · exact Or.inr fun a b hab ↦ ha_t (he_mem a) (he_mem b) (e.monotone hab)
    let B : Finset (Fin (m - 1)) := Finset.univ.biUnion Bt
    have hB_le : B.card ≤ n * K := by
      calc
        B.card ≤ ∑ t : Fin n, (Bt t).card := Finset.card_biUnion_le
        _ ≤ ∑ _t : Fin n, K := Finset.sum_le_sum fun t _ ↦ hBt_le t
        _ = n * K := by simp
    let stops : Finset (Fin m) :=
      insert ⟨0, hm⟩ (B.image fun j : Fin (m - 1) ↦ ⟨j.1 + 1, by omega⟩)
    have hstops_card : stops.card ≤ n * K + 1 := by
      calc
        stops.card ≤ (B.image fun j : Fin (m - 1) ↦ (⟨j.1 + 1, by omega⟩ : Fin m)).card + 1 :=
          Finset.card_insert_le _ _
        _ ≤ B.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ ≤ n * K + 1 := Nat.add_le_add_right hB_le 1
    have h_eq_stop : ∀ (k : ℕ) (hk : k < m), ∃ s ∈ stops, r (e ⟨k, hk⟩) = r (e s) := by
      intro k
      induction k with
      | zero =>
        intro hk
        exact ⟨⟨0, hm⟩, Finset.mem_insert_self _ _, rfl⟩
      | succ k ih =>
        intro hk
        let j : Fin (m - 1) := ⟨k, by omega⟩
        by_cases hjB : j ∈ B
        · exact ⟨⟨k + 1, hk⟩,
            Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, hjB, rfl⟩), rfl⟩
        · obtain ⟨s, hs_mem, hs_eq⟩ := ih (by omega)
          refine ⟨s, hs_mem, ?_⟩
          rw [← hs_eq]
          ext t
          by_contra hne
          apply hjB
          refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, ?_⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, Ne.symm hne⟩
    have hsub_stops : F.image r ⊆ stops.image (fun s ↦ r (e s)) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
      have hx_rng : x ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      rcases hx_rng with ⟨a, rfl⟩
      obtain ⟨s, hs_mem, hs_eq⟩ := h_eq_stop a.1 a.2
      exact Finset.mem_image.mpr ⟨s, hs_mem, hs_eq.symm⟩
    exact (Finset.card_le_card hsub_stops).trans (Finset.card_image_le.trans hstops_card)

private lemma coverEntropy_le_log_lapNumber_of_lt {g : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (hg_pm : Dynamics.IsPiecewiseMonotoneOnIcc g u v)
    (hmaps : MapsTo g (Icc u v) (Icc u v)) :
    Dynamics.coverEntropy g (Icc u v) ≤
      ((Real.log (Dynamics.lapNumber g u v : ℝ) : ℝ) : EReal) := by
  classical
  let M : ℕ := Dynamics.lapNumber g u v
  have hM : 1 ≤ M := hg_pm.one_le_lapNumber
  obtain ⟨s, hs⟩ := hg_pm.exists_isLapSubdivision
  rw [Dynamics.coverEntropy_eq_iSup_netEntropyEntourage]
  refine iSup₂_le fun U hU ↦ ?_
  obtain ⟨ε, hε, hU_ball⟩ := Metric.mem_uniformity_dist.mp hU
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge ((v - u) / (ε / 2) + 1)
  let K : ℕ := max K₀ 1
  have hK : 1 ≤ K := le_max_right K₀ 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let h : ℝ := (v - u) / (K : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr huv) hK_pos
  have hh_lt : h < ε / 2 := by
    rw [div_lt_iff₀ hK_pos]
    have h1 : (v - u) / (ε / 2) + 1 ≤ (K : ℝ) := hK₀.trans (Nat.cast_le.mpr (le_max_left K₀ 1))
    have h2 : v - u + ε / 2 ≤ (K : ℝ) * (ε / 2) := by
      have := (div_add_one (half_pos hε).ne').symm ▸ h1
      exact (div_le_iff₀ (half_pos hε)).mp this
    linarith
  have hex_lap : ∀ z ∈ Icc u v, ∃ i : Fin M, z ∈ Icc (s i.castSucc) (s i.succ) := fun z hz ↦ by
    have hunion := hs.isIntervalSubdivision.iUnion_Icc_castSucc_succ hM
    have hz' : z ∈ ⋃ i : Fin M, Icc (s i.castSucc) (s i.succ) := hunion.symm ▸ hz
    exact mem_iUnion.mp hz'
  let lapIdx : ℝ → Fin M := fun z ↦
    if hz : z ∈ Icc u v then (hex_lap z hz).choose else ⟨0, hM⟩
  have hlapIdx_mem : ∀ z ∈ Icc u v, z ∈ Icc (s (lapIdx z).castSucc) (s (lapIdx z).succ) :=
    fun z hz ↦ by simp only [lapIdx, hz, ↓reduceDIte]; exact (hex_lap z hz).choose_spec
  let gridIdx : ℝ → Fin K := fun z ↦ ⟨min (K - 1) ⌊(z - u) / h⌋₊, by omega⟩
  have hgridIdx_mem : ∀ z ∈ Icc u v,
      z ∈ Icc (u + ((gridIdx z).1 : ℝ) * h) (u + (((gridIdx z).1 : ℝ) + 1) * h) := by
    intro z hz
    have hq_nonneg : 0 ≤ (z - u) / h := div_nonneg (sub_nonneg.mpr hz.1) hh_pos.le
    have hq_le : (z - u) / h ≤ (K : ℝ) := by
      rw [div_le_iff₀ hh_pos]
      have : (K : ℝ) * h = v - u := mul_div_cancel₀ _ hK_pos.ne'
      linarith [hz.2]
    have hfl_le : ⌊(z - u) / h⌋₊ ≤ K := Nat.floor_le_of_le hq_le
    dsimp [gridIdx]
    by_cases hlt : ⌊(z - u) / h⌋₊ ≤ K - 1
    · rw [min_eq_right hlt]
      refine ⟨?_, ?_⟩
      · have h1 : (⌊(z - u) / h⌋₊ : ℝ) ≤ (z - u) / h := Nat.floor_le hq_nonneg
        have h2 := (le_div_iff₀ hh_pos).mp h1
        linarith
      · have h1 : (z - u) / h < (⌊(z - u) / h⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 := (div_lt_iff₀ hh_pos).mp h1
        linarith
    · have heqK : ⌊(z - u) / h⌋₊ = K := by omega
      rw [min_eq_left (by omega)]
      have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
        rw [Nat.cast_sub hK, Nat.cast_one]
      rw [hcast]
      have hKh : (K : ℝ) * h = v - u := mul_div_cancel₀ _ hK_pos.ne'
      refine ⟨?_, ?_⟩
      · have h1 : (K : ℝ) ≤ (z - u) / h := heqK ▸ Nat.floor_le hq_nonneg
        have h2 := (le_div_iff₀ hh_pos).mp h1
        linarith
      · linarith [hz.2]
  have hgridIdx_mono : MonotoneOn (fun z ↦ (gridIdx z).1) (Icc u v) := by
    intro x _ y _ hxy
    dsimp [gridIdx]
    exact min_le_min_left _
      (Nat.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hxy u) hh_pos.le))
  have hcard_le : ∀ n : ℕ,
      Dynamics.netMaxcard g (Icc u v) U n ≤ ((M ^ n * (n * K + 1) : ℕ) : ℕ∞) := by
    intro n
    refine iSup₂_le fun S hS ↦ ?_
    let itin : ℝ → (Fin n → Fin M) × (Fin n → Fin K) := fun x ↦
      (fun t ↦ lapIdx (g^[t.1] x), fun t ↦ gridIdx (g^[t.1] x))
    have hinj : Set.InjOn itin (S : Set ℝ) := by
      intro x hx y hy heq
      by_contra hne
      have hdisj := Set.disjoint_left.mp (hS.2 hx hy hne)
      have hx_self : x ∈ (Dynamics.dynEntourage g U n).inv.ball x := by
        rw [SetRel.mem_ball, SetRel.mem_inv, Dynamics.mem_dynEntourage]
        intro k _; apply hU_ball; rw [dist_self]; exact hε
      have hx_y : x ∈ (Dynamics.dynEntourage g U n).inv.ball y := by
        rw [SetRel.mem_ball, SetRel.mem_inv, Dynamics.mem_dynEntourage]
        intro k hk
        have hgrid_eq : gridIdx (g^[k] x) = gridIdx (g^[k] y) :=
          congrFun (congrArg Prod.snd heq) ⟨k, hk⟩
        have hxk_mem := hgridIdx_mem (g^[k] x) ((hmaps.iterate k) (hS.1 hx))
        have hyk_mem := hgridIdx_mem (g^[k] y) ((hmaps.iterate k) (hS.1 hy))
        rw [hgrid_eq] at hxk_mem
        have hdist : dist (g^[k] y) (g^[k] x) < ε := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [hyk_mem.1, hxk_mem.2], by linarith [hyk_mem.2, hxk_mem.1]⟩
        exact hU_ball hdist
      exact hdisj hx_self hx_y
    have hS_card : S.card = (S.image itin).card := (Finset.card_image_of_injOn hinj).symm
    have hsplit_fib : (S.image itin).card =
        ∑ i : Fin n → Fin M, ((S.image itin).filter (fun p ↦ p.1 = i)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp
      · intro i _ j _ hij; exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hij (h1.symm.trans h2)
    have hfib_le : ∀ i : Fin n → Fin M,
        ((S.image itin).filter (fun p ↦ p.1 = i)).card ≤ n * K + 1 := by
      intro i
      let Fi : Finset ℝ := S.filter (fun x ↦ (fun t : Fin n ↦ lapIdx (g^[t.1] x)) = i)
      have hsub_Fi : (S.image itin).filter (fun p ↦ p.1 = i) ⊆
          Fi.image (fun x ↦ (i, fun t : Fin n ↦ gridIdx (g^[t.1] x))) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp_img, rfl⟩
        rcases Finset.mem_image.mp hp_img with ⟨x, hxS, rfl⟩
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, rfl⟩, rfl⟩
      have hFi_C : (Fi : Set ℝ) ⊆
          {x ∈ Icc u v | ∀ t : Fin n, g^[t.1] x ∈ Icc (s (i t).castSucc) (s (i t).succ)} := by
        intro x hx
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hx) with ⟨hxS, hlap_eq⟩
        refine ⟨hS.1 hxS, fun t ↦ ?_⟩
        have ht_eq : lapIdx (g^[t.1] x) = i t := congrFun hlap_eq t
        rw [← ht_eq]
        exact hlapIdx_mem (g^[t.1] x) ((hmaps.iterate t.1) (hS.1 hxS))
      obtain ⟨_, hCi_mono, _⟩ := lapCylinder_convex_and_monotone hs n i
      have hmon_t : ∀ t : Fin n,
          MonotoneOn (fun x ↦ (gridIdx (g^[t.1] x)).1)
            {x ∈ Icc u v | ∀ r : Fin n, g^[r.1] x ∈ Icc (s (i r).castSucc) (s (i r).succ)} ∨
          AntitoneOn (fun x ↦ (gridIdx (g^[t.1] x)).1)
            {x ∈ Icc u v | ∀ r : Fin n, g^[r.1] x ∈ Icc (s (i r).castSucc) (s (i r).succ)} := by
        intro t
        have hmaps_t : MapsTo (g^[t.1])
            {x ∈ Icc u v | ∀ r : Fin n, g^[r.1] x ∈ Icc (s (i r).castSucc) (s (i r).succ)}
            (Icc u v) := fun x hx ↦ (hmaps.iterate t.1) hx.1
        rcases hCi_mono t with hm | ha
        · exact Or.inl fun x hx y hy hxy ↦ hgridIdx_mono (hmaps_t hx) (hmaps_t hy) (hm hx hy hxy)
        · exact Or.inr fun x hx y hy hxy ↦ hgridIdx_mono (hmaps_t hy) (hmaps_t hx) (ha hx hy hxy)
      calc
        ((S.image itin).filter (fun p ↦ p.1 = i)).card
          ≤ (Fi.image (fun x ↦ (i, fun t : Fin n ↦ gridIdx (g^[t.1] x)))).card :=
            Finset.card_le_card hsub_Fi
        _ ≤ (Fi.image (fun x ↦ fun t : Fin n ↦ gridIdx (g^[t.1] x))).card := by
            have hcomp : Fi.image (fun x ↦ (i, fun t : Fin n ↦ gridIdx (g^[t.1] x))) =
                (Fi.image (fun x ↦ fun t : Fin n ↦ gridIdx (g^[t.1] x))).image
                  (fun r ↦ (i, r)) := by
              ext q; simp
            rw [hcomp]; exact Finset.card_image_le
        _ ≤ n * K + 1 := card_image_tuple_le_of_monotone hK hmon_t hFi_C
    have htot : S.card ≤ M ^ n * (n * K + 1) := by
      rw [hS_card, hsplit_fib]
      calc
        ∑ i : Fin n → Fin M, ((S.image itin).filter (fun p ↦ p.1 = i)).card
          ≤ ∑ _i : Fin n → Fin M, (n * K + 1) := Finset.sum_le_sum fun i _ ↦ hfib_le i
        _ = M ^ n * (n * K + 1) := by simp
    exact Nat.cast_le.mpr htot
  have hexp :
      ExpGrowth.expGrowthSup (fun n : ℕ ↦ (Dynamics.netMaxcard g (Icc u v) U n).toENNReal) ≤
      ExpGrowth.expGrowthSup (fun n : ℕ ↦ (((M ^ n * (n * K + 1) : ℕ) : ℝ≥0∞))) :=
    ExpGrowth.expGrowthSup_monotone fun n ↦ by
      simpa only [ENat.toENNReal_coe] using ENat.toENNReal_mono (hcard_le n)
  have hpoly : ExpGrowth.expGrowthSup (fun n : ℕ ↦ (((M ^ n * (n * K + 1) : ℕ) : ℝ≥0∞))) ≤
      ((Real.log (M : ℝ) : ℝ) : EReal) := by
    rw [ExpGrowth.expGrowthSup_le_iff]
    intro c hc
    induction c with
    | bot => exact absurd hc not_lt_bot
    | top =>
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [EReal.top_mul_of_pos (Nat.cast_pos'.mpr hn), EReal.exp_top]; exact le_top
    | coe γ =>
      let δ := γ - Real.log (M : ℝ)
      have hδ : 0 < δ := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hc)
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge (2 * (K : ℝ) / δ ^ 2 + 2 / δ ^ 2)
      filter_upwards [Filter.eventually_ge_atTop (max N₀ 1)] with n hn
      have hn1 : 1 ≤ n := le_of_max_le_right hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hq := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ δ * (n : ℝ))
      have h1 : (K : ℝ) + 1 ≤ (n : ℝ) * (δ ^ 2 / 2) := by
        have hN_le : 2 * (K : ℝ) / δ ^ 2 + 2 / δ ^ 2 ≤ (n : ℝ) :=
          hN₀.trans (Nat.cast_le.mpr (le_of_max_le_left hn))
        have hmul := mul_le_mul_of_nonneg_right hN_le (by positivity : 0 ≤ δ ^ 2 / 2)
        have hsimp : (2 * (K : ℝ) / δ ^ 2 + 2 / δ ^ 2) * (δ ^ 2 / 2) = (K : ℝ) + 1 := by
          field_simp [hδ.ne']
        linarith
      have hlin_le : (n : ℝ) * (K : ℝ) + 1 ≤ Real.exp (δ * (n : ℝ)) := by
        have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        have h2 : (n : ℝ) * (K : ℝ) + 1 ≤ ((K : ℝ) + 1) * (n : ℝ) := by nlinarith
        have h3 : ((K : ℝ) + 1) * (n : ℝ) ≤ (δ * (n : ℝ)) ^ 2 / 2 := by
          calc
            ((K : ℝ) + 1) * (n : ℝ) ≤ ((n : ℝ) * (δ ^ 2 / 2)) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right h1 hn_pos.le
            _ = (δ * (n : ℝ)) ^ 2 / 2 := by ring
        have hδn_nonneg : 0 ≤ δ * (n : ℝ) := by positivity
        linarith
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      have hprod : ((M ^ n * (n * K + 1) : ℕ) : ℝ) ≤ Real.exp (γ * (n : ℝ)) := by
        push_cast
        calc
          (M : ℝ) ^ n * ((n : ℝ) * (K : ℝ) + 1)
            ≤ Real.exp (Real.log (M : ℝ) * (n : ℝ)) * Real.exp (δ * (n : ℝ)) := by
              rw [mul_comm (Real.log (M : ℝ)) (n : ℝ), Real.exp_nat_mul, Real.exp_log hM_pos]
              exact mul_le_mul_of_nonneg_left hlin_le (pow_nonneg hM_pos.le n)
          _ = Real.exp (γ * (n : ℝ)) := by
              rw [← Real.exp_add]; congr 1; dsimp [δ]; ring
      rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hprod
  exact hexp.trans hpoly

private lemma lapNumber_le_of_cover_Icc {h : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (ℐ : Finset (ℝ × ℝ))
    (hcov : ∀ z ∈ Icc u v, ∃ ab ∈ ℐ, z ∈ Icc ab.1 ab.2)
    (hmon : ∀ ab ∈ ℐ, Dynamics.IsMonotoneOnSet h (Icc ab.1 ab.2)) :
    Dynamics.lapNumber h u v ≤ 2 * ℐ.card + 1 := by
  classical
  let E : Finset ℝ :=
    ({u, v} ∪ ℐ.biUnion (fun ab ↦ ({ab.1, ab.2} : Finset ℝ))).filter (fun z ↦ z ∈ Icc u v)
  have huE : u ∈ E :=
    Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (by simp), left_mem_Icc.mpr huv.le⟩
  have hvE : v ∈ E :=
    Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (by simp), right_mem_Icc.mpr huv.le⟩
  have hE_card_ge : 2 ≤ E.card := by
    have hsub : ({u, v} : Finset ℝ) ⊆ E := by
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact huE
      · rw [Finset.mem_singleton.mp hz']; exact hvE
    calc
      2 = ({u, v} : Finset ℝ).card := (Finset.card_pair huv.ne).symm
      _ ≤ E.card := Finset.card_le_card hsub
  have hE_card_le : E.card ≤ 2 * ℐ.card + 2 := by
    calc
      E.card ≤ ({u, v} ∪ ℐ.biUnion (fun ab ↦ ({ab.1, ab.2} : Finset ℝ))).card :=
        Finset.card_filter_le _ _
      _ ≤ ({u, v} : Finset ℝ).card + (ℐ.biUnion (fun ab ↦ ({ab.1, ab.2} : Finset ℝ))).card :=
        Finset.card_union_le _ _
      _ ≤ 2 + ∑ ab ∈ ℐ, ({ab.1, ab.2} : Finset ℝ).card :=
        Nat.add_le_add (Finset.card_insert_le _ _) Finset.card_biUnion_le
      _ ≤ 2 + ∑ _ab ∈ ℐ, 2 :=
        Nat.add_le_add_left (Finset.sum_le_sum fun ab _ ↦ Finset.card_insert_le _ _) 2
      _ = 2 * ℐ.card + 2 := by simp; omega
  set m := E.card
  set N := m - 1
  have hN1 : 1 ≤ N := by omega
  have hN_le : N ≤ 2 * ℐ.card + 1 := by omega
  let e : Fin m ↪o ℝ := E.orderEmbOfFin rfl
  let t : Fin (N + 1) → ℝ := fun j ↦ e ⟨j.1, by omega⟩
  have ht_mem : ∀ j : Fin (N + 1), t j ∈ E := fun j ↦
    Finset.orderEmbOfFin_mem E rfl ⟨j.1, by omega⟩
  have ht0 : t 0 = u := by
    apply le_antisymm
    · have hu_rng : u ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact huE
      rcases hu_rng with ⟨a, ha⟩
      have ha0 : (⟨0, by omega⟩ : Fin m) ≤ a := Fin.mk_le_mk.mpr (Nat.zero_le a.1)
      exact ha ▸ e.monotone ha0
    · exact (Finset.mem_filter.mp (ht_mem 0)).2.1
  have htN : t (Fin.last N) = v := by
    apply le_antisymm
    · exact (Finset.mem_filter.mp (ht_mem (Fin.last N))).2.2
    · have hv_rng : v ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hvE
      rcases hv_rng with ⟨a, ha⟩
      have haN : a ≤ ⟨N, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
      exact ha ▸ e.monotone haN
  have hsubdiv : Dynamics.IsLapSubdivision h u v t := by
    refine ⟨Order.isIntervalSubdivision_iff.mpr
      ⟨fun i j hij ↦ e.monotone (Fin.mk_le_mk.mpr hij), ht0, htN⟩, fun j ↦ ?_⟩
    have hle_j : t j.castSucc ≤ t j.succ := e.monotone (Fin.mk_le_mk.mpr (Nat.le_succ j.1))
    rcases eq_or_lt_of_le hle_j with heq | hlt
    · rw [heq, Icc_self]
      exact Dynamics.isMonotoneOnSet_of_subsingleton h subsingleton_singleton
    · let mid := (t j.castSucc + t j.succ) / 2
      have hmid_mem : mid ∈ Icc u v := by
        have h1 := (Finset.mem_filter.mp (ht_mem j.castSucc)).2
        have h2 := (Finset.mem_filter.mp (ht_mem j.succ)).2
        exact ⟨by dsimp [mid]; linarith [h1.1, h2.1], by dsimp [mid]; linarith [h1.2, h2.2]⟩
      obtain ⟨ab, hab_mem, hmid_ab⟩ := hcov mid hmid_mem
      have hno_between : ∀ z ∈ E, z ≤ t j.castSucc ∨ t j.succ ≤ z := by
        intro z hzE
        have hz_rng : z ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hzE
        rcases hz_rng with ⟨a, rfl⟩
        by_cases ha_le : a.1 ≤ j.1
        · exact Or.inl (e.monotone (Fin.mk_le_mk.mpr ha_le))
        · exact Or.inr (e.monotone (Fin.mk_le_mk.mpr (by simp only [Fin.val_succ]; omega)))
      have ha_le : ab.1 ≤ t j.castSucc := by
        by_cases hau : u ≤ ab.1
        · have haE : ab.1 ∈ E := Finset.mem_filter.mpr
            ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨ab, hab_mem, by simp⟩),
              ⟨hau, hmid_ab.1.trans hmid_mem.2⟩⟩
          rcases hno_between ab.1 haE with h1 | h2
          · exact h1
          · dsimp [mid] at hmid_ab; linarith [hmid_ab.1]
        · exact (le_of_not_ge hau).trans (Finset.mem_filter.mp (ht_mem j.castSucc)).2.1
      have hb_ge : t j.succ ≤ ab.2 := by
        by_cases hbv : ab.2 ≤ v
        · have hbE : ab.2 ∈ E := Finset.mem_filter.mpr
            ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨ab, hab_mem, by simp⟩),
              ⟨hmid_mem.1.trans hmid_ab.2, hbv⟩⟩
          rcases hno_between ab.2 hbE with h1 | h2
          · dsimp [mid] at hmid_ab; linarith [hmid_ab.2]
          · exact h2
        · exact (Finset.mem_filter.mp (ht_mem j.succ)).2.2.trans (le_of_not_ge hbv)
      exact (hmon ab hab_mem).mono (Icc_subset_Icc ha_le hb_ge)
  exact (Dynamics.lapNumber_le_of_isLapSubdivision hN1 hsubdiv).trans hN_le

private lemma continuousOn_iterate_mapsTo_Icc {f : ℝ → ℝ} {u v : ℝ}
    (hf_cont : ContinuousOn f (Icc u v)) (hmaps : MapsTo f (Icc u v) (Icc u v)) :
    ∀ k : ℕ, ContinuousOn (f^[k]) (Icc u v) ∧ MapsTo (f^[k]) (Icc u v) (Icc u v)
  | 0 => ⟨continuousOn_id, mapsTo_id _⟩
  | k + 1 => by
    obtain ⟨hc, hm⟩ := continuousOn_iterate_mapsTo_Icc hf_cont hmaps k
    exact Function.iterate_succ' f k ▸ ⟨hf_cont.comp hc hm, hmaps.comp hm⟩

private lemma lapGrowthRate_le_coverEntropy_add_log_two_div {f : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (hf_pm : Dynamics.IsPiecewiseMonotoneOnIcc f u v)
    (hf_cont : ContinuousOn f (Icc u v))
    (hmaps : MapsTo f (Icc u v) (Icc u v))
    {p : ℕ} (hp : 1 ≤ p)
    {hval : ℝ} (hcoe : Dynamics.coverEntropy f (Icc u v) = (hval : EReal)) :
    Dynamics.lapGrowthRate f u v ≤ hval + Real.log 2 / (p : ℝ) := by
  classical
  let g := f^[p]
  have hg_pm : Dynamics.IsPiecewiseMonotoneOnIcc g u v := hf_pm.iterate hf_cont hmaps hp
  let M := Dynamics.lapNumber g u v
  have hM1 : 1 ≤ M := hg_pm.one_le_lapNumber
  have : Nonempty (Fin M) := ⟨⟨0, hM1⟩⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  rcases eq_or_lt_of_le hM1 with hM_eq1 | hM2
  · have h0 : Dynamics.lapGrowthRate f u v ≤ 0 := by
      calc
        Dynamics.lapGrowthRate f u v
          ≤ Real.log (Dynamics.lapNumber (f^[p]) u v : ℝ) / (p : ℝ) :=
            csInf_le (by
              refine ⟨0, ?_⟩
              rintro _ ⟨n, hn, rfl⟩
              exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr
                (hf_pm.iterate hf_cont hmaps hn).one_le_lapNumber)) (Nat.cast_nonneg n))
              ⟨p, hp, rfl⟩
        _ = 0 := by simp [g, M, ← hM_eq1]
    have hh_nonneg : 0 ≤ hval := by
      have h := Dynamics.coverEntropy_nonneg f ⟨u, left_mem_Icc.mpr huv.le⟩
      rw [hcoe, EReal.coe_nonneg] at h
      exact h
    have hlog2 : 0 ≤ Real.log 2 / (p : ℝ) :=
      div_nonneg (Real.log_nonneg (by norm_num)) hp_pos.le
    linarith
  · obtain ⟨s, hs⟩ := hg_pm.exists_isLapSubdivision
    have hlap_pos : ∀ i : Fin M, 0 < s i.succ - s i.castSucc := by
      intro i
      have hle := hs.isIntervalSubdivision.apply_castSucc_le_succ i
      refine lt_of_le_of_ne (sub_nonneg.mpr hle) fun heq0 ↦ ?_
      have heq : s i.castSucc = s i.succ := (sub_eq_zero.mp heq0.symm).symm
      let N := M - 1
      have hN1 : 1 ≤ N := by omega
      by_cases hlast : i.1 + 1 < M
      · let t : Fin (N + 1) → ℝ := fun j ↦
          if j.1 ≤ i.1 then s ⟨j.1, by omega⟩ else s ⟨j.1 + 1, by omega⟩
        have ht_sub : Dynamics.IsLapSubdivision g u v t := by
          refine ⟨Order.isIntervalSubdivision_iff.mpr ⟨?_, ?_, ?_⟩, fun j ↦ ?_⟩
          · intro a b hab
            dsimp [t]; split_ifs with h1 h2 h2
            · exact hs.isIntervalSubdivision.monotone (Fin.mk_le_mk.mpr hab)
            · exact hs.isIntervalSubdivision.monotone (Fin.mk_le_mk.mpr (by omega))
            · omega
            · exact hs.isIntervalSubdivision.monotone (Fin.mk_le_mk.mpr (by omega))
          · dsimp [t]; simp [hs.isIntervalSubdivision.apply_zero]
          · dsimp [t]; simp only [show ¬ (N ≤ i.1) by omega, ↓reduceIte]
            convert hs.isIntervalSubdivision.apply_last using 2
            ext; simp [N]; omega
          · dsimp [t]
            by_cases hj_lt : j.1 < i.1
            · simp only [show j.1 ≤ i.1 by omega, show j.1 + 1 ≤ i.1 by omega, ↓reduceIte]
              exact hs.isMonotoneOnSet ⟨j.1, by omega⟩
            · by_cases hj_eq : j.1 = i.1
              · simp only [hj_eq, le_rfl, show ¬ (i.1 + 1 ≤ i.1) by omega, ↓reduceIte]
                have hsk : s ⟨i.1, by omega⟩ = s ⟨i.1 + 1, by omega⟩ := heq
                rw [hsk]
                exact hs.isMonotoneOnSet ⟨i.1 + 1, hlast⟩
              · simp only [show ¬ (j.1 ≤ i.1) by omega, show ¬ (j.1 + 1 ≤ i.1) by omega, ↓reduceIte]
                exact hs.isMonotoneOnSet ⟨j.1 + 1, by omega⟩
        have hle_M := Dynamics.lapNumber_le_of_isLapSubdivision hN1 ht_sub
        change M ≤ M - 1 at hle_M; omega
      · have hi_eq : i.1 = M - 1 := by omega
        let t : Fin (N + 1) → ℝ := fun j ↦ s ⟨j.1, by omega⟩
        have ht_sub : Dynamics.IsLapSubdivision g u v t := by
          refine ⟨Order.isIntervalSubdivision_iff.mpr
            ⟨fun a b hab ↦ hs.isIntervalSubdivision.monotone (Fin.mk_le_mk.mpr hab),
              hs.isIntervalSubdivision.apply_zero, ?_⟩,
            fun j ↦ hs.isMonotoneOnSet ⟨j.1, by omega⟩⟩
          dsimp [t]
          have hlast_s : s ⟨N, by omega⟩ = s ⟨M, by omega⟩ := by
            have h1 : (⟨N, by omega⟩ : Fin (M + 1)) = i.castSucc :=
              Fin.ext (by simp [N, hi_eq])
            have h2 : (⟨M, by omega⟩ : Fin (M + 1)) = i.succ := Fin.ext (by simp [hi_eq]; omega)
            rw [h1, h2, heq]
          rw [hlast_s]
          exact hs.isIntervalSubdivision.apply_last
        have hle_M := Dynamics.lapNumber_le_of_isLapSubdivision hN1 ht_sub
        change M ≤ M - 1 at hle_M; omega
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin M ↦ s i.succ - s i.castSucc)
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hlap_pos i
    let U : SetRel ℝ ℝ := {q : ℝ × ℝ | dist q.1 q.2 < δ / 2}
    have hU : U ∈ uniformity ℝ :=
      Metric.mem_uniformity_dist.mpr ⟨δ / 2, half_pos hδ_pos, fun _ _ hlt ↦ hlt⟩
    let L : ℝ → Finset (Fin M) := fun c ↦
      Finset.univ.filter (fun i : Fin M ↦
        ∃ y ∈ Icc (s i.castSucc) (s i.succ), dist y c < δ / 2)
    have hL_card : ∀ c : ℝ, (L c).card ≤ 2 := fun c ↦ by
      by_contra! hgt2
      obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd⟩ := Finset.two_lt_card_iff.mp hgt2
      have hsort : ∃ i₁ i₂ i₃ : Fin M, i₁ ∈ L c ∧ i₂ ∈ L c ∧ i₃ ∈ L c ∧
          i₁.1 < i₂.1 ∧ i₂.1 < i₃.1 := by
        have hne1 : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
        have hne2 : a.1 ≠ d.1 := Fin.val_ne_of_ne had
        have hne3 : b.1 ≠ d.1 := Fin.val_ne_of_ne hbd
        rcases lt_or_gt_of_ne hne1 with h12 | h21
        · rcases lt_or_gt_of_ne hne3 with h23 | h32
          · exact ⟨a, b, d, ha, hb, hd, h12, h23⟩
          · rcases lt_or_gt_of_ne hne2 with h13 | h31
            · exact ⟨a, d, b, ha, hd, hb, h13, h32⟩
            · exact ⟨d, a, b, hd, ha, hb, h31, h12⟩
        · rcases lt_or_gt_of_ne hne2 with h13 | h31
          · exact ⟨b, a, d, hb, ha, hd, h21, h13⟩
          · rcases lt_or_gt_of_ne hne3 with h23 | h32
            · exact ⟨b, d, a, hb, hd, ha, h23, h31⟩
            · exact ⟨d, b, a, hd, hb, ha, h32, h21⟩
      obtain ⟨i₁, i₂, i₃, hi₁, hi₂, hi₃, h12, h23⟩ := hsort
      obtain ⟨y₁, hy₁_mem, hy₁_dist⟩ := (Finset.mem_filter.mp hi₁).2
      obtain ⟨y₃, hy₃_mem, hy₃_dist⟩ := (Finset.mem_filter.mp hi₃).2
      have hs12 : s i₁.succ ≤ s i₂.castSucc :=
        hs.isIntervalSubdivision.monotone (Fin.mk_le_mk.mpr (by omega))
      have hs23 : s i₂.succ ≤ s i₃.castSucc :=
        hs.isIntervalSubdivision.monotone (Fin.mk_le_mk.mpr (by omega))
      have hδ_le : δ ≤ s i₂.succ - s i₂.castSucc := Finset.inf'_le _ (Finset.mem_univ i₂)
      rw [Real.dist_eq, abs_lt] at hy₁_dist hy₃_dist
      linarith [hy₁_mem.2, hy₃_mem.1]
    have hg_cont : ContinuousOn g (Icc u v) :=
      (continuousOn_iterate_mapsTo_Icc hf_cont hmaps p).1
    have hg_maps : MapsTo g (Icc u v) (Icc u v) :=
      (continuousOn_iterate_mapsTo_Icc hf_cont hmaps p).2
    have hg_iter_cont : ∀ n : ℕ, ContinuousOn (g^[n]) (Icc u v) :=
      fun n ↦ (continuousOn_iterate_mapsTo_Icc hg_cont hg_maps n).1
    have hlap_bound : ∀ n : ℕ, 1 ≤ n →
        ((Dynamics.lapNumber (f^[p * n]) u v : ℕ) : ℝ≥0∞) ≤
          3 * (Dynamics.coverMincard g (Icc u v) U n).toENNReal * (2 : ℝ≥0∞) ^ n := by
      intro n _
      have hfn_eq : f^[p * n] = g^[n] := Function.iterate_mul f p n
      rw [hfn_eq]
      have hfin : Dynamics.coverMincard g (Icc u v) U n < ⊤ := by
        obtain ⟨C₀, hC₀⟩ := Dynamics.exists_isDynCoverOf_of_isCompact_invariant
          isCompact_Icc hg_maps hU n
        exact lt_of_le_of_lt hC₀.coverMincard_le_card (ENat.natCast_lt_top C₀.card)
      obtain ⟨C, hC, hC_card⟩ := (Dynamics.coverMincard_finite_iff g (Icc u v) U n).mp hfin
      rw [← hC_card]
      have hC_ne : C.Nonempty := by
        obtain ⟨x, hx, _⟩ := hC (left_mem_Icc.mpr huv.le)
        exact ⟨x, Finset.mem_coe.mp hx⟩
      let box : (Fin n → Fin M) → ℝ × ℝ := fun i ↦
        let Ci :=
          {x ∈ Icc u v | ∀ t : Fin n, g^[t.1] x ∈ Icc (s (i t).castSucc) (s (i t).succ)}
        (sInf Ci, sSup Ci)
      have hCi_compact : ∀ i : Fin n → Fin M,
          IsCompact {x ∈ Icc u v | ∀ t : Fin n,
            g^[t.1] x ∈ Icc (s (i t).castSucc) (s (i t).succ)} := by
        intro i
        have heq : {x ∈ Icc u v | ∀ t : Fin n,
            g^[t.1] x ∈ Icc (s (i t).castSucc) (s (i t).succ)} =
            Icc u v ∩ ⋂ t : Fin n,
              {x ∈ Icc u v | g^[t.1] x ∈ Icc (s (i t).castSucc) (s (i t).succ)} := by
          ext x
          simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
          exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun t ↦ ⟨hx, h t⟩⟩, fun ⟨hx, h⟩ ↦ ⟨hx, fun t ↦ (h t).2⟩⟩
        rw [heq]
        refine isCompact_Icc.inter_right (isClosed_iInter fun t ↦ ?_)
        exact (hg_iter_cont t.1).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Icc
      have hCi_eq_Icc : ∀ i : Fin n → Fin M,
          {x ∈ Icc u v | ∀ t : Fin n,
            g^[t.1] x ∈ Icc (s (i t).castSucc) (s (i t).succ)}.Nonempty →
          {x ∈ Icc u v | ∀ t : Fin n,
            g^[t.1] x ∈ Icc (s (i t).castSucc) (s (i t).succ)} =
            Icc (box i).1 (box i).2 := by
        intro i hne
        apply Subset.antisymm
        · intro x hx
          exact ⟨csInf_le (hCi_compact i).bddBelow hx, le_csSup (hCi_compact i).bddAbove hx⟩
        · obtain ⟨hconv_i, _, _⟩ := lapCylinder_convex_and_monotone hs n i
          exact hconv_i.ordConnected.out ((hCi_compact i).sInf_mem hne)
            ((hCi_compact i).sSup_mem hne)
      let W : Finset (Fin n → Fin M) :=
        (C.biUnion fun c ↦ Fintype.piFinset fun t : Fin n ↦ L (g^[t.1] c)).filter
          (fun i ↦ {x ∈ Icc u v | ∀ t : Fin n,
            g^[t.1] x ∈ Icc (s (i t).castSucc) (s (i t).succ)}.Nonempty)
      let ℐ : Finset (ℝ × ℝ) := W.image box
      have hcov_ℐ : ∀ z ∈ Icc u v, ∃ ab ∈ ℐ, z ∈ Icc ab.1 ab.2 := by
        intro z hz
        obtain ⟨c, hcC_coe, hzc⟩ := hC hz
        have hcC : c ∈ C := Finset.mem_coe.mp hcC_coe
        have hex_i : ∀ t : Fin n, ∃ it ∈ L (g^[t.1] c),
            g^[t.1] z ∈ Icc (s it.castSucc) (s it.succ) := by
          intro t
          have hzt_mem := (hg_maps.iterate t.1) hz
          have hunion := hs.isIntervalSubdivision.iUnion_Icc_castSucc_succ hM1
          obtain ⟨it, hit⟩ := mem_iUnion.mp (hunion.symm ▸ hzt_mem)
          refine ⟨it, Finset.mem_filter.mpr ⟨Finset.mem_univ it, g^[t.1] z, hit, ?_⟩, hit⟩
          have hd_z := Dynamics.mem_dynEntourage.mp hzc t.1 t.2
          exact hd_z
        choose i hi_L hi_mem using hex_i
        have hiW : i ∈ W := by
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_biUnion.mpr ⟨c, hcC, Fintype.mem_piFinset.mpr hi_L⟩, ⟨z, hz, hi_mem⟩⟩
        refine ⟨box i, Finset.mem_image.mpr ⟨i, hiW, rfl⟩, ?_⟩
        rw [← hCi_eq_Icc i ⟨z, hz, hi_mem⟩]
        exact ⟨hz, hi_mem⟩
      have hmon_ℐ : ∀ ab ∈ ℐ, Dynamics.IsMonotoneOnSet (g^[n]) (Icc ab.1 ab.2) := by
        intro ab hab
        rcases Finset.mem_image.mp hab with ⟨i, hiW, rfl⟩
        have hne := (Finset.mem_filter.mp hiW).2
        rw [← hCi_eq_Icc i hne]
        exact (lapCylinder_convex_and_monotone hs n i).2.2
      have hW_card : W.card ≤ C.card * 2 ^ n := by
        calc
          W.card ≤ (C.biUnion fun c ↦ Fintype.piFinset fun t : Fin n ↦ L (g^[t.1] c)).card :=
            Finset.card_filter_le _ _
          _ ≤ ∑ c ∈ C, (Fintype.piFinset fun t : Fin n ↦ L (g^[t.1] c)).card :=
            Finset.card_biUnion_le
          _ = ∑ c ∈ C, ∏ t : Fin n, (L (g^[t.1] c)).card := by
            refine Finset.sum_congr rfl fun c _ ↦ Fintype.card_piFinset _
          _ ≤ ∑ _c ∈ C, 2 ^ n := by
            refine Finset.sum_le_sum fun c _ ↦ ?_
            calc
              ∏ t : Fin n, (L (g^[t.1] c)).card ≤ ∏ _t : Fin n, 2 :=
                Finset.prod_le_prod fun t _ ↦ hL_card (g^[t.1] c)
              _ = 2 ^ n := by simp
          _ = C.card * 2 ^ n := by simp
      have hlap_le : Dynamics.lapNumber (g^[n]) u v ≤ 3 * C.card * 2 ^ n := by
        have h1 := lapNumber_le_of_cover_Icc huv ℐ hcov_ℐ hmon_ℐ
        have h2 : ℐ.card ≤ W.card := Finset.card_image_le
        have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr hC_ne
        have h2pow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        nlinarith
      exact_mod_cast hlap_le
    have hunif_f : UniformContinuousOn f (Icc u v) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hf_cont
    have hit_g : Dynamics.coverEntropy g (Icc u v) = (((p : ℝ) * hval : ℝ) : EReal) := by
      rw [Dynamics.coverEntropy_iterate_of_uniformContinuousOn hunif_f Subset.rfl hmaps hp,
        hcoe, ← EReal.coe_natCast, ← EReal.coe_mul]
    have hgrowth : ExpGrowth.expGrowthSup
        (fun n : ℕ ↦ ((Dynamics.lapNumber (f^[p * n]) u v : ℕ) : ℝ≥0∞)) ≤
        (((p : ℝ) * hval + Real.log 2 : ℝ) : EReal) := by
      have h3_ne : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
      have h3_pos : (3 : ℝ≥0∞) ≠ 0 := by norm_num
      have hconst3 : ExpGrowth.expGrowthSup (fun _ : ℕ ↦ (3 : ℝ≥0∞)) = 0 :=
        ExpGrowth.expGrowthSup_const h3_pos h3_ne
      have hpow2 : ExpGrowth.expGrowthSup (fun n : ℕ ↦ (2 : ℝ≥0∞) ^ n) = ENNReal.log 2 :=
        ExpGrowth.expGrowthSup_pow
      have hlog2 : ENNReal.log 2 = ((Real.log 2 : ℝ) : EReal) := by
        rw [← ENNReal.ofReal_ofNat, ENNReal.log_ofReal_of_pos (by norm_num)]
      let rhs : ℕ → ℝ≥0∞ := fun n ↦
        3 * (Dynamics.coverMincard g (Icc u v) U n).toENNReal * (2 : ℝ≥0∞) ^ n
      calc
        ExpGrowth.expGrowthSup
            (fun n : ℕ ↦ ((Dynamics.lapNumber (f^[p * n]) u v : ℕ) : ℝ≥0∞))
          = ExpGrowth.expGrowthSup
              (fun n : ℕ ↦ if n = 0 then rhs 0
                else ((Dynamics.lapNumber (f^[p * n]) u v : ℕ) : ℝ≥0∞)) := by
            refine ExpGrowth.expGrowthSup_congr ?_
            filter_upwards [Filter.eventually_ge_atTop 1] with n hn
            have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
            simp [hn0]
        _ ≤ ExpGrowth.expGrowthSup rhs :=
            ExpGrowth.expGrowthSup_monotone fun n ↦ by
              rcases n.eq_zero_or_pos with rfl | hn_pos
              · simp
              · simp only [hn_pos.ne', ↓reduceIte, rhs]
                exact hlap_bound n hn_pos
        _ ≤ ExpGrowth.expGrowthSup
              (fun n : ℕ ↦ 3 * (Dynamics.coverMincard g (Icc u v) U n).toENNReal) +
              ExpGrowth.expGrowthSup (fun n : ℕ ↦ (2 : ℝ≥0∞) ^ n) := by
            have heq : rhs =
                (fun n : ℕ ↦ 3 * (Dynamics.coverMincard g (Icc u v) U n).toENNReal) *
                (fun n : ℕ ↦ (2 : ℝ≥0∞) ^ n) := rfl
            rw [heq]
            exact ExpGrowth.expGrowthSup_mul_le
              (Or.inr (by rw [hpow2, hlog2]; exact EReal.coe_ne_top _))
              (Or.inr (by rw [hpow2, hlog2]; exact EReal.coe_ne_bot _))
        _ ≤ (ExpGrowth.expGrowthSup (fun _ : ℕ ↦ (3 : ℝ≥0∞)) +
              Dynamics.coverEntropyEntourage g (Icc u v) U) + ENNReal.log 2 := by
            rw [hpow2]
            refine add_le_add_left ?_ _
            have heq3 : (fun n : ℕ ↦ 3 * (Dynamics.coverMincard g (Icc u v) U n).toENNReal) =
                (fun _ : ℕ ↦ (3 : ℝ≥0∞)) *
                (fun n : ℕ ↦ (Dynamics.coverMincard g (Icc u v) U n).toENNReal) := rfl
            rw [heq3]
            exact ExpGrowth.expGrowthSup_mul_le
              (Or.inl (by rw [hconst3]; exact EReal.coe_ne_bot 0))
              (Or.inl (by rw [hconst3]; exact EReal.coe_ne_top 0))
        _ = Dynamics.coverEntropyEntourage g (Icc u v) U + ENNReal.log 2 := by
            rw [hconst3, zero_add]
        _ ≤ Dynamics.coverEntropy g (Icc u v) + ENNReal.log 2 :=
            add_le_add_left (Dynamics.coverEntropyEntourage_le_coverEntropy g (Icc u v) hU) _
        _ = (((p : ℝ) * hval + Real.log 2 : ℝ) : EReal) := by
            rw [hit_g, hlog2, ← EReal.coe_add]
    have hmul_atTop : Filter.Tendsto (fun n : ℕ ↦ p * n) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop_of_monotone (fun _ _ hle ↦ Nat.mul_le_mul_left p hle)
        fun N ↦ ⟨N, by nlinarith⟩
    have hlim_sub : Filter.Tendsto
        (fun n : ℕ ↦ Real.log (Dynamics.lapNumber (f^[p * n]) u v : ℝ) / ((p * n : ℕ) : ℝ))
        Filter.atTop (nhds (Dynamics.lapGrowthRate f u v)) :=
      (Dynamics.tendsto_log_lapNumber_div_atTop hf_pm hf_cont hmaps).comp hmul_atTop
    have hlim_g : Filter.Tendsto
        (fun n : ℕ ↦ Real.log (Dynamics.lapNumber (f^[p * n]) u v : ℝ) / (n : ℝ))
        Filter.atTop (nhds ((p : ℝ) * Dynamics.lapGrowthRate f u v)) := by
      have hmul := hlim_sub.const_mul (p : ℝ)
      refine hmul.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      push_cast
      field_simp [hp_pos.ne', hn_ne]
    have hgrowth_eq : ExpGrowth.expGrowthSup
        (fun n : ℕ ↦ ((Dynamics.lapNumber (f^[p * n]) u v : ℕ) : ℝ≥0∞)) =
        (((p : ℝ) * Dynamics.lapGrowthRate f u v : ℝ) : EReal) := by
      have h_ereal : Filter.Tendsto
          (fun n : ℕ ↦
            ((Real.log (Dynamics.lapNumber (f^[p * n]) u v : ℝ) / (n : ℝ) : ℝ) : EReal))
          Filter.atTop (nhds (((p : ℝ) * Dynamics.lapGrowthRate f u v : ℝ) : EReal)) :=
        EReal.tendsto_coe.mpr hlim_g
      have h_eq_fn :
          (fun n : ℕ ↦
            ((Real.log (Dynamics.lapNumber (f^[p * n]) u v : ℝ) / (n : ℝ) : ℝ) : EReal)) =ᶠ[
              Filter.atTop]
          (fun n : ℕ ↦
            ENNReal.log ((Dynamics.lapNumber (f^[p * n]) u v : ℕ) : ℝ≥0∞) / (n : EReal)) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hpos : (0 : ℝ) < (Dynamics.lapNumber (f^[p * n]) u v : ℝ) :=
          Nat.cast_pos.mpr (hf_pm.iterate hf_cont hmaps (Nat.mul_pos hp hn)).one_le_lapNumber
        rw [← ENNReal.ofReal_natCast, ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_natCast,
          ← EReal.coe_div]
      exact (h_ereal.congr' h_eq_fn).limsup_eq
    rw [hgrowth_eq, EReal.coe_le_coe_iff] at hgrowth
    have hrhs_eq : (hval + Real.log 2 / (p : ℝ)) * (p : ℝ) = (p : ℝ) * hval + Real.log 2 := by
      field_simp [hp_pos.ne']
    have hmul_le : Dynamics.lapGrowthRate f u v * (p : ℝ) ≤
        (hval + Real.log 2 / (p : ℝ)) * (p : ℝ) := by linarith
    exact le_of_mul_le_mul_right hmul_le hp_pos

/-- **Misiurewicz–Szlenk topological entropy theorem**: for a continuous piecewise monotone self-map
$f : \mathbb{R} \to \mathbb{R}$ of $[u, v]$, the Bowen–Dinaburg topological entropy
`Dynamics.coverEntropy f (Set.Icc u v)` equals the exponential lap growth rate
`Dynamics.lapGrowthRate f u v`. -/
theorem misiurewicz_szlenk_topologicalEntropy {f : ℝ → ℝ} {u v : ℝ}
    (hf_pm : Dynamics.IsPiecewiseMonotoneOnIcc f u v)
    (hf_cont : ContinuousOn f (Icc u v))
    (hmaps : MapsTo f (Icc u v) (Icc u v)) :
    Dynamics.coverEntropy f (Icc u v) = ((Dynamics.lapGrowthRate f u v : ℝ) : EReal) := by
  rcases eq_or_lt_of_le hf_pm.le with rfl | huv
  · have hsing : Icc u u = {u} := Icc_self u
    rw [hsing, Dynamics.coverEntropy_singleton]
    have h0 : Dynamics.lapGrowthRate f u u = 0 := by
      refine le_antisymm ?_ (Dynamics.lapGrowthRate_nonneg hf_pm hf_cont hmaps)
      calc
        Dynamics.lapGrowthRate f u u ≤ Real.log (Dynamics.lapNumber f u u : ℝ) :=
          Dynamics.lapGrowthRate_le_log_lapNumber hf_pm hf_cont hmaps
        _ = 0 := by simp [Dynamics.lapNumber_self]
    rw [h0, EReal.coe_zero]
  · have h1_le : Dynamics.coverEntropy f (Icc u v) ≤
        ((Real.log (Dynamics.lapNumber f u v : ℝ) : ℝ) : EReal) :=
      coverEntropy_le_log_lapNumber_of_lt huv hf_pm hmaps
    have hne_top : Dynamics.coverEntropy f (Icc u v) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) h1_le
    have hne_bot : Dynamics.coverEntropy f (Icc u v) ≠ ⊥ :=
      (lt_of_lt_of_le EReal.bot_lt_zero
        (Dynamics.coverEntropy_nonneg f ⟨u, left_mem_Icc.mpr huv.le⟩)).ne'
    set hval : ℝ := (Dynamics.coverEntropy f (Icc u v)).toReal
    have hcoe : Dynamics.coverEntropy f (Icc u v) = (hval : EReal) :=
      (EReal.coe_toReal hne_top hne_bot).symm
    have hupper :
        Dynamics.coverEntropy f (Icc u v) ≤ ((Dynamics.lapGrowthRate f u v : ℝ) : EReal) := by
      have hunif : UniformContinuousOn f (Icc u v) :=
        isCompact_Icc.uniformContinuousOn_of_continuous hf_cont
      rw [hcoe, EReal.coe_le_coe_iff, Dynamics.lapGrowthRate_def]
      refine le_csInf ((nonempty_Ici (a := (1 : ℕ))).image _) ?_
      rintro _ ⟨p, hp, rfl⟩
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
      have hit := Dynamics.coverEntropy_iterate_of_uniformContinuousOn hunif Subset.rfl hmaps hp
      have hle_p := coverEntropy_le_log_lapNumber_of_lt huv
        (hf_pm.iterate hf_cont hmaps hp)
        (continuousOn_iterate_mapsTo_Icc hf_cont hmaps p).2
      rw [hit, hcoe, ← EReal.coe_natCast, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hle_p
      exact (le_div_iff₀ hp_pos).mpr (by linarith [mul_comm (p : ℝ) hval])
    have hlower :
        ((Dynamics.lapGrowthRate f u v : ℝ) : EReal) ≤ Dynamics.coverEntropy f (Icc u v) := by
      rw [hcoe, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨p₀, hp₀⟩ := exists_nat_ge (Real.log 2 / ε + 1)
      let p : ℕ := max p₀ 1
      have hp : 1 ≤ p := le_max_right p₀ 1
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
      have hlog_le : Real.log 2 / (p : ℝ) ≤ ε := by
        rw [div_le_iff₀ hp_pos]
        have h1 : Real.log 2 / ε + 1 ≤ (p : ℝ) := hp₀.trans (Nat.cast_le.mpr (le_max_left p₀ 1))
        have h2 := (div_le_iff₀ hε).mp (by linarith : Real.log 2 / ε ≤ (p : ℝ))
        linarith
      exact (lapGrowthRate_le_coverEntropy_add_log_two_div huv hf_pm hf_cont hmaps hp hcoe).trans
        (by linarith)
    exact le_antisymm hupper hlower

/-- **Misiurewicz–Szlenk theorem (Theorem 5.2)**: for any continuous piecewise monotone self-map
$f : \mathbb{R} \to \mathbb{R}$ of $[u, v]$, the topological entropy
$h(f) = \mathrm{coverEntropy}(f; [u, v])$ satisfies
$h(f) = \lim_{n \to \infty} \frac{1}{n} \log \ell(f^{[n]}; [u, v]) =
\inf_{n \ge 1} \frac{1}{n} \log \ell(f^{[n]}; [u, v])$. -/
theorem misiurewicz_szlenk_theorem {f : ℝ → ℝ} {u v : ℝ}
    (hf_pm : Dynamics.IsPiecewiseMonotoneOnIcc f u v)
    (hf_cont : ContinuousOn f (Icc u v))
    (hmaps : MapsTo f (Icc u v) (Icc u v)) :
    Dynamics.coverEntropy f (Icc u v) = ((Dynamics.lapGrowthRate f u v : ℝ) : EReal) ∧
    Filter.Tendsto
      (fun n : ℕ ↦ Real.log (Dynamics.lapNumber (f^[n]) u v : ℝ) / (n : ℝ))
      Filter.atTop (nhds (Dynamics.lapGrowthRate f u v)) ∧
    Dynamics.lapGrowthRate f u v =
      sInf ((fun n : ℕ ↦ Real.log (Dynamics.lapNumber (f^[n]) u v : ℝ) / (n : ℝ)) '' Ici 1) :=
  ⟨misiurewicz_szlenk_topologicalEntropy hf_pm hf_cont hmaps,
    (misiurewicz_szlenk_lapGrowthRate hf_pm hf_cont hmaps).1,
    (misiurewicz_szlenk_lapGrowthRate hf_pm hf_cont hmaps).2⟩

end Papers.arxiv_2102_07974
