module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Ahmad Mojallal, Ji-Hwan Jung, Gi-Sang
   Cheon, Suh-Ryung Kim, Bumtle Kang, "Structural properties of Toeplitz graphs",
   arXiv:2112.14371v1, https://arxiv.org/abs/2112.14371v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14371.Basic
public import Papers.arxiv_2112_14371.EdgeCliqueCover

/-!
# Edge and Vertex Clique Cover Numbers of Toeplitz Graphs

Exact formulas, boundary-case analysis and sharp repair, extremal jump-set comparison, and
intended-domain witnesses for the edge clique cover number $\theta_E$ and vertex clique cover
number $\theta_v$ of finite Toeplitz graphs $G_n\langle t, 2t, \ldots, kt \rangle$:

1. **Complement chromatic duality (Eq. (1))**: $\theta_v(G) = \chi(\overline{G})$ is
   provided at full `[Finite V]` generality by
   `coe_vertexCliqueCoverNum_eq_chromaticNumber_compl` and
   `vertexCliqueCoverNum_eq_toNat_chromaticNumber_compl` in
   `Papers.arxiv_2112_14371.EdgeCliqueCover`.
2. **Edge clique cover number (Theorem 2.9)**: complete-graph characterization of unit-step
   Toeplitz graphs $G_m\langle 1, \ldots, k \rangle$ for $m \le k + 1$, explicit boundary witness
   $G_3\langle 2 \rangle$ showing that $\max\{t, n - kt\}$ fails when $t < n < 2t$,
   exact unconditional formula $\theta_E(G_n\langle t, 2t, \ldots, kt \rangle) =
   \min\{\max\{t, n - kt\}, n - t\}$ for all $n \in \mathbb{N}$ and $t, k \ge 1$, sharp repaired
   $\max\{t, n - kt\}$ formula under $2t \le n$ (and unconditionally under $k \ge 2$, $kt < n$),
   and unconditional comparison $\theta_E(G_n\langle t, 2t, \ldots, kt \rangle) \le
   \theta_E(G_n\langle s_1, \ldots, s_k \rangle)$ whenever $s_1 = t$ and $s_k = kt$.
3. **Vertex clique cover number (Theorem 2.10)**: exact unit-step formula
   $\theta_v(G_m\langle 1, \ldots, k \rangle) = \lceil m / (k + 1) \rceil$ and multi-step
   residue-class decomposition formula
   $\theta_v(G_n\langle t, 2t, \ldots, kt \rangle) =
   s \lceil \lceil n / t \rceil / (k + 1) \rceil +
   (t - s) \lceil \lfloor n / t \rfloor / (k + 1) \rceil$ in `ℕ`, `ℚ`-ceiling/floor, and `ℕ∞`
   (`cliqueCoverNumber`) forms.
4. **Benchmark witnesses**: exact evaluations on $G_{11}\langle 2, 4 \rangle$ ($\theta_E = 7$,
   $\theta_v = 4$) and comparison $5 = \theta_E(G_{11}\langle 2, 4, 6 \rangle) \le
   \theta_E(G_{11}\langle 2, 3, 6 \rangle)$.

## Main declarations

- `toeplitzGraph_Icc_eq_top_of_le`, `edgeCliqueCoverNum_toeplitzGraph_Icc_of_le`.
- `edgeCliqueCoverNum_toeplitzGraph_three_two`,
  `edgeCliqueCoverNum_toeplitzGraph_mul_counterexample`.
- `edgeCliqueCoverNum_toeplitzGraph_mul_eq_min`,
  `edgeCliqueCoverNum_toeplitzGraph_mul`,
  `edgeCliqueCoverNum_toeplitzGraph_mul_of_two_le`,
  `edgeCliqueCoverNum_toeplitzGraph_mul_le_range`.
- `vertexCliqueCoverNum_toeplitzGraph_Icc`,
  `vertexCliqueCoverNum_toeplitzGraph_Icc_rat`,
  `vertexCliqueCoverNum_toeplitzGraph_mul_nat`,
  `vertexCliqueCoverNum_toeplitzGraph_mul_rat_of_one_le`,
  `vertexCliqueCoverNum_toeplitzGraph_mul_rat`,
  `cliqueCoverNumber_toeplitzGraph_mul_rat`.
- `edgeCliqueCoverNum_toeplitzGraph_eleven_two_four`,
  `vertexCliqueCoverNum_toeplitzGraph_eleven_two_four`,
  `edgeCliqueCoverNum_toeplitzGraph_eleven_two_four_six`,
  `edgeCliqueCoverNum_toeplitzGraph_eleven_two_four_six_le_two_three_six`.

## Source correspondence

- `Subgraph_characterizations_of_Toeplitz_graphs_R2_.tex`:
  - Eq. (1) (line 279): `coe_vertexCliqueCoverNum_eq_chromaticNumber_compl` and
    `vertexCliqueCoverNum_eq_toNat_chromaticNumber_compl`
    (in `Papers.arxiv_2112_14371.EdgeCliqueCover`).
  - Theorem 2.9 (lines 418–421):
    `edgeCliqueCoverNum_toeplitzGraph_three_two`,
    `edgeCliqueCoverNum_toeplitzGraph_mul_counterexample`,
    `toeplitzGraph_Icc_eq_top_of_le`,
    `edgeCliqueCoverNum_toeplitzGraph_Icc_of_le`,
    `edgeCliqueCoverNum_toeplitzGraph_mul_eq_min`,
    `edgeCliqueCoverNum_toeplitzGraph_mul`,
    `edgeCliqueCoverNum_toeplitzGraph_mul_of_two_le`,
    `edgeCliqueCoverNum_toeplitzGraph_mul_le_range`.
  - Theorem 2.10 (lines 446–449):
    `vertexCliqueCoverNum_toeplitzGraph_Icc`,
    `vertexCliqueCoverNum_toeplitzGraph_Icc_rat`,
    `vertexCliqueCoverNum_toeplitzGraph_mul_nat`,
    `vertexCliqueCoverNum_toeplitzGraph_mul_rat_of_one_le`,
    `vertexCliqueCoverNum_toeplitzGraph_mul_rat`,
    `cliqueCoverNumber_toeplitzGraph_mul_rat`.

## Formalization notes

- **Note 1 (Theorem 2.9, lines 418–428)**: Theorem 2.9 states
  $\theta_E(G_n\langle t, 2t, \ldots, kt \rangle) = \max\{t, n - kt\}$ for a Toeplitz graph
  $G = G_n\langle t, 2t, \ldots, kt \rangle$ ($1 \le t$, $1 \le k$, $kt < n$), arguing on line 424
  that "$G$ has $t$ components and so $\theta_E(G) \ge t$." When $k = 1$ and $t < n < 2t$, however,
  the last $2t - n$ residue-class components $H_{n - t + 1}, \ldots, H_t$ are isolated vertices
  (`1` vertex, `0` edges), which require `0` cliques in an edge clique cover rather than `1`.
  Specifically, for $(n, t, k) = (3, 2, 1)$, $G_3\langle 2 \rangle$ satisfies $1 \le t = kt = 2 <
  3 = n$ and has unique edge $\{0, 2\}$ with isolated vertex `1`, so
  $\theta_E(G_3\langle 2 \rangle) = 1 \ne 2 = \max\{2, 3 - 2\}$
  (`edgeCliqueCoverNum_toeplitzGraph_three_two`,
  `edgeCliqueCoverNum_toeplitzGraph_mul_counterexample`).
  Every component has at least `2` vertices (hence at least `1` edge) iff $2t \le n$, which holds
  automatically whenever $k \ge 2$ and $kt < n$. The exact formula across all $n \in \mathbb{N}$
  and $t, k \ge 1$ is $\min\{\max\{t, n - kt\}, n - t\}$
  (`edgeCliqueCoverNum_toeplitzGraph_mul_eq_min`), yielding $\max\{t, n - kt\}$ under
  the sharp hypothesis $2t \le n$ (`edgeCliqueCoverNum_toeplitzGraph_mul`) and under
  $k \ge 2$, $kt < n$ (`edgeCliqueCoverNum_toeplitzGraph_mul_of_two_le`). The
  "Moreover" inequality $\theta_E(G) \le \theta_E(H)$ needs no extra hypothesis because $G = H$ for
  $k \in \{1, 2\}$ (`edgeCliqueCoverNum_toeplitzGraph_mul_le_range`).
-/

public section

namespace Papers.arxiv_2112_14371

open SimpleGraph

/-! ### 1. Arithmetic and Extremal-Jump Helpers -/

private lemma sum_fin_ite_lt {t s : ℕ} (hst : s ≤ t) (a b : ℕ) :
    (∑ r : Fin t, if r.val < s then a else b) = s * a + (t - s) * b := by
  induction t generalizing s with
  | zero =>
    obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hst
    simp
  | succ t ih =>
    rw [Fin.sum_univ_castSucc]
    rcases eq_or_lt_of_le hst with rfl | hlt
    · have hcongr : (∑ r : Fin t, if (Fin.castSucc r).val < t + 1 then a else b) =
          ∑ r : Fin t, if r.val < t then a else b :=
        Finset.sum_congr rfl fun r _ ↦ by simp [Fin.val_castSucc, r.isLt]
      rw [hcongr, ih le_rfl]
      simp only [Nat.sub_self, zero_mul, add_zero, Fin.val_last, lt_add_iff_pos_right, zero_lt_one,
         ↓reduceIte]
      ring
    · have hst' : s ≤ t := Nat.le_of_lt_succ hlt
      have hcongr : (∑ r : Fin t, if (Fin.castSucc r).val < s then a else b) =
          ∑ r : Fin t, if r.val < s then a else b :=
        Finset.sum_congr rfl fun r _ ↦ by simp [Fin.val_castSucc]
      rw [hcongr, ih hst']
      simp only [Fin.val_last, not_lt.mpr hst', ↓reduceIte]
      have hsub : t + 1 - s = (t - s) + 1 := by omega
      rw [hsub]
      ring

private lemma nat_ceil_rat_div {a b : ℕ} (hb : 0 < b) :
    ⌈(a : ℚ) / (b : ℚ)⌉₊ = (a + b - 1) / b := by
  have hb_pos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  refine le_antisymm ?_ ?_
  · rw [Nat.ceil_le, div_le_iff₀ hb_pos]
    have hdiv := Nat.div_add_mod (a + b - 1) b
    have hmod := Nat.mod_lt (a + b - 1) hb
    have hle : a ≤ ((a + b - 1) / b) * b := by
      rw [Nat.mul_comm b] at hdiv
      omega
    exact_mod_cast hle
  · set r := ⌈(a : ℚ) / (b : ℚ)⌉₊
    have hr_rat : (a : ℚ) ≤ (r : ℚ) * (b : ℚ) := (div_le_iff₀ hb_pos).mp (Nat.le_ceil _)
    have hr_nat : a ≤ r * b := by exact_mod_cast hr_rat
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hb).mpr (by rw [Nat.succ_mul]; omega))

private lemma nat_floor_rat_div {a b : ℕ} (hb : 0 < b) :
    ⌊(a : ℚ) / (b : ℚ)⌋₊ = a / b := by
  have hb_pos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  refine le_antisymm ?_ ?_
  · set r := ⌊(a : ℚ) / (b : ℚ)⌋₊
    have hr_rat : (r : ℚ) * (b : ℚ) ≤ (a : ℚ) :=
      (le_div_iff₀ hb_pos).mp (Nat.floor_le (by positivity))
    have hr_nat : r * b ≤ a := by exact_mod_cast hr_rat
    exact (Nat.le_div_iff_mul_le hb).mpr hr_nat
  · rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hb_pos]
    exact_mod_cast Nat.div_mul_le_self a b

private lemma sub_le_edgeCliqueCoverNum_of_forall_le {n L : ℕ} {S : Set ℕ}
    (hL_mem : L ∈ S) (hL_pos : 1 ≤ L) (hS_le : ∀ x ∈ S, x ≤ L) :
    n - L ≤ edgeCliqueCoverNum (toeplitzGraph n S) := by
  let u : Fin (n - L) → Fin n := fun i ↦ ⟨i.val, by omega⟩
  let v : Fin (n - L) → Fin n := fun i ↦ ⟨i.val + L, by omega⟩
  have hadj (i : Fin (n - L)) : (toeplitzGraph n S).Adj (u i) (v i) := by
    rw [toeplitzGraph_adj]
    refine ⟨fun h ↦ ?_, ?_⟩
    · have : i.val = i.val + L := congrArg Fin.val h
      omega
    · have habs : Int.natAbs ((u i : ℤ) - (v i : ℤ)) = L := by
        change Int.natAbs ((i.val : ℤ) - ((i.val + L : ℕ) : ℤ)) = L
        omega
      rwa [habs]
  have hnot_adj {i j : Fin (n - L)} (hij : i < j) : ¬ (toeplitzGraph n S).Adj (u i) (v j) := by
    rw [toeplitzGraph_adj]
    rintro ⟨_, hmem⟩
    have habs : Int.natAbs ((u i : ℤ) - (v j : ℤ)) = j.val + L - i.val := by
      change Int.natAbs ((i.val : ℤ) - ((j.val + L : ℕ) : ℤ)) = j.val + L - i.val
      have : i.val < j.val := hij
      omega
    have hle := hS_le _ hmem
    have : i.val < j.val := hij
    omega
  simpa using card_le_edgeCliqueCoverNum_of_pairwise_not_isClique (u := u) (v := v) hadj
    fun i j hij hcl ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hnot_adj hlt (hcl (by simp) (by simp) fun h ↦ by
          have : i.val = j.val + L := congrArg Fin.val h
          have : i.val < j.val := hlt
          omega)
      · exact hnot_adj hgt (hcl (by simp) (by simp) fun h ↦ by
          have : j.val = i.val + L := congrArg Fin.val h
          have : j.val < i.val := hgt
          omega)

private lemma le_edgeCliqueCoverNum_of_two_mul_le_of_forall_ge {n t : ℕ} {S : Set ℕ}
    (ht_mem : t ∈ S) (ht_pos : 1 ≤ t) (h2t : 2 * t ≤ n) (hS_ge : ∀ x ∈ S, t ≤ x) :
    t ≤ edgeCliqueCoverNum (toeplitzGraph n S) := by
  let u : Fin t → Fin n := fun i ↦ ⟨i.val, by omega⟩
  let v : Fin t → Fin n := fun i ↦ ⟨i.val + t, by omega⟩
  have hadj (i : Fin t) : (toeplitzGraph n S).Adj (u i) (v i) := by
    rw [toeplitzGraph_adj]
    refine ⟨fun h ↦ ?_, ?_⟩
    · have : i.val = i.val + t := congrArg Fin.val h
      omega
    · have habs : Int.natAbs ((u i : ℤ) - (v i : ℤ)) = t := by
        change Int.natAbs ((i.val : ℤ) - ((i.val + t : ℕ) : ℤ)) = t
        omega
      rwa [habs]
  have hnot_adj {i j : Fin t} (hij : i < j) : ¬ (toeplitzGraph n S).Adj (u i) (u j) := by
    rw [toeplitzGraph_adj]
    rintro ⟨_, hmem⟩
    have habs : Int.natAbs ((u i : ℤ) - (u j : ℤ)) = j.val - i.val := by
      change Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) = j.val - i.val
      have : i.val < j.val := hij
      omega
    have hge := hS_ge _ hmem
    have : i.val < j.val := hij
    omega
  simpa using card_le_edgeCliqueCoverNum_of_pairwise_not_isClique (u := u) (v := v) hadj
    fun i j hij hcl ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hnot_adj hlt (hcl (by simp) (by simp) fun h ↦ by
          have hval : i.val = j.val := congrArg (Fin.val : Fin n → ℕ) h
          exact hlt.ne (Fin.ext hval))
      · exact hnot_adj hgt (hcl (by simp) (by simp) fun h ↦ by
          have hval : j.val = i.val := congrArg (Fin.val : Fin n → ℕ) h
          exact hgt.ne (Fin.ext hval))

/-! ### 2. Edge Clique Cover Number: Disproof, Unconditional Formula, Repair, and Comparison -/

/-- When `m ≤ k + 1`, the unit-step Toeplitz graph `toeplitzGraph m (Finset.Icc 1 k)` is the
complete graph `⊤` on `Fin m`. -/
theorem toeplitzGraph_Icc_eq_top_of_le {m k : ℕ} (hmk : m ≤ k + 1) :
    toeplitzGraph m (Finset.Icc 1 k : Set ℕ) = ⊤ := by
  ext u v
  simp only [toeplitzGraph_adj, top_adj, Finset.mem_coe, Finset.mem_Icc, and_iff_left_iff_imp]
  intro hne
  have := Fin.val_ne_of_ne hne
  omega

/-- For `m ≤ k + 1`, the unit-step Toeplitz graph `toeplitzGraph m (Finset.Icc 1 k)` has edge
clique cover number `0` when `m ≤ 1` and `1` when `2 ≤ m`. -/
theorem edgeCliqueCoverNum_toeplitzGraph_Icc_of_le {m k : ℕ} (hmk : m ≤ k + 1) :
    edgeCliqueCoverNum (toeplitzGraph m (Finset.Icc 1 k : Set ℕ)) = if m ≤ 1 then 0 else 1 := by
  rw [toeplitzGraph_Icc_eq_top_of_le hmk]
  split_ifs with hm
  · have : Subsingleton (Fin m) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    exact edgeCliqueCoverNum_top_of_subsingleton
  · have : Nontrivial (Fin m) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
    exact edgeCliqueCoverNum_top_of_nontrivial

/-- On `Fin 3`, the Toeplitz graph $G_3\langle 2 \rangle = \mathrm{toeplitzGraph}\ 3\ \{2\}$ (whose
unique edge is $\{0, 2\}$ with isolated vertex `1`) has edge clique cover number `1`. -/
theorem edgeCliqueCoverNum_toeplitzGraph_three_two :
    edgeCliqueCoverNum (toeplitzGraph 3 ({2} : Set ℕ)) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [edgeCliqueCoverNum_le_iff, isEdgeCliqueCoverable_iff_exists_fin]
    refine ⟨fun _ ↦ ({0, 2} : Set (Fin 3)), fun _ ↦ isClique_pair.mpr fun _ ↦ by decide,
      fun u v hadj ↦ ⟨0, ?_⟩⟩
    revert hadj
    fin_cases u <;> fin_cases v <;> decide
  · have hne : toeplitzGraph 3 ({2} : Set ℕ) ≠ ⊥ := fun h ↦ by
      have hadj : (toeplitzGraph 3 ({2} : Set ℕ)).Adj 0 2 := by decide
      rw [h] at hadj
      exact hadj
    have h0 := mt edgeCliqueCoverNum_eq_zero_iff.mp hne
    omega

/-- Counterexample to the unguarded $\max\{t, n - kt\}$ formula when $t < n < 2t$: for
`(n, t, k) = (3, 2, 1)`, the parameters satisfy `1 ≤ t`, `1 ≤ k`, and `k * t < n`, yet
`edgeCliqueCoverNum (toeplitzGraph n ((Finset.Icc 1 k).image (· * t))) = 1 ≠ 2 =
max t (n - k * t)`. -/
theorem edgeCliqueCoverNum_toeplitzGraph_mul_counterexample :
    let n := 3; let t := 2; let k := 1
    1 ≤ t ∧ 1 ≤ k ∧ k * t < n ∧
      edgeCliqueCoverNum (toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ)) ≠
        max t (n - k * t) := by
  dsimp only
  have himg : ((Finset.Icc 1 1).image (· * 2) : Set ℕ) = ({2} : Set ℕ) := by simp
  rw [himg, edgeCliqueCoverNum_toeplitzGraph_three_two]
  omega

private lemma edgeCliqueCoverNum_toeplitzGraph_mul_le_sub {n t k : ℕ} (ht : 1 ≤ t)
    (hgt : (k + 1) * t < n) :
    edgeCliqueCoverNum (toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ)) ≤ n - k * t := by
  rw [edgeCliqueCoverNum_le_iff, isEdgeCliqueCoverable_iff_exists_fin]
  let f : Fin (n - k * t) → Set (Fin n) :=
    fun i ↦ {w : Fin n | ∃ m ≤ k, w.val = i.val + m * t}
  have hcl (i : Fin (n - k * t)) :
      (toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ)).IsClique (f i) := by
    rintro x ⟨a, ha, hx⟩ y ⟨b, hb, hy⟩ hxy
    have hab : a ≠ b := fun h ↦ hxy (Fin.ext (by subst h; omega))
    rw [toeplitzGraph_adj]
    refine ⟨hxy, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨Int.natAbs ((a : ℤ) - (b : ℤ)),
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩)⟩
    have hsub : (x : ℤ) - (y : ℤ) = ((a : ℤ) - (b : ℤ)) * (t : ℤ) := by
      rw [hx, hy]
      push_cast
      ring
    rw [hsub, Int.natAbs_mul, Int.natAbs_natCast]
  have hcov_lt {u v : Fin n} (huv : u.val < v.val)
      (hadj : (toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ)).Adj u v) :
      ∃ i : Fin (n - k * t), u ∈ f i ∧ v ∈ f i := by
    rcases Finset.mem_image.mp (toeplitzGraph_adj.mp hadj).2 with ⟨d, hd_mem, hd_eq⟩
    obtain ⟨hd1, hdk⟩ := Finset.mem_Icc.mp hd_mem
    have hv_eq : v.val = u.val + d * t := by
      have habs : Int.natAbs ((u : ℤ) - (v : ℤ)) = v.val - u.val := by omega
      omega
    rcases le_or_gt (k * t) v.val with hkt | hkt
    · refine ⟨⟨v.val - k * t, by omega⟩, ⟨k - d, Nat.sub_le k d, ?_⟩, ⟨k, le_rfl, by dsimp; omega⟩⟩
      dsimp
      have hd_le : d * t ≤ k * t := Nat.mul_le_mul_right t hdk
      rw [Nat.sub_mul]
      omega
    · have hmod_lt : v.val % t < n - k * t := by
        have := Nat.mod_lt v.val ht
        have : (k + 1) * t = k * t + t := by ring
        omega
      have hmod_eq : v.val % t = u.val % t := by
        rw [hv_eq, Nat.add_mul_mod_self_right]
      have hv_div : v.val / t < k := (Nat.div_lt_iff_lt_mul ht).mpr hkt
      have hu_div : u.val / t < k := (Nat.div_lt_iff_lt_mul ht).mpr (by omega)
      refine ⟨⟨v.val % t, hmod_lt⟩, ⟨u.val / t, hu_div.le, ?_⟩, ⟨v.val / t, hv_div.le, ?_⟩⟩
      · dsimp
        have := Nat.mod_add_div u.val t
        rw [hmod_eq, Nat.mul_comm]
        omega
      · dsimp
        have := Nat.mod_add_div v.val t
        rw [Nat.mul_comm]
        omega
  refine ⟨f, hcl, fun u v hadj ↦ ?_⟩
  rcases lt_trichotomy u.val v.val with huv | heq | hvu
  · exact hcov_lt huv hadj
  · exact absurd (Fin.ext heq) hadj.ne
  · obtain ⟨i, hvi, hui⟩ := hcov_lt hvu hadj.symm
    exact ⟨i, hui, hvi⟩

/-- **Exact Unconditional Edge Clique Cover Number Formula**: for all `n : ℕ` and positive integers
`1 ≤ t` and `1 ≤ k`, the edge clique cover number of
`toeplitzGraph n ((Finset.Icc 1 k).image (· * t))` equals `min (max t (n - k * t)) (n - t)`. -/
theorem edgeCliqueCoverNum_toeplitzGraph_mul_eq_min {n t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) :
    edgeCliqueCoverNum (toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ)) =
      min (max t (n - k * t)) (n - t) := by
  rcases le_or_gt n t with hnt | htn
  · have hbot : toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ) = ⊥ := by
      refine toeplitzGraph_eq_bot_of_forall_ge fun x hx ↦ ?_
      rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      exact hnt.trans (by simpa using Nat.mul_le_mul_right t hm1)
    rw [hbot, edgeCliqueCoverNum_bot]
    omega
  · rcases le_or_gt n ((k + 1) * t) with hle | hgt
    · rw [edgeCliqueCoverNum_eq_sum_connectedComponent_equiv _
        (toeplitzMulConnectedComponentEquiv ht hk htn.le)]
      have hterm (r : Fin t) :
          edgeCliqueCoverNum ((toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ)).induce
            (toeplitzMulConnectedComponentEquiv ht hk htn.le r).supp) =
            if r.val < min t (n - t) then 1 else 0 := by
        rw [supp_toeplitzMulConnectedComponentEquiv,
          Iso.edgeCliqueCoverNum_eq (toeplitzMulComponentIso (k := k) ht htn.le r)]
        have hdiv_lt : (n - (r.val + 1)) / t < k + 1 :=
          (Nat.div_lt_iff_lt_mul ht).mpr (by omega)
        rw [edgeCliqueCoverNum_toeplitzGraph_Icc_of_le (by omega)]
        have hiff : (n - (r.val + 1)) / t + 1 ≤ 1 ↔ ¬ r.val < min t (n - t) := by
          have h0 : (n - (r.val + 1)) / t + 1 ≤ 1 ↔ (n - (r.val + 1)) / t = 0 := by
            generalize (n - (r.val + 1)) / t = q
            omega
          rw [h0, Nat.div_eq_zero_iff_lt ht]
          have := r.isLt
          omega
        by_cases hr : r.val < min t (n - t) <;> simp [hr, hiff]
      simp_rw [hterm]
      rw [sum_fin_ite_lt (Nat.min_le_left t (n - t)) 1 0]
      have : (k + 1) * t = k * t + t := by ring
      omega
    · have h_rhs : min (max t (n - k * t)) (n - t) = n - k * t := by
        have : (k + 1) * t = k * t + t := by ring
        have := Nat.mul_le_mul_right t hk
        omega
      rw [h_rhs]
      refine le_antisymm (edgeCliqueCoverNum_toeplitzGraph_mul_le_sub ht hgt) ?_
      refine sub_le_edgeCliqueCoverNum_of_forall_le ?_ (Nat.mul_pos hk ht) ?_
      · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, le_rfl⟩, rfl⟩)
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
        exact Nat.mul_le_mul_right t (Finset.mem_Icc.mp hm).2

/-- **Sharp Repaired Edge Clique Cover Number Formula (`2 * t ≤ n`)**: for `1 ≤ t`, `1 ≤ k`, and
`2 * t ≤ n`, every connected component of `toeplitzGraph n ((Finset.Icc 1 k).image (· * t))` has at
least two vertices, and its edge clique cover number equals `max t (n - k * t)`. -/
theorem edgeCliqueCoverNum_toeplitzGraph_mul {n t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k)
    (h2t : 2 * t ≤ n) :
    edgeCliqueCoverNum (toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ)) =
      max t (n - k * t) := by
  rw [edgeCliqueCoverNum_toeplitzGraph_mul_eq_min ht hk]
  have := Nat.mul_le_mul_right t hk
  omega

/-- When `2 ≤ k` and `k * t < n` (`1 ≤ t`), the condition `2 * t ≤ n` holds automatically and the
edge clique cover number of `toeplitzGraph n ((Finset.Icc 1 k).image (· * t))` equals
`max t (n - k * t)`. -/
theorem edgeCliqueCoverNum_toeplitzGraph_mul_of_two_le {n t k : ℕ} (ht : 1 ≤ t) (hk : 2 ≤ k)
    (hkt : k * t < n) :
    edgeCliqueCoverNum (toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ)) =
      max t (n - k * t) := by
  have := Nat.mul_le_mul_right t hk
  exact edgeCliqueCoverNum_toeplitzGraph_mul ht (by omega) (by omega)

/-- **Unconditional Extremal Jump-Set Comparison**: for any `1 ≤ t`, `1 ≤ k`, and strictly
increasing jump sequence `s : Fin k → ℕ` with first jump `s ⟨0, hk⟩ = t`, last jump
`s ⟨k - 1, _⟩ = k * t`, and `∀ i, s i < n`, the arithmetic-progression Toeplitz graph minimizes the
edge clique cover number:
`edgeCliqueCoverNum (toeplitzGraph n ((Finset.Icc 1 k).image (· * t))) ≤
edgeCliqueCoverNum (toeplitzGraph n (Set.range s))`. -/
theorem edgeCliqueCoverNum_toeplitzGraph_mul_le_range {n t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k)
    {s : Fin k → ℕ} (hs_mono : StrictMono s) (hs_first : s ⟨0, hk⟩ = t)
    (hs_last : s ⟨k - 1, by omega⟩ = k * t) (hsn : ∀ i, s i < n) :
    edgeCliqueCoverNum (toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ)) ≤
      edgeCliqueCoverNum (toeplitzGraph n (Set.range s)) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hset : ((Finset.Icc 1 1).image (· * t) : Set ℕ) = Set.range s := by
      ext x
      simp only [Finset.Icc_self, Finset.image_singleton, one_mul, Finset.coe_singleton,
        Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_one]
      rw [show (0 : Fin 1) = ⟨0, hk⟩ from rfl, hs_first, eq_comm]
    rw [hset]
  · have hkt : k * t < n := hs_last ▸ hsn ⟨k - 1, by omega⟩
    have h2t : 2 * t ≤ n := by
      have := Nat.mul_le_mul_right t (show 2 ≤ k by omega)
      omega
    rw [edgeCliqueCoverNum_toeplitzGraph_mul ht hk h2t]
    refine max_le ?_ ?_
    · refine le_edgeCliqueCoverNum_of_two_mul_le_of_forall_ge ⟨⟨0, hk⟩, hs_first⟩ ht h2t ?_
      rintro _ ⟨i, rfl⟩
      rw [← hs_first]
      exact hs_mono.monotone (show (⟨0, hk⟩ : Fin k) ≤ i by
        rw [Fin.le_def]
        exact Nat.zero_le i.val)
    · refine sub_le_edgeCliqueCoverNum_of_forall_le ⟨⟨k - 1, by omega⟩, hs_last⟩
        (Nat.mul_pos hk ht) ?_
      rintro _ ⟨i, rfl⟩
      rw [← hs_last]
      exact hs_mono.monotone (show i ≤ ⟨k - 1, by omega⟩ by
        rw [Fin.le_def]
        dsimp
        have := i.isLt
        omega)

/-! ### 3. Vertex Clique Cover Number of Unit-Step and Multi-Step Toeplitz Graphs -/

/-- For all `m, k : ℕ`, the vertex clique cover number of the unit-step Toeplitz graph
`toeplitzGraph m (Finset.Icc 1 k)` equals `(m + k) / (k + 1)`. -/
theorem vertexCliqueCoverNum_toeplitzGraph_Icc (m k : ℕ) :
    vertexCliqueCoverNum (toeplitzGraph m (Finset.Icc 1 k : Set ℕ)) = (m + k) / (k + 1) := by
  refine le_antisymm ?_ ?_
  · rw [vertexCliqueCoverNum_le_iff, isCliqueCoverable_iff_exists_isVertexCliqueCover_fin]
    let q := (m + k) / (k + 1)
    let f : Fin q → Set (Fin m) := fun b ↦ {u : Fin m | u.val / (k + 1) = b.val}
    refine ⟨f, fun b u hu v hv huv ↦ ?_, ?_⟩
    · rw [toeplitzGraph_adj]
      have hdiv_u := Nat.div_add_mod u.val (k + 1)
      have hdiv_v := Nat.div_add_mod v.val (k + 1)
      have hmod_u := Nat.mod_lt u.val (show 0 < k + 1 by omega)
      have hmod_v := Nat.mod_lt v.val (show 0 < k + 1 by omega)
      have hu_eq : u.val / (k + 1) = b.val := hu
      have hv_eq : v.val / (k + 1) = b.val := hv
      rw [hu_eq] at hdiv_u
      rw [hv_eq] at hdiv_v
      have hval_ne := Fin.val_ne_of_ne huv
      refine ⟨huv, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩
    · ext u
      refine ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ?_⟩
      have hmul : (u.val / (k + 1) + 1) * (k + 1) ≤ m + k := by
        have hle := Nat.div_mul_le_self u.val (k + 1)
        have := u.isLt
        rw [Nat.succ_mul]
        omega
      have hlt : u.val / (k + 1) < q := (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr hmul
      exact ⟨⟨u.val / (k + 1), hlt⟩, rfl⟩
  · have hcl : (toeplitzGraph m (Finset.Icc 1 k : Set ℕ)).cliqueNum ≤ k + 1 := by
      have h1 := cliqueNum_toeplitzGraph_finset_le m (Finset.Icc 1 k)
      rw [Nat.card_Icc] at h1
      omega
    have hdiv := div_le_vertexCliqueCoverNum_of_cliqueNum_le (Nat.succ_pos k) hcl
    rwa [Nat.card_fin, show m + (k + 1) - 1 = m + k by omega] at hdiv

/-- `ℚ`-ceiling form of `vertexCliqueCoverNum_toeplitzGraph_Icc`: for all `m, k : ℕ`,
`vertexCliqueCoverNum (toeplitzGraph m (Finset.Icc 1 k)) = ⌈(m : ℚ) / ((k + 1 : ℕ) : ℚ)⌉₊`. -/
theorem vertexCliqueCoverNum_toeplitzGraph_Icc_rat (m k : ℕ) :
    vertexCliqueCoverNum (toeplitzGraph m (Finset.Icc 1 k : Set ℕ)) =
      ⌈(m : ℚ) / ((k + 1 : ℕ) : ℚ)⌉₊ := by
  rw [vertexCliqueCoverNum_toeplitzGraph_Icc, nat_ceil_rat_div (Nat.succ_pos k),
    Nat.add_succ_sub_one]

private lemma component_size_toeplitzGraph_mul_eq {n t s : ℕ} (ht : 1 ≤ t) (htn : t ≤ n)
    (hs1 : 1 ≤ s) (hst : s ≤ t) (hmod : s ≡ n [MOD t]) (r : Fin t) :
    (n - (r.val + 1)) / t + 1 = if r.val < s then (n + t - 1) / t else n / t := by
  have hmod_eq : s % t = n % t := hmod
  have hdiv_pos : 1 ≤ n / t := Nat.div_pos htn ht
  have hn_decomp : (n / t) * t + n % t = n := by
    have := Nat.div_add_mod n t
    rwa [Nat.mul_comm] at this
  rcases eq_or_lt_of_le hst with hs_eq | hslt
  · subst hs_eq
    have hn_mod : n % s = 0 := by rw [← hmod_eq, Nat.mod_self]
    have hn_eq : n = (n / s) * s := by omega
    have hr_lt : r.val < s := r.isLt
    simp only [hr_lt, ↓reduceIte]
    have h1 : n - (r.val + 1) = (s - 1 - r.val) + (n / s - 1) * s := by
      rw [Nat.sub_mul, one_mul]
      have : 1 * s ≤ (n / s) * s := Nat.mul_le_mul_right s hdiv_pos
      omega
    have h2 : n + s - 1 = (s - 1) + (n / s) * s := by omega
    rw [h1, h2, Nat.add_mul_div_right _ _ ht, Nat.add_mul_div_right _ _ ht,
      Nat.div_eq_of_lt (show s - 1 - r.val < s by omega),
      Nat.div_eq_of_lt (show s - 1 < s by omega)]
    omega
  · have hs_eq : n % t = s := by rw [← hmod_eq, Nat.mod_eq_of_lt hslt]
    have hceil : (n + t - 1) / t = n / t + 1 := by
      have h : n + t - 1 = (s - 1) + (n / t + 1) * t := by
        rw [Nat.succ_mul]
        omega
      rw [h, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt (by omega), zero_add]
    split_ifs with hr
    · rw [hceil]
      have h : n - (r.val + 1) = (s - 1 - r.val) + (n / t) * t := by omega
      rw [h, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt (by omega), zero_add]
    · have h : n - (r.val + 1) = (t + s - 1 - r.val) + (n / t - 1) * t := by
        rw [Nat.sub_mul, one_mul]
        have : 1 * t ≤ (n / t) * t := Nat.mul_le_mul_right t hdiv_pos
        have := r.isLt
        omega
      rw [h, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt (by omega)]
      omega

private lemma vertexCliqueCoverNum_toeplitzGraph_mul_nat_of_le {n t k s : ℕ} (ht : 1 ≤ t)
    (hk : 1 ≤ k) (htn : t ≤ n) (hs1 : 1 ≤ s) (hst : s ≤ t) (hmod : s ≡ n [MOD t]) :
    vertexCliqueCoverNum (toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ)) =
      s * (((n + t - 1) / t + k) / (k + 1)) + (t - s) * ((n / t + k) / (k + 1)) := by
  rw [vertexCliqueCoverNum_eq_sum_connectedComponent_equiv _
    (toeplitzMulConnectedComponentEquiv ht hk htn)]
  have hterm (r : Fin t) :
      vertexCliqueCoverNum ((toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ)).induce
        (toeplitzMulConnectedComponentEquiv ht hk htn r).supp) =
        if r.val < s then ((n + t - 1) / t + k) / (k + 1) else (n / t + k) / (k + 1) := by
    rw [supp_toeplitzMulConnectedComponentEquiv,
      Iso.vertexCliqueCoverNum_eq (toeplitzMulComponentIso (k := k) ht htn r),
      vertexCliqueCoverNum_toeplitzGraph_Icc,
      component_size_toeplitzGraph_mul_eq ht htn hs1 hst hmod r]
    split_ifs <;> rfl
  simp_rw [hterm]
  exact sum_fin_ite_lt hst _ _

/-- **Exact `ℕ`-Division Vertex Clique Cover Number Formula**: for all `n : ℕ`, `1 ≤ t`, `1 ≤ k`,
and `1 ≤ s ≤ t` with `s ≡ n [MOD t]`, the vertex clique cover number of
`toeplitzGraph n ((Finset.Icc 1 k).image (· * t))` equals
`s * (((n + t - 1) / t + k) / (k + 1)) + (t - s) * ((n / t + k) / (k + 1))`. -/
theorem vertexCliqueCoverNum_toeplitzGraph_mul_nat {n t k s : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k)
    (hs1 : 1 ≤ s) (hst : s ≤ t) (hmod : s ≡ n [MOD t]) :
    vertexCliqueCoverNum (toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ)) =
      s * (((n + t - 1) / t + k) / (k + 1)) + (t - s) * ((n / t + k) / (k + 1)) := by
  rcases le_or_gt t n with htn | hnt
  · exact vertexCliqueCoverNum_toeplitzGraph_mul_nat_of_le ht hk htn hs1 hst hmod
  · have hbot : toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ) = ⊥ := by
      refine toeplitzGraph_eq_bot_of_forall_ge fun x hx ↦ ?_
      rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
      exact hnt.le.trans (by simpa using Nat.mul_le_mul_right t (Finset.mem_Icc.mp hm).1)
    rw [hbot, vertexCliqueCoverNum_bot, Nat.card_fin, Nat.div_eq_of_lt hnt, zero_add,
      Nat.div_eq_of_lt (Nat.lt_succ_self k), mul_zero, add_zero]
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [zero_add, Nat.div_eq_of_lt (show t - 1 < t by omega), zero_add,
        Nat.div_eq_of_lt (Nat.lt_succ_self k), mul_zero]
    · have hs_lt : s < t := lt_of_le_of_ne hst fun h_eq ↦ by
        have hmod_eq : s % t = n % t := hmod
        rw [h_eq, Nat.mod_self, Nat.mod_eq_of_lt hnt] at hmod_eq
        exact hn0 hmod_eq.symm
      have hs_eq : s = n := by
        have hmod_eq : s % t = n % t := hmod
        rwa [Nat.mod_eq_of_lt hs_lt, Nat.mod_eq_of_lt hnt] at hmod_eq
      have hceil : (n + t - 1) / t = 1 := by
        have h : n + t - 1 = (n - 1) + 1 * t := by omega
        rw [h, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt (by omega), zero_add]
      rw [hceil, show (1 + k) / (k + 1) = 1 by rw [add_comm, Nat.div_self (Nat.succ_pos k)],
        mul_one, hs_eq]

/-- **General `ℚ`-Ceiling/Floor Vertex Clique Cover Number Formula (`1 ≤ n`)**: for all `1 ≤ n`,
`1 ≤ t`, `1 ≤ k`, and `1 ≤ s ≤ t` with `s ≡ n [MOD t]`,
`vertexCliqueCoverNum (toeplitzGraph n ((Finset.Icc 1 k).image (· * t))) =
s * ⌈(⌈(n : ℚ) / (t : ℚ)⌉₊ : ℚ) / ((k + 1 : ℕ) : ℚ)⌉₊ +
(t - s) * ⌈(⌊(n : ℚ) / (t : ℚ)⌋₊ : ℚ) / ((k + 1 : ℕ) : ℚ)⌉₊`. -/
theorem vertexCliqueCoverNum_toeplitzGraph_mul_rat_of_one_le {n t k s : ℕ} (hn : 1 ≤ n)
    (ht : 1 ≤ t) (hk : 1 ≤ k) (hs1 : 1 ≤ s) (hst : s ≤ t) (hmod : s ≡ n [MOD t]) :
    vertexCliqueCoverNum (toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ)) =
      s * ⌈(⌈(n : ℚ) / (t : ℚ)⌉₊ : ℚ) / ((k + 1 : ℕ) : ℚ)⌉₊ +
        (t - s) * ⌈(⌊(n : ℚ) / (t : ℚ)⌋₊ : ℚ) / ((k + 1 : ℕ) : ℚ)⌉₊ := by
  rw [nat_ceil_rat_div ht, nat_floor_rat_div ht, nat_ceil_rat_div (Nat.succ_pos k),
    nat_ceil_rat_div (Nat.succ_pos k)]
  simp only [show ∀ a : ℕ, a + (k + 1) - 1 = a + k by omega]
  rcases le_or_gt t n with htn | hnt
  · exact vertexCliqueCoverNum_toeplitzGraph_mul_nat_of_le ht hk htn hs1 hst hmod
  · have hs_lt : s < t := lt_of_le_of_ne hst fun h_eq ↦ by
      have hmod_eq : s % t = n % t := hmod
      rw [h_eq, Nat.mod_self, Nat.mod_eq_of_lt hnt] at hmod_eq
      omega
    have hs_eq : s = n := by
      have hmod_eq : s % t = n % t := hmod
      rwa [Nat.mod_eq_of_lt hs_lt, Nat.mod_eq_of_lt hnt] at hmod_eq
    have hbot : toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ) = ⊥ := by
      refine toeplitzGraph_eq_bot_of_forall_ge fun x hx ↦ ?_
      rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
      exact hnt.le.trans (by simpa using Nat.mul_le_mul_right t (Finset.mem_Icc.mp hm).1)
    have hceil : (n + t - 1) / t = 1 := by
      have h : n + t - 1 = (n - 1) + 1 * t := by omega
      rw [h, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt (by omega), zero_add]
    rw [hbot, vertexCliqueCoverNum_bot, Nat.card_fin, hceil, Nat.div_eq_of_lt hnt, zero_add,
      Nat.div_eq_of_lt (Nat.lt_succ_self k), mul_zero, add_zero,
      show (1 + k) / (k + 1) = 1 by rw [add_comm, Nat.div_self (Nat.succ_pos k)], mul_one, hs_eq]

/-- **Vertex Clique Cover Number of `G_n⟨t, 2t, ..., kt⟩` (`(2 * k - 1) * t < n`)**: for `1 ≤ t`,
`1 ≤ k`, `(2 * k - 1) * t < n`, and the unique integer `1 ≤ s ≤ t` satisfying `s ≡ n [MOD t]`,
`vertexCliqueCoverNum (toeplitzGraph n ((Finset.Icc 1 k).image (· * t))) =
s * ⌈(⌈(n : ℚ) / (t : ℚ)⌉₊ : ℚ) / ((k + 1 : ℕ) : ℚ)⌉₊ +
(t - s) * ⌈(⌊(n : ℚ) / (t : ℚ)⌋₊ : ℚ) / ((k + 1 : ℕ) : ℚ)⌉₊`. -/
theorem vertexCliqueCoverNum_toeplitzGraph_mul_rat {n t k s : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k)
    (hn : (2 * k - 1) * t < n) (hs1 : 1 ≤ s) (hst : s ≤ t) (hmod : s ≡ n [MOD t]) :
    vertexCliqueCoverNum (toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ)) =
      s * ⌈(⌈(n : ℚ) / (t : ℚ)⌉₊ : ℚ) / ((k + 1 : ℕ) : ℚ)⌉₊ +
        (t - s) * ⌈(⌊(n : ℚ) / (t : ℚ)⌋₊ : ℚ) / ((k + 1 : ℕ) : ℚ)⌉₊ := by
  have h1 : 1 ≤ (2 * k - 1) * t := Nat.mul_pos (by omega) ht
  exact vertexCliqueCoverNum_toeplitzGraph_mul_rat_of_one_le (by omega) ht hk hs1 hst hmod

/-- `ℕ∞`-valued `cliqueCoverNumber` specialization of
`vertexCliqueCoverNum_toeplitzGraph_mul_rat` under `1 ≤ t`, `1 ≤ k`, `(2 * k - 1) * t < n`,
`1 ≤ s ≤ t`, and `s ≡ n [MOD t]`. -/
theorem cliqueCoverNumber_toeplitzGraph_mul_rat {n t k s : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k)
    (hn : (2 * k - 1) * t < n) (hs1 : 1 ≤ s) (hst : s ≤ t) (hmod : s ≡ n [MOD t]) :
    cliqueCoverNumber (toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ)) =
      ((s * ⌈(⌈(n : ℚ) / (t : ℚ)⌉₊ : ℚ) / ((k + 1 : ℕ) : ℚ)⌉₊ +
        (t - s) * ⌈(⌊(n : ℚ) / (t : ℚ)⌋₊ : ℚ) / ((k + 1 : ℕ) : ℚ)⌉₊ : ℕ) : ℕ∞) := by
  rw [← coe_vertexCliqueCoverNum_eq_cliqueCoverNumber,
    vertexCliqueCoverNum_toeplitzGraph_mul_rat ht hk hn hs1 hst hmod]

/-! ### 4. Intended-Domain Joint Non-Vacuity Witnesses -/

private lemma image_Icc_two_mul_two :
    ((Finset.Icc 1 2).image (· * 2) : Set ℕ) = ({2, 4} : Set ℕ) := by
  have h : (Finset.Icc 1 2).image (· * 2) = ({2, 4} : Finset ℕ) := by decide
  simpa using congrArg (↑· : Finset ℕ → Set ℕ) h

private lemma image_Icc_three_mul_two :
    ((Finset.Icc 1 3).image (· * 2) : Set ℕ) = ({2, 4, 6} : Set ℕ) := by
  have h : (Finset.Icc 1 3).image (· * 2) = ({2, 4, 6} : Finset ℕ) := by decide
  simpa using congrArg (↑· : Finset ℕ → Set ℕ) h

/-- On the benchmark Toeplitz graph $G_{11}\langle 2, 4 \rangle$ (`n = 11, t = 2, k = 2`,
satisfying `(2 * k - 1) * t = 6 < 11`), the edge clique cover number equals `7`. -/
theorem edgeCliqueCoverNum_toeplitzGraph_eleven_two_four :
    edgeCliqueCoverNum (toeplitzGraph 11 ({2, 4} : Set ℕ)) = 7 := by
  rw [← image_Icc_two_mul_two,
    edgeCliqueCoverNum_toeplitzGraph_mul_of_two_le (by omega) (by omega) (by omega)]
  omega

/-- On the benchmark Toeplitz graph $G_{11}\langle 2, 4 \rangle$ (`n = 11, t = 2, k = 2, s = 1`,
jointly satisfying `1 ≤ t`, `1 ≤ k`, `(2 * k - 1) * t = 6 < 11`, `1 ≤ s ≤ t`, and
`1 ≡ 11 [MOD 2]`), the vertex clique cover number equals `4`. -/
theorem vertexCliqueCoverNum_toeplitzGraph_eleven_two_four :
    vertexCliqueCoverNum (toeplitzGraph 11 ({2, 4} : Set ℕ)) = 4 := by
  have h := vertexCliqueCoverNum_toeplitzGraph_mul_rat (n := 11) (t := 2) (k := 2) (s := 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
  rw [image_Icc_two_mul_two, nat_ceil_rat_div (by omega), nat_floor_rat_div (by omega),
    nat_ceil_rat_div (by omega), nat_ceil_rat_div (by omega)] at h
  exact h

/-- On the Toeplitz graph $G_{11}\langle 2, 4, 6 \rangle$ (`n = 11, t = 2, k = 3`), the edge clique
cover number equals `5`. -/
theorem edgeCliqueCoverNum_toeplitzGraph_eleven_two_four_six :
    edgeCliqueCoverNum (toeplitzGraph 11 ({2, 4, 6} : Set ℕ)) = 5 := by
  rw [← image_Icc_three_mul_two,
    edgeCliqueCoverNum_toeplitzGraph_mul_of_two_le (by omega) (by omega) (by omega)]
  omega

/-- Joint non-vacuity witness for `edgeCliqueCoverNum_toeplitzGraph_mul_le_range` on
`G_{11}⟨2, 4, 6⟩` versus `H = G_{11}⟨2, 3, 6⟩` (`n = 11, t = 2, k = 3, s = ![2, 3, 6]`, with
`s 0 = 2` and `s 2 = 6`): `5 = θ_E(G_{11}⟨2, 4, 6⟩) ≤ θ_E(G_{11}⟨2, 3, 6⟩)`. -/
theorem edgeCliqueCoverNum_toeplitzGraph_eleven_two_four_six_le_two_three_six :
    5 ≤ edgeCliqueCoverNum (toeplitzGraph 11 ({2, 3, 6} : Set ℕ)) := by
  let s : Fin 3 → ℕ := ![2, 3, 6]
  have hrange : ({2, 3, 6} : Set ℕ) = Set.range s := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_succ,
      IsEmpty.exists_iff, or_false, s, Matrix.cons_val_zero, Matrix.cons_val_succ]
    tauto
  have hs_mono : StrictMono s := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [s]
  have hsn : ∀ i, s i < 11 := by
    intro i
    fin_cases i <;> decide
  have hle := edgeCliqueCoverNum_toeplitzGraph_mul_le_range (n := 11) (t := 2) (k := 3)
    (by omega) (by omega) hs_mono rfl rfl hsn
  rwa [image_Icc_three_mul_two, edgeCliqueCoverNum_toeplitzGraph_eleven_two_four_six, ← hrange]
    at hle

end Papers.arxiv_2112_14371
