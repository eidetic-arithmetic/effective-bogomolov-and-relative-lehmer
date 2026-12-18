import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Monomial Floor Division, Frobenius Contraction, and Harmonic Cluster Pigeonhole

Unconditional machine-checked theorems corresponding to Sections 2–3, 6.3, and 9.1 of the manuscript
(*Frobenius Rank, Effective Bogomolov, Obstruction-Index Lehmer, and Relative Elliptic Heights*):

- `hilbert_upper_sum_identity`: hockey-stick identity for Hilbert upper bounds (Lemma 3.1).
- `choose_sub_add_le_pow`: simplex monomial count bound `\binom{t+g-1}{g} ≤ t^g` (Section 2.3).
- `monomial_floor_division_degree`: floor-division degree identity for `H_I(cN) ≤ c^n H_I(N)`
  (Lemma 3.3(ii), eq. (13)).
- `ideal_power_floor_division_degree` and `ideal_power_scaled_bound`: ideal-power floor-division
  identity and scaling bound `(N/t + 1)^s ≤ 2^s (N + 1)^s / t^s` (Lemma 3.3(i), eq. (10) and (12)).
- `sparse_packet_ceil_bound`: packet truncation count bound `⌈e u t / B⌉ ≤ 2 e u t / B`
  (Proposition 2.4).
- `precisionStep_mono`, `precision_contraction_reach_one`, `precision_contraction_iterate`:
  iteration of `δ ↦ min(Q δ, 1 + δ)` reaching `≥ 1` and `≥ u` (Lemma 3.6).
- `frobenius_subpower_balance`: subpower exponent balance `(g / (g + 1)) * (1 + 1 / g) = 1`
  (Sections 2.3 and 3.4).
- `harmonic_cluster_pigeonhole` and `harmonic_sum_le_one_add_log`: ordered valuation cluster
  pigeonhole bound `b δ ≥ λ / (1 + log m)` (Lemmas 6.3(iii) and 9.2(ii)).
- `level_selection_two_sided`: two-sided level bound `H D ≤ Q^j D_j < Q H D` (Section 2.3, eq. (6)).
-/

namespace FrobeniusRankBogomolovLehmer

open Finset BigOperators

/-- **Lemma 3.1 (Standard Hilbert Function Bounds — hockey-stick summation step)**:
For every `N : ℕ` and `s ≥ 1`,
`∑ m ∈ Finset.range (N + 1), Nat.choose (m + s - 1) (s - 1) = Nat.choose (N + s) s`. -/
theorem hilbert_upper_sum_identity (N s : ℕ) (hs : 1 ≤ s) :
    ∑ m ∈ Finset.range (N + 1), Nat.choose (m + s - 1) (s - 1) = Nat.choose (N + s) s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
  clear hs
  simp only [Nat.add_sub_cancel]
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : N + 1 + (k + 1) = (N + (k + 1)) + 1 := by omega
    rw [h1, Nat.add_sub_cancel, Nat.choose_succ_succ]
    simp only [Nat.succ_eq_add_one]
    omega

/-- **Section 2.3 (Case 2 — Taylor monomial count bound)**:
For every `t ≥ 1` and `g ≥ 1`, `\binom{t + g - 1}{g} ≤ t ^ g`. -/
theorem choose_sub_add_le_pow (t g : ℕ) (ht : 1 ≤ t) (hg : 1 ≤ g) :
    Nat.choose (t + g - 1) g ≤ t ^ g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hg
  clear hg
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hmul : (k + 2) * Nat.choose (t + (k + 2) - 1) (k + 2) =
        (t + (k + 2) - 1) * Nat.choose (t + (k + 1) - 1) (k + 1) := by
      have h1 : t + (k + 2) - 1 = (t + (k + 1) - 1) + 1 := by omega
      rw [h1]
      have h := Nat.add_one_mul_choose_eq (t + (k + 1) - 1) (k + 1)
      linarith
    have hstep : t + (k + 2) - 1 ≤ (k + 2) * t := by
      have hmul1 : k + 1 ≤ (k + 1) * t := Nat.le_mul_of_pos_right (k + 1) ht
      have heq1 : t + (k + 2) - 1 = t + (k + 1) := by omega
      have heq2 : (k + 2) * t = t + (k + 1) * t := by ring
      omega
    have hbound : (k + 2) * Nat.choose (t + (k + 2) - 1) (k + 2) ≤ (k + 2) * t ^ (k + 2) := by
      calc
        (k + 2) * Nat.choose (t + (k + 2) - 1) (k + 2)
            = (t + (k + 2) - 1) * Nat.choose (t + (k + 1) - 1) (k + 1) := hmul
        _ ≤ ((k + 2) * t) * t ^ (k + 1) := Nat.mul_le_mul hstep ih
        _ = (k + 2) * t ^ (k + 2) := by ring
    exact Nat.le_of_mul_le_mul_left hbound (by omega)

/-- **Lemma 3.3(ii) (Monomial Floor Division for `H_I(cN) ≤ c^n H_I(N)`, eq. (13))**:
If `∑ i : Fin m, α i = c * N` with `c > 0`, then
`c * ∑ i, (α i / c) + ∑ i, (α i % c) = c * N` and `∑ i, (α i / c) ≤ N`. -/
theorem monomial_floor_division_degree {m c N : ℕ} (hc : 0 < c)
    (α : Fin m → ℕ) (hsum : ∑ i : Fin m, α i = c * N) :
    c * (∑ i : Fin m, α i / c) + ∑ i : Fin m, α i % c = c * N ∧
    ∑ i : Fin m, α i / c ≤ N := by
  have hdecomp : c * (∑ i : Fin m, α i / c) + ∑ i : Fin m, α i % c = c * N := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Nat.div_add_mod (α i) c
  refine ⟨hdecomp, ?_⟩
  have hle : c * (∑ i : Fin m, α i / c) ≤ c * N := by omega
  exact Nat.le_of_mul_le_mul_left hle hc

/-- **Lemma 3.3(i) (Ideal Power Monomial Floor Division, eq. (12))**:
If `∑ i : Fin m, γ i = N` with `t > 0`, then
`t * ∑ i, (γ i / t) + ∑ i, (γ i % t) = N` and `∑ i, (γ i / t) ≤ N / t`. -/
theorem ideal_power_floor_division_degree {m t N : ℕ} (ht : 0 < t)
    (γ : Fin m → ℕ) (hsum : ∑ i : Fin m, γ i = N) :
    t * (∑ i : Fin m, γ i / t) + ∑ i : Fin m, γ i % t = N ∧
    ∑ i : Fin m, γ i / t ≤ N / t := by
  have hdecomp : t * (∑ i : Fin m, γ i / t) + ∑ i : Fin m, γ i % t = N := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Nat.div_add_mod (γ i) t
  refine ⟨hdecomp, ?_⟩
  have hle : t * (∑ i : Fin m, γ i / t) ≤ N := by omega
  exact (Nat.le_div_iff_mul_le ht).2 (by simpa [Nat.mul_comm] using hle)

/-- **Lemma 3.3(i) (Ideal Power Corank Scaling Bound, eq. (10))**:
For integers `1 ≤ t ≤ N` and any `s : ℕ`,
`(N / t + 1) ^ s ≤ 2 ^ s * (N + 1) ^ s / t ^ s`. -/
theorem ideal_power_scaled_bound {N t s : ℕ} (ht : 1 ≤ t) (htN : t ≤ N) :
    ((N : ℝ) / (t : ℝ) + 1) ^ s ≤ (2 : ℝ) ^ s * ((N : ℝ) + 1) ^ s / (t : ℝ) ^ s := by
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have htN' : (t : ℝ) ≤ (N : ℝ) := by exact_mod_cast htN
  have hbase : (N : ℝ) / (t : ℝ) + 1 ≤ 2 * ((N : ℝ) + 1) / (t : ℝ) := by
    rw [div_add_one htpos.ne']
    apply div_le_div_of_nonneg_right _ htpos.le
    linarith
  have hnonneg : (0 : ℝ) ≤ (N : ℝ) / (t : ℝ) + 1 := by positivity
  calc
    ((N : ℝ) / (t : ℝ) + 1) ^ s
        ≤ (2 * ((N : ℝ) + 1) / (t : ℝ)) ^ s := pow_le_pow_left₀ hnonneg hbase s
    _ = (2 : ℝ) ^ s * ((N : ℝ) + 1) ^ s / (t : ℝ) ^ s := by
      rw [div_pow, mul_pow]

/-- **Proposition 2.4 (Sparse Packet Truncation Count Bound)**:
For integers `1 ≤ B < e` and `u, t ≥ 1`, `⌈e u t / B⌉₊ ≤ 2 e u t / B`. -/
theorem sparse_packet_ceil_bound {e B u t : ℕ}
    (hB : 1 ≤ B) (hBe : B < e) (hu : 1 ≤ u) (ht : 1 ≤ t) :
    (⌈((e : ℝ) * (u : ℝ) * (t : ℝ)) / (B : ℝ)⌉₊ : ℝ) ≤
      2 * (((e : ℝ) * (u : ℝ) * (t : ℝ)) / (B : ℝ)) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hBe' : (B : ℝ) ≤ (e : ℝ) := by exact_mod_cast hBe.le
  have hu' : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have ht' : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hx : (1 : ℝ) ≤ ((e : ℝ) * (u : ℝ) * (t : ℝ)) / (B : ℝ) := by
    rw [one_le_div hBpos]
    have hut : (1 : ℝ) ≤ (u : ℝ) * (t : ℝ) := by nlinarith
    have he0 : (0 : ℝ) ≤ (e : ℝ) := by positivity
    calc
      (B : ℝ) ≤ (e : ℝ) := hBe'
      _ = (e : ℝ) * 1 := (mul_one _).symm
      _ ≤ (e : ℝ) * ((u : ℝ) * (t : ℝ)) := mul_le_mul_of_nonneg_left hut he0
      _ = (e : ℝ) * (u : ℝ) * (t : ℝ) := by ring
  have hceil : (⌈((e : ℝ) * (u : ℝ) * (t : ℝ)) / (B : ℝ)⌉₊ : ℝ) <
      ((e : ℝ) * (u : ℝ) * (t : ℝ)) / (B : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  linarith

/-- One step of the Frobenius precision contraction map `δ ↦ min (Q * δ) (1 + δ)` from
Lemma 3.6 (Comparison for Small Multiplicity Without Smoothness). -/
def precisionStep (Q δ : ℝ) : ℝ := min (Q * δ) (1 + δ)

/-- Monotonicity of `precisionStep Q` for `Q ≥ 0` (Lemma 3.6). -/
theorem precisionStep_mono {Q : ℝ} (hQ : 0 ≤ Q) : Monotone (precisionStep Q) := by
  intro a b hab
  exact min_le_min (mul_le_mul_of_nonneg_left hab hQ) (by linarith)

/-- **Lemma 3.6 (Phase 1 — reaching precision `1`)**:
If `Q > 1`, `δ₀ ≥ 0`, and `Q ^ k * δ₀ ≥ 1`, then `(precisionStep Q)^[k] δ₀ ≥ 1`. -/
theorem precision_contraction_reach_one {Q δ₀ : ℝ} {k : ℕ}
    (hQ : 1 < Q) (hδ₀ : 0 ≤ δ₀) (hk : 1 ≤ Q ^ k * δ₀) :
    1 ≤ (precisionStep Q)^[k] δ₀ := by
  have hmain : ∀ n : ℕ, min 1 (Q ^ n * δ₀) ≤ (precisionStep Q)^[n] δ₀ := by
    intro n
    induction n with
    | zero =>
      simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hmono := precisionStep_mono (show 0 ≤ Q by linarith) ih
      refine le_trans ?_ hmono
      unfold precisionStep
      by_cases h1 : 1 ≤ Q ^ n * δ₀
      · rw [min_eq_left h1]
        have hmin : (1 : ℝ) ≤ min (Q * 1) (1 + 1) := le_min (by linarith) (by linarith)
        exact le_trans (min_le_left _ _) hmin
      · push Not at h1
        rw [min_eq_right h1.le]
        have hpow : Q * (Q ^ n * δ₀) = Q ^ (n + 1) * δ₀ := by ring
        rw [hpow]
        refine le_min (min_le_right _ _) ?_
        have hnonneg : 0 ≤ Q ^ n * δ₀ := mul_nonneg (pow_nonneg (by linarith) n) hδ₀
        exact le_trans (min_le_left _ _) (by linarith)
  have h := hmain k
  rwa [min_eq_left hk] at h

/-- **Lemma 3.6 (Full precision contraction iterate)**:
For any Frobenius multiplier `Q ≥ 2` (in the manuscript, `Q` is a positive power of `#k_v ≥ 2`),
`E ≥ 1`, `δ₀ ≥ 1 / E`, and `u ≥ 1`, iterating `δ ↦ min(Q δ, 1 + δ)` reaches precision `≥ 1`
in `k = ⌈log E / log Q⌉₊` steps and precision `≥ u` after `u - 1` further steps. -/
theorem precision_contraction_iterate {Q E δ₀ : ℝ} {u : ℕ}
    (hQ : 2 ≤ Q) (hE : 1 ≤ E) (hδ₀ : 1 / E ≤ δ₀) (hu : 1 ≤ u) :
    let k := ⌈Real.log E / Real.log Q⌉₊
    1 ≤ (precisionStep Q)^[k] δ₀ ∧
    (u : ℝ) ≤ (precisionStep Q)^[k + (u - 1)] δ₀ := by
  intro k
  have hQ1 : 1 < Q := by linarith
  have hlogQ : 0 < Real.log Q := Real.log_pos hQ1
  have hEpos : 0 < E := by linarith
  have hQpos : 0 < Q := by linarith
  have hk_real : Real.log E / Real.log Q ≤ (k : ℝ) := Nat.le_ceil _
  have hlogE : Real.log E ≤ (k : ℝ) * Real.log Q := (div_le_iff₀ hlogQ).1 hk_real
  have hEQk : E ≤ Q ^ k := by
    have hexp : Real.exp (Real.log E) ≤ Real.exp ((k : ℝ) * Real.log Q) :=
      Real.exp_le_exp.2 hlogE
    rw [Real.exp_log hEpos] at hexp
    have hpow : Real.exp ((k : ℝ) * Real.log Q) = Q ^ k := by
      rw [mul_comm, ← Real.rpow_def_of_pos hQpos, Real.rpow_natCast]
    rwa [hpow] at hexp
  have hδ₀_nonneg : 0 ≤ δ₀ := le_trans (by positivity) hδ₀
  have hQkδ : 1 ≤ Q ^ k * δ₀ := by
    calc
      (1 : ℝ) = E * (1 / E) := by field_simp
      _ ≤ Q ^ k * δ₀ := mul_le_mul hEQk hδ₀ (by positivity) (pow_nonneg hQpos.le k)
  have hreach1 : 1 ≤ (precisionStep Q)^[k] δ₀ :=
    precision_contraction_reach_one hQ1 hδ₀_nonneg hQkδ
  refine ⟨hreach1, ?_⟩
  have hstep_ge : ∀ (m : ℕ) (x : ℝ), 1 ≤ x → x + (m : ℝ) ≤ (precisionStep Q)^[m] x := by
    intro m
    induction m with
    | zero =>
      intro x _
      simp
    | succ m ih =>
      intro x hx
      rw [Function.iterate_succ_apply']
      have h1 : x + (m : ℝ) ≤ (precisionStep Q)^[m] x := ih x hx
      have hmono := precisionStep_mono (show 0 ≤ Q by linarith) h1
      refine le_trans ?_ hmono
      unfold precisionStep
      have hxm : 1 ≤ x + (m : ℝ) := by
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      rw [Nat.cast_succ]
      refine le_min ?_ (by linarith)
      nlinarith
  rw [Nat.add_comm, Function.iterate_add_apply]
  have h := hstep_ge (u - 1) ((precisionStep Q)^[k] δ₀) hreach1
  have hu_cast : (1 : ℝ) + ((u - 1 : ℕ) : ℝ) = (u : ℝ) := by
    rw [Nat.cast_sub hu]
    ring
  linarith

/-- **Sections 2.3 and 3.4 (Subpower Exponent Balance)**:
For every dimension `g ≥ 1`, `(g / (g + 1)) * (1 + 1 / g) = 1`. -/
theorem frobenius_subpower_balance (g : ℕ) (hg : 1 ≤ g) :
    ((g : ℝ) / ((g : ℝ) + 1)) * (1 + 1 / (g : ℝ)) = 1 := by
  have hgpos : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
  have hg1 : (g : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- **Lemmas 6.3(iii) and 9.2(ii) (Harmonic Cluster Pigeonhole)**:
Let `v : Fin m → ℝ` (`m > 0`) be antitone with `∑ i, v i ≥ lam`.
Then there exists an index `i : Fin m` such that
`((i.1 : ℝ) + 1) * v i ≥ lam / ∑ j : Fin m, ((j.1 : ℝ) + 1)⁻¹`,
and at least `i.1 + 1` indices `j : Fin m` satisfy `v j ≥ v i`. -/
theorem harmonic_cluster_pigeonhole {m : ℕ} (hm : 0 < m)
    (v : Fin m → ℝ) (hanti : Antitone v) {lam : ℝ} (hsum : lam ≤ ∑ i : Fin m, v i) :
    ∃ i : Fin m,
      lam / (∑ j : Fin m, ((j.1 : ℝ) + 1)⁻¹) ≤ ((i.1 : ℝ) + 1) * v i ∧
      i.1 + 1 ≤ (Finset.univ.filter (fun j : Fin m => v i ≤ v j)).card := by
  set H : ℝ := ∑ j : Fin m, ((j.1 : ℝ) + 1)⁻¹
  have hHpos : 0 < H := by
    have hmem : (⟨0, hm⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin m)), (0 : ℝ) ≤ ((j.1 : ℝ) + 1)⁻¹ :=
      fun j _ => by positivity
    have hterm : (0 : ℝ) < (((⟨0, hm⟩ : Fin m).1 : ℝ) + 1)⁻¹ := by norm_num
    exact lt_of_lt_of_le hterm (Finset.single_le_sum hnonneg hmem)
  have hex : ∃ i : Fin m, lam / H ≤ ((i.1 : ℝ) + 1) * v i := by
    by_contra hcontra
    push Not at hcontra
    have hlt : ∀ i : Fin m, v i < (lam / H) * ((i.1 : ℝ) + 1)⁻¹ := by
      intro i
      have hi_pos : (0 : ℝ) < (i.1 : ℝ) + 1 := by positivity
      have h1 : v i < (lam / H) / ((i.1 : ℝ) + 1) := by
        rw [lt_div_iff₀ hi_pos, mul_comm]
        exact hcontra i
      simpa [div_eq_mul_inv] using h1
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have hsum_lt : ∑ i : Fin m, v i < ∑ i : Fin m, (lam / H) * ((i.1 : ℝ) + 1)⁻¹ :=
      Finset.sum_lt_sum_of_nonempty hne (fun i _ => hlt i)
    rw [← Finset.mul_sum] at hsum_lt
    have hcancel : (lam / H) * H = lam := div_mul_cancel₀ lam hHpos.ne'
    linarith
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, ?_⟩
  have hsub : Finset.univ.filter (fun j : Fin m => j ≤ i) ⊆
      Finset.univ.filter (fun j : Fin m => v i ≤ v j) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hanti hj
  have hcard_le : (Finset.univ.filter (fun j : Fin m => j ≤ i)).card = i.1 + 1 := by
    have hbij : Finset.univ.filter (fun j : Fin m => j ≤ i) =
        (Finset.range (i.1 + 1)).attach.image
          (fun x => (⟨x.1, Nat.lt_of_lt_of_le (Finset.mem_range.1 x.2) (Nat.succ_le_of_lt i.2)⟩ : Fin m)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
        true_and, Subtype.exists, Finset.mem_range]
      constructor
      · intro hj
        exact ⟨j.1, Nat.lt_succ_of_le hj, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact Nat.lt_succ_iff.1 ha
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      ext
      simpa [Fin.ext_iff] using hab
  exact le_trans (le_of_eq hcard_le.symm) (Finset.card_le_card hsub)

/-- **Lemmas 6.3(iii) and 9.2(ii) (Harmonic Sum Logarithmic Upper Bound)**:
For every `m ≥ 1`, `∑ j : Fin m, ((j.1 : ℝ) + 1)⁻¹ ≤ 1 + Real.log m`. -/
theorem harmonic_sum_le_one_add_log {m : ℕ} (hm : 1 ≤ m) :
    ∑ j : Fin m, ((j.1 : ℝ) + 1)⁻¹ ≤ 1 + Real.log (m : ℝ) := by
  have hrange : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range n, ((k : ℝ) + 1)⁻¹ ≤ 1 + Real.log (n : ℝ) := by
    intro n hn
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
    clear hn
    induction r with
    | zero =>
      simp
    | succ r ih =>
      rw [Finset.sum_range_succ]
      have hpos1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
      have hpos2 : (0 : ℝ) < (r : ℝ) + 2 := by positivity
      have hstep : (((r + 1 : ℕ) : ℝ) + 1)⁻¹ ≤ Real.log (((r + 2 : ℕ) : ℝ)) - Real.log (((r + 1 : ℕ) : ℝ)) := by
        have hcast1 : (((r + 1 : ℕ) : ℝ)) = (r : ℝ) + 1 := by push_cast; ring
        have hcast2 : (((r + 2 : ℕ) : ℝ)) = (r : ℝ) + 2 := by push_cast; ring
        rw [hcast1, hcast2, ← Real.log_div hpos2.ne' hpos1.ne']
        have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hpos2 hpos1)
        have hident : 1 - (((r : ℝ) + 2) / ((r : ℝ) + 1))⁻¹ = ((r : ℝ) + 1 + 1)⁻¹ := by
          have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
          have hr2 : (r : ℝ) + 2 ≠ 0 := by positivity
          field_simp
          ring
        linarith
      have hcast_eq : (r + 1 + 1 : ℕ) = r + 2 := by omega
      rw [hcast_eq]
      linarith
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => ((k : ℝ) + 1)⁻¹) m]
  exact hrange m hm

/-- **Section 2.3 (Level Selection Two-Sided Estimate, eq. (6))**:
Let `D : ℕ → ℕ` be antitone with `D n ≥ 1` for all `n`, let `Q : ℝ` satisfy `1 < Q`, and let
`H : ℝ` satisfy `1 < H`. Then there exists a least index `j : ℕ` with
`H * (D 0 : ℝ) ≤ Q ^ j * (D j : ℝ)`, and this `j` satisfies `1 ≤ j` and
`H * (D 0 : ℝ) ≤ Q ^ j * (D j : ℝ) ∧ Q ^ j * (D j : ℝ) < Q * H * (D 0 : ℝ)`. -/
theorem level_selection_two_sided (D : ℕ → ℕ) (hanti : Antitone D) (hpos : ∀ n, 1 ≤ D n)
    {Q H : ℝ} (hQ : 1 < Q) (hH : 1 < H) :
    ∃ j : ℕ, 1 ≤ j ∧
      H * (D 0 : ℝ) ≤ Q ^ j * (D j : ℝ) ∧
      Q ^ j * (D j : ℝ) < Q * H * (D 0 : ℝ) := by
  classical
  have hbernoulli : ∀ n : ℕ, 1 + (n : ℝ) * (Q - 1) ≤ Q ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      have hQ1 : 0 < Q - 1 := by linarith
      have hsq : 0 ≤ (n : ℝ) * (Q - 1) ^ 2 := by positivity
      calc
        1 + ((n : ℝ) + 1) * (Q - 1) ≤ (1 + (n : ℝ) * (Q - 1)) * Q := by linarith
        _ ≤ Q ^ n * Q := mul_le_mul_of_nonneg_right ih (by linarith)
  have hex : ∃ n : ℕ, H * (D 0 : ℝ) ≤ Q ^ n * (D n : ℝ) := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((H * (D 0 : ℝ) - 1) / (Q - 1))
    refine ⟨n, ?_⟩
    have hQ1 : 0 < Q - 1 := by linarith
    have hlin : H * (D 0 : ℝ) < 1 + (n : ℝ) * (Q - 1) := by
      have hmul := (div_lt_iff₀ hQ1).1 hn
      linarith
    have hQn : H * (D 0 : ℝ) ≤ Q ^ n := le_trans hlin.le (hbernoulli n)
    have hDn : (1 : ℝ) ≤ (D n : ℝ) := by exact_mod_cast hpos n
    have hQn_nonneg : 0 ≤ Q ^ n := pow_nonneg (by linarith) n
    nlinarith
  let j := Nat.find hex
  have hj : H * (D 0 : ℝ) ≤ Q ^ j * (D j : ℝ) := Nat.find_spec hex
  have hD0_pos : (0 : ℝ) < (D 0 : ℝ) := by exact_mod_cast (show 0 < D 0 by have := hpos 0; omega)
  have hj_pos : 1 ≤ j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    rw [hj0, pow_zero, one_mul] at hj
    nlinarith
  have hprev : Q ^ (j - 1) * (D (j - 1) : ℝ) < H * (D 0 : ℝ) := by
    have hlt : j - 1 < j := by omega
    have hnot := Nat.find_min hex hlt
    exact lt_of_not_ge hnot
  have hDstep : (D j : ℝ) ≤ (D (j - 1) : ℝ) := by
    exact_mod_cast hanti (Nat.sub_le j 1)
  have hQpow : Q ^ j = Q * Q ^ (j - 1) := by
    conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
  have hupper : Q ^ j * (D j : ℝ) < Q * H * (D 0 : ℝ) := by
    rw [hQpow]
    have hQpos : 0 < Q := by linarith
    have hQp_nonneg : 0 ≤ Q ^ (j - 1) := pow_nonneg hQpos.le (j - 1)
    have h1 : Q ^ (j - 1) * (D j : ℝ) ≤ Q ^ (j - 1) * (D (j - 1) : ℝ) :=
      mul_le_mul_of_nonneg_left hDstep hQp_nonneg
    have h2 : Q ^ (j - 1) * (D j : ℝ) < H * (D 0 : ℝ) := lt_of_le_of_lt h1 hprev
    have h3 : Q * (Q ^ (j - 1) * (D j : ℝ)) < Q * (H * (D 0 : ℝ)) :=
      mul_lt_mul_of_pos_left h2 hQpos
    linarith
  exact ⟨j, hj_pos, hj, hupper⟩

end FrobeniusRankBogomolovLehmer
