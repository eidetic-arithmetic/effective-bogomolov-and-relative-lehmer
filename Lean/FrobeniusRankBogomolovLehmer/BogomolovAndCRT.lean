import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# Frobenius–Verschiebung Rank Ratios, Relative Division Descent, and CRT Prime Selection

Unconditional machine-checked theorems corresponding to Sections 4–5 and 7.4 of the manuscript
(*Frobenius Rank, Effective Bogomolov, Obstruction-Index Lehmer, and Relative Elliptic Heights*):

- `bogomolov_frobenius_rank_ratio`: `p^{2(r-b)} / p^{r-b} = p^{r-b} ≥ p` for `r > b` (Theorem B(i)).
- `split_product_rank_ratio`: `p^{s - 2 g_H - r_H} / p^{-g_H} = p^{s - (g_H + r_H)}`
  (Lemma 4.9 / Section 4.4).
- `split_product_nef_coeffs`: nonnegativity of the nefness coefficients `4pn - p(u+v) - h ≥ 0`
  and `2n - v - h ≥ 0` (Lemma 4.9).
- `relative_division_degree_descent`: `m^{-2b + 2(r-j)} m^{2(b-r)} = m^{-2j}` (Theorem B(ii)).
- `split_product_height_bound`: `2 n' p^2 h_A + n' p h_T ≤ 3` when `h_A, h_T ≤ 1 / (p^2 n')`
  (Lemma 4.10).
- `crt_prime_pigeonhole`: geometric-mean pigeonhole `∏ a_i ≤ X ⇒ ∃ i, a_i ≤ X^{1/k}`
  (Lemma 5.2 and Theorem D(iii)).
- `crt_degree_drop_selection`: `∏ b_i ≤ δ^{g+1} ⇒ ∃ i, δ / b_i ≥ δ^{1 - (g+1)/k}` (Lemma 5.2).
- `crt_field_index_telescope`: multiplicative field-degree telescoping bound `∏ r_j ≤ D`
  (Lemma 5.2).
- `lehmer_product_rearrangement`: algebraic derivation of the simultaneous height-product bound
  from the sum bound via division points (Theorem C(ii), Section 5.3).
- `infinitely_many_primes_p_part`: selecting a supersingular prime with `p_i^{2g e_i} ≤ D^{ε/2}`
  from `k > 4g / ε` distinct primes (Theorem D(iii), Section 7.4).
-/

namespace FrobeniusRankBogomolovLehmer

open Finset BigOperators

/-- **Theorem B(i) (Section 4.2, eq. (30)–(31) — Frobenius–Verschiebung rank ratio)**:
For `p ≥ 1` and `b < r`, `p ^ (2 * (r - b)) / p ^ (r - b) = p ^ (r - b)` and `p ≤ p ^ (r - b)`. -/
theorem bogomolov_frobenius_rank_ratio {p : ℝ} (hp : 1 ≤ p) {r b : ℕ} (hbr : b < r) :
    p ^ (2 * (r - b)) / p ^ (r - b) = p ^ (r - b) ∧ p ≤ p ^ (r - b) := by
  have hp0 : p ≠ 0 := by linarith
  have h1 : p ^ (2 * (r - b)) / p ^ (r - b) = p ^ (r - b) := by
    have hpow : p ^ (2 * (r - b)) = p ^ (r - b) * p ^ (r - b) := by
      rw [← pow_add, two_mul]
    rw [hpow, mul_div_cancel_right₀ _ (pow_ne_zero (r - b) hp0)]
  have h2 : p ≤ p ^ (r - b) := by
    have hge1 : 1 ≤ r - b := by omega
    calc
      p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (r - b) := pow_le_pow_right₀ hp hge1
  exact ⟨h1, h2⟩

/-- **Lemma 4.9 / Section 4.4 (Split-product Frobenius–Verschiebung rank ratio)**:
For `p > 0` and `gH + rH ≤ s`,
`p ^ (s - 2 gH - rH : ℤ) / p ^ (-gH : ℤ) = p ^ (s - (gH + rH))`. -/
theorem split_product_rank_ratio {p : ℝ} (hp : 0 < p) {s gH rH : ℕ} (h : gH + rH ≤ s) :
    p ^ ((s : ℤ) - 2 * (gH : ℤ) - (rH : ℤ)) / p ^ (-(gH : ℤ)) =
      p ^ (s - (gH + rH)) := by
  rw [← zpow_sub₀ hp.ne', ← zpow_natCast]
  congr 1
  omega

/-- **Lemma 4.9 (Split-product nefness coefficients)**:
For integers `p ≥ 1`, `0 ≤ n`, `u ≤ n`, `v ≤ n`, and `h ≤ n`, both nefness coefficients
`4 * p * n - p * (u + v) - h` and `2 * n - v - h` are nonnegative. -/
theorem split_product_nef_coeffs {p n u v h : ℤ}
    (hp : 1 ≤ p) (hn : 0 ≤ n) (hu : u ≤ n) (hv : v ≤ n) (hh : h ≤ n) :
    0 ≤ 4 * p * n - p * (u + v) - h ∧ 0 ≤ 2 * n - v - h := by
  constructor
  · have h1 : p * (u + v) ≤ p * (2 * n) := by nlinarith
    have h2 : h ≤ p * n := by nlinarith
    have h3 : 0 ≤ p * n := by nlinarith
    linarith
  · linarith

/-- **Theorem B(ii) (Section 4.3 — relative division-cover degree descent)**:
For `m > 0` and `j ≤ r ≤ b`,
`m ^ (-2 b + 2 (r - j) : ℤ) * m ^ (2 (b - r) : ℤ) = m ^ (-2 j : ℤ)`. -/
theorem relative_division_degree_descent {m : ℝ} (hm : 0 < m) {b r j : ℕ}
    (_hrb : r ≤ b) (_hjr : j ≤ r) :
    m ^ (-(2 * (b : ℤ)) + 2 * ((r : ℤ) - (j : ℤ))) * m ^ (2 * ((b : ℤ) - (r : ℤ))) =
      m ^ (-(2 * (j : ℤ))) := by
  rw [← zpow_add₀ hm.ne']
  congr 1
  ring

/-- **Lemma 4.10 (Section 4.4, Step 2 — split-product `J(n')`-height bound)**:
If `n' > 0`, `p ≥ 1`, `0 ≤ hA, hT ≤ 1 / (p^2 * n')`, then `2 n' p^2 hA + n' p hT ≤ 3`. -/
theorem split_product_height_bound {n' p hA hT : ℝ}
    (hn' : 0 < n') (hp : 1 ≤ p) (_hhA0 : 0 ≤ hA) (_hhT0 : 0 ≤ hT)
    (hhA : hA ≤ 1 / (p ^ 2 * n')) (hhT : hT ≤ 1 / (p ^ 2 * n')) :
    2 * n' * p ^ 2 * hA + n' * p * hT ≤ 3 := by
  have hppos : 0 < p := by linarith
  have h1 : 2 * n' * p ^ 2 * hA ≤ 2 := by
    have hmul : 2 * n' * p ^ 2 * hA ≤ 2 * n' * p ^ 2 * (1 / (p ^ 2 * n')) :=
      mul_le_mul_of_nonneg_left hhA (by positivity)
    have heq : 2 * n' * p ^ 2 * (1 / (p ^ 2 * n')) = 2 := by field_simp
    linarith
  have h2 : n' * p * hT ≤ 1 := by
    have hmul : n' * p * hT ≤ n' * p * (1 / (p ^ 2 * n')) :=
      mul_le_mul_of_nonneg_left hhT (by positivity)
    have hle1 : n' * p * (1 / (p ^ 2 * n')) ≤ 1 := by
      have heq : n' * p * (1 / (p ^ 2 * n')) = 1 / p := by field_simp
      rw [heq]
      exact (div_le_one hppos).2 hp
    linarith
  linarith

/-- **Lemma 5.2 and Theorem D(iii) (CRT Prime Pigeonhole)**:
For `k > 0`, positive reals `a : Fin k → ℝ`, and `X > 0` with `∏ i, a i ≤ X`,
there exists `i : Fin k` such that `a i ≤ X ^ (1 / k)`. -/
theorem crt_prime_pigeonhole {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ)
    (_ha : ∀ i, 0 < a i) {X : ℝ} (hX : 0 < X) (hprod : ∏ i : Fin k, a i ≤ X) :
    ∃ i : Fin k, a i ≤ X ^ ((1 : ℝ) / (k : ℝ)) := by
  by_contra hcontra
  push Not at hcontra
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hlt : ∏ _i : Fin k, X ^ ((1 : ℝ) / (k : ℝ)) < ∏ i : Fin k, a i := by
    have hpos : ∀ i : Fin k, 0 < X ^ ((1 : ℝ) / (k : ℝ)) := fun _ => Real.rpow_pos_of_pos hX _
    have hstrict : ∀ s : Finset (Fin k), s.Nonempty →
        (∏ _i ∈ s, X ^ ((1 : ℝ) / (k : ℝ))) < ∏ i ∈ s, a i := by
      intro s hs
      induction s using Finset.cons_induction with
      | empty => exact absurd hs Finset.not_nonempty_empty
      | cons j s hj ih =>
        rw [Finset.prod_cons, Finset.prod_cons]
        by_cases hs' : s.Nonempty
        · exact mul_lt_mul'' (hcontra j) (ih hs') (hpos j).le
            (Finset.prod_nonneg fun i _ => (hpos i).le)
        · rw [Finset.not_nonempty_iff_eq_empty.1 hs']
          simpa using hcontra j
    exact hstrict Finset.univ hne
  have hlhs : ∏ _i : Fin k, X ^ ((1 : ℝ) / (k : ℝ)) = X := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le]
    have hkpos : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [div_mul_cancel₀ _ hkpos, Real.rpow_one]
  linarith

/-- **Lemma 5.2 (eq. (41) — CRT Degree-Drop Selection)**:
If `b : Fin k → ℝ` (`k > 0`) has `b i > 0`, `δ ≥ 1`, and `∏ i, b i ≤ δ ^ (g + 1)`,
then there exists `i : Fin k` with `δ / b i ≥ δ ^ (1 - (g + 1) / k)`. -/
theorem crt_degree_drop_selection {k g : ℕ} (hk : 0 < k) (b : Fin k → ℝ)
    (hb : ∀ i, 0 < b i) {δ : ℝ} (hδ : 1 ≤ δ) (hprod : ∏ i : Fin k, b i ≤ δ ^ (g + 1)) :
    ∃ i : Fin k, δ ^ (1 - ((g : ℝ) + 1) / (k : ℝ)) ≤ δ / b i := by
  have hδpos : 0 < δ := by linarith
  have hXpos : 0 < δ ^ (g + 1) := pow_pos hδpos (g + 1)
  obtain ⟨i, hi⟩ := crt_prime_pigeonhole hk b hb hXpos hprod
  refine ⟨i, ?_⟩
  have hpow : (δ ^ (g + 1)) ^ ((1 : ℝ) / (k : ℝ)) = δ ^ (((g : ℝ) + 1) / (k : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδpos.le]
    congr 1
    push_cast
    ring
  rw [hpow] at hi
  have hdiv : δ / δ ^ (((g : ℝ) + 1) / (k : ℝ)) ≤ δ / b i :=
    div_le_div_of_nonneg_left hδpos.le (hb i) hi
  have hsub : δ / δ ^ (((g : ℝ) + 1) / (k : ℝ)) = δ ^ (1 - ((g : ℝ) + 1) / (k : ℝ)) := by
    rw [Real.rpow_sub hδpos, Real.rpow_one]
  linarith

/-- **Lemma 5.2 (Multiplicative Field-Degree Telescoping)**:
If `d : Fin (k + 1) → ℕ` satisfies `d 0 = 1`, `d (j + 1) ≥ d j * r j` for all `j : Fin k`,
and `d k ≤ D`, then `∏ j : Fin k, r j ≤ D`. -/
theorem crt_field_index_telescope {k D : ℕ} (d : Fin (k + 1) → ℕ) (r : Fin k → ℕ)
    (hd0 : d 0 = 1)
    (hstep : ∀ j : Fin k, d j.castSucc * r j ≤ d j.succ)
    (hlast : d (Fin.last k) ≤ D) :
    ∏ j : Fin k, r j ≤ D := by
  have hmain : ∀ n : ℕ, (hn : n ≤ k) →
      (∏ j : Fin n, r ⟨j.1, Nat.lt_of_lt_of_le j.2 hn⟩) ≤ d ⟨n, Nat.lt_succ_of_le hn⟩ := by
    intro n
    induction n with
    | zero =>
      intro _
      simp [hd0]
    | succ n ih =>
      intro hn
      rw [Fin.prod_univ_castSucc]
      have hn' : n ≤ k := Nat.le_of_succ_le hn
      have h1 := ih hn'
      have h2 := hstep ⟨n, hn⟩
      exact le_trans (Nat.mul_le_mul_right _ h1) h2
  exact le_trans (hmain k le_rfl) hlast

/-- **Theorem C(ii) (Section 5.3 — Simultaneous Height-Product Rearrangement)**:
From the sum bound `g * h ≥ c * (D')^{-(1 + η)/g}` and the division-point degree bound
`D' ≤ 4^g * D * h^{-g} * prodH`, deduce
`prodH ≥ (c / g)^{g / (1 + η)} * 4^{-g} * D⁻¹ * h^{g η / (1 + η)}`. -/
theorem lehmer_product_rearrangement {g : ℕ} (hg : 1 ≤ g)
    {h D D' prodH c η : ℝ}
    (hh : 0 < h) (hD : 0 < D) (hD' : 0 < D') (_hprodH : 0 < prodH)
    (hc : 0 < c) (hη : 0 < η)
    (hsum : c * D' ^ (-((1 + η) / (g : ℝ))) ≤ (g : ℝ) * h)
    (hdeg : D' ≤ (4 : ℝ) ^ g * D * h ^ (-(g : ℤ)) * prodH) :
    (c / (g : ℝ)) ^ ((g : ℝ) / (1 + η)) * (4 : ℝ) ^ (-(g : ℤ)) * D⁻¹ *
        h ^ ((g : ℝ) * η / (1 + η)) ≤ prodH := by
  have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have h1η : (0 : ℝ) < 1 + η := by linarith
  have hexp_pos : (0 : ℝ) < (g : ℝ) / (1 + η) := div_pos hgpos h1η
  have hD'_pow : c / ((g : ℝ) * h) ≤ D' ^ ((1 + η) / (g : ℝ)) := by
    have hgh : 0 < (g : ℝ) * h := mul_pos hgpos hh
    have hD'p : 0 < D' ^ ((1 + η) / (g : ℝ)) := Real.rpow_pos_of_pos hD' _
    rw [div_le_iff₀ hgh]
    rw [Real.rpow_neg hD'.le] at hsum
    have hmul := mul_le_mul_of_nonneg_right hsum hD'p.le
    rw [mul_assoc, inv_mul_cancel₀ hD'p.ne', mul_one] at hmul
    linarith
  have hD'_lb : (c / ((g : ℝ) * h)) ^ ((g : ℝ) / (1 + η)) ≤ D' := by
    have h := Real.rpow_le_rpow (by positivity) hD'_pow hexp_pos.le
    rw [← Real.rpow_mul hD'.le] at h
    have hcancel : ((1 + η) / (g : ℝ)) * ((g : ℝ) / (1 + η)) = 1 := by field_simp
    rwa [hcancel, Real.rpow_one] at h
  have hchain : (c / ((g : ℝ) * h)) ^ ((g : ℝ) / (1 + η)) ≤
      (4 : ℝ) ^ g * D * h ^ (-(g : ℤ)) * prodH := le_trans hD'_lb hdeg
  have hfac_pos : 0 < (4 : ℝ) ^ (-(g : ℤ)) * D⁻¹ * h ^ (g : ℕ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hchain hfac_pos.le
  have hrhs : (4 : ℝ) ^ (-(g : ℤ)) * D⁻¹ * h ^ (g : ℕ) *
      ((4 : ℝ) ^ g * D * h ^ (-(g : ℤ)) * prodH) = prodH := by
    have h4 : (4 : ℝ) ^ (-(g : ℤ)) * (4 : ℝ) ^ g = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
    have hhg : h ^ (g : ℕ) * h ^ (-(g : ℤ)) = 1 := by
      rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero g hh.ne')]
    calc
      (4 : ℝ) ^ (-(g : ℤ)) * D⁻¹ * h ^ (g : ℕ) * ((4 : ℝ) ^ g * D * h ^ (-(g : ℤ)) * prodH)
          = ((4 : ℝ) ^ (-(g : ℤ)) * (4 : ℝ) ^ g) * (D⁻¹ * D) * (h ^ (g : ℕ) * h ^ (-(g : ℤ))) * prodH := by
            ring
      _ = 1 * 1 * 1 * prodH := by rw [h4, inv_mul_cancel₀ hD.ne', hhg]
      _ = prodH := by ring
  have hlhs : (4 : ℝ) ^ (-(g : ℤ)) * D⁻¹ * h ^ (g : ℕ) *
      (c / ((g : ℝ) * h)) ^ ((g : ℝ) / (1 + η)) =
      (c / (g : ℝ)) ^ ((g : ℝ) / (1 + η)) * (4 : ℝ) ^ (-(g : ℤ)) * D⁻¹ *
        h ^ ((g : ℝ) * η / (1 + η)) := by
    have hsplit : c / ((g : ℝ) * h) = (c / (g : ℝ)) / h := by rw [div_div]
    rw [hsplit, Real.div_rpow (by positivity) hh.le]
    have hh_combine : h ^ (g : ℕ) / h ^ ((g : ℝ) / (1 + η)) = h ^ ((g : ℝ) * η / (1 + η)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_sub hh]
      congr 1
      field_simp
      ring
    calc
      (4 : ℝ) ^ (-(g : ℤ)) * D⁻¹ * h ^ (g : ℕ) *
          ((c / (g : ℝ)) ^ ((g : ℝ) / (1 + η)) / h ^ ((g : ℝ) / (1 + η)))
          = (c / (g : ℝ)) ^ ((g : ℝ) / (1 + η)) * (4 : ℝ) ^ (-(g : ℤ)) * D⁻¹ *
              (h ^ (g : ℕ) / h ^ ((g : ℝ) / (1 + η))) := by ring
      _ = (c / (g : ℝ)) ^ ((g : ℝ) / (1 + η)) * (4 : ℝ) ^ (-(g : ℤ)) * D⁻¹ *
            h ^ ((g : ℝ) * η / (1 + η)) := by rw [hh_combine]
  linarith

/-- **Theorem D(iii) (Section 7.4 — Infinitely Many Supersingular Primes `p`-Part Elimination)**:
If `k > 4 g / ε` (`k, g ≥ 1`, `ε > 0`) and `∏ i : Fin k, (p i : ℝ) ^ (e i) ≤ D` (`D ≥ 1`, `p i ≥ 1`),
then some index `i : Fin k` satisfies `(p i : ℝ) ^ (2 * g * e i) ≤ D ^ (ε / 2)`. -/
theorem infinitely_many_primes_p_part {k g : ℕ} (hk : 0 < k) (_hg : 0 < g)
    (p e : Fin k → ℕ) (hp : ∀ i, 1 ≤ p i) {D ε : ℝ} (hD : 1 ≤ D) (hε : 0 < ε)
    (hk_gt : 4 * (g : ℝ) / ε < (k : ℝ))
    (hprod : ∏ i : Fin k, ((p i : ℝ) ^ (e i)) ≤ D) :
    ∃ i : Fin k, ((p i : ℝ) ^ (2 * g * e i)) ≤ D ^ (ε / 2) := by
  have hDpos : 0 < D := by linarith
  have ha : ∀ i, 0 < (p i : ℝ) ^ (e i) := fun i =>
    pow_pos (by exact_mod_cast (show 0 < p i by have := hp i; omega)) (e i)
  obtain ⟨i, hi⟩ := crt_prime_pigeonhole hk (fun i => (p i : ℝ) ^ (e i)) ha hDpos hprod
  refine ⟨i, ?_⟩
  have hpow : ((p i : ℝ) ^ (e i)) ^ (2 * g) ≤ (D ^ ((1 : ℝ) / (k : ℝ))) ^ (2 * g) :=
    pow_le_pow_left₀ (ha i).le hi (2 * g)
  have hlhs : ((p i : ℝ) ^ (e i)) ^ (2 * g) = (p i : ℝ) ^ (2 * g * e i) := by
    rw [← pow_mul, Nat.mul_comm]
  have hrhs : (D ^ ((1 : ℝ) / (k : ℝ))) ^ (2 * g) = D ^ ((2 * (g : ℝ)) / (k : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hDpos.le]
    congr 1
    push_cast
    ring
  have hexp_le : (2 * (g : ℝ)) / (k : ℝ) ≤ ε / 2 := by
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hmul : 4 * (g : ℝ) < (k : ℝ) * ε := (div_lt_iff₀ hε).1 hk_gt
    rw [div_le_div_iff₀ hkpos (by norm_num)]
    linarith
  have hD_mono : D ^ ((2 * (g : ℝ)) / (k : ℝ)) ≤ D ^ (ε / 2) :=
    Real.rpow_le_rpow_of_exponent_le hD hexp_le
  linarith

end FrobeniusRankBogomolovLehmer
