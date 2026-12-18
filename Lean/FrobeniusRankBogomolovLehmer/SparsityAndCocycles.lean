import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Commutator Congruences, `p`-Adic Valuation Bounds, Cocycle Extensions, and Cyclic-Stabilizer Families

Unconditional machine-checked theorems corresponding to Sections 6.2, 7.3, and 9 of the manuscript
(*Frobenius Rank, Effective Bogomolov, Obstruction-Index Lehmer, and Relative Elliptic Heights*):

- `commutator_congruence_identity`: `g h g⁻¹ h⁻¹ - 1 = (A B - B A) g⁻¹ h⁻¹` for
  `g = 1 + A`, `h = 1 + B` in any ring (Section 6.2, proof of eq. (47)).
- `cayley_hamilton_two_by_two` and `two_by_two_pow_divisibility`: `2 × 2` Cayley–Hamilton
  identity and divisibility `c ∣ A^2`, `c^2 ∣ A^4` when `c ∣ tr(A)` and `c^2 ∣ det(A)`
  (Section 9.2, proof of eq. (68)).
- `binomial_sum_valuation_bound`: `ord_p (choose (p^L) (j+1)) + j (k - L) ≥ L + 1` for every
  prime `p`, `1 ≤ j < p^L`, and `2 ≤ k - L` (Lemma 7.3 & Lemma 9.5).
- `stabilizer_thickening_valuation`: `ord_p (j!) ≤ (j - 1)(k - L)` for every prime `p`,
  `j ≥ 2`, and `3 ≤ k - L` (Lemma 9.3).
- `cocycle_extension_annihilator` and `cocycle_extension_kills_shift`: in any commutative ring,
  `(1 + δ)^{p^L} = 1 ⇒ ∃ r, p^L δ = δ^2 r ∧ p^{3L} δ = δ^4 r^3`, hence `δ^4 x = 0 ⇒ p^{3L} δ x = 0`
  (Lemma 9.4).
- `twistedAct`, `cyclicFamily`, `family_stabilizer_well_defined`, `family_common_shift_law`,
  `family_exact_stabilizer`: full machine-checked verification of the cyclic-stabilizer family
  `Y_i := [p^{3L}](σ * Y') + [p^L] T^+` (Lemma 9.5).
- `gauss_sparsity_lucas_bound` and `gauss_sparsity_lucas_choose_not_dvd`: `p`-adic valuation and
  Lucas nonvanishing step `j = p^{ord_p n} ≤ B / p`, `1 - j e / Q ≥ 1/2`, and
  `p ∤ choose n j` (Lemma 9.1).
- `low_level_reduction_count`: `|T| ≥ β^2 ∧ b ≤ d / |T| ∧ |S| = d / β ⇒ b ≤ |S| / β`
  (Theorem F, Section 9.3 Subcase 2b).
-/

namespace FrobeniusRankBogomolovLehmer

open Finset BigOperators

/-- **Section 6.2 (Proof of eq. (47) — Commutator Congruence Identity)**:
In any ring `R`, if units `g, h : Rˣ` satisfy `(g : R) = 1 + A` and `(h : R) = 1 + B`, then
`g * h * g⁻¹ * h⁻¹ - 1 = (A * B - B * A) * g⁻¹ * h⁻¹`. -/
theorem commutator_congruence_identity {R : Type*} [Ring R] (A B : R) (g h : Rˣ)
    (hg : (g : R) = 1 + A) (hh : (h : R) = 1 + B) :
    (g : R) * (h : R) * (↑g⁻¹ : R) * (↑h⁻¹ : R) - 1 =
      (A * B - B * A) * (↑g⁻¹ : R) * (↑h⁻¹ : R) := by
  have hcomm : (g : R) * (h : R) - (h : R) * (g : R) = A * B - B * A := by
    rw [hg, hh]
    noncomm_ring
  calc
    (g : R) * (h : R) * (↑g⁻¹ : R) * (↑h⁻¹ : R) - 1
        = (g : R) * (h : R) * (↑g⁻¹ : R) * (↑h⁻¹ : R) -
            (h : R) * ((g : R) * (↑g⁻¹ : R)) * (↑h⁻¹ : R) := by
          simp
    _ = ((g : R) * (h : R) - (h : R) * (g : R)) * (↑g⁻¹ : R) * (↑h⁻¹ : R) := by
          noncomm_ring
    _ = (A * B - B * A) * (↑g⁻¹ : R) * (↑h⁻¹ : R) := by
          rw [hcomm]

/-- **Section 9.2 (2×2 Cayley–Hamilton Identity)**:
For any `2 × 2` matrix `A` over a commutative ring `R`,
`A ^ 2 - (trace A) • A + (det A) • 1 = 0`. -/
theorem cayley_hamilton_two_by_two {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A ^ 2 - (Matrix.trace A) • A + (Matrix.det A) • (1 : Matrix (Fin 2) (Fin 2) R) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two, pow_two, Matrix.mul_apply] <;>
    ring

/-- **Section 9.2 (Proof of eq. (68) — 2×2 Matrix Power Divisibility)**:
If `c ∣ Matrix.trace A` and `c ^ 2 ∣ Matrix.det A` for `A : Matrix (Fin 2) (Fin 2) R`,
then `A ^ 2` is a `c`-multiple and `A ^ 4` is a `c ^ 2`-multiple. -/
theorem two_by_two_pow_divisibility {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R)
    {c : R} (htr : c ∣ Matrix.trace A) (hdet : c ^ 2 ∣ Matrix.det A) :
    (∃ B : Matrix (Fin 2) (Fin 2) R, A ^ 2 = c • B) ∧
    (∃ C : Matrix (Fin 2) (Fin 2) R, A ^ 4 = (c ^ 2) • C) := by
  obtain ⟨t, ht⟩ := htr
  obtain ⟨d, hd⟩ := hdet
  have hch := cayley_hamilton_two_by_two A
  have h1 : A ^ 2 = (Matrix.trace A) • A - (Matrix.det A) • (1 : Matrix (Fin 2) (Fin 2) R) := by
    have hsub : A ^ 2 - ((Matrix.trace A) • A - (Matrix.det A) • (1 : Matrix (Fin 2) (Fin 2) R)) = 0 := by
      calc
        A ^ 2 - ((Matrix.trace A) • A - (Matrix.det A) • (1 : Matrix (Fin 2) (Fin 2) R))
            = A ^ 2 - (Matrix.trace A) • A + (Matrix.det A) • (1 : Matrix (Fin 2) (Fin 2) R) := by
              abel
        _ = 0 := hch
    exact sub_eq_zero.mp hsub
  have hA2 : A ^ 2 = c • (t • A - (c * d) • (1 : Matrix (Fin 2) (Fin 2) R)) := by
    rw [h1, ht, hd]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  refine ⟨⟨t • A - (c * d) • 1, hA2⟩, ?_⟩
  set B := t • A - (c * d) • (1 : Matrix (Fin 2) (Fin 2) R)
  refine ⟨B * B, ?_⟩
  calc
    A ^ 4 = A ^ 2 * A ^ 2 := by rw [← pow_add]
    _ = (c • B) * (c • B) := by rw [hA2]
    _ = (c ^ 2) • (B * B) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring

/-- **Lemma 7.3 and Lemma 9.5 (Binomial Sum `p`-Adic Valuation Bound)**:
For every prime `p`, `L ≥ 1`, `k` with `2 ≤ k - L`, and `1 ≤ j < p ^ L`,
`L + 1 ≤ padicValNat p (Nat.choose (p ^ L) (j + 1)) + j * (k - L)`. -/
theorem binomial_sum_valuation_bound {p L k j : ℕ} [Fact p.Prime]
    (hkL : 2 ≤ k - L) (hj1 : 1 ≤ j) (hjlt : j < p ^ L) :
    L + 1 ≤ padicValNat p (Nat.choose (p ^ L) (j + 1)) + j * (k - L) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  rw [Nat.padicValNat_def]
  have hmul : (j + 1) * Nat.choose (p ^ L) (j + 1) = p ^ L * Nat.choose (p ^ L - 1) j := by
    have hpos : 1 ≤ p ^ L := Nat.one_le_pow L p hp.pos
    have h := Nat.add_one_mul_choose_eq (p ^ L - 1) j
    have hsub : p ^ L - 1 + 1 = p ^ L := Nat.sub_add_cancel hpos
    rw [hsub] at h
    linarith
  have hchoose_pos : 0 < Nat.choose (p ^ L) (j + 1) :=
    Nat.choose_pos (Nat.succ_le_of_lt hjlt)
  have hchoose2_pos : 0 < Nat.choose (p ^ L - 1) j :=
    Nat.choose_pos (Nat.le_sub_one_of_lt hjlt)
  have hval_eq :
      multiplicity p (j + 1) + multiplicity p (Nat.choose (p ^ L) (j + 1)) =
        L + multiplicity p (Nat.choose (p ^ L - 1) j) := by
    have h1 := congrArg (multiplicity p) hmul
    rw [Nat.multiplicity_mul (by omega) hchoose_pos.ne',
      Nat.multiplicity_mul (pow_ne_zero L hp.ne_zero) hchoose2_pos.ne',
      Nat.multiplicity_prime_pow] at h1
    exact h1
  have hpow_le : j + 1 ≤ p ^ j := by
    have h2pow : ∀ n : ℕ, 1 ≤ n → n + 1 ≤ 2 ^ n := by
      intro n hn
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
      clear hn
      induction r with
      | zero => norm_num
      | succ r ih =>
        rw [show r + 1 + 1 = (r + 1) + 1 by omega, pow_succ]
        omega
    exact le_trans (h2pow j hj1) (Nat.pow_le_pow_left hp2 j)
  have hval_j1 : multiplicity p (j + 1) ≤ j := by
    by_contra hgt
    push Not at hgt
    have hdvd : p ^ (j + 1) ∣ j + 1 :=
      (multiplicity_dvd_iff_le (p := p) (a := j + 1) (n := j + 1) (by omega)).2 (Nat.succ_le_of_lt hgt)
    have hle : p ^ (j + 1) ≤ j + 1 := Nat.le_of_dvd (by omega) hdvd
    have hstrict : p ^ j < p ^ (j + 1) := by
      rw [pow_succ]
      have hpos : 0 < p ^ j := pow_pos hp.pos j
      nlinarith
    omega
  have hjkl : multiplicity p (j + 1) + 1 ≤ j * (k - L) := by
    have h2j : 2 * j ≤ j * (k - L) := by nlinarith
    omega
  omega

/-- **Lemma 9.3 (Stabilizer Thickening Valuation Bound)**:
For every prime `p`, `j ≥ 2`, and `k, L` with `3 ≤ k - L`,
`padicValNat p (Nat.factorial j) ≤ (j - 1) * (k - L)` (and in fact with slack `2 * (j - 1)`). -/
theorem stabilizer_thickening_valuation {p j k L : ℕ} [Fact p.Prime]
    (hj : 2 ≤ j) (hkL : 3 ≤ k - L) :
    padicValNat p (Nat.factorial j) + 2 * (j - 1) ≤ (j - 1) * (k - L) ∧
    padicValNat p (Nat.factorial j) ≤ (j - 1) * (k - L) := by
  rw [Nat.padicValNat_def]
  have hlt : multiplicity p (Nat.factorial j) < j :=
    multiplicity_factorial_lt_of_ne_zero p (by omega)
  have h3 : 3 * (j - 1) ≤ (j - 1) * (k - L) := by nlinarith
  exact ⟨by omega, by omega⟩

/-- **Lemma 9.4 (Cocycle Extension Annihilator in any Commutative Ring)**:
In any commutative ring `R`, if `(1 + δ) ^ (p ^ L) = 1`, then there exists `r : R` such that
`(p ^ L : R) * δ = δ ^ 2 * r` and `(p ^ (3 * L) : R) * δ = δ ^ 4 * r ^ 3`. -/
theorem cocycle_extension_annihilator {R : Type*} [CommRing R] (p L : ℕ) (δ : R)
    (hpow : (1 + δ) ^ (p ^ L) = 1) :
    ∃ r : R, ((p ^ L : ℕ) : R) * δ = δ ^ 2 * r ∧
      ((p ^ (3 * L) : ℕ) : R) * δ = δ ^ 4 * r ^ 3 := by
  by_cases hn0 : p ^ L = 0
  · refine ⟨0, ?_, ?_⟩
    · simp [hn0]
    · have hp0 : p = 0 := by
        by_contra h
        exact pow_ne_zero L h hn0
      have h3 : p ^ (3 * L) = 0 := by
        rw [hp0]
        have hLpos : L ≠ 0 := by
          intro hL0
          simp [hL0] at hn0
        exact zero_pow (by omega)
      simp [h3]
  · set n := p ^ L
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hexpand : ∃ S : R, (1 + δ) ^ n = 1 + (n : R) * δ + δ ^ 2 * S := by
      rw [add_comm, add_pow]
      have h01 : ∑ m ∈ Finset.range (n + 1), δ ^ m * (1 : R) ^ (n - m) * (n.choose m : R) =
          1 + (n : R) * δ +
            ∑ m ∈ Finset.range (n - 1), δ ^ (m + 2) * (n.choose (m + 2) : R) := by
        have hn_split : n + 1 = 1 + 1 + (n - 1) := by omega
        rw [hn_split, Finset.sum_range_add, Finset.sum_range_add]
        simp only [Finset.sum_range_one, pow_zero, one_pow, mul_one,
          Nat.choose_zero_right, Nat.cast_one]
        have h1term : δ ^ 1 * (n.choose 1 : R) = (n : R) * δ := by
          rw [pow_one, Nat.choose_one_right, mul_comm]
        rw [h1term]
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [show 1 + 1 + m = m + 2 by omega]
      rw [h01]
      refine ⟨∑ m ∈ Finset.range (n - 1), δ ^ m * (n.choose (m + 2) : R), ?_⟩
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [pow_add]
      ring
    obtain ⟨S, hS⟩ := hexpand
    refine ⟨-S, ?_, ?_⟩
    · have h1 : ((p ^ L : ℕ) : R) * δ = δ ^ 2 * (-S) := by
        change (n : R) * δ = δ ^ 2 * (-S)
        have : 1 + (n : R) * δ + δ ^ 2 * S = 1 := by rw [← hS]; exact hpow
        linear_combination this
      exact h1
    · have h1 : ((p ^ L : ℕ) : R) * δ = δ ^ 2 * (-S) := by
        change (n : R) * δ = δ ^ 2 * (-S)
        have : 1 + (n : R) * δ + δ ^ 2 * S = 1 := by rw [← hS]; exact hpow
        linear_combination this
      have h3L : ((p ^ (3 * L) : ℕ) : R) = ((p ^ L : ℕ) : R) * ((p ^ L : ℕ) : R) * ((p ^ L : ℕ) : R) := by
        have hnat : p ^ (3 * L) = p ^ L * p ^ L * p ^ L := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
        rw [hnat]
        push_cast
        ring
      rw [h3L]
      calc
        ((p ^ L : ℕ) : R) * ((p ^ L : ℕ) : R) * ((p ^ L : ℕ) : R) * δ
            = ((p ^ L : ℕ) : R) * ((p ^ L : ℕ) : R) * (((p ^ L : ℕ) : R) * δ) := by ring
        _ = ((p ^ L : ℕ) : R) * ((p ^ L : ℕ) : R) * (δ ^ 2 * (-S)) := by rw [h1]
        _ = ((p ^ L : ℕ) : R) * (((p ^ L : ℕ) : R) * δ) * (δ * (-S)) := by ring
        _ = ((p ^ L : ℕ) : R) * (δ ^ 2 * (-S)) * (δ * (-S)) := by rw [h1]
        _ = (((p ^ L : ℕ) : R) * δ) * (δ ^ 2 * (-S) ^ 2) := by ring
        _ = (δ ^ 2 * (-S)) * (δ ^ 2 * (-S) ^ 2) := by rw [h1]
        _ = δ ^ 4 * (-S) ^ 3 := by ring

/-- **Lemma 9.4 (Corollary — Annihilation of Cohomology Shift)**:
If `(1 + δ) ^ (p ^ L) = 1` in `R` and `δ ^ 4 • x = 0` in an `R`-module `M`, then
`(p ^ (3 * L)) • (δ • x) = 0`. -/
theorem cocycle_extension_kills_shift {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (p L : ℕ) (δ : R) (x : M) (hpow : (1 + δ) ^ (p ^ L) = 1) (hkill : (δ ^ 4) • x = 0) :
    ((p ^ (3 * L) : ℕ) : R) • (δ • x) = 0 := by
  obtain ⟨r, _, hr3⟩ := cocycle_extension_annihilator p L δ hpow
  calc
    ((p ^ (3 * L) : ℕ) : R) • (δ • x)
        = (((p ^ (3 * L) : ℕ) : R) * δ) • x := (mul_smul _ _ _).symm
    _ = (δ ^ 4 * r ^ 3) • x := by rw [hr3]
    _ = (r ^ 3 * δ ^ 4) • x := by rw [mul_comm]
    _ = (r ^ 3) • ((δ ^ 4) • x) := mul_smul _ _ _
    _ = 0 := by rw [hkill, smul_zero]

section CyclicStabilizerFamily

variable {G E : Type*} [Group G] [AddCommGroup E] [DistribMulAction G E]

/-- Twisted Galois action `σ * S = { σ • y - b σ | y ∈ S }` from Lemma 9.5. -/
def twistedAct (b : G → E) (σ : G) (S : Set E) : Set E :=
  (fun y => σ • y - b σ) '' S

/-- The cyclic-stabilizer family `Y_σ := [p^{3L}](σ * Y') + [p^L] T^+` from Lemma 9.5
(Section 9.2). -/
def cyclicFamily (p L : ℕ) (T_plus : AddSubgroup E) (b : G → E) (Y' : Set E) (σ : G) : Set E :=
  { x | ∃ w ∈ twistedAct b σ Y', ∃ t ∈ T_plus, x = (p ^ (3 * L)) • w + (p ^ L) • t }

private lemma nsmul_comm_smul (n : ℕ) (g : G) (x : E) : g • (n • x) = n • (g • x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, smul_add, ih]

private lemma p3L_nsmul (p L : ℕ) (x : E) :
    (p ^ (3 * L)) • x = (p ^ L) • ((p ^ (2 * L)) • x) := by
  have h : p ^ (3 * L) = p ^ (2 * L) * p ^ L := by
    rw [← pow_add]
    congr 1
    omega
  rw [h, mul_nsmul]

/-- **Lemma 9.5(a) (Well-Definedness on Cosets `H / Λ`)**:
If `b : G → E` is a `1`-cocycle modulo the `G`-stable subgroup `T_plus`, and `λ : G` satisfies
`twistedAct b λ Y' = (· + z_tilde) '' Y'` with `(p ^ (2 * L)) • z_tilde ∈ T_plus`, then
`cyclicFamily p L T_plus b Y' (σ * λ) = cyclicFamily p L T_plus b Y' σ`. -/
theorem family_stabilizer_well_defined (p L : ℕ) (T_plus : AddSubgroup E)
    (hT_stable : ∀ g : G, ∀ t ∈ T_plus, g • t ∈ T_plus)
    (b : G → E) (hb_cocycle : ∀ σ τ : G, b (σ * τ) - (b σ + σ • b τ) ∈ T_plus)
    (Y' : Set E) (σ lam : G) (z_tilde : E)
    (hlam_act : twistedAct b lam Y' = (fun y => y + z_tilde) '' Y')
    (hz_kill : (p ^ (2 * L)) • z_tilde ∈ T_plus) :
    cyclicFamily p L T_plus b Y' (σ * lam) = cyclicFamily p L T_plus b Y' σ := by
  set t₁ : E := b (σ * lam) - (b σ + σ • b lam)
  have ht₁ : t₁ ∈ T_plus := hb_cocycle σ lam
  have hb_eq : b (σ * lam) = b σ + σ • b lam + t₁ := by simp [t₁]
  have hshift_in : (p ^ (2 * L)) • (σ • z_tilde - t₁) ∈ T_plus := by
    rw [smul_sub, ← nsmul_comm_smul]
    exact T_plus.sub_mem (hT_stable σ _ hz_kill) (T_plus.nsmul_mem ht₁ _)
  ext x
  constructor
  · rintro ⟨w, ⟨y, hy, rfl⟩, t, ht, rfl⟩
    have hmem : lam • y - b lam ∈ twistedAct b lam Y' := ⟨y, hy, rfl⟩
    rw [hlam_act] at hmem
    obtain ⟨y', hy', hy'_eq⟩ := hmem
    dsimp only at hy'_eq
    have hw : (σ * lam) • y - b (σ * lam) = (σ • y' - b σ) + (σ • z_tilde - t₁) := by
      rw [mul_smul, hb_eq]
      have h1 : σ • (lam • y - b lam) = σ • (y' + z_tilde) := by rw [← hy'_eq]
      rw [smul_sub, smul_add] at h1
      have h2 : σ • (lam • y) = σ • y' + σ • z_tilde + σ • b lam := eq_add_of_sub_eq h1
      rw [h2]
      abel
    refine ⟨σ • y' - b σ, ⟨y', hy', rfl⟩, (p ^ (2 * L)) • (σ • z_tilde - t₁) + t,
      T_plus.add_mem hshift_in ht, ?_⟩
    dsimp only
    rw [hw, smul_add, smul_add, p3L_nsmul p L (σ • z_tilde - t₁)]
    abel
  · rintro ⟨w, ⟨y', hy', rfl⟩, t, ht, rfl⟩
    have hmem : y' + z_tilde ∈ (fun y => y + z_tilde) '' Y' := ⟨y', hy', rfl⟩
    rw [← hlam_act] at hmem
    obtain ⟨y, hy, hy_eq⟩ := hmem
    dsimp only at hy_eq
    have hw : (σ * lam) • y - b (σ * lam) = (σ • y' - b σ) + (σ • z_tilde - t₁) := by
      rw [mul_smul, hb_eq]
      have h1 : σ • (lam • y - b lam) = σ • (y' + z_tilde) := by rw [hy_eq]
      rw [smul_sub, smul_add] at h1
      have h2 : σ • (lam • y) = σ • y' + σ • z_tilde + σ • b lam := eq_add_of_sub_eq h1
      rw [h2]
      abel
    refine ⟨(σ * lam) • y - b (σ * lam), ⟨y, hy, rfl⟩, t - (p ^ (2 * L)) • (σ • z_tilde - t₁),
      T_plus.sub_mem ht hshift_in, ?_⟩
    dsimp only
    simp only [hw, smul_add, smul_sub, p3L_nsmul]
    abel

/-- **Lemma 9.5(a) (Common Translation Law)**:
For every `τ, σ : G`, `τ • Y_σ = Y_{τ * σ} + u(τ)` where `u(τ) = (p ^ (3 * L)) • b τ` is
completely independent of `σ`. -/
theorem family_common_shift_law (p L : ℕ) (T_plus : AddSubgroup E)
    (hT_stable : ∀ g : G, ∀ t ∈ T_plus, g • t ∈ T_plus)
    (b : G → E) (hb_cocycle : ∀ σ τ : G, b (σ * τ) - (b σ + σ • b τ) ∈ T_plus)
    (Y' : Set E) (τ σ : G) :
    (fun x => τ • x) '' cyclicFamily p L T_plus b Y' σ =
      (fun x => x + (p ^ (3 * L)) • b τ) '' cyclicFamily p L T_plus b Y' (τ * σ) := by
  set t₁ : E := b (τ * σ) - (b τ + τ • b σ)
  have ht₁ : t₁ ∈ T_plus := hb_cocycle τ σ
  have hb_eq : b (τ * σ) = b τ + τ • b σ + t₁ := by simp [t₁]
  have ht₁_scaled : (p ^ (2 * L)) • t₁ ∈ T_plus := T_plus.nsmul_mem ht₁ _
  ext x
  constructor
  · rintro ⟨x₀, ⟨w, ⟨y, hy, rfl⟩, t, ht, rfl⟩, rfl⟩
    refine ⟨(p ^ (3 * L)) • ((τ * σ) • y - b (τ * σ)) +
      (p ^ L) • ((p ^ (2 * L)) • t₁ + τ • t), ?_, ?_⟩
    · refine ⟨(τ * σ) • y - b (τ * σ), ⟨y, hy, rfl⟩, (p ^ (2 * L)) • t₁ + τ • t,
        T_plus.add_mem ht₁_scaled (hT_stable τ t ht), rfl⟩
    · dsimp only
      simp only [hb_eq, smul_add, smul_sub, nsmul_comm_smul, mul_smul, p3L_nsmul]
      abel
  · rintro ⟨x₁, ⟨w, ⟨y, hy, rfl⟩, t, ht, rfl⟩, rfl⟩
    set t' : E := τ⁻¹ • (t - (p ^ (2 * L)) • t₁)
    have ht' : t' ∈ T_plus := hT_stable τ⁻¹ _ (T_plus.sub_mem ht ht₁_scaled)
    refine ⟨(p ^ (3 * L)) • (σ • y - b σ) + (p ^ L) • t',
      ⟨σ • y - b σ, ⟨y, hy, rfl⟩, t', ht', rfl⟩, ?_⟩
    dsimp only
    have hτt' : τ • t' = t - (p ^ (2 * L)) • t₁ := by
      simp [t', smul_inv_smul]
    simp only [smul_add, nsmul_comm_smul, hτt', hb_eq, smul_sub, mul_smul, p3L_nsmul]
    abel

/-- **Lemma 9.5(b) (Exact Torsion Stabilizer `[p^L] T^+ + T'`)**:
Every torsion difference between two points of `Y_σ` lies in `[p^L] T^+ + T'`, and conversely
`Y_σ` is invariant under translation by every element of `[p^L] T^+ + T'`. -/
theorem family_exact_stabilizer (p L : ℕ) (E_tors T_plus T' : AddSubgroup E)
    (hT_le : T_plus ≤ E_tors)
    (hT_stable : ∀ g : G, ∀ t ∈ T_plus, g • t ∈ T_plus)
    (hT'_fix : ∀ g : G, ∀ c ∈ T', g • c = c)
    (hdiv_tors : ∀ x : E, (p ^ (3 * L)) • x ∈ E_tors → x ∈ E_tors)
    (hG_tors : ∀ g : G, ∀ x ∈ E_tors, g • x ∈ E_tors)
    (hT'_div : ∀ c ∈ T', ∃ c' ∈ T', (p ^ (3 * L)) • c' = c)
    (b : G → E) (Y' : Set E)
    (hY'_T' : ∀ y ∈ Y', ∀ c ∈ T', y + c ∈ Y')
    (hY'_diff : ∀ y₁ ∈ Y', ∀ y₂ ∈ Y', y₁ - y₂ ∈ E_tors →
      ∃ a ∈ T_plus, ∃ c ∈ T', y₁ - y₂ = a + c)
    (σ : G) :
    (∀ x₁ ∈ cyclicFamily p L T_plus b Y' σ, ∀ x₂ ∈ cyclicFamily p L T_plus b Y' σ,
      x₁ - x₂ ∈ E_tors →
        ∃ a ∈ T_plus, ∃ c ∈ T', x₁ - x₂ = (p ^ L) • a + c) ∧
    (∀ x ∈ cyclicFamily p L T_plus b Y' σ, ∀ a ∈ T_plus, ∀ c ∈ T',
      x + ((p ^ L) • a + c) ∈ cyclicFamily p L T_plus b Y' σ) := by
  constructor
  · rintro x₁ ⟨w₁, ⟨y₁, hy₁, rfl⟩, t₁, ht₁, rfl⟩ x₂ ⟨w₂, ⟨y₂, hy₂, rfl⟩, t₂, ht₂, rfl⟩ hdiff
    dsimp only at hdiff ⊢
    have hsub :
        ((p ^ (3 * L)) • (σ • y₁ - b σ) + (p ^ L) • t₁) -
        ((p ^ (3 * L)) • (σ • y₂ - b σ) + (p ^ L) • t₂) =
        (p ^ (3 * L)) • (σ • (y₁ - y₂)) + (p ^ L) • (t₁ - t₂) := by
      rw [smul_sub, smul_sub, smul_sub, smul_sub, smul_sub]
      abel
    rw [hsub] at hdiff ⊢
    have ht12_tors : (p ^ L) • (t₁ - t₂) ∈ E_tors :=
      E_tors.nsmul_mem (hT_le (T_plus.sub_mem ht₁ ht₂)) _
    have hp3L_tors : (p ^ (3 * L)) • (σ • (y₁ - y₂)) ∈ E_tors := by
      have := E_tors.sub_mem hdiff ht12_tors
      simpa using this
    have hσ_diff_tors : σ • (y₁ - y₂) ∈ E_tors := hdiv_tors _ hp3L_tors
    have hy_diff_tors : y₁ - y₂ ∈ E_tors := by
      have := hG_tors σ⁻¹ _ hσ_diff_tors
      simpa using this
    obtain ⟨a, ha, c, hc, hy_eq⟩ := hY'_diff y₁ hy₁ y₂ hy₂ hy_diff_tors
    refine ⟨(p ^ (2 * L)) • (σ • a) + (t₁ - t₂),
      T_plus.add_mem (T_plus.nsmul_mem (hT_stable σ a ha) _) (T_plus.sub_mem ht₁ ht₂),
      (p ^ (3 * L)) • c, T'.nsmul_mem hc _, ?_⟩
    rw [hy_eq, smul_add, hT'_fix σ c hc, smul_add, smul_add, p3L_nsmul p L (σ • a)]
    abel
  · rintro x ⟨w, ⟨y, hy, rfl⟩, t, ht, rfl⟩ a ha c hc
    obtain ⟨c', hc', hc'_eq⟩ := hT'_div c hc
    refine ⟨σ • (y + c') - b σ, ⟨y + c', hY'_T' y hy c' hc', rfl⟩, t + a,
      T_plus.add_mem ht ha, ?_⟩
    dsimp only
    rw [smul_add, hT'_fix σ c' hc']
    have h1 : σ • y + c' - b σ = (σ • y - b σ) + c' := by abel
    rw [h1, smul_add, hc'_eq, smul_add]
    abel

end CyclicStabilizerFamily

/-- **Lemma 9.1 (Gauss-Valuation Sparsity Descent — `p`-Adic Valuation Bound)**:
For every prime `p`, `1 ≤ e`, `1 ≤ Q`, `p ^ b * e ≤ Q`, and `¬ (p ^ b ∣ n)`, setting
`j = p ^ padicValNat p n` gives `j ≤ p ^ b / p` and `1 / 2 ≤ 1 - (j * e : ℝ) / Q`. -/
theorem gauss_sparsity_lucas_bound {p b n Q e : ℕ} [Fact p.Prime]
    (_he : 1 ≤ e) (hQ : 1 ≤ Q) (hBQ : p ^ b * e ≤ Q) (hndvd : ¬ p ^ b ∣ n) :
    let j := p ^ padicValNat p n
    j ≤ p ^ b / p ∧ (1 : ℝ) / 2 ≤ 1 - ((j : ℝ) * (e : ℝ)) / (Q : ℝ) := by
  intro j
  have hp : p.Prime := Fact.out
  have hn0 : n ≠ 0 := by
    intro h0
    subst h0
    exact hndvd (dvd_zero _)
  have hval_lt : padicValNat p n < b := by
    rw [Nat.padicValNat_def]
    by_contra hge
    push Not at hge
    exact hndvd ((multiplicity_dvd_iff_le hn0).2 hge)
  have hjp : j * p ≤ p ^ b := by
    change p ^ padicValNat p n * p ≤ p ^ b
    rw [← pow_succ]
    exact Nat.pow_le_pow_right hp.pos (Nat.succ_le_of_lt hval_lt)
  have hj_div : j ≤ p ^ b / p := (Nat.le_div_iff_mul_le hp.pos).2 hjp
  refine ⟨hj_div, ?_⟩
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hje_mul : (j : ℝ) * (e : ℝ) * (p : ℝ) ≤ (Q : ℝ) := by
    have hnat : j * e * p ≤ Q := by
      calc
        j * e * p = (j * p) * e := by ring
        _ ≤ p ^ b * e := Nat.mul_le_mul_right e hjp
        _ ≤ Q := hBQ
    exact_mod_cast hnat
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hje_le : (j : ℝ) * (e : ℝ) * 2 ≤ (Q : ℝ) := by
    have hje0 : 0 ≤ (j : ℝ) * (e : ℝ) := by positivity
    nlinarith
  have hfrac : ((j : ℝ) * (e : ℝ)) / (Q : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hQpos]
    linarith
  linarith

/-- **Lemma 9.1 (Lucas Nonvanishing Step)**:
For every prime `p` and `n ≠ 0`, setting `j = p ^ padicValNat p n` gives
`¬ (p ∣ Nat.choose n j)`. -/
theorem gauss_sparsity_lucas_choose_not_dvd {p n : ℕ} [Fact p.Prime] (hn : n ≠ 0) :
    ¬ p ∣ Nat.choose n (p ^ padicValNat p n) := by
  have hp : p.Prime := Fact.out
  rw [Nat.padicValNat_def]
  set k := multiplicity p n
  have hdvd : p ^ k ∣ n := pow_multiplicity_dvd p n
  obtain ⟨m, hm⟩ := hdvd
  have hpm : ¬ p ∣ m := by
    intro hpm_dvd
    have hpk1 : p ^ (k + 1) ∣ n := by
      rw [hm, pow_succ]
      obtain ⟨r, rfl⟩ := hpm_dvd
      exact ⟨r, by ring⟩
    have hle : k + 1 ≤ multiplicity p n := (multiplicity_dvd_iff_le hn).1 hpk1
    omega
  have hlucas : ∀ t : ℕ, Nat.choose (p ^ t * m) (p ^ t) ≡ m [MOD p] := by
    intro t
    induction t with
    | zero =>
      simp [Nat.ModEq.refl]
    | succ t ih =>
      have h1 : p ^ (t + 1) * m = p * (p ^ t * m) := by rw [pow_succ']; ring
      have h2 : p ^ (t + 1) = p * p ^ t := by rw [pow_succ']
      rw [h1, h2]
      have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p * (p ^ t * m))
        (k := p * p ^ t) (p := p)
      rw [Nat.mul_mod_right, Nat.mul_mod_right, Nat.choose_zero_right, one_mul,
        Nat.mul_div_right _ hp.pos, Nat.mul_div_right _ hp.pos] at hmod
      exact hmod.trans ih
  have hcong : Nat.choose n (p ^ k) ≡ m [MOD p] := by
    rw [hm]
    exact hlucas k
  intro hdvd_choose
  have hmod0 : Nat.choose n (p ^ k) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd_choose
  have hm0 : m % p = 0 := by
    have := hcong.symm
    rw [Nat.ModEq] at this
    omega
  exact hpm (Nat.dvd_of_mod_eq_zero hm0)

/-- **Theorem F (Section 9.3, Subcase 2b — Low-Level Reduction Count)**:
If `|T| ≥ β ^ 2`, `b ≤ d / |T|`, and `S = d / β` (`β, T > 0`), then `b ≤ S / β`. -/
theorem low_level_reduction_count {d T β S b : ℝ}
    (hβ : 0 < β) (_hT : 0 < T) (hd : 0 ≤ d)
    (hTβ : β ^ 2 ≤ T) (hb : b ≤ d / T) (hS : S = d / β) :
    b ≤ S / β := by
  rw [hS, div_div, ← sq]
  exact le_trans hb (div_le_div_of_nonneg_left hd (sq_pos_of_pos hβ) hTβ)

end FrobeniusRankBogomolovLehmer
