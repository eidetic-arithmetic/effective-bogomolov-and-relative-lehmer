import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Effective Bogomolov, Artin-Ring Frobenius–Verschiebung Rank, Division Covers, and Split-Product Descent

Unconditional machine-checked theorems corresponding to Section 4 (Theorem B: Effective Bogomolov,
Relative Bounds, and Quantitative Small-Point Locus) of the manuscript
(*Frobenius Rank, Effective Bogomolov, Obstruction-Index Lehmer, and Relative Elliptic Heights*):

- `mvpoly_telescoping_identity`, `mvpoly_bezoutian_at_zero`, `bezoutian_adjugate_vanishing`:
  multivariate Bézoutian telescoping `F(X) - F(Y) = ∑_j B_j (X_j - Y_j)`, specialization at a zero
  `F(z) = 0`, and adjugate determinant vanishing `B v = 0 ∧ (∃ j, IsUnit (v j)) ⇒ det B = 0`
  (Lemma 4.1).
- `dim_stabilization_pigeonhole` and `obstruction_index_dimension_collapse`:
  antitone dimension stabilization across `g + 2` scales and the obstruction-index comparison
  forcing `s = g - c` (Lemma 4.2, Section 4.1 persistent component, Lemma 4.5, Lemma 4.10).
- `saturated_submodule_tensor_injective`, `verschiebung_generator_compression`,
  `finrank_direct_sum_mul`, and `artin_ideal_power_corank`:
  split-injection persistence under arbitrary (possibly nonflat) base change `O → R` (eq. (26)),
  direct-sum dimension compression `h * dim_k(W) ≤ ℓ` (eq. (27)), generator compression, and
  Artin-ring ideal-power corank bound `H_{\bar J^t}(N) ≤ t^{n+1} H_W(pN + h) / h`
  (Lemma 4.3, eq. (25)–(27)).
- `det_multilinear_low_rank_error_count` and `simple_variety_bezout_exponent`:
  multilinear determinant error-column count `≥ R - |G| ≥ R / 2` for every permutation
  `σ : Equiv.Perm (Fin R)` (Theorem B(i), Lemma 2.2, Lemma 3.2, Lemma 6.3(ii)) and exact Bézout
  iteration exponent `1 + (g - k) / k = g / k` for the simple-variety point count (Theorem B(i)).
- `quadratic_sum_diff_identity`, `abelian_sum_map_surjective`, and
  `division_cover_index_lower_bound`:
  exact quadratic identity `∑_{α < β} (x_α - x_β)^2 + (∑_α x_α)^2 = b ∑_α x_α^2` (eq. (34)),
  abelian `b`-fold sum-map range equality and surjectivity descent from `Γ^b → A` to `Γ → A` for
  arbitrary (possibly non-abelian) `Γ` and abelian `A`, and relative division-cover index lower
  bounds `C_0 d_B ≤ Ω` and `c m^2 θ ≤ Ω` (Lemma 4.6, eq. (33)–(34)).
- `p1_monomial_canonical_sup_norm_le_one` and `p1_monomial_canonical_sup_norm_eq_one`:
  canonical sup norm `= 1` for every `(ℙ^1)`-monomial `u^a v^{2n-a}` (Lemma 4.7, eq. (35)).
- `multi_piece_interpolation_identity`:
  multi-piece interpolation identity `(Q - ℓ R)(x) = Q(x)` and `(Q - ℓ R)|_S = 0` (Lemma 4.8).
- `parallelogram_height_shift` and `toric_triangle_height_shift`:
  translation height shifts `h_A(x - x_0) ≤ 4 η` (parallelogram law) and `h_T(x - x_0) ≤ 2 η`
  (triangle inequality) (Lemma 4.10).
- `DescentTree`, `dimension_descent_tree_bound`:
  inductive degree-accumulation bound along the finite dimension-descent tree (Theorem B(iii)).
-/

namespace FrobeniusRankBogomolovLehmer

open Finset BigOperators
open scoped TensorProduct

/-! ### Section 4.1: Local Bézoutians, Dimension Stabilization, and Obstruction Comparison -/

/-- **Lemma 4.1 (Local Bézoutian — Multivariate Telescoping Identity)**:
For any commutative ring `R`, `R`-algebra `S`, multivariate polynomial `F : MvPolynomial (Fin n) R`,
and evaluation tuples `X, Y : Fin n → S`, there exist `B : Fin n → S` such that
`aeval X F - aeval Y F = ∑ j : Fin n, B j * (X j - Y j)`. -/
theorem mvpoly_telescoping_identity {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {n : ℕ} (F : MvPolynomial (Fin n) R) (X Y : Fin n → S) :
    ∃ B : Fin n → S,
      MvPolynomial.aeval X F - MvPolynomial.aeval Y F =
        ∑ j : Fin n, B j * (X j - Y j) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a =>
    refine ⟨fun _ => 0, ?_⟩
    simp
  | add p q ihp ihq =>
    obtain ⟨Bp, hBp⟩ := ihp
    obtain ⟨Bq, hBq⟩ := ihq
    refine ⟨fun j => Bp j + Bq j, ?_⟩
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    rw [← hBp, ← hBq]
    ring
  | mul_X p i ihp =>
    obtain ⟨Bp, hBp⟩ := ihp
    refine ⟨fun j => Bp j * X i + if j = i then MvPolynomial.aeval Y p else 0, ?_⟩
    have hsplit :
        ∑ j : Fin n, (Bp j * X i + if j = i then MvPolynomial.aeval Y p else 0) * (X j - Y j) =
          (∑ j : Fin n, Bp j * (X j - Y j)) * X i + MvPolynomial.aeval Y p * (X i - Y i) := by
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsplit, ← hBp]
    simp only [map_mul, MvPolynomial.aeval_X]
    ring

/-- **Lemma 4.1 (Local Bézoutian Specialized at a Zero `F(z) = 0`)**:
If `aeval z F = 0`, then `aeval Y F = ∑ j : Fin n, B j * (Y j - z j)` for some `B : Fin n → S`. -/
theorem mvpoly_bezoutian_at_zero {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {n : ℕ} (F : MvPolynomial (Fin n) R) (Y z : Fin n → S)
    (hz : MvPolynomial.aeval z F = 0) :
    ∃ B : Fin n → S,
      MvPolynomial.aeval Y F = ∑ j : Fin n, B j * (Y j - z j) := by
  obtain ⟨B, hB⟩ := mvpoly_telescoping_identity F Y z
  refine ⟨B, ?_⟩
  rw [hz, sub_zero] at hB
  exact hB

/-- **Lemma 4.1 (Adjugate Annihilation and Determinant Vanishing in `R̄`)**:
Over any commutative ring `A`, if a square matrix `B : Matrix (Fin n) (Fin n) A` satisfies
`B.mulVec v = 0`, then `B.det * v j = 0` for every coordinate `j : Fin n`; in particular, if some
coordinate `v j` is a unit in `A`, then `B.det = 0`. -/
theorem bezoutian_adjugate_vanishing {A : Type*} [CommRing A] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) A) (v : Fin n → A)
    (hBv : B.mulVec v = 0) :
    (∀ j : Fin n, B.det * v j = 0) ∧ ((∃ j : Fin n, IsUnit (v j)) → B.det = 0) := by
  have hall : ∀ j : Fin n, B.det * v j = 0 := by
    have hmul : (B.adjugate * B).mulVec v = 0 := by
      rw [← Matrix.mulVec_mulVec, hBv, Matrix.mulVec_zero]
    rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    intro j
    have hj := congr_fun hmul j
    simpa [Pi.smul_apply, smul_eq_mul] using hj
  refine ⟨hall, ?_⟩
  rintro ⟨j, u, hu⟩
  have hj := hall j
  rw [← hu] at hj
  have hcancel := congr_arg (· * (↑u⁻¹ : A)) hj
  simp only [mul_assoc, Units.mul_inv, mul_one, zero_mul] at hcancel
  exact hcancel

/-- **Lemma 4.2, Section 4.1, Lemma 4.5, and Lemma 4.10 (Dimension-Stabilization Pigeonhole)**:
Any antitone sequence `f : Fin (g + 2) → ℕ` bounded in `[a, a + g]` stabilizes across at least one
consecutive pair: `∃ i : Fin (g + 1), f i.castSucc = f i.succ`. -/
theorem dim_stabilization_pigeonhole {g a : ℕ} (f : Fin (g + 2) → ℕ)
    (hanti : Antitone f) (hlo : ∀ i, a ≤ f i) (hhi : ∀ i, f i ≤ a + g) :
    ∃ i : Fin (g + 1), f i.castSucc = f i.succ := by
  by_contra hcontra
  push Not at hcontra
  have hdrop : ∀ i : Fin (g + 1), f i.succ + 1 ≤ f i.castSucc := by
    intro i
    have hle : f i.succ ≤ f i.castSucc := hanti (Fin.castSucc_le_succ i)
    have hne : f i.castSucc ≠ f i.succ := hcontra i
    omega
  have hind : ∀ k : ℕ, (hk : k ≤ g + 1) →
      f ⟨k, by omega⟩ + k ≤ f ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have hk' : k ≤ g + 1 := by omega
      have h1 := ih hk'
      have h2 := hdrop ⟨k, by omega⟩
      have hcast : (⟨k, by omega⟩ : Fin (g + 1)).castSucc = (⟨k, by omega⟩ : Fin (g + 2)) := rfl
      have hsucc : (⟨k, by omega⟩ : Fin (g + 1)).succ = (⟨k + 1, by omega⟩ : Fin (g + 2)) := rfl
      rw [hcast, hsucc] at h2
      omega
  have hlast := hind (g + 1) le_rfl
  have h0 := hhi ⟨0, by omega⟩
  have hmin := hlo ⟨g + 1, by omega⟩
  omega

/-- **Lemma 4.2 and Lemma 4.5 (Obstruction-Index Dimension Collapse)**:
If `1 ≤ c ≤ g`, `g - c ≤ s ≤ g`, `θ > 0`, `θ ^ c ≤ dY`, `C1 ≥ 1`, `C2 ≥ 1`, `K < C1 * C2`,
`M0 ≥ C1 * (dY / θ ^ (c - 1))`, `M1 ≥ C2 * M0`, and the Hilbert comparison
`θ ^ (g - s) * M1 ^ s ≤ K * (dY * M1 ^ (g - c))` holds, then `s = g - c`. -/
theorem obstruction_index_dimension_collapse {g c s : ℕ}
    (hc1 : 1 ≤ c) (hcg : c ≤ g) (hs_lo : g - c ≤ s) (hs_hi : s ≤ g)
    {θ dY M0 M1 K C1 C2 : ℝ}
    (hθ : 0 < θ) (hdY : θ ^ c ≤ dY)
    (hC1 : 1 ≤ C1) (hC2 : 1 ≤ C2) (hK : K < C1 * C2)
    (hM0 : C1 * (dY / θ ^ (c - 1)) ≤ M0)
    (hM1 : C2 * M0 ≤ M1)
    (hcomp : θ ^ (g - s) * M1 ^ s ≤ K * (dY * M1 ^ (g - c))) :
    s = g - c := by
  by_contra hne
  have hs_gt : g - c < s := by omega
  set t : ℕ := s - (g - c)
  have ht1 : 1 ≤ t := by omega
  have htc : t ≤ c := by omega
  have hdY_pos : 0 < dY := lt_of_lt_of_le (pow_pos hθ c) hdY
  have hθ_c1_pos : 0 < θ ^ (c - 1) := pow_pos hθ (c - 1)
  have hratio_ge : θ ≤ dY / θ ^ (c - 1) := by
    rw [le_div_iff₀ hθ_c1_pos]
    have hpow : θ * θ ^ (c - 1) = θ ^ c := by
      rw [← pow_succ']
      congr 1
      omega
    linarith
  have hM0_ge_θ : θ ≤ M0 := by
    have h1 : θ ≤ C1 * θ := by nlinarith
    have h2 : C1 * θ ≤ C1 * (dY / θ ^ (c - 1)) :=
      mul_le_mul_of_nonneg_left hratio_ge (by linarith)
    linarith
  have hM1_ge_θ : θ ≤ M1 := by nlinarith
  have hM1_pos : 0 < M1 := lt_of_lt_of_le hθ hM1_ge_θ
  have hM1_ge_prod : C1 * C2 * (dY / θ ^ (c - 1)) ≤ M1 := by
    have h1 : C2 * (C1 * (dY / θ ^ (c - 1))) ≤ C2 * M0 :=
      mul_le_mul_of_nonneg_left hM0 (by linarith)
    linarith
  have hcancel : θ ^ (g - s) * M1 ^ t ≤ K * dY := by
    have hMs : M1 ^ s = M1 ^ t * M1 ^ (g - c) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hMs] at hcomp
    have hpos : 0 < M1 ^ (g - c) := pow_pos hM1_pos (g - c)
    nlinarith
  have hM1_div_ge1 : 1 ≤ M1 / θ := (one_le_div hθ).2 hM1_ge_θ
  have hpow_ge1 : 1 ≤ (M1 / θ) ^ (t - 1) := one_le_pow₀ hM1_div_ge1
  have hdecomp : θ ^ (g - s) * M1 ^ t = θ ^ (c - 1) * M1 * (M1 / θ) ^ (t - 1) := by
    rw [div_pow]
    have hθ_ne : θ ^ (t - 1) ≠ 0 := (pow_pos hθ (t - 1)).ne'
    field_simp [hθ_ne]
    have h1 : θ ^ (g - s) * θ ^ (t - 1) = θ ^ (c - 1) := by
      rw [← pow_add]
      congr 1
      omega
    have h2 : M1 * M1 ^ (t - 1) = M1 ^ t := by
      rw [← pow_succ']
      congr 1
      omega
    calc
      θ ^ (g - s) * M1 ^ t * θ ^ (t - 1)
          = (θ ^ (g - s) * θ ^ (t - 1)) * M1 ^ t := by ring
      _ = θ ^ (c - 1) * (M1 * M1 ^ (t - 1)) := by rw [h1, h2]
      _ = θ ^ (c - 1) * M1 * M1 ^ (t - 1) := by ring
  have hlb1 : θ ^ (c - 1) * M1 ≤ θ ^ (g - s) * M1 ^ t := by
    rw [hdecomp]
    have hnonneg : 0 ≤ θ ^ (c - 1) * M1 := mul_nonneg hθ_c1_pos.le hM1_pos.le
    nlinarith
  have hlb2 : C1 * C2 * dY ≤ θ ^ (c - 1) * M1 := by
    have hmul := mul_le_mul_of_nonneg_left hM1_ge_prod hθ_c1_pos.le
    have heq : θ ^ (c - 1) * (C1 * C2 * (dY / θ ^ (c - 1))) = C1 * C2 * dY := by
      field_simp [hθ_c1_pos.ne']
    linarith
  have hstrict : K * dY < C1 * C2 * dY := mul_lt_mul_of_pos_right hK hdY_pos
  linarith

/-! ### Section 4.2: Artin-Ring Frobenius–Verschiebung Rank Core and Theorem B(i) -/

/-- **Lemma 4.3 (Step 2, eq. (26) — Saturated Split Injection Persists Under Arbitrary Base Change)**:
If an `O`-linear map `i : U →ₗ[O] M` admits an `O`-linear retraction `r : M →ₗ[O] U`
(`r.comp i = LinearMap.id`), then for ANY `O`-algebra `R` (including the possibly nonflat Frobenius
ring homomorphism `O → O / pO`), the tensored map `i ⊗ id_R : U ⊗[O] R →ₗ[O] M ⊗[O] R` is
injective. -/
theorem saturated_submodule_tensor_injective
    {O R U M : Type*} [CommRing O] [CommRing R] [Algebra O R]
    [AddCommGroup U] [Module O U] [AddCommGroup M] [Module O M]
    (i : U →ₗ[O] M) (r : M →ₗ[O] U) (hsplit : r.comp i = LinearMap.id) :
    Function.Injective (LinearMap.rTensor R i) := by
  have hleft : Function.LeftInverse (LinearMap.rTensor R r) (LinearMap.rTensor R i) := by
    intro x
    have hcomp : (LinearMap.rTensor R r).comp (LinearMap.rTensor R i) = LinearMap.id := by
      rw [← LinearMap.rTensor_comp, hsplit, LinearMap.rTensor_id]
    exact LinearMap.congr_fun hcomp x
  exact hleft.injective

/-- **Lemma 4.3 (Step 3, eq. (27) — Verschiebung Generator Compression)**:
If `h > 0` and `h * μ ≤ H`, then `μ ≤ H / h` in `ℕ` and `(μ : ℝ) ≤ (H : ℝ) / (h : ℝ)`. -/
theorem verschiebung_generator_compression {h μ H : ℕ} (hh : 0 < h) (hle : h * μ ≤ H) :
    μ ≤ H / h ∧ (μ : ℝ) ≤ (H : ℝ) / (h : ℝ) := by
  constructor
  · exact (Nat.le_div_iff_mul_le hh).2 (by simpa [Nat.mul_comm] using hle)
  · have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
    rw [le_div_iff₀ hhpos]
    have hle' : (h : ℝ) * (μ : ℝ) ≤ (H : ℝ) := by exact_mod_cast hle
    linarith

/-- **Lemma 4.3 (Step 3, eq. (27) — Residue-Field Direct-Sum Rank Compression)**:
Over a field `k` (representing `R / m` for a local Artin ring `R`), a finite-dimensional
`k`-vector space `W` satisfies `finrank_k (W^h) = h * finrank_k W`; hence if there exists a
`k`-linear injection `W^h ↪ k^ℓ`, then `h * finrank_k W ≤ ℓ`. -/
theorem finrank_direct_sum_mul
    {k W : Type*} [Field k] [AddCommGroup W] [Module k W] [Module.Finite k W]
    {h ℓ : ℕ} (f : (Fin h → W) →ₗ[k] (Fin ℓ → k)) (hf : Function.Injective f) :
    Module.finrank k (Fin h → W) = h * Module.finrank k W ∧
    h * Module.finrank k W ≤ ℓ := by
  have hdimW : Module.finrank k (Fin h → W) = h * Module.finrank k W := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hdimk : Module.finrank k (Fin ℓ → k) = ℓ := Module.finrank_fin_fun k
  have hle : Module.finrank k (Fin h → W) ≤ Module.finrank k (Fin ℓ → k) :=
    LinearMap.finrank_le_finrank_of_injective hf
  rw [hdimW, hdimk] at hle
  exact ⟨hdimW, hle⟩

/-- **Lemma 4.3 (Step 4, eq. (25) — Artin-Ring Ideal-Power Corank Bound)**:
Combining `h * H_{J̄}(m) ≤ H_W(pm + h)` with the Lemma 3.3(i) floor-division bound
`H_{J̄^t}(N) ≤ t^n * H_{J̄}(m)` (`m ≤ N / t`) and monotonicity of `H_W` gives
`h * H_{J̄^t}(N) ≤ t^n * H_W(pN + h)` and `H_{J̄^t}(N) ≤ t^{n+1} * H_W(pN + h) / h`. -/
theorem artin_ideal_power_corank {n p h N t : ℕ} (hh : 0 < h) (ht : 1 ≤ t)
    (H_W H_Jbar : ℕ → ℕ) (hmono : Monotone H_W)
    (hJbar : ∀ m : ℕ, h * H_Jbar m ≤ H_W (p * m + h))
    {H_Jbar_t m : ℕ} (hm : m ≤ N / t) (hfloor : H_Jbar_t ≤ t ^ n * H_Jbar m) :
    h * H_Jbar_t ≤ t ^ n * H_W (p * N + h) ∧
    (H_Jbar_t : ℝ) ≤ (t : ℝ) ^ (n + 1) * (H_W (p * N + h) : ℝ) / (h : ℝ) := by
  have hmN : m ≤ N := le_trans hm (Nat.div_le_self N t)
  have hW_mono : H_W (p * m + h) ≤ H_W (p * N + h) :=
    hmono (Nat.add_le_add_right (Nat.mul_le_mul_left p hmN) h)
  have hnat : h * H_Jbar_t ≤ t ^ n * H_W (p * N + h) := by
    calc
      h * H_Jbar_t ≤ h * (t ^ n * H_Jbar m) := Nat.mul_le_mul_left h hfloor
      _ = t ^ n * (h * H_Jbar m) := by ring
      _ ≤ t ^ n * H_W (p * m + h) := Nat.mul_le_mul_left (t ^ n) (hJbar m)
      _ ≤ t ^ n * H_W (p * N + h) := Nat.mul_le_mul_left (t ^ n) hW_mono
  refine ⟨hnat, ?_⟩
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hnat_r : (h : ℝ) * (H_Jbar_t : ℝ) ≤ (t : ℝ) ^ n * (H_W (p * N + h) : ℝ) := by
    exact_mod_cast hnat
  have hpow_le : (t : ℝ) ^ n ≤ (t : ℝ) ^ (n + 1) := by
    rw [pow_succ]
    have htn : (0 : ℝ) ≤ (t : ℝ) ^ n := by positivity
    nlinarith
  have hW_nonneg : (0 : ℝ) ≤ (H_W (p * N + h) : ℝ) := Nat.cast_nonneg _
  rw [le_div_iff₀ hhpos]
  calc
    (H_Jbar_t : ℝ) * (h : ℝ) = (h : ℝ) * (H_Jbar_t : ℝ) := by ring
    _ ≤ (t : ℝ) ^ n * (H_W (p * N + h) : ℝ) := hnat_r
    _ ≤ (t : ℝ) ^ (n + 1) * (H_W (p * N + h) : ℝ) :=
      mul_le_mul_of_nonneg_right hpow_le hW_nonneg

/-- **Theorem B(i), Lemma 2.2, Lemma 3.2, and Lemma 6.3(ii) (Determinant Error-Column Count)**:
For any subset `G : Finset (Fin R)` of low-rank columns with `2 * G.card ≤ R` and any permutation
`σ : Equiv.Perm (Fin R)`, the number of indices `i : Fin R` hitting error columns `σ i ∉ G` is
exactly `R - G.card`, which is at least `R / 2` (and satisfies `R ≤ 2 * count`). -/
theorem det_multilinear_low_rank_error_count {R : ℕ}
    (G : Finset (Fin R)) (hG : 2 * G.card ≤ R) (σ : Equiv.Perm (Fin R)) :
    (Finset.univ.filter (fun i : Fin R => σ i ∉ G)).card = R - G.card ∧
    R / 2 ≤ (Finset.univ.filter (fun i : Fin R => σ i ∉ G)).card ∧
    R ≤ 2 * (Finset.univ.filter (fun i : Fin R => σ i ∉ G)).card := by
  have hbij :
      (Finset.univ.filter (fun i : Fin R => σ i ∉ G)).card =
        (Finset.univ \ G).card := by
    refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [hi]
    · intro i₁ _ i₂ _ h
      exact σ.injective h
    · intro j hj
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hj
      refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
      simp [hj]
  have hcard : (Finset.univ \ G).card = R - G.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ G), Finset.card_univ, Fintype.card_fin]
  have heq : (Finset.univ.filter (fun i : Fin R => σ i ∉ G)).card = R - G.card :=
    hbij.trans hcard
  refine ⟨heq, ?_, ?_⟩ <;> omega

/-- **Theorem B(i) (Simple-Variety Bézout Iteration Exponent)**:
For `1 ≤ k ≤ g`, `1 + (g - k) / k = g / k`; if a degree sequence `D : Fin (g - k + 1) → ℝ` starts
at `D 0 ≤ δ` (`δ ≥ 1`) and multiplies by at most `C * δ ^ (1 / k)` (`C ≥ 1`) at each of the
`g - k` proper cuts, then `D (g - k) ≤ C ^ (g - k) * δ ^ (g / k)`. -/
theorem simple_variety_bezout_exponent {g k : ℕ} (hk : 1 ≤ k) (hkg : k ≤ g)
    {δ C : ℝ} (hδ : 1 ≤ δ) (hC : 1 ≤ C)
    (D : Fin (g - k + 1) → ℝ)
    (hD0 : D 0 ≤ δ)
    (hstep : ∀ i : Fin (g - k), D i.succ ≤ C * D i.castSucc * δ ^ ((1 : ℝ) / (k : ℝ))) :
    (1 : ℝ) + ((g - k : ℕ) : ℝ) / (k : ℝ) = (g : ℝ) / (k : ℝ) ∧
    D (Fin.last (g - k)) ≤ C ^ (g - k) * δ ^ ((g : ℝ) / (k : ℝ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hδpos : 0 < δ := by linarith
  have hCnonneg : 0 ≤ C := by linarith
  have hexp : (1 : ℝ) + ((g - k : ℕ) : ℝ) / (k : ℝ) = (g : ℝ) / (k : ℝ) := by
    rw [Nat.cast_sub hkg]
    field_simp [hkpos.ne']
    ring
  refine ⟨hexp, ?_⟩
  have hind : ∀ i : ℕ, (hi : i ≤ g - k) →
      D ⟨i, by omega⟩ ≤ C ^ i * δ ^ (1 + (i : ℝ) / (k : ℝ)) := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa using hD0
    | succ i ih =>
      intro hi
      have hi' : i ≤ g - k := by omega
      have hprev := ih hi'
      have hs := hstep ⟨i, by omega⟩
      have hcast : (⟨i, by omega⟩ : Fin (g - k)).castSucc = (⟨i, by omega⟩ : Fin (g - k + 1)) :=
        rfl
      have hsucc : (⟨i, by omega⟩ : Fin (g - k)).succ = (⟨i + 1, by omega⟩ : Fin (g - k + 1)) :=
        rfl
      rw [hcast, hsucc] at hs
      have hpow_nonneg : 0 ≤ δ ^ ((1 : ℝ) / (k : ℝ)) := (Real.rpow_pos_of_pos hδpos _).le
      have hmul : C * D ⟨i, by omega⟩ * δ ^ ((1 : ℝ) / (k : ℝ)) ≤
          C * (C ^ i * δ ^ (1 + (i : ℝ) / (k : ℝ))) * δ ^ ((1 : ℝ) / (k : ℝ)) := by
        have h1 : C * D ⟨i, by omega⟩ ≤ C * (C ^ i * δ ^ (1 + (i : ℝ) / (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hprev hCnonneg
        exact mul_le_mul_of_nonneg_right h1 hpow_nonneg
      have hrhs : C * (C ^ i * δ ^ (1 + (i : ℝ) / (k : ℝ))) * δ ^ ((1 : ℝ) / (k : ℝ)) =
          C ^ (i + 1) * δ ^ (1 + ((i + 1 : ℕ) : ℝ) / (k : ℝ)) := by
        have hδcomb :
            δ ^ (1 + (i : ℝ) / (k : ℝ)) * δ ^ ((1 : ℝ) / (k : ℝ)) =
              δ ^ (1 + ((i + 1 : ℕ) : ℝ) / (k : ℝ)) := by
          rw [← Real.rpow_add hδpos]
          congr 1
          push_cast
          field_simp [hkpos.ne']
          ring
        calc
          C * (C ^ i * δ ^ (1 + (i : ℝ) / (k : ℝ))) * δ ^ ((1 : ℝ) / (k : ℝ))
              = (C * C ^ i) * (δ ^ (1 + (i : ℝ) / (k : ℝ)) * δ ^ ((1 : ℝ) / (k : ℝ))) := by
                ring
          _ = C ^ (i + 1) * δ ^ (1 + ((i + 1 : ℕ) : ℝ) / (k : ℝ)) := by
                rw [← pow_succ', hδcomb]
      exact le_trans hs (le_trans hmul (le_of_eq hrhs))
  have hlast := hind (g - k) le_rfl
  rw [hexp] at hlast
  exact hlast

/-! ### Section 4.3: Division-Cover Quadratic Identity, Monodromy, and Index Lower Bound -/

/-- **Lemma 4.6 (eq. (34) — Quadratic Sum-Difference Identity)**:
In any commutative ring `R`, for any `b : ℕ` and `x : Fin b → R`,
`∑_{α < β} (x α - x β)^2 + (∑_α x α)^2 = b * ∑_α (x α)^2`.
This is the exact algebraic identity behind the numerical equivalence
`∑_{α < β} (p_α - p_β)^* L + Σ^* L ≡ b ∑_α p_α^* L` on `A^b`. -/
theorem quadratic_sum_diff_identity {R : Type*} [CommRing R] {b : ℕ} (x : Fin b → R) :
    (∑ α : Fin b, ∑ β : Fin b, if α < β then (x α - x β) ^ 2 else 0) +
      (∑ α : Fin b, x α) ^ 2 =
      (b : R) * ∑ α : Fin b, (x α) ^ 2 := by
  induction b with
  | zero =>
    simp
  | succ b ih =>
    let x' : Fin b → R := fun i => x i.castSucc
    let y : R := x (Fin.last b)
    have hih := ih x'
    have hsum_split : ∑ α : Fin (b + 1), x α = (∑ α : Fin b, x' α) + y :=
      Fin.sum_univ_castSucc x
    have hsq_split : ∑ α : Fin (b + 1), (x α) ^ 2 = (∑ α : Fin b, (x' α) ^ 2) + y ^ 2 :=
      Fin.sum_univ_castSucc (fun α => (x α) ^ 2)
    have hdouble_split :
        (∑ α : Fin (b + 1), ∑ β : Fin (b + 1), if α < β then (x α - x β) ^ 2 else 0) =
          (∑ α : Fin b, ∑ β : Fin b, if α < β then (x' α - x' β) ^ 2 else 0) +
            ∑ α : Fin b, (x' α - y) ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      have hlast_zero :
          (∑ β : Fin (b + 1), if Fin.last b < β then (x (Fin.last b) - x β) ^ 2 else 0) = 0 := by
        refine Finset.sum_eq_zero fun β _ => ?_
        have hnot : ¬ Fin.last b < β := not_lt_of_ge (Fin.le_last β)
        simp [hnot]
      rw [hlast_zero, add_zero]
      have hinner : ∀ α : Fin b,
          (∑ β : Fin (b + 1), if α.castSucc < β then (x α.castSucc - x β) ^ 2 else 0) =
            (∑ β : Fin b, if α < β then (x' α - x' β) ^ 2 else 0) + (x' α - y) ^ 2 := by
        intro α
        rw [Fin.sum_univ_castSucc]
        have hlt : α.castSucc < Fin.last b := Fin.castSucc_lt_last α
        simp only [hlt, ↓reduceIte, Fin.castSucc_lt_castSucc_iff]
        rfl
      simp_rw [hinner]
      rw [Finset.sum_add_distrib]
    have htail :
        ∑ α : Fin b, (x' α - y) ^ 2 =
          (∑ α : Fin b, (x' α) ^ 2) - 2 * y * (∑ α : Fin b, x' α) + (b : R) * y ^ 2 := by
      have hexp : ∀ α : Fin b, (x' α - y) ^ 2 = (x' α) ^ 2 - 2 * y * x' α + y ^ 2 := by
        intro α; ring
      simp_rw [hexp]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hdouble_split, hsum_split, hsq_split, htail, Nat.cast_succ]
    linear_combination hih

/-- The `b`-fold product homomorphism `(Fin b → Γ) →* A` induced by a homomorphism `φ : Γ →* A`
into an abelian group `A` (corresponding to `Σ_* : π_1(V_sm^b) → π_1(B)` in Lemma 4.6). -/
def abelianFoldHom {Γ A : Type*} [Group Γ] [CommGroup A] (φ : Γ →* A) (b : ℕ) :
    (Fin b → Γ) →* A where
  toFun g := ∏ i : Fin b, φ (g i)
  map_one' := by simp
  map_mul' g h := by
    simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib]

/-- **Lemma 4.6 (Abelian Monodromy Sum-Map Range and Surjectivity)**:
For any (possibly non-abelian) group `Γ`, abelian group `A`, homomorphism `φ : Γ →* A`, and
`b ≥ 1`, the image of the `b`-fold product map `Σ_*(g) = ∏_i φ(g_i)` equals `range φ`; in
particular, `Σ_*` is surjective if and only if `φ` is surjective. -/
theorem abelian_sum_map_surjective {Γ A : Type*} [Group Γ] [CommGroup A]
    (φ : Γ →* A) {b : ℕ} (hb : 1 ≤ b) :
    (abelianFoldHom φ b).range = φ.range ∧
    (Function.Surjective (abelianFoldHom φ b) ↔ Function.Surjective φ) := by
  classical
  have hrange : (abelianFoldHom φ b).range = φ.range := by
    apply le_antisymm
    · rintro a ⟨g, rfl⟩
      change (∏ i : Fin b, φ (g i)) ∈ φ.range
      exact Subgroup.prod_mem φ.range fun i _ => ⟨g i, rfl⟩
    · rintro a ⟨γ, rfl⟩
      let i0 : Fin b := ⟨0, by omega⟩
      refine ⟨fun i => if i = i0 then γ else 1, ?_⟩
      change (∏ i : Fin b, φ (if i = i0 then γ else 1)) = φ γ
      have hterm : ∀ i : Fin b, φ (if i = i0 then γ else 1) = if i = i0 then φ γ else 1 := by
        intro i
        split_ifs <;> simp
      simp_rw [hterm]
      simp
  refine ⟨hrange, ?_⟩
  rw [← MonoidHom.range_eq_top, ← MonoidHom.range_eq_top, hrange]

/-- **Lemma 4.6 (eq. (33) — Relative Division-Cover Index Lower Bound)**:
From `m^2 * θ ≤ C * (dB + Ω)`, `θ ≥ 1 / dB`, and `m ≥ C3 * dB` with `C * (C0 + 1) ≤ C3^2` and
`2 * C ≤ C3^2`, deduce both `C0 * dB ≤ Ω` and `(1 / (2 * C)) * (m^2 * θ) ≤ Ω`. -/
theorem division_cover_index_lower_bound {m θ dB Ω C C0 C3 : ℝ}
    (hdB : 0 < dB) (hθ_lb : 1 / dB ≤ θ) (hC : 0 < C) (_hC0 : 0 < C0) (hC3 : 0 < C3)
    (hm : C3 * dB ≤ m)
    (hupper : m ^ 2 * θ ≤ C * (dB + Ω))
    (hC3_C0 : C * (C0 + 1) ≤ C3 ^ 2)
    (hC3_half : 2 * C ≤ C3 ^ 2) :
    C0 * dB ≤ Ω ∧ (1 / (2 * C)) * (m ^ 2 * θ) ≤ Ω := by
  have hm2 : (C3 * dB) ^ 2 ≤ m ^ 2 := by
    have hnonneg : 0 ≤ C3 * dB := mul_nonneg hC3.le hdB.le
    nlinarith
  have hθ_nonneg : 0 ≤ θ := le_trans (by positivity) hθ_lb
  have hm2θ_lb : C3 ^ 2 * dB ≤ m ^ 2 * θ := by
    have h1 : (C3 * dB) ^ 2 * (1 / dB) ≤ m ^ 2 * θ :=
      mul_le_mul hm2 hθ_lb (by positivity) (by positivity)
    have heq : (C3 * dB) ^ 2 * (1 / dB) = C3 ^ 2 * dB := by
      field_simp [hdB.ne']
    linarith
  constructor
  · have hCΩ : C * (C0 * dB) ≤ C * Ω := by
      have h1 : C * (C0 + 1) * dB ≤ C3 ^ 2 * dB :=
        mul_le_mul_of_nonneg_right hC3_C0 hdB.le
      linarith
    exact le_of_mul_le_mul_left hCΩ hC
  · have hCdB : C * dB ≤ (1 / 2 : ℝ) * (m ^ 2 * θ) := by
      have h1 : 2 * C * dB ≤ C3 ^ 2 * dB :=
        mul_le_mul_of_nonneg_right hC3_half hdB.le
      linarith
    have hCΩ : (1 / 2 : ℝ) * (m ^ 2 * θ) ≤ C * Ω := by linarith
    have hmul : (1 / (2 * C)) * (m ^ 2 * θ) = ((1 / 2 : ℝ) * (m ^ 2 * θ)) / C := by
      field_simp [hC.ne']
    rw [hmul, div_le_iff₀ hC]
    linarith

/-! ### Section 4.4: Split-Product Tensor Basis, Multi-Piece Interpolation, Height Shifts, and Descent Tree -/

/-- **Lemma 4.7 (eq. (35) — Canonical Sup Norm `≤ 1` of `ℙ^1`-Monomials)**:
For any nonnegative reals `u, v` with `max u v > 0` and any `a ≤ 2 * n`,
`u ^ a * v ^ (2 * n - a) / (max u v) ^ (2 * n) ≤ 1`. -/
theorem p1_monomial_canonical_sup_norm_le_one {u v : ℝ} {n a : ℕ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hmax : 0 < max u v) (ha : a ≤ 2 * n) :
    u ^ a * v ^ (2 * n - a) / (max u v) ^ (2 * n) ≤ 1 := by
  have hden : 0 < (max u v) ^ (2 * n) := pow_pos hmax (2 * n)
  rw [div_le_one hden]
  have hu_le : u ^ a ≤ (max u v) ^ a := pow_le_pow_left₀ hu (le_max_left u v) a
  have hv_le : v ^ (2 * n - a) ≤ (max u v) ^ (2 * n - a) :=
    pow_le_pow_left₀ hv (le_max_right u v) (2 * n - a)
  calc
    u ^ a * v ^ (2 * n - a)
        ≤ (max u v) ^ a * (max u v) ^ (2 * n - a) :=
          mul_le_mul hu_le hv_le (pow_nonneg hv _) (pow_nonneg hmax.le _)
    _ = (max u v) ^ (a + (2 * n - a)) := (pow_add _ _ _).symm
    _ = (max u v) ^ (2 * n) := by congr 1; omega

/-- **Lemma 4.7 (eq. (35) — Canonical Sup Norm Attains `1` at `|u| = |v| = 1`)**:
At `u = v = 1`, every `ℙ^1`-monomial of degree `2 * n` has canonical norm equal to `1`. -/
theorem p1_monomial_canonical_sup_norm_eq_one {n a : ℕ} (_ha : a ≤ 2 * n) :
    (1 : ℝ) ^ a * (1 : ℝ) ^ (2 * n - a) / (max (1 : ℝ) 1) ^ (2 * n) = 1 := by
  simp

/-- **Lemma 4.8 (Multi-Piece Interpolation Identity `Q - ℓ R`)**:
Over any field `K`, if `ℓ x = 0`, `ℓ y ≠ 0` for all `y ∈ S`, and `R y = Q y / ℓ y` for all
`y ∈ S`, then `(Q - ℓ R)(x) = Q x` and `(Q - ℓ R)(y) = 0` for every `y ∈ S`. -/
theorem multi_piece_interpolation_identity {K α : Type*} [Field K]
    (Q ℓ R : α → K) (x : α) (S : Set α)
    (hℓx : ℓ x = 0)
    (hℓS : ∀ y ∈ S, ℓ y ≠ 0)
    (hRS : ∀ y ∈ S, R y = Q y / ℓ y) :
    Q x - ℓ x * R x = Q x ∧ ∀ y ∈ S, Q y - ℓ y * R y = 0 := by
  constructor
  · simp [hℓx]
  · intro y hy
    rw [hRS y hy, mul_div_cancel₀ _ (hℓS y hy), sub_self]

/-- **Lemma 4.10 (Abelian Height Translation Shift via Parallelogram Law)**:
If `h : G → ℝ` is nonnegative and satisfies the parallelogram law
`h (x + y) + h (x - y) = 2 * h x + 2 * h y`, then `h x ≤ η` and `h x₀ ≤ η` imply
`h (x - x₀) ≤ 4 * η`. -/
theorem parallelogram_height_shift {G : Type*} [AddGroup G] (h : G → ℝ)
    (hnonneg : ∀ x, 0 ≤ h x)
    (hpara : ∀ x y, h (x + y) + h (x - y) = 2 * h x + 2 * h y)
    {x x₀ : G} {η : ℝ} (hx : h x ≤ η) (hx₀ : h x₀ ≤ η) :
    h (x - x₀) ≤ 4 * η := by
  have h1 := hpara x x₀
  have h2 := hnonneg (x + x₀)
  linarith

/-- **Lemma 4.10 (Toric Height Translation Shift via Triangle Inequality)**:
If `h : G → ℝ` is subadditive (`h (x + y) ≤ h x + h y`) and symmetric (`h (-x) = h x`), then
`h x ≤ η` and `h x₀ ≤ η` imply `h (x - x₀) ≤ 2 * η`. -/
theorem toric_triangle_height_shift {G : Type*} [AddGroup G] (h : G → ℝ)
    (hadd : ∀ x y, h (x + y) ≤ h x + h y)
    (hneg : ∀ x, h (-x) = h x)
    {x x₀ : G} {η : ℝ} (hx : h x ≤ η) (hx₀ : h x₀ ≤ η) :
    h (x - x₀) ≤ 2 * η := by
  rw [sub_eq_add_neg]
  have htri := hadd x (-x₀)
  rw [hneg x₀] at htri
  linarith

/-- A finite rooted dimension-descent tree from Theorem B(iii), whose nodes record the dimension `s`
and degree/intersection weight `w` of an irreducible component. -/
inductive DescentTree : Type where
  | leaf (s : ℕ) (w : ℝ) : DescentTree
  | branch (s : ℕ) (w : ℝ) (children : List DescentTree) : DescentTree

/-- Dimension of the root component of a `DescentTree`. -/
def DescentTree.dim : DescentTree → ℕ
  | .leaf s _ => s
  | .branch s _ _ => s

/-- Degree/intersection weight of the root component of a `DescentTree`. -/
def DescentTree.weight : DescentTree → ℝ
  | .leaf _ w => w
  | .branch _ w _ => w

/-- Total weight of all terminal (leaf) components of exact dimension `t` in a `DescentTree`. -/
def DescentTree.leafWeightSum : DescentTree → ℕ → ℝ
  | .leaf s w, t => if s = t then w else 0
  | .branch _ _ children, t => (children.map (fun c => c.leafWeightSum t)).sum

/-- Validity of a `DescentTree` with uniform cut parameter `M`: every node has nonnegative weight,
every child has strictly smaller dimension than its parent, and for every child dimension `r < s`,
the total weight of children of dimension `r` is at most `M ^ (s - r) * w` (eq. (39)). -/
def DescentTree.Valid (M : ℝ) : DescentTree → Prop
  | .leaf _ w => 0 ≤ w
  | .branch s w children =>
      0 ≤ w ∧
      (∀ c ∈ children, c.Valid M ∧ c.dim < s) ∧
      (∀ r : ℕ, r < s →
        ((children.filter (fun c => c.dim == r)).map DescentTree.weight).sum ≤
          M ^ (s - r) * w)

private lemma leafWeightSum_eq_zero_of_lt {M : ℝ} (T : DescentTree) (hT : T.Valid M)
    (t : ℕ) (ht : T.dim < t) : T.leafWeightSum t = 0 := by
  match T with
  | .leaf s w =>
    simp only [DescentTree.dim] at ht
    simp only [DescentTree.leafWeightSum]
    have hne : s ≠ t := by omega
    simp [hne]
  | .branch s w children =>
    simp only [DescentTree.dim] at ht
    simp only [DescentTree.Valid] at hT
    rcases hT with ⟨_, hchildren, _⟩
    simp only [DescentTree.leafWeightSum]
    refine List.sum_eq_zero ?_
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨c, hc, rfl⟩
    obtain ⟨hcV, hcdim⟩ := hchildren c hc
    exact leafWeightSum_eq_zero_of_lt c hcV t (lt_trans hcdim ht)

private lemma list_sum_partition_by_dim {s : ℕ} (children : List DescentTree)
    (hdim : ∀ c ∈ children, c.dim < s) (f : DescentTree → ℝ) :
    (children.map f).sum =
      ∑ r ∈ Finset.range s, ((children.filter (fun c => c.dim == r)).map f).sum := by
  induction children with
  | nil =>
    simp
  | cons c cs ih =>
    have hc_lt : c.dim < s := hdim c (by simp)
    have hcs : ∀ c' ∈ cs, c'.dim < s := fun c' hc' => hdim c' (by simp [hc'])
    simp only [List.map_cons, List.sum_cons, ih hcs]
    have hfilt : ∀ r ∈ Finset.range s,
        (((c :: cs).filter (fun d => d.dim == r)).map f).sum =
          (if c.dim = r then f c else 0) +
            ((cs.filter (fun d => d.dim == r)).map f).sum := by
      intro r _
      by_cases hcr : c.dim = r
      · simp [hcr]
      · simp [hcr]
    rw [Finset.sum_congr rfl hfilt, Finset.sum_add_distrib]
    have hite : (∑ r ∈ Finset.range s, if c.dim = r then f c else 0) = f c := by
      simp [Finset.mem_range.2 hc_lt]
    rw [hite]

private lemma sum_two_pow_lt (m : ℕ) :
    ∑ k ∈ Finset.range m, (2 : ℝ) ^ k ≤ (2 : ℝ) ^ m := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

/-- **Theorem B(iii) (Inductive Degree Accumulation Along the Dimension-Descent Tree)**:
For any valid `DescentTree` `T` with uniform cut parameter `M ≥ 0` and any target terminal
dimension `t ≤ T.dim`, the total weight of all terminal components of dimension `t` satisfies
`T.leafWeightSum t ≤ 2 ^ (T.dim - t) * M ^ (T.dim - t) * T.weight`. -/
theorem dimension_descent_tree_bound {M : ℝ} (hM : 0 ≤ M)
    (T : DescentTree) (hT : T.Valid M) (t : ℕ) (ht : t ≤ T.dim) :
    T.leafWeightSum t ≤ (2 : ℝ) ^ (T.dim - t) * M ^ (T.dim - t) * T.weight := by
  match T with
  | .leaf s w =>
    simp only [DescentTree.dim, DescentTree.weight, DescentTree.leafWeightSum] at ht ⊢
    simp only [DescentTree.Valid] at hT
    by_cases hst : s = t
    · subst hst
      simp
    · simp only [hst, ↓reduceIte]
      positivity
  | .branch s w children =>
    simp only [DescentTree.dim, DescentTree.weight] at ht ⊢
    simp only [DescentTree.Valid] at hT
    rcases hT with ⟨hw, hchildren, hdeg⟩
    by_cases hst : s = t
    · subst hst
      have hzero : (DescentTree.branch s w children).leafWeightSum s = 0 := by
        simp only [DescentTree.leafWeightSum]
        refine List.sum_eq_zero ?_
        intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨c, hc, rfl⟩
        obtain ⟨hcV, hcdim⟩ := hchildren c hc
        exact leafWeightSum_eq_zero_of_lt c hcV s hcdim
      rw [hzero]
      simp [hw]
    · have hts : t < s := by omega
      simp only [DescentTree.leafWeightSum]
      rw [list_sum_partition_by_dim children (fun c hc => (hchildren c hc).2)]
      have hterm_le : ∀ r ∈ Finset.range s,
          ((children.filter (fun c => c.dim == r)).map (fun c => c.leafWeightSum t)).sum ≤
            if t ≤ r then (2 : ℝ) ^ (r - t) * M ^ (s - t) * w else 0 := by
        intro r hr
        have hrs : r < s := Finset.mem_range.1 hr
        by_cases htr : t ≤ r
        · simp only [htr, ↓reduceIte]
          have heach : ∀ c ∈ children.filter (fun c => c.dim == r),
              c.leafWeightSum t ≤ (2 : ℝ) ^ (r - t) * M ^ (r - t) * c.weight := by
            intro c hc
            rw [List.mem_filter] at hc
            rcases hc with ⟨hc_mem, hc_eq⟩
            have hcr : c.dim = r := by simpa using hc_eq
            obtain ⟨hcV, _⟩ := hchildren c hc_mem
            have hrec := dimension_descent_tree_bound hM c hcV t (by omega)
            rwa [hcr] at hrec
          have hlist_le :
              ((children.filter (fun c => c.dim == r)).map (fun c => c.leafWeightSum t)).sum ≤
                (2 : ℝ) ^ (r - t) * M ^ (r - t) *
                  ((children.filter (fun c => c.dim == r)).map DescentTree.weight).sum := by
            have hgen : ∀ l : List DescentTree,
                (∀ c ∈ l, c.leafWeightSum t ≤ (2 : ℝ) ^ (r - t) * M ^ (r - t) * c.weight) →
                (l.map (fun c => c.leafWeightSum t)).sum ≤
                  (2 : ℝ) ^ (r - t) * M ^ (r - t) * (l.map DescentTree.weight).sum := by
              intro l hl
              induction l with
              | nil => simp
              | cons c cs ih =>
                simp only [List.map_cons, List.sum_cons]
                have h1 := hl c (by simp)
                have h2 := ih (fun c' hc' => hl c' (by simp [hc']))
                linarith
            exact hgen _ heach
          have hdeg_r := hdeg r hrs
          have hfac_nonneg : 0 ≤ (2 : ℝ) ^ (r - t) * M ^ (r - t) := by positivity
          calc
            ((children.filter (fun c => c.dim == r)).map (fun c => c.leafWeightSum t)).sum
                ≤ (2 : ℝ) ^ (r - t) * M ^ (r - t) *
                    ((children.filter (fun c => c.dim == r)).map DescentTree.weight).sum :=
                  hlist_le
            _ ≤ (2 : ℝ) ^ (r - t) * M ^ (r - t) * (M ^ (s - r) * w) :=
                  mul_le_mul_of_nonneg_left hdeg_r hfac_nonneg
            _ = (2 : ℝ) ^ (r - t) * (M ^ (r - t) * M ^ (s - r)) * w := by ring
            _ = (2 : ℝ) ^ (r - t) * M ^ (s - t) * w := by
                  rw [← pow_add]
                  have hexp : (r - t) + (s - r) = s - t := by omega
                  rw [hexp]
        · simp only [htr, ↓reduceIte]
          have hzero :
              ((children.filter (fun c => c.dim == r)).map (fun c => c.leafWeightSum t)).sum = 0 := by
            refine List.sum_eq_zero ?_
            intro x hx
            rw [List.mem_map] at hx
            rcases hx with ⟨c, hc, rfl⟩
            rw [List.mem_filter] at hc
            rcases hc with ⟨hc_mem, hc_eq⟩
            have hcr : c.dim = r := by simpa using hc_eq
            obtain ⟨hcV, _⟩ := hchildren c hc_mem
            exact leafWeightSum_eq_zero_of_lt c hcV t (by omega)
          linarith
      have hsum1 := Finset.sum_le_sum hterm_le
      have hshift :
          (∑ r ∈ Finset.range s, if t ≤ r then (2 : ℝ) ^ (r - t) * M ^ (s - t) * w else 0) =
            (∑ k ∈ Finset.range (s - t), (2 : ℝ) ^ k) * (M ^ (s - t) * w) := by
        rw [Finset.sum_mul]
        have hfilter :
            (∑ r ∈ Finset.range s, if t ≤ r then (2 : ℝ) ^ (r - t) * M ^ (s - t) * w else 0) =
              ∑ r ∈ (Finset.range s).filter (fun r => t ≤ r),
                (2 : ℝ) ^ (r - t) * (M ^ (s - t) * w) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun r _ => ?_
          split_ifs <;> ring
        rw [hfilter]
        refine Finset.sum_bij (fun r _ => r - t) ?_ ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_range] at hr
          exact Finset.mem_range.2 (by omega)
        · intro r₁ hr₁ r₂ hr₂ h
          simp only [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
          omega
        · intro k hk
          rw [Finset.mem_range] at hk
          refine ⟨t + k, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        · intro r _
          rfl
      rw [hshift] at hsum1
      have hMw_nonneg : 0 ≤ M ^ (s - t) * w := by positivity
      have h2bound := mul_le_mul_of_nonneg_right (sum_two_pow_lt (s - t)) hMw_nonneg
      linarith

end FrobeniusRankBogomolovLehmer
