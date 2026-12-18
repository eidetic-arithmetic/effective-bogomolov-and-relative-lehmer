import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Maximal Squared-Difference Configurations and Stabilizer Reductions

Unconditional machine-checked theorems corresponding to Section 8, Section 6.1, and the
Theorem E / Theorem F reductions of the manuscript
(*Frobenius Rank, Effective Bogomolov, Obstruction-Index Lehmer, and Relative Elliptic Heights*):

- `pairEnergy`, `pairEnergy_eq_half_sum`: squared-distance energy functional
  `E(y) = ∑_{i < j} ‖y_i - y_j‖^2` on `V^m` (Section 8.1).
- `swap_energy_identity`: exact swap identity
  `(E(ỹ) + E(ỹ')) - (E(y) + E(y')) = 2 ∑_{j ≠ i} Re ⟨y'_i - y_i, y'_j - y_j⟩`
  over any real or complex inner product space (Lemma 8.1(i)).
- `extremal_tuple_cone_inequality` and `extremal_tuple_cone_inequality_on_set`:
  the cone inequality `‖∑_i (y'_i - y_i)‖^2 ≤ ∑_i ‖y'_i - y_i‖^2` for any two maximizing tuples
  (Lemma 8.1(i), eq. (62)).
- `extremal_tuple_difference_injective`: `∂(y) = ∂(y') ⇒ y = y'` for maximizing tuples with
  `m ≥ 2` (Lemma 8.1(i)).
- `cone_line_annihilates_vector`: a line `a` violating the cone inequality forces `v = 0` from
  `u_j = a_j • v` in the cone (Lemma 8.1(ii), eq. (62)–(63)).
- `maximal_incidence_cancel_torsion`: exact cancellation `(U / T')^s * (T')^s = U^s`
  (Lemma 8.2 and Section 9.3, eq. (64) and (69)).
- `stabilizer_reduction_bound`: reduction of Theorem E(ii) to trivial `p`-primary stabilizer
  (Section 8.3).
- `gm_cyclic_cancellation`: specialization of Theorem E(ii) to Theorem E(i) for `B = 𝔾_m`
  (Section 8.3).
- `elliptic_elementary_divisor_reduction`: reduction of Theorem F to cyclic `p`-primary stabilizer
  (Section 9.3).
- `intermediate_field_descent_E`: monotonicity of the Theorem E(ii) bound under intermediate fields
  `K(A_tors) ⊆ F_0 ⊆ F` (Section 6.1).
-/

namespace FrobeniusRankBogomolovLehmer

open Finset BigOperators
open scoped RealInnerProductSpace InnerProductSpace

section ExtremalConfigurations

/-- **Section 8.1 (Squared-Distance Energy Functional)**:
For a tuple `y : Fin m → V`, `pairEnergy y = ∑_{i < j} ‖y i - y j‖ ^ 2`. -/
def pairEnergy {V : Type*} [NormedAddCommGroup V] {m : ℕ} (y : Fin m → V) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, if i < j then ‖y i - y j‖ ^ 2 else 0

/-- **Section 8.1**: `pairEnergy y` equals half the full double sum `∑_i ∑_j ‖y i - y j‖ ^ 2`. -/
theorem pairEnergy_eq_half_sum {V : Type*} [NormedAddCommGroup V] {m : ℕ} (y : Fin m → V) :
    pairEnergy y = (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, ‖y i - y j‖ ^ 2 := by
  have hsplit : ∀ i j : Fin m,
      ‖y i - y j‖ ^ 2 =
        (if i < j then ‖y i - y j‖ ^ 2 else 0) +
        (if j < i then ‖y i - y j‖ ^ 2 else 0) := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hnot : ¬ j < i := not_lt_of_gt hij
      simp [hij, hnot]
    · simp
    · have hnot : ¬ i < j := not_lt_of_gt hji
      simp [hji, hnot]
  have hdouble :
      (∑ i : Fin m, ∑ j : Fin m, ‖y i - y j‖ ^ 2) =
        pairEnergy y + ∑ i : Fin m, ∑ j : Fin m, if j < i then ‖y i - y j‖ ^ 2 else 0 := by
    unfold pairEnergy
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => hsplit i j
  have hsymm :
      (∑ i : Fin m, ∑ j : Fin m, if j < i then ‖y i - y j‖ ^ 2 else 0) = pairEnergy y := by
    unfold pairEnergy
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j
    · simp [h, norm_sub_rev]
    · simp [h]
  rw [hdouble, hsymm]
  ring

/-- Four-term inner product identity behind Lemma 8.1(i):
`‖y'_i - y_j‖^2 + ‖y_i - y'_j‖^2 - ‖y_i - y_j‖^2 - ‖y'_i - y'_j‖^2 = 2 Re ⟨y'_i - y_i, y'_j - y_j⟩`. -/
private lemma four_point_norm_sq_identity {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] (a a' b b' : V) :
    ‖a' - b‖ ^ 2 + ‖a - b'‖ ^ 2 - ‖a - b‖ ^ 2 - ‖a' - b'‖ ^ 2 =
      2 * RCLike.re (inner 𝕜 (a' - a) (b' - b)) := by
  rw [norm_sub_sq (𝕜 := 𝕜) a' b, norm_sub_sq (𝕜 := 𝕜) a b',
    norm_sub_sq (𝕜 := 𝕜) a b, norm_sub_sq (𝕜 := 𝕜) a' b']
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [map_sub]
  ring

/-- **Lemma 8.1(i) (Swap Energy Identity over any Real or Complex Inner Product Space)**:
Swapping the `i`-th coordinates of two tuples `y, y' : Fin m → V` changes their total energy by
`(E(update y i (y' i)) + E(update y' i (y i))) - (E(y) + E(y')) =
  2 * ∑ j ∈ Finset.univ.erase i, Re ⟨y' i - y i, y' j - y j⟩`. -/
theorem swap_energy_identity {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] {m : ℕ} (y y' : Fin m → V) (i : Fin m) :
    (pairEnergy (Function.update y i (y' i)) + pairEnergy (Function.update y' i (y i))) -
      (pairEnergy y + pairEnergy y') =
      2 * ∑ j ∈ Finset.univ.erase i, RCLike.re (inner 𝕜 (y' i - y i) (y' j - y j)) := by
  let z := Function.update y i (y' i)
  let z' := Function.update y' i (y i)
  change (pairEnergy z + pairEnergy z') - (pairEnergy y + pairEnergy y') = _
  rw [pairEnergy_eq_half_sum z, pairEnergy_eq_half_sum z',
    pairEnergy_eq_half_sum y, pairEnergy_eq_half_sum y']
  have hcombine :
      ((1 / 2 : ℝ) * ∑ a : Fin m, ∑ b : Fin m, ‖z a - z b‖ ^ 2 +
       (1 / 2 : ℝ) * ∑ a : Fin m, ∑ b : Fin m, ‖z' a - z' b‖ ^ 2) -
      ((1 / 2 : ℝ) * ∑ a : Fin m, ∑ b : Fin m, ‖y a - y b‖ ^ 2 +
       (1 / 2 : ℝ) * ∑ a : Fin m, ∑ b : Fin m, ‖y' a - y' b‖ ^ 2) =
      (1 / 2 : ℝ) * ∑ a : Fin m, ∑ b : Fin m,
        (‖z a - z b‖ ^ 2 + ‖z' a - z' b‖ ^ 2 - ‖y a - y b‖ ^ 2 - ‖y' a - y' b‖ ^ 2) := by
    have h1 :
        (∑ a : Fin m, ∑ b : Fin m,
          (‖z a - z b‖ ^ 2 + ‖z' a - z' b‖ ^ 2 - ‖y a - y b‖ ^ 2 - ‖y' a - y' b‖ ^ 2)) =
        (∑ a : Fin m, ∑ b : Fin m, ‖z a - z b‖ ^ 2) +
        (∑ a : Fin m, ∑ b : Fin m, ‖z' a - z' b‖ ^ 2) -
        (∑ a : Fin m, ∑ b : Fin m, ‖y a - y b‖ ^ 2) -
        (∑ a : Fin m, ∑ b : Fin m, ‖y' a - y' b‖ ^ 2) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h1]
    ring
  rw [hcombine]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrow_i :
      (∑ b : Fin m,
        (‖z i - z b‖ ^ 2 + ‖z' i - z' b‖ ^ 2 - ‖y i - y b‖ ^ 2 - ‖y' i - y' b‖ ^ 2)) =
      2 * ∑ j ∈ Finset.univ.erase i, RCLike.re (inner 𝕜 (y' i - y i) (y' j - y j)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, zero_add]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp only [z, z', Function.update_self, Function.update_of_ne hji]
    exact four_point_norm_sq_identity (𝕜 := 𝕜) (y i) (y' i) (y j) (y' j)
  have hother :
      (∑ a ∈ Finset.univ.erase i, ∑ b : Fin m,
        (‖z a - z b‖ ^ 2 + ‖z' a - z' b‖ ^ 2 - ‖y a - y b‖ ^ 2 - ‖y' a - y' b‖ ^ 2)) =
      2 * ∑ j ∈ Finset.univ.erase i, RCLike.re (inner 𝕜 (y' i - y i) (y' j - y j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hai : a ≠ i := Finset.ne_of_mem_erase ha
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest :
        (∑ b ∈ Finset.univ.erase i,
          (‖z a - z b‖ ^ 2 + ‖z' a - z' b‖ ^ 2 - ‖y a - y b‖ ^ 2 - ‖y' a - y' b‖ ^ 2)) = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      have hbi : b ≠ i := Finset.ne_of_mem_erase hb
      simp only [z, z', Function.update_of_ne hai, Function.update_of_ne hbi]
      ring
    rw [hrest, add_zero]
    simp only [z, z', Function.update_self, Function.update_of_ne hai]
    rw [norm_sub_rev (y a) (y' i), norm_sub_rev (y' a) (y i),
      norm_sub_rev (y a) (y i), norm_sub_rev (y' a) (y' i)]
    exact four_point_norm_sq_identity (𝕜 := 𝕜) (y i) (y' i) (y a) (y' a)
  rw [hrow_i, hother]
  ring

/-- **Lemma 8.1(i) (Cone Inequality, eq. (62))**:
If two tuples `y, y' : Fin m → V` in a real or complex inner product space cannot increase their
total energy under any single-coordinate swap (in particular, if both maximize `pairEnergy` on
`U^m`), then `‖∑ i, (y' i - y i)‖ ^ 2 ≤ ∑ i, ‖y' i - y i‖ ^ 2`. -/
theorem extremal_tuple_cone_inequality {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] {m : ℕ} (y y' : Fin m → V)
    (hswap : ∀ i : Fin m,
      pairEnergy (Function.update y i (y' i)) + pairEnergy (Function.update y' i (y i)) ≤
        pairEnergy y + pairEnergy y') :
    ‖∑ i : Fin m, (y' i - y i)‖ ^ 2 ≤ ∑ i : Fin m, ‖y' i - y i‖ ^ 2 := by
  let u : Fin m → V := fun i => y' i - y i
  have hoff_le : ∀ i : Fin m,
      ∑ j ∈ Finset.univ.erase i, RCLike.re (inner 𝕜 (u i) (u j)) ≤ 0 := by
    intro i
    have hid := swap_energy_identity (𝕜 := 𝕜) y y' i
    have hle := hswap i
    linarith
  have hoff_sum : ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, RCLike.re (inner 𝕜 (u i) (u j)) ≤ 0 :=
    Finset.sum_nonpos (fun i _ => hoff_le i)
  have hnorm_expand :
      ‖∑ i : Fin m, u i‖ ^ 2 =
        (∑ i : Fin m, ‖u i‖ ^ 2) +
        ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, RCLike.re (inner 𝕜 (u i) (u j)) := by
    have h1 : ‖∑ i : Fin m, u i‖ ^ 2 = RCLike.re (inner 𝕜 (∑ i : Fin m, u i) (∑ j : Fin m, u j)) := by
      rw [inner_self_eq_norm_sq]
    rw [h1, sum_inner]
    simp only [inner_sum, map_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), inner_self_eq_norm_sq]
  change ‖∑ i : Fin m, u i‖ ^ 2 ≤ ∑ i : Fin m, ‖u i‖ ^ 2
  linarith

/-- **Lemma 8.1(i) (Cone Inequality for Maximizers on `U^m`, eq. (62))**:
Direct formulation for tuples `y, y'` maximizing `pairEnergy` over `U^m`. -/
theorem extremal_tuple_cone_inequality_on_set {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] {m : ℕ} (U : Set V) (y y' : Fin m → V)
    (hyU : ∀ i, y i ∈ U) (hy'U : ∀ i, y' i ∈ U)
    (hy_max : ∀ z : Fin m → V, (∀ i, z i ∈ U) → pairEnergy z ≤ pairEnergy y)
    (hy'_max : ∀ z : Fin m → V, (∀ i, z i ∈ U) → pairEnergy z ≤ pairEnergy y') :
    ‖∑ i : Fin m, (y' i - y i)‖ ^ 2 ≤ ∑ i : Fin m, ‖y' i - y i‖ ^ 2 := by
  refine extremal_tuple_cone_inequality (𝕜 := 𝕜) y y' (fun i => ?_)
  have hz1 : ∀ j, Function.update y i (y' i) j ∈ U := by
    intro j
    by_cases h : j = i
    · subst h; simp [hy'U]
    · simp [Function.update_of_ne h, hyU]
  have hz2 : ∀ j, Function.update y' i (y i) j ∈ U := by
    intro j
    by_cases h : j = i
    · subst h; simp [hyU]
    · simp [Function.update_of_ne h, hy'U]
  exact add_le_add (hy_max _ hz1) (hy'_max _ hz2)

/-- **Lemma 8.1(i) (Difference Map Injectivity on Maximizing Tuples)**:
For `m ≥ 2`, if two tuples `y, y' : Fin m → V` maximize `pairEnergy` on `U^m` and have the same
difference tuple `y' j - y' 0 = y j - y 0` for all `j`, then `y' = y`. -/
theorem extremal_tuple_difference_injective {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] {m : ℕ} (hm : 2 ≤ m) (U : Set V) (y y' : Fin m → V)
    (hyU : ∀ i, y i ∈ U) (hy'U : ∀ i, y' i ∈ U)
    (hy_max : ∀ z : Fin m → V, (∀ i, z i ∈ U) → pairEnergy z ≤ pairEnergy y)
    (hy'_max : ∀ z : Fin m → V, (∀ i, z i ∈ U) → pairEnergy z ≤ pairEnergy y')
    (hdiff : ∀ j : Fin m, y' j - y' ⟨0, by omega⟩ = y j - y ⟨0, by omega⟩) :
    y' = y := by
  have hcone := extremal_tuple_cone_inequality_on_set (𝕜 := 𝕜) U y y' hyU hy'U hy_max hy'_max
  set u : V := y' ⟨0, by omega⟩ - y ⟨0, by omega⟩
  have hconst : ∀ j : Fin m, y' j - y j = u := by
    intro j
    have hj := hdiff j
    have h1 : y' j - y j = (y' j - y' ⟨0, by omega⟩) - (y j - y ⟨0, by omega⟩) + u := by
      simp only [u]; abel
    rw [h1, hj, sub_self, zero_add]
  have hsum : ∑ i : Fin m, (y' i - y i) = (m : ℕ) • u := by
    simp [hconst]
  have hnorm_lhs : ‖∑ i : Fin m, (y' i - y i)‖ ^ 2 = (m : ℝ) ^ 2 * ‖u‖ ^ 2 := by
    rw [hsum, ← Nat.cast_smul_eq_nsmul 𝕜, norm_smul, norm_natCast, mul_pow]
  have hnorm_rhs : ∑ i : Fin m, ‖y' i - y i‖ ^ 2 = (m : ℝ) * ‖u‖ ^ 2 := by
    simp [hconst]
  rw [hnorm_lhs, hnorm_rhs] at hcone
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hdiff_pos : (0 : ℝ) < (m : ℝ) ^ 2 - (m : ℝ) := by nlinarith
  have hu_sq : ‖u‖ ^ 2 = 0 := by
    have hle : ((m : ℝ) ^ 2 - (m : ℝ)) * ‖u‖ ^ 2 ≤ 0 := by linarith
    have hge : 0 ≤ ((m : ℝ) ^ 2 - (m : ℝ)) * ‖u‖ ^ 2 := mul_nonneg hdiff_pos.le (sq_nonneg _)
    have hzero : ((m : ℝ) ^ 2 - (m : ℝ)) * ‖u‖ ^ 2 = 0 := le_antisymm hle hge
    exact (mul_eq_zero.mp hzero).resolve_left hdiff_pos.ne'
  have hu0 : u = 0 := by
    have hnorm0 : ‖u‖ = 0 := sq_eq_zero_iff.mp hu_sq
    exact norm_eq_zero.mp hnorm0
  ext j
  have hj := hconst j
  rw [hu0] at hj
  exact sub_eq_zero.mp hj

/-- **Lemma 8.1(ii) (Cone-Violating Line Annihilates Vector, eq. (62)–(63))**:
If a scalar vector `a : Fin m → 𝕜` satisfies `∑ j, ‖a j‖ ^ 2 < ‖∑ j, a j‖ ^ 2` and `v : V`
satisfies the cone inequality `‖∑ j, a j • v‖ ^ 2 ≤ ∑ j, ‖a j • v‖ ^ 2`, then `v = 0`. -/
theorem cone_line_annihilates_vector {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] {m : ℕ} (a : Fin m → 𝕜) (v : V)
    (hline : ∑ j : Fin m, ‖a j‖ ^ 2 < ‖∑ j : Fin m, a j‖ ^ 2)
    (hcone : ‖∑ j : Fin m, a j • v‖ ^ 2 ≤ ∑ j : Fin m, ‖a j • v‖ ^ 2) :
    v = 0 := by
  have hlhs : ‖∑ j : Fin m, a j • v‖ ^ 2 = ‖∑ j : Fin m, a j‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [← Finset.sum_smul, norm_smul, mul_pow]
  have hrhs : ∑ j : Fin m, ‖a j • v‖ ^ 2 = (∑ j : Fin m, ‖a j‖ ^ 2) * ‖v‖ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_smul, mul_pow]
  rw [hlhs, hrhs] at hcone
  have hpos : 0 < ‖∑ j : Fin m, a j‖ ^ 2 - ∑ j : Fin m, ‖a j‖ ^ 2 := sub_pos.mpr hline
  have hle : (‖∑ j : Fin m, a j‖ ^ 2 - ∑ j : Fin m, ‖a j‖ ^ 2) * ‖v‖ ^ 2 ≤ 0 := by linarith
  have hge : 0 ≤ (‖∑ j : Fin m, a j‖ ^ 2 - ∑ j : Fin m, ‖a j‖ ^ 2) * ‖v‖ ^ 2 :=
    mul_nonneg hpos.le (sq_nonneg _)
  have hv_sq : ‖v‖ ^ 2 = 0 :=
    (mul_eq_zero.mp (le_antisymm hle hge)).resolve_left hpos.ne'
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hv_sq)

end ExtremalConfigurations

section StabilizerAndFieldReductions

/-- **Lemma 8.2 and Section 9.3 (eq. (64) & (69) — Torsion Fiber Cancellation)**:
For `T' > 0`, `(U / T') ^ s * (T') ^ s = U ^ s`. -/
theorem maximal_incidence_cancel_torsion {U T' : ℝ} (hT' : 0 < T') (s : ℕ) :
    (U / T') ^ s * T' ^ s = U ^ s := by
  rw [← mul_pow, div_mul_cancel₀ U hT'.ne']

/-- **Theorem E(ii) (Section 8.3 — Stabilizer Reduction Bound)**:
From the trivial-stabilizer bound `m_p^w * h ≥ c * (D / |T|)^{-1/g - ε}` with `|T| ≥ 1`, deduce
`h ≥ c * D^{-1/g - ε} * |T|^{1/g} / m_p^w`. -/
theorem stabilizer_reduction_bound {g w : ℕ} (_hg : 1 ≤ g)
    {h D T mp c ε : ℝ} (hD : 0 < D) (hT : 1 ≤ T) (hmp : 0 < mp) (hc : 0 < c) (hε : 0 < ε)
    (hbound : c * (D / T) ^ (-(1 / (g : ℝ) + ε)) ≤ mp ^ w * h) :
    c * D ^ (-(1 / (g : ℝ) + ε)) * T ^ (1 / (g : ℝ)) / mp ^ w ≤ h := by
  have hTpos : 0 < T := by linarith
  have hmpw : 0 < mp ^ w := pow_pos hmp w
  have hsplit : (D / T) ^ (-(1 / (g : ℝ) + ε)) =
      D ^ (-(1 / (g : ℝ) + ε)) * T ^ (1 / (g : ℝ)) * T ^ ε := by
    rw [Real.div_rpow hD.le hTpos.le]
    rw [div_eq_mul_inv (D ^ _) (T ^ _), ← Real.rpow_neg hTpos.le, neg_neg,
      Real.rpow_add hTpos, mul_assoc]
  have hTε : 1 ≤ T ^ ε := Real.one_le_rpow hT hε.le
  have hstep : c * D ^ (-(1 / (g : ℝ) + ε)) * T ^ (1 / (g : ℝ)) ≤
      c * (D / T) ^ (-(1 / (g : ℝ) + ε)) := by
    rw [hsplit]
    have hnonneg : 0 ≤ c * D ^ (-(1 / (g : ℝ) + ε)) * T ^ (1 / (g : ℝ)) := by positivity
    calc
      c * D ^ (-(1 / (g : ℝ) + ε)) * T ^ (1 / (g : ℝ))
          = (c * D ^ (-(1 / (g : ℝ) + ε)) * T ^ (1 / (g : ℝ))) * 1 := (mul_one _).symm
      _ ≤ (c * D ^ (-(1 / (g : ℝ) + ε)) * T ^ (1 / (g : ℝ))) * T ^ ε :=
        mul_le_mul_of_nonneg_left hTε hnonneg
      _ = c * (D ^ (-(1 / (g : ℝ) + ε)) * T ^ (1 / (g : ℝ)) * T ^ ε) := by ring
  rw [div_le_iff₀ hmpw]
  linarith

/-- **Theorem E(i) from Theorem E(ii) (Section 8.3 — `𝔾_m` Cyclic Cancellation)**:
For `g = 1`, `w = 1`, and a cyclic `p`-primary subgroup of `μ_{p^∞}` (`|T| = m_p > 0`),
`|T|^{1/g} / m_p^w = 1`. -/
theorem gm_cyclic_cancellation {T mp : ℝ} (hmp : 0 < mp) (hcyc : T = mp) :
    T ^ ((1 : ℝ) / ((1 : ℕ) : ℝ)) / mp ^ (1 : ℕ) = 1 := by
  subst hcyc
  simp [hmp.ne']

/-- **Theorem F (Section 9.3 — Initial Elementary-Divisor Reduction)**:
Dividing out `E[p^{b₁}] ⊂ T_orig` yields
`p^{-2 b₁} * (D / p^{2 b₁})^{-1 - ε} = p^{2 b₁ ε} * D^{-1 - ε} ≥ D^{-1 - ε}`. -/
theorem elliptic_elementary_divisor_reduction {p D ε : ℝ} {b₁ : ℕ}
    (hp : 1 ≤ p) (hD : 0 < D) (hε : 0 ≤ ε) :
    p ^ (-(2 * (b₁ : ℤ))) * (D / p ^ (2 * b₁)) ^ (-(1 + ε)) =
      p ^ (2 * (b₁ : ℝ) * ε) * D ^ (-(1 + ε)) ∧
    D ^ (-(1 + ε)) ≤ p ^ (2 * (b₁ : ℝ) * ε) * D ^ (-(1 + ε)) := by
  have hppos : 0 < p := by linarith
  have hpowpos : 0 < p ^ (2 * b₁) := pow_pos hppos (2 * b₁)
  have heq : p ^ (-(2 * (b₁ : ℤ))) * (D / p ^ (2 * b₁)) ^ (-(1 + ε)) =
      p ^ (2 * (b₁ : ℝ) * ε) * D ^ (-(1 + ε)) := by
    rw [Real.div_rpow hD.le hpowpos.le, div_eq_mul_inv (D ^ _) ((p ^ (2 * b₁)) ^ _),
      ← Real.rpow_neg hpowpos.le, neg_neg]
    rw [← Real.rpow_natCast p (2 * b₁), ← Real.rpow_mul hppos.le]
    rw [← Real.rpow_intCast p (-(2 * (b₁ : ℤ)))]
    have hcombine : p ^ ((-(2 * (b₁ : ℤ)) : ℤ) : ℝ) * p ^ (((2 * b₁ : ℕ) : ℝ) * (1 + ε)) =
        p ^ (2 * (b₁ : ℝ) * ε) := by
      rw [← Real.rpow_add hppos]
      congr 1
      push_cast
      ring
    calc
      p ^ ((-(2 * (b₁ : ℤ)) : ℤ) : ℝ) * (D ^ (-(1 + ε)) * p ^ (((2 * b₁ : ℕ) : ℝ) * (1 + ε)))
          = (p ^ ((-(2 * (b₁ : ℤ)) : ℤ) : ℝ) * p ^ (((2 * b₁ : ℕ) : ℝ) * (1 + ε))) *
              D ^ (-(1 + ε)) := by ring
      _ = p ^ (2 * (b₁ : ℝ) * ε) * D ^ (-(1 + ε)) := by rw [hcombine]
  refine ⟨heq, ?_⟩
  have hge1 : 1 ≤ p ^ (2 * (b₁ : ℝ) * ε) := Real.one_le_rpow hp (by positivity)
  have hDpos : 0 ≤ D ^ (-(1 + ε)) := by positivity
  calc
    D ^ (-(1 + ε)) = 1 * D ^ (-(1 + ε)) := (one_mul _).symm
    _ ≤ p ^ (2 * (b₁ : ℝ) * ε) * D ^ (-(1 + ε)) := mul_le_mul_of_nonneg_right hge1 hDpos

/-- **Section 6.1 (Intermediate Field Descent Monotonicity for Theorem E(ii))**:
For an intermediate field `K(A_tors) ⊆ F₀ ⊆ F`, we have `D ≤ D₀`, `T₀ / T ≤ D₀ / D`, and
`mp ≤ mp₀`, which implies
`D₀^{-1/g - ε} * T₀^{1/g} / mp₀^w ≤ D^{-1/g - ε} * T^{1/g} / mp^w`. -/
theorem intermediate_field_descent_E {g w : ℕ} (hg : 1 ≤ g)
    {D D₀ T T₀ mp mp₀ ε : ℝ}
    (hD : 0 < D) (hD₀ : 0 < D₀) (hT : 0 < T) (hT₀ : 0 < T₀)
    (hmp : 0 < mp) (_hmp₀ : 0 < mp₀) (hε : 0 < ε)
    (hDD₀ : D ≤ D₀) (hindex : T₀ / T ≤ D₀ / D) (hmp_le : mp ≤ mp₀) :
    D₀ ^ (-(1 / (g : ℝ) + ε)) * T₀ ^ (1 / (g : ℝ)) / mp₀ ^ w ≤
      D ^ (-(1 / (g : ℝ) + ε)) * T ^ (1 / (g : ℝ)) / mp ^ w := by
  have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have h1g : 0 < 1 / (g : ℝ) := div_pos one_pos hgpos
  have hrew : ∀ (X Y : ℝ), 0 < X → 0 < Y →
      X ^ (-(1 / (g : ℝ) + ε)) * Y ^ (1 / (g : ℝ)) =
        (Y / X) ^ (1 / (g : ℝ)) * X ^ (-ε) := by
    intro X Y hX hY
    rw [Real.div_rpow hY.le hX.le, div_eq_mul_inv (Y ^ _) (X ^ _), ← Real.rpow_neg hX.le]
    have hadd : X ^ (-(1 / (g : ℝ) + ε)) = X ^ (-(1 / (g : ℝ))) * X ^ (-ε) := by
      rw [← Real.rpow_add hX]
      congr 1
      ring
    rw [hadd]
    ring
  rw [hrew D₀ T₀ hD₀ hT₀, hrew D T hD hT]
  have hratio : T₀ / D₀ ≤ T / D := by
    rw [div_le_div_iff₀ hD₀ hD]
    have h := (div_le_div_iff₀ hT hD).1 hindex
    linarith
  have hpart1 : (T₀ / D₀) ^ (1 / (g : ℝ)) ≤ (T / D) ^ (1 / (g : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hratio h1g.le
  have hpart2 : D₀ ^ (-ε) ≤ D ^ (-ε) := by
    rw [Real.rpow_neg hD₀.le, Real.rpow_neg hD.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hD ε) (Real.rpow_le_rpow hD.le hDD₀ hε.le)
  have hnum : (T₀ / D₀) ^ (1 / (g : ℝ)) * D₀ ^ (-ε) ≤ (T / D) ^ (1 / (g : ℝ)) * D ^ (-ε) :=
    mul_le_mul hpart1 hpart2 (by positivity) (by positivity)
  have hden : mp ^ w ≤ mp₀ ^ w := pow_le_pow_left₀ hmp.le hmp_le w
  exact div_le_div₀ (by positivity) hnum (pow_pos hmp w) hden

end StabilizerAndFieldReductions

end FrobeniusRankBogomolovLehmer
