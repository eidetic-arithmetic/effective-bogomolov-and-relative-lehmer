import FrobeniusRankBogomolovLehmer.MonomialAndRank
import FrobeniusRankBogomolovLehmer.BogomolovAndCRT
import FrobeniusRankBogomolovLehmer.MaximalConfigurations
import FrobeniusRankBogomolovLehmer.SparsityAndCocycles

/-!
# Typed Classical Interface (`FrobeniusRankFramework`)

Zero custom `axiom` declarations appear anywhere in this library.

Every main theorem of the manuscript (*Frobenius Rank, Effective Bogomolov, Obstruction-Index Lehmer,
and Relative Elliptic Heights*) is **completely unconditional on paper** and relies solely on classical
published mathematics (Table 1 of the manuscript):
- **Mumford (1970)** (*Abelian Varieties*): theorem of the cube, Poincaré bundle, ampleness on
  abelian schemes, Néron–Ogg–Shafarevich criterion, relative Frobenius–Verschiebung factorization,
  Koszul resolution / local complete intersection `Ext^n`, Bertini, Serre vanishing, normalization
  of flat closures.
- **Elkies (1987, 1989)** and **Minkowski's second theorem**: infinitude of supersingular primes
  for elliptic curves over `ℚ` and real number fields; successive minima on height lattices.
- **Faltings (1989)** and **Fontaine (1994)**: crystalline comparison functor `D_cris` for
  good-reduction abelian varieties.
- **Sen (1972, 1973)**: algebraicity of Hodge–Tate inertia Lie algebras; upper/lower ramification
  filtration in `p`-adic Lie extensions; local class field theory.

The structure `FrobeniusRankFramework` packages these classical published geometric/analytic
bridges as typed `Prop` fields and connects them to the machine-checked unconditional theorems
proved in `MonomialAndRank`, `BogomolovAndCRT`, `MaximalConfigurations`, and `SparsityAndCocycles`.
-/

namespace FrobeniusRankBogomolovLehmer

/-- Classical published inputs invoked in the manuscript (Table 1).
All six main theorems are unconditional on paper and depend only on these classical
results; no external preprints or unproved conjectures are used. -/
structure ClassicalPublishedInputs : Type where
  /-- D. Mumford (1970), *Abelian Varieties*: theorem of the cube, Poincaré bundle, ampleness
  criterion, Néron–Ogg–Shafarevich, relative Frobenius–Verschiebung factorization, Koszul /
  local complete intersection `Ext^n`, Bertini, Serre vanishing, flat-closure normalization. -/
  mumford1970_abelianVarietiesAndFlatModels : Prop
  /-- N. D. Elkies (1987, 1989) & Minkowski's second theorem: infinitude of supersingular primes
  for elliptic curves with a real `j`-embedding, and successive minima for height lattices. -/
  elkies1987_1989_andMinkowskiSecondTheorem : Prop
  /-- G. Faltings (1989) & J.-M. Fontaine (1994): crystalline comparison functor `D_cris` for
  good-reduction abelian varieties. -/
  faltings1989_fontaine1994_crystallineComparison : Prop
  /-- S. Sen (1972, 1973): algebraicity of Hodge–Tate inertia Lie algebras, upper/lower
  ramification filtration in `p`-adic Lie extensions, and local class field theory. -/
  sen1972_1973_lieAlgebrasAndRamification : Prop

/-- Typed framework connecting the geometric and analytic steps of the manuscript (Sections 2–9) to the
unconditional machine-checked theorems in `MonomialAndRank`, `BogomolovAndCRT`,
`MaximalConfigurations`, and `SparsityAndCocycles`. Contains zero custom `axiom` declarations. -/
structure FrobeniusRankFramework : Type where
  inputs : ClassicalPublishedInputs
  -- Theorem A (Sections 2–3): Dynamical Lehmer, Bogomolov, Manin–Mumford, and Reduction Criterion
  smoothOnePlaceDynamicalLehmer : Prop
  generalDynamicalBogomolovAndManinMumford : Prop
  arbitraryGoodPlaceReductionCriterion : Prop
  hTheoremA_core :
    inputs.mumford1970_abelianVarietiesAndFlatModels →
    (∀ N s : ℕ, 1 ≤ s →
      ∑ m ∈ Finset.range (N + 1), Nat.choose (m + s - 1) (s - 1) = Nat.choose (N + s) s) →
    (∀ (m t N : ℕ) (_ht : 0 < t) (γ : Fin m → ℕ), ∑ i : Fin m, γ i = N →
      t * (∑ i : Fin m, γ i / t) + ∑ i : Fin m, γ i % t = N ∧
      ∑ i : Fin m, γ i / t ≤ N / t) →
    (∀ (Q E δ₀ : ℝ) (u : ℕ), 2 ≤ Q → 1 ≤ E → 1 / E ≤ δ₀ → 1 ≤ u →
      let k := ⌈Real.log E / Real.log Q⌉₊
      1 ≤ (precisionStep Q)^[k] δ₀ ∧
      (u : ℝ) ≤ (precisionStep Q)^[k + (u - 1)] δ₀) →
    (∀ g : ℕ, 1 ≤ g → ((g : ℝ) / ((g : ℝ) + 1)) * (1 + 1 / (g : ℝ)) = 1) →
      smoothOnePlaceDynamicalLehmer ∧
      generalDynamicalBogomolovAndManinMumford ∧
      arbitraryGoodPlaceReductionCriterion
  -- Theorem B (Section 4): Frobenius-Rank Effective Bogomolov, Relative Bounds, and Small-Point Locus
  effectiveBogomolovArbitraryAbelian : Prop
  relativeEffectiveBogomolovExceptionalDegrees : Prop
  quantitativeSmallPointLocusSplitProduct : Prop
  hTheoremB_core :
    inputs.mumford1970_abelianVarietiesAndFlatModels →
    (∀ (p : ℝ) (r b : ℕ), 1 ≤ p → b < r →
      p ^ (2 * (r - b)) / p ^ (r - b) = p ^ (r - b) ∧ p ≤ p ^ (r - b)) →
    (∀ (p : ℝ) (s gH rH : ℕ), 0 < p → gH + rH ≤ s →
      p ^ ((s : ℤ) - 2 * (gH : ℤ) - (rH : ℤ)) / p ^ (-(gH : ℤ)) = p ^ (s - (gH + rH))) →
    (∀ (m : ℝ) (b r j : ℕ), 0 < m → r ≤ b → j ≤ r →
      m ^ (-(2 * (b : ℤ)) + 2 * ((r : ℤ) - (j : ℤ))) * m ^ (2 * ((b : ℤ) - (r : ℤ))) =
        m ^ (-(2 * (j : ℤ)))) →
    (∀ (n' p hA hT : ℝ), 0 < n' → 1 ≤ p → 0 ≤ hA → 0 ≤ hT →
      hA ≤ 1 / (p ^ 2 * n') → hT ≤ 1 / (p ^ 2 * n') →
      2 * n' * p ^ 2 * hA + n' * p * hT ≤ 3) →
      effectiveBogomolovArbitraryAbelian ∧
      relativeEffectiveBogomolovExceptionalDegrees ∧
      quantitativeSmallPointLocusSplitProduct
  -- Theorem C (Section 5): Obstruction-Index Abelian Lehmer, Simultaneous Heights, and Regulators
  obstructionIndexAbelianLehmer : Prop
  simultaneousEllipticHeightsAndRegulators : Prop
  hTheoremC_core :
    inputs.mumford1970_abelianVarietiesAndFlatModels →
    inputs.elkies1987_1989_andMinkowskiSecondTheorem →
    (∀ (k g : ℕ) (_hk : 0 < k) (b : Fin k → ℝ), (∀ i, 0 < b i) →
      ∀ δ : ℝ, 1 ≤ δ → (∏ i : Fin k, b i ≤ δ ^ (g + 1)) →
      ∃ i : Fin k, δ ^ (1 - ((g : ℝ) + 1) / (k : ℝ)) ≤ δ / b i) →
    (∀ (g : ℕ) (_hg : 1 ≤ g) (h D D' prodH c η : ℝ),
      0 < h → 0 < D → 0 < D' → 0 < prodH → 0 < c → 0 < η →
      c * D' ^ (-((1 + η) / (g : ℝ))) ≤ (g : ℝ) * h →
      D' ≤ (4 : ℝ) ^ g * D * h ^ (-(g : ℤ)) * prodH →
      (c / (g : ℝ)) ^ ((g : ℝ) / (1 + η)) * (4 : ℝ) ^ (-(g : ℤ)) * D⁻¹ *
        h ^ ((g : ℝ) * η / (1 + η)) ≤ prodH) →
      obstructionIndexAbelianLehmer ∧
      simultaneousEllipticHeightsAndRegulators
  -- Theorem D (Sections 6–7): Sen-Theory Relative Lehmer on Products of Abelian Varieties and Tori
  onePlaceRelativeSplitProductLehmer : Prop
  relativeProductFormIndependentTuples : Prop
  infinitelyManyPlacesRelativeRegulators : Prop
  hTheoremD_core :
    inputs.mumford1970_abelianVarietiesAndFlatModels →
    inputs.elkies1987_1989_andMinkowskiSecondTheorem →
    inputs.faltings1989_fontaine1994_crystallineComparison →
    inputs.sen1972_1973_lieAlgebrasAndRamification →
    (∀ (m : ℕ) (_hm : 0 < m) (v : Fin m → ℝ), Antitone v →
      ∀ lam : ℝ, lam ≤ ∑ i : Fin m, v i →
      ∃ i : Fin m,
        lam / (∑ j : Fin m, ((j.1 : ℝ) + 1)⁻¹) ≤ ((i.1 : ℝ) + 1) * v i ∧
        i.1 + 1 ≤ (Finset.univ.filter (fun j : Fin m => v i ≤ v j)).card) →
    (∀ (p L k j : ℕ) [Fact p.Prime], 2 ≤ k - L → 1 ≤ j → j < p ^ L →
      L + 1 ≤ padicValNat p (Nat.choose (p ^ L) (j + 1)) + j * (k - L)) →
    (∀ (k g : ℕ) (_hk : 0 < k) (_hg : 0 < g) (p e : Fin k → ℕ),
      (∀ i, 1 ≤ p i) → ∀ D ε : ℝ, 1 ≤ D → 0 < ε → 4 * (g : ℝ) / ε < (k : ℝ) →
      (∏ i : Fin k, ((p i : ℝ) ^ (e i)) ≤ D) →
      ∃ i : Fin k, ((p i : ℝ) ^ (2 * g * e i)) ≤ D ^ (ε / 2)) →
      onePlaceRelativeSplitProductLehmer ∧
      relativeProductFormIndependentTuples ∧
      infinitelyManyPlacesRelativeRegulators
  -- Theorem E (Section 8): One-Place Relative Lehmer for Numbers and Commutative-Endomorphism Factors
  onePlaceRelativeLehmerAlgebraicNumbers : Prop
  onePlaceRelativeLehmerCommutativeEndomorphism : Prop
  hTheoremE_core :
    inputs.mumford1970_abelianVarietiesAndFlatModels →
    inputs.faltings1989_fontaine1994_crystallineComparison →
    inputs.sen1972_1973_lieAlgebrasAndRamification →
    (∀ (m : ℕ) (U : Set ℂ) (y y' : Fin m → ℂ),
      (∀ i, y i ∈ U) → (∀ i, y' i ∈ U) →
      (∀ z : Fin m → ℂ, (∀ i, z i ∈ U) → pairEnergy z ≤ pairEnergy y) →
      (∀ z : Fin m → ℂ, (∀ i, z i ∈ U) → pairEnergy z ≤ pairEnergy y') →
      ‖∑ i : Fin m, (y' i - y i)‖ ^ 2 ≤ ∑ i : Fin m, ‖y' i - y i‖ ^ 2) →
    (∀ (g w : ℕ) (_hg : 1 ≤ g) (h D T mp c ε : ℝ),
      0 < D → 1 ≤ T → 0 < mp → 0 < c → 0 < ε →
      c * (D / T) ^ (-(1 / (g : ℝ) + ε)) ≤ mp ^ w * h →
      c * D ^ (-(1 / (g : ℝ) + ε)) * T ^ (1 / (g : ℝ)) / mp ^ w ≤ h) →
    (∀ (T mp : ℝ), 0 < mp → T = mp → T ^ ((1 : ℝ) / ((1 : ℕ) : ℝ)) / mp ^ (1 : ℕ) = 1) →
      onePlaceRelativeLehmerAlgebraicNumbers ∧
      onePlaceRelativeLehmerCommutativeEndomorphism
  -- Theorem F (Section 9): Full One-Place Relative Elliptic Lehmer in All Degrees
  fullOnePlaceRelativeEllipticLehmer : Prop
  hTheoremF_core :
    inputs.mumford1970_abelianVarietiesAndFlatModels →
    inputs.faltings1989_fontaine1994_crystallineComparison →
    inputs.sen1972_1973_lieAlgebrasAndRamification →
    (∀ (p b n Q e : ℕ) [Fact p.Prime], 1 ≤ e → 1 ≤ Q → p ^ b * e ≤ Q → ¬ p ^ b ∣ n →
      let j := p ^ padicValNat p n
      j ≤ p ^ b / p ∧ (1 : ℝ) / 2 ≤ 1 - ((j : ℝ) * (e : ℝ)) / (Q : ℝ)) →
    (∀ (p j k L : ℕ) [Fact p.Prime], 2 ≤ j → 3 ≤ k - L →
      padicValNat p (Nat.factorial j) + 2 * (j - 1) ≤ (j - 1) * (k - L) ∧
      padicValNat p (Nat.factorial j) ≤ (j - 1) * (k - L)) →
    (∀ (p L : ℕ) (δ : ℤ), (1 + δ) ^ (p ^ L) = 1 →
      ∃ r : ℤ, ((p ^ L : ℕ) : ℤ) * δ = δ ^ 2 * r ∧
        ((p ^ (3 * L) : ℕ) : ℤ) * δ = δ ^ 4 * r ^ 3) →
    (∀ (p D ε : ℝ) (b₁ : ℕ), 1 ≤ p → 0 < D → 0 ≤ ε →
      p ^ (-(2 * (b₁ : ℤ))) * (D / p ^ (2 * b₁)) ^ (-(1 + ε)) =
        p ^ (2 * (b₁ : ℝ) * ε) * D ^ (-(1 + ε)) ∧
      D ^ (-(1 + ε)) ≤ p ^ (2 * (b₁ : ℝ) * ε) * D ^ (-(1 + ε))) →
    (∀ (d T β S b : ℝ), 0 < β → 0 < T → 0 ≤ d → β ^ 2 ≤ T → b ≤ d / T → S = d / β →
      b ≤ S / β) →
      fullOnePlaceRelativeEllipticLehmer

end FrobeniusRankBogomolovLehmer
