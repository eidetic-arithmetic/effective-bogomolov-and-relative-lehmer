import FrobeniusRankBogomolovLehmer.Hypotheses

/-!
# Headline Theorems A–F (`FrobeniusRankBogomolovLehmer.Paper`)

Wires the six main theorems of the manuscript (*Frobenius Rank, Effective Bogomolov, Obstruction-Index
Lehmer, and Relative Elliptic Heights*) cleanly to both the unconditional machine-checked theorems
in `MonomialAndRank`, `BogomolovAndCRT`, `MaximalConfigurations`, and `SparsityAndCocycles` and
the classical-inputs interface `FrobeniusRankFramework`.

Zero custom `axiom` declarations appear anywhere in this library.
-/

namespace FrobeniusRankBogomolovLehmer

/-- **Theorem A** (Introduction and Sections 2–3):
One-place dynamical Lehmer bound `ĥ(P) ≥ D⁻¹ exp(-C (log(3D))^{g/(g+1)})` for smooth lifts of
Frobenius (and supersingular abelian varieties), general dynamical Bogomolov / Manin–Mumford /
finite-orbit degree bound without smoothness, and the arbitrary-good-place reduction criterion,
wired to `hilbert_upper_sum_identity`, `ideal_power_floor_division_degree`,
`precision_contraction_iterate`, and `frobenius_subpower_balance`. -/
theorem theorem_A (F : FrobeniusRankFramework)
    (hM : F.inputs.mumford1970_abelianVarietiesAndFlatModels) :
    F.smoothOnePlaceDynamicalLehmer ∧
    F.generalDynamicalBogomolovAndManinMumford ∧
    F.arbitraryGoodPlaceReductionCriterion :=
  F.hTheoremA_core hM
    hilbert_upper_sum_identity
    (fun _ _ _ ht γ hsum => ideal_power_floor_division_degree ht γ hsum)
    (fun _ _ _ _ hQ hE hδ₀ hu => precision_contraction_iterate hQ hE hδ₀ hu)
    frobenius_subpower_balance

/-- **Theorem B** (Introduction and Section 4):
Unconditional Frobenius-rank effective Bogomolov for transverse subvarieties of arbitrary abelian
varieties, relative effective Bogomolov with exceptional-degree bounds `D_{r-j}(E) ≪ δ (θ ℓ^C)^j`,
and the quantitative small-point locus on abelian varieties and split products `A × 𝔾_m^r`, wired
to `bogomolov_frobenius_rank_ratio`, `split_product_rank_ratio`,
`relative_division_degree_descent`, and `split_product_height_bound`. -/
theorem theorem_B (F : FrobeniusRankFramework)
    (hM : F.inputs.mumford1970_abelianVarietiesAndFlatModels) :
    F.effectiveBogomolovArbitraryAbelian ∧
    F.relativeEffectiveBogomolovExceptionalDegrees ∧
    F.quantitativeSmallPointLocusSplitProduct :=
  F.hTheoremB_core hM
    (fun _ _ _ hp hbr => bogomolov_frobenius_rank_ratio hp hbr)
    (fun _ _ _ _ hp h => split_product_rank_ratio hp h)
    (fun _ _ _ _ hm hrb hjr => relative_division_degree_descent hm hrb hjr)
    (fun _ _ _ _ hn' hp hhA0 hhT0 hhA hhT =>
      split_product_height_bound hn' hp hhA0 hhT0 hhA hhT)

/-- **Theorem C** (Introduction and Section 5):
Obstruction-index abelian Lehmer bound `ĥ(P) ≫_ε ω_K(P)^{-1-ε} ≥ D^{-(1+ε)/g}` from infinitely
many supersingular places via Chinese remainder prime separation, together with simultaneous
height-product and Néron–Tate regulator bounds on powers of elliptic curves with a real
`j`-embedding or CM, wired to `crt_degree_drop_selection` and `lehmer_product_rearrangement`. -/
theorem theorem_C (F : FrobeniusRankFramework)
    (hM : F.inputs.mumford1970_abelianVarietiesAndFlatModels)
    (hE : F.inputs.elkies1987_1989_andMinkowskiSecondTheorem) :
    F.obstructionIndexAbelianLehmer ∧
    F.simultaneousEllipticHeightsAndRegulators :=
  F.hTheoremC_core hM hE
    (fun _ _ hk b hb _ hδ hprod => crt_degree_drop_selection hk b hb hδ hprod)
    (fun _ hg _ _ _ _ _ _ hh hD hD' hprodH hc hη hsum hdeg =>
      lehmer_product_rearrangement hg hh hD hD' hprodH hc hη hsum hdeg)

/-- **Theorem D** (Introduction and Sections 6–7):
Sen-theory relative Lehmer bounds on split products `B × 𝔾_m^r` over enlarged torsion fields
`F = K(A_tors) C`, product form for independent tuples, and `ε`-sharp bounds with relative
regulators from infinitely many supersingular places, wired to `harmonic_cluster_pigeonhole`,
`binomial_sum_valuation_bound`, and `infinitely_many_primes_p_part`. -/
theorem theorem_D (F : FrobeniusRankFramework)
    (hM : F.inputs.mumford1970_abelianVarietiesAndFlatModels)
    (hE : F.inputs.elkies1987_1989_andMinkowskiSecondTheorem)
    (hFF : F.inputs.faltings1989_fontaine1994_crystallineComparison)
    (hS : F.inputs.sen1972_1973_lieAlgebrasAndRamification) :
    F.onePlaceRelativeSplitProductLehmer ∧
    F.relativeProductFormIndependentTuples ∧
    F.infinitelyManyPlacesRelativeRegulators :=
  F.hTheoremD_core hM hE hFF hS
    (fun _ hm v hanti _ hsum => harmonic_cluster_pigeonhole hm v hanti hsum)
    (fun _ _ _ _ _ hkL hj1 hjlt => binomial_sum_valuation_bound hkL hj1 hjlt)
    (fun _ _ hk hg p e hp _ _ hD hε hk_gt hprod =>
      infinitely_many_primes_p_part hk hg p e hp hD hε hk_gt hprod)

/-- **Theorem E** (Introduction and Section 8):
One-place relative Lehmer bound `h(x) ≥ c [F(x):F]^{-1-ε}` for all algebraic numbers
`x ∈ Q̄^× \ μ_∞` and stabilizer-dependent bound `h(x) ≫_ε D^{-1/g-ε} |T|^{1/g} / m_p^w` on
simple commutative-endomorphism factors, wired to `extremal_tuple_cone_inequality_on_set`,
`stabilizer_reduction_bound`, and `gm_cyclic_cancellation`. -/
theorem theorem_E (F : FrobeniusRankFramework)
    (hM : F.inputs.mumford1970_abelianVarietiesAndFlatModels)
    (hFF : F.inputs.faltings1989_fontaine1994_crystallineComparison)
    (hS : F.inputs.sen1972_1973_lieAlgebrasAndRamification) :
    F.onePlaceRelativeLehmerAlgebraicNumbers ∧
    F.onePlaceRelativeLehmerCommutativeEndomorphism :=
  F.hTheoremE_core hM hFF hS
    (fun _ U y y' hyU hy'U hy_max hy'_max =>
      extremal_tuple_cone_inequality_on_set (𝕜 := ℂ) U y y' hyU hy'U hy_max hy'_max)
    (fun _ _ hg _ _ _ _ _ _ hD hT hmp hc hε hbound =>
      stabilizer_reduction_bound hg hD hT hmp hc hε hbound)
    (fun _ _ hmp hcyc => gm_cyclic_cancellation hmp hcyc)

/-- **Theorem F** (Introduction and Section 9):
Full one-place relative elliptic Lehmer bound `ĥ(x) ≫_ε [F(x):F]^{-1-ε}` in all degrees from a
single potentially supersingular place, wired to `gauss_sparsity_lucas_bound`,
`stabilizer_thickening_valuation`, `cocycle_extension_annihilator`,
`elliptic_elementary_divisor_reduction`, and `low_level_reduction_count`. -/
theorem theorem_F (F : FrobeniusRankFramework)
    (hM : F.inputs.mumford1970_abelianVarietiesAndFlatModels)
    (hFF : F.inputs.faltings1989_fontaine1994_crystallineComparison)
    (hS : F.inputs.sen1972_1973_lieAlgebrasAndRamification) :
    F.fullOnePlaceRelativeEllipticLehmer :=
  F.hTheoremF_core hM hFF hS
    (fun _ _ _ _ _ _ he hQ hBQ hndvd => gauss_sparsity_lucas_bound he hQ hBQ hndvd)
    (fun _ _ _ _ _ hj hkL => stabilizer_thickening_valuation hj hkL)
    (fun p L δ hpow => cocycle_extension_annihilator p L δ hpow)
    (fun _ _ _ _ hp hD hε => elliptic_elementary_divisor_reduction hp hD hε)
    (fun _ _ _ _ _ hβ hT hd hTβ hb hS => low_level_reduction_count hβ hT hd hTβ hb hS)

end FrobeniusRankBogomolovLehmer
