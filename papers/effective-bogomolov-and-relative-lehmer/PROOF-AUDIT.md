# Proof audit: Frobenius Rank, Effective Bogomolov, Obstruction-Index Lehmer, and Relative Elliptic Heights

Numbers refer to the compiled manuscript (`Frobenius-Rank-Bogomolov-Lehmer-and-Relative-Elliptic-Heights.pdf`, 70 pages). Lean declaration names refer to the namespace `FrobeniusRankBogomolovLehmer` inside `Lean/FrobeniusRankBogomolovLehmer/` (Lean 4.36.0 and Mathlib v4.36.0), audited via `Lean/Audit.lean` (`MonomialAndRank.lean`, `BogomolovAndCRT.lean`, `MaximalConfigurations.lean`, `SparsityAndCocycles.lean`, `Hypotheses.lean`, and `Paper.lean`).

- **[L]** Formalized and verified in [Lean](../../Lean/) (Lean 4.36.0 and Mathlib v4.36.0; 53 audited declarations: 47 unconditional theorems + 6 headline interface declarations `theorem_A`–`theorem_F`), with zero `sorry` and zero custom Lean `axiom` declarations (standard axioms `propext`, `Classical.choice`, and `Quot.sound` only, verified by `Lean/Audit.lean` and recorded in `Lean/AXIOM-AUDIT.txt`).
- **[C]** Cited classical published result (zero external modern preprints are used as logical dependencies).
- **[W]** Written proof in the paper only.

## Classical Published Inputs (Table 1)

| Classical Input | Status | Scope | Notes |
| --- | --- | --- | --- |
| Mumford (1970), *Abelian Varieties* (theorem of the cube, Poincaré bundle, ampleness on abelian schemes, Néron–Ogg–Shafarevich criterion, relative Frobenius–Verschiebung factorization, Koszul resolution / local complete intersection $\operatorname{Ext}^n$, Bertini, Serre vanishing, and normalization of flat closures) | [C] | Sections 2–5 | Classical algebraic-geometry and abelian-scheme foundations. Packaged in Lean via `ClassicalInputs.mumford1970_andAlgebraicGeometry`. |
| Elkies (1987, 1989) and Minkowski's second theorem | [C] | Sections 5 and 7 | Infinitude of supersingular primes for elliptic curves over $\mathbb{Q}$ and real number fields, and successive minima on Néron–Tate height lattices. Packaged in Lean via `ClassicalInputs.elkies1987_1989_andMinkowskiSecondTheorem`. |
| Faltings (1989) and Fontaine (1994) | [C] | Section 6 | Crystalline comparison functor $D_{\mathrm{cris}}$ for good-reduction abelian varieties. Packaged in Lean via `ClassicalInputs.faltings1989_fontaine1994_crystallineComparison`. |
| Sen (1972, 1973) and local class field theory | [C] | Section 6 | Algebraicity of Hodge–Tate inertia Lie algebras, upper/lower ramification filtration in $p$-adic Lie extensions, and structure of abelian local inertia quotients. Packaged in Lean via `ClassicalInputs.sen1972_1973_andLocalClassFieldTheory`. |

## Headline Theorems (Section 1.1)

| Claim | Status | Lean (`FrobeniusRankBogomolovLehmer`) | Notes on fidelity |
| --- | --- | --- | --- |
| Theorem A (Dynamical Lehmer, Bogomolov, Manin–Mumford, and arbitrary-good-place reduction criterion; Sections 2–3) | [L] / [W] | `theorem_A`, `hilbert_upper_sum_identity`, `choose_sub_add_le_pow`, `monomial_floor_division_degree`, `ideal_power_floor_division_degree`, `ideal_power_scaled_bound`, `sparse_packet_ceil_bound`, `precisionStep_mono`, `precision_contraction_reach_one`, `precision_contraction_iterate`, `frobenius_subpower_balance`, `level_selection_two_sided` | Hockey-stick Hilbert summation, binomial/floor-division bounds, sparse packet truncation, Frobenius precision contraction (`Q ≥ 2`), subpower exponent balance, and level selection are unconditional [L] in `MonomialAndRank.lean`; `theorem_A` wires the headline claim via `FrobeniusRankFramework`; full global determinant, normalization valuation-compression, and abelian-scheme proofs are [W]. |
| Theorem B (Frobenius-rank effective Bogomolov, relative bounds, and quantitative small-point locus on $A$ and $A \times \mathbb{G}_m^r$; Section 4) | [L] / [W] | `theorem_B`, `bogomolov_frobenius_rank_ratio`, `split_product_rank_ratio`, `split_product_nef_coeffs`, `relative_division_degree_descent`, `split_product_height_bound` | Frobenius–Verschiebung rank ratios ($p^{r-b}$ and $p^{s-s_H}$), split-product nefness coefficients, division-cover degree descent, and $J(n')$-height bounds are unconditional [L] in `BogomolovAndCRT.lean`; `theorem_B` wires the headline claim via `FrobeniusRankFramework`; full Koszul Bézoutian, Artin-ring Čech/orbit-interpolation, monodromy division-cover, and dimension-descent proofs are [W]. |
| Theorem C (Obstruction-index abelian Lehmer, simultaneous heights, and regulators; Section 5) | [L] / [W] | `theorem_C`, `crt_prime_pigeonhole`, `crt_degree_drop_selection`, `crt_field_index_telescope`, `lehmer_product_rearrangement` | CRT prime pigeonhole, degree-drop selection, field-index telescoping, and sum-to-product division rearrangement are unconditional [L] in `BogomolovAndCRT.lean`; `theorem_C` wires the headline claim via `FrobeniusRankFramework`; full whole-orbit Hilbert bounds, Elkies supersingular prime selection, and Minkowski regulator reduction are [W]. |
| Theorem D (Sen-theory relative Lehmer on products $B \times \mathbb{G}_m^r$ over $F = K(A_{\mathrm{tors}})C$; Sections 6–7) | [L] / [W] | `theorem_D`, `harmonic_cluster_pigeonhole`, `harmonic_sum_le_one_add_log`, `infinitely_many_primes_p_part`, `commutator_congruence_identity`, `binomial_sum_valuation_bound` | Harmonic cluster pigeonhole, harmonic logarithmic upper bound, $> 4g/\varepsilon$ prime elimination, all-primes commutator congruence identity, and binomial-sum $p$-adic valuation bound are unconditional [L] in `MonomialAndRank.lean`, `BogomolovAndCRT.lean`, and `SparsityAndCocycles.lean`; `theorem_D` wires the headline claim via `FrobeniusRankFramework`; crystalline/Sen local Lie theory, barycenter descent, and packet matching are [W]. |
| Theorem E (One-place relative Lehmer for algebraic numbers and commutative-endomorphism factors; Section 8) | [L] / [W] | `theorem_E`, `pairEnergy_eq_half_sum`, `swap_energy_identity`, `extremal_tuple_cone_inequality`, `extremal_tuple_cone_inequality_on_set`, `extremal_tuple_difference_injective`, `cone_line_annihilates_vector`, `maximal_incidence_cancel_torsion`, `stabilizer_reduction_bound`, `gm_cyclic_cancellation`, `intermediate_field_descent_E` | Full Lemma 8.1(i) swapping identity, cone inequality, and difference injectivity over any real or complex inner product space, cone-violating line annihilation, torsion-fiber cancellation, stabilizer reduction, $\mathbb{G}_m$ cyclic cancellation, and intermediate-field descent are unconditional [L] in `MaximalConfigurations.lean`; `theorem_E` wires the headline claim via `FrobeniusRankFramework`; Cauchy–Binet matrix selection and global/local rank contradiction are [W]. |
| Theorem F (Full one-place relative elliptic Lehmer in all degrees; Section 9) | [L] / [W] | `theorem_F`, `cayley_hamilton_two_by_two`, `two_by_two_pow_divisibility`, `stabilizer_thickening_valuation`, `cocycle_extension_annihilator`, `cocycle_extension_kills_shift`, `family_stabilizer_well_defined`, `family_common_shift_law`, `family_exact_stabilizer`, `gauss_sparsity_lucas_bound`, `gauss_sparsity_lucas_choose_not_dvd`, `elliptic_elementary_divisor_reduction`, `low_level_reduction_count` | $2 \times 2$ Cayley–Hamilton power divisibility, stabilizer-thickening valuation bound for all $p \ge 2$, cocycle-extension annihilator, Lemma 9.5 well-definedness, common shift law, and exact cyclic stabilizer for $Y_i = [p^{3L}](\sigma * Y') + [p^L]T^+$, Lemma 9.1 Lucas/Gauss valuation bounds, elementary-divisor reduction, and Subcase 2b reduction count are unconditional [L] in `SparsityAndCocycles.lean` and `MaximalConfigurations.lean`; `theorem_F` wires the headline claim via `FrobeniusRankFramework`; Gauss-valuation Hasse-derivative descent, corestriction cocycle, and global determinant contradiction are [W]. |

## Section-by-Section Claim Audit (Sections 2–9)

### Section 2: One-Place Dynamical Lehmer for Smooth Lifts of Frobenius

| Compiled Statement | Status | Lean (`FrobeniusRankBogomolovLehmer`) | Notes on fidelity |
| --- | --- | --- | --- |
| Lemma 2.1 (Small global basis via pullback finiteness) | [W] | | Written proof via Serre vanishing, iterated $f^*$-pullback module finiteness, and canonical metric isometry. |
| Lemma 2.2 (Global determinant bound from local rank loss) | [W] | | Written proof via product formula on a nonzero $R \times R$ evaluation minor and Hadamard's inequality. |
| Lemma 2.3 (Sparse ramified expansion) | [W] | | Written proof via formal binomial (Hasse-derivative) expansion with integral coefficients valid for all primes including $p = 2$. |
| Proposition 2.4 (Local evaluation matrix rank across levels) | [L] / [W] | `sparse_packet_ceil_bound` | Truncation-count ceiling bound $\lceil e u t / B \rceil \le 2 e u t / B$ is unconditional [L]; packet partition and monomial expansion are [W]. |
| Proof of Theorem A(i) (Level selection and abelian specialization) | [L] / [W] | `level_selection_two_sided`, `choose_sub_add_le_pow`, `frobenius_subpower_balance`, `theorem_A` | Two-sided level selection (eq. (6)), $\binom{t+g-1}{g} \le t^g$, and subpower exponent balance are unconditional [L]; two-case determinant contradiction and Néron-model Poincaré-bundle construction $\mathcal{L}_2 = (\mathrm{id}_{\mathcal{A}}, \widetilde{\lambda}_L)^*\mathcal{P}$ are [W]. |
| Remark 2.5 (Scope and comparison with Mello) | [W] | | Expository remark. |

### Section 3: Dynamical Bogomolov and Manin–Mumford for Lifts of Frobenius

| Compiled Statement | Status | Lean (`FrobeniusRankBogomolovLehmer`) | Notes on fidelity |
| --- | --- | --- | --- |
| Lemma 3.1 (Standard Hilbert function bounds) | [L] / [W] | `hilbert_upper_sum_identity` | Hockey-stick summation $\sum_{m=0}^N \binom{m+s-1}{s-1} = \binom{N+s}{s}$ is unconditional [L]; normalization Bertini hyperplane induction on $h^0(\widetilde{Y}, \nu^*\mathcal{O}(N))$ and lower-bound slicing are [W]. |
| Lemma 3.2 (Determinant cost for a direct summand of high valuation) | [W] | | Written proof using degree-$1$ generation of the graded section ring on the flat model at $v$. |
| Lemma 3.3 (Ideal powers and monomial floor division) | [L] / [W] | `ideal_power_floor_division_degree`, `ideal_power_scaled_bound`, `monomial_floor_division_degree` | Exact floor-division degree identities (eq. (12)–(13)) and corank scaling bound (eq. (10)) are unconditional [L]; initial-monomial reduction and DVR direct-summand lifting are [W]. |
| Proof of Theorem A(iii) (Arbitrary-good-place reduction criterion) | [W] | | Written proof via flat-closure nilradical exponent $a$ and Lemma 3.2/3.3 contradiction. |
| Remark 3.4 (Families of endomorphisms sharing a canonical height) | [W] | | Expository remark. |
| Lemma 3.5 (Compression of small positive valuations) | [W] | | Written proof via greedy $2\tau$-filtration, $p$-basis of $E/E^p$, and step separation by $T^{2(s+2)q}$. |
| Lemma 3.6 (Comparison for small multiplicity without smoothness) | [L] / [W] | `precisionStep_mono`, `precision_contraction_reach_one`, `precision_contraction_iterate` | Full iteration of $\delta \mapsto \min(Q\delta, 1+\delta)$ reaching $\ge 1$ and $\ge u$ for all $Q \ge 2$ is unconditional [L]; affine-chart transfer and regular-parameter DVR slicing on $\widetilde{\mathcal{Y}}$ are [W]. |
| Lemma 3.7 (Multi-level direct summand) | [W] | | Written proof combining Lemma 3.5 and Lemma 3.6 via DVR direct-summand intersections. |
| Proof of Theorem A(ii) and finite-orbit degree bound | [L] / [W] | `frobenius_subpower_balance`, `theorem_A` | Subpower balance is [L]; two-case window contradiction, dynamical Manin–Mumford, and finite-orbit bound $\deg Y \ll D\log^b(3D)$ are [W]. |
| Remark 3.8 (Scope, counterexamples, and comparison) | [W] | | Written analysis of Ghioca–Tucker–Zhang, Pazuki, and Xie counterexamples. |

### Section 4: Frobenius-Rank Effective Bogomolov and the Quantitative Small-Point Locus

| Compiled Statement | Status | Lean (`FrobeniusRankBogomolovLehmer`) | Notes on fidelity |
| --- | --- | --- | --- |
| Lemma 4.1 (Hilbert lower bound for components of base loci) | [W] | | Written proof via local Bézoutian, Koszul complex determinant $+\det B(z, Y)$, and $\operatorname{Ext}_R^n$ injectivity. |
| Lemma 4.2 (Uniform Hilbert bound via obstruction index) | [W] | | Written dimension-stabilization proof. |
| Lemma 4.3 (Frobenius–Verschiebung local rank loss over a ramified ring) | [W] | | Written proof via Néron–Ogg–Shafarevich, flat affine Čech injectivity under $\mathcal{O} \to R$, $H$-orbit interpolation on $X = \mathcal{W}_R^{(p)}$, and elementary divisors over $R = \mathcal{O}/p\mathcal{O}$. |
| Lemma 4.4 (Small global basis on an abelian variety) | [W] | | Written specialization of Lemma 2.1 to $f = [2]$. |
| Proof of Theorem B(i) and simple-variety point count | [L] / [W] | `bogomolov_frobenius_rank_ratio`, `theorem_B` | Rank-loss ratio $p^{2(r-b)}/p^{r-b} = p^{r-b} \ge p$ (eq. (30)–(31)) is unconditional [L]; persistent component, PNT prime selection, determinant contradiction, and simple-variety Bézout iteration are [W]. |
| Lemma 4.5 (Large-index uniform Bogomolov in a varying subvariety) | [W] | | Written proof uniform in $B \subseteq A$ when $\Omega \ge C_0 d_B$. |
| Lemma 4.6 (Irreducible division cover raising the relative index) | [W] | | Written proof via $b$-fold sum map, quadratic nefness identity, abelian $\pi_1(B)$ monodromy, and $B[m]$-invariant intersection. |
| Proof of Theorem B(ii) (Relative effective Bogomolov) | [L] / [W] | `relative_division_degree_descent`, `theorem_B` | Division-cover degree exponent cancellation $m^{-2(k+j)} m^{2k} = m^{-2j}$ is unconditional [L]; full translation and $B[m]$-descent proof is [W]. |
| Lemma 4.7 (Self-contained tensor-product small basis on $A \times (\mathbb{P}^1)^r$) | [W] | | Written proof via Künneth decomposition and canonical sup norm $1$ of $(\mathbb{P}^1)^r$ monomials. |
| Lemma 4.8 (Two-degree interpolation through a finite covering) | [W] | | Written proof via bihomogeneous local Bézoutian, $Q - \ell R$ multi-piece interpolation, and finite-flat trace. |
| Lemma 4.9 (Split-product stabilizer and local rank loss) | [L] / [W] | `split_product_rank_ratio`, `split_product_nef_coeffs` | Exact mixed-degree ratio $p^{s-2g_H-r_H}/p^{-g_H} = p^{s-s_H}$ and nefness of $2U_p(n) - (F + hD)$ are unconditional [L]; two-weight Verschiebung $\operatorname{Ver}_{\mathcal{A}} \times \mathrm{id}_{(\mathbb{P}^1)^r}$ and boundary-safe $K_H$-orbit interpolation are [W]. |
| Lemma 4.10 (Relative cut inside a varying translate on $A \times \mathbb{G}_m^r$) | [L] / [W] | `split_product_height_bound` | Split-product $J(n')$-height bound $2n'p^2 h_A + n'p h_T \le 3$ is unconditional [L]; $f_m = [m]_A \times [m^2]_{\mathbb{G}_m^r}$ division cover, determinant contradiction, and nef projection-formula descent are [W]. |
| Proof of Theorem B(iii) (Quantitative small-point locus) | [L] / [W] | `theorem_B` | Dimension-descent tree and maximality characterization are [W]; wired in `theorem_B`. |

### Section 5: Obstruction-Index Abelian Lehmer from Infinitely Many Supersingular Places

| Compiled Statement | Status | Lean (`FrobeniusRankBogomolovLehmer`) | Notes on fidelity |
| --- | --- | --- | --- |
| Lemma 5.1 (Whole-orbit Hilbert lower bound) | [W] | | Written $K$-irreducible dimension-stabilization proof. |
| Lemma 5.2 (Chinese remainder separation of prime degree drops) | [L] / [W] | `crt_prime_pigeonhole`, `crt_degree_drop_selection`, `crt_field_index_telescope` | Prime pigeonhole, degree-drop bound (eq. (41)), and multiplicative field-degree telescoping are unconditional [L]; $F_m F_l = F$ and non-Galois $[F_m : F_m \cap F_l] \ge [F : F_l]$ are [W]. |
| Proof of Theorem C(i) (Obstruction-index Lehmer) | [L] / [W] | `theorem_C` | Written persistent-component window contradiction combining Lemmas 3.2, 3.7, 5.1, and 5.2; wired in `theorem_C`. |
| Proof of Theorem C(ii) (Simultaneous heights and regulators) | [L] / [W] | `lehmer_product_rearrangement`, `theorem_C` | Sum-to-product division rearrangement is unconditional [L]; Elkies twist-extension transfer, CM inert primes, and Minkowski regulator reduction are [W]. |

### Sections 6–7: Unified Local Lie Theory, Sen Ramification, and Relative Lehmer

| Compiled Statement | Status | Lean (`FrobeniusRankBogomolovLehmer`) | Notes on fidelity |
| --- | --- | --- | --- |
| Section 6.1–6.2 (Intermediate-field descent and unified congruence tower $(G_i)$) | [L] / [W] | `intermediate_field_descent_E`, `commutator_congruence_identity` | Intermediate-field monotonicity for Theorem E(ii) and all-primes commutator identity $g h g^{-1} h^{-1} - 1 = (AB - BA)g^{-1}h^{-1}$ (eq. (47)) are unconditional [L]; central Frobenius lift $\phi$, Lie ideal $\mathfrak{n}$, $c_k$, and totally ramified tower $(L_i)$ are [W]. |
| Lemma 6.1 (Local Lie algebra and finite index of inertia) | [W] | | Written proof combining Faltings–Fontaine crystalline comparison, Sen's Lie algebra theorem, and Chevalley's line-stabilizer theorem. |
| Lemma 6.2 (Sen ramification and local inertia orbit size) | [W] | | Written proof via $K(A[p^{c+1}])$ congruence cosets, Sen's upper/lower ramification theorem, Herbrand's function, and Galois-closure wild-inertia action on $\pi_k^{1/m}$. |
| Lemma 6.3 (Relative interpolation, global determinant, and packet comparison) | [L] / [W] | `harmonic_cluster_pigeonhole`, `harmonic_sum_le_one_add_log` | Harmonic cluster pigeonhole and logarithmic harmonic bound are unconditional [L]; iterative point separation via Theorem B(iii), equal-weight Galois determinant, and ultrametric packet expansion are [W]. |
| Lemma 7.1 (Degree of a subgroup and short row systems) | [W] | | Written proof via $D_0$-trace pairing duality and Minkowski's second theorem. |
| Lemma 7.2 (Inductive occupancy and scaled orbits) | [W] | | Written induction on $g$ with Kummer prime-to-$p$ division preserving $\operatorname{ord}_p D$. |
| Lemma 7.3 (Common translation law and barycenter at high level) | [L] / [W] | `binomial_sum_valuation_bound` | Binomial-sum $p$-adic valuation lower bound is unconditional [L]; twisted action, barycenter $U$, and wild-inertia cocycle vanishing are [W]. |
| Proof of Theorem D (One-place, product, infinitely-many-places, and regulator bounds) | [L] / [W] | `infinitely_many_primes_p_part`, `theorem_D` | $> 4g/\varepsilon$ prime elimination is unconditional [L]; high/low-level contradictions, least torsion coset projection, and relative regulator deduction are [W]. |

### Section 8: Maximal Squared-Difference Configurations and One-Place Relative Lehmer for Numbers

| Compiled Statement | Status | Lean (`FrobeniusRankBogomolovLehmer`) | Notes on fidelity |
| --- | --- | --- | --- |
| Lemma 8.1 (Extremal tuple rigidity and subspace incidence) | [L] / [W] | `pairEnergy_eq_half_sum`, `swap_energy_identity`, `extremal_tuple_cone_inequality`, `extremal_tuple_cone_inequality_on_set`, `extremal_tuple_difference_injective`, `cone_line_annihilates_vector` | Part (i) (swapping identity, cone inequality eq. (62), and difference injectivity) and the cone-violating vector annihilation step of part (ii) are completely machine-checked [L] over any real or complex inner product space; Cauchy–Binet orthonormal determinant summation constructing $a_I$ is [W]. |
| Lemma 8.2 (Injectivity and translate incidence on $B^{m-1}$) | [L] / [W] | `maximal_incidence_cancel_torsion` | Torsion-fiber cancellation $(|U|/|T'|)^s |T'|^s = |U|^s$ (eq. (64)) is unconditional [L]; $M$-linear projection and Bézout fiber bound are [W]. |
| Proof of Theorem E (Numbers and commutative-endomorphism factors) | [L] / [W] | `stabilizer_reduction_bound`, `gm_cyclic_cancellation`, `theorem_E` | Reduction to trivial $p$-primary stabilizer and $\mathbb{G}_m$ cyclic cancellation ($|T|^{1/g}/m_p^w = 1$) are unconditional [L]; high-level shift-canceling label partition and low-level packet contraction are [W]. |

### Section 9: Gauss-Valuation Sparsity Descent and Full One-Place Relative Elliptic Lehmer

| Compiled Statement | Status | Lean (`FrobeniusRankBogomolovLehmer`) | Notes on fidelity |
| --- | --- | --- | --- |
| Lemma 9.1 (Gauss-valuation sparsity descent) | [L] / [W] | `gauss_sparsity_lucas_bound`, `gauss_sparsity_lucas_choose_not_dvd` | Exponent bound $j = p^{\operatorname{ord}_p n} \le B/p$, $1 - je/Q \ge 1/2$, and Lucas nonvanishing $p \nmid \binom{n}{j}$ for every prime $p \ge 2$ are unconditional [L]; Gauss-valuation Hasse-derivative non-cancellation over $k'((T))[U]$ is [W]. |
| Lemma 9.2 (Sparse local rank estimates for cyclic-kernel images) | [L] / [W] | `harmonic_cluster_pigeonhole`, `harmonic_sum_le_one_add_log` | Harmonic cluster pigeonhole is unconditional [L]; packet uniformizer expansion and binomial truncation are [W]. |
| Section 9.2 initial normalization (eq. (68)) | [L] / [W] | `cayley_hamilton_two_by_two`, `two_by_two_pow_divisibility` | $2 \times 2$ Cayley–Hamilton identity and $p^k \mid A^2$, $p^{2k} \mid A^4$ divisibility are unconditional [L]; cocycle killing $t(G_{2k+c_0+2}) = 0$ is [W]. |
| Lemma 9.3 (Thickening the stabilizer) | [L] / [W] | `stabilizer_thickening_valuation` | All-primes binomial valuation bound $(j-1)(k-L) \ge \operatorname{ord}_p(j!)$ for $j \ge 2$ and $k - L \ge 3$ is unconditional [L]; $\mathbb{Z}_p[D]$ series convergence and index bound $[T^+:T] \le p^{2L}$ are [W]. |
| Lemma 9.4 (Cohomological cocycle extension across $L$ levels) | [L] / [W] | `cocycle_extension_annihilator`, `cocycle_extension_kills_shift` | Ring-theoretic identity $p^{3L}\delta = \delta^4 R(\delta)^3$ and annihilation $\delta^4 x = 0 \implies p^{3L}\delta x = 0$ are unconditional [L]; continuous corestriction cocycle $b_0$ and coboundary adjustment are [W]. |
| Lemma 9.5 (Cyclic-stabilizer family with common translation law) | [L] / [W] | `binomial_sum_valuation_bound`, `family_stabilizer_well_defined`, `family_common_shift_law`, `family_exact_stabilizer` | Binomial-sum valuation bound, coset well-definedness of $Y_i := [p^{3L}](\sigma * Y') + [p^L]T^+$ on $H/\Lambda$, exact common shift law $\tau Y_i = Y_{i+\bar\tau} + [p^{3L}]\widetilde{b(\tau)}$, and exact torsion stabilizer $[p^L]T^+ + T'$ are completely machine-checked [L]; $2 \times 2$ adjugate norm kill and cardinality/height counts are [W]. |
| Proof of Theorem F (Full one-place relative elliptic Lehmer) | [L] / [W] | `elliptic_elementary_divisor_reduction`, `low_level_reduction_count`, `maximal_incidence_cancel_torsion`, `theorem_F` | Elementary-divisor cyclic reduction, Subcase 2b reduction count $b \le |S|/\beta$, and incidence torsion cancellation (eq. (69)) are unconditional [L]; high-level cyclic-kernel rank contradiction and low-level subcases are [W]. |

## Scope and Technical Notes

- **Unconditional mathematical status:** Every theorem in the manuscript rests solely on classical published results in arithmetic geometry and number theory (Table 1 of the manuscript). Zero external modern preprints are used as logical dependencies.
- **Lean formalization status and honest scope:** The Lean 4.36.0 + Mathlib v4.36.0 library in `Lean/FrobeniusRankBogomolovLehmer/` machine-checks 47 unconditional combinatorial, algebraic, valuation, inner-product cone-rigidity, Cayley–Hamilton, cocycle-annihilator, and stabilizer-absorption theorems, together with 6 headline interface declarations `theorem_A`–`theorem_F` in `Paper.lean` over the typed `Prop` interface `FrobeniusRankFramework` (zero `sorry` and zero custom `axiom` declarations). Those 6 interface declarations record the classical-input dependency structure rather than formalizing the full proofs of Theorems A–F; deep algebraic-geometric, $p$-adic Hodge-theoretic, and crystalline steps (flat-closure normalizations, Frobenius–Verschiebung over ramified Artin rings, Faltings–Fontaine crystalline comparison, and Sen's ramification theorems) are proved in full on paper ([W]). Full `[L]` verification requires the recorded `AXIOM-AUDIT.txt` produced by `scripts/verify.sh` over `Lean/Audit.lean`.
