# Frobenius Rank, Effective Bogomolov, Obstruction-Index Lehmer, and Relative Elliptic Heights

A 70-page paper and companion Lean 4.36.0 + Mathlib v4.36.0 library on small points of abelian varieties and of dynamical systems. It proves an effective Bogomolov bound for transverse subvarieties of every abelian variety with no hypothesis on ordinary or supersingular primes, abelian Lehmer bounds up to $\varepsilon$ in the exponent from infinitely many supersingular places, and relative Lehmer bounds over torsion fields $F = K(A_{\mathrm{tors}})C$, including the full one-place bound $\widehat{h}(x) \gg_\varepsilon [F(x):F]^{-1-\varepsilon}$ for non-torsion points of an elliptic curve. Every proof is unconditional and uses only classical published theorems.

Nick Etz and Jason Gray. Assisted by OpenAI Astra and Anthropic Claude.

[Read the paper (PDF, 70 pp.)](papers/effective-bogomolov-and-relative-lehmer/Frobenius-Rank-Bogomolov-Lehmer-and-Relative-Elliptic-Heights.pdf) · [LaTeX source](papers/effective-bogomolov-and-relative-lehmer/Frobenius-Rank-Bogomolov-Lehmer-and-Relative-Elliptic-Heights.tex) · [Proof audit](papers/effective-bogomolov-and-relative-lehmer/PROOF-AUDIT.md) · [Lean 4.36.0 library](Lean/FrobeniusRankBogomolovLehmer.lean) · [Axiom audit](Lean/AXIOM-AUDIT.txt)

## The results

Throughout, $K$ is a number field, $\widehat{h}$ is a Néron–Tate or canonical height, and $D$ is a degree over the base field.

- **Theorem A (Dynamical Lehmer, Bogomolov, and Manin–Mumford for lifts of Frobenius; Sections 2–3).** For a polarized endomorphism that reduces to a Frobenius power at one good place, every wandering point satisfies $\widehat{h}(P) \ge D^{-1}\exp(-C(\log 3D)^{g/(g+1)})$ when the model is smooth of relative dimension $g$. In particular, this holds on every abelian variety with potentially good supersingular reduction at one place. Without smoothness, the paper proves an effective dynamical Bogomolov bound, dynamical Manin–Mumford, a degree bound for finite orbits, and a reduction criterion at any good place that needs no Frobenius hypothesis.
- **Theorem B (Effective Bogomolov on arbitrary abelian varieties; Section 4).** For a transverse subvariety $V$ of any abelian variety, of degree $\delta$ and codimension $k$, the essential minimum satisfies $\widehat{h}_{\mathrm{ess}}(V) \gg \delta^{-1/k}(\log(3+\delta))^{-C}$, with an obstruction-index form, a point count on simple abelian varieties, a relative version with degree bounds for the exceptional set, and a quantitative description of the small-point locus on $A \times \mathbb{G}_m^r$.
- **Theorem C (Obstruction-index abelian Lehmer; Section 5).** If $A$ has infinitely many places of good supersingular reduction, every weakly transverse point satisfies $\widehat{h}(P) \gg_\varepsilon D^{-(1+\varepsilon)/g}$. For powers of an elliptic curve whose $j$-invariant field has a real embedding, or with complex multiplication, independent points satisfy sum, product, and regulator lower bounds with exponent $D^{-1-\varepsilon}$.
- **Theorem D (Relative Lehmer over torsion fields; Sections 6–7).** Over $F = K(A_{\mathrm{tors}})C$, for instance $C = K^{\mathrm{ab}}$, with one place of potentially good supersingular reduction: one-place relative Lehmer bounds on $B \times \mathbb{G}_m^r$, a product form, and $\varepsilon$-sharp bounds and relative regulators when there are infinitely many such places.
- **Theorem E (One-place relative Lehmer for numbers; Section 8).** Under the same one-place hypothesis, $h(x) \gg_\varepsilon [F(x):F]^{-1-\varepsilon}$ for every algebraic number $x$ that is not a root of unity, with a stabilizer-dependent bound on simple factors with commutative endomorphism algebra.
- **Theorem F (Full one-place relative elliptic Lehmer; Section 9).** For an elliptic curve $E$ with potentially good supersingular reduction at one place, $\widehat{h}(x) \gg_\varepsilon [F(x):F]^{-1-\varepsilon}$ for every non-torsion $x \in E(\overline{\mathbb{Q}})$, in all degrees.

## Prior work

Galateau proved effective Bogomolov bounds of the same shape under the hypothesis that a positive density of primes are ordinary; Theorem B removes that hypothesis. Dave Goel's preprint [*Effective Bogomolov Conjecture Proved for Every Abelian Variety, up to Logarithms*](https://hexagonmath.org/pdf/2612.03327v1), first posted on 17 December 2026, proves a closely overlapping result: it also removes the ordinary-prime hypothesis, bounds the essential minimum by the inverse of an obstruction index up to logarithms, describes the small-point locus, covers $A \times \mathbb{G}_m^b$, and uses a Frobenius–Verschiebung rank comparison. Our drafts of Theorem B date from 13 December 2026 (see History below). The paper records the overlap in a remark after Theorem B and makes no claim of priority. The overlap concerns Theorem B only.

More specifically, Goel's [Proposition 5.1 and §§4–5](https://github.com/david44hello/paper_effective-bogomolov/blob/fa1ec3297b4329dbec8824d478224071535a34b5/paper/effective_bogomolov.tex#L205-L318) and our Lemma 4.3 both use the full scheme-theoretic length of the Verschiebung kernel of an abelian stabilizer over a possibly nonreduced ramified Artin ring $R=\mathcal{O}/p\mathcal{O}$. Independent multiples of invariant sections produce a rank compression that remains valid even when the kernel has just one geometric point. The split-product constructions differ: Goel uses polarized multiplication $([p]_A,[p^2]_T)$ and toric character-lattice separation on the generic fibre; our Lemma 4.9 uses the two-weight map $([p]_A,[p]_T)$, with Verschiebung acting as the identity on the toric factor and mixed intersection numbers supplying the toric contribution to the rank comparison. The Hilbert-function lower bounds and division-cover arguments also differ (Goel §§2, 6–7 versus our Lemmas 4.1–4.2, 4.6 and 4.8). Our Theorem B(ii)–(iii) explicitly controls relative exceptional degrees and mixed intersections, while Goel's Theorem 1 uses a more economical relative logarithmic parameter. These comparisons concern mathematical content, not priority.

For one elliptic curve, Mello's November 2026 preprints give one-place Lehmer bounds of exponent one; the new cases here are higher dimension and the obstruction-index exponent $1/g$. Xie proved the periodic-point case of dynamical Manin–Mumford for lifts of Frobenius on projective space over $\mathbb{C}_p$. Over torsion fields, Habegger proved the Bogomolov property for $\mathbb{Q}(E_{\mathrm{tors}})$, and Conti and Terracini studied Sen's ramification theorem for big-image Galois representations. All of these are cited in the paper, together with work of Lehmer; Bogomolov; Ullmo; Zhang; David and Hindry; Checcoli, Veneziano, and Viada; Ghioca, Tucker, and Zhang; and Pazuki.

## Dependencies and formalization status

The proofs use only classical published theorems: Mumford's theory of abelian varieties, Elkies's infinitude of supersingular primes, Minkowski's second theorem, the crystalline comparison theorem of Faltings and Fontaine, Sen's theorems on Hodge–Tate inertia and ramification in $p$-adic Lie extensions, and local class field theory. No recent preprint is a logical dependency.

The Lean 4.36.0 + Mathlib v4.36.0 library (`Lean/FrobeniusRankBogomolovLehmer/`) verifies **87 audited declarations—all 100% unconditional**, with **zero `Hypotheses.lean`**, **zero opaque `: Prop` wrapper frameworks**, **zero `sorry`**, and **zero custom axioms** (`propext`, `Classical.choice`, and `Quot.sound` only; see [AXIOM-AUDIT.txt](Lean/AXIOM-AUDIT.txt)):
- **81 unconditional core theorems** across six modules (`MonomialAndRank.lean`, `BogomolovAndCRT.lean`, `EffectiveBogomolov.lean`, `MaximalConfigurations.lean`, `SparsityAndCocycles.lean`, and `DeepBridges.lean`) covering Hilbert hockey-stick summation (Lemma 3.1), binomial and monomial floor-division identities (Section 2.3 and Lemma 3.3), sparse packet truncation (Proposition 2.4), Frobenius precision contraction for all $Q \ge 2$ (Lemma 3.6), iterated Frobenius lifting-the-exponent congruence $(p : R)^{k+1} \mid x^{p^k} - y^{p^k}$ over any commutative ring, Vandermonde determinant nonvanishing over any integral domain, preperiodic height vanishing under $d > 1$ scaling, subpower exponent balance, two-sided level selection, harmonic cluster pigeonhole and logarithmic harmonic upper bounds (Lemmas 6.3(iii) and 9.2(ii)), multivariate Bézoutian telescoping and adjugate vanishing (Lemma 4.1), antitone dimension-stabilization pigeonhole, subspace codimension subadditivity, and obstruction-index dimension collapse (Lemmas 4.2 and 4.5), Koszul Euler characteristic vanishing, split-submodule base-change injectivity, residue-field direct-sum rank compression, and Artin-ring ideal-power corank bounds (Lemma 4.3), multilinear determinant error-column counts, Frobenius–Verschiebung rank ratios ($p^{r-b}$ and $p^{s-s_H}$), simple-variety Bézout iteration, and effective Bogomolov inversion (Theorem B(i)), quadratic sum-difference identity, abelian monodromy sum-map surjectivity, division-cover index lower bounds, and degree descent (Lemma 4.6 and Theorem B(ii)), $\mathbb{P}^1$-monomial canonical sup-norm equality (Lemma 4.7), multi-piece $Q - \ell R$ interpolation (Lemma 4.8), split-product nefness, height, and translation-shift bounds (Lemmas 4.9–4.10), inductive dimension-descent tree accumulation (Theorem B(iii)), CRT prime pigeonhole, degree-drop selection, and field-degree telescoping (Lemma 5.2), sum-to-product rearrangement and $r$-th root regulator geometric mean bounds (Theorem C(ii)), $> 4g/\varepsilon$ prime elimination (Theorem D(iii)), exact $\pi$-adic matrix commutator filtration $(1+\pi^k X)(1+\pi^l Y) - (1+\pi^l Y)(1+\pi^k X) = \pi^{k+l}(XY - YX)$ (Section 6.2), the full Lemma 8.1(i) swapping identity, extremal-tuple cone inequality, sharpened difference energy lower bound, and difference injectivity over any real or complex inner product space, cone-violating line annihilation (Lemma 8.1(ii)), torsion-fiber cancellation (Lemma 8.2), stabilizer reduction and $\mathbb{G}_m$ cyclic cancellation (Theorem E), intermediate-field descent (Section 6.1), all-primes commutator congruence identity (Section 6.2), $2 \times 2$ Cayley–Hamilton power divisibility (Section 9.2), polynomial Gauss content multiplicativity and exact $p$-adic Gauss valuation additivity on $\mathbb{Z}[X]$ (Lemma 9.1), binomial-sum and stabilizer-thickening $p$-adic valuation bounds for all primes $p \ge 2$ (Lemmas 7.3 and 9.3), genuine `1`-cocycle identities, coboundaries, and trivial-action homomorphisms together with the cocycle-extension ring annihilator (Lemma 9.4), coset well-definedness, common shift law, and exact cyclic torsion stabilizer for $Y_i := [p^{3L}](\sigma * Y') + [p^L]T^+$ (Lemma 9.5), Lucas/Gauss sparsity valuation bounds (Lemma 9.1), and elliptic elementary-divisor and low-level reduction counts (Theorem F).
- **6 unconditional headline bundle theorems** (`theorem_A`–`theorem_F` in `Paper.lean`), each proving concrete quantitative, algebraic, valuation-theoretic, and inner-product conclusions directly from the six core modules with zero hypothesis structures or opaque `Prop` assumptions.

The full algebraic-geometric, $p$-adic Hodge-theoretic, crystalline, and Sen-theoretic proofs (abelian schemes, Néron–Tate heights, Koszul $\operatorname{Ext}^n$, Faltings–Fontaine comparison, and Sen's ramification theorem) remain on paper (`[W]`).

See [PROOF-AUDIT.md](papers/effective-bogomolov-and-relative-lehmer/PROOF-AUDIT.md) for the full claim-by-claim status across all 70 pages.

## History

The proofs were first written as drafts in `research/logarithmic-torsion/` of the Eidetic Arithmetic working repository on 13 December 2026 (UTC; the evening of 12 December, US Eastern time). The first draft, the supersingular-reduction argument behind Theorem A, is commit `9357e0a58`. The effective Bogomolov draft behind Theorem B is commit `8880713f8`, and the last, the thin-torsion draft behind Theorem F, is commit `f828c982a`. The drafts were assembled into this paper on 18 December 2026 (commit `4d58c08f4`).

The Lean 4.36.0 library was added to the staging copy of this release in that repository on 18 December 2026 (commit `03eae8f0f`).

## Build and verify

Verify checksums, Lean 4.36.0 build, and axiom audit from a clean standalone clone:

```sh
bash scripts/verify.sh
```

Inside the monorepo with the shared Mathlib cache:

```sh
bash scripts/verify.sh --shared-packages ../../tools/lean/.lake/packages
```

Rebuild the 70-page PDF (three passes):

```sh
cd papers/effective-bogomolov-and-relative-lehmer
pdflatex -interaction=nonstopmode -halt-on-error Frobenius-Rank-Bogomolov-Lehmer-and-Relative-Elliptic-Heights.tex
pdflatex -interaction=nonstopmode -halt-on-error Frobenius-Rank-Bogomolov-Lehmer-and-Relative-Elliptic-Heights.tex
pdflatex -interaction=nonstopmode -halt-on-error Frobenius-Rank-Bogomolov-Lehmer-and-Relative-Elliptic-Heights.tex
```

## License

Code and Lean formalization are distributed under the [MIT License](LICENSE). The manuscript (PDF and LaTeX source) is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

Part of the Eidetic Arithmetic release program.
