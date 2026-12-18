# Frobenius Rank, Effective Bogomolov, Obstruction-Index Lehmer, and Relative Elliptic Heights

A self-contained 69-page paper on small points of abelian varieties and of dynamical systems. It proves an effective Bogomolov bound for transverse subvarieties of every abelian variety with no hypothesis on ordinary or supersingular primes, abelian Lehmer bounds up to $\varepsilon$ in the exponent from infinitely many supersingular places, and relative Lehmer bounds over torsion fields $F = K(A_{\mathrm{tors}})C$, including the full one-place bound $\widehat{h}(x) \gg_\varepsilon [F(x):F]^{-1-\varepsilon}$ for non-torsion points of an elliptic curve. Every proof is unconditional and uses only classical published theorems.

Jason Gray. Assisted by OpenAI Astra and Anthropic Claude.

[Read the paper (PDF, 69 pp.)](papers/effective-bogomolov-and-relative-lehmer/Frobenius-Rank-Bogomolov-Lehmer-and-Relative-Elliptic-Heights.pdf) · [LaTeX source](papers/effective-bogomolov-and-relative-lehmer/Frobenius-Rank-Bogomolov-Lehmer-and-Relative-Elliptic-Heights.tex)

## The results

Throughout, $K$ is a number field, $\widehat{h}$ is a Néron–Tate or canonical height, and $D$ is a degree over the base field.

- **Theorem A (Dynamical Lehmer, Bogomolov, and Manin–Mumford for lifts of Frobenius).** For a polarized endomorphism that reduces to a Frobenius power at one good place, every wandering point satisfies $\widehat{h}(P) \ge D^{-1}\exp(-C(\log 3D)^{g/(g+1)})$ when the model is smooth of relative dimension $g$. In particular this holds on every abelian variety with potentially good supersingular reduction at one place. Without smoothness, the paper proves an effective dynamical Bogomolov bound, dynamical Manin–Mumford, a degree bound for finite orbits, and a reduction criterion at any good place that needs no Frobenius hypothesis.
- **Theorem B (Effective Bogomolov on arbitrary abelian varieties).** For a transverse subvariety $V$ of any abelian variety, of degree $\delta$ and codimension $k$, the essential minimum satisfies $\widehat{h}_{\mathrm{ess}}(V) \gg \delta^{-1/k}(\log(3+\delta))^{-C}$, with an obstruction-index form, a point count on simple abelian varieties, a relative version with degree bounds for the exceptional set, and a quantitative description of the small-point locus on $A \times \mathbb{G}_m^r$.
- **Theorem C (Obstruction-index abelian Lehmer).** If $A$ has infinitely many places of good supersingular reduction, every weakly transverse point satisfies $\widehat{h}(P) \gg_\varepsilon D^{-(1+\varepsilon)/g}$. For powers of an elliptic curve whose $j$-invariant field has a real embedding, or with complex multiplication, independent points satisfy sum, product, and regulator lower bounds with exponent $D^{-1-\varepsilon}$.
- **Theorem D (Relative Lehmer over torsion fields).** Over $F = K(A_{\mathrm{tors}})C$, for instance $C = K^{\mathrm{ab}}$, with one place of potentially good supersingular reduction: one-place relative Lehmer bounds on $B \times \mathbb{G}_m^r$, a product form, and $\varepsilon$-sharp bounds and relative regulators when there are infinitely many such places.
- **Theorem E (One-place relative Lehmer for numbers).** Under the same one-place hypothesis, $h(x) \gg_\varepsilon [F(x):F]^{-1-\varepsilon}$ for every algebraic number $x$ that is not a root of unity, with a stabilizer-dependent bound on simple factors with commutative endomorphism algebra.
- **Theorem F (Full one-place relative elliptic Lehmer).** For an elliptic curve $E$ with potentially good supersingular reduction at one place, $\widehat{h}(x) \gg_\varepsilon [F(x):F]^{-1-\varepsilon}$ for every non-torsion $x \in E(\overline{\mathbb{Q}})$, in all degrees.

## Prior work

Galateau proved effective Bogomolov bounds of the same shape under the hypothesis that a positive density of primes are ordinary; Theorem B removes that hypothesis. For one elliptic curve, Mello's November 2026 preprints give one-place Lehmer bounds of exponent one; the new cases here are higher dimension and the obstruction-index exponent $1/g$. Xie proved the periodic-point case of dynamical Manin–Mumford for lifts of Frobenius on projective space over $\mathbb{C}_p$. Over torsion fields, Habegger proved the Bogomolov property for $\mathbb{Q}(E_{\mathrm{tors}})$, and Conti and Terracini studied Sen's ramification theorem for big-image Galois representations. All of these are cited in the paper, together with work of David and Hindry; Checcoli, Veneziano, and Viada; Ghioca, Tucker, and Zhang; and Pazuki.

## Dependencies and formalization status

The proofs use only classical published theorems: Mumford's theory of abelian varieties, Elkies's infinitude of supersingular primes, the crystalline comparison theorem of Faltings and Fontaine, Sen's theorems on Hodge–Tate inertia and ramification in $p$-adic Lie extensions, and local class field theory. No recent preprint is a logical dependency.

There is no Lean formalization. Every result is proved on paper only.

## Build the manuscript

```sh
cd papers/effective-bogomolov-and-relative-lehmer
pdflatex -interaction=nonstopmode -halt-on-error Frobenius-Rank-Bogomolov-Lehmer-and-Relative-Elliptic-Heights.tex
pdflatex -interaction=nonstopmode -halt-on-error Frobenius-Rank-Bogomolov-Lehmer-and-Relative-Elliptic-Heights.tex
pdflatex -interaction=nonstopmode -halt-on-error Frobenius-Rank-Bogomolov-Lehmer-and-Relative-Elliptic-Heights.tex
```

## License

Code and any future Lean formalization are distributed under the [MIT License](LICENSE). The manuscript (PDF and LaTeX source) is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

Part of the Eidetic Arithmetic release program.
