# Development history

See the [proof guide](PROOF.md) for the current argument and the
[project overview](README.md) for build instructions. These notes record intermediate
reductions, including approaches with different hypotheses. A milestone marked partial
can describe an alternative route to a result used in the final proof.

## Red, Theorem 1.2

### M0–M2. Statement and numerical arguments

The first completed step is the numerical argument in
[§4](../../papers/red/main.tex#L648). In [KTrivial.lean](Surfaces/Red/KTrivial.lean),
`SectionData.characteristic` proves that the given resolution and fiber data force
$p=5$ and $a_1=c_1=2/p$ for $p\ge5$, $p\ne6$. The exclusion of 6 is automatic
for prime characteristic. `SectionData.exclude` gives the contradiction for $p\ge7$,
using connectedness to justify restricting the special fiber calculation to the
remaining support. Coefficients are stored as their numerators over $p$.

| Part of the paper | Lean result |
| --- | --- |
| Lemmas 4.2–4.4 | [Del Pezzo bounds, verticality and horizontal degree](Surfaces/Red/Numerics/Horizontal.lean) |
| Lemmas 4.5–4.7 | [Positivity, discrepancy and self-intersection](Surfaces/Red/Numerics/Discrepancy.lean) |
| Lemmas 2.12 and 4.8 | [Connectedness of the support graph under blow-ups](Surfaces/Red/Connectedness.lean) |
| Lemma 2.19 | [Weighted count of exceptional curves of the first kind](Surfaces/Red/ReducibleFiber.lean) |
| Lemmas 4.10–4.11 and Proposition 4.12 | [Parity, uniqueness, multiplicity and the contradiction](Surfaces/Red/Numerics/FiberBound.lean) |
| Proposition 4.9 | [Numerical test with squares −3 and −2](Surfaces/Red/CharacteristicFive.lean) |

The proof of Lemma 2.19 in the model tracks the sum of multiplicity times relative
constant-field degree over all $(-1)$-curves in the fiber. After the first blow-up
the sum is at least two. Each later exceptional curve contributes at least the total
weight of the curves removed from the count. In the $1/p$ case Lemma 4.11 instead
forces a single curve of weight one.

### M3. Intersection theory

[Curve](Surfaces/Red/Intersection/Curve.lean) identifies the degree test with
TauCeti's curve intersection number. It proves invariance under a compatible
change of Cartier multiple, field-degree scaling and the lower bound for a
positive intersection with a $p$-Cartier class. [Surface](Surfaces/Red/Intersection/Surface.lean)
constructs the symmetric bilinear form on Weil divisors. Distinct prime curves have
positive intersection exactly when they meet.

[Projection](Surfaces/Red/Intersection/Projection.lean) relates the form to restriction
of line bundles and proves the contracted-curve and finite flat projection formulas.
[Adjunction](Surfaces/Red/Intersection/Adjunction.lean) computes $(K+T)T$ from the
two cohomological rank identities in `AdjointDuality`. It also proves that the
dimension of $H^0(T,\mathcal O_T)$ divides every intersection with $T$.
[Contraction](Surfaces/Red/Intersection/Contraction.lean) computes the change of
square given the canonical pullback decomposition and orthogonality.
[Nef](Surfaces/Red/Intersection/Nef.lean) proves $K^2\ge0$ from the degree test
and the existence of effective multiples of $H-nK$ for a fixed $H$ and every $n$.

### M4. Field extension and normalization

[Constants](Surfaces/Red/Constants.lean) proves geometric irreducibility from
`RegularSurface`. [Birational](Surfaces/Red/Birational.lean) proves the function
field criterion for geometric reducedness and its birational invariance.
[Detection](Surfaces/Red/Frobenius/Detection.lean) and
[Scheme](Surfaces/Red/Frobenius/Scheme.lean) reduce geometric reducedness to one
extension containing all $p$-th roots. [Descent](Surfaces/Red/Frobenius/Descent.lean)
proves descent from a field extension.

[Normalization](Surfaces/Red/Frobenius/Normalization.lean) constructs the normalized
reduction and proves normality, integrality, finiteness over the base change and
properness over the extension field. [HeightOne](Surfaces/Red/Frobenius/HeightOne.lean)
and [Principal](Surfaces/Red/Frobenius/Principal.lean) give the local algebra for §4(a).
Given a factorial base and a domain presentation of the reduced tensor product,
`normalizedEquation` produces a local equation in the integral closure.
`primePower_of_equation` computes the ideal at a height-one prime with DVR
localization and shows the equation is a unit at every other height-one prime.

### M5. The numerically trivial branch

[Resolution](Surfaces/Red/Resolution.lean) derives `SectionData` from signed
intersection identities on a regular surface. The proof uses symmetry to compute
the mixed intersection of the two pullbacks and adjunction on the section.

[Fiber](Surfaces/Red/Fiber.lean) gives a second proof of the obstruction in
Proposition 4.12. Write $H$ for the pullback of $p\overline F_b$ and let $r$
be the degree of the special point. For each component $T$, the fiber equations
and an incidence with another component give $T^2<0$. Put $d=\dim_k H^0(T,\mathcal O_T)$.
Divisibility gives $T^2\le-d$ and adjunction gives $-K\cdot T\le d$.
If $-K\cdot T>0$, minimality and positivity of the exceptional coefficients
give $H\cdot T>0$, hence $H\cdot T\ge d$. Otherwise $H\cdot T\ge0$ suffices.
Summing with multiplicities gives $2r\le c_1 r$, where $c_1$ is the numerator.
This rules out $c_1=1$ without using `FiberHistory`.
[Obstruction](Surfaces/Red/Obstruction.lean) combines this calculation with
`SupportHistory` and proves the alternative del Pezzo degree contradiction.

### M6. The other branch and assembly

[Mori](Surfaces/Red/Mori.lean) proves the zero-boundary calculation
$K_Z^2=-4\deg K_C$ from the three intersection identities for the relative and
vertical classes. It propagates nonnegativity through the contraction record.
The curve degree formula then forces geometric reducedness of the base. Smoothness
passes it to the total space. In the del Pezzo case the input is normality after
one Frobenius extension. Both branches descend through the function field.

### M7. Geometric proofs used by the two branches

1. **Adjunction.** [Euler](Surfaces/Red/Intersection/Euler.lean) tensors the
   exact sequence of a prime divisor with an invertible sheaf.
   [RiemannRoch](Surfaces/Red/Intersection/RiemannRoch.lean) differences the Euler
   characteristic to recover the Weil pairing. Surface Serre duality then gives
   $2(\chi(D)-\chi(0))=D\cdot(D-K)$ and
   $(K+T)\cdot T=2h^1(T,\mathcal O_T)-2h^0(T,\mathcal O_T)$ for every prime $T$.
   [Theory](Surfaces/Red/Intersection/Theory.lean) packages the finiteness and
   rank identities proved in M8. The vanishing of $H^2$ on the prime curves
   follows by normalization, including for singular curves.
2. **Nef square.** [Ample](Surfaces/Red/Intersection/Ample.lean) proves positivity
   on integral proper curves by pulling back sections with affine nonvanishing
   loci. [Sections](Surfaces/Red/Intersection/Sections.lean) and
   [PositiveCone](Surfaces/Red/Intersection/PositiveCone.lean) produce an effective
   polarization $H$ from the ample class in `RegularSurface`. If $K^2<0$, one can
   choose $D$ with $D^2,D\cdot H,D\cdot K>0$. For large $n$, Riemann–Roch and
   duality give an effective representative of $nD$ or $K-nD$. The first
   contradicts nefness of $-K$ and the second contradicts nefness of $H$.
3. **Cartier multiples.** [Stalk](Surfaces/Red/Frobenius/Stalk.lean) and
   [Cartier](Surfaces/Red/Frobenius/Cartier.lean) turn local equations into a
   unique Cartier divisor with Weil cycle $pD$.
   [Charts](Surfaces/Red/Frobenius/Charts.lean) proves dominance and the height-one
   condition on the normalized reduction of the Frobenius base change.
   Thus `Frobenius.normalized_p_cartier` applies to every Weil divisor there.
4. **Birational projection.** [Modification](Surfaces/Red/Intersection/Modification.lean)
   proves that a modification of proper integral curves is finite. The conductor
   contributes the same Euler characteristic correction for a line bundle and
   for the trivial bundle, so pullback preserves degree.
   [Birational](Surfaces/Red/Intersection/Birational.lean) extends this to Weil
   divisors by linearity, given the pushforward and the description of each prime
   as contracted or mapping by a modification. Flatness is unnecessary.
5. **Assembly.** `Resolution` now derives orthogonality from contraction and
   the three pullback identities. The curve branch uses the actual class of
   $pD$ on the normalized reduction. The section and fiber components use
   adjunction on the same resolution. `MoriOutput` uses the nef-square proof
   above, and `Contractions.le` uses the projection formula to compare squares.
   The older `AdjointDuality` and `EffectivePerturbations` lemmas remain available
   independently of these reductions.

### M8. Finiteness and Serre rank duality

[Cover](Surfaces/Red/Duality/Cover.lean) constructs a finite map to projective
space from sections of a common power of an ample line bundle. Finite
pushforward then gives finite-dimensional cohomology in every degree for
every finitely presented sheaf on the surface.

For $L\otimes M\simeq\omega$, [Trace](Surfaces/Red/Duality/Trace.lean) uses
the trace in `IsCanonical` to prove $h^2(L)=h^0(M)$. For the middle degree,
write $K$ for a divisor representing $\omega$ and set
$f(D)=\chi(D)-\chi(K-D)$. The trace gives $f(D)=h^1(K-D)-h^1(D)$.

1. [Curve](Surfaces/Red/Duality/Curve.lean) proves that on each prime curve,
   including singular ones, $H^1$ vanishes above a fixed degree and $H^0$
   vanishes in negative degree.
2. [Slopes](Surfaces/Red/Duality/Slopes.lean) uses restriction sequences to
   bound $h^1(B\pm nA)$ for fixed $B$ and large $n$ whenever $A$ is effective
   and meets every prime positively.
3. [Symmetry](Surfaces/Red/Duality/Symmetry.lean) uses the Euler difference
   formula from M7 to show that $f-f(0)$ is additive. Boundedness on multiples
   of $A$ forces it to vanish at $A$. Adding a large multiple of a positive
   section to any prime extends this to every divisor. Since $f(K)=-f(0)$,
   the constant is zero. This proves $h^1(L)=h^1(M)$.

`RegularSurface.serreRanks` gives the three rank identities directly from
`IsCanonical`. With a divisor representative, `RegularSurface.serreTheory`
also packages finiteness. The resolution uses the canonical bundle on its
own surface. The Mori argument uses the canonical bundle of the original
surface. Neither branch assumes the rank identities separately.

### M9. Canonical divisors under Frobenius base change

[Normalized](Surfaces/Red/Canonical/Normalized.lean) proves the implication used
in [§4 of red](../../papers/red/main.tex#L666) for finite Frobenius, **given
the finite-duality identification**. Write $Y$ for the normalization of the
reduced base change and $\pi:Y\to X$ for the projection. For $D=K_Y-\pi^*K_X$,
the hypothesis `FiniteDuality` in [Dual](Surfaces/Red/Canonical/Dual.lean)
identifies the local modules $\operatorname{Hom}_A(B,A)$ with the fractional
ideals of $D$ in a common rational trivialization. Here $B$ is a local ring
at a prime divisor on $Y$ and $A$ is the inverse image of $B$ in $k(X)$.
This hypothesis is independent of the correction divisor.

Under this hypothesis `Canonical.normalizedFormula` proves

$$\pi^*K_X\sim K_Y+(p-1)(M+F).$$

Both $M$ and $F$ are effective. The complete linear system of $M$ has no
fixed prime, and $F$ is the greatest common subdivisor of the complete
linear system of $M+F$. Geometric non-reducedness implies $M\ne0$.

1. [Generic](Surfaces/Red/Canonical/Generic.lean) shows that the two fields
   generate $k(Y)$. [DVR](Surfaces/Red/Canonical/DVR.lean) and
   [Stalks](Surfaces/Red/Canonical/Stalks.lean) lift residue generators and,
   in the ramified case, add a uniformizer to obtain local bases.
2. [Dual](Surfaces/Red/Canonical/Dual.lean) identifies the inverse dualizing
   line with the annihilator of the diagonal ideal in the tensor square.
   [Volume](Surfaces/Red/Canonical/Volume.lean) and
   [Diagonal](Surfaces/Red/Canonical/Diagonal.lean) compute the change of
   $\prod_i(1\otimes x_i-x_i\otimes1)^{p-1}$ as a determinant raised to
   $p-1$. Taking orders gives the effective correction in
   [Divisor](Surfaces/Red/Canonical/Divisor.lean).
3. [Dependence](Surfaces/Red/Canonical/Dependence.lean) produces a nonconstant
   determinant ratio in the nonreduced case. Normality and properness force
   a pole. [Moving](Surfaces/Red/Canonical/Moving.lean) uses that pole to
   exhibit a second effective divisor with a smaller coefficient at a prime.

`Canonical.pullbackFormula` proves that the corrected divisor is Cartier,
identifies its line bundle with the pullback and computes the relation on
the Cartier multiples from M7. [Resolution](Surfaces/Red/Resolution.lean)
derives orthogonality at every exceptional prime from the three pullback
identities and the coefficient equations. In [Mori](Surfaces/Red/Mori.lean),
`CurveFormula.of_canonical` takes residue-field degrees on a normal proper
curve and uses the canonical degree $2g-2$, given the divisor relation,
exact constants, the canonical representative and the pullback degree scale.

### M10. Finite duality and finite witnesses

[TraceForm](Surfaces/Red/Canonical/TraceForm.lean) chooses a rational
trivialization of the dual of a finite field extension, including purely
inseparable extensions. [Spreading](Surfaces/Red/Canonical/Spreading.lean)
proves the required integrality outside finitely many primes. In
[Existence](Surfaces/Red/Canonical/Existence.lean), `exists_duality` constructs
the Weil divisor $D$ satisfying `FiniteDuality`. For finite Frobenius,
`finite_formula` constructs $D$, the Cartier representatives and both parts
of the correction together.

[FiniteMap](Surfaces/Red/Canonical/FiniteMap.lean) proves the trace bijection
for finite pushforwards from `IsCanonical` and identifies the stalk duals
$\operatorname{Hom}_A(B,A)$ with the fractional ideals of $D$ at prime
divisors. [Counit](Surfaces/Red/Canonical/Counit.lean) extends the trace
across the normal surface. [Adjunction](Surfaces/Red/Canonical/Adjunction.lean)
proves that $\mathcal O_Y(D)$ represents the functor
$M\mapsto\operatorname{Hom}_X(\pi_*M,\mathcal O_X)$.
[Homeomorphism](Surfaces/Red/Canonical/Homeomorphism.lean) proves that the
height-one map is a homeomorphism, giving exactness of pushforward.
[Global](Surfaces/Red/Canonical/Global.lean) transports the trace on $H^2$
through the adjunction twisted by the canonical bundle of $X$.

For arbitrary $k$, [FiniteWitness](Surfaces/Red/Canonical/FiniteWitness.lean)
uses the finite support of a nilpotent tensor to find a finite height-one
extension $K/k$ detecting nonreducedness. [Extension](Surfaces/Red/Frobenius/Extension.lean)
proves the height-one property on the normalization. In
[Descent](Surfaces/Red/Canonical/Descent.lean), `Canonical.finite_model` proves
that all Weil divisors there are $p$-Cartier and produces
$$Q=D+P+(p-1)(M+F),\qquad M\ne0,$$
where the two Cartier representatives $P,Q$ give the pullback of the chosen
line bundle. The variation argument allows the field of constants to grow.

[CartierTwist](Surfaces/Red/Canonical/CartierTwist.lean) identifies the
twisted sheaf with $\mathcal O_Y(D+P)$ on the normal, possibly singular
surface. [Scalars](Surfaces/Red/Canonical/Scalars.lean) changes the field of
the trace from $k$ to $K$ even for inseparable extensions.
[`Canonical.canonical_model`](Surfaces/Red/Canonical/Model.lean) therefore
gives both the formula with $K_Y=D+P$ and `TopDual K Y` for its sheaf.
This means a single $K$-linear trace identifies maps into the sheaf with
duals of $H^2$ for all finitely presented modules. The proof uses finite
witnesses throughout. Comparison with the normalization over the full
extension $k^{1/p}$ for infinite Frobenius remains open.

### M11. Relative minimality, strict transforms and intersections

[Exceptional](Surfaces/Red/Models/Resolution/Exceptional.lean) proves finiteness of the
exceptional primes over a fixed target. [Minimal](Surfaces/Red/Models/Resolution/Minimal.lean)
shows that a morphism over the target between regular projective resolutions
is a modification. A nonisomorphism contracts a prime and strictly decreases
the exceptional count. `Desingularization.exists_minimal` starts with any
one resolution and produces a resolution below it for which every further
morphism to a regular resolution over that target is an isomorphism. This
step needs no finite generation hypothesis.

[Strict](Surfaces/Red/Models/Resolution/Strict.lean) extends the generic inverse of a
modification over a valuation stalk and spreads it to an open neighborhood.
Over a normal locally Noetherian target each prime has a unique prime above
it. The resulting linear strict transform preserves multiplicities,
effectivity and nonvanishing and is zero on primes outside that image.
[StrictLift](Surfaces/Red/Models/Resolution/StrictLift.lean) reduces the avoidance
condition to the support of the chosen moving member.

[Negativity](Surfaces/Red/Models/ExceptionalCurves/Negativity.lean) proves negative definiteness
by a sum of squares for a connected symmetric matrix with nonnegative
off-diagonal entries and a positive cycle having nonpositive intersections,
one strict. For `Resolution` the fiber coefficients supply such a cycle.
The pullback coefficients are unique and the discrepancy is nonnegative
under the minimality condition.

[Lift](Surfaces/Red/Models/Resolution/Lift.lean) uses strict transforms, the Cartier
pullback and its vanishing degrees to obtain the signed exceptional term.
[Transform](Surfaces/Red/Models/Resolution/Transform.lean) applies the sign argument
on each connected component and proves that the moving strict transform is nef from
representatives avoiding each prime. The resulting numerical formula is
$-K_A\equiv(p-1)M_A+F_A$ with $M_A$ nonzero, effective and nef, and $F_A$
effective.

### M12. Contraction formulas and termination

[Blowdown](Surfaces/Red/Models/Contractions/Blowdown.lean) constructs pushforward from
the strict transforms of the target primes. Adjunction forces the exceptional
coefficient in the canonical formula to equal one. The canonical square
increases by the degree of the constant field of the exceptional curve.
[Modification](Surfaces/Red/Models/Contractions/Modification.lean) obtains the function
field isomorphism from the dense open isomorphism.

[Run](Surfaces/Red/Models/Contractions/Run.lean) proves termination under finite generation
of the image of the intersection pairing on the starting surface. Pulling
back an orthogonal family of negative classes adds one negative direction
at each step. The resulting classes are linearly independent. Here
`Terminal` means that no step with the specified geometric data exists.
[Transport](Surfaces/Red/Models/Contractions/Transport.lean) proves that the M11 formula,
nonvanishing of its moving contribution and, when present, anticanonical
nefness survive the contractions.

### M13. Mori endpoints

[Endpoint](Surfaces/Red/Models/Contractions/Endpoint.lean) excludes the point case from
rank one, anticanonical positivity, $K^2\le 9$ and the transported formula.
For a smooth ruling with section $S$ and $K+2S$ represented by a vertical
pullback, the vertical pairing vanishes. Adjunction then gives
$K^2=-4(2g(S)-2\,[k_S:k])$. With the curve formula, nonnegative square
implies geometric reducedness. This calculation requires the ruling data
and does not construct a Mori fiber space.

### M14. Assembly and a field case without geometric inputs

In [SmallRank](Surfaces/Red/Models/Bounds/SmallRank.lean), `disjoint_simple`
uses the minimal polynomial comparison over an exact constant field.
A height-one extension of degree at most $p$ is simple, so its tensor
product with the function field is a domain. Consequently any finite
height-one witness to nonreducedness has degree at least $p^2$.
Applying this to Frobenius proves `integral_small_rank` for $p>1$ without
any hypothesis on the canonical bundle. `DegreeLE` computes the rank
using scalar restriction along the specified ring map.

[Assembly](Surfaces/Red/Assembly.lean) combines the finite witness, the
resolution calculation, termination and the endpoint arguments.
`regularCase_of_models` handles the two numerical branches separately.
Its resolution hypothesis only applies to extensions that actually
detect nonreducedness and have degree at least $p^2$.

[Reduction](Surfaces/Red/Reduction.lean) uses the global canonical divisor,
minimizes the starting resolution and constructs the strict transform.
It allows a choice $M'\in |M|$ on the normalized surface and adjusts $Q$
by $(p-1)(M'-M)$. `Canonical.nonzero_member` proves $M'\ne 0$ from properness,
normality and $M\ne 0$ effective.

### M15. Projection and Cartier pullback on a resolution

[Image](Surfaces/Red/Intersection/Image.lean) proves the projection formula
for a morphism from a proper integral curve to a proper scheme. A contracted
curve has degree zero. Otherwise the map onto its scheme-theoretic image
is finite, and the degree is multiplied by the function-field degree.
`Curve.degree` passes to both normalizations, so the curves may be singular.

[Resolution](Surfaces/Red/Intersection/Resolution.lean) factors the structure
map of a regular surface through its exact field of constants. The resulting
extension is finite. The field-degree formula and projection then give
`RegularSurface.resolution_degree` for every prime of the resolution, even
when its field of constants has grown.

[LocalPullback](Surfaces/Red/Models/Resolution/LocalPullback.lean) and
[Orders](Surfaces/Red/Models/Resolution/Orders.lean) compare rational trivializations
of the two divisor sheaves. [LocalEquation](Surfaces/Red/Models/Resolution/LocalEquation.lean)
uses affine base change for sections to compute orders of the pulled-back
local equations, including along exceptional curves.
[Cartier](Surfaces/Red/Models/Resolution/Cartier.lean) proves existence and uniqueness
of the Cartier pullback and identifies its line-bundle class. For a
modification $\sigma$ and Cartier divisor $Q$ on a normal surface,
$$
(\sigma^* Q)_{\mathrm{Weil}}=\sigma^{-1}_*(Q_{\mathrm{Weil}})+E
$$
with $E$ supported on primes mapped to closed points.
`Modification.move_cartier` supplies the corrected Cartier representative
when the chosen moving member changes.

[`Model.StrictLift.lift`](Surfaces/Red/Models/Resolution/StrictLift.lean) constructs
the exceptional difference and proves the vanishing of pullback degrees.

### M16a–M16d. Exceptional curves and negative definiteness

**M16a and M16b.** [Components](Surfaces/Red/Models/ExceptionalCurves/Components.lean) partitions
the finite set of contracted prime curves by paths of positive intersections.
For a signed exceptional divisor $G$, its part on one connected component has
the same coefficients as $G$ there. Every curve in that component is
orthogonal to the remainder.

**M16c.** Given a contracted prime $T$, [Transverse](Surfaces/Red/Models/ExceptionalCurves/Transverse.lean)
finds a noncontracted prime $J$ meeting $T$. The proof uses prime avoidance and
the principal ideal theorem at a closed point of $T$, including over finite
residue fields. Let $Q$ be a positive Cartier multiple $n\sigma(J)$.
[ExceptionalPullback](Surfaces/Red/Models/ExceptionalCurves/ExceptionalPullback.lean) proves that
$E=\sigma^*Q-nJ$ is effective and exceptional. For each contracted prime $C$,
$$
E\cdot C=-n(J\cdot C)\le 0,\qquad E\cdot T<0.
$$
The canonical model already supplies these multiples with $n=p$.

**M16d.** [Definiteness](Surfaces/Red/Models/ExceptionalCurves/Definiteness.lean) proves that all
coefficients of $E$ on the component of $T$ are positive. The sum of squares
argument from M11 gives negative definiteness on that component.
`Exceptional.square_negative` proves $G^2<0$ for every nonzero signed
exceptional divisor by removing one component at a time.
[`Model.blocks`](Surfaces/Red/Models/ExceptionalCurves/Blocks.lean) constructs the blocks used
in the lift once `Model.NoExceptionalFirstKind` is supplied. The negative
definiteness proof is independent of this last condition.

### M16e. Contraction and relative minimality

[`RegularSurface.castelnuovo`](Surfaces/Red/Models/Local/ContractionCriterion.lean)
proves the absolute contraction criterion for every `RegularSurface k X`.
Together with `ContractionMap.regular`, it gives a regular projective target
over $k$ with the same field of constants.

[`RegularSurface.first_kind_iff`](Surfaces/Red/Models/ExceptionalCurves/FirstKind.lean) proves
that a prime $E$ has genus zero and $E^2=-w(E)$ if and only if it is an
exceptional curve of the first kind. Here $w(E)=\dim_k H^0(E,\mathcal O_E)$.
On the normalization the dimension of the constants divides $w(E)$, by the
degree of the normal bundle. The genus formula then forces the normalization
defect to be zero. Over its own constants the curve has a degree-one conormal
bundle, so it is a projective line with conormal bundle $\mathcal O(1)$.

[Supporting](Surfaces/Red/Models/Projective/Supporting.lean) constructs $D=H+dE$ with
$H$ ample, $d>0$, $\mathcal O_E(D)$ trivial and $D\cdot C>0$ for every
other prime $C$.

[`Serre.vanishing`](Surfaces/Red/Duality/Serre.lean) proves
$H^1(X,B\otimes A^n)=0$ for any line bundle $B$, ample $A$ and all
sufficiently large $n$ on a regular surface as in `RegularSurface`.
Choose a section of $A^r$ with nonempty affine nonvanishing locus.
[Factors](Surfaces/Red/Duality/Factors.lean) decomposes its zero divisor
into prime curves, with multiplicities, to prove that multiplication by
the section is eventually surjective on $H^1$.
[AffineKilling](Surfaces/Red/Duality/AffineKilling.lean) uses Mayer–Vietoris
to kill a class by a power of the section, one affine open at a time.
[Propagation](Surfaces/Red/Duality/Propagation.lean) shows that at the
smallest dimension of $H^1$ among these twists, the surjections are
injective, so every class is zero. Treating each residue class modulo $r$
gives vanishing for all large exponents.

[`RegularSurface.supporting_powers`](Surfaces/Red/Models/Projective/SupportingPowers.lean)
combines this vanishing with [Extension](Surfaces/Red/Models/Projective/Extension.lean).
For every sufficiently large $m$ and every $0\le j<md$, sections of $mD-jE$
restrict surjectively to $E$. The restricted space of sections has dimension
$(j+1)w(E)$ over $k$. In particular, the same $m$ works for $j=0$ and $j=1$.

#### Projective contraction

[`LinearSystem.contract_chart`](Surfaces/Red/Models/Projective/ContractCurve.lean)
constructs a map $f:X\to Y$ to an integral projective surface over $k$.
It sends $E$ to a closed point $p$, proves $f^{-1}(p)=E$ as sets and gives
an isomorphism over $Y\setminus\{p\}$.

* [Restriction](Surfaces/Red/Models/Projective/Restriction.lean) lifts the unit on $E$
  to a section $s$ of $mD$ that generates the bundle everywhere along $E$.
  [Cutting](Surfaces/Red/Models/Projective/Cutting.lean) multiplies sections of $mH$
  by the canonical section of $mdE$. The resulting nonvanishing loci are
  affine and cover $X\setminus E$.
* [ProjectiveImage](Surfaces/Red/Models/Projective/ProjectiveImage.lean) uses these
  sections as projective coordinates, then takes the relative normalization
  of projective space in $X$. [FiniteImage](Surfaces/Red/Models/Projective/FiniteImage.lean)
  proves finiteness over projective space. Away from $E$, properness and
  affineness give quasi-finiteness, so Zariski's main theorem gives the
  isomorphism. For the affine chart $W$ containing $p$ the map on functions
  $\Gamma(W,\mathcal O_Y)\to\Gamma(V,\mathcal O_X)$ is an isomorphism,
  where $V=f^{-1}(W)=X_s$.

#### The local ring at the image point

Write $I=\mathcal I_E$ and $J=\Gamma(V,I)$. [ImagePoint](Surfaces/Red/Models/Local/ImagePoint.lean)
identifies the maximal ideal at $p$ with the extension of $J$ to the stalk.
[ChartConstants](Surfaces/Red/Models/Local/ChartConstants.lean) lifts all functions
on $E$ to $V$. [Conormal](Surfaces/Red/Models/Local/Conormal.lean) proves that
$H^0(E,I/I^2)$ has dimension two over the field $\Gamma(E,\mathcal O_E)$.
Using [ConormalKernel](Surfaces/Red/Models/Local/ConormalKernel.lean),
[`LinearSystem.first_order`](Surfaces/Red/Models/Local/FirstOrder.lean) finds
$a,b\in J$ such that
$$
J\subseteq (a,b)+\Gamma(V,I^2).
$$

[`LinearSystem.square_chart`](Surfaces/Red/Models/Local/ContractionCriterion.lean)
proves $\Gamma(V,I^2)=J^2$ after shrinking $W$ around $p$ and replacing
$V$ by its inverse image. This suffices because the goal concerns the
stalk at $p$. The proof works on the nonaffine open $V$ as follows.

1. [ChartExtension](Surfaces/Red/Models/Local/ChartExtension.lean) extends a
   first cohomology class to $X$ after twists that preserve sections on
   $V$. [ChartSplitting](Surfaces/Red/Models/Local/ChartSplitting.lean) uses
   vanishing for large supporting powers and Mayer–Vietoris. For every
   cover $V=U_1\cup U_2$, each function on the overlap is a difference
   of restrictions from $U_1$ and $U_2$.
2. [ConormalPair](Surfaces/Red/Models/Local/ConormalPair.lean) uses the two
   homogeneous coordinates on $\mathbb P^1$ over the constants of $E$.
   [ChartPair](Surfaces/Red/Models/Local/ChartPair.lean) lifts them after twisting
   and divides out the twist on $V$. The resulting two sections of $I$
   generate near $E$. By properness, [ChartShrink](Surfaces/Red/Models/Local/ChartShrink.lean)
   finds a basic open around $p$ whose inverse image lies in this neighborhood.
   [ChartBasic](Surfaces/Red/Models/Local/ChartBasic.lean) shows that the smaller
   inverse image is still a supporting chart.
3. [CartierDivision](Surfaces/Red/Models/Local/CartierDivision.lean) divides a
   section of $I^2$ by each local generator on its generating locus.
   [ChartSquare](Surfaces/Red/Models/Local/ChartSquare.lean) splits the overlap
   function and glues the adjusted quotients into sections of $I$.
   Nakayama's lemma now gives at most two generators at $p$.

[Descent](Surfaces/Red/Models/Resolution/Descent.lean) proves that a modification to
a normal integral surface preserves functions on every open. A resolution
map constant on its fibres descends uniquely. Applying this to the contraction,
[`Minimal.no_first_kind`](Surfaces/Red/Models/Local/ContractionCriterion.lean)
excludes contracted primes of genus zero with self-intersection equal to
minus their weight. [`Minimal.geometry_of_comparisons`](Surfaces/Red/Reduction.lean)
uses the criterion directly in the reduction.

### M16f. Numerical finiteness and the geometric Picard group (partial)

Write $N(X)$ for the image of the integral intersection pairing on Weil
divisors. The termination proof uses finite generation of $N(X)$ and of
the numerical group of a resolution $Y$ of the normalized height-one
change $Z$. The second follows from the first.

* [Numerical](Surfaces/Red/Intersection/Numerical.lean) identifies the
  kernel of the pairing with numerical triviality tested on all integral
  closed curves. Proper pullback therefore acts on numerical classes,
  including when the exact fields of constants differ.
* [PrimeSupport](Surfaces/Red/Intersection/PrimeSupport.lean) identifies
  the primes occurring in a total transform. For $Y\to Z\to X$, the
  second map is a homeomorphism and the first is a modification. Each
  nonexceptional prime occurs with nonzero multiplicity in the pullback
  of its image. All other terms in that pullback are exceptional.
* [FinitePullback](Surfaces/Red/Intersection/FinitePullback.lean) tests a
  class on $Y$ against pullbacks from $X$ and the finitely many exceptional
  primes. Vanishing on these tests implies vanishing against every prime,
  by cancellation of the nonzero multiplicity in $\mathbb Z$. This gives
  an injection into $\operatorname{Hom}(N(X),\mathbb Z)\oplus\mathbb Z^r$,
  where $r$ counts the exceptional primes.
  [`finite_witness_resolution`](Surfaces/Red/Models/Bounds/NumericalFiniteness.lean)
  applies this to every resolution of the finite witness.

For the original surface, let $W$ be the normalization of
$(X_{\bar k})_{\mathrm{red}}$. Lean proves
$$
\operatorname{Pic}(W)/2\operatorname{Pic}(W)\text{ finite}
\quad\Longrightarrow\quad N(X)\text{ finitely generated}.
$$
[GeometricCurve](Surfaces/Red/Intersection/GeometricCurve.lean) lifts
each prime curve to a dominating integral curve on $W$.
[DetectDegree](Surfaces/Red/Intersection/DetectDegree.lean) shows that
positive degree remains positive there by subtracting an ample class
from a sufficiently high multiple and taking a section. Applying this
also to the inverse bundle detects either sign. In particular, the proof
allows nonreduced base changes.

[PowerClasses](Surfaces/Red/Intersection/PowerClasses.lean) shows that
integer-valued homomorphisms on a group with finite quotient modulo
$n$th powers are determined by finitely many representatives for $n>1$.
A homomorphism vanishing on these representatives has values divisible
by every $n^m$, hence is zero. Evaluating geometric line bundles against
all such homomorphisms gives a map into a finitely generated double dual.
The curve tests show that its kernel on divisors lies in the kernel of
the intersection pairing.

**Open step.** [`GeometricSquares`](Surfaces/Red/Models/Bounds/NumericalFiniteness.lean)
is the assertion that $\operatorname{Pic}(W)/2\operatorname{Pic}(W)$ is
finite. [`regularCase_of_geometric_squares`](Surfaces/Red/GeometricReduction.lean)
uses it to supply the finite generation proof for each resolution chosen
in the reduction and for the original surface.

### M16g. The Kummer boundary (partial)

For a scheme $S$ on which $2$ is invertible,
[Sequence](Surfaces/Red/Kummer/Etale/Sequence.lean) constructs the short exact
sequence of abelian sheaves on the big étale site
$$
0\longrightarrow\mu_2\longrightarrow\mathbb G_m
\xrightarrow{u\mapsto u^2}\mathbb G_m\longrightarrow 0.
$$
Here $\mu_2$ is the kernel of squaring. TauCeti supplies étale local square
roots. Lean proves that the connecting map vanishes on a degree-one class
exactly when that class is a double. [Classes](Surfaces/Red/Kummer/Etale/Classes.lean)
therefore gives an injection
$$
H^1_{\mathrm{ét}}(S,\mathbb G_m)/2H^1_{\mathrm{ét}}(S,\mathbb G_m)
\hookrightarrow H^2_{\mathrm{ét}}(S,\mu_2).
$$

[Geometric](Surfaces/Red/Kummer/Etale/Geometric.lean) verifies invertibility
of $2$ on $W$ for $p>2$. M16h and M16i identify
the source of this injection with the Picard group modulo squares.

### M16h. The Picard homomorphism

For every scheme $S$, Lean proves that taking the class of the frame torsor
defines an injective group homomorphism
$$
\operatorname{Pic}(S)\hookrightarrow H^1_{\mathrm{ét}}(S,\mathbb G_m).
$$

* [Resize](Surfaces/Red/Kummer/Picard/Resize.lean) proves that enlarging the universe
  of sections preserves torsor classes. A nonempty fiber is in bijection
  with the acting group. [Frames](Surfaces/Red/Kummer/Picard/Frames.lean) uses this
  to identify TauCeti's ordinary units torsors with classes in M16g's
  cohomology group.
* [Addition](Surfaces/Red/Kummer/Picard/Addition.lean) shows that an equivariant
  pairing of torsors adds their classes in $H^1$. The proof uses the two
  projections from a direct sum of coefficient sheaves and their sum.
  [Tensor](Surfaces/Red/Kummer/Picard/Tensor.lean) constructs this pairing on
  frames and checks compatibility with restriction and multiplication by
  units. [Homomorphism](Surfaces/Red/Kummer/Picard/Homomorphism.lean) proves the group law and
  injectivity.
* [Cocycle](Surfaces/Red/Kummer/Descent/Cocycle.lean) extracts transition functions
  from local sections and proves that two torsors with matching transition
  functions are isomorphic. [Units](Surfaces/Red/Kummer/Descent/Units.lean)
  proves that an étale cover by affine schemes suffices to find such sections.

### M16i. Effective descent and the Picard isomorphism

[EtalePicard](Surfaces/Red/Kummer/Picard/EtalePicard.lean) proves that every étale
units torsor on a scheme $S$ is the frame torsor of a line bundle.
Consequently `picardHom_surjective` completes the proof of bijectivity.
The equivalence `etalePicard S` sends a line bundle to its frame class on
the big étale site.

$$
\operatorname{Pic}(S)\simeq H^1_{\mathrm{ét}}(S,\mathbb G_m).
$$

1. [Datum](Surfaces/Red/Kummer/Descent/Datum.lean) turns a units cocycle into descent
   data for trivial line bundles. The frame action uses the inverse unit.
   [Compare](Surfaces/Red/Kummer/Descent/Compare.lean),
   [Realize](Surfaces/Red/Kummer/Descent/Realize.lean) and
   [Effectivity](Surfaces/Red/Kummer/Descent/Effectivity.lean) check that the frames
   of the descended sheaf recover the original cocycle.
2. Over an affine base, [Sigma](Surfaces/Red/Kummer/Descent/Sigma.lean) takes a finite
   subcover by affine schemes with sections. Their disjoint union is affine
   and gives one surjective étale map. [Local](Surfaces/Red/Kummer/Descent/Local.lean)
   applies TauCeti's faithfully flat descent and proves the descended sheaf
   is invertible. The torsor therefore has Zariski local sections.
3. [Restriction](Surfaces/Red/Kummer/Descent/Restriction.lean) restricts the torsor
   to each affine open of an arbitrary base.
   [Trivialize](Surfaces/Red/Kummer/Descent/Trivialize.lean) assembles a Zariski cover
   with sections. Zariski descent then gives a line bundle on $S$.
4. For a prescribed cocycle, [Symbols](Surfaces/Red/Kummer/Descent/Symbols.lean)
   sheafifies formal translates of the local sections.
   [EffectiveUnits](Surfaces/Red/Kummer/Descent/EffectiveUnits.lean) transports these
   sections to frames and proves `effectiveUnits S` on the original cover.

**Remaining numerical input.** Given finiteness of $H^2_{\mathrm{ét}}(S,\mu_2)$
for normal integral proper schemes over $\bar k$ on which $2$ is invertible,
`geometric_squares_of_finite_H2 fin` supplies the first argument of
`regularCase_of_geometric_squares`. For an individual surface the Kummer
argument only uses this finiteness on $W$.

### M16j. Degree-two étale finiteness (partial)

For every scheme $S$ on which $2$ is invertible, Lean now constructs the injection
$$
\operatorname{Pic}(S)/2\operatorname{Pic}(S)
  \hookrightarrow H^2(S_{\mathrm{ét}},\mathbb Z/2)
$$
with constant coefficients on the **small** étale site.

* [SmallSite](Surfaces/Red/Kummer/Etale/SmallSite.lean) proves that restricting abelian sheaves
  from the big étale site to the small site preserves cohomology in every degree.
  Restriction is exact, its left adjoint is exact, and that left adjoint preserves
  the constant integers. The comparison follows by adjunction for Ext.
* [Signs](Surfaces/Red/Kummer/Etale/Signs.lean) proves that a square root of unity is locally
  $1$ or $-1$ by working in the local ring at each point.
  [Constant](Surfaces/Red/Kummer/Etale/Constant.lean) shows that the sign map identifies
  the constant sheaf $\mathbb Z/2$ with the restriction of the kernel of squaring.
  [ModTwo](Surfaces/Red/Kummer/Etale/ModTwo.lean) combines the two comparisons and proves
  that the original degree-two group is killed by two.
* [Point](Surfaces/Red/Kummer/Etale/Point.lean) proves higher étale vanishing over a separably
  closed field in the universe of coefficients used here.
  [AffineProper](Surfaces/Red/Kummer/Etale/AffineProper.lean) proves vanishing in the affine
  integral proper case over an algebraically closed field. Such a scheme is a point.
  This argument does not apply to general affine opens in a surface, which need
  not be proper.
* [Brauer](Surfaces/Red/Kummer/Etale/Brauer.lean) identifies the Kummer image with the
  Picard group modulo squares. Finiteness of the entire degree-two group is
  equivalent to finiteness of both that image and the two-torsion in
  $H^2_{\mathrm{ét}}(S,\mathbb G_m)$. The numerical argument only uses the image.

**Open surface case.** [Surface](Surfaces/Red/Kummer/Etale/Surface.lean) proves that $W$
has dimension two and admits an ample class. The term
`geometric_squares_of_surface_modTwo fin` supplies the numerical input to
`regularCase_of_geometric_squares` if `fin` proves finiteness of
`Kummer.modTwoH S 2` for normal integral proper surfaces over the algebraic
closure with an ample class and invertible $2$. This finiteness theorem is
still an explicit hypothesis.

### M16k. The Kummer image on a dense open

Let $S$ be a normal integral surface of finite type over a field, with $2$
invertible. For a nonempty open $U$ write $I_U$ for the image of
$\operatorname{Pic}(S)\to\mathrm{CH}_1(U)$, taking the underlying Weil class
and restricting it to $U$. The following conditions are equivalent.

1. The Kummer image on $S$ is finite.
2. For any fixed nonempty open $U$, the group $I_U/2I_U$ is finite.
3. Some nonempty affine open $V$ satisfies $I_V=2I_V$.

[BoundaryCurves](Surfaces/Red/Kummer/Affine/BoundaryCurves.lean) proves that the kernel
of the map to $I_U$ is finitely generated. Normality gives injectivity into
the Weil class group, and Chow localization bounds the kernel by the classes
of the finitely many boundary curves.
[Doubles](Surfaces/Red/Kummer/Affine/Doubles.lean) proves the group-theoretic step.
[Localization](Surfaces/Red/Kummer/Affine/Localization.lean) proves
`finite_image_iff_restricted` and `finite_image_iff_divisibleOpen`.
To obtain $V$, choose finitely many representatives modulo squares and remove
the supports of their cycles, then take an affine neighborhood of the generic
point. The half of each restricted class must itself come from $S$. A half in
the ambient Chow group alone need not lie in $I_V$.

[AffineChart](Surfaces/Red/Kummer/Affine/AffineChart.lean) proves two special cases.
On a regular surface, the map onto $\mathrm{CH}_1(U)$ is surjective and for
affine $U$ this group identifies with the Picard group of the coordinate ring.
On a normal surface with one nonempty factorial affine chart the whole Picard
group is finitely generated, since the Chow group on that chart vanishes.

[GeometricOpen](Surfaces/Red/Kummer/Affine/GeometricOpen.lean) proves
`geometricSquares_iff_divisibleOpen` on the normalized geometric base change
$W$. Given `div : 7 ≤ p → ∀ h : RegularSurface k X, GeometricDivisibleOpen h`,
the first input of `regularCase_of_geometric_squares` can be supplied by
`fun hp h ↦ (geometricSquares_iff_divisibleOpen h).mpr (div hp h)`.
This Picard argument works independently of étale finiteness.
The factorial chart hypothesis is only a sufficient condition.

### M16l. Odd Cartier indices and smooth affine charts

For the geometric normalization $W$ in Red, the extension condition on halves
in M16k can be removed in odd characteristic. The proof uses the regularity
of the original surface.

* [Separable](Surfaces/Red/Kummer/Affine/Separable.lean) proves that a separable
  algebraic extension preserves regularity, even for an infinite extension.
  The extended prime ideal is radical. Localizing at a prime above it gives
  the maximal ideal by incomparability, so regularity ascends by flatness.
* [OddPowers](Surfaces/Red/Kummer/Affine/OddPowers.lean) and
  [GeometricStalks](Surfaces/Red/Kummer/Affine/GeometricStalks.lean) factor the map
  through the separable part of the extension. Each element of a stalk upstairs
  has an odd power in the factorial stalk downstairs. The exponent may depend
  on the element.
* [OddCartier](Surfaces/Red/Kummer/Affine/OddCartier.lean) constructs local equations
  for odd multiples of a prime divisor. A finite subcover gives one odd
  multiple for that prime. Summing over the finite support gives
  `NormalizedChange.oddCartier` for every Weil divisor.
* [OddQuotient](Surfaces/Red/Kummer/Affine/OddQuotient.lean) and
  [ChowTwo](Surfaces/Red/Kummer/Affine/ChowTwo.lean) give the isomorphisms
  $\operatorname{Pic}(W)/2 \simeq \mathrm{CH}_1(W)/2$ and
  $I_U/2I_U \simeq \mathrm{CH}_1(U)/2$ for an open $U$. For example, if
  $2b\in I_U$ and $nb\in I_U$ for $n=2m+1$, then
  $b=nb-m(2b)\in I_U$.

[SmoothChart](Surfaces/Red/Kummer/Affine/SmoothChart.lean) and
[GeometricChart](Surfaces/Red/Kummer/Affine/GeometricChart.lean) show that
`GeometricSquares h` is equivalent to the existence of one nonempty smooth
affine open $V\subset W$ on which every invertible module over the coordinate
ring has a square root. Equivalently, on any fixed nonempty smooth affine
chart it suffices to prove finiteness modulo squares.

**Open input.** The term `geometric_squares_of_smooth_affine fin` supplies the
first argument of `regularCase_of_geometric_squares` if `fin` proves that
$\operatorname{Pic}(A)/2$ is finite for coordinate rings of smooth integral
affine surfaces over the algebraic closure. The existence of a smooth affine
chart is proved. Finiteness for such rings in general remains unproved.

### M16m. Restriction to the generic curve

Let $K$ be algebraically closed and let $A$ be the coordinate ring of a smooth
integral affine surface over $K$. A [good pencil](Surfaces/Red/Kummer/Pencils/Pencil.lean)
is a transcendental element $t\in A$ such that $t-a$ is prime or a unit for all
but finitely many $a\in K$. Write $B$ for the localization of $A$ obtained by
inverting all nonzero polynomials in $t$. For every good pencil Lean proves

$$
  \operatorname{Pic}(A)/2\text{ is finite}
  \quad\Longleftrightarrow\quad
  \operatorname{Cl}(B)/2\text{ is finite}.
$$

* [GenericRestriction](Surfaces/Red/Kummer/Pencils/GenericRestriction.lean) constructs
  restriction on Weil classes from the isomorphisms on stalks. It proves
  surjectivity and represents every kernel class by a divisor supported on
  the omitted primes.
* [VerticalPrimes](Surfaces/Red/Kummer/Pencils/VerticalPrimes.lean) proves that a prime
  element has multiplicity one at its unique height-one prime and contributes
  zero to the class group. Each nonzero exceptional equation contains only
  finitely many height-one primes in its zero locus. Thus the kernel is
  finitely generated even though infinitely many fibers have been removed.
  [LocalizePicard](Surfaces/Red/Kummer/Pencils/LocalizePicard.lean) transfers this
  result to the Picard groups of regular rings of dimension at most two.
* [Pencil](Surfaces/Red/Kummer/Pencils/Pencil.lean) proves that $B$ is a Dedekind
  domain of finite type over $K(t)$. A maximal ideal of $A$ gives a value
  of $t$ in $K$, so no maximal ideal survives the localization.
  [GenericClasses](Surfaces/Red/Kummer/ClassGroups/GenericClasses.lean) identifies the
  remaining quotient with the ideal class group modulo squares.
* [CurveNorm](Surfaces/Red/Kummer/ClassGroups/CurveNorm.lean) proves descent of finiteness
  from a finite torsion-free extension of Dedekind domains of odd rank.
  Extension followed by norm raises a class to that rank, hence acts as the
  identity modulo squares. In particular, a cover of this kind with principal
  ideals suffices. [PlanePencil](Surfaces/Red/Kummer/Pencils/PlanePencil.lean) checks
  the coordinate projection on the affine plane, with generic ring $K(t)[y]$.

**Inputs to the generic curve argument.** For $K=\bar k$,
`geometric_squares_of_pencils pick fin` supplies the first argument of
`regularCase_of_geometric_squares` given both of the following.

1. `pick : Kummer.SurfacePencils K` chooses a good pencil on each regular
   integral affine surface of finite type over $K$. M16n proves this.
2. `fin : Kummer.CurveClasses K` proves finiteness of the ideal class group
   modulo squares for each Dedekind domain of finite type over $K(t)$.

### M16n. Existence of a global pencil

**Proved.** For an algebraically closed field $K$ and a finite type
$K$-domain $A$ of dimension two,
[`global_pencil`](Surfaces/Red/Kummer/Pencils/GlobalPencil.lean) gives a transcendental
$t\in A$ such that $t-a$ is prime or a unit for all but finitely many $a\in K$.
This proves `SurfacePencils K` even without regularity of the surface.

The proof chooses two elements of $A$ whose differentials form a basis at
the generic point. The Jacobian criterion gives a standard étale chart after
shrinking. Both plane coordinates remain regular on the original surface,
so the linear form $x-my$ also extends.

Write $K=\bar k$. [OpenPencil](Surfaces/Red/Kummer/Pencils/OpenPencil.lean) proves
that the parameter may be a rational function regular on a single nonempty
principal open. The omitted divisor has only finitely many components, so
M16m transfers finiteness back to the original regular affine surface.

* [PlaneChart](Surfaces/Red/Kummer/Pencils/PlaneChart.lean) constructs a nonempty
  principal open standard étale over $K[x,y]$. Generic smoothness gives
  the chart, and the heights of maximal ideals show that it has two coordinates.
* [LineFiber](Surfaces/Red/Kummer/Pencils/LineFiber.lean) and
  [LineComponents](Surfaces/Red/Kummer/Pencils/LineComponents.lean) treat the lines
  $x-my=a$. Flatness embeds the ring of each section into the étale algebra
  over the function field of the line. Every section is reduced. For each
  slope $m$, all but finitely many sections meet the generic point of their
  line. For those sections, trivial idempotents in the étale algebra imply
  that $x-my-a$ is prime.
* [PencilOpen](Surfaces/Red/Kummer/Pencils/PencilOpen.lean) handles a parameter
  already regular on the whole surface. If it gives a good pencil on $D(d)$,
  it gives one globally. Associated primes of $A/(d)$ bound the exceptional
  values where cancellation could fail. The file also proves the projection
  case for cylinders and their nonempty localizations.

#### Irreducibility of line sections

Lean proves both `LineFibers K` and `ParallelLines K`. For an integral
standard étale plane chart, the algebra over the generic point of $x-my=a$
is a domain off the zero set of a nonzero polynomial in $m,a$.

1. [FactorLift](Surfaces/Red/Kummer/Lines/FactorLift.lean) proves descent of monic
   factors by Hensel uniqueness. If the polynomial at the origin is separable
   and defined over the algebraically closed constants, the factors there
   descend. Their unique power series lifts then force every coefficient of
   a polynomial factor to descend.
2. [Radial](Surfaces/Red/Kummer/Lines/Radial.lean) substitutes $x=c+mT$, $y=d+T$.
   Evaluating $m=(x-c)/(y-d)$ and $T=y-d$ recovers the original polynomial.
   At suitable centers $(c,d)$ the specialization at $T=0$ is separable.
   Step 1 therefore proves irreducibility for transcendental slope even
   after extending the coefficient field.
3. [BoundedFactors](Surfaces/Red/Kummer/Lines/BoundedFactors.lean) bounds both
   variable degrees of possible factors and collects factorizations into
   a finite type algebra. [SpreadFactors](Surfaces/Red/Kummer/Lines/SpreadFactors.lean)
   applies Chevalley's theorem. A dense family of bad parameters would
   contain a principal open, contradicting step 2.
4. [Bertini](Surfaces/Red/Kummer/Lines/Bertini.lean) proves irreducibility for
   general lines. [LineResidue](Surfaces/Red/Kummer/Lines/LineResidue.lean) applies
   it to the minimal polynomial of the étale generator and clears denominators
   to rule out nontrivial idempotents. Choosing one slope gives a pencil,
   and cancellation along the boundary gives the global assertion.

### M16o. Separable covers of the line

Put $F=K(t)$. In odd exponential characteristic,
[curve_classes_iff_separable](Surfaces/Red/Kummer/ClassGroups/CurveNormalization.lean)
proves the equivalence

$$
  \texttt{CurveClasses}\ K
  \quad\Longleftrightarrow\quad
  \texttt{SeparableClasses}\ F.
$$

Noether normalization makes any nonfield affine Dedekind domain over $F$
finite over $F[u]$. It is the integral closure in its fraction field $L$.
Let $E$ be the maximal separable subextension of $L/F(u)$.
[SeparableClasses](Surfaces/Red/Kummer/ClassGroups/SeparableClasses.lean) proves that
every element of the normalization in $L$ has an odd power in the
normalization in $E$. [OddClasses](Surfaces/Red/Kummer/ClassGroups/OddClasses.lean)
passes this property to ideal classes using two generators and the identity
$(x,y)^n=(x^n,y^n)$ in a Dedekind domain. Extension therefore surjects
modulo squares. Conversely, the normalization in any finite separable
extension is a finite $F[u]$-module, so the original curve input applies.

**Open input.** For every finite separable extension $E/F(u)$, prove that the
integral closure of $F[u]$ in $E$ has finite ideal class group modulo squares.
The theorem [geometric_squares_of_separable_classes](Surfaces/Red/Kummer/Pencils/GeometricLines.lean)
uses this input alone to supply the numerical argument of
`regularCase_of_geometric_squares`.

### Remaining geometric inputs

The three fields of [`ResolutionInputs`](Surfaces/Red/Reduction.lean) are unproved.

1. **`resolve`** requires one regular projective resolution of the normalized
   finite change over its field of constants. On a relatively minimal resolution
   it requires Serre theory, canonical comparison on strict transforms,
   a moving member with avoidance and the point or section-and-fiber
   alternative of §4. M16e supplies the exceptional-curve exclusion in
   the strict lift. M16f supplies finite generation on the resolution
   from the next input.
2. **`finite`** requires finite generation of numerical divisor classes on
   the original surface. M16f reduces this to `GeometricSquares`. M16g–M16j reduce
   this to the degree-two étale finiteness input above. M16k gives the equivalent
   affine-open condition for `GeometricSquares`. M16l removes the restriction
   to global classes and reduces the question to smooth affine surfaces.
   M16m separates the choice of a pencil from finiteness on its generic curve.
   M16n proves the pencil choice. M16o leaves finiteness modulo squares
   for class groups of finite separable covers.
3. **`classify`** requires the terminal geometry of the nontrivial branch.
   This includes finding a curve to contract in the nonterminal case,
   verifying the geometry of a step, and proving normality after Frobenius or
   constructing a smooth ruling with its section, twist and curve formula.
   A ruling without a section needs another argument, such as the relative
   intersection identities used in [Mori](Surfaces/Red/Mori.lean).

Following the paper through a separable closure also requires the transfer
properties in [`regularCase_of_extension`](Surfaces/Red/RegularCase.lean).

### M17. The conditional theorem

[Main.lean](Surfaces/Red/Main.lean) combines the separable class group reduction with
the resolution and classification hypotheses. Both the model and resolution routes
use [`ClassificationHypothesis.reduced`](Surfaces/Red/Assembly.lean).
The [proof guide](PROOF.md) follows the route used by `regularCase_conditional`.

#### Module layout

The public import `Surfaces` and declaration names are unchanged. Direct imports in
`Surfaces.Red.Kummer` and `Surfaces.Red.Models` now include a topic directory.
For instance, use `Surfaces.Red.Models.Contractions.Run` for the termination proof.
The old `Kummer.Picard` and `Kummer.Descent` modules are now
`Kummer.Picard.Homomorphism` and `Kummer.Descent.Units`.

| Topic | Contents |
| --- | --- |
| [Kummer/Etale](Surfaces/Red/Kummer/Etale) | Kummer sequence, étale sites and cohomological finiteness |
| [Kummer/Picard](Surfaces/Red/Kummer/Picard) | Frames and the Picard comparison |
| [Kummer/Descent](Surfaces/Red/Kummer/Descent) | Cocycles, units and effective descent |
| [Kummer/Affine](Surfaces/Red/Kummer/Affine) | Affine charts and odd Cartier multiples |
| [Kummer/Pencils](Surfaces/Red/Kummer/Pencils) | Generic restriction and global pencils |
| [Kummer/Lines](Surfaces/Red/Kummer/Lines) | Irreducibility of plane sections |
| [Kummer/ClassGroups](Surfaces/Red/Kummer/ClassGroups) | Normalization and separable covers |
| [Models/Bounds](Surfaces/Red/Models/Bounds) | Numerical finiteness and small Frobenius degree |
| [Models/Contractions](Surfaces/Red/Models/Contractions) | Blowdowns, termination and endpoints |
| [Models/Resolution](Surfaces/Red/Models/Resolution) | Relative minimality, pullbacks and strict transforms |
| [Models/ExceptionalCurves](Surfaces/Red/Models/ExceptionalCurves) | Negative definiteness and curves of the first kind |
| [Models/Projective](Surfaces/Red/Models/Projective) | Supporting divisors and projective contractions |
| [Models/Local](Surfaces/Red/Models/Local) | Local rings and the contraction criterion |
| [Separable](Surfaces/Red/Separable) | Regularity, zero degrees, canonical bundles and field descent |

### M18a–M18b. Statement and hypothesis checks

[RedValidation.lean](RedValidation.lean) proves uniqueness of the canonical module,
invariance of the degree tests and the equivalence between the resolution input
and the numerically trivial branch under numerical finiteness. It also verifies a
version of the reduction using one birational model in the nontrivial branch.
The [report](VALIDATION.md) explains the limits of these conclusions.

### M18b.1. Resolution geometry

[Seven separate inputs](PROOF.md#seven-resolution-inputs) now suffice for the
resolution field. [ResolutionReduction](Surfaces/Red/ResolutionReduction.lean)
works before testing geometric reducedness. The [validation report](VALIDATION.md)
records the remaining assumptions and their scope.

### M18b.2a–M18b.2c. Local intersections and horizontal degrees

The [assumption register](ASSUMPTIONS.md) traces the §4 inputs to the paper.
[Exceptional intersections](Surfaces/Red/NumericalResolution.lean) suffice for
the signed equations used in the obstruction. [Horizontal degrees](Surfaces/Red/HorizontalDegrees.lean)
now follow from the fiber equation and adjunction before applying any section
criterion. The [intersection theorem](Surfaces/Red/Main.lean#L45) and the older
global formulation share the numerical proof. Later steps address the
geometric criteria and parity.

### M18b.2d. From horizontal degree one to a section

[`CurveRuling`](Surfaces/Red/Models/Resolution/PrimeDegree.lean) now measures
the degree of each prime over the normal base by the function field extension.
Lean proves the isomorphism criterion, weight one and contraction at degree zero.
[`FiberGeometry`](Surfaces/Red/FiberGeometry.lean) supplies the earlier
intersection package to [the conditional theorem](Surfaces/Red/Main.lean#L52).
The [validation report](VALIDATION.md#m18b2d-the-section-criterion) records
the remaining comparison and parity assumptions.

### M18b.2e. Degree of the closed point under the general fiber

[`ClosedRulingFiber`](Surfaces/Red/Models/Resolution/ClosedRulingFiber.lean#L55)
identifies the factor in the intersection equation with the residue degree
at the image of the generic point of the fiber. Lean derives contraction
and, over a separably closed field with $p\ne2$, oddness.
[The conditional theorem](Surfaces/Red/Main.lean#L59) uses this argument
over every finite extension in the resolution inputs. The
[validation report](VALIDATION.md#m18b2e-residue-degrees) distinguishes
this step from the field reduction in M18b.2f.

### M18b.2f. Passage to a separable closure

[The general-field theorem](Surfaces/Red/Main.lean#L92) makes the
[reduction of §4](../../papers/red/main.tex#L660) over $K=k^{\rm sep}$ and
keeps the classification over $k$. The [field change modules](Surfaces/Red/Separable)
prove ascent of the surface conditions, preservation of numerical triviality,
the canonical class comparison and descent of the trivial branch. They also
use the same class group hypothesis for both termination arguments.
[Canonical existence](Surfaces/Red/Separable/Reduction.lean#L48) on the extended
surface remains conditional. The [validation report](VALIDATION.md#m18b2f-separable-closure)
gives its precise strength and a second proof with narrower finiteness and
classification hypotheses.

### M18b.2g. Consolidation and branch audit

[The consolidated theorem](Surfaces/Red/Main.lean#L67) uses numerical
finiteness on $X_{k^{\rm sep}}$, canonical existence there and the seven
geometric inputs over the separable closure in §4. For §5 it takes
[one model](Surfaces/Red/Assembly.lean#L29) over $k$. The earlier theorem
now constructs these inputs. The [validation report](VALIDATION.md#m18b2g-branch-assumptions)
checks the two branches separately and identifies the strength of the curve
formula for a fixed smooth ruling with section and nonpositive base degree.

### M18c. Curve duality

The [curve theorem](Surfaces/Red/Canonical/Curve.lean#L140) derives the
degree formula from Serre duality on a normal proper integral curve with exact
constants. The [normalized correction](Surfaces/Red/Canonical/Descent.lean#L120)
works in any dimension, and the [trace argument](Surfaces/Red/Canonical/Global.lean#L53)
works in any cohomological degree. Both specialize to the existing surface
theorems. The [new reduction](Surfaces/Red/Main.lean#L113) uses the trace
on the ruling base and keeps the §4 inputs unchanged. The [audit](VALIDATION.md#m18c-curve-duality)
checks that the curve proof is independent of the surface results.

### M18d. Constructing the curve trace

[Line bundle duality](Surfaces/Red/Duality/CurveLines.lean#L54) uses the
dimension formula and surjectivity on $H^1$ for nonzero maps of line bundles.
[Descent through a presentation](Surfaces/Red/Duality/TopTrace.lean#L207)
then proves the representing property for all coherent sheaves. The
[geometric ruling](Surfaces/Red/Models/Contractions/GeometricRuling.lean#L42)
supplies the curve hypotheses. The [public theorem](Surfaces/Red/Main.lean#L133)
keeps the three §4 inputs and removes the trace from the ruling input in §5.
See the [validation checks](VALIDATION.md#m18d-constructing-the-curve-trace).

### M18e. Vertical representatives

[Picard excision](Surfaces/Red/Intersection/Vertical.lean#L28) produces a
representative supported outside a trivializing open. For a pullback from
a curve these prime divisors are contracted. The [ruling proof](Surfaces/Red/Models/Contractions/PullbackRuling.lean#L36)
now constructs the vertical representative directly. The
[public theorem](Surfaces/Red/Main.lean#L150) retains the pullback identity
and the [validation](VALIDATION.md#m18e-vertical-representatives) checks
that this change preserves the strength of the model hypothesis.

### M18f. Projective line bundles

[Local bundle charts](Surfaces/Red/Models/Contractions/ProjectiveLineRuling.lean#L26)
give smoothness and identify the [closed fibers](Surfaces/Red/Models/Contractions/LineFibers.lean#L108).
A [Riemann–Roch argument](Surfaces/Red/Intersection/FiberTwist.lean#L47)
produces an effective representative after twisting by a fiber.
[Descent](Surfaces/Red/Models/Contractions/FiberDescent.lean#L106) proves
that $K_B+2S$ comes from the base. The [public theorem](Surfaces/Red/Main.lean#L169)
keeps the §4 inputs. The [validation](VALIDATION.md#m18f-projective-line-bundles)
records the scope of the bundle assumption.

### M18g. Finite splitting covers

The [finite flat projection formula](Surfaces/Red/Intersection/CartierPairing.lean#L219)
scales the surface pairing even when a prime has a nonreduced inverse image.
[Relative canonical descent](Surfaces/Red/Models/Contractions/SplittingRuling.lean#L90)
uses M18f upstairs and cancels the common positive rank. The
[new theorem](Surfaces/Red/Main.lean#L188) permits a nonsplit ruling in §5.
The [audit](VALIDATION.md#m18g-finite-splitting-covers) records the remaining
base change and model assumptions.

### M18h. Constant fields on splitting covers

The [covering surface](Surfaces/Red/Models/Contractions/SplittingRulingOver.lean#L79)
uses its own field of constants $\ell$. Lean [derives the finite extension](Surfaces/Red/Models/Contractions/SplittingRulingOver.lean#L134)
and [scales intersections](Surfaces/Red/Intersection/CartierPairing.lean#L188)
by $[\ell:k]$. The same factor converts degrees on the covering curve.
The [main theorem](Surfaces/Red/Main.lean#L208) keeps the §4 assumptions
and the square bound downstairs. The [validation](VALIDATION.md#m18h-constant-fields-on-splitting-covers)
also tests vanishing of squares over different fields.

### M18i. Relative canonical base change

The [smooth splitting theorem](Surfaces/Red/Main.lean#L228) derives the
relative canonical identity used in M18h. The [surface trace](Surfaces/Red/Duality/SurfaceTrace.lean#L130)
uses the same [presentation argument](Surfaces/Red/Duality/TopTrace.lean#L207)
as the curve trace. [Finite duality](Surfaces/Red/Duality/FiniteTrace.lean#L117)
and [comparison on the covering surface](Surfaces/Red/Duality/Relative.lean#L106)
then give the identity. The [proof guide](PROOF.md#relative-canonical-base-change)
and [validation](VALIDATION.md#m18i-relative-canonical-base-change)
describe the argument and the remaining geometric inputs.

### M18j. The generic conic

The [cover theorem](Surfaces/Red/Models/Contractions/ConicRuling.lean#L26)
proves finite separable splitting of degree at most two, constructs the
normalization and extends the point uniquely. The
[section image](Surfaces/Red/Models/Contractions/SectionImage.lean#L45)
connects this result to M18i. The [main theorem](Surfaces/Red/Main.lean#L247)
retains explicit inputs for the surface and bundle charts on normalized
pullbacks. See the [proof](PROOF.md#constructing-the-splitting-cover)
and [validation](VALIDATION.md#m18j-the-generic-conic).

## Riemann–Roch

This separate goal uses the Chow pairing. The M7 proof above uses the Weil
pairing on a regular surface. A comparison of the two pairings remains open.

The target is Riemann–Roch for line bundles on a projective scheme $X$ of dimension at
most two over an arbitrary field $k$:

$$2\chi(L) = 2\chi(\mathcal O_X) + L\cdot L - L\cdot\omega,$$

assuming $\chi(L) = \chi(\omega\otimes L^{-1})$ for every line bundle $L$. The pairing is
TauCeti's `Chow.intersectionNumber`.

### Status

| Milestone | Content | Status |
| --- | --- | --- |
| M0 | Project set up on TauCeti `main` | done |
| M1 | All statements, with `sorry`, approved and frozen | — |
| M2 | $H^i = 0$ for $i > \dim X$ (any dimension) | — |
| M3 | $\chi(M) - \chi(M(-D)) = \chi(M\vert_D)$ (any dimension) | — |
| M4 | $L \cong \mathcal O(A)\otimes\mathcal O(B)^{-1}$, $A, B$ avoiding given points (any dimension) | — |
| M5 | Bilinearity of the intersection pairing (surfaces) | — |
| M6 | Riemann–Roch | — |
