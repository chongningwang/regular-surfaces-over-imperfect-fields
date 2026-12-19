# Proof guide for Red, Theorem 1.2

Start with [`regularCase_of_projective_line_bundle`](Surfaces/Red/Main.lean#L169).
The [generic conic version](#constructing-the-splitting-cover) also allows a nonsplit ruling.
The [four assumptions](ASSUMPTIONS.md#consolidated-inputs) divide by branch.
The proof uses three over $K=k^{\rm sep}$ in §4 and one over $k$ in §5.
The [direct route](Surfaces/Red/Main.lean#L52) uses ruling inputs over the original field.
It derives the resolution field of [`MainHypotheses`](Surfaces/Red/Hypotheses.lean)
and applies `regularCase_conditional`. The target is the
[regular case](../../papers/red/main.tex#L99). The general log pair theorem
and the classification in characteristic five have a wider scope.
See the [validation report](VALIDATION.md) for the comparison with the paper
and the logical strength of each additional assumption.

```mermaid
flowchart TD
  B{"Is the canonical class numerically trivial?"} -->|Yes| Z["Exclude a nonreduced change over the separable closure"]
  N["Numerical finite generation and canonical existence on the extended surface"] --> Z
  R["Seven geometric inputs over the separable closure"] --> Z
  Z --> D["Geometric reducedness over the original field"]
  B -->|No| P["Prove reducedness on a birational model"]
  C["One model with Frobenius normality or a projective line bundle with section"] --> P
  P --> D
  D --> G["Geometric integrality"]
  I["Geometric irreducibility from exact constants"] --> G
```

## Reading the statement

[`RegularSurface`](Surfaces/Red/Statements.lean) specifies an integral two-dimensional
scheme with regular local rings, proper over the field, admitting an ample line bundle.
It requires the map from the field to global sections to be bijective.
`RegularCase` quantifies over a canonical line bundle supplied with a single trace
realizing top-degree duality on finitely presented modules. It does not construct
that bundle. For an integral closed curve $C$, `TestDegrees` uses
$\chi(C,\omega|_C)-\chi(C,\mathcal O_C)$. Nonpositivity expresses nefness of $-K_X$.

The [constant field argument](Surfaces/Red/Constants.lean) proves geometric
irreducibility. [`regularCase_of_branches`](Surfaces/Red/Statements.lean) combines this
with geometric reducedness and splits the latter according to whether all the degrees vanish.

## Passage to a separable closure

Let $K=k^{\rm sep}$, $Y=X_K$ and $g:Y\to X$. As in the
[paper](../../papers/red/main.tex#L660), the ruling argument for $K_X\equiv0$
takes place over $K$. The model for $K_X\not\equiv0$ is defined over $k$.

1. [Regularity](Surfaces/Red/Separable/Surface.lean#L32) ascends on affine
   charts. At a prime $P$ the fiber ring $\kappa(P)\otimes_k K$ is reduced
   by separability and zero-dimensional by integrality. Its localizations at
   primes are fields. Flat ascent gives regularity on the new chart.
   Flat base change gives exact constants, and geometric irreducibility
   together with regularity gives integrality. The [surface theorem](Surfaces/Red/Separable/Surface.lean#L112)
   also checks dimension, properness and ampleness.
2. [Zero degrees](Surfaces/Red/Separable/Degrees.lean#L63) persist even for
   infinite algebraic extensions. The image of a test curve is a point or a
   curve. In the curve case, if $L$ has degree zero on the image and $A$ is
   ample, both $A\otimes L^n$ and $A\otimes L^{-n}$ have positive degree for
   every $n$. Positivity on the dominating curve forces the degree of $g^*L$
   there to be zero.
3. Supply a canonical bundle $\eta$ on $Y$ with the trace from `IsCanonical`.
   [Lean proves](Surfaces/Red/Separable/Canonical.lean#L59) $\eta\simeq g^*\omega_X$.
   Indeed, $h^2(Y,g^*\omega_X)=1$ by flat base change and duality, so
   $\eta\otimes(g^*\omega_X)^{-1}$ has a nonzero section. Duality gives equal
   Euler characteristics for $\eta$ and $g^*\omega_X$ after any twist from
   $X$. The second difference formula makes the effective divisor of the
   section orthogonal to a pulled-back ample class, hence zero.
4. The transferred bundle has zero degree on all test curves. Apply
   [`ClosedFiberGeometry.reduced`](Surfaces/Red/Separable/Branches.lean#L39)
   using finite generation of the image of the pairing on $Y$. Then
   [geometric reducedness descends](Surfaces/Red/Separable/Branches.lean#L50)
   to $X$. This argument requires no §5 classification over $K$.

## Shared finiteness argument

The [earlier theorem](Surfaces/Red/Main.lean#L92) derives the four fields of
`SeparableHypotheses` [in Lean](Surfaces/Red/Main.lean#L76) from stronger inputs.
It keeps canonical existence and the seven geometric inputs. One class group
bound over $K$ supplies finite generation on $Y$ and
[on $X$](Surfaces/Red/Separable/Reduction.lean#L27). On $X$, termination and
classification then supply the required model. Here is the finiteness argument
with $k$ denoting the field over which it runs.

Let $F=\bar k(t)$. The **finiteness** input asserts that for each finite separable
extension $E/F(u)$ the integral closure of $F[u]$ in $E$ has finite class group
modulo squares. It imposes no bound on the full class group.

1. [`geometric_squares_of_separable_classes`](Surfaces/Red/Kummer/Pencils/GeometricLines.lean)
   uses parallel lines and restriction to the generic curve to deduce finiteness of the
   Picard group modulo squares on the normalization of the reduced geometric surface.
2. [`finite_of_geometric_squares` and `finite_witness_resolution`](Surfaces/Red/Models/Bounds/NumericalFiniteness.lean)
   give finite generation of the image of the intersection pairing on the surface
   and on any proposed resolution of a finite witness.
3. [`rank_bound` and `terminate`](Surfaces/Red/Models/Contractions/Run.lean) bound the number of
   contractions using independent negative classes. Terminal means that no further
   step carrying the specified geometric data exists.

The [étale cohomology argument](Surfaces/Red/Kummer/Picard/EtalePicard.lean) is an alternative
to the first step. The final theorem does not require a separate étale finiteness input.

[`regularCase_of_geometric_squares`](Surfaces/Red/GeometricReduction.lean) supplies both
finite generation results to [`regularCase_of_resolutions`](Surfaces/Red/Reduction.lean).
The theorem using curve duality splits before either branch uses finiteness.

## The two branches

### Numerically trivial canonical class

Following [§4](../../papers/red/main.tex#L648), suppose geometric reducedness fails.
Lean extracts a [finite height-one witness](Surfaces/Red/Canonical/FiniteWitness.lean)
to this failure. Its degree is
[at least $p^2$](Surfaces/Red/Models/Bounds/SmallRank.lean).
On the normalized change, [`canonical_model`](Surfaces/Red/Canonical/Model.lean)
produces the canonical relation with a nonzero moving contribution.

Over the separable closure,
[`ClosedFiberGeometry.resolve_change`](Surfaces/Red/Separable/Branches.lean#L27)
constructs [`ResolveCanonical`](Surfaces/Red/Reduction.lean) for every finite
height-one extension, including the identity. It uses the zero-degree tests,
numerical finiteness and the seven inputs below. It does not require failure
of geometric reducedness. [`RegularSurface.reduced_of_resolved_changes`](Surfaces/Red/Reduction.lean#L153)
uses this construction on the finite witness. The witness degree ensures the
ground field is infinite.

[`Resolved.exclude`](Surfaces/Red/Assembly.lean) terminates the run and derives a
contradiction in either case. The [point bound](Surfaces/Red/Models/Contractions/Transport.lean)
excludes the point case. The [fiber calculation](Surfaces/Red/KTrivial.lean)
forces characteristic five, contradicting $p\ge 7$.

### Seven resolution inputs

The [§4 argument](../../papers/red/main.tex#L669) uses two different maps from a
regular surface. One resolves a normal surface. The other contracts curves to
a terminal model. [`FiberGeometry k p`](Surfaces/Red/FiberGeometry.lean#L40)
keeps these tasks separate. The seven statements below are assumptions. Lean
proves that together they imply the original resolution input. For §4 over
$K$, read $k$ in the table as $K$ and use the [closed point](Surfaces/Red/ClosedFiberGeometry.lean#L38)
version of `fiberData` described below.

| Field | Geometric content |
| --- | --- |
| [`existence`](Surfaces/Red/ResolutionGeometry.lean#L33) | For every regular surface over $k$ and finite height-one extension, resolve the normalized change over a field of constants. No minimality is assumed. |
| [`canonical`](Surfaces/Red/ResolutionGeometry.lean#L43) | Lift a dualizing Weil divisor to a canonical representative on a minimal resolution that agrees at every strict prime. |
| [`moving`](Surfaces/Red/ResolutionGeometry.lean#L56) | Choose a movable representative. For each prime in it, find another member avoiding that prime and an effective exceptional correction restoring numerical equivalence upstairs. |
| [`terminal`](Surfaces/Red/Models/Resolution/Ruling.lean#L71) | A reachable terminal model carrying the anticanonical correction satisfies the rank-one point bounds or admits a [ruling over a curve](Surfaces/Red/Models/Resolution/Ruling.lean#L27). |
| [`fiberData`](Surfaces/Red/FiberGeometry.lean#L24) | Supply a dominant prime, the general fiber, the boundary and the intersection equations for the actual curve maps in the [assumption register](ASSUMPTIONS.md#horizontal-intersections). |
| [`supports`](Surfaces/Red/Models/Resolution/Ruling.lean#L77) | Supply the incidence history for an effective numerically anticanonical divisor whose only horizontal component is a section. |
| [`fibers`](Surfaces/Red/Models/Resolution/Ruling.lean#L86) | A negative vertical prime meeting a section belongs to a [reducible fiber cycle](Surfaces/Red/Models/Resolution/Ruling.lean#L52) with the prescribed intersections. |

The last six statements range over infinite fields of finite degree over $k$.
The [field argument](Surfaces/Red/ResolutionReduction.lean#L73) proves that a
nontrivial finite height-one extension requires $k$ to be infinite. The constant
field of the resolution is finite over $k$ by [`factor_base`](Surfaces/Red/Intersection/Resolution.lean).

**How the inputs combine.** [`FiberGeometry.intersections`](Surfaces/Red/FiberGeometry.lean#L56)
supplies the three geometric implications required by the previous formulation.
[`IntersectionGeometry.resolve_change`](Surfaces/Red/ResolutionReduction.lean#L169)
starts with a line bundle of degree zero on all curves. On a minimal resolution,
the canonical representative gives Serre theory, and exceptional corrections
[leave the avoided strict prime unchanged](Surfaces/Red/ResolutionReduction.lean#L33).
Lean constructs the strict lift and [transports its anticanonical correction](Surfaces/Red/ResolutionReduction.lean#L48)
to any reachable terminal model. Only then is the terminal alternative applied.

In the ruling case, [`ExceptionalData`](Surfaces/Red/NumericalResolution.lean#L42)
tests the three cleared divisors on each indexed exceptional curve.
[`FiberDegrees.horizontal`](Surfaces/Red/HorizontalDegrees.lean#L76) uses adjunction
and the fiber equation to deduce multiplicity two and degree one for the
chosen horizontal prime. Positivity of the cleared fiber coefficients then
forces the other indexed degrees to vanish.

For each exceptional prime $E_i$, [`CurveRuling.degree`](Surfaces/Red/Models/Resolution/PrimeDegree.lean#L36)
is the degree of the function field extension of $E_i\to B$ when dominant, and
zero otherwise. [The map is finite flat in the dominant case](Surfaces/Red/Models/Resolution/PrimeDegree.lean#L57).
Its rank is that same field degree, including any inseparable part. This gives
[the section criterion](Surfaces/Red/Models/Resolution/PrimeDegree.lean#L97)
without assuming regularity of $E_i$. The inverse gives a section of the ruling.
Composing the ruling with this inverse retracts the surface onto the prime,
so its functions are constant. A prime of degree zero has one-point image.
[These are the three geometric consequences of Lemma 4.4](../../papers/red/main.tex#L766).

The [fiber input](Surfaces/Red/Models/Resolution/RulingFiber.lean#L43)
still includes the intersection comparison $E_i\cdot F=b\deg(E_i\to B)$,
the fiber equation and parity of $b$. A [projection argument](Surfaces/Red/Models/Resolution/RulingFiber.lean#L30)
proves the comparison given numerical agreement on these primes with a
divisor class of degree $b$ on the base.

Over a separably closed ground field,
[`regularCase_of_closed_fiber_geometry`](Surfaces/Red/Main.lean#L59) uses a
[closed point on the base](Surfaces/Red/Models/Resolution/ClosedRulingFiber.lean#L55).
For a ruling over $l$, let $x$ be the image of the generic point of $F$.
The input says that $x$ is closed and $b=[\kappa(x):l]$. Closedness
[gives contraction](Surfaces/Red/Models/Resolution/PrimeDegree.lean#L109).
The base is proper over $l$, so its closed points have finite residue extensions.
Every finite extension $l/k$ here is again separably closed. Thus $\kappa(x)/l$
is purely inseparable and [its degree is a power of $p$](Surfaces/Red/Models/Resolution/ClosedRulingFiber.lean#L27).
This proves the [parity used in §4](../../papers/red/main.tex#L964).
The [field change](#passage-to-a-separable-closure) uses this parity proof
for surfaces over arbitrary fields.

Write the effective boundary as $(p-1)F+E+W$, with general
fiber $F$, weighted exceptional divisor $E$ and vertical remainder $W$. When
the residual intersections vanish, Lean proves that $W$ has zero intersection
with $F$ and each selected exceptional prime. Effectivity and nonnegative
off-diagonal intersections exclude edges across the resulting partition.
This gives [`NumericalResolution.Support`](Surfaces/Red/Models/Resolution/Section.lean#L145)
on the actual support of the boundary. The [special fiber calculation](Surfaces/Red/Models/Resolution/Section.lean#L171)
uses relative minimality to bound canonical degrees and orthogonality of
the general fiber to vertical primes. At $p\ge7$ these facts
[exclude the ruling directly](Surfaces/Red/Models/Resolution/Horizontal.lean#L81).
The earlier [global version](Surfaces/Red/ResolutionReduction.lean#L147)
constructs the bundled `Model.SectionFiber` alternative. Both routes use the
same numerical obstruction.

### Numerically nontrivial canonical class

For the [other branch of §5](../../papers/red/main.tex#L1047),
[`ProjectiveLineModel`](Surfaces/Red/Models/Contractions/ProjectiveLineRuling.lean#L101) asks for
one model $B$ with a $k$-isomorphism $k(X)\simeq k(B)$. Either $B$ is normal
after Frobenius base change or $K_B^2\ge0$ and $B$ carries a
[projective line bundle](Surfaces/Red/Models/Contractions/ProjectiveLineRuling.lean#L74)
$g:B\to C$ with section $S$. Write $T=K_B+2S$. The following argument
proves $\mathcal O_B(T)\simeq g^*L$ before using the square bound.

1. The [local product charts](Surfaces/Red/Models/Contractions/ProjectiveLineRuling.lean#L26)
   give smoothness and identify each closed fiber $F_b$ with
   $\mathbb P^1_{\kappa(b)}$. The [scheme fiber](Surfaces/Red/Models/Contractions/LineFibers.lean#L108)
   is a single reduced prime with class $g^*\mathcal O_C(b)$. Its square
   is zero. Set $d=[\kappa(b):k]$. The dimensions of $H^0$ and $H^1$ of
   its structure sheaf over $k$ are $d$ and $0$.
2. [Adjunction](Surfaces/Red/Models/Contractions/FiberDescent.lean#L106)
   gives $K_B\cdot F_b=-2d$. Since the section maps isomorphically to $C$,
   $S\cdot F_b=d$, so $T\cdot F_b=0$.
3. [Riemann–Roch](Surfaces/Red/Intersection/FiberTwist.lean#L47) gives
   $\chi(T+nF_b)=\chi(T)+nd$. For large $n$ this is positive, while
   $K_B-T-nF_b$ has negative intersection with the nef fiber. Thus
   $T+nF_b$ has an effective representative orthogonal to $F_b$.
4. A horizontal prime maps onto $C$ by properness and
   [meets $F_b$](Surfaces/Red/Models/Contractions/FiberDescent.lean#L39).
   Every component of the effective representative must therefore be
   vertical. Each is a whole closed fiber, so its class comes from $C$.
   Subtracting $nF_b$ gives the [desired pullback](Surfaces/Red/Models/Contractions/FiberDescent.lean#L85).

Trivialize $L$ on a neighbourhood $U$ of the generic point of $C$. The
pullback is trivial on $g^{-1}U$. By [Picard excision](Surfaces/Red/Intersection/Vertical.lean#L28)
its class is a product of powers of prime divisor classes outside $g^{-1}U$.
Adding the corresponding signed divisors gives a [representative $V$](Surfaces/Red/Intersection/Vertical.lean#L73).
Every component maps to a closed point of $C$. Hence $V$ pairs to zero
with any pullback from $C$, in particular $(K_B+2S)^2=0$.
This calculation uses the section and the bundle charts over $k$.
The [paper](../../papers/red/main.tex#L500) passes to a finite cover to
obtain a section and computes the square there.

The [curve calculation](#canonical-degree-on-the-base-curve) gives
`CurveFormula`. This supplies the last field of the earlier
[`SectionRuling`](Surfaces/Red/Models/Contractions/Endpoint.lean#L43).
Adjunction and the vanishing square give $K_B^2=-4\deg_k K_C$, hence
$\deg_k K_C\le0$. The formula forces geometric reducedness of $C$ for
$p\ge5$, and smoothness carries this to $B$. In the other alternative,
normality after Frobenius base change implies geometric reducedness directly.
[`BirationalAlternative.reduced`](Surfaces/Red/Assembly.lean#L36)
transfers the result to $X$.

The [classification route](Surfaces/Red/Assembly.lean#L150) also supplies
`BirationalAlternative`. It proves nonnegativity of the canonical square,
runs contractions to termination and invokes classification on the resulting
model. Its ruling case includes the curve formula as an assumption.

### Constructing the splitting cover

The [generic conic theorem](Surfaces/Red/Main.lean#L247) follows the
[construction in §5](../../papers/red/main.tex#L505). Let $F$ be the
generic fiber of $f:B\to C$ and put $K=k(C)$. The
[cover theorem](Surfaces/Red/Models/Contractions/ConicRuling.lean#L26)
only needs $f$ proper, $C$ a proper integral curve, and $F$ smooth,
geometrically irreducible, one-dimensional and of genus zero. Smoothness
gives geometric reducedness, hence $F$ is geometrically integral.

1. **Choose the point.** TauCeti's genus-zero theorem gives $x\in F$ with
   $L=\kappa(x)$ separable of degree at most two over $K$.
   [Use the same point](Surfaces/Red/Models/Contractions/GenericConic.lean#L55)
   to identify $F_L$ with $\mathbb P^1_L$ and to define a map
   $a:\operatorname{Spec}L\to B$ over the generic point of $C$.
2. **Normalize.** The [normalization](Surfaces/Red/Models/Contractions/GenericConic.lean#L84)
   $h:C'\to C$ in $L$ is finite and dominant, with $C'$ a normal integral
   curve. The [function field calculation](Surfaces/Red/Models/Contractions/CoverField.lean#L70)
   shows that $\operatorname{Spec}L\to C'$ identifies its source with the
   generic point. Indeed, on any nonempty affine open $\operatorname{Spec}A$
   of $C$, the image of $k(C')\to L$ contains the integral closure of $A$
   in $L$, whose fraction field is $L$.
3. **Extend.** The two maps out of $\operatorname{Spec}L$ give a generic
   section of $B'=B\times_C C'\to C'$. Properness and the valuation rings
   of $C'$ [extend it uniquely](Surfaces/Red/Models/Contractions/GenericConic.lean#L115)
   among sections with the specified generic value.
4. **Use the section.** Apply the [remaining inputs](ASSUMPTIONS.md#generic-conic)
   to $B'$ and the constructed section. Separatedness makes the section a
   closed immersion. Its [image is a prime curve](Surfaces/Red/Models/Contractions/SectionImage.lean#L45)
   isomorphic to $C'$. Transporting the charts and the cartesian square
   along this isomorphism gives the ruling used below.

### Descent from a finite splitting cover

The [smooth splitting theorem](Surfaces/Red/Main.lean#L228) follows
[the paper's finite cover argument](../../papers/red/main.tex#L500).
Write $f:B\to C$ for the smooth ruling, $h:C'\to C$ for its finite
splitting cover, $g:B'\to C'$ for the split ruling and $\phi:B'\to B$
for the projection. [Relative canonical base change](#relative-canonical-base-change)
identifies $\phi^*K_{B/C}$ with $K_{B'/C'}$ in the Picard group.

The [section composed with the projection](Surfaces/Red/Models/Contractions/SplittingRulingOver.lean#L103)
exhibits $h$ as a composite through $f$. Thus $f$ is dominant and
$H^0(C,\mathcal O_C)$ injects into $H^0(B,\mathcal O_B)=k$. Upstairs
let $\ell=H^0(B',\mathcal O_{B'})$. Properness makes $\ell/k$ a
[finite extension](Surfaces/Red/Models/Contractions/SplittingRulingOver.lean#L134)
of degree $d$. The section gives the same extension on $C'$.

1. **Compute upstairs.** The [split calculation](Surfaces/Red/Models/Contractions/SplittingRulingOver.lean#L27)
   uses $K_{B'}+2S=g^*M$ and the vanishing of products of pullbacks.
   Intersecting with $g^*L$ gives $K_{B'}\cdot_\ell g^*L=-2\deg_\ell L$
   because the section restricts $g^*L$ to $L$. Adjunction on $S$
   gives $K_{B'}^2=-4\deg_\ell K_{C'}$. Subtracting $g^*K_{C'}$ thus gives
   $K_{B'/C'}^2=0$ and preserves the mixed intersection.
2. **Scale the pairing.** The [rank argument](Surfaces/Red/Models/Contractions/SplittingRulingOver.lean#L108)
   gives a common positive rank $n$ for the two finite flat maps.
   For a prime $T$ on $B$, its inverse image need not be integral.
   The [Cartier restriction sequence](Surfaces/Red/Intersection/CartierPairing.lean#L36)
   computes the pairing on the full inverse image, including multiplicities.
   Two affine opens covering $T$ pull back to an affine cover, giving the
   required vanishing in degree two. The curve projection formula and
   [linearity over the two fields](Surfaces/Red/Intersection/CartierPairing.lean#L188) give
   $d(\phi^*D\cdot_\ell\phi^*E)=n(D\cdot_k E)$.
3. **Cancel the rank.** Put $F=f^*K_C$. The
   [descent proof](Surfaces/Red/Models/Contractions/SplittingRulingOver.lean#L224)
   gives $nK_{B/C}^2=dK_{B'/C'}^2=0$. For the mixed term the same factor
   $d$ converts the degree over $\ell$ to the degree over $k$,

   $$n(K_{B/C}\cdot_k F)=-2d\deg_\ell(h^*K_C)=-2n\deg_k K_C.$$

   Cancel the positive rank $n$ in both equations.
   Since $F^2=0$, expanding $(K_{B/C}+F)^2$ gives
   [`SplittingRulingOver.square`](Surfaces/Red/Models/Contractions/SplittingRulingOver.lean#L272).
   Only now does $K_B^2\ge0$ enter the reducedness argument on $C$.

### Relative canonical base change

The [comparison](Surfaces/Red/Models/Contractions/SmoothSplitting.lean#L33)
uses the same square. Write $U,V$ for the canonical bundles of $B,B'$ and
$W,W'$ for those of $C,C'$. Set $L=U\otimes(f^*W)^{-1}$. The goal is to
identify $T=\phi^*L\otimes g^*W'$ with $V$.

1. **Construct traces.** The surface models give Serre dimension equalities
   on line bundles. [Three affine opens](Surfaces/Red/Duality/SurfaceTrace.lean#L77)
   give $H^3=0$, and two suffice on a proper closed subscheme to give $H^2=0$
   there. Thus a nonzero map of lines surjects on $H^2$. A nonzero functional
   on $H^2(U)$ gives an injective pairing on lines, which is perfect by the
   dimension equalities. A [presentation by sums of lines](Surfaces/Red/Duality/TopTrace.lean#L207)
   extends the pairing to finitely presented sheaves. Apply the same argument
   to $V$. To [restrict the upstairs traces](Surfaces/Red/Duality/FiniteTrace.lean#L56)
   to $k$, compose with a $k$-linear functional $\ell\to k$ sending $1$ to $1$.
   Every nonzero $\ell$-linear functional hits $1$, so composition is
   injective and hence bijective by dimension. This avoids any separability condition.
2. **Compare direct images.** For a finite flat map $q$ in this square,
   [finite duality](Surfaces/Red/Duality/FiniteTrace.lean#L117) identifies
   $q_*\omega_{\rm source}$ with $\mathcal Hom(q_*\mathcal O,\omega_{\rm target})$.
   Both vector bundles represent the dual of top cohomology after pullback.
   The [natural projection formula](Surfaces/Red/Duality/FiniteProjection.lean#L127)
   makes this identification functorial in the test bundle.
   Apply it to $h$ and $\phi$. Flat base change along $f$ and
   $L\otimes f^*W\simeq U$ now [give](Surfaces/Red/Duality/Relative.lean#L60)

   $$\phi_*T\simeq L\otimes f^*h_*W'
     \simeq \mathcal Hom(\phi_*\mathcal O_{B'},U)\simeq\phi_*V.$$

3. **Recover the class upstairs.** The [surface argument](Surfaces/Red/Duality/Relative.lean#L106)
   uses $h^2(T)=h^2(V)=1$. Serre duality gives an effective representative
   $D$ of $V\otimes T^{-1}$. The direct images stay isomorphic after twisting
   by any line bundle downstairs. Hence $T$ and $V$ have equal Euler
   characteristics both before and after twisting by the pullback of an
   ample class $H$. The intersection formula gives $D\cdot\phi^*H=0$.
   Since $\phi^*H$ is ample, $D=0$. Cancelling $g^*W'$ proves the desired
   equality of relative canonical classes.

### Canonical degree on the base curve

The section makes $C$ a retract of $B$. Every global function on $C$ pulls
back to a constant on $B$ and restricts back to itself. Thus $H^0(C,\mathcal O_C)=k$. The ruling is smooth and surjective, so regularity descends from
$B$ to $C$. An ample class on $B$ restricts to an ample class on the closed
section. The [construction](Surfaces/Red/Models/Contractions/GeometricRuling.lean#L42)
uses these facts before the square calculation.

Lean constructs a line bundle $\omega_C$ and a single
[trace](Surfaces/Red/Duality/Representing.lean#L22) identifying
$\operatorname{Hom}(F,\omega_C)$ with $H^1(C,F)^\vee$ for every finitely
presented $F$. The map sends $f$ to $\operatorname{tr}\circ H^1(f)$.

1. TauCeti gives a canonical bundle with $h^1(\omega_C)=1$. Choose any
   nonzero functional on this space. A nonzero map of line bundles
   $L\to\omega_C$ has cokernel supported on a finite subscheme, so it
   [surjects on first cohomology](Surfaces/Red/Duality/CurveLines.lean#L29).
   The pairing is therefore injective. The dimension identity
   $h^0(\omega_C\otimes L^{-1})=h^1(L)$ gives
   [bijectivity for all line bundles](Surfaces/Red/Duality/CurveLines.lean#L54).
2. Global generation after an ample twist gives a [surjection](Surfaces/Red/Duality/TopTrace.lean#L160)
   $q:P\to F$ from a finite direct sum of line bundles. The pairing is
   bijective on $P$, so precomposition with $q$ proves injectivity for $F$.
3. Given a functional on $H^1(F)$, compose with $H^1(q)$ and represent it
   by $g:P\to\omega_C$. On $\ker q$ the functional vanishes. Injectivity
   there implies that $g$ [descends to $F$](Surfaces/Red/Duality/TopTrace.lean#L207).
   Since $H^1(q)$ is surjective on a curve, the descended map represents
   the original functional.

Testing on $\mathcal O_C$ and $\omega_C$ gives
[the canonical degree](Surfaces/Red/Canonical/Curve.lean#L36)
$d_C=2h^1(\mathcal O_C)-2h^0(\mathcal O_C)$, with dimensions over $k$.

1. If $C$ fails geometric reducedness, [choose a finite height-one extension](Surfaces/Red/Canonical/FiniteWitness.lean#L76)
   detecting this on the function field. Normalize the reduction of the base
   change and write $f:Y\to C$ for the resulting finite map of rank $r$.
2. The [canonical correction](Surfaces/Red/Canonical/Descent.lean#L120)
   and [finite duality](Surfaces/Red/Canonical/Comparison.lean#L35) give
   $f^*K_C\sim K_Y+(p-1)T$, where $T$ is effective with nonzero moving part.
   The trace on $C$ gives a trace on $Y$ over $k$.
3. Put $t=\deg_k T$ and $w=h^0(Y,\mathcal O_Y)$. The [degree calculation](Surfaces/Red/Canonical/Curve.lean#L85)
   gives $r d_C=d_Y+(p-1)t$. The number $w$ divides every line bundle degree,
   so $t>0$ implies $t\ge w$. This allows the constant field to grow.
4. Since $d_Y\ge-2w$, for $p\ge3$ we have $d_Y+(p-1)(t-1)\ge-2$.
   With $d'=d_Y+(p-1)(t-1)$ the identity becomes $r d_C=d'+(p-1)$.
   This proves [`CurveFormula.of_trace`](Surfaces/Red/Canonical/Curve.lean#L140)
   and gives $d_C>0$ for $p\ge5$.

The [paper](../../papers/red/main.tex#L588) treats geometric nonnormality in
this step. The regular case in Lean only needs the implication for failure
of geometric reducedness.

## Where to look in the paper

| Paper | Lean starting point |
| --- | --- |
| [§2, field extension](../../papers/red/main.tex#L224) | [Exact constants](Surfaces/Red/Constants.lean) and [Frobenius](Surfaces/Red/Frobenius/Charts.lean) |
| [§2, intersection and adjunction](../../papers/red/main.tex#L309) | [Intersection pairing](Surfaces/Red/Intersection/Surface.lean) and [duality](Surfaces/Red/Duality/Symmetry.lean) |
| [§2, canonical divisors](../../papers/red/main.tex#L381) | [Canonical formula](Surfaces/Red/Canonical/Model.lean) |
| [§2, contractions](../../papers/red/main.tex#L409) | [Blowdown](Surfaces/Red/Models/Contractions/Blowdown.lean) and [termination](Surfaces/Red/Models/Contractions/Run.lean) |
| [§3, Mori fiber spaces](../../papers/red/main.tex#L574) | [Ruling calculation](Surfaces/Red/Models/Contractions/Endpoint.lean) |
| [§4, numerical contradiction](../../papers/red/main.tex#L648) | [Detailed lemma correspondence](DEVELOPMENT.md#m0m2-statement-and-numerical-arguments) |
| [§5, case split](../../papers/red/main.tex#L1020) | [Reduction](Surfaces/Red/Reduction.lean) and [final theorem](Surfaces/Red/Main.lean) |

For $[k:k^p]\le p$, the Frobenius extension is too small to contain a witness.
[`integral_small_rank`](Surfaces/Red/Models/Bounds/SmallRank.lean) proves geometric integrality
directly for $p>1$, independently of the four inputs and of nefness.
