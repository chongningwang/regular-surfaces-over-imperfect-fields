# Assumption register for Red, Theorem 1.2

The [consolidated inputs](#consolidated-inputs) follow the field change in §4.
The register also covers the [direct theorem](#the-main-theorem) and the
[conversion from classification](#separable-closure). It follows the fifth field of
[`FiberGeometry`](Surfaces/Red/FiberGeometry.lean#L40) down to individual
intersection equations. A paper link identifies the corresponding mathematical
step. It does not certify that the paper proves the Lean statement in its full
generality.

| Code | Meaning |
| --- | --- |
| A | Lean proves this deduction from the stated premises. |
| B | External geometric fact used in the paper. Its application here remains conditional. |
| C | Step of the paper whose geometric construction remains an input. |
| D | Extra generality or representation choice in Lean. Its justification needs review. |
| E | Assumption known or suspected to carry the conclusion itself. |

Several codes can apply when Lean uses a fact in greater generality than the paper.

## Consolidated inputs

For $K=k^{\rm sep}$ and $Y=X_K$, the [conditional theorem](Surfaces/Red/Main.lean#L169)
takes [`ProjectiveLineHypotheses`](Surfaces/Red/Main.lean#L158). All four
fields are supplied together. The [branch proofs](VALIDATION.md#m18b2g-branch-assumptions)
use the first three for $K_X\equiv0$ and only the last for $K_X\not\equiv0$.
The surface, canonical trace and nef tests on $X$ remain part of `RegularCase`.

| Field | Paper | Status and scope |
| --- | --- | --- |
| [`numerical`](Surfaces/Red/Assembly.lean#L136) | [Termination](../../papers/red/main.tex#L451) | D. Finite generation over $\mathbb Z$ of the image of the Weil pairing on $Y$. Lean transfers this bound to resolutions of the finite changes. |
| [`canonical`](Surfaces/Red/Separable/Reduction.lean#L48) | [Passage to the separable closure](../../papers/red/main.tex#L660) | B. A canonical bundle with trace on $Y$. Lean derives the degree tests on $Y$. |
| [`geometry`](Surfaces/Red/ClosedFiberGeometry.lean#L38) | [Resolution and ruling](../../papers/red/main.tex#L669) | B, C, D. The [seven geometric inputs](#seven-geometric-inputs) apply over $K$. Their scope extends beyond this particular surface. |
| [`model`](Surfaces/Red/Models/Contractions/ProjectiveLineRuling.lean#L101) | [Nontrivial branch](../../papers/red/main.tex#L1047) | C, D. Produce one model over $k$ with the same function field and either normality after Frobenius base change or a Zariski locally trivial $\mathbb P^1$-bundle $g:B\to C$ with section $S$ and $K_B^2\ge0$. |

**Canonical twist (A).** From the [local product charts](Surfaces/Red/Models/Contractions/ProjectiveLineRuling.lean#L26)
Lean proves smoothness and identifies each closed fiber over its residue
field. [Adjunction and Riemann–Roch](Surfaces/Red/Models/Contractions/FiberDescent.lean#L106)
give $\mathcal O_B(K_B+2S)\simeq g^*L$ for some $L$ on $C$.
[Picard excision](Surfaces/Red/Intersection/Vertical.lean#L28) gives a vertical
divisor representing this class. The [earlier theorem](Surfaces/Red/Main.lean#L150)
accepts the pullback identity directly for a smooth ruling.

**Duality on the base curve (A).** From a [geometric ruling](Surfaces/Red/Models/Contractions/GeometricRuling.lean#L28)
Lean proves regularity and exact constants on the section and restricts an ample
class to it. Lean then [constructs a line bundle and one trace](Surfaces/Red/Duality/CurvePresentation.lean#L65)
representing the dual of $H^1$ on finitely presented modules. This supplies the
[earlier trace input](Surfaces/Red/Models/Contractions/TraceRuling.lean#L28)
and proves the [curve formula](VALIDATION.md#m18c-curve-duality) before using
the square bound. The surface duality requirements on $X$, $Y$ and the model remain.

**Earlier curve formula (E).** [`SeparableHypotheses`](Surfaces/Red/Separable/Branches.lean#L62)
uses [`SectionRuling`](Surfaces/Red/Models/Contractions/Endpoint.lean#L43) instead.
In that alternative, fix the model, the smooth
ruling over $k$ with its section and the bound $d\le0$ on the base degree.
For $p\ge5$ the [curve formula](Surfaces/Red/Mori.lean#L39) is then
[equivalent to geometric integrality of $X$](RedValidation.lean#L356).
The equivalence concerns this field of the ruling data. Existence of the
model and the other ruling data remain separate assumptions.

### Finite splitting covers

[`SmoothSplittingHypotheses`](Surfaces/Red/Main.lean#L217) retains the three §4 inputs
and the Frobenius-normal alternative. The ruling alternative still requires
$K_B^2\ge0$ on the original birational model $B$. It replaces the section
and charts over $C$ with the following [data](Surfaces/Red/Models/Contractions/SplittingRulingOver.lean#L79).

- **Geometry (C).** Supply a smooth map $B\to C$ to a normal projective
  curve, a finite dominant map $C'\to C$, and a cartesian square with
  $B'\to C'$ a projective line bundle with section. The
  [paper](../../papers/red/main.tex#L500) splits the generic conic,
  normalizes the base and extends a section. This version starts with the
  square. The [generic conic version](#generic-conic) constructs it.
  The numerical argument works without separability.
- **Model representation (D).** Supply the original surface as a `Model k`
  and the covering surface as a `Model l` over its own constant field $\ell$,
  each with a canonical divisor and surface duality. The section represents
  the covering curve. The [same-field version](Surfaces/Red/Main.lean#L177)
  takes $\ell=k$.
- **Change of constants (A).** Lean [constructs the finite extension](Surfaces/Red/Models/Contractions/SplittingRulingOver.lean#L134)
  $k\to\ell$ from the structure map on the covering surface and verifies
  compatibility on the section. Its degree enters both the surface
  pairing and the curve degree. No degree or algebra structure is an input.
- **Relative duality (A).** Lean [proves the identity](Surfaces/Red/Models/Contractions/SmoothSplitting.lean#L33)
  $\phi^*\omega_{B/C}\simeq\omega_{B'/C'}$ in the Picard group. It uses
  the Serre dimension equalities on both models and the traces constructed
  on the two curves. The [earlier interface](Surfaces/Red/Main.lean#L196)
  takes this identity as an input. The [model equivalence](RedValidation.lean#L485)
  shows that the two existence assertions agree.
- **Descent (A).** Lean [derives](Surfaces/Red/Models/Contractions/SplittingRulingOver.lean#L188)
  exact constants on $C$, flatness and a common positive rank, then
  [proves both square identities](PROOF.md#descent-from-a-finite-splitting-cover)
  before using the square bound. No section on $B\to C$ is required.

### Generic conic

[`ConicHypotheses`](Surfaces/Red/Main.lean#L236) retains the three §4 inputs,
the birational model alternative, and the square bound in the ruling case.

- **Original ruling (C).** Give a smooth ruling $f:B\to C$ over a normal
  projective curve and identify its [generic fiber](Surfaces/Red/Models/Contractions/GenericConic.lean#L30)
  as a smooth geometrically irreducible curve of genus zero. Properness follows
  from the surface and the separated base.
- **Cover and section (A).** The [construction](PROOF.md#constructing-the-splitting-cover)
  chooses a finite separable splitting extension of degree at most two.
  Lean normalizes $C$ in this field and extends the chosen generic point
  uniquely to a section of the pullback.
- **Normalized pullbacks (B, D).** For [each such splitting field](Surfaces/Red/Models/Contractions/ConicRuling.lean#L53)
  the [presentation](Surfaces/Red/Models/Contractions/ConicRuling.lean#L45)
  supplies a field of constants $\ell$, a compatible structure map on $C'$,
  and a regular surface with a canonical divisor and Serre duality on the
  actual fiber product $B\times_C C'$. It also supplies the
  [paper's implication](../../papers/red/main.tex#L514) from a section to
  local projective line charts. These hypotheses apply to every separable
  splitting extension of degree at most two. The proof uses one of them.

This gives a [new sufficient condition](Surfaces/Red/Models/Contractions/ConicRuling.lean#L80)
for the finite splitting argument. No equivalence with the earlier model
hypothesis is claimed.

## The main theorem

The [direct theorem over $k$](Surfaces/Red/Main.lean#L52) has the following inputs.

| Input or deduction | Paper | Status and scope |
| --- | --- | --- |
| [Regular surface, canonical bundle and degree tests](Surfaces/Red/Statements.lean) | [Regular case](../../papers/red/main.tex#L99) | B. A canonical bundle satisfying the trace condition is supplied. Lean proves uniqueness and invariance of the tests. See [statement comparison](VALIDATION.md#m18a-statement-comparison). |
| [`ClassGroupFiniteness`](Surfaces/Red/Hypotheses.lean) | [Termination of the surface MMP](../../papers/red/main.tex#L451) | D. This is Lean's route to numerical finiteness via class groups over the rational function field over the algebraic closure. The paper invokes termination. |
| [`FiberGeometry`](Surfaces/Red/FiberGeometry.lean#L40) | [Trivial canonical class](../../papers/red/main.tex#L648) | B, C, D. Seven inputs below. [Lean derives the intermediate package](Surfaces/Red/FiberGeometry.lean#L56) and then [the original resolution hypothesis](Surfaces/Red/ResolutionReduction.lean#L188) for the required branch. |
| [`ClassificationHypothesis`](Surfaces/Red/Assembly.lean) | [Nontrivial branch](../../papers/red/main.tex#L1047) | C, D. All relevant reachable terminal models must satisfy Frobenius normality or carry the specified ruling. [One suitable model suffices](VALIDATION.md#classification-can-be-narrowed). |
| Original [`ResolutionHypothesis`](Surfaces/Red/GeometricReduction.lean) | [Nonreduced change](../../papers/red/main.tex#L662) | E. Under numerical finiteness it is [equivalent to the trivial branch](VALIDATION.md#resolution-is-the-main-concern). The direct theorem derives it internally. |

## Separable closure

For $K=k^{\rm sep}$ the [earlier theorem](Surfaces/Red/Main.lean#L92)
[constructs `SeparableHypotheses`](Surfaces/Red/Main.lean#L76) for $p\ge7$
from the four assumptions below. The [proof guide](PROOF.md#passage-to-a-separable-closure)
explains the [field change in the paper](../../papers/red/main.tex#L660).

| Input | Status and scope |
| --- | --- |
| `ClassGroupFiniteness K` | D. A single hypothesis gives numerical finiteness over both fields by [composing scalar extensions](Surfaces/Red/Separable/Reduction.lean#L27). |
| `ClosedFiberGeometry K p` | B, C, D. The seven fields below now apply over $K$, using the closed image and degree of the chosen fiber. Lean proves parity. |
| [`CanonicalExistence K` on $X_K$](Surfaces/Red/Separable/Reduction.lean#L48) | B. Supply a canonical invertible sheaf with top-degree duality on the extended regular surface. With a canonical bundle on $X$, this is [equivalent to canonicity of its pullback](RedValidation.lean#L318). |
| `ClassificationHypothesis k X p` | C, D. The terminal model classification applies over the original field. |

The [surface conditions](Surfaces/Red/Separable/Surface.lean#L112),
[zero-degree tests](Surfaces/Red/Separable/Canonical.lean#L111) and
[descent of geometric reducedness](Surfaces/Red/Separable/Reduction.lean#L54)
are deductions (A). The existence input is separate from the comparison of
canonical representatives on resolutions in the next table.

## Seven geometric inputs

The last six fields quantify over infinite fields finite over the field
where the geometry is supplied. The [paper first passes to a separable closure](../../papers/red/main.tex#L660).
This difference matters both for smoothness of the ruling and for parity.
When $k$ is separably closed, [`regularCase_of_closed_fiber_geometry`](Surfaces/Red/Main.lean#L59)
changes only the fifth input. The [conversion](Surfaces/Red/ClosedFiberGeometry.lean#L55)
uses separable closedness of every finite extension $l/k$. For an arbitrary field,
the [separable closure theorem](#separable-closure) applies this conversion over $K$.

| Field | Paper | Status and scope |
| --- | --- | --- |
| [`existence`](Surfaces/Red/ResolutionGeometry.lean#L33) | [Minimal resolution](../../papers/red/main.tex#L669) | B, D. Resolve the normalized change for **every** finite height-one extension, including the identity. Lean handles minimization separately. |
| [`canonical`](Surfaces/Red/ResolutionGeometry.lean#L43) | [Canonical discrepancy](../../papers/red/main.tex#L670) | B, D. Choose a canonical divisor upstairs agreeing at strict primes, allowing a change of constants. |
| [`moving`](Surfaces/Red/ResolutionGeometry.lean#L56) | [Moving part](../../papers/red/main.tex#L665) and [point case](../../papers/red/main.tex#L700) | D. Choose a member with avoidance and effective exceptional corrections preserving numerical equivalence. Lean uses this to construct a strict lift. |
| [`terminal`](Surfaces/Red/Models/Resolution/Ruling.lean#L71) | [MMP and bounds](../../papers/red/main.tex#L451), [smoothness](../../papers/red/main.tex#L474) | B, D. A terminal model with the correction gives the point bounds or a smooth ruling. The cited smoothness assertion uses separable closedness. |
| [`fiberData`](Surfaces/Red/FiberGeometry.lean#L24) | [Conditions (a) and (b)](../../papers/red/main.tex#L686) through [Lemma 4.5](../../papers/red/main.tex#L774) | C, D. Produce the data in the next table on any ruling satisfying [`RulingLaw`](Surfaces/Red/ResolutionGeometry.lean#L68). The domain includes the Cartier index bound and the numerically trivial Cartier relation. |
| [`supports`](Surfaces/Red/Models/Resolution/Ruling.lean#L77) | [Contractions](../../papers/red/main.tex#L436) and [connectedness](../../papers/red/main.tex#L894) | C. Supply the incidence history. Lean derives separation and exhaustion of the support. |
| [`fibers`](Surfaces/Red/Models/Resolution/Ruling.lean#L86) | [Reducible fibers](../../papers/red/main.tex#L529) and [special fiber](../../papers/red/main.tex#L968) | C. Supply the cycle through a negative vertical neighbor of a section, including its intersection identities. Lean deduces the obstruction. |

## Horizontal intersections

Write $E_o$ for the chosen horizontal prime, $F$ for the general fiber and
$V$ for the residual strict transform. The indices refer to the connected
exceptional locus over the chosen center $P$. In Lean, $a_i,c_i,d_i$ are the
paper's discrepancy and two pullback coefficients **multiplied by** $p$.
The multiplicity $m_i$ is unchanged. Write $b$ for the intended residue degree
and $q_i$ for [the actual degree](Surfaces/Red/Models/Resolution/PrimeDegree.lean#L36)
of the restriction $E_i\to B$ of the ruling. This is the function field
degree for dominant primes and zero for the others.

| Lean data or conclusion | Paper | Status and scope |
| --- | --- | --- |
| [`ExceptionalData`](Surfaces/Red/NumericalResolution.lean#L42) | [Choice of center](../../papers/red/main.tex#L770) and [connected exceptional locus](../../papers/red/main.tex#L780) | B, C. Supply distinct primes, negative squares, connected incidence, a canonical representative and nonnegative coefficients. Supply $m_o>0$ and nonnegative $E_i\cdot V$. |
| `coefficients`, `orthogonalF`, `orthogonalV`, `orthogonalK` | [Clearing denominators](../../papers/red/main.tex#L686), [pullback cuts](../../papers/red/main.tex#L780) | C. Supply $pm_i=a_i+(p-1)(c_i+d_i)$ and the three local zero intersections below. Lean derives the [combined equation on each prime](Surfaces/Red/NumericalResolution.lean#L93). |
| [`RulingFiber`](Surfaces/Red/Models/Resolution/RulingFiber.lean#L43) | [General fiber and choice of horizontal prime](../../papers/red/main.tex#L725), [fiber equation](../../papers/red/main.tex#L740) | C. Supply a dominant prime, a general fiber, nonnegative $u,t$, the intersection comparisons and the fiber equation below. Lean derives positivity of $q_o$ and constructs the [numerical data](Surfaces/Red/Models/Resolution/RulingFiber.lean#L69). |
| [`sectionBound` and `horizontal`](Surfaces/Red/HorizontalDegrees.lean#L47) | [Adjunction on the horizontal prime](../../papers/red/main.tex#L748) | A. For $p\ge5$ Lean obtains $m_o=2$, $q_o=1$, $u=t=0$ and $m_iq_i=0$ for $i\ne o$. Neither parity nor knowledge of the constant field is used. |
| [`positiveMultiplicity`, `vertical`, `sectionF`, `residual_zero`](Surfaces/Red/HorizontalDegrees.lean#L89) | [Lemmas 4.4–4.5](../../papers/red/main.tex#L758) | A. Positivity propagates over the chosen connected locus, giving $q_i=0$ for all its other primes and $F\cdot V=0$. Outside this locus only the aggregate degree $t$ is controlled. |
| [`section_and_vertical`](Surfaces/Red/Models/Resolution/RulingFiber.lean#L100) | [Geometric consequences of degree one](../../papers/red/main.tex#L766) | A. Lean proves that degree one gives an isomorphism to the base, a section has weight one, and degree zero implies contraction. |
| [`pointClosed`, `baseDegree`](Surfaces/Red/Models/Resolution/ClosedRulingFiber.lean#L55) | [Fiber over a closed point](../../papers/red/main.tex#L725) | C. In `ClosedFiberGeometry`, supply closedness of $x=f(\eta_F)$ and $b=[\kappa(x):l]$ over the ruling field $l$. Lean [deduces contraction](Surfaces/Red/Models/Resolution/PrimeDegree.lean#L109). |
| `odd` | [Parity argument](../../papers/red/main.tex#L964) | A over separably closed fields with the preceding input. Lean [proves oddness](Surfaces/Red/Models/Resolution/ClosedRulingFiber.lean#L39) for $p\ne2$. D for the general-field `FiberGeometry`, which still assumes oddness. |
| `canonical`, `closed`, `general`, `fiber`, `fiberVertical`, `fiberOrthogonal` | [General fiber](../../papers/red/main.tex#L725) and [center](../../papers/red/main.tex#L770) | B, C. Identify the canonical representative and prime fiber, give closed images of the exceptional primes and vanishing intersections of the fiber with vertical primes. |
| `W`, `effective`, `residual`, `offSection`, `formula` | [Full boundary](../../papers/red/main.tex#L888) | C, D. Supply an effective vertical remainder off the section and the global numerical boundary equation. Lean uses these properties of $W$ without identifying it term by term with $(p-1)V+E''$. |
| [`RulingIntersections.exclude`](Surfaces/Red/Models/Resolution/Horizontal.lean#L81) | [Final obstruction](../../papers/red/main.tex#L968) | A. For $p\ge7$ the support, special fiber and minimality arguments exclude this ruling. |

### Equations and limits

For every indexed prime $E_j$, Lean uses

$$
 E_j\cdot(pF+\sum_i c_iE_i)=
 E_j\cdot(pV+\sum_i d_iE_i)=
 E_j\cdot(pK+\sum_i a_iE_i)=0.
$$

[The original global representatives imply these identities](Surfaces/Red/Resolution.lean#L85).
Divisors supported over other centers need not be represented by these local sums.
The separate Cartier relation on the normal surface and the numerical boundary
equation on the resolution remain in use.

The fiber inputs are $E_i\cdot F=bq_i$, $F\cdot V=bu$ and

$$
 (p-1)u+\sum_i m_iq_i+t=2.
$$

The nonnegative integer $t$ allows contributions from other centers.
For $p\ge5$, adjunction, nonnegative off-diagonal intersections and divisibility of
$E_o\cdot F$ by the weight of $E_o$ imply
$p-1\le 2+(m_o-1)(-E_o^2)$. Thus $m_o\ge2$. Since $q_o>0$, the fiber
equation forces equality and leaves no other positive contribution.
The cut equations then give $c_i>0$ and hence $m_i>0$ on the connected locus.
This use of the positivity argument from Lemma 4.5 avoids extending the
weighted vanishing in Lemma 4.4 to primes of unknown multiplicity.

### From degrees to geometry

With abstract degrees, [`section_criteria_iff`](RedValidation.lean#L248)
shows that the three implications carry the full geometric conclusions
once the degree computation is known. The current input fixes the degrees
using the maps themselves. Lean [derives the previous input](Surfaces/Red/FiberGeometry.lean#L31).
The reverse implication between packages has not been shown.

For a dominant prime the map is proper and nonconstant, hence finite.
The normal base curve has valuation rings as local rings, giving flatness.
[Rank equals function field degree](Surfaces/Red/Models/Resolution/PrimeDegree.lean#L79),
so degree one gives an isomorphism and degree zero excludes dominance.
The [retraction to the section](Surfaces/Red/Models/Resolution/PrimeDegree.lean#L125)
gives weight one from the exact constants of the surface.

**Remaining comparison.** To justify $E_i\cdot F=bq_i$, it suffices to supply a
class $L$ of degree $b$ on the base whose pullback has the same intersections
as $F$ on the indexed primes. Lean proves this by
[projection](Surfaces/Red/Models/Resolution/PrimeDegree.lean#L146).
[An independent check](RedValidation.lean#L270) uses that comparison to recover
the geometric conclusions starting from the old numerical data. It needs no
parity assumption. Constructing the general fiber and verifying the comparison
for it remain open.
