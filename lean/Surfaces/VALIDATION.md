# Validation of Red, Theorem 1.2

**Verdict.** The Lean target captures the regular case with a supplied canonical
bundle. [M18b.2g](#m18b2g-branch-assumptions) found that the curve formula
has the strength of the surface conclusion once a suitable ruling is fixed.
[M18c](#m18c-curve-duality) proves this formula from duality on the original
curve. [M18d](#m18d-constructing-the-curve-trace) constructs this duality
from the geometry of the section. [M18e](#m18e-vertical-representatives)
derives the vertical divisor from a pullback identity.
[M18f](#m18f-projective-line-bundles) proves the identity for a projective
line bundle with a section. [M18g](#m18g-finite-splitting-covers) proves
the square identities when a finite cover supplies the section and charts.
[M18h](#m18h-constant-fields-on-splitting-covers) allows the constant field
to grow on this cover. [M18i](#m18i-relative-canonical-base-change)
proves the relative canonical identity from the splitting square.
[M18j](#m18j-the-generic-conic) derives the cover and section from the
generic conic.
The [four remaining assumptions](ASSUMPTIONS.md#consolidated-inputs)
still include the model and the three inputs over the separable closure.

The original conditional theorem is valid. Its resolution assumption has the full
logical strength of the numerically trivial branch once numerical finiteness is
available. Consequently the current proof establishes a conditional reduction.
[M18b.1](#m18b1-a-sufficient-replacement-for-the-resolution-assumption)
derives this assumption from seven more general geometric inputs.
[M18b.2a–M18b.2c](#m18b2am18b2c-local-intersections-and-degrees)
refines the ruling input and proves the horizontal degree computation.
[M18b.2d](#m18b2d-the-section-criterion) connects it to the actual curve maps.
[M18b.2e](#m18b2e-residue-degrees) derives parity over separably closed fields.
[M18b.2f](#m18b2f-separable-closure) transfers this argument to an arbitrary
ground field, assuming existence of a canonical bundle on the extended surface.

[RedValidation.lean](RedValidation.lean) imports the public development. The proof
library never imports the validation file. The validation lemmas are in
`Surfaces.Red.Validation`. Only the implications stated in Lean are machine-checked.
The comparison with the paper also uses the mathematical identifications below.

## M18a. Statement comparison

Compare [Theorem 1.2](../../papers/red/main.tex#L99) and the
[conventions in §2](../../papers/red/main.tex#L206) with
[Statements.lean](Surfaces/Red/Statements.lean).

| Paper | Lean | Assessment |
| --- | --- | --- |
| Field of characteristic $p\ge 7$ | `Field k`, `CharP k p`, `7 ≤ p` | [`expChar_of_bound`](RedValidation.lean#L63) derives the additional `ExpChar` instance. There is no perfectness or separable closedness hypothesis. |
| Regular surface | `RegularSurface.integral`, `dimension`, `regular` | Integral, topological dimension two, regular local ring at every point. Smoothness over the field is unnecessary. |
| Projective over $k$ | `proper` and `ample` | Properness includes separatedness and finite type. Over a field, properness and an ample invertible sheaf give projectivity by the [projectivity criterion](https://stacks.math.columbia.edu/tag/01W7). A projective embedding gives the converse. |
| $H^0(X,\mathcal O_X)=k$ | `constants` | Bijectivity of the actual structure map on sections fixes the identification over $k$. |
| $-K_X$ nef | `IsCanonical` and `TestDegrees ... (· ≤ 0)` | The sign is for $K_X$. All integral closed curves over $k$ are tested, including singular curves. |
| Geometrically integral over $k$ | `GeometricallyIntegral (X ↘ Spec (.of k))` | The conclusion is the scheme property. [Geometric irreducibility](Surfaces/Red/Constants.lean) and the [reducedness cases](Surfaces/Red/Statements.lean#L60) are separate proof steps. |

### Canonical bundle and possible vacuity

[`regularCase_iff`](RedValidation.lean#L51) rewrites the universal quantifier over
canonical bundles as an implication from the existence of **one** canonical bundle
satisfying the degree test. If no bundle realizes the trace condition, the implication
holds vacuously. The Lean development does not construct this bundle from regularity.

There is a standard mathematical reason to expect a witness. A regular scheme is
[Gorenstein](https://stacks.math.columbia.edu/tag/0AWV). On an integral proper
surface the dualizing sheaf is then invertible. The functorial isomorphism in
[duality for proper schemes, Lemma 48.27.1(6)](https://stacks.math.columbia.edu/tag/0FVU)
identifies maps into this sheaf with linear functionals on second cohomology.
The image of the identity gives the trace, and naturality gives the required
formula for every map. This is an external justification of the encoding.

Lean does establish [uniqueness up to isomorphism and invariance of the degree
tests](RedValidation.lean#L26). The two traces give maps in opposite directions.
Injectivity of both duality maps forces both composites to be identities.
Consequently the choice of a canonical representative cannot change the branch.

### Degree on singular curves

A closed curve on a proper surface is proper. The truncation at two uses precisely
$H^0$ and $H^1$. Coherent cohomology is finite dimensional here and vanishes above
degree one. Thus the difference computes the [degree of the restricted line
bundle](https://stacks.math.columbia.edu/tag/0AYQ), which agrees with the
[degree of its first Chern cycle](https://stacks.math.columbia.edu/tag/0AZ0)
and the [paper's intersection convention](../../papers/red/main.tex#L309).
Lean proves [agreement with TauCeti's curve intersection test](Surfaces/Red/Intersection/Curve.lean#L31).
The cycle comparison in this paragraph is mathematical context.

## M18b. Logical strength of the assumptions

Fix $k,X,p$ and the surface hypotheses of the theorem, including a canonical
bundle with the degree sign test. Write $F$ for `ClassGroupFiniteness k`, $R$ for
`ResolutionHypothesis k X p`, $C$ for `ClassificationHypothesis k X p`, and $G$
for geometric integrality. The following equivalences hold for this fixed surface.

| Branch | Lean proves | Reason |
| --- | --- | --- |
| $K_X\equiv0$ | [`MainHypotheses` $\iff F\land G$](RedValidation.lean#L167) | Classification is vacuous. Geometric integrality rules out the trigger for resolution. |
| $K_X\not\equiv0$ | [`MainHypotheses` $\iff F\land C$](RedValidation.lean#L181) | The resolution assumption is vacuous. |

### Resolution is the main concern

With numerical finiteness on $X$ alone, [`resolution_iff_trivial`](RedValidation.lean#L85)
proves the following equivalence for the fixed field, structure map and characteristic.

$$
R \iff \bigl(7\le p \Rightarrow \mathrm{RegularSurface}(k,X) \Rightarrow
\forall\,\omega,\; \mathrm{IsCanonical}(\omega) \Rightarrow
\omega\equiv 0 \Rightarrow G\bigr).
$$

Here $\omega\equiv 0$ means zero degree on every integral closed curve, as in the
[branch proposition](RedValidation.lean#L67).

* **Forward.** The proof supplies finite generation on witness resolutions,
  uses the ordinary resolution reduction and discharges classification by
  uniqueness of the canonical degree tests. No classification assumption is needed.
* **Reverse.** The [resolution input](Surfaces/Red/GeometricReduction.lean#L30)
  is triggered only by a nonreduced tensor product $K\otimes_k k(X)$.
  Geometric integrality implies geometric reducedness of the function field,
  contradicting that trigger. [This direction](RedValidation.lean#L75)
  requires no numerical finiteness and constructs no resolution.

The forward argument includes real geometry and numerical contradictions.
For example, [`no_section_fiber`](RedValidation.lean#L111) checks that the full
section and fiber data force a contradiction at $p\ge7$. The equivalence is
compatible with a valid proof by contradiction. There is no recursive Lean proof.
The risk arises if one justifies $R$ by appealing to Theorem 1.2 or its trivial
branch. That would be circular. An independent proof must construct the data of
[`ResolveCanonical`](Surfaces/Red/Reduction.lean#L114) from geometric hypotheses.
In particular, the [paper's §4 proof](../../papers/red/main.tex#L660) first passes
to a separable closure and uses the full Frobenius base change. The Lean input
ranges over arbitrary finite height-one witnesses of degree at least $p^2$.
Transferring that geometry needs an argument.

### Finiteness is broader than required

[$F$](Surfaces/Red/Hypotheses.lean) concerns all finite separable covers of the
line over $\bar k(t)$ and class groups modulo squares. Its type contains no
surface conclusion. At the characteristic bound the [pencil argument](Surfaces/Red/Kummer/Pencils/GeometricLines.lean)
and [numerical comparison](Surfaces/Red/Models/Bounds/NumericalFiniteness.lean)
supply `NumericalFiniteness k X`. This local finite generation statement suffices
for the reduction. No converse or strict separation of the two propositions is claimed.

### Classification can be narrowed

[`ClassificationHypothesis`](Surfaces/Red/Assembly.lean#L142) asks for every
canonical divisor representative and every qualifying reachable terminal model.
It allows either normality after Frobenius base change or a smooth ruling with
section, vertical twist and a curve formula. The [paper's argument in §5](../../papers/red/main.tex#L1047)
uses Mori fiber geometry. A ruling alone does not supply the specified section or twist.
The normality alternative can cover a model without a section.

Lean verifies two more precise facts.

1. [`one_model_of_classification`](RedValidation.lean#L140) extracts one suitable
   birational model from classification and numerical finiteness.
   [`regularCase_of_one_model`](RedValidation.lean#L156) proves the reduction with
   only numerical finiteness, $R$ and existence of such a model on the nontrivial
   branch. The model needs a function field isomorphism over $k$ and either Frobenius
   normality or a section ruling with nonnegative canonical square.
2. For $p\ge5$ and nonpositive degree, [`curve_formula_iff`](RedValidation.lean#L118)
   identifies the [curve formula](Surfaces/Red/Mori.lean#L39) with geometric
   reducedness of the base curve. The [ruling square identity](Surfaces/Red/Models/Contractions/Endpoint.lean)
   gives this degree range in the application. An independent curve argument is
   required here. Geometric reducedness of the starting surface alone has not
   been shown to imply the full classification hypothesis.

## M18b.1. A sufficient replacement for the resolution assumption

[`regularCase_of_resolution_geometry`](Surfaces/Red/Main.lean) uses class group
finiteness, [seven separate geometric inputs](PROOF.md#seven-resolution-inputs) and
classification. [`ResolutionGeometry.resolve`](Surfaces/Red/ResolutionReduction.lean#L196)
derives $R$ from these seven inputs alone. The original equivalences in M18b
still apply to $R$. There is no reverse implication proved for the new package.

Three checks distinguish this formulation from the original one.

1. [`resolve_without_obstruction`](RedValidation.lean#L188) constructs the required
   data for any finite height-one change over an infinite ground field, given the
   geometric inputs, numerical finiteness and a bundle of degree zero. It requires
   neither a nonreduced tensor product nor a proof that the bundle is canonical.
   [`identity_resolution`](RedValidation.lean#L200) specializes existence to the
   identity field extension, where there is no obstruction.
2. [`regularCase_of_separate_inputs`](RedValidation.lean#L207) combines this
   replacement with numerical finiteness on the starting surface and one suitable
   birational model on the nontrivial branch.
3. The [dependency check](RedValidation.lean) traverses the Red definitions and
   constructors used by `ResolutionGeometry`. It rejects references to the target,
   the original bundled inputs, geometric integrality or reducedness, and the
   assembled support and special fiber predicates. This checks named dependencies.
   It cannot rule out a logically equivalent reformulation.

**Remaining risk.** These are sufficient conditions, and may be stronger than the
paper needs. In particular, [`HorizontalSections`](Surfaces/Red/ResolutionGeometry.lean#L92)
still requests the [cleared divisor relations](Surfaces/Red/Resolution.lean#L54)
and a [section with vertical remainder](Surfaces/Red/Models/Resolution/Section.lean#L200)
for general ruled resolutions satisfying its premises. The input includes the
odd degree of the chosen general fiber and globally represented pullbacks.
The [paper](../../papers/red/main.tex#L660) first changes the ground field.
[M18b.2f](#m18b2f-separable-closure) establishes the field transfer given
canonical existence upstairs. Constructing the geometric data in this generality
remains open in the formalization. The unconditional small-rank result is unchanged.

## M18b.2a–M18b.2c. Local intersections and degrees

[`regularCase_of_intersection_geometry`](Surfaces/Red/Main.lean#L45) retains the
class group and classification inputs. Its resolution package changes the
fifth field. The other six inputs have the same statements as in M18b.1.

1. **M18b.2a.** The [assumption register](ASSUMPTIONS.md) maps each input to
   the paper and records the extra scope of the Lean statements.
2. **M18b.2b.** [`global_to_local`](RedValidation.lean#L228) checks the
   three consequences of the old global representatives. The refined
   argument takes these local intersection equations directly. For the
   ruling itself, vanishing against vertical primes suffices in place of a
   line bundle from the base. No converse is asserted.
3. **M18b.2c.** [`horizontal_before_section`](RedValidation.lean#L217)
   checks multiplicity two, degree one, vanishing of the residual degree
   and zero intersection with every other indexed prime for $p\ge5$.
   Its inputs contain no section isomorphism, weight-one equality or parity
   hypothesis. [`regularCase_of_local_inputs`](RedValidation.lean#L237)
   combines the resulting reduction with the restricted finiteness and
   one-model hypotheses of M18b.

The dependency check follows the original and refined geometry inputs and
the pre-section degree data separately. For the latter two it rejects references
to the global resolution package and the structures that already specify
section intersections. It also checks that the new public theorem reaches
`RulingIntersections.exclude`, and that this proof uses the degree and positivity
lemmas without depending on the old global resolution package. It checks named
dependencies, without proving independence.

[`section_criteria_iff`](RedValidation.lean#L248) checks a limitation of this
refinement. For fixed fiber data and $p\ge5$, the three geometric implications
have exactly the strength of the corresponding geometric conclusions. The
degree computation is now a Lean deduction. The new package still assumes
existence of the exceptional data and fiber equation, the geometric degree
criteria, parity and the vertical boundary.
The local equations alone are weaker requirements on representatives.
There is no proof that either complete package implies the other.

## M18b.2d. The section criterion

[`regularCase_of_fiber_geometry`](Surfaces/Red/Main.lean#L52) replaces
`IntersectionGeometry.sectionData` with [`FiberGeometry.fiberData`](Surfaces/Red/FiberGeometry.lean#L40).
Its degree function comes from the morphism on each prime.
[`isIso_iff_degree_one`](Surfaces/Red/Models/Resolution/PrimeDegree.lean#L97) proves
the criterion in both directions. The forward use in the paper is the implication
from degree one to an isomorphism. The proof also derives weight one and contraction
of every other indexed prime. [The three implications](Surfaces/Red/Models/Resolution/RulingFiber.lean#L80)
now have proofs independent of the section hypothesis.

Two additional checks exercise the refinement.

1. [`section_of_fiber_test`](RedValidation.lean#L270) recovers all three conclusions
   from the abstract degrees and a comparison with a degree-$b$ class on the base.
   It needs neither parity nor the full boundary formula. The main theorem takes
   the numerical intersection comparison directly.
2. [`regularCase_of_fiber_inputs`](RedValidation.lean#L288) combines the new package
   with numerical finiteness on the original surface and one suitable model.

The dependency checks reject the old abstract degree and section structures
in `FiberGeometry`. They verify that the criterion uses finite flatness and
the rank calculation, and that the public theorem reaches the three geometric
proofs and the numerical degree argument. The [remaining assumptions](ASSUMPTIONS.md#horizontal-intersections)
include the general fiber equations, the odd degree and the vertical boundary.

## M18b.2e. Residue degrees

[`regularCase_of_closed_fiber_geometry`](Surfaces/Red/Main.lean#L59) assumes
$k$ separably closed. For every finite extension $l/k$ in the ruling input,
[`ClosedRulingFiber`](Surfaces/Red/Models/Resolution/ClosedRulingFiber.lean#L55)
specifies a closed image $x=f(\eta_F)$ and identifies $b=[\kappa(x):l]$.
Lean recovers contraction and the [parity argument](../../papers/red/main.tex#L964).

1. [`closed_point_over_extension`](RedValidation.lean#L297) checks $b=p^n$ and
   $b\bmod 2=1$ for $p\ne2$ on any scheme locally of finite type over $l$.
2. [`regularCase_of_closed_fiber_inputs`](RedValidation.lean#L307) checks that
   numerical finiteness and one suitable model still suffice alongside the
   new geometry.

The checks look for the residue degree in the constructor, reject direct
uses of oddness or remainder there and exclude the previous fiber packages
from the new inputs. They also check that the public proof reaches the
power and parity lemmas. These syntactic checks do not establish logical
independence. Constructing the fiber and verifying its intersection equations
remain open.

## M18b.2f. Separable closure

[`regularCase_of_separable_closure`](Surfaces/Red/Main.lean#L92) concludes
`RegularCase k X p` for the original field $k$. The [public example](RedAudit.lean#L45)
instantiates $K$ with `SeparableClosure k`. The [four inputs](ASSUMPTIONS.md#separable-closure)
include existence of a canonical bundle on $X_K$ with the specified trace.

1. [`canonical_existence_iff_pullback`](RedValidation.lean#L318) shows exactly
   what this existence input entails. Given a regular surface and its canonical
   bundle, existence after separable algebraic extension is equivalent to the
   pullback satisfying `IsCanonical`. The proof uses the equality of line bundle
   classes and transports the trace along the resulting isomorphism.
2. [`regularCase_of_separable_inputs`](RedValidation.lean#L333) checks an alternative
   proof using only numerical finiteness on $X_K$ and one suitable birational
   model over $k$ in the nontrivial branch. It uses the same canonical existence
   and closed-fiber geometry inputs.

The dependency checks exclude degree tests, the ruling packages and the
geometric conclusion from `CanonicalExistence`. They check that the proof
of the degree comparison uses the two supplied canonical bundles independently
of that existence input. The public theorem reaches the affine regularity
proof, exact constants, both degree arguments, parity, numerical finiteness and
descent. The theorem does not construct a dualizing sheaf on $X_K$ or transfer
nefness in the nontrivial branch. Classification takes place over $k$.

## M18b.2g. Branch assumptions

[`regularCase_of_separable_hypotheses`](Surfaces/Red/Main.lean#L67) takes
[four inputs](ASSUMPTIONS.md#consolidated-inputs) for $K=k^{\rm sep}$. Let $T$
denote the conjunction of numerical finiteness on $X_K$, canonical existence
there and `ClosedFiberGeometry K p`. Lean checks the following statements.

* [Trivial branch](RedValidation.lean#L377). Given a canonical bundle on $X$
  with all test degrees zero, `SeparableHypotheses` is equivalent to $T$.
  All canonical bundles have the same tests, so the model field holds vacuously.
* [Nontrivial branch](RedValidation.lean#L388). For $p\ge7$ and a regular
  surface with canonical test degrees nonpositive and not all zero, the same
  package is equivalent to $T$ together with [`OneModel`](RedValidation.lean#L123).
  Only the model enters the [proof of this branch](Surfaces/Red/Assembly.lean#L36).
* [Second proof](RedValidation.lean#L398). The validation route recovers
  `RegularCase` via the earlier resolution equivalence and its own model
  argument. The public proof uses [resolution on every finite height-one
  change](Surfaces/Red/Separable/Branches.lean#L27) directly.

**Strength of the curve formula.** Let $X$ be a regular surface and fix a
model $B$ with a $k$-isomorphism $k(X)\simeq k(B)$. Suppose $g:B\to C$ is
smooth over a base $f:C\to\operatorname{Spec} k$, with a section and
$f\circ g$ the structure map. For $p\ge5$ and $d\le0$,
[`curve_formula_iff_integral`](RedValidation.lean#L356) proves

$$
\operatorname{CurveFormula}(p,f,d)
\quad\Longleftrightarrow\quad X\text{ is geometrically integral over }k.
$$

The proof assumes neither `SectionRuling` nor its formula. The [curve
calculation](RedValidation.lean#L118) identifies the formula with geometric
reducedness of $C$. Reducedness ascends along the smooth map and descends
along the faithfully flat map after every field extension, since the section
gives surjectivity. Birational invariance transfers geometric reducedness to
$X$, which is already geometrically irreducible.

In the application, the [square identity](Surfaces/Red/Models/Contractions/Endpoint.lean#L62)
gives $K_B^2=-4d$, so the model's nonnegative square gives $d\le0$. This
audit leaves model existence, the section and the twist unproved. It gives
no converse for the whole model hypothesis. The [next step](#m18c-curve-duality) supplies an independent derivation
from a trace on the base curve.

**Dependency checks.** The [validation traversal](RedValidation.lean#L525)
rejects the earlier class group, resolution and classification hypotheses in
the consolidated proof. It checks that the §4 resolution construction works without
the finite obstruction and that §5 uses neither termination nor the §4 inputs.
When inspecting `SeparableHypotheses`, it allows one direct reference to
`GeometricallyReduced` from `CurveFormula` because that predicate tests the
base curve. The equivalence above audits the meaning of this reference.
These checks track names and cannot establish logical independence.

## M18c. Curve duality

The [new theorem](Surfaces/Red/Main.lean#L113) retains the three §4 inputs of
M18b.2g. In §5 [`TraceModel`](Surfaces/Red/Models/Contractions/TraceRuling.lean#L91)
keeps the Frobenius normality alternative and the section, twist and square
conditions of the ruling alternative. The extra datum on the ruling base is a
line bundle representing the dual of $H^1$ by a single trace. The proof
constructs `SeparableHypotheses` from these inputs. No converse is claimed.

1. [`CurveFormula.of_trace`](Surfaces/Red/Canonical/Curve.lean#L140) works for
   $p\ge3$ on a normal proper integral curve with exact constants. Its trace
   applies to all finitely presented modules, including finite pushforwards.
   The proof constructs the normalized curve over a finite witness, the
   canonical relation and the degree comparison used in the
   [proof guide](PROOF.md#canonical-degree-on-the-base-curve). It handles
   a larger field of constants on the normalization.
2. [`positive_canonical_degree`](RedValidation.lean#L403) checks the needed
   consequence for $p\ge5$. Failure of geometric reducedness forces positive
   canonical degree. The [paper](../../papers/red/main.tex#L588) deduces failure of geometric normality
   on the base from failure of geometric regularity of the ruled surface. The formalization only seeks geometric
   reducedness in this step.
3. [`ruling_formula`](RedValidation.lean#L412) checks the formula at precisely
   $2h^1(\mathcal O_C)-2h^0(\mathcal O_C)$ for the section in the model.
   Neither the square inequality nor a hypothesis about the starting surface's
   geometric integrality enters this derivation.

The [dependency checks](RedValidation.lean#L558) exclude `CurveFormula`,
`SectionRuling`, the canonical correction, the degree expression and the
geometric conclusion from `CurveTraceHypotheses`. The exception in the older
check for `SeparableHypotheses` does not apply here. The new curve proof must
reach finite witness extraction, the correction, trace transport and both
degree calculations. It cannot use `RegularSurface`, `RegularCase` or the
earlier `CurveFormula.of_canonical` reduction.

## M18d. Constructing the curve trace

The [M18d theorem](Surfaces/Red/Main.lean#L133) replaces `TraceModel`
with [`GeometricModel`](Surfaces/Red/Models/Contractions/GeometricRuling.lean#L54).
On the ruling branch, the section inherits an ample class, regularity and
exact constants. This suffices to construct a single trace for every
finitely presented coefficient sheaf, including the pushforwards used in
M18c. The [proof guide](PROOF.md#canonical-degree-on-the-base-curve)
explains the extension from line bundles to coherent sheaves.

[`formula_of_ample`](RedValidation.lean#L418) checks the formula for a
normal proper integral curve with exact constants and an ample class.
The [dependency checks](RedValidation.lean#L567) enforce three properties.

- The curve trace proof uses the line bundle argument and descent through
  a presentation. It is independent of `Model`, `RegularSurface`, surface
  duality and `CurveFormula`.
- `GeometricHypotheses` uses the geometric model and excludes both older
  ruling packages, the curve formula and the geometric conclusion. Surface
  duality still occurs in the model and the canonical existence input, so a
  separate check inspects the ruling constructor for a direct trace requirement.
- The public theorem uses the trace construction, the M18c curve calculation
  and both branch proofs. The [public example](RedAudit.lean#L65) specializes
  it to the separable closure.

## M18e. Vertical representatives

The [M18e theorem](Surfaces/Red/Main.lean#L150) retains the §4 assumptions.
In §5 the ruling input gives a section and the identity
$\mathcal O_B(K_B+2S)\simeq g^*L$. The [vertical representative](Surfaces/Red/Intersection/Vertical.lean#L73)
follows for every line bundle on the curve, independently of the canonical
class and the sign of the square.

- [`pullbacks_orthogonal`](RedValidation.lean#L426) checks that any two
  divisor classes pulled back from an integral curve have zero intersection
  under the stated properness and regular surface hypotheses.
- [`ruling_model_iff`](RedValidation.lean#L437) proves equivalence with the
  M18d model assumption. The removed data were redundant.
- The [dependency checks](RedValidation.lean#L577) exclude `Contracted` from
  the ruling data and require the main proof to use the support calculation,
  contraction over closed points, vertical pairing and the square identity.

The [public example](RedAudit.lean#L71) uses `RulingHypotheses`. This version
requires a section over $k$. [M18g](#m18g-finite-splitting-covers) treats
the [finite base change in the paper](../../papers/red/main.tex#L500).

## M18f. Projective line bundles

The [bundle theorem](Surfaces/Red/Main.lean#L169) derives the canonical
twist from local product charts and a section. In particular, the ruling
input contains no class $L$ or choice of vertical divisor. Lean uses
the residue degree of each closed point for both the weight of the fiber
and its intersection with the section.

[`twist_square_zero`](RedValidation.lean#L447) checks $(K_B+2S)^2=0$ under
the more general closed-fiber hypotheses. It needs a proper map to a normal
integral proper curve, projective lines over its closed points, a prime
mapping isomorphically to the base, and surface duality. It uses no inequality
on $K_B^2$.

The [dependency checks](RedValidation.lean#L579) exclude smoothness, the
closed-fiber condition, the pullback class and contraction data from the
bundle input. The proof must use the chart argument, adjunction,
Riemann–Roch, and descent through vertical primes. The [public example](RedAudit.lean#L77)
applies the result over the original field.

The bundle assumption is a sufficient condition for the earlier ruling
input. No converse is claimed. The [paper](../../papers/red/main.tex#L500)
allows the generic conic to split after finite base change. The next
version handles this descent.

## M18g. Finite splitting covers

The [public example](RedAudit.lean#L83) uses a finite splitting cover in
the nontrivial branch. The [square test](RedValidation.lean#L458) proves
that a divisor has square zero exactly when its pullback along a finite
flat map of positive constant rank does. It applies to any pair of regular
surfaces over the field and any divisor representative of the pulled back class.

The [dependency checks](RedValidation.lean#L588) inspect the ruling constructor
for direct occurrences of the pairing, square, canonical degree and rank.
They exclude the earlier ground-field bundle model and the curve formula
from the hypotheses. The proof of `SplittingRuling.square` must reach
the finite flat projection formula, the calculation on the split surface,
the curve trace construction and rank cancellation. The final theorem
must use this proof and both branches of the reduction.

The [same-field input](Surfaces/Red/Models/Contractions/SplittingRuling.lean#L27)
is now a [special case](Surfaces/Red/Models/Contractions/SplittingRuling.lean#L58)
of the next version.

## M18h. Constant fields on splitting covers

The [public example](RedAudit.lean#L89) applies the theorem with the §4
inputs over the separable closure and an independent field of constants
on the §5 cover. The [square test](RedValidation.lean#L470) quantifies over
two fields without assuming an algebra structure between them. Properness
produces a finite extension. The surface projection formula then shows that
a divisor has square zero exactly when its pullback has square zero.

The [dependency checks](RedValidation.lean#L588) exclude the earlier
same-field ruling, model, hypotheses and projection theorem from the new
route. The canonical square proof must use the factorization through
global constants, the section upstairs, the curve trace construction and
the projection formula with the field degree. The constructor checks
reject an explicit numerical pairing, square, degree or rank.

M18h takes compatibility of relative canonical classes as a field of the
ruling. M18i proves this compatibility.

## M18i. Relative canonical base change

The [public example](RedAudit.lean#L95) reaches geometric integrality from
`SmoothSplittingHypotheses`. The [equivalence test](RedValidation.lean#L485)
forgets relative canonical base change in one direction and reconstructs
it from the very same splitting square in the other.

The [constructor checks](RedValidation.lean#L588) reject explicit trace,
line class pullback, field extension and numerical inputs on the smooth
splitting square. The [dependency checks](RedValidation.lean#L627) exclude
the M18h model from the new hypotheses. They require the comparison proof
to use the surface trace, restriction of scalars, finite duality and
positivity against an ample class. The final proof must also reach the
M18h descent and the §4 reduction. The [assumption register](ASSUMPTIONS.md#finite-splitting-covers)
records the surface models, square bound and splitting geometry still required.

## M18j. The generic conic

The [standalone test](RedValidation.lean#L496) extracts a finite dominant
cover by a normal integral curve and a section of the actual fiber product.
The [dependency checks](RedValidation.lean#L621) exclude the surface models,
bundle charts and normalized pullback presentations from this construction.
They require the splitting point, the generic field calculation, normalization
and extension. The generic conic definition must be independent of splitting.
The hypotheses exclude geometric integrality and geometric reducedness
as inputs. The proof derives both properties for the generic fiber from
smoothness and geometric irreducibility.

The [public example](RedAudit.lean#L101) applies the conditional theorem to
the full surface statement. Its hypotheses exclude the M18i splitting model.
The proof must use the constructed section, its prime image, transport of
charts, relative canonical base change and both branches. The
[assumption register](ASSUMPTIONS.md#generic-conic) gives the quantifiers
on the remaining normalized pullback inputs.

## Reproducing the check

From `lean/Surfaces`, build the library and run the two independent checks.

```bash
lake build
lake env lean -DautoImplicit=false -DwarningAsError=true RedAudit.lean
lake env lean -DautoImplicit=false -DwarningAsError=true RedValidation.lean
```
