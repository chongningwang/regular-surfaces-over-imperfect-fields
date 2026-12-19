# Strict assumption audit for eff

**Verdict.** Lean proves the implications in Theorems 1.1 and 1.5. I found
no input asserting the nonnormal bounds or the large-characteristic
geometric integrality theorem. Case A imports the exponent **12** for
smooth surfaces over an algebraically closed field. That is a genuine
classical special case of the conclusion. The proof of the reduction to it
is part of this project. Several other inputs combine classical results with
comparisons specific to the Lean definitions. A blanket claim that all
such comparisons have been verified would be premature.

[StrictInputs.lean](Surfaces/Eff/StrictInputs.lean) proves narrower versions
of both results. [EffAudit.lean](EffAudit.lean#L540) checks that these have
the original targets, reconstructs the original input structures from their
fields, and checks characteristic five separately. Existing public theorem
signatures are unchanged. The audit [spells out all three conclusions](EffAudit.lean#L570)
and [tests the nef bound on a dimension-zero Albanese map](EffAudit.lean#L587).
The [characteristic-five check](EffAudit.lean#L604) uses only G, R and the Abel map
in the notation below.

## What the checks establish

* The kernel checks terms with the stated parameters. The axiom audits allow
  only `propext`, `Classical.choice` and `Quot.sound`. An explicit hypothesis,
  even an inconsistent one, would pass that test. The source review below
  is separate from that check.
* [RegularSurface and IsCanonical](Surfaces/Red/Statements.lean) require
  integrality, dimension two, regular stalks, properness, an ample class and
  exact constants, then a trace representing top cohomology duality on
  **every** finitely presented module. The target quantifies over any such
  line. Its existence is a separate input when needed on auxiliary surfaces.
* [MainTheorem and NefBound](Surfaces/Eff/Statements.lean#L68) use actual
  line bundle classes and test degrees on all integral closed curves.
  Nonpositivity of the canonical degrees means nefness of the anticanonical
  class. [Albanese.dim_zero_iff](Surfaces/Eff/Albanese.lean#L144) explains
  the use of the unpointed universal property for a trivial Albanese.
  For a given Albanese map the dimension equivalence is proved. General
  existence of such a map is a separate question.
* The original [MainInputs](Surfaces/Eff/Main.lean#L29) has **13** leaf
  requirements, counting the five fields of surface geometry separately.
  [NonnormalInputs](Surfaces/Eff/CaseC.lean#L30) has ten. The original
  `nef_bound` adds curve duality, making eleven. The counts measure package
  fields, not logically independent theorems.

## Sufficient inputs by branch

Write **G** for the first five rows below over every field of characteristic
$p$ in the same universe, **R** for the root test over the ground field,
and **S** for the root test, Abel map and elimination over auxiliary fields
as quantified in [SmallInputs](Surfaces/Eff/StrictInputs.lean#L31).
$K$ denotes the chosen algebraic closure of $k$. These are sufficient sets.
No minimality claim is made.

| Branch | Verified sufficient inputs | Lean proof |
| --- | --- | --- |
| 1.1 A | Resolution, elimination, canonical existence and restriction over $K$, canonical base change from $k$ to $K$, ruled classification, rational Euler characteristic and the smooth exponent over $K$ | [caseA](Surfaces/Eff/CaseA.lean#L40) with [ResolutionInputs](Surfaces/Eff/NormalResolution.lean#L33) |
| 1.1 B | G, root test and canonical base change in characteristic $p$, smooth rational curve existence over algebraically closed fields | [caseB](Surfaces/Eff/CaseB.lean#L105) |
| 1.1 C, $p=2,3$ | G and S for the power bound | [caseC_power](Surfaces/Eff/Power.lean) |
| 1.1 C, $p=5$ | G and R. The power bound even omits the Albanese hypothesis. | [caseC_large_power](Surfaces/Eff/LargePicard.lean#L43) |
| 1.1 C, $p≥7$ | G, R and canonical base change. The conclusion holds for every numerically trivial line without the Albanese hypothesis. | [caseC_large](Surfaces/Eff/CaseCLarge.lean) |
| 1.5, $K_X$ numerically trivial | Same three C branches | [Strict.trivial_case](Surfaces/Eff/StrictInputs.lean#L37) |
| 1.5, $K_X$ numerically nontrivial | G, R and the Abel map over $k$ give the power bound. For the stronger triviality assertion add curve duality over $k$. | [Strict.nef_power](Surfaces/Eff/StrictInputs.lean#L56) and [nef_nontrivial](Surfaces/Eff/NefNontrivial.lean) |

**Consequences.** [Strict.nef](Surfaces/Eff/StrictInputs.lean#L82) drops
`SmoothRationalCurve` entirely. It requires canonical base change and
curve duality only if $p≥7$, and elimination only if $p=2,3$. In
characteristic five all of 1.5 uses G, R and the ground-field Abel map.
The extra proof for the power bound descends the line to the ruling base
and applies `curve_power` directly. Bounding the characteristic of a
nonsmooth genus-one curve would need more duality than this step requires.

[Strict.main](Surfaces/Eff/StrictInputs.lean#L97) takes the three case-A
classification inputs and elimination at the chosen closure. Only for
$p=2,3$ does it request S. The case-B package still quantifies across
fields. In particular this proof does **not** remove the smooth exponent.

## Review of the individual inputs

**Classical** means a standard external statement or its direct
specialization. **Bridge** means a classical route is identifiable but
the stated interface also needs a mathematical comparison or extra
construction. **Close** flags an imported special case near the target.
**Removable** records a narrower proof here. These labels do not claim
that a Lean proof of the input exists.

| Input and exact type | Assessment and scope |
| --- | --- |
| [SurfaceResolution](Surfaces/Eff/BoundaryResolution.lean#L33) | **Classical.** [Lipman, Stacks 54.14.5](https://stacks.math.columbia.edu/tag/0BGJ) applies to excellent surfaces of finite type over a field. Use normalized blowups for projectivity, and normality of the target for preservation of constants. The [Desingularization](Surfaces/Red/Models/Resolution/Minimal.lean) returned here need not be minimal. |
| [CanonicalExists](Surfaces/Eff/NormalInputs.lean#L54) | **Classical.** A regular surface is Gorenstein. Apply [proper Cohen–Macaulay duality](https://stacks.math.columbia.edu/tag/0FVZ) and invertibility of the dualizing module. Smoothness over the ground field is unnecessary. |
| [WeilRestriction](Surfaces/Eff/BoundaryResolution.lean#L43) | **Bridge, high priority.** A [top dual sheaf](Surfaces/Red/Canonical/Global.lean#L44) on the normal target and an arbitrary dualizing line upstairs must yield a single divisor whose strict-transform coefficients agree simultaneously. Use uniqueness of the representing sheaf, compatibility of the normalized dualizing complex with open restriction, the isomorphism in codimension one on the target, and one common rational section. [Duality over fields](https://stacks.math.columbia.edu/tag/0FVU) supplies the starting object. An assertion that two classes are linearly equivalent alone does not give the requested coefficients. The argument assumes no discrepancy sign or crepancy. |
| [SteinCurve](Surfaces/Eff/SteinRuling.lean#L33) | **Bridge.** [Stein factorization](https://stacks.math.columbia.edu/tag/03H2) supplies connected fibers and a finite factor for the proper map. The integral normal source gives a normal integral intermediate scheme. Nonconstant image and the target dimension bound give dimension one. Proper curves are projective. The Lean type includes an ample class and the contraction property. |
| [SurfaceGeometry.finite](Surfaces/Eff/LargeCharacteristic.lean#L32) | **Bridge.** Finite generation concerns the image of the [integral pairing](Surfaces/Red/Intersection/Surface.lean#L105). Use Néron–Severi finiteness, [SGA 6 XIII.5.1 as cited by Poonen–Testa–van Luijk](https://math.mit.edu/~poonen/papers/compute_ns.pdf#page=3), and invariance of degrees under algebraic equivalence. After scalar extension use the general proper-scheme version and restriction to the subgroup of classes from the ground field. The geometric surface can be nonreduced. A theorem only for smooth geometric fibers would leave a gap. |
| [RootNormality](Surfaces/Eff/FiniteWitness.lean#L33) | **Classical.** [Tanaka, Prop. 2.10(3)](https://arxiv.org/pdf/1903.10113#page=11) has the finite-type hypothesis used here. Frobenius on the base presents the extension by all $p$th roots. No finiteness of the Frobenius or bound on imperfection degree is assumed. |
| [CanonicalBaseChange](Surfaces/Eff/NormalInputs.lean#L59) | **Bridge.** [Stacks 48.28.8](https://stacks.math.columbia.edu/tag/0E4P) concerns base change of relative dualizing complexes. Also identify an arbitrary trace representative by uniqueness and pass to the degree $-2$ sheaf using flatness. The base-changed scheme need not be regular or reduced. **Removable** from 1.5 below seven. |
| [SmoothRationalCurve](Surfaces/Eff/PositiveAlbanese.lean#L31) | **Classical, removable from 1.5.** The [negative test](Surfaces/Eff/NegativeTest.lean) rules out effective pluricanonical multiples. [Liedtke, Thms. 4.4–4.5](https://arxiv.org/pdf/0912.4291#page=21) give the ruled alternatives. Use an exceptional curve, a ruling fiber, or a line on the plane. The smoothness here follows from regularity over an algebraically closed field. |
| [CurveAbel](Surfaces/Eff/HeightAlbanese.lean#L107) | **Bridge.** Use the degree-one Picard torsor of the smooth proper positive-genus curve and the diagonal divisor. Nonconstancy can be checked after extension to a pointed curve by [Milne, Jacobian Varieties, §2](https://www.jmilne.org/math/xnotes/JVs.pdf#page=7). A rational point over the original field is not given. |
| [Elimination](Surfaces/Eff/Height.lean#L51) | **Bridge, high priority.** [Stacks 54.4.3](https://stacks.math.columbia.edu/tag/0BFS) gives the blowups on a regular surface. The type quantifies over **all** source fields $l$ and every map from the chosen algebraically closed field's spectrum to $\operatorname{Spec}l$. It requires a [PointTower](Surfaces/Eff/RationalCurves.lean) after each such change. Supply flat base change of the contraction and the topological fiber calculation. Over an inseparable center the fiber can be a thickening. Only equality of ranges with a projective line is requested. |
| [RuledClassification](Surfaces/Eff/NormalInputs.lean#L75) | **Bridge.** [Liedtke §4.5](https://arxiv.org/pdf/0912.4291#page=21) plus [point blowup factorization](https://stacks.math.columbia.edu/tag/0C5Q) gives the required infinite family of square-zero rational fibers by avoiding the finitely many affected fibers. A positive-genus smooth base admits no nonconstant map from the projective line. |
| [SmoothClassification](Surfaces/Eff/NormalInputs.lean#L82) | **Close, classical.** The exact exponent 12 is assumed on smooth surfaces over an algebraically closed field. Numerical triviality rules out exceptional curves and negative Kodaira dimension by the ruled alternatives. A nonzero effective pluricanonical divisor has positive ample degree, so the Kodaira dimension is zero. [Enriques classification survey, Example 4.1](https://www.numdam.org/item/SB_1976-1977__19__237_0.pdf#page=14) supplies the exponent. This does not cover the singular geometric fiber in 1.1 A. |
| [RationalEuler](Surfaces/Eff/NormalInputs.lean#L88) | **Classical.** On smooth proper rational surfaces compute on the plane and use birational invariance of the structure-sheaf Euler characteristic under point blowups, with [Stacks 54.17](https://stacks.math.columbia.edu/tag/0C5Q) for factorization. |
| [CurveDuality](Surfaces/Eff/CurveTrace.lean#L32) | **Classical, removable for the power bound.** A normal integral proper curve is regular. [Top duality](https://stacks.math.columbia.edu/tag/0FVZ) must hold for all coherent modules, even with larger constants. In 1.5 it enters [genus_one_characteristic](Surfaces/Eff/CurveCorrection.lean#L76). |

## Other results and claims to keep separate

| Result | Additional assumptions and assessment |
| --- | --- |
| [Corollary 1.2](Surfaces/Eff/Main.lean#L62) | In positive characteristic use the same inputs after changing constants. In characteristic zero the wrapper requests canonical base change and smooth classification over the algebraic closures of finite extensions of the constant field. |
| [Theorem 1.3](OrderFive.lean#L40) | **Bridge.** One [ClassicalAdjunction](../SurfaceLib/Canonical/ClassicalAdjunction.lean) field packages normalized absolute determinant comparison, gluing and top duality over essentially finite type fields of characteristic five with a two-element differential basis. [Stacks 48.29.2](https://stacks.math.columbia.edu/tag/0E9Z) has factorization hypotheses. The [comparison notes](../SurfaceLib/Canonical/README.md) explain the additional steps. [y_example](../Eff/YExample.lean#L23) proves the geometry and determinant order independently. The comparison uses proved [rigidity](Surfaces/Eff/AffineRigidity.lean). No order-five hypothesis is supplied. |
| [Theorem 1.4](Surfaces/Eff/AlbaneseStructure.lean#L57) | Takes a given Albanese map, MainInputs, the five entries below and irregular classification. The group action and finite flat quotient are constructed. |
| [Corollary 1.6](Surfaces/Eff/Picard.lean#L84) | **Classical plus comparisons.** In the normal case add [NoetherFormula](Surfaces/Eff/NormalInputs.lean#L94), combining [Noether's formula and Betti numbers](https://arxiv.org/pdf/0912.4291#page=19) with trivial Albanese, and [AlbaneseChange](Surfaces/Eff/CaseA.lean#L75). [ACMV preprint, Thm. 2.2](https://arxiv.org/pdf/2210.05017#page=12) covers proper geometrically connected, geometrically reduced schemes. Translate its Albanese torsor to the unpointed universal property. The [lower bound 30](OrderFive/Optimal.lean) uses only the order-five adjunction, curve duality and [ProductDuality](Surfaces/Eff/ProductDuality.lean) over the two three-variable function fields. The product comparison uses [relative duality](https://stacks.math.columbia.edu/tag/0C10) and [base change](https://stacks.math.columbia.edu/tag/0E6R). The least-exponent result is in universe zero. |
| [Theorem 1.7](Surfaces/Eff/TwistedCover.lean) | No extra classical argument. [Datum](Surfaces/Eff/TwistDatum.lean#L34) exists by the power relation. The theorem transfers a supplied top dualizing line to its pullback. It does not assert existence of dualizing lines for every dimension. The [cover](Surfaces/Eff/CyclicCover.lean#L28) is specified through a finite map and a function-field power basis. A comparison with every alternative presentation of a twisted torsor is outside this statement. |

### Further inputs for 1.4

* [FirstBlowup](Surfaces/Eff/FirstBlowup.lean#L33) is classical by
  [Stacks 54.17.1](https://stacks.math.columbia.edu/tag/0C5Q).
  The exceptional line is over the residue field of the center.
* [GenusOneActions](Surfaces/Eff/JacobianAction.lean#L34) is a bridge from the
  Jacobian torsor theorem. It requires a simply transitive action on scheme
  points, even for a curve with no chosen origin. See [Milne §§2, 6](https://www.jmilne.org/math/xnotes/JVs.pdf#page=20).
* [JacobianDimension](Surfaces/Eff/ParaCurve.lean#L58) uses the classical
  pointed Albanese property and dimension of the Jacobian. Identify the
  pointed group using the supplied point and uniqueness.
* [WeierstrassModels](Surfaces/Eff/WeierstrassBase.lean#L42) requires a
  pointed atlas in the library's sense. The [Weierstrass equation theorem](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=67)
  gives the classical model. Checking the atlas is a bridge.
* [AbelianImageQuotients](Surfaces/Eff/AlbaneseSpan.lean#L33) follows from
  quotienting by the abelian image after choosing origins over the separably
  closed field, or [Poincaré reducibility](https://www.jmilne.org/math/xnotes/AVs.pdf#page=19).
  The last three inputs are only requested over separably closed fields.
* [IrregularClassification](Surfaces/Eff/IrregularResolution.lean#L45) is
  **close**. It already provides the abelian alternative or two fibrations
  on a smooth geometric surface. [Bombieri–Mumford II, Prop. 5](https://www.dam.brown.edu/people/mumford/alg_geom/papers/1976d--EnrClass-II-NC.pdf#page=9)
  treats **every** Albanese fiber in the two hyperelliptic cases.
  [Theorem 3 and its proof](https://www.dam.brown.edu/people/mumford/alg_geom/papers/1976d--EnrClass-II-NC.pdf#page=10)
  give a transverse second pencil. The generic point of a horizontal
  component in a closed member gives the point demanded by Lean.
  Identifying the Albanese in these results with the library's universal
  property and the full classification dichotomy remain external.

### Sharpness and excluded assumptions

The [canonical character theorem](Surfaces/Eff/CanonicalCharacter.lean)
takes [FiniteFrameDuality](Surfaces/Eff/SplitDuality.lean). Its action,
restriction and chart-change laws on arbitrary test schemes require a
functorial comparison. The [finite dualizing module](https://stacks.math.columbia.edu/tag/0BUK)
alone does not establish these laws. This is a **high-priority bridge**
for examples. It does not enter the proofs of 1.1 or 1.5.

[Optimal.lean](Surfaces/Eff/Optimal.lean#L41) takes actual `ExampleB`
witnesses. These are **mathematical goals**. Counting them as background
assumptions would hide precisely the sharpness claims. The
[model surfaces](Surfaces/Eff/ModelSurface.lean) are a partial construction.
The [order-five witness](OrderFive.lean) has a different status because
its only external input is the general adjunction comparison.

## What can be formalized next

| Priority | Existing formal starting point | Missing deduction |
| --- | --- | --- |
| 1 | [WeilRestriction.cartier](Surfaces/Eff/BlowdownStep.lean) already converts the Weil input to the Cartier comparison. | Separate the choice of a rational section and its coefficients from the open-restriction theorem for top duality. This would make the only external comparison a sheaf isomorphism on the common open. |
| 2 | [RationalFibers.descend](Surfaces/Eff/RationalCurves.lean) already handles maps from a tower. | Prove the fiber and contraction conditions after extension from the blowup of a regular closed point, including inseparable residue fields. Keep only resolution of the rational map external. |
| 3 | [Intersection pairing](Surfaces/Red/Intersection/Surface.lean) and its invariance under linear equivalence. | Prove that degree tests factor through the relevant subgroup of the geometric Néron–Severi group. Finite generation of the image would follow by elementary module theory. |
| 4 | TauCeti’s `AlgebraicGeometry/LineBundle/SerreDuality.lean` in the local dependency checkout. | It requires integrally closed constants in the function field and supplies comparisons on line bundles. Check whether the genus-one argument needs all of CurveDuality before developing the general coherent-module theorem. |

## Reproduction and next checks

In the audited build, 4,037 declarations in 422 Eff modules and 6,283
declarations in 79 example and comparison modules passed the two checks.
The counts include generated declarations and are a snapshot, not a count
of mathematical results.

From this directory run the [build and audit commands](README.md#building-and-checking).
The strict checks live in the same audit as the library. The separate
order-five audit is needed because that library uses the older sources.
The [Red assumption register](ASSUMPTIONS.md) pertains to another theorem.
In particular [caseC_large](Surfaces/Eff/CaseCLarge.lean) uses the local
[large_integral](Surfaces/Eff/LargeCharacteristic.lean) proof twice through
the surface and its twisted cover. Its type does not take the Red theorem
or its projective-line bundle package.

The local library search covered mathlib and TauCeti's algebraic geometry
files, including TauCeti's line-bundle and Weil-divisor Serre duality and
pointed Albanese modules. The curve duality results on line bundles alone
do not supply the trace on all finitely presented modules. The pointed
Albanese API requires an origin. I did not locate a direct implementation
of the all-fields surface resolution, Stein factorization or numerical
pairing finiteness interfaces. This is a search result, not a proof of absence.
