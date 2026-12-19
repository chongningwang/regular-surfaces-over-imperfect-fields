# Formalizing the main results of eff

See the [implementation and input ledger](EFF_STATUS.md) for checked results.
The first goal is a conditional Lean proof of the
[main theorem](../../papers/eff/main.tex#L133) and its
[uniform canonical bound](../../papers/eff/main.tex#L151). Start with case (A).
It tests the definitions, resolution and descent without the difficulties of
geometric non-normality. The twisted-cover construction can proceed independently
of the surface classification arguments.

Use `Surfaces.Eff` in this Lake project for its intersection theory, duality and
Frobenius constructions. This project and the [existing Eff library](../Eff/README.md)
share Lean 4.37.0-rc1 and the same mathlib revision. The order-five comparison
imports the example through the local Lake dependency `red61`. Module and
theorem names below are proposals unless linked to existing code.

## Public statements

Let $X/k$ be a regular projective integral surface with $H^0(X,\mathcal O_X)=k$
and $K_X\equiv0$. Write $p=\operatorname{char}k$. In (A)–(C) assume $p>0$.
Write $L$ for an arbitrary numerically trivial line bundle.

| Target | Conclusion |
| --- | --- |
| [A. Geometrically normal](../../papers/eff/main.tex#L1326) | $12K_X\sim0$. |
| [B. Geometrically non-normal, nontrivial Albanese](../../papers/eff/main.tex#L1368) | Either $p=2$ and $12K_X\sim0$, or $p=3$ and $6K_X\sim0$. |
| [C. Geometrically non-normal, trivial Albanese](../../papers/eff/main.tex#L1958) | Prove $pL\sim0$ for every $L$ and [strengthen to $L\sim0$](../../papers/eff/main.tex#L2443) for $p\ge7$. Specialize to $\omega_X$. |
| [Uniform bound](../../papers/eff/main.tex#L151) | Drop the exact-constants hypothesis and include characteristic zero. Prove $60K_X\sim0$ and, if $p\ne5$, $12K_X\sim0$. |
| [Albanese structure](../../papers/eff/main.tex#L170) | For $k$ separably closed and $p>0$, prove the Albanese map is a fibration. In Albanese dimension two it is an isomorphism. In dimension one exhibit the diagonal quotient by a finite subgroup scheme. |
| [Nef extension](../../papers/eff/main.tex#L184) | In (C) weaken $K_X\equiv0$ to $-K_X$ nef. Retain both bounds on $L$. |
| [Twisted cover](../../papers/eff/main.tex#L234) | For a regular projective variety with exact constants in characteristic $p>0$ and a line of exact order $p$, construct the regular cover over $k(t)$ and prove the canonical comparison. If $X_{\bar k}$ is integral and the line becomes trivial on its normalization, prove geometric non-reducedness of the cover. |
| [Order five](../../papers/eff/main.tex#L160) | Exhibit the surface over $\mathbb F_5(s_1,s_2)$ in case (C) with $\operatorname{ord}(K_X)=5$. |
| [Orders and optimality](../../papers/eff/main.tex#L198) | With exact constants and trivial Albanese in any characteristic, prove $\operatorname{ord}(L)\in\{1,2,p\}$ for $p=3,5$ and $\operatorname{ord}(L)\in\{1,2\}$ otherwise. Prove the least uniform exponent is $30$. Establish sharpness of the canonical bounds separately. |

## What may be assumed

Represent each missing classical theorem by an **explicit argument** to its
consumers. For example, a classification input may give the canonical exponent
on **smooth projective surfaces over algebraically closed fields** with
numerically trivial canonical class. Prove the reduction from geometric
normality to that setting in Lean. State canonical existence separately from
properties of a given representative.

| Kind of input | Treatment |
| --- | --- |
| Classical background | Where missing, allow resolution of surfaces, smooth surface classification, standard duality and base change, adjunction, Stein factorization, the projection formula, Noether's formula and standard Picard and abelian variety theorems. Preserve each theorem's field and regularity restrictions. |
| Specialized literature | Track [MMP and conic fibers](../../papers/eff/main.tex#L700), [positivity](../../papers/eff/main.tex#L666), [Albanese existence](../../papers/eff/main.tex#L735), [inseparable canonical comparison](../../papers/eff/main.tex#L901), [del Pezzo bounds](../../papers/eff/main.tex#L1213), abundance and extension of group actions separately. A proof using these as parameters is an intermediate reduction. Prove them or reduce them to classical inputs before claiming dependence on classical results alone. |
| Red, Theorem 1.2 | Isolate the exact branch needed in large characteristic. The existing proof has an open geometric input discussed in milestone 5. |
| Arguments of eff | Prove the rational-or-crepant dichotomy, normal-bundle bound, torsor and foliation arguments, twisted-cover theorem, canonical-character calculation and examples. Exclude their conclusions from the classical inputs. |

Follow the [existing documentation standard](../Eff/README.md#policy-for-classical-inputs).
Record the Lean type, exact reference, hypotheses, library search and consumers
of each input. Use no global axioms, `sorry` or `admit`. A lemma such as
`uniform_of_cases` counts as assembly until its cases are supplied.

## Milestones

**Build order.** After the common definitions, implement the part of milestone 1
needed for (A), then finish (A) before expanding the inseparable machinery.
Cases (B) and (C) share the normalized base change and can proceed independently.
For the first proof of the uniform bound, defer the diagonal quotient, the nef
extension and the sharpness examples. The following dependencies determine
which results can be checked independently.

| Proposed declaration | Direct mathematical dependencies |
| --- | --- |
| `caseA` | Resolution dichotomy, smooth classification, descent |
| `caseB` | Albanese image, boundary on the ruling, normal bundle, descent |
| `caseC_p_torsion` | Del Pezzo and ruled cases, height-one descent |
| `twistedCover` | Cyclic algebra, field extension, finite duality |
| `caseC_large` | Triviality on the geometric normalization from (C), `twistedCover` and Red for two surfaces. To drop the Albanese hypothesis, also use the characteristic restriction from (B). |
| `uniform_bound` | The three cases including `caseC_large`, change of constants and characteristic zero |

### 0. Statements, powers and descent

1. In `Statements.lean` reuse [RegularSurface, IsCanonical and TestDegrees](Surfaces/Red/Statements.lean).
   Use `LineBundleClass X`, write `K = LineBundleClass.mk ω` for the class of
   a canonical representative and express $nK_X\sim0$ by `K ^ n = 1`.
   Test numerical triviality on every integral closed curve via
   [testDegrees_iff_intersection](Surfaces/Red/Intersection/Curve.lean).
   Regularity is a stalk condition. Geometric normality tests field extensions.
2. In `Powers.lean` prove that positive torsion implies numerical triviality
   using TauCeti's `intersectionNumber_pow_of_isIntegral`. Use
   `orderOf_dvd_iff_pow_eq_one` and `orderOf_eq_prime` for exact orders.
   Prove the prime split into $2,3,5$ and $p\ge7$ and the divisibility
   calculations for $12,60,30$.
3. In `Descent.lean` use `LineBundleClass.pullback_injective` from TauCeti's
   `LineBundle.FieldExtension`. Prove injectivity for proper birational maps
   to normal targets. Distinguish the [norm and Frobenius arguments](../../papers/eff/main.tex#L539).
   The degree-$d$ norm kills a pullback kernel by $d$. A height-one factorization
   of Frobenius kills it by $p$ even when the degree is larger.
4. In `Albanese.lean` adapt the [unpointed universal property](../SurfaceLib/Abelian/Rigidity.lean)
   for para-abelian targets. TauCeti's pointed `AbelianVariety.IsAlbanese`
   requires a rational point. Prove the criterion for triviality, distinguish
   dimension of the image from dimension of the target, and prove the
   [dimension comparisons](../../papers/eff/main.tex#L746) with their field hypotheses.

**First checkpoint.** Typecheck the public propositions. Prove
`torsion_numTrivial`, `uniform_of_cases` over exact constants in positive
characteristic, and both descent lemmas. Test the arithmetic with individual
orders $4,3,2,5$. These tests should have no resolution or Red hypotheses.

### 1. Field changes and common geometry

* Separate regular projective surfaces from the exact-constants condition.
  For the uniform bound factor through the finite constant field
  $k_X=H^0(X,\mathcal O_X)$. Prove projectivity there, degree scaling and
  invariance of the canonical **class** by finite duality. A nonzero functional
  $k_X\to k$ identifies the dual with a one-dimensional $k_X$-space even
  for inseparable extensions. Avoid assuming a nonzero field trace.
* Justify the reductions to separably closed and $F$-finite fields in
  [B](../../papers/eff/main.tex#L1385) and [C](../../papers/eff/main.tex#L1964).
  Descend the relevant data to a finitely generated model. Check regularity,
  constants, geometric non-normality, Albanese dimension, numerical tests
  and canonical comparison individually. Keep $F$-finiteness out of the
  public theorem.
* Build the [normalized reduction, resolution and contractions](../../papers/eff/main.tex#L918)
  with actual morphisms. Reuse [normalization](Surfaces/Red/Frobenius/Normalization.lean),
  [canonical comparison](Surfaces/Red/Canonical/Normalized.lean),
  [intersection theory](Surfaces/Red/Intersection) and [contractions](Surfaces/Red/Models/Contractions).
  The existing [canonical_model](Surfaces/Red/Canonical/Model.lean#L27)
  assumes a nonreduced tensor product. Cover the geometrically reduced,
  non-normal case separately. For $\phi:X_1=(X_{k^{1/p}})_{\mathrm{red}}^\nu\to X$
  prove $K_{X_1}+(p-1)\mathfrak C\sim\phi^*K_X$ with $\mathfrak C>0$
  in both non-normal cases. Derive the required properties of its movable part. Track
  ground fields in degrees and clear Cartier multiples before intersections.

### 2. Case A and characteristic zero

Prove [rational or crepant](../../papers/eff/main.tex#L1297). In the noncrepant
case the effective discrepancy forces a Mori fiber space. Use the
[height argument](../../papers/eff/main.tex#L948) for rationality of the
exceptional curves. A positive-genus base would make them vertical and contradict
the canonical degree on a general fiber. Retain rationality of the exceptional
curves for the line-bundle order bound.

On a rational resolution the pullback of $K_X$ is trivial. On a crepant
resolution use smooth classification. Descend through the resolution and field
extension. In characteristic zero, after changing constants, use smoothness over
a perfect field and classification directly. The theorem `caseA` should depend
on neither (B), (C) nor Red's integrality theorem.

### 3. Case B and the Albanese morphism

1. Prove the [maximal Albanese dimension criterion](../../papers/eff/main.tex#L778).
   In (B) deduce a curve image. Factor through the ruling on the normalized
   change and prove $(p-1)\deg(\mathfrak C|_F)=2$. This forces $p=2,3$.
   Export the exclusion of $p\ge5$ independently of the quotient argument.
2. Prove [square zero and semi-ampleness](../../papers/eff/main.tex#L1440),
   [regularity and absence of vertical boundary](../../papers/eff/main.tex#L1553),
   then the [normal-bundle lemma](../../papers/eff/main.tex#L1576) using the
   exterior-power filtration. For $\mathfrak C=mC_1$ in the section case,
   the order of the normal bundle divides $m$ or $m+1$.
3. Descend the pulled-back canonical class to the ruling base. Check these
   exponents before combining [the two characteristics](../../papers/eff/main.tex#L1737).

   | Configuration | Exponent of $\phi^*K_X$ | Exponent on $X$ |
   | --- | ---: | ---: |
   | $p=3$, one section, $m=1$ | 2 | 6 |
   | $p=2$, distinct sections | 1 | 2 |
   | $p=2$, double section | 6 | 12 |
   | $p=2$, bisection, by the degree-two norm | 2 | 4 |

4. For the structure theorem use the [normal pencil](../../papers/eff/main.tex#L1342)
   or the [second fibration in B](../../papers/eff/main.tex#L1793). Prove the
   [action and product after pullback by multiplication by $n$](../../papers/eff/main.tex#L793).
   Use Stein factorization to prove surjectivity and $a_*\mathcal O_X=\mathcal O_E$
   for the projective Albanese map $a$. Exhibit the
   diagonal $E[n]$-torsor $E\times C\to X$ with $C$ the fiber over the
   origin, including nonreduced group schemes. Keep this step independent
   of the canonical exponent proof.

### 4. Case C and the nef extension

* Prove [foliation evaluation and lifting](../../papers/eff/main.tex#L1030),
  the [local torsor calculations](../../papers/eff/main.tex#L1153), the
  [del Pezzo refinements](../../papers/eff/main.tex#L1225), and the
  [canonical and conic torsor lemmas](../../papers/eff/main.tex#L1821).
* In [the numerically trivial case](../../papers/eff/main.tex#L1958) descend
  $L$ through the contractions. For a del Pezzo endpoint rule out a
  nontrivial descended class for $p\ge5$ by the general bound. For $p=3$
  use the movable part to produce a nonreduced anticanonical representative
  up to numerical equivalence, contradicting the refinement. For $p=2$
  construct the torsor that trivializes the descended class on its normalization.
  For a ruling and a nontrivial descended class on the base, prove the boundary
  decomposition by excluding the fixed bisection, deduce nefness of $-K_Z$,
  and handle the nonsmooth conic with positive $K_Z^2+4(p_a(B)-1)$ by a torsor.
  In the equality case $p_a(B)=1$, $K_Z^2=0$, prove the contractions disappear
  and fiberwise independence of sections forces smoothness of $B$, contradicting
  geometric genus zero.
* For $p=2$ prove $K(T)^2\subseteq K(X)$ for the extra canonical torsor.
  Descend along the resulting single height-one cover to get exponent **2**.
  For $p\ge3$ export the stronger conclusion $\phi^*L=1$ on the first
  normalized change and transport it to the geometric normalization.
  The statement $L^p=1$ alone is insufficient for milestone 5.
* For [$-K_X$ nef and $K_X\not\equiv0$](../../papers/eff/main.tex#L2243)
  run the MMP directly on $X$. Prove the stronger bound $L=1$ for $p\ge5$
  and $L^p=1$ for $p=2,3$.

**Checkpoint.** Assemble the main theorem and uniform corollary in
characteristics $2,3,5$ without any large-characteristic integrality assumption.

### 5. The twisted cover and the use of Red

Prove the [twisted-cover theorem](../../papers/eff/main.tex#L2336) for regular
projective varieties in arbitrary dimension using dimension-indexed duality.
Start with the affine algebra $z^p=tu^{-1}$ and eliminate $t=uz^p$ before
localization. Glue the graded algebra. Prove finite flatness, regularity,
projectivity, exact constants and integrality. Use the perfect degree-zero
multiplication pairing and finite duality for the canonical comparison.
Trivialize the pulled-back line by the unit $z$. Under the extra normalization
hypothesis exhibit a nonzero nilpotent in $F[w]/((w-a)^p)$ at the geometric
generic point. This construction needs no Red theorem.

For [large characteristic](../../papers/eff/main.tex#L2443) isolate the
$K\equiv0$ branch of Red, Theorem 1.2, uniformly over fields and surfaces.
Apply it first to $X/k$. Case B excludes positive Albanese dimension.
Case C yields both $L^p=1$ and triviality on the geometric normalization.
If $L\ne1$, its order is exactly $p$. Apply Red again to the twisted cover
over $k(t)$ after checking its dimension, constants and numerical canonical
class. Geometric integrality contradicts geometric non-reducedness.

**Dependency to resolve.** [RedValidation](RedValidation.lean#L85) proves
that, given numerical finiteness, `ResolutionHypothesis` is equivalent to
the very branch needed here. The [existing conditional proof](Surfaces/Red/Main.lean)
therefore gives an intermediate result. To remove this dependency, construct
the [resolution and terminal data](Surfaces/Red/Reduction.lean#L114) independently
from the geometry of the normalized base change, or adapt the Red proof to
the full Frobenius change after field reduction. Check the [finite-witness
issue](VALIDATION.md#resolution-is-the-main-concern). The other Red branch
is unnecessary. A small Frobenius degree bound on $k$ does not by itself
provide the same bound on $k(t)$.

### 6. Uniform results and sharpness

* Assemble (A), (B), (C), characteristic zero and the change of constants.
  Only the small-characteristic case $p=5$ introduces the factor five.
* For [numerically trivial line bundles](../../papers/eff/main.tex#L2917)
  in the normal case with trivial Albanese, prove positivity of $\chi$ on
  the resolution and transfer it to $X$. Use Riemann–Roch and duality to show
  every such class is $1$ or $K$, so the subgroup has at most two elements.
  Combine with (C) to prove the restrictions on orders before taking the
  common exponent.
* Port the [order-five example](../Eff/YExample.lean), retaining its two
  explicit inputs. Compare `TopDuality` with `IsCanonical`, the Proj
  presentation with properness plus ampleness, tensor powers with class
  powers, and the two Albanese definitions. Deduce numerical triviality
  from torsion. Verify the [introductory existence theorem](../../papers/eff/main.tex#L160).
* Prove [character descent and the diagonal examples](../../papers/eff/main.tex#L2486)
  using scheme-valued points. Orders $4,3$ in characteristic two and $2,3$
  in characteristic three force $12$ and $6$, respectively. Together with
  order five they force $60$. The [cuspidal products](../../papers/eff/main.tex#L2877)
  give orders $2,3$ with trivial Albanese. Together with order five they
  force $30$. For each optimal exponent prove that it divides every valid
  uniform exponent, without asserting one surface realizes that exponent.

## Verification at each milestone

From `lean/Surfaces`, build the new modules and add a separate `EffAudit.lean`
modeled on [RedAudit.lean](RedAudit.lean). Check source coverage, apply each
public theorem to its advertised hypotheses, and print the declaration types
as well as their axioms. Allow only `propext`, `Classical.choice` and
`Quot.sound`. List mathematical parameters separately since `#print axioms`
does not detect them. Run `lake build`, the new audit with warnings as errors,
and both [Red checks](README.md#building-and-checking). Keep a result marked
as a reduction whenever a specialized input, a missing comparison or the
Red dependency remains.
