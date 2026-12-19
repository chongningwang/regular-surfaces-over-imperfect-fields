# Regular surfaces over imperfect fields

When does a regular projective surface with numerically trivial canonical
class remain integral or normal after base change? How large can the order of
that class be? This repository collects [three papers](#papers) on these
questions and records [which results have been formalized in Lean](#main-results).

## Main results

Let $X$ be a regular projective surface over a field $k$ of characteristic
$p$. Unless stated otherwise, assume $H^0(X,\mathcal O_X)=k$ and
$K_X\equiv 0$. Write $A=\mathrm{Alb}_{X/k}$. A **conditional** proof uses
additional geometric hypotheses. The assumption audits for
[Red](lean/Surfaces/ASSUMPTIONS.md#consolidated-inputs) and
[Eff](lean/Surfaces/EFF_ASSUMPTIONS.md#sufficient-inputs-by-branch)
list the hypotheses that remain to be formalized.

| Result | Hypotheses | Conclusion | Lean proof status |
| --- | --- | --- | --- |
| [Red 1.2](papers/red/main.tex#L99) | $p\ge 7$ | $X$ is geometrically integral. [Counterexample at $p=5$](papers/red/main.tex#L1089). | [Conditional](lean/Surfaces/Surfaces/Red/Main.lean#L169) |
| [Geonormal 1.1](papers/geonormal/intro.tex#L10) | $p\ge 13$ | $X$ is geometrically normal. [Counterexample at $p=11$](papers/geonormal/counterexample.tex). | Only the [example](lean/Geonormal/README.md#proposition-propp11-at-p--11) is formalized. |
| [Geonormal 1.3](papers/geonormal/intro.tex#L30) | $p\ge 23$ | $X$ is smooth over $k$. [Counterexample at $p=19$](papers/geonormal/sharpness.tex). | Only the [example](lean/Geonormal/README.md) is formalized. |
| [Eff 1.1(A)](papers/eff/main.tex#L133) | $p>0$, geometrically normal | $12K_X\sim 0$. | [Conditional](lean/Surfaces/Surfaces/Eff/CaseA.lean#L40) |
| [Eff 1.1(B)](papers/eff/main.tex#L133) | $p>0$, geometrically non-normal, $\dim A>0$ | Either $p=2$ and $12K_X\sim 0$, or $p=3$ and $6K_X\sim 0$. | [Conditional](lean/Surfaces/Surfaces/Eff/CaseB.lean#L105) |
| [Eff 1.1(C)](papers/eff/main.tex#L133) | $p>0$, geometrically non-normal, $\dim A=0$ | $K_X\sim 0$ for $p\ge 7$ and $pK_X\sim 0$ for $p=2,3,5$. | [Conditional](lean/Surfaces/Surfaces/Eff/CaseC.lean#L41) |
| [Eff 1.2](papers/eff/main.tex#L151) | Any characteristic, even without $H^0(X,\mathcal O_X)=k$ | $60K_X\sim 0$ in general and $12K_X\sim 0$ if $p\ne 5$. | [Conditional](lean/Surfaces/Surfaces/Eff/Main.lean#L62) |
| [Eff 1.3](papers/eff/main.tex#L160) | $k=\mathbb F_5(s_1,s_2)$ | A [geometrically non-normal example](papers/eff/main.tex#L2691) has $\mathrm{ord}(K_X)=5$. | [Conditional](lean/Surfaces/OrderFive.lean#L40) on normalized adjunction alone. |
| [Eff 1.4](papers/eff/main.tex#L170) | $p>0$, $k$ separably closed | $X\to A$ is a fibration. It is an isomorphism if $\dim A=2$. If $\dim A=1$, $X$ is a diagonal quotient of $A$ times a fiber. | [Conditional](lean/Surfaces/Surfaces/Eff/AlbaneseStructure.lean#L57) for a given Albanese map. |
| [Eff 1.5](papers/eff/main.tex#L184) | $p>0$, geometrically non-normal, $\dim A=0$. Replace $K_X\equiv 0$ by $-K_X$ nef. | Every numerically trivial line bundle $L$ satisfies $L\sim 0$ for $p\ge 7$ and $pL\sim 0$ for $p=2,3,5$. | [Conditional](lean/Surfaces/Surfaces/Eff/StrictInputs.lean#L82) |
| [Eff 1.6](papers/eff/main.tex#L198) | Any characteristic, $\dim A=0$ | Every numerically trivial line bundle $L$ satisfies $30L\sim 0$. The uniform exponent $30$ is optimal. | Conditional for both the [bound](lean/Surfaces/Surfaces/Eff/Picard.lean#L84) and [optimality](lean/Surfaces/OrderFive/Optimal.lean#L43). |
| [Eff 1.7](papers/eff/main.tex#L234) | $p>0$, geometrically integral, any dimension, no restriction on $K_X$. A line bundle of order $p$ becomes trivial on the normalization of $X_{\bar k}$. | The twisted $\mu_p$-cover over $k(t)$ is regular, projective and geometrically non-reduced. | [Unconditional](lean/Surfaces/Surfaces/Eff/TwistedCover.lean#L102) |

## Papers

| Paper | Authors | Files |
| --- | --- | --- |
| **Red** · Geometric singularities of regular surfaces with nef anti-canonical divisors over imperfect fields | Chongning Wang and Lei Zhang | [PDF](papers/red/main.pdf) · [LaTeX](papers/red/main.tex) · [arXiv:2604.05293](https://arxiv.org/abs/2604.05293) |
| **Eff** · Effective nonvanishing for K-trivial regular surfaces over imperfect fields | Jingshan Chen, Chongning Wang, and Lei Zhang | [PDF](papers/eff/main.pdf) · [LaTeX](papers/eff/main.tex) · [arXiv:2610.09542](https://arxiv.org/abs/2610.09542) |
| **Geonormal** · Geometric singularities of K-trivial regular surfaces | Chongning Wang | [Draft PDF](papers/geonormal/main.pdf) · [LaTeX](papers/geonormal/main.tex) |

**Geonormal is a work in progress.** The author is checking and revising
its AI-assisted proofs. The [verification appendix](papers/geonormal/verification-scripts.tex)
explains the computations for [smoothness](papers/geonormal/smooth/README.md)
and [characteristic 11](papers/geonormal/p11/README.md). Comments and corrections
are welcome.

## Examples

Lean checks the four surface constructions and computes the relevant line
bundles from differentials. Identifying these bundles with the canonical
sheaf uses an explicit adjunction hypothesis. For Geonormal, the Lean proofs
cover the two examples only. The general normality and smoothness bounds
remain outside the formalization.

| Construction | Base field | Lean statement for the canonical sheaf |
| --- | --- | --- |
| [Red, Theorem 6.1](lean/Red61/README.md#completing-theorem-61) | $\mathbb F_5(s_1,s_2)$ | `Eff.theorem_6_1` gives $K_X\sim 0$. |
| [Eff, Theorem 1.3](lean/Eff/README.md) | $\mathbb F_5(s_1,s_2)$ | [`order_five`](lean/Surfaces/OrderFive.lean#L40) gives $\mathrm{ord}(K_X)=5$. |
| [Geonormal, characteristic 11](lean/Geonormal/README.md#proposition-propp11-at-p--11) | $\mathbb F_{11}(c)$ | `Geonormal.P11.p11_canonical` gives $K_X\sim 0$. |
| [Geonormal, characteristic 19](lean/Geonormal/README.md) | $\mathbb F_{19}(c)$ | `Geonormal.p19_canonical` gives $K_X\sim 0$. |

## Build and verify

Both Lake projects pin **Lean 4.37.0-rc1** and the same mathlib revision.
The [examples](lean/README.md#building-and-verifying) use mathlib.
[Surfaces](lean/Surfaces/README.md#building-and-checking) adds TauCeti and
imports the examples through a local Lake dependency. The axiom audits
allow only `propext`, `Classical.choice` and `Quot.sound`. They do not
verify the explicit geometric hypotheses.

Run each block from the repository root. The first builds and audits the
examples.

```bash
cd lean
lake exe cache get  # Optional mathlib cache
lake build
python3 verify.py
python3 verify_eff.py
python3 verify_geonormal.py
```

The second checks the main results, the order-five comparison and Picard
optimality. See the [cache instructions](lean/Surfaces/README.md#building-and-checking)
to speed up a first build.

```bash
cd lean/Surfaces
lake build
lake build OrderFive OrderFive.Optimal
lake env lean -DautoImplicit=false -DwarningAsError=true RedAudit.lean
lake env lean -DautoImplicit=false -DwarningAsError=true RedValidation.lean
lake env lean -DautoImplicit=false -DwarningAsError=true EffAudit.lean
lake env lean -DautoImplicit=false -DwarningAsError=true OrderFiveAudit.lean
```

## Licensing

- The manuscripts in `papers/`, including LaTeX sources, bibliographies and
  PDFs, are licensed under [CC BY 4.0](papers/LICENSE).
- The Lean code, Python and Singular verification scripts, recorded computation
  outputs, repository documentation and configuration files are licensed under
  the [Apache License 2.0](LICENSE). The [smooth](papers/geonormal/smooth/LICENSE)
  and [p11](papers/geonormal/p11/LICENSE) directories and the standalone
  verification archive include copies of this license.

Third-party code retains its existing [licenses and notices](lean/third_party/NOTICES.txt).
