# Regular surfaces over imperfect fields

This repository brings together papers and Lean code from the study of regular
projective surfaces over imperfect fields, with a focus on surfaces whose canonical
divisor is numerically trivial.

## Main results

Let $X$ be a regular projective surface over an arbitrary field $k$, with

$$
K_X \equiv 0, \qquad H^0(X,\mathcal O_X)=k.
$$

Write $p=\mathrm{char}(k)$. The following results hold:

| Characteristic | Conclusion | Paper |
| --- | --- | --- |
| $p\geq 7$ | $X$ is geometrically integral over $k$. | [red](papers/red/main.tex) |
| $p\geq 13$ | $X$ is geometrically normal over $k$. | [geonormal](papers/geonormal/intro.tex) |
| $p\geq 23$ | $X$ is smooth over $k$. | [geonormal](papers/geonormal/intro.tex) |

In every characteristic, the canonical divisor satisfies

$$
60K_X\sim 0.
$$

Thus its order in $\mathrm{Pic}(X)$ divides $60$; see the
[uniform bound in eff](papers/eff/main.tex#L151).

### Examples

Each example below satisfies the same hypotheses on $X$, over a suitable
imperfect field $k$ of the indicated characteristic.

| Example | Characteristic | Property | Construction | Lean |
| --- | --- | --- | --- | --- |
| 1 | $p=5$ | $X$ is geometrically non-reduced. | [red](papers/red/main.tex#L1089) | [Yes](lean/Red61/README.md#completing-theorem-61), assuming one classical theorem |
| 2 | $p=5$ | $\mathrm{ord}(K_X)=5$. | [eff](papers/eff/main.tex#L2743) | [Yes](lean/Surfaces/OrderFive.lean), assuming normalized adjunction |
| 3 | $p=11$ | $X$ is geometrically non-normal. | [geonormal](papers/geonormal/counterexample.tex) | [Yes](lean/Geonormal/README.md#proposition-propp11-at-p--11), assuming one classical theorem |
| 4 | $p=19$ | $X$ is not smooth over $k$. | [geonormal](papers/geonormal/sharpness.tex) | [Yes](lean/Geonormal/README.md), assuming one classical theorem |

Here $\mathrm{ord}(K_X)$ is the order of $\mathcal O_X(K_X)$ in
$\mathrm{Pic}(X)$. Examples 1, 3, and 4 show that the respective characteristic
bounds above are optimal. Example 2 shows that the factor $5$ is necessary in the
uniform canonical bound.

### Papers

| Directory | Paper | Authors | Read | Supporting material |
| --- | --- | --- | --- | --- |
| [red](papers/red/main.tex) | Geometric singularities of regular surfaces with nef anti-canonical divisors over imperfect fields | Chongning Wang and Lei Zhang | [arXiv:2604.05293](https://arxiv.org/abs/2604.05293), [PDF](papers/red/main.pdf) | [Lean construction associated with Theorem 6.1](lean/Red61/README.md) |
| [eff](papers/eff/main.tex) | Effective nonvanishing for K-trivial regular surfaces over imperfect fields | Jingshan Chen, Chongning Wang, and Lei Zhang | [arXiv:2610.09542](https://arxiv.org/abs/2610.09542), [PDF](papers/eff/main.pdf) | Manuscript and bibliography |
| [geonormal](papers/geonormal/main.tex) | Geometric singularities of K-trivial regular surfaces | Chongning Wang | [PDF](papers/geonormal/main.pdf) | [Verification appendix](papers/geonormal/verification-scripts.tex), [smoothness computations](papers/geonormal/smooth/README.md), and [characteristic 11 computations](papers/geonormal/p11/README.md) |

The first two papers, **red** and **eff**, are already available on arXiv.
The **geonormal** manuscript is a work in progress: the author is still checking and
revising its AI-assisted proofs. Comments and corrections are welcome.
The Lean formalization covers the construction documented below; it does not
provide formal verification of all three papers.

## Lean proof

The [Surfaces project](lean/Surfaces/README.md) proves the regular case of
[Red, Theorem 1.2](papers/red/main.tex#L99) under
[four explicit assumptions](lean/Surfaces/ASSUMPTIONS.md#consolidated-inputs).
The [proof guide](lean/Surfaces/PROOF.md) identifies where each one enters.
For $[k:k^p]\le p$ the result is unconditional.

The established Lean development treats **Example 1**, the geometrically
non-reduced surface in characteristic $5$, associated with Theorem 6.1 of the
[red paper](papers/red/main.tex). Its base field is $k=\mathbb F_5(s_1,s_2)$.
The main formal statement is
`Red61.Contraction.exists_theorem61_omega_rationalBase` in
[Red61/Theorem61.lean](lean/Red61/Theorem61.lean). `Eff.s_example` and
`Eff.theorem_6_1` [complete it](lean/Red61/README.md#completing-theorem-61): projectivity takes
no classical input, and the canonical sheaf uses one explicit general classical theorem.

The [effective nonvanishing library](lean/Surfaces/EFF_STATUS.md) covers
the three cases of the main theorem, the uniform canonical bound, Albanese
structure, and the nef and Picard bounds, conditional on the listed geometric
inputs. It also proves the twisted-cover construction in all dimensions.
[Products of cuspidal cubics](lean/Surfaces/Surfaces/Eff/CuspExample.lean)
and the order-five example show that the [uniform Picard exponent of
30 is optimal](lean/Surfaces/OrderFive/Optimal.lean).

The [original Eff formalization](lean/Eff/README.md) treats the characteristic-five
example in the second paper. Without classical input, `Eff.y_example` proves that
the surface is regular, projective and geometrically non-normal over
$\mathbb F_5(s_1,s_2)$, with the prescribed global constants, and that its differential
line has exact order five. `Eff.case_C_p5` transfers the order to the canonical sheaf
and identifies the Albanese morphism, using two explicit general classical theorems.
The [TauCeti comparison](lean/Surfaces/OrderFive.lean) proves rational rigidity and
gives the order-five result with only normalized adjunction as a parameter.

The [Geonormal formalization](lean/Geonormal/README.md) treats **Example 4** at $p=19$.
Without classical input, `Geonormal.p19_example` proves that the surface is regular,
projective and not smooth over $\mathbb F_{19}(c)$, with the prescribed global constants,
and that its differential line is trivial. `Geonormal.p19_canonical` transfers this to the
canonical sheaf, using one explicit general classical theorem.
It also treats **Example 3**, Proposition `prop:p11` at $p=11$. Without classical input,
`Geonormal.P11.p11_example` proves that the surface is regular, projective and geometrically
non-normal over $\mathbb F_{11}(c)$, with the prescribed global constants, and that its
differential line is trivial. `Geonormal.P11.p11_canonical` transfers this to the canonical
sheaf, using the same classical theorem.
[lean/README.md](lean/README.md) lists all Lean statements and explains how to build and
verify them.


## Licensing

- The manuscripts in `papers/`, including their LaTeX sources, bibliographies and
  compiled PDFs, are licensed under the Creative Commons Attribution 4.0
  International License (CC BY 4.0); see [papers/LICENSE](papers/LICENSE).
- The Lean code, Python and Singular verification scripts, recorded computation
  outputs, repository documentation and configuration files are licensed under
  the Apache License 2.0; see [LICENSE](LICENSE). The supporting computation
  directories [smooth](papers/geonormal/smooth/LICENSE) and
  [p11](papers/geonormal/p11/LICENSE) include their own copies of this license,
  as does the standalone verification archive.

Third-party code retains its existing license and notices; see
[lean/third_party/NOTICES.txt](lean/third_party/NOTICES.txt).

