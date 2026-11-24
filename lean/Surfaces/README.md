# Surfaces

A Lean project, built on [TauCeti](https://github.com/TauCetiProject/TauCeti), for the
general surface theory used by the papers in [`papers/`](../../papers). It is separate from
the project in [`lean/`](..) because TauCeti needs a newer Lean than `Red61`, `Eff`,
`SurfaceLib` and `Geonormal` use; neither project imports the other.

The first target is Riemann–Roch for line bundles on a projective scheme $X$ of dimension at
most two over an arbitrary field $k$:

$$2\chi(L) = 2\chi(\mathcal O_X) + L\cdot L - L\cdot\omega,$$

assuming $\chi(L) = \chi(\omega\otimes L^{-1})$ for every line bundle $L$. The pairing is
TauCeti's `Chow.intersectionNumber`.

## Status

| Milestone | Content | Status |
| --- | --- | --- |
| M0 | Project set up on TauCeti `main` | done |
| M1 | All statements, with `sorry`, approved and frozen | — |
| M2 | $H^i = 0$ for $i > \dim X$ (any dimension) | — |
| M3 | $\chi(M) - \chi(M(-D)) = \chi(M\vert_D)$ (any dimension) | — |
| M4 | $L \cong \mathcal O(A)\otimes\mathcal O(B)^{-1}$, $A, B$ avoiding given points (any dimension) | — |
| M5 | Bilinearity of the intersection pairing (surfaces) | — |
| M6 | Riemann–Roch | — |

## Building

TauCeti is tracked at its `main` branch; `lake-manifest.json` records the exact commit each
build used. From this directory:

```bash
lake update TauCeti                         # move to TauCeti main (start of each session)
cp .lake/packages/TauCeti/lean-toolchain .  # follow TauCeti's Lean version
lake exe cache get                          # Mathlib's prebuilt files
export LAKE_CONFIG=$PWD/lake-cache.toml     # TauCeti's public build cache
lake cache get --package=TauCeti --repo=TauCetiProject/TauCeti --mappings-only
lake build                                  # fetches the TauCeti files it needs
```

Without `LAKE_CONFIG`, `lake build` compiles the TauCeti files it needs from source instead of
fetching them, and so it does when the cache has nothing for the current TauCeti commit.
