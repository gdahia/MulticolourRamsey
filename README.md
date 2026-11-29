# Upper bounds for multicolour Ramsey numbers

Lean 4 formalization of the main results of Paul Balister, Béla Bollobás, Marcelo Campos, Simon
Griffiths, Eoin Hurley, Robert Morris, Julian Sahasrabudhe and Marius Tiba,
[*Upper bounds for multicolour Ramsey numbers*](https://doi.org/10.1090/jams/1069), J. Amer.
Math. Soc. 39 (2026), 765–780: for each $r \ge 2$ there is $\delta > 0$ such that the $r$-color
Ramsey number satisfies $R_r(k) \le e^{-\delta k} r^{rk}$ for all sufficiently large $k$
(Theorem 1.1), with the explicit $\delta$ of Theorem 5.1. For $r = 2$ this is the theorem of
Campos, Griffiths, Morris and Sahasrabudhe,
[*An exponential improvement for diagonal Ramsey*](https://arxiv.org/abs/2303.09521), with a
different proof. The definition of the Ramsey numbers follows Bhavik Mehta's
[ExponentialRamsey](https://github.com/b-mehta/ExponentialRamsey).

The theorems of the paper are numbered as in version 2 of the arXiv preprint,
[arXiv:2410.17197v2](https://arxiv.org/abs/2410.17197v2).

## Results

**Theorem 1** (`SimpleGraph.ramseyNumber_le_exp_mul_pow`, Theorem 5.1 of the paper, the explicit
form of Theorem 1.1). Let $r \ge 2$ and $k \ge 2^{200} r^{20}$. Then

$$R_r(k) \le e^{-\delta k} r^{rk},$$

where $\delta = 2^{-160} r^{-12}$ is `MulticolourRamsey.δ r` and $R_r(k)$ is the least $N$ such
that every labeling of the edges of the complete graph on $N$ vertices with $r$ colors has a
clique of $k$ vertices whose edges all have the same color. In Lean, $R_r(k)$ is
`ramseyNumber fun _ : K ↦ k`, with the colors taken from any finite type `K` with $r$ elements.

**Theorem 2** (`SimpleGraph.exists_eventually_diagonalRamsey_le_exp_mul_pow`, the case $r = 2$
of Theorem 1.1 of the paper). There is $\delta > 0$ such that, for all sufficiently large $k$,

$$R(k, k) \le e^{-\delta k} 4^k,$$

where the diagonal Ramsey number $R(k, k) = R_2(k)$ is `SimpleGraph.diagonalRamsey k`.

[Challenge.lean](MulticolourRamseyPalomar/Challenge.lean) states these two theorems in terms of
Mathlib, under the library names with a prime and with `sorry` placeholders.
[Solution.lean](MulticolourRamseyPalomar/Solution.lean) proves each of them by the library
theorem. The library and the solution contain no `sorry`, and the theorems depend on no axioms
other than `propext`, `Classical.choice` and `Quot.sound`.

## Files

| Files in `MulticolourRamsey/` | Contents |
| --- | --- |
| `ColNeighbors.lean` | The neighborhoods of one color |
| `ColourDensity.lean` | The minimum densities $p_i(X, Y)$ |
| `RamseyNumber.lean` | Ramsey numbers, Ramsey's theorem, the recursion of Erdős and Szekeres |
| `MonoBook.lean` | Monochromatic books |
| `GeometricLemma/` | The constants $\beta$ and $C$, Gram kernels, the function $f$ and its tail estimate |
| `GeometricLemma.lean` | The geometric lemma |
| `KeyLemma.lean` | The key lemma |
| `BookAlgorithm/` | The multicolor book algorithm and the bounds for its states |
| `BookTheorem.lean` | The book theorem |
| `ErdosSzekeres.lean` | The Erdős–Szekeres steps |
| `RamseyBounds.lean` | The bounds of Erdős and Szekeres for Ramsey numbers |
| `UpperBound/Numerics.lean` | The constants $\varepsilon$, $\delta$ and $t$ of Section 5 and the numerical estimates |
| `UpperBound.lean` | Theorems 1 and 2, and Theorem 1.1 of the paper |

[formalization.yaml](formalization.yaml) records the sources, the differences from them, the scope,
and the use of AI coding agents.

## Verification

`Challenge.lean` imports only the Mathlib modules `Mathlib.Analysis.Complex.Exponential`,
`Mathlib.Analysis.SpecialFunctions.Pow.Real`, `Mathlib.Combinatorics.SimpleGraph.Clique`,
`Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling` and `Mathlib.Tactic.TypeStar`. It
defines `ramseyNumber`, `diagonalRamsey` and `δ` as in the library and states Theorems 1 and 2
as `SimpleGraph.ramseyNumber_le_exp_mul_pow'` and
`SimpleGraph.exists_eventually_diagonalRamsey_le_exp_mul_pow'` with `sorry`. `comparator.json`
names these theorems, `MulticolourRamseyPalomar.Challenge` and
`MulticolourRamseyPalomar.Solution` as the modules to compare, no definitions, and `propext`,
`Classical.choice` and `Quot.sound` as the permitted axioms. The two modules sit in
`MulticolourRamseyPalomar/` rather than at the root, so that they do not clash with the
`Challenge` and `Solution` modules of other Palomar submissions.

## Build

The Lean and Mathlib versions are pinned in `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json`.

```sh
lake exe cache get
lake build
```

The default build includes the library and the solution. `lake build Challenge` builds the
statements, with the expected `sorry` warnings.

CI also runs `scripts/check-lean-sources.py`, `scripts/validate-formalization.rb` and
`scripts/verify-comparator.sh`. The last one needs Linux with `bwrap`.
