# Upper bounds for multicolour Ramsey numbers

Lean 4 proof of the results of Paul Balister, Béla Bollobás, Marcelo Campos, Simon Griffiths,
Eoin Hurley, Robert Morris, Julian Sahasrabudhe and Marius Tiba,
[*Upper bounds for multicolour Ramsey numbers*](https://arxiv.org/abs/2410.17197): for each
$r \ge 2$ there is $\delta > 0$ such that the $r$-colour Ramsey number satisfies
$R_r(k) \le e^{-\delta k} r^{rk}$ for all sufficiently large $k$. For $r = 2$ this is the
theorem of Campos, Griffiths, Morris and Sahasrabudhe,
[*An exponential improvement for diagonal Ramsey*](https://arxiv.org/abs/2303.09521), with a
different proof. The definitions of the Ramsey numbers follow Bhavik Mehta's
[ExponentialRamsey](https://github.com/b-mehta/ExponentialRamsey).

## Results

The statements are numbered as in version 2 of the arXiv preprint, where theorems and lemmas
share one counter in each section.

A labelling of the edges of the complete graph on `V` with colours in a finite type `K` with $r$
elements is a `SimpleGraph.TopEdgeLabeling V K` of Mathlib, and a clique of colour $c$ is a clique
of the graph `χ.labelGraph c` of the edges of colour $c$. For `n : K → ℕ`, the Ramsey number
`SimpleGraph.ramseyNumber n` is the least $N$ such that every labelling of the complete graph on $N$
vertices has, for some colour $c$, a clique of colour $c$ with $n(c)$ vertices. So $R_r(k)$ is
`ramseyNumber fun _ : Fin r ↦ k`, and `SimpleGraph.diagonalRamsey k` is `ramseyNumber ![k, k]`. The
neighbourhood $N_i(x)$ of colour $i$ of a vertex $x$ is `SimpleGraph.colNeighbors χ i x`, and
$p_i(X, Y) = \min \lbrace \left\lvert N_i(x) \cap Y\right\rvert / \left\lvert Y\right\rvert : x \in X \rbrace$
is `χ.minColDensity i X Y`, with $p_i(\emptyset, Y) = 1$. The constants $\beta = 3^{-4r}$ and
$C = 4 r^{3/2}$ are `MulticolourRamsey.beta r` and `MulticolourRamsey.C r`.

**Theorem 1.1** (`SimpleGraph.exists_eventually_ramseyNumber_le_exp_mul_pow`). For each
$r \ge 2$ there is $\delta > 0$ such that, for all sufficiently large $k$,

$$R_r(k) \le e^{-\delta k} r^{rk}.$$

**Theorem 5.1** (`SimpleGraph.ramseyNumber_le_exp_mul_pow`). Let $r \ge 2$ and
$\delta = 2^{-160} r^{-12}$, which is `MulticolourRamsey.UpperBound.delta r`. For every
$k \ge 2^{200} r^{20}$,

$$R_r(k) \le e^{-\delta k} r^{rk}.$$

**Theorem 1.1 for two colours**
(`SimpleGraph.exists_eventually_diagonalRamsey_le_exp_mul_pow`). There is $\delta > 0$ such
that $R(k, k) \le e^{-\delta k} 4^k$ for all sufficiently large $k$.

**Theorem 2.1, the book theorem** (`MulticolourRamsey.exists_isMonoBook_card_eq`). Let $\chi$ be a
labelling with $r \ge 1$ colours, let $X$ be a set of vertices and let $Y_i$ be a nonempty set of
vertices for each colour $i$. Let $p > 0$, $\mu \ge 2^{10} r^3$ and $t \ge \mu^5 / p^2$. Suppose
that every $x \in X$ has at least $p \left\lvert Y_i\right\rvert$ neighbours of colour $i$ in $Y_i$,
for every $i$, and that

$$\left\lvert X\right\rvert \ge \left(\frac{\mu^2}{p}\right)^{\mu r t}, \qquad
\left\lvert Y_i\right\rvert \ge \left(\frac{e^{2^{13} r^3 / \mu^2}}{p}\right)^t m.$$

Then there are a colour $i$ and disjoint sets $A$ and $B$ with $\left\lvert A\right\rvert = t$ and
$\left\lvert B\right\rvert = m$ such that $A$ is a clique of colour $i$ and every vertex of $A$ is
joined in colour $i$ to every vertex of $B$ (`χ.IsMonoBook i A B`).

**Lemma 2.2, the key lemma** (`MulticolourRamsey.exists_minColDensity_boost`). Let $X$ be a
nonempty set of vertices, let $Y_i$ be a set of vertices for each colour $i$, and let
$\alpha_i > 0$. There are $x \in X$, a colour $\ell$, sets $X' \subseteq X$ and
$Y'\_i \subseteq N_i(x) \cap Y_i$, and $\lambda \ge -1$ such that

$$\left\lvert X'\right\rvert \ge \beta e^{-C \sqrt{\lambda + 1}} \left\lvert X\right\rvert, \qquad
p_\ell(X', Y'\_\ell) \ge p_\ell(X, Y_\ell) + \lambda \alpha_\ell,$$

and such that $\left\lvert Y'\_i\right\rvert = p_i(X, Y_i) \left\lvert Y_i\right\rvert$ and
$p_i(X', Y'\_i) \ge p_i(X, Y_i) - \alpha_i$ for every $i$.

**Lemma 3.1, the geometric lemma**
(`MulticolourRamsey.exists_beta_mul_exp_le_sum_dotProduct_ge`). Let $w$ be the weights of a
probability distribution on a finite set $s$, and let $\sigma_i : s \to \mathbb{R}^n$ for $i$
in a nonempty set of $r$ colours. There are $\lambda \ge -1$ and a colour $i$ such that the
pairs $(x, y)$ with $\langle \sigma_i(x), \sigma_i(y) \rangle \ge \lambda$ and
$\langle \sigma_j(x), \sigma_j(y) \rangle \ge -1$ for every $j \ne i$ have total weight at
least $\beta e^{-C \sqrt{\lambda + 1}}$, where the weight of $(x, y)$ is $w(x) w(y)$.

**Ramsey's theorem** (`SimpleGraph.exists_isClique_le_card_of_ramseyNumber_le`). If `K` is
finite, every labelling of the complete graph on at least `ramseyNumber n` vertices has, for
some colour $c$, a clique of colour $c$ with $n(c)$ vertices. It is not a result of the paper.
It shows that the infimum defining `ramseyNumber n` is attained.

Theorem 2.1 assumes that the sets $Y_i$ are nonempty. The paper does not, and its statement
fails if the $Y_i$ are empty and $p$ is large, since the hypothesis on the neighbourhoods is
then vacuous. The other differences from the statements of the paper are recorded in
`formalization.yaml`.

[Challenge.lean](Challenge.lean) contains these seven statements in terms of Mathlib, under the
library names with a prime and with `sorry` placeholders, together with the definitions of
`ramseyNumber`, `diagonalRamsey`, `colNeighbors`, `minColDensity`, `IsMonoBook`, `beta`, `C`
and `UpperBound.delta`. [Solution.lean](Solution.lean) proves each of them by the library
theorem. The library and the solution contain no `sorry`, and the theorems depend on no axioms
other than `propext`, `Classical.choice` and `Quot.sound`.

| Declaration | Statement |
| --- | --- |
| `IsGram.sum_mul_mul_nonneg` | Lemma 3.2, for Gram kernels: the expectation of a Gram kernel is nonnegative |
| `specialFun_le`, `specialFun_le_neg_one` | Lemma 3.3, the two bounds for the function $f$ |
| `BookState` | The states of the multicolour book algorithm, with the bounds of Lemmas 4.1, 4.4 and 4.5 as fields |
| `BookState.sub_le_minColDensity` | Lemma 4.2, $p_i(X, Y_i) \ge p - 3\delta/4$ |
| `BookState.length_boosts_le`, `BookState.sum_sqrt_boosts_le` | Lemmas 4.3 and 4.6 for the parameters of the book theorem |
| `BookState.exists_steps_eq_succ` | A state with $X$ nonempty and every $\left\lvert T_i\right\rvert < t$ has a successor |
| `exists_isMonoBook_colNeighbors_ge` | Lemma 5.2, the Erdős–Szekeres steps, for a finite set $U$ of vertices |
| `ramseyNumber_le_sum_add_two_sub_card` | The recursion of Erdős and Szekeres |
| `ramseyNumber_le_card_pow_sum`, `ramseyNumber_le_multinomial` | $R(n) \le r^{\sum_c n(c)}$ and $R(n) \le \binom{\sum_c n(c)}{n}$ for $r \ge 2$ |
| `multinomial_update_const_le`, `ramseyNumber_update_const_le` | Lemma A.1 |

## Files

| Files in `MulticolourRamsey/` | Contents |
| --- | --- |
| `ColNeighbors.lean` | The neighbourhoods $N_i(x)$ |
| `ColourDensity.lean` | The minimum densities $p_i(X, Y)$ |
| `RamseyNumber.lean` | `ramseyNumber`, `diagonalRamsey`, Ramsey's theorem, the recursion of Erdős and Szekeres |
| `MonoBook.lean` | Monochromatic books |
| `GeometricLemma/Constants.lean` | The constants $\beta$ and $C$ |
| `GeometricLemma/GramKernel.lean` | Gram kernels, Lemma 3.2 |
| `GeometricLemma/SpecialFunction.lean` | $\cosh \sqrt{x}$, the function $f$, Lemma 3.3 |
| `GeometricLemma/TailEstimate.lean` | The estimate of the expectation of $f$ on the event that every inner product is at least $-1$ |
| `GeometricLemma.lean` | Lemma 3.1 |
| `KeyLemma.lean` | Lemma 2.2 |
| `BookAlgorithm/BoostBounds.lean` | Lemmas 4.3 and 4.6 for a list of real numbers |
| `BookAlgorithm/State.lean` | States of the algorithm, Lemma 4.2 |
| `BookAlgorithm/Step.lean` | Colour steps and density-boost steps |
| `BookAlgorithm/Parameters.lean` | Inequalities between $p$, $\mu$, $t$, $\delta$ and $\lambda_0$ |
| `BookAlgorithm/Termination.lean` | Bounds for the states in the proof of the book theorem |
| `BookTheorem.lean` | Theorem 2.1 |
| `ErdosSzekeres.lean` | Lemma 5.2 |
| `RamseyBounds.lean` | The bounds of Erdős and Szekeres, Lemma A.1 |
| `UpperBound/Numerics.lean` | The constants $\varepsilon$, $\delta$ and $t$ of Section 5 and the numerical estimates of the proof of Theorem 5.1 |
| `UpperBound.lean` | Theorems 5.1 and 1.1 |

[formalization.yaml](formalization.yaml) records the sources, the differences from them, the
scope, and the use of AI coding agents.

## Verification

`Challenge.lean` imports only Mathlib. It defines `ramseyNumber`, `diagonalRamsey`,
`colNeighbors`, `minColDensity`, `IsMonoBook`, `beta`, `C` and `UpperBound.delta` as in the
library and states the seven results above with `sorry`, under the names
`SimpleGraph.exists_eventually_ramseyNumber_le_exp_mul_pow'`,
`SimpleGraph.ramseyNumber_le_exp_mul_pow'`,
`SimpleGraph.exists_eventually_diagonalRamsey_le_exp_mul_pow'`,
`SimpleGraph.exists_isClique_le_card_of_ramseyNumber_le'`,
`MulticolourRamsey.exists_isMonoBook_card_eq'`, `MulticolourRamsey.exists_minColDensity_boost'`
and `MulticolourRamsey.exists_beta_mul_exp_le_sum_dotProduct_ge'`. `comparator.json` names these
seven theorems, `Challenge` and `Solution` as the modules to compare, and `propext`,
`Classical.choice` and `Quot.sound` as the permitted axioms.

## Build

The Lean and Mathlib versions are pinned in `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json`.

```sh
lake exe cache get
lake build
```

The default build includes the library, challenge, and solution. The `sorry` warnings from
`Challenge.lean` are expected.

CI also runs `scripts/check-lean-sources.py`, `scripts/validate-formalization.rb` and
`scripts/verify-comparator.sh`. The last one needs Linux with `bwrap`.
