# Upper bounds for multicolour Ramsey numbers

Lean 4 proof of the main results of Paul Balister, Béla Bollobás, Marcelo Campos, Simon
Griffiths, Eoin Hurley, Robert Morris, Julian Sahasrabudhe and Marius Tiba,
[*Upper bounds for multicolour Ramsey numbers*](https://arxiv.org/abs/2410.17197): for each
$r \ge 2$ there is $\delta > 0$ such that the $r$-colour Ramsey number satisfies
$R_r(k) \le e^{-\delta k} r^{rk}$ for all sufficiently large $k$. For $r = 2$ this is the
theorem of Campos, Griffiths, Morris and Sahasrabudhe,
[*An exponential improvement for diagonal Ramsey*](https://arxiv.org/abs/2303.09521), with a
different proof.

The Ramsey numbers are those of Bhavik Mehta's formalization of the theorem of Campos, Griffiths,
Morris and Sahasrabudhe, [ExponentialRamsey](https://github.com/b-mehta/ExponentialRamsey).

## Results

The statements of the paper are numbered as in version 2 of the arXiv preprint, where theorems
and lemmas share one counter in each section.

A labelling of the edges of the complete graph on `V` with colours in `K` is a
`SimpleGraph.TopEdgeLabeling V K` of Mathlib. A set $m$ of vertices is monochromatic of colour
$c$ (`χ.MonochromaticOf m c`) if every edge inside $m$ has colour $c$. For `n : K → ℕ`, the
Ramsey number `SimpleGraph.ramseyNumber n` is the least $N$ such that every labelling of the
complete graph on $N$ vertices has, for some colour $c$, a monochromatic set of colour $c$ with
$n(c)$ elements. So $R_r(k)$ is `ramseyNumber fun _ : Fin r ↦ k`, and
`SimpleGraph.diagonalRamsey k` is `ramseyNumber ![k, k]`. The neighbourhood $N_i(x)$ of colour
$i$ of a vertex $x$ is `SimpleGraph.colNeighbors χ i x`, and
$p_i(X, Y) = \min \lbrace |N_i(x) \cap Y| / |Y| : x \in X \rbrace$ is `χ.minColDensity i X Y`.

**Theorem 1.1** (`MulticolourRamsey.exists_eventually_ramseyNumber_le_exp_mul_pow`). For each
$r \ge 2$ there is $\delta > 0$ such that $R_r(k) \le e^{-\delta k} r^{rk}$ for all sufficiently
large $k$.

**Theorem 5.1** (`MulticolourRamsey.ramseyNumber_le_exp_mul_pow_of_le`). Let $r \ge 2$ and
$\delta = 2^{-160} r^{-12}$. Then $R_r(k) \le e^{-\delta k} r^{rk}$ for every
$k \ge 2^{200} r^{20}$.

**Two colours** (`MulticolourRamsey.exists_eventually_diagonalRamsey_le_exp_mul_pow`). There is
$\delta > 0$ such that $R(k, k) \le e^{-\delta k} 4^k$ for all sufficiently large $k$.

**Theorem 2.1, the book theorem** (`MulticolourRamsey.exists_monochromatic_book_card_eq`). Let
$\chi$ be a labelling with $r \ge 1$ colours, let $X$ be a set of vertices and let $Y_i$ be a
nonempty set of vertices for each colour $i$. Let $p > 0$, $\mu \ge 2^{10} r^3$ and
$t \ge \mu^5 / p^2$. Suppose that every $x \in X$ has at least $p |Y_i|$ neighbours of colour
$i$ in $Y_i$, for every $i$, and that $|X| \ge (\mu^2 / p)^{\mu r t}$ and
$|Y_i| \ge (e^{2^{13} r^3 / \mu^2} / p)^t m$. Then there are a colour $i$ and disjoint sets $A$
and $B$ with $|A| = t$ and $|B| = m$ such that the edges inside $A$ and between $A$ and $B$ have
colour $i$.

**Lemma 2.2, the key lemma** (`MulticolourRamsey.exists_minColDensity_add_mul_le`). Write
$\beta = 3^{-4r}$ and $C = 4 r^{3/2}$. Let $X$ be a nonempty set of vertices, let $Y_i$ be a set
of vertices for each colour $i$, and let $\alpha_i > 0$. There are $x \in X$, a colour $\ell$,
sets $X' \subseteq X$ and $Y'_i \subseteq N_i(x) \cap Y_i$, and $\lambda \ge -1$ such that
$|X'| \ge \beta e^{-C \sqrt{\lambda + 1}} |X|$ and
$p_\ell(X', Y'_\ell) \ge p_\ell(X, Y_\ell) + \lambda \alpha_\ell$, and such that
$|Y'_i| = p_i(X, Y_i) |Y_i|$ and $p_i(X', Y'_i) \ge p_i(X, Y_i) - \alpha_i$ for every $i$.

**Lemma 3.1, the geometric lemma** (`MulticolourRamsey.exists_le_sum_dotProduct_ge`). Let $w$ be
the weights of a probability distribution on a finite set $s$, and let
$\sigma_i : s \to \mathbb{R}^n$ for $i$ in a nonempty set of $r$ colours. There are
$\lambda \ge -1$ and a colour $i$ such that the pairs $(x, y)$ with
$\langle \sigma_i(x), \sigma_i(y) \rangle \ge \lambda$ and
$\langle \sigma_j(x), \sigma_j(y) \rangle \ge -1$ for every $j \ne i$ have total weight at least
$\beta e^{-C \sqrt{\lambda + 1}}$, where the weight of $(x, y)$ is $w(x) w(y)$.

**Ramsey's theorem** (`SimpleGraph.ramsey_fin_exists`). For every `n : K → ℕ` with `K` finite
there is $N$ such that every labelling of the complete graph on $N$ vertices has, for some colour
$c$, a monochromatic set of colour $c$ with $n(c)$ elements. The definition of `ramseyNumber`
uses this statement.

[Solution.lean](Solution.lean) proves the seven, and [Challenge.lean](Challenge.lean) states
them in terms of Mathlib (see [Verification](#verification)). The library and the solution
contain no `sorry`, and the theorems depend on no axioms other than `propext`,
`Classical.choice` and `Quot.sound`.

| Statement | Library form | Paper |
| --- | --- | --- |
| `exists_eventually_ramseyNumber_le_exp_mul_pow` | `SimpleGraph.exists_eventually_ramseyNumber_le_exp_mul_pow` | Theorem 1.1 |
| `ramseyNumber_le_exp_mul_pow_of_le` | `SimpleGraph.ramseyNumber_le_exp_mul_pow` | Theorem 5.1 |
| `exists_eventually_diagonalRamsey_le_exp_mul_pow` | `SimpleGraph.exists_eventually_diagonalRamsey_le_exp_mul_pow` | Theorem 1.1 with $r = 2$ |
| `exists_monochromatic_book_card_eq` | `MulticolourRamsey.exists_isMonoBook_card_eq` | Theorem 2.1 |
| `exists_minColDensity_add_mul_le` | `MulticolourRamsey.exists_minColDensity_boost` | Lemma 2.2 |
| `exists_le_sum_dotProduct_ge` | `MulticolourRamsey.exists_beta_mul_exp_le_sum_dotProduct_ge` | Lemma 3.1 |
| `SimpleGraph.ramsey_fin_exists` | the same declaration | Ramsey's theorem, not a result of the paper |

The library forms are written with the definitions `beta` ($\beta$), `C` ($C$) and
`IsMonoBook`, which the statements above unfold. The library form of Theorem 5.1 is for an
arbitrary finite type of colours. The other constants of the paper are named after their
symbols: `BookAlgorithm.epsilon`, `BookAlgorithm.delta` and `BookAlgorithm.lambda₀` are the
$\varepsilon$, $\delta$ and $\lambda_0$ of Section 4, and `UpperBound.epsilon`,
`UpperBound.delta` and `UpperBound.t` are the $\varepsilon$, $\delta$ and $t$ of Section 5.

The statements differ from the paper as follows.

- Theorem 2.1 assumes that the sets $Y_i$ are nonempty. The paper does not, and its statement
  fails if the $Y_i$ are empty and $p$ is large: the hypothesis on the neighbourhoods is then
  vacuous. The paper's proof takes $p \le 1$, which here follows from the hypotheses.
- In Lemma 3.1 the random variables $U$ and $U'$ are given by the weights $w$, and the
  probability of an event is the sum of $w(x) w(y)$ over its pairs.
- In Lemma 2.2 the sets $Y_i$ may be empty. The density $p_i(X, Y)$ is $1$ if $X$ is empty and
  $0$ if $X$ is nonempty and $Y$ is empty.
- The colours are the elements of a finite type `K`, and $r$ is its number of elements. Theorems
  1.1 and 5.1 are stated in `Challenge.lean` for `K = Fin r`.

## Proof and files

**The geometric lemma.** A function $k(x, y)$ is a Gram kernel (`IsGram`) if it is the inner
product of $F(x)$ and $F(y)$ for some $F$ with values in a finite dimensional space. For such a
function the sum of $w(x) w(y) k(x, y)$ over the pairs is a sum of squares. Gram kernels are
closed under sums and products, which takes the place of the tensor products in Lemma 3.2. The
function $\cosh \sqrt{x}$ of the paper is `coshSqrt`, equal to $\cos \sqrt{-x}$ for $x < 0$,
with the power series $\sum_n x^n / (2n)!$. The function $f$ of the paper is `specialFun`, and
Lemma 3.3 is `specialFun_le` and `specialFun_le_neg_one`. The expectation of $f$ at the inner
products is a limit of expectations of polynomials with nonnegative coefficients in Gram
kernels, so it is nonnegative.

The paper then bounds the expectation of $e^{c \sqrt{M + 1}}$ on the event $E$ that every inner
product is at least $-1$, where $M$ is the largest inner product, by an integral of the tail
probabilities of $M$. Here the pairs of $E$ are divided according to the integer part $j$ of the
sum of the $\sqrt{3r \langle \sigma_i(x), \sigma_i(y) \rangle + 3r}$. For the pairs with a given
$j$ some inner product is at least $j^2 / (3 r^3) - 1$, so if the lemma failed their weight would
be at most $r \beta e^{-2j}$, and the sum over $j$ of $e^{j + 1}$ times this is at most
$6 r \beta$, where the paper has $\beta (c r + 1)$. This contradicts $\mathbb{E} f \ge 0$, as in
the paper.

**The key lemma.** The geometric lemma is applied to a uniform random element of $X$ and to the
vectors $(\mathbf{1}_{N'_i(x)} - p_i \mathbf{1}_{Y_i}) / \sqrt{\alpha_i p_i |Y_i|}$, where
$N'_i(x)$ is a set of exactly $p_i(X, Y_i) |Y_i|$ neighbours of $x$ of colour $i$ in $Y_i$. If
$p_i |Y_i| = 0$ the vectors are zero and the conclusions for the colour $i$ hold with $Y'_i$
empty.

**The book theorem.** A state of the multicolour book algorithm (`BookState`) consists of the
sets $X$, $Y_i$ and $T_i$, and of the list of the values $\lambda$ of the density-boost steps of
each colour. Its fields include the bounds that the paper proves by induction on the number of
steps: Lemma 4.1 for $p_i(X, Y_i)$, Lemma 4.4 for $|Y_i|$ and Lemma 4.5 for $|X|$. The algorithm
is run with the lower bound $p$ of the theorem in place of the minimum $p_0$ of the initial
densities. The algorithm is not defined as a function: a state in which $X$ is nonempty and
every $T_i$ has fewer than $t$ elements has a successor (`BookState.exists_steps_eq_succ`), by
the key lemma. With $\delta = p / \mu^2$ and $\lambda_0 = (\mu \log(1 / \delta) / (8 C))^2$, a
colour has at most $t$ density-boost steps (Lemma 4.3), the set $X$ of a state is nonempty
(Lemmas 4.5 and 4.6) and its sets $Y_i$ have at least $m$ elements. So there are at most $2 r t$
steps, and some state has a $T_i$ with $t$ elements
(`BookState.exists_steps_eq_or_exists_card_T_eq`). Lemmas 4.3 and 4.6 are proved with
$\delta \le 1/5$, and Lemma 4.6 with $t \ge 5 \lambda_0 / \delta$, where the paper has
$\delta \le 1/4$ and $t \ge \lambda_0 / \delta$. Both hold in the proof of the theorem.

**The upper bound.** Lemma 5.2 is proved for a set $U$ of vertices in place of the vertex set of
$K_n$, by induction on $U$. The bounds of Erdős and Szekeres, that `ramseyNumber n` is at most
$r^{\sum_c n(c)}$ and at most the multinomial coefficient `Nat.multinomial univ n` for
$r \ge 2$, follow from Mehta's recursion `ramseyNumber_multicolour_bound`. Lemma A.1 is proved
with the exponent $(r - 1) t (t - 1) / (2 r k)$. In the proof of Theorem 5.1 the number of
vertices is the integer part of $e^{-\delta k} r^{rk}$, the size $t$ of the book is the integer
part of $2^{-40} r^{-3} k$, and $m$ is the integer part of $e^{-t^2 / (6k)} r^{rk - t}$, which is
at least the Ramsey number of $(k, \dots, k, k - t)$. The constants $\varepsilon$, $\delta$,
$\mu$ and $p$ are those of the paper. If one of the sets $S_i$ of Lemma 5.2 has at least $k$
elements, it is a monochromatic clique. Lemma 5.3 is not a separate statement: the case of many
Erdős–Szekeres steps uses the bound $r^{\sum_c n(c)}$ for `ramseyNumber n` directly.

| Files in `MulticolourRamsey/` | Contents |
| --- | --- |
| `Prereq/Ramsey.lean` | Monochromatic sets, `IsRamseyValid`, `ramseyNumber`, the recursion of Erdős and Szekeres, from Mehta's ExponentialRamsey |
| `ColourDensity.lean` | `colNeighbors` and `minColDensity` |
| `MonoBook.lean` | Monochromatic books, cliques in a set of `ramseyNumber n` vertices |
| `GeometricLemma/Constants.lean` | The constants $\beta$ and $C$ |
| `GeometricLemma/GramKernel.lean` | Gram kernels, Lemma 3.2 |
| `GeometricLemma/SpecialFunction.lean` | $\cosh \sqrt{x}$, the function $f$, Lemma 3.3 |
| `GeometricLemma/TailEstimate.lean` | The estimate that replaces the integral |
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
| `UpperBound/Numerics.lean` | The numerical estimates of the proof of Theorem 5.1 |
| `UpperBound.lean` | Theorems 5.1 and 1.1 |

`Prereq/Ramsey.lean` is a port of the file `ExponentialRamsey/Prereq/Ramsey.lean` of
ExponentialRamsey, at commit `05843d5`, to the Lean and Mathlib versions used here. Mathlib now
contains the edge labellings of that file, as `SimpleGraph.EdgeLabeling`, so the port keeps the
declarations that Mathlib lacks and states them for Mathlib's definitions. It omits the results
for two and three colours other than the definition of `diagonalRamsey`. ExponentialRamsey is
not a dependency, because it does not build with the Mathlib version used here. The definition
`colNeighbors` is from `ExponentialRamsey/Basic.lean`.

[formalization.yaml](formalization.yaml) records the sources, the differences from them, the
scope, and the automation used.

## Verification

`Challenge.lean` states the seven results above, as `SimpleGraph.ramsey_fin_exists`,
`MulticolourRamsey.exists_le_sum_dotProduct_ge`,
`MulticolourRamsey.exists_minColDensity_add_mul_le`,
`MulticolourRamsey.exists_monochromatic_book_card_eq`,
`MulticolourRamsey.ramseyNumber_le_exp_mul_pow_of_le`,
`MulticolourRamsey.exists_eventually_ramseyNumber_le_exp_mul_pow` and
`MulticolourRamsey.exists_eventually_diagonalRamsey_le_exp_mul_pow`. It imports Mathlib alone and
leaves the proofs as `sorry`. It restates the definitions `MonochromaticOf`,
`MonochromaticBetween`, `IsRamseyValid`, `ramseyNumber`, `diagonalRamsey`, `colNeighbors` and
`minColDensity` as they are in the library; the constants $\beta$ and $C$ are written out, and a
monochromatic book is written as a colour and two disjoint sets. `Solution.lean` proves the same
declarations from the library.

`comparator.json` sets up the comparison of the two modules: it names the seven theorems and
permits only the axioms `propext`, `Quot.sound` and `Classical.choice`. A comparator checks that
each declaration in `Solution` has the same statement as in `Challenge` and that its proof uses no
other axioms. Ramsey's theorem is among the seven because the definition of `ramseyNumber` uses
it.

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
