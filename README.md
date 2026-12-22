# Exact Fon-Der-Flaass bounds at every order and balanced representations of extremizers

How few triples can a Fon-Der-Flaass (3,4)-graph have? We determine the
minimum at every order. For complete multipartite extremizers of order
at least seven we bound the number of moves needed to balance the parts
while keeping the entire labelled hypergraph fixed.

This is a Lean 4 port of selected results of
[Haozun Huang, *Exact Fon-Der-Flaass Bounds at Every Order*, v2.2.1](https://github.com/u5n/fon-der-flaass-conjecture/blob/0e6bb49e74f890a1c7eb84634c726508e9dc8714/paper/main.tex).
The precise statements are in [Challenge.lean](Challenge.lean).
[Solution.lean](Solution.lean) proves all nine using the included development.

## Counting conventions and the extremum

An admissible graph on $N$ labelled vertices has no loops, no pair of
opposite arcs and no induced directed four-cycle. A directed four-cycle
with a diagonal is allowed. An edge of $H$ is a three-element set whose
induced graph has an isolated vertex or a vertex with two outgoing arcs.
$F$ comprises the remaining triples. Every four vertices contain a triple
of $H$, so $H$ is a $(3,4)$-graph. This restricts the edge minimum to the
image of the construction. Turán's problem over **all** $(3,4)$-graphs
is outside the claim.

| Order | Maximum of $2\lvert F\rvert$ | Minimum of $\lvert H\rvert$ |
| --- | --- | --- |
| $3n$ | $n^2(5n-3)$ | $n(n-1)(2n-1)$ |
| $3n+1$ | $n(5n^2+2n-1)$ | $n^2(2n-1)$ |
| $3n+2$ | $n(n+1)(5n+2)$ | $n^2(2n+1)$ |

The formal lower bound is the total number of triples minus half the
middle column. Attainment implies evenness, and expansion gives the last
column. Both counts vanish when $N<3$. The covering statement is vacuous
for $N<4$. Density uses a positive denominator because $\varepsilon>0$
makes $2+\lceil 2/(3\varepsilon)\rceil\ge 3$.

## What the nine declarations establish

The namespace is `FDFRecord`. All vertex bijections in the isomorphism
claims may permute the full vertex set. In the balancing result every
vertex keeps its label.

| Declaration | Mathematical content | Manuscript |
| --- | --- | --- |
| `exact_counts` | Both inequalities in the table hold without any shadow or density assumption. | Theorem 1.1 |
| `cyclic_attainment` | A partition of sizes $\lfloor(N+2)/3\rfloor,\lfloor(N+1)/3\rfloor,\lfloor N/3\rfloor$ with arcs $X\to Y\to Z\to X$ attains both bounds. | Theorem 1.1 |
| `covers_four` | Each set of four distinct vertices contains at least one edge of $H$. | Section 1 |
| `density` | The density of $H$ is at least $4/9-\varepsilon$ for every positive real error and every order at or above the threshold above. | Corollary 1.2, final assertion |
| `distinct_orientations` | For each $N\ge4$ two maximizing orientations are nonisomorphic. | Proposition 9.1 |
| `distinct_triples` | For each $N\ge9$ a pair can also be chosen with nonisomorphic $F$ systems, equivalently nonisomorphic complements. | Proposition 9.1 |
| `move_preserves` | A permitted transfer from an admissible orientation preserves every triple of $F$, even without extremality. | Theorem 9.6, single-vertex transfer |
| `balance_in_two` | For $N\ge7$ an extremizer with complete multipartite shadow can reach a balanced complete tripartite shadow in at most two moves, preserving $F$ exactly. | Theorem 9.6 |
| `two_needed` | Some extremizer on $K_{4,2,1}$ is unbalanced and remains so after every permitted first move. | Theorem 9.6 |

The shadow forgets directions. In a loopless graph it is complete
multipartite precisely when nonadjacent vertices have equal neighbourhoods.
Indeed nonadjacency is then an equivalence relation. A move requires a partition into three classes,
which can be ordered arbitrarily. A vertex $x$ in the first class must send arcs
to the entire second class and receive arcs from the entire third class.
It joins the second class by replacing its outgoing neighbourhood with its
former classmates. The balanced endpoint may orient the cross pairs in
different ways. The example at seven proves sharpness for this move rule.
The thresholds for nonuniqueness are sufficient conditions.

## Relation to earlier results

* [D. G. Fon-Der-Flaass (1988)](https://www.mathnet.ru/eng/mzm4244),
  pp. 546–550 of the Russian original, defines the covering system using
  in-degree two or at most one arc. On three vertices the latter is
  equivalent to having an isolated vertex. Reversing all arcs exchanges
  the two degree conventions and preserves admissibility. Theorem 1 gives
  the covering criterion. Theorem 2 treats three equal parts. Section 3
  asks whether this construction can produce a counterexample to Turán's
  proposed counts. The minimum above rules that out within this family.
* [A. A. Razborov (2011)](https://arxiv.org/abs/1008.4707), footnote 1,
  Conjecture 2 and Theorems 2.2–2.3, gives the asymptotic formulation,
  obtains a general limiting lower bound of $7/16$ and reaches $4/9$
  under additional shadow hypotheses.
* [F. Bettens (2026)](https://zenodo.org/records/24508905) establishes
  the limiting $4/9$ bound on the full family. His Lean declaration
  `FdF.Bridge.fdf_conjecture` bounds the complementary density by
  $5/9+\varepsilon$ for sufficiently large orders. This has finite
  consequences too. For instance, with $M$ arcs, replacing each vertex
  by $k$ independent twins gives $k^3|F|+Mk\binom{k}{2}$ counted triples.
  In an induced directed four-cycle the opposite vertices have different
  arc directions to a common neighbour, so they cannot be twins. Thus the
  blow-up is admissible. Taking the limit gives $2|F|+M\le5N^3/27$.
  At $N=3n$ this inequality alone leaves a difference of $3n^2-M$
  in the doubled count. The exact and transfer results here do not assume
  that estimate or import the certificates. The comparison is explanatory
  and lies outside the nine formal targets.

These distinctions matter for extremal hypergraph theory. A density
limit allows lower-order changes in the number of triples, and even exact
counts alone cannot tell when two different underlying graphs represent
the same labelled system. No priority claim is made.

## Provenance and verification

The [parent source](https://github.com/u5n/fon-der-flaass-conjecture/tree/0e6bb49e74f890a1c7eb84634c726508e9dc8714)
is pinned to the manuscript revision. Its [credits](https://github.com/u5n/fon-der-flaass-conjecture/blob/0e6bb49e74f890a1c7eb84634c726508e9dc8714/CREDITS.md)
trace the earlier divisible-order development to the author's work as
`u5n` in `goldbach-proofs`. This port includes the full import closure of
`FonDerFlaassV2.Main` (56 all-order modules and 50 earlier modules).
It uses public imports and exposed declarations, including the class and
two functions used by the cyclic construction. The parent archive retains
all 75 original modules. The [metadata](formalization.yaml) records the
sources, AI assistance in the mathematics and formalization, human
responsibility, and scope of the prior checks. No human peer review is
claimed. The repository uses the [Apache 2.0 license](LICENSE).

Use Lean 4.36.0 and the committed manifest. From the repository root on
Linux with the Comparator prerequisites installed, run

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

The [configuration](comparator.json) selects nine theorem names and allows
only `propext`, `Classical.choice` and `Quot.sound`. The deliberate proof
slots in Challenge are isolated from Solution. Every definition in the
statement is supplied in full. Solution never imports Challenge. The
[manual preflight](.github/workflows/palomar.yml) calls Palomar's full
verification workflow for the exact selected commit.

For citation use the [project DOI](https://doi.org/10.5281/zenodo.25297850).
