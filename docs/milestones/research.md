# From a lemma to a reproducible article

**What would it take to write a short paper on least squares in Lath?**
An author should be able to prove a formula, generalize it, challenge
an assumption and send the manuscript to a reader who can check every
claim offline. The four groups below each leave a usable result.

| Read this section | If you want to see |
| --- | --- |
| [Reusable mathematics](#reusable-mathematics) | How to discover and cite a theorem at its original level of generality |
| [The best slope](#the-best-slope) | How to go from one squared residual to a theorem about every finite sample |
| [Geometry and analysis](#geometry-and-analysis) | How to reuse the same argument with vectors, matrices and derivatives |
| [Review and reproduction](#review-and-reproduction) | How a reader can find a false claim and check a corrected edition |

These are proposed capabilities following the [editing milestones](features.md).
The equations below are ordinary mathematics. The [ledger](tasks.toml)
defines the individual tasks, dependencies and acceptance tests. For
example, run `python3 tools/roadmap.py --features v0.22` and then
`python3 tools/roadmap.py --task LS02`. The planned suites arrive with
their implementations. Use the [same proof and editing standards](features.md#what-completes-a-feature)
throughout.

## The running example

For finitely many real observations $(x_i,y_i)$, fit the line $y=tx$
through the origin. Retain repeated observations. Write

$$
Q(t)=\sum_{i=0}^{n-1}(y_i-tx_i)^2,\qquad
S=\sum_{i=0}^{n-1}x_i^2,\qquad T=\sum_{i=0}^{n-1}x_iy_i.
$$

The useful intermediate result is conditional on $aS=T$.

$$
Q(t)-Q(a)=S(t-a)^2.
$$

For $S>0$, take $a=T/S$. Every other slope has strictly larger loss.
For $S=0$, every $x_i$ is zero, so all slopes give the same loss.
Keep the second case visible in the text, in the editor and in the
evidence for the published theorem.

| Observations | $S$ | $T$ | Expected conclusion |
| --- | ---: | ---: | --- |
| $(1,2),(2,1)$ | 5 | 4 | Unique slope $4/5$, minimum loss $9/5$ |
| $(1,2),(2,1),(1,2)$ | 6 | 6 | Unique slope $1$, minimum loss $3$. Dropping a duplicate changes the answer. |
| $(0,2),(0,1)$ | 0 | 0 | Slopes $0$ and $1$ both give loss $5$ |
| Empty sample | 0 | 0 | Every slope gives loss $0$ |

**Reference available today.** On a provisioned checkout run
`lake env lean docs/milestones/LeastSquares.lean`. The
[Lean reference](LeastSquares.lean) uses a list of observations and proves
the loss difference, the square identity, strict optimality and constant
loss when every input is zero. The
[indexed calculation](LossChange.lath) uses one position per observation.
In the [list comparison](IndexedRows.lean), `List.ofFn` forms the list
of pairs in index order. Recovering the two coordinates of `data.get i`
at each index returns the original list. Equal pairs at different
positions therefore remain separate summands.

## Reusable mathematics

### v0.15 · Abstract domains and pointwise arguments

**TY01** lets an author define [composition](Composition.lath) once for $f:A\to B$ and
$g:B\to C$. The [Lean declaration](Composition.lean) fixes all three universe levels. Display each binder's domain, including the intermediate
one. **TY02** turns an [equality of functions](Pointwise.lath) into a proof at a fresh
arbitrary input and records the extensionality principle used.

**Demo.** Prove $f\circ\mathrm{id}_A=f$. Specialize the result at two
different types. A calculation at one fixed input cannot close the
general goal. A mismatched intermediate type must point to the offending
application.

### v0.16 · Sets, witnesses and inverse images

**ST01** adds set-bounded quantifiers, [images and preimages](SetMaps.lath). Expand a
bounded existential to see its witness and membership proof. **ST02**
opens the [two implications](Intersections.lath) needed to prove equality by membership.

**Demo.** Prove $f^{-1}(U\cap V)=f^{-1}(U)\cap f^{-1}(V)$.
Then try the direct-image version. For the constant map $f(x)=0$ and
disjoint singletons $\{1\}$ and $\{2\}$, the two images intersect at
zero while the image of the intersection is empty. Show the two distinct
witnesses at the step that fails.

### v0.17 · Algebra with explicit laws

**AL01** gives an [operation](Operations.lath) a carrier and named laws. Start with a
commutative semigroup, then add an identity for a commutative monoid.
**AL02** lets an author cite the laws in a [calculation](Calculations.lath) and inspect
which structure supplies each step.

**Demo.** Derive $a(bc)=b(ac)$ by reassociating, exchanging and
reassociating again. Removing commutativity must leave the exchange open.
In a monoid with the declared commutativity, derive $y=z$ from
$xy=1$ and $xz=1$. Preserve the abstract carrier in both directions.

### v0.18 · Find a theorem by its conclusion

**ML01** [searches a pinned, offline subset of Mathlib](../specification/theorem-index.md#look-up-a-polymorphic-library-goal) by typed goal.
**ML02** [previews a choice](../specification/theorem-index.md#insert-a-citation-and-replay-it) with its substitutions, required instances
and remaining premises. A citation should navigate to the declaration
and replay in the exact environment in which it was selected.

**Demo.** Use the [public Mathlib examples](../mathlib-sample.md).
Find `Function.mt`, `Set.mem_of_mem_of_subset`, `mul_left_comm` and
`inv_unique`. Compare the last two applications with the proofs from
v0.17. Check the chosen premises and dependencies after a round trip.
Keep `congr_arg_heq` as a boundary example when the dependent codomain
cannot be expressed. Never silently specialize it.

## The best slope

### v0.19 · Show the algebra behind a calculation

**AR01** tracks [exact rational casts](../specification/rationals.md#embedding-into-the-reals)
and [denominator conditions](../specification/real-scalars.md#cancelling-a-real-denominator).
Compare [RealDivision.lath](RealDivision.lath) with its
[Lean control](RealDivision.lean). **AR02** turns [polynomial normalization](../specification/derivations.md#polynomial-identities)
into a finite calculation. Check [Polynomials.lath](Polynomials.lath)
against the [Lean argument](Polynomials.lean).

**Demo.** Derive this identity for one observation.

$$
(y-tx)^2-(y-ax)^2=(t-a)((t+a)x^2-2xy).
$$

Inspect the coefficient of $xy$. Changing $2$ to $1$ must fail. The
separate step $(T/S)S=T$ requires nonzero evidence for $S$.

### v0.20 · Sum over an indexed family

**FS01** introduces finite index types, access with a bound and sums over
positions. [FiniteRows.lath](FiniteRows.lath) and its
[Lean reference](FiniteRows.lean) check the empty and singleton sums
and retain both occurrences of the row $(1,2)$. See the
[finite family notation](../specification/library-proofs.md#sum-over-a-finite-family).
**FS02** covers splitting off the last term, distributing sums,
extracting constants and reindexing with a proved bijection. Compare
[SumLaws.lath](SumLaws.lath) with [SumLaws.lean](SumLaws.lean). The
[repeated index](../../tests/formal/RepeatedIndex.lean) preserves both
totals while missing position zero.

**Demo.** Prove $\sum_{i=0}^{n-1}(2i+1)=n^2$ by induction, including
the empty sum. Reverse the three observations in the repeated-row sample
and check both totals. Reusing one position twice in place of another
must fail the bijection check even if their values coincide.

### v0.21 · Explain why an inequality is strict

**IQ01** exposes the sign premise for each order step. A positive factor
preserves strict order, a negative one reverses it and a zero factor loses
strictness. Inspect the [worked comparisons](SignedOrder.lath) alongside
their [Lean counterparts](SignedOrder.lean). The
[order rules](../specification/derivations.md#real-inequality-steps)
explain the two signs in a product of inequalities.

**IQ02** uses finite sums to prove that a sum of real squares
vanishes exactly when each coordinate vanishes. The
[manuscript](Squares.lath) bounds each square by the sum, and the
[Lean reference](Squares.lean) checks the two implications separately.
See [squares and equivalences](../specification/library-proofs.md#compare-a-sum-of-squares-with-zero)
for the scope of the square and each direction of the proof.

**Demo.** Locate the first nonzero input and use its square to prove
$S>0$. Try to replace that premise with $n>0$. The nonempty zero-input
sample must leave the goal open.

### v0.22 · Finish the scalar proof

**LS01** sums the [one-row identity](Polynomials.lath) using the
[energy definition](Squares.lath). Read the
[calculation](LossChange.lath) alongside its
[Lean counterpart](LossChange.lean). The first equality holds for
every pair of slopes. The assumption $aS=T$ first enters in
`normalFactor`, and the resulting square gap involves no division.

$$
Q(t)-Q(a)=(t-a)((t+a)S-2T).
$$

The [comparison](IndexedRows.lean) checks the row at each index and
proves that summing any function of a row yields the same total in
the two representations. It transports both identities from lists
to indexed families and back, including the empty list and the
three observations with a repeated first row.

**LS02** defines a slope $a$ to be optimal when $Q(a)≤Q(t)$ for all
real $t$. Read the [two cases](BestSlope.lath) alongside their
[Lean proofs](BestSlope.lean).

* If $S>0$, cancellation gives $(T/S)S=T$. For $t≠T/S$ the square
  $(t-T/S)^2$ is positive. Its product with $S$ is positive as well,
  so $Q(T/S)<Q(t)$. In `uniqueBestSlope`, inspect the uses of `hs`
  and `ht` to see the two premises separately.
* If $S=0$, every $x_i$ vanishes. Each product $x_i y_i$ vanishes,
  hence $T=0$. Now every $a$ satisfies $aS=T$. The gap is zero for
  every pair of slopes. In `flatLoss`, `hs` refers to this equality.
  No denominator occurs in the argument.

The [four examples](FitExamples.lath) have
[separate Lean checks](FitExamples.lean). To compute the minimum, set
$t=0$ in the gap identity. Under $aS=T$ this gives

$$
Q(a)=Q(0)-Ta,\qquad S Q(a)=S Q(0)-T^2.
$$

For the pair, $Q(0)=S=5$ and $T=4$. The numerator factors as
$5^2-4^2=(5+4)(5-4)=9$, so $Q(4/5)=9/5$. Keeping the repeated row
changes the totals to $S=T=6$, the slope to $1$ and the loss to $3$.
With two zero inputs and outputs $2,1$, the loss is $5$ at every
slope. Slopes $0$ and $1$ give a counterexample to unconditional
uniqueness. The empty sum gives loss zero at every slope. See the
[arithmetic steps](SampleArithmetic.lath) and
[independent numerical proofs](SampleArithmetic.lean).

**Demo.** Prove the result for arbitrary finite data. Reproduce all four
[examples](#the-running-example) exactly. Delete $S>0$ from the
uniqueness claim and show the unresolved step. A reader must still be
able to inspect the valid gap identity in isolation.

## Geometry and analysis

### v0.23 · Read the residual as a perpendicular vector

**VE01** treats a vector of dimension $n$ as a function from
`Fin(n)` to $\mathbb R$. In [Vectors.lath](Vectors.lath), `plus`,
`minus` and `scale` return functions. The inner product returns a real
number.

```lath
define dot
  let n : ℕ
  let x : Fin(n) → ℝ
  let y : Fin(n) → ℝ
  type ℝ
  value ∑ i < n, x(i) * y(i)
end
```

The same $i$ selects both coordinates. Commuting the factors proves
symmetry. Distributing a product and splitting a sum proves additivity
on the left. Moving a common factor out of the sum proves compatibility
with scaling. Symmetry transfers both properties to the right. The
[Lean calculation](Vectors.lean) includes the unique empty vector,
its empty inner product, and $(1,2)\cdot(2,1)=4$. The
[Mathlib comparison](../../tests/formal/DotComparison.lean) proves that
all four operations agree by reduction. It then applies the seven laws
in both directions with the two definitions of the inner product.

[VE02](Projection.lath) writes the residual as $r=y-ax$.
Linearity gives $x\cdot r=T-aS$. Thus $r$ is perpendicular to $x$
exactly when $aS=T$. For any other $t$, its residual is
$r-(t-a)x$. The two cross terms in the squared length vanish, giving

$$
L(t)-L(a)=S(t-a)^2.
$$

The [geometric proof](Projection.lean) obtains this formula without the
row expansion. The [comparison](../../tests/formal/ProjectionComparison.lean)
applies each proof under the other's hypothesis. A projection exists
even in dimension zero. Any two minimizing coefficients give the same
fitted vector and the same residual. The coefficient itself is unique
exactly when some entry of $x$ is nonzero.

**Demo.** For $x=(1,2)$ and $y=(2,1)$, the
[coordinate calculation](ProjectedPair.lath) gives
$r=(6/5,-3/5)$ at $a=4/5$. Its inner product with $x$ is
$(6-6)/5=0$. The [numerator checks](ProjectionArithmetic.lath)
need only polynomial arithmetic. The [Lean calculation](ProjectedPair.lean)
also proves $L(t)-9/5=5(t-4/5)^2$. When $x=0$ the distinct coefficients
$0$ and $1$ both minimize the loss and both fit the zero vector.

### v0.24 · Fit several columns

In [MX01](MatrixAction.lath), a matrix has type
`Fin(m) → Fin(n) → ℝ`. Its action takes $n$ coordinates to $m$.
[Expanding the product](MatrixAction.lean) gives

$$
\langle Au,v\rangle
 = \sum_i \sum_j A_{ij}u_jv_i
 = \sum_j \sum_i A_{ij}u_jv_i
 = \langle u,A^\top v\rangle .
$$

The [library comparison](../../tests/formal/MatrixComparison.lean)
uses both the coordinate calculation and Mathlib's multiplication law.
For the [worked example](MatrixExample.lath), take

$$
A=\begin{pmatrix}1&2&0\\0&1&3\end{pmatrix},\qquad
u=(1,0,2),\qquad v=(2,1).
$$

The two [independent calculations](MatrixExample.lean) use
[seven arithmetic facts](MatrixArithmetic.lath) to obtain
$Au=(1,6)$ and $A^\top v=(2,5,3)$. The two inner products are
$1\cdot2+6\cdot1=8$ and $1\cdot2+0\cdot5+2\cdot3=8$.
The [incompatible input](../../tests/formal/WrongWidth.lath)
has two entries where three are required. A matrix of the wrong
shape gives the axis and both sizes at the argument.

**MX02** starts with any
solution $u$ of the normal equations $A^\top(b-Au)=0$. Prove

$$
\|b-Av\|^2-\|b-Au\|^2=\|A(v-u)\|^2.
$$

**Demo.** Recover v0.22 from a single column. Prove uniqueness when $A$
is injective. For a one-row matrix $A=[1\;\;1]$ and $b=1$, show that
$(1,0)$ and $(0,1)$ both minimize the loss. The proof starts from a
supplied solution. Computing a numerical solution is a separate problem.

### v0.25 · Inspect the order of quantifiers in a limit

**LM01** shows the punctured neighborhood, positive bounds and scopes in
an ε–δ proof. **LM02** connects that formulation to the corresponding
Lean limit and checks both endpoints.

**Demo.** For $f(x)=cx+d$, prove the limit at $a$ is $ca+d$.
Choose $\delta=\varepsilon/(|c|+1)$ and include $c=0$. Highlight
why this witness may depend on $\varepsilon$ but cannot depend on the
point $x$ quantified later. Reject a changed target value.

### v0.26 · Relate the derivative to the algebraic proof

**DF01** reduces the difference quotient of $t^2$ at $a$ to $2a+h$
for $h\ne0$ before taking the limit. **DF02** reuses the finite-sample
difference identity to derive $Q'(t)=2St-2T$.

**Demo.** Show the stationary point at $T/S$ under $S>0$ and link the
claim of global optimality to the gap proof. For $-t^2$, the derivative
also vanishes at zero, yet the value at one is smaller. Removing the
optimality argument must leave a visible gap.

## Review and reproduction

### v0.27 · Challenge a claim with an example

**CE01** searches small exact assignments under explicit limits and shows
which ones satisfy the hypotheses. **CE02** converts a candidate witness
into a separately checked proof of the negated claim.

**Demo.** Remove the positivity premise from v0.22. Produce two distinct
minimizers for the zero-input sample and certify that the claimed
uniqueness fails. Restore the premise. The old witness must be rejected.
An exhausted search leaves the question open.

### v0.28 · Extract a lemma without losing the argument

**RF01** previews a selected calculation as a new lemma with exactly the
necessary parameters. **RF02** moves it between modules and updates
references by resolved identity. Show every new dependency for review.

**Demo.** Extract the one-observation identity from the scalar proof,
then move it to a shared algebra module. Recheck the original statements
and all uses. Cause a name collision or edit another file during review.
The proposed change must stop before publishing a partial move.

### v0.29 · Review two versions of a proof

**RV01** separates wording, changed evidence, new assumptions and changed
claims. **RV02** compares two proposals against one base revision and
rechecks the combined result. A person and an agent can both supply an
edit through the same local review process.

**Demo.** One contributor extracts the lemma while another edits the
introduction. Review and combine those changes. Next, remove $S>0$ in
one proposal and use it in a proof in another file. Flag the conflict
even though the changed lines do not overlap. Link to the failed claim
and require a new baseline for any changed statement.

### v0.30 · Send a reader an article they can replay

**PK01** assembles the scalar, matrix and derivative arguments with
sources, a project lock, tool identities, HTML, LaTeX and links from
claims to evidence. **PK02** opens the bundle in a fresh location with
the provisioned toolchain and recomputes the evidence offline.

**Demo.** Compare the original and a second edition in two fresh roots.
Follow a displayed claim to its proof, review the differences and replay
the corrected edition. Change a premise, remove a file, or introduce a
hole. A stale verdict must never label the changed edition as verified.
A successful replay covers the formal claims and their dependencies.
The surrounding prose still needs a reader.

## Where the plan branches

- Prioritize library reuse through v0.18 if choosing the right theorem
  is the main obstacle. Keep the four cases visible before enlarging the
  index. A lost instance or premise takes priority over adding entries.
- The algebra and finite sum work can proceed while the library index
  grows. At v0.22 the scalar article stands on its own.
- The matrix and limit examples can proceed independently. Both reuse
  the scalar result in their final demonstrations. Neither needs a
  general solver.
- Counterexample search and proof editing can start with small examples.
  The final review joins the two mathematical arguments, the checked
  counterexamples and the change history in one article.

## Beyond one article

The [comparison with Lean](lean-parity.md) begins with a second worked
example. Paths in a graph require dependent types, recursion, induction
and quotients. The later milestones apply the same tools to Mathlib and
to new articles across mathematical fields.
