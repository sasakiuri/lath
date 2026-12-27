# How to read the Daugavet arguments

[exact_main](ExactModuli.lath#L101) concerns an infinite-dimensional
closed subspace of real L¹ over a probability space. It assumes the
[Daugavet property](Model.lath#L399) and precompactness in measure of
the unit ball. For every positive real `t` it gives two exact moduli
and rules out an equivalent asymptotically uniformly convex norm.

## Fix a center first

In [Model](Model.lath), take a unit vector `x` and a seminorm `N`.
Both [H](Model.lath#L593) and [D](Model.lath#L356) take a supremum over
closed subspaces of finite codimension. The inner infima differ.

| Quantity | Admissible directions in the subspace | Expression minimized |
| --- | --- | --- |
| H | `N(y) ≥ 1` | `(N(x + t y) + N(x − t y)) / 2 − 1` |
| D | `N(y) = 1` | `N(x + t y) − 1` |

Only after these two operations do the [averaged](Model.lath#L789)
and [one-sided](Model.lath#L741) moduli take the infimum over centers.

## Match the bounds

1. [Clipping](Clipping.lath#L911) truncates a scalar at the endpoints
   `−h` and `h` and carries this operation over to L¹. Finite covers in
   measure and small-set integral estimates control the clipped terms.
   [LowerBounds](LowerBounds.lath#L9479) obtains the lower bound
   `max(t / 2, t − 1)` for H. The [one-sided bound](LowerBounds.lath#L8973)
   is `max(0, t − 2)`.
2. [Slices](Slices.lath#L7990) derives the unit-slice property from the
   Daugavet equation. [Diameter](Diameter.lath#L6431) uses a correction
   in finite codimension to obtain an almost antipodal endpoint.
3. [UpperBounds](UpperBounds.lath#L427) uses this direction to bound
   the increments from above. The separately written
   [half-envelope calculation](../HalfEnvelope.lath) treats both sides
   of `t = 2` in the averaged estimate. The two inequalities then give
   [pointwise equalities](UpperBounds.lath#L3068).
4. Infinite dimensionality supplies a unit vector. Consequently the set
   of values at unit centers is a singleton in each case. The
   [center infima](UpperBounds.lath#L3263) follow by taking its infimum.

## Change the norm

[EquivalentNorm](EquivalentNorm.lath#L712) bounds the seminorm on
the original unit sphere and supplies approximate maximizers.
[Normalization](EquivalentNorm.lath#L1612) and the
[one-sided estimate](EquivalentNorm.lath#L3544) apply to that choice.
In [no_equivalent_auc](ExactModuli.lath#L63), the positive modulus
itself supplies an approximation error, leading to a contradiction.
The argument uses the definition of [AUC](Model.lath#L772) for every
positive parameter.

## Build the product spaces

[SliceCharacterization](SliceCharacterization.lath#L736) reduces the
Daugavet property to the unit-slice property in a nontrivial space.
The construction needs to enlarge finite-dimensional spaces while
keeping the whole unit ball close in measure.

1. For `p > 1` the [multiplier](Multipliers.lath#L778) is
   [integrable](Multipliers.lath#L998) with
   [mean one](Multipliers.lath#L1248). Take differences of independent
   copies. For a finite independent symmetric family whose tails are
   bounded by `Cⱼ t^(−p)`, with `0 < p < 2`, the
   [tail of the sum](TailEstimates.lath#L2888) at positive `u` is at
   most `(1 + 2/(2−p)) (∑ⱼ Cⱼ) u^(−p)`.
2. [Sign averages](SignAverages.lath#L3645) control the expected maximum
   by the expected absolute sum. For `1 < p ≤ 3/2`, the
   [heavy-tail estimates](HeavyTails.lath#L5691) combine an upper tail
   bound with a lower bound on the expected absolute sum. The latter
   is the coefficient ℓᵖ norm divided by 54.
3. Selecting rows from two independent arrays
   [preserves the product law](ProductModels.lath#L708).
   [Resampling](WholeBallCoefficients.lath#L1725) gives a
   [uniform bound of 108](WholeBallCoefficients.lath#L2763) on the
   coefficient norm of each row under the unit-ball hypothesis.
   [Near additivity](ProductSeparation.lath#L506) controls separation
   from the original functions.
4. The [whole-ball approximation](WholeBallConcentration.lath#L3163)
   supplies a normalized old combination of norm at most one. The
   chance that the error exceeds the chosen positive `h` is less
   than `h`. For [recovery](Recovery.lath#L361), sufficiently many
   independent multipliers have an average within `h` of one in L¹.

## Build the example

1. [Extend the coordinate map](FiniteCoordinates.lath#L1763) by fresh
   coordinates. On the product, the new [unit vectors](ProductOperators.lath#L1449)
   are nearly additive with the old ones. [Control of the product
   operator](ProductApproximation.lath#L3944) gives approximation in
   measure. [Joining the coordinates](Joining.lath#L1582) puts the old
   and new functions in the same L¹ space.
2. [Enlarge](Enlargement.lath#L379) a nonzero finite-dimensional space
   using a finite net of its sphere. At [step](Stages.lath#L3529) `n`
   take `h = (1/2)^(n+1)`. Each old unit vector lies within `2h` in norm
   of an average of new unit vectors. Each summand `v` satisfies
   `‖w + v‖ ≥ 2 − h` for every old unit vector `w`. Conversely, the new
   unit ball lies within `h` of the old one in measure.
3. Take the [closure of the union](Stages.lath#L3638). Strict growth
   gives [infinite dimension](ClosedUnion.lath#L1215). The
   [triangle inequality](MeasureDistance.lath#L2307) lets us sum the
   errors back to a fixed finite stage, giving
   [precompactness in measure](ClosedUnion.lath#L2582).
4. For a [slice](LimitingSlices.lath#L880) given by `α < ℓ(x)`, choose
   a unit vector inside it. Approximate this vector and the prescribed
   direction at a common stage. When the average still lies in the
   slice, some summand must also lie in it. The near-additivity bound
   on that summand yields the [Daugavet property](LimitingSlices.lath#L2475).
   [Main](Main.lath#L43) applies the modulus theorem to this space.

## Source and scope

The 26 files with explicit arguments recover the typed arguments from
[OpenAI's Daugavet library](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Analysis/Daugavet)
under the [Apache License 2.0](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/LICENSE).
Comments above declarations show the printed mathematical types.
The [explicit form](../../specification/explicit-arguments.md) includes
all implicit and instance arguments in the actual applications. Its
local abbreviations keep repeated terms shared. [ExactModuli](ExactModuli.lath)
and [Main](Main.lath) use ordinary [library proof steps](../../specification/library-proofs.md).
The [separate calculation](../HalfEnvelope.lath) supplies
`half_envelope` in UpperBounds.
