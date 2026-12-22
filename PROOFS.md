# From the paper to Lean

Every named declaration below is in the namespace `Band`, unless another namespace is given. The [displayed types and definitions](records/Statements.log) give the exact hypotheses. [Proof paths](records/Routes.log) trace references in the bodies of selected proofs. This map uses the section numbers of *Empty bands in Gaussian samples*.

## Conventions

* `sample n d` is the law of $n$ independent standard Gaussian vectors in $\mathbb R^d$ and `success a n d` is the probability that some unit vector keeps all projections outside $(-a,a)$. `Access.Exposure.gmat` is the law of a standard Gaussian matrix with $n$ rows and $d$ columns.
* `Access.Procedure` is a procedure with a random seed. In each round it requests a product $XV$ and then a product $X^\top H$, each with $w$ columns. The requests are arbitrary measurable functions of the seed and the earlier replies. At the end it returns an orthonormal frame.
* `Clears a Y` says that all entries of the one-column matrix `Y` are outside $(-a,a)$.
* `Proportional l n d α` says that $d\to\infty$ and $n/d\to\alpha$ along the filter `l`. `Access.Growing n d u` is the same for sequences, with $u=\alpha^{-1/2}$.
* `band a` is $p=\mathbb P(|N(0,1)|<a)$.
* The recursion runs backward in time. A price is a list of stages with a duration and a value (`IsPrice T L`), nonincreasing in backward time, with total duration `T` and integral at most one. `heat` averages over a Gaussian increment and `drop` is the minimum over shifts at a decrease of the price. `answer L` is the profile at the end of the recursion, `mass` its integral, `horizonMass T` the largest integral at horizon `T` and `peak T` the largest value at zero. `limitMass` is $\mathfrak m$.

## Theorem 1

**Equation (3).** [FirstMoment](lean/FirstMoment.lean) reduces to a direction determined by at most $d$ active rows and proves the first moment bound `first_moment`, with the union bound of [Counting](lean/Counting.lean). [DirectionLaw](lean/DirectionLaw.lean) bounds the density of the angle between two independent directions. [PairBand](lean/PairBand.lean) bounds the probability that two correlated normals are both in the band, in three ranges of the correlation. [SecondMoment](lean/SecondMoment.lean) and [SearchCapacity](lean/SearchCapacity.lean) turn this into a second moment bound. [SearchLimit](lean/SearchLimit.lean) has the results in the proportional limit. `search_upper` says that the success probability tends to zero when $p\alpha\ge\log(1/a)+\log\log(1/a)+C$. `search_lower` says that it is at least $1/4$ in the limit when $p\alpha\le\log(1/a)+\log\log(1/a)-C$. `search_capacity` concludes equation (3) for every number `c` with `IsSearchCapacity a c`, which means that success has probability tending to one below `c` and to zero above. The existence of such a number is Theorem 1 of the projection pursuit paper and is not proved here.

**Equation (4), matrix products.** `IsProductCapacity a c` in [Success](lean/Success.lean) says that for $\alpha<c$ some procedures with a total of $o(d)$ requested columns clear the band with probability tending to one, and that for $\alpha>c$ all procedures with a total of $o(d)$ requested columns, with any seed and any number of rounds, clear it with probability tending to zero. `product_capacity` proves this for every $a>0$ with `c` equal to `1 / peak (1 / a ^ 2)`. The procedures below the capacity are deterministic and use $O(\log n)$ products with a single vector (`products_succeed`). `small_margin` in [SmallMargin](lean/SmallMargin.lean) proves that $p$ times this capacity tends to $2/\mathfrak m$.

The paper states equation (4) for noise-stable procedures and for $o(nd)$ adaptive scalar queries. These classes contain procedures that are not covered here. The confinement theorem for them is not part of the projection-access development in Lean. `confined_fail` derives the failure above the capacity from this property (`Confined`), and `products_fail` applies it to matrix products, where the property is proved. The procedures below the capacity use $o(nd)$ scalar queries. Their noise stability is not proved.

## Proposition 5, the price formula

`price_formula` says that the region of attainable laws for `u` contains a law outside the band if and only if `peak (1 / a ^ 2) ≤ u ^ 2`. The region is `Access.region 1 u`.

* *Every price is a lower bound.* [PriceTrack](lean/PriceTrack.lean) reads a price along an arbitrary schedule. [NextStep](lean/NextStep.lean) proves that the next Gaussian increment is independent of what is known before it. In [BandCost](lean/BandCost.lean), `answer_le` bounds the answer of a price by the cost of any delayed displacement, plus a multiple of the mass left in the band. [Necessity](lean/Necessity.lean) concludes that laws outside the band have a positive distance from the region when `u ^ 2 < peak (1 / a ^ 2)`, and that all procedures with $o(d)$ columns fail (`products_fail`). `confined_fail` is the same for every kind of search whose row laws approach the region.
* *One price is attained up to any error.* `price_control` in [Control](lean/Control.lean) builds a displacement on a grid from measurable near-minimizers of the recursion.
* *One displacement works for all prices.* `common_control` in [Mixture](lean/Mixture.lean) mixes displacements with the seed, so that the attainable bounds form a convex set, and separates a point outside this set by a price.
* *One law.* [Outside](lean/Outside.lean) places the displacement on a grid and dilates it when `u` is larger than needed. [Coarse](lean/Coarse.lean) describes a fine grid through its blocks. `attained` in [Attained](lean/Attained.lean) takes a weak limit over finer and finer grids. The limit avoids the band, and on every fixed coarse grid it is close to the output of a delayed displacement.

## Lemma 4 and fitting every row

[Shrink](lean/Shrink.lean) has the residual outside a ball in every row and the step on frames. The step `move` differs from the paper. It uses $(Q(1-\tfrac{t^2}4H^\top H)-tH)(1+\tfrac{t^2}4H^\top H)^{-1}$ in place of the normalization by an inverse square root. The result is an orthonormal frame exactly (`move_frame`), it agrees with $Q-tH$ up to $t^2\lVert H\rVert^2$ (`move_error`), and no matrix square root is needed. `fix_step` and `patch_all` in [Patch](lean/Patch.lean) prove the geometric decrease of the residual while the frame stays near its start, on the event `Tame`. `tame_event` in [TameEvent](lean/TameEvent.lean) proves that this event has probability at least $1-2e^{-\kappa n}$. `row_correction` in [RowCorrection](lean/RowCorrection.lean) is Lemma 4, with one event for all targets and frames. The assertion of the lemma about noise stability is not proved.

`follow_output` in [Pursue](lean/Pursue.lean) shows that a procedure followed by these corrections is a procedure of the same width. [Moments](lean/Moments.lean) and [Energy](lean/Energy.lean) derive the small energy of small sets of rows from uniform integrability. `rows_attained` says that for every law in the region, and every measurable choice of targets that is close in mean square to an array with a row law near the given one, procedures with $O(\log n)$ products come within a fixed tolerance of the target in every row, with probability tending to one. `rows_rounds`, described under Theorem 2, has the same conclusion with $\log^*(n/w)+C$ rounds of width $w$.

## Section 5, the limiting constant

* [HeatDrop](lean/HeatDrop.lean) and [HeatShape](lean/HeatShape.lean) prove that both operations keep the shape of a profile, that heat keeps the integral, and that a drop loses at most the height times the longest useful shift.
* [PriceList](lean/PriceList.lean) and [PriceOrder](lean/PriceOrder.lean) define the recursion and prove monotonicity in the price, scaling and cutting at any time.
* [GaussFacts](lean/GaussFacts.lean), [Envelope](lean/Envelope.lean) and [CoverMass](lean/CoverMass.lean) prove an upper bound that holds for every price, with its integral and second moment.
* [MassLimit](lean/MassLimit.lean) proves that `horizonMass` is nonincreasing, at most 8, and tends to `limitMass`.
* [Dyadic](lean/Dyadic.lean) and [PositiveMass](lean/PositiveMass.lean) follow the dyadic price and prove `limitMass_ge`, the bound $\mathfrak m\ge1/36$.
* `peak_tendsto` in [HeightLimit](lean/HeightLimit.lean) proves $\sqrt T\,$`peak T`$\,\to\mathfrak m/\sqrt{2\pi}$.

## Proposition 6, finite bounds

`horizon_error` in [Horizon](lean/Horizon.lean) is the bound $0\le m(S)-\mathfrak m\le664\,S^{-1/6}$ for $S\ge2$. `grid_bounds` in [GridBound](lean/GridBound.lean) is the two-sided bound by the largest mass `gridMass` over prices on a finite grid, and `gridMass_greatest` proves that this maximum over finitely many prices is attained.

## Theorem 2, rounds

A round of width $w$ is a product $XV$ followed by a product $X^\top H$, each with $w$ columns, as in `Access.Procedure`. `tower` is the sequence $1,e,e^e,\dots$ and `logStar x` is the least `k` with `x ≤ tower k`. `logStar_least` proves that this is the least number of successive natural logarithms that bring $x>0$ to at most one.

**Too few rounds fail.** `rounds_fail` in [RoundFail](lean/RoundFail.lean) says that for every $a,\alpha>0$ there is a constant $C$ such that, when $n/d\to\alpha$ and $w=o(n)$, all procedures with at most $\log^*(n/w)-C$ rounds of width $w$, with any seed, clear the band with probability tending to zero. `rounds_near` is the same for every point $z$ and every distance, for one column of an $r$-column frame. The proof follows the paper. [Survivors](lean/Survivors.lean) counts the rows that stay near the point through all rounds, with the counting estimate in [Thinning](lean/Thinning.lean) and the comparison with iterated exponentials in [Survival](lean/Survival.lean). [RoundFit](lean/RoundFit.lean) passes from a net of coefficients to the returned direction, and [RoundBound](lean/RoundBound.lean) and [RoundCount](lean/RoundCount.lean) combine the estimates.

**Enough rounds suffice.** `rounds_suffice` in [BandRounds](lean/BandRounds.lean) says that for $\alpha$ below the capacity `1 / peak (1 / a ^ 2)` and $1\le w=o(n)$ there are a constant $C$ and deterministic procedures with $\log^*(n/w)+C$ rounds of width $w$ that clear the band with probability tending to one. `rows_rounds` in [RowRounds](lean/RowRounds.lean) is the statement for rows of any fixed length $r\le w$. For a law anywhere in the region, boundary included, and any measurable choice of targets that is close in mean square, every row comes within a fixed tolerance of its target.

The proof keeps the idea of the paper, a correction on columns that have not been read, with an error that falls from $1/T$ to $e^{-T}$ in one round. The construction is simpler in four places.

* Each frame column has its own block of new columns. The new entries are proportional to the transpose product with the residual, and one last entry completes the length (`full` and `full_sq` in [Renew](lean/Renew.lean)). The frame stays orthonormal exactly, and no matrix square root or inverse is needed.
* The residual is a soft threshold in every entry. `renew_prob` bounds the failure probability of one correction by Markov's inequality, uniformly in $n$, and by Chebyshev's inequality with a bound that tends to zero as $n$ grows. No concentration inequality for norms is needed.
* [Stage](lean/Stage.lean) and [Chain](lean/Chain.lean) repeat the correction. [CostBound](lean/CostBound.lean), [Blocks](lean/Blocks.lean) and [Phase](lean/Phase.lean) choose the sizes. After $j$ corrections the mean square error is at most the reciprocal of `tower (k + j)`.
* The end does not need a separate descent. When $w\ge\sqrt n$, the last corrections use $w$ columns that are read by one forward request, so they cost no further rounds (`learn_redo` in [LearnChain](lean/LearnChain.lean)). When $w<\sqrt n$, the error is already small enough.

`Learn w m f` in [Learn](lean/Learn.lean) says that `f X` is a measurable function of the replies of some procedure in $m$ rounds of width $w$. It turns the corrections into a procedure. [Columns](lean/Columns.lean) proves that columns which have not been used stay independent of the past. `start_any` in [Start](lean/Start.lean) provides the first frame on slightly fewer columns, for a nearby law in a slightly smaller region (`region_shrink`). It follows the projection-access theorem by a fixed number of the corrections of Lemma 4, which reduce the mean square error by a fixed factor in each round ([Settle](lean/Settle.lean)). [Dims](lean/Dims.lean) splits the columns. [Growth](lean/Growth.lean) has the growth of `logStar`.

The noise stability of these procedures is not proved.

## Theorem 3, prescribed lists

`Winf` in [Bounded](lean/Bounded.lean) is the distance $W_\infty$, the least essential supremum of the Euclidean distance over all couplings. `Winf_rows_iff` proves that two lists of $n$ points are within $c$ exactly when a permutation matches them within $c$ in every position. As in the paper this decomposes a doubly stochastic matrix (`perm_cost` in [Permute](lean/Permute.lean)). The same step gives a permutation for the quadratic distance (`exists_perm`).

**Upper bound.** `lists_fit` says that for every $c$ above the least distance $W_\infty$ from $\nu$ to the region there are a constant $C$ and deterministic procedures with $\log^*(n/w)+C$ rounds of width $w$ that bring all rows within $c$ of the list, with probability tending to one. `exists_lists` in [Lists](lean/Lists.lean) replaces the law $\mu$ of the region by lists that stay within the distance of $\mu$ and $\nu$ from the prescribed ones in every position. `exists_targets` chooses the best permutation of these lists measurably. `rows_rounds` then fits the targets.

**Lower bound.** `limit_coupling` in [Compact](lean/Compact.lean) passes to a weak limit of couplings of bounded distance. Because the second marginals converge in quadratic distance, the first ones do too, so no weak compactness of the region is needed. `exists_nearest` in [ListFail](lean/ListFail.lean) concludes that the least distance is attained. `lists_fail` says that procedures with $o(d)$ columns match the lists within a smaller distance with probability tending to zero, and `lists_rounds` that bounded lists need at least $\log^*(n/w)-C$ rounds at any fixed distance. `confined_lists` is the lower bound for every kind of search whose row laws approach the region (`Confined` in [Necessity](lean/Necessity.lean)). The projection-access paper proves this property for stable procedures and scalar queries.

**Unrestricted search.** [Wide](lean/Wide.lean) has both bounds for a set `𝓤` of laws, from the two facts that the paper takes from the projection pursuit paper. The hypothesis `hatt` says that projections of the data approach every law of `𝓤` in quadratic distance, and `search_fit` corrects such a frame with Lemma 4. The hypothesis `hlim` says that almost surely all weak limit points of projections belong to `𝓤`, and `search_apart` concludes that almost surely no frame matches the lists within a smaller distance for any large $n$.

[Geometry](lean/Geometry.lean) and [Descent](lean/Descent.lean) keep the frame completion and the local contraction that the written proof uses. The proofs above need only parts of the first.

[Prices](lean/Prices.lean) keeps the pointwise identity for the split of a prediction and the variational form of the weighted harmonic mean from the first version. The proofs above do not use them.
