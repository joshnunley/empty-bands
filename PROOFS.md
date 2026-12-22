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

The paper states equation (4) for noise-stable procedures and for $o(nd)$ adaptive scalar queries. These classes contain procedures that are not covered here. The confinement theorem for them is not part of the projection-access development, so the failure above the capacity is proved here only for matrix products. The procedures below the capacity use $o(nd)$ scalar queries. Their noise stability is not proved.

## Proposition 5, the price formula

`price_formula` says that the region of attainable laws for `u` contains a law outside the band if and only if `peak (1 / a ^ 2) ≤ u ^ 2`. The region is `Access.region 1 u`.

* *Every price is a lower bound.* [PriceTrack](lean/PriceTrack.lean) reads a price along an arbitrary schedule. [NextStep](lean/NextStep.lean) proves that the next Gaussian increment is independent of what is known before it. In [BandCost](lean/BandCost.lean), `answer_le` bounds the answer of a price by the cost of any delayed displacement, plus a multiple of the mass left in the band. [Necessity](lean/Necessity.lean) concludes that laws outside the band have a positive distance from the region when `u ^ 2 < peak (1 / a ^ 2)`, and that all procedures with $o(d)$ columns fail (`products_fail`).
* *One price is attained up to any error.* `price_control` in [Control](lean/Control.lean) builds a displacement on a grid from measurable near-minimizers of the recursion.
* *One displacement works for all prices.* `common_control` in [Mixture](lean/Mixture.lean) mixes displacements with the seed, so that the attainable bounds form a convex set, and separates a point outside this set by a price.
* *One law.* [Outside](lean/Outside.lean) places the displacement on a grid and dilates it when `u` is larger than needed. [Coarse](lean/Coarse.lean) describes a fine grid through its blocks. `attained` in [Attained](lean/Attained.lean) takes a weak limit over finer and finer grids. The limit avoids the band, and on every fixed coarse grid it is close to the output of a delayed displacement.

## Lemma 4 and fitting every row

[Shrink](lean/Shrink.lean) has the residual outside a ball in every row and the step on frames. The step `move` differs from the paper. It uses $(Q(1-\tfrac{t^2}4H^\top H)-tH)(1+\tfrac{t^2}4H^\top H)^{-1}$ in place of the normalization by an inverse square root. The result is an orthonormal frame exactly (`move_frame`), it agrees with $Q-tH$ up to $t^2\lVert H\rVert^2$ (`move_error`), and no matrix square root is needed. `fix_step` and `patch_all` in [Patch](lean/Patch.lean) prove the geometric decrease of the residual while the frame stays near its start, on the event `Tame`. `tame_event` in [TameEvent](lean/TameEvent.lean) proves that this event has probability at least $1-2e^{-\kappa n}$. `row_correction` in [RowCorrection](lean/RowCorrection.lean) is Lemma 4, with one event for all targets and frames. The assertion of the lemma about noise stability is not proved.

`follow_output` in [Pursue](lean/Pursue.lean) shows that a procedure followed by these corrections is a procedure of the same width. [Moments](lean/Moments.lean) and [Energy](lean/Energy.lean) derive the small energy of small sets of rows from uniform integrability. `rows_attained` says that for every law in the region, and every measurable choice of targets that is close in mean square to an array with a row law near the given one, procedures with $O(\log n)$ products come within a fixed tolerance of the target in every row, with probability tending to one. This is the step of Theorem 3 that is proved here. The passage to prescribed lists, the lower bound and stability are not.

## Section 5, the limiting constant

* [HeatDrop](lean/HeatDrop.lean) and [HeatShape](lean/HeatShape.lean) prove that both operations keep the shape of a profile, that heat keeps the integral, and that a drop loses at most the height times the longest useful shift.
* [PriceList](lean/PriceList.lean) and [PriceOrder](lean/PriceOrder.lean) define the recursion and prove monotonicity in the price, scaling and cutting at any time.
* [GaussFacts](lean/GaussFacts.lean), [Envelope](lean/Envelope.lean) and [CoverMass](lean/CoverMass.lean) prove an upper bound that holds for every price, with its integral and second moment.
* [MassLimit](lean/MassLimit.lean) proves that `horizonMass` is nonincreasing, at most 8, and tends to `limitMass`.
* [Dyadic](lean/Dyadic.lean) and [PositiveMass](lean/PositiveMass.lean) follow the dyadic price and prove `limitMass_ge`, the bound $\mathfrak m\ge1/36$.
* `peak_tendsto` in [HeightLimit](lean/HeightLimit.lean) proves $\sqrt T\,$`peak T`$\,\to\mathfrak m/\sqrt{2\pi}$.

## Proposition 6, finite bounds

`horizon_error` in [Horizon](lean/Horizon.lean) is the bound $0\le m(S)-\mathfrak m\le664\,S^{-1/6}$ for $S\ge2$. `grid_bounds` in [GridBound](lean/GridBound.lean) is the two-sided bound by the largest mass `gridMass` over prices on a finite grid, and `gridMass_greatest` proves that this maximum over finitely many prices is attained.

## Section 7, rounds

Theorem 2 is not proved in Lean. [Survival](lean/Survival.lean) has the count of light rows, the expected next count given a conditional probability bound, and the two comparisons with iterated exponentials. [Geometry](lean/Geometry.lean) has the exact frame made of an old frame and fresh columns. [Descent](lean/Descent.lean) has the contraction for the final parallel request. The Gaussian representation of the transcript, the conditioning, the binomial tails, the covering numbers and the fresh-column steps rely on the written proof.

[Prices](lean/Prices.lean) keeps the pointwise identity for the split of a prediction and the variational form of the weighted harmonic mean from the first version. The proofs above do not use them.
