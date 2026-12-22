import Prices
import Geometry
import Descent
import Shrink
import Patch
import TameEvent
import RowCorrection
import Pursue
import Learn
import ScoreLaw
import HeatDrop
import HeatShape
import PriceList
import PriceOrder
import PriceTrack
import NextStep
import BandCost
import GaussFacts
import Envelope
import CoverMass
import MassLimit
import HeightLimit
import Necessity
import Moments
import RowEnergy
import Permute
import Lists
import Counting
import Survival
import Thinning
import Survivors
import RoundFit
import RoundBound
import RoundCount
import FirstMoment
import DirectionLaw
import PairBand
import SecondMoment
import SearchCapacity
import SearchLimit
import RoundFail
import Excess
import Columns
import Renew
import Stage
import Chain
import CostBound
import Blocks
import Phase
import Growth
import LearnChain
import SmoothStep
import Dims
import NoiseStable
import Nudge
import FullNear
import Move
import Reserve
import Settle
import Start
import RowRounds
import Bounded
import Compact
import Wide
import Caught
import Approached
import Dyadic
import PositiveMass
import Control
import SeedMix
import Outside
import Coarse
import Attained
import NearPlan
import FirmPlan
import PlanSeeds
import Success
import Cut
import StableBand
import Sway
import Calm
import Stages
import Partner
import Guide
import Seeded
import Tags
import CalmStart
import CalmRounds
import BandRounds
import Motion
import Records
import GridLimit
import GridPrice
import PriceMix
import ManyPrices
import FreePrice
import StepPrice
import FreeHeight
import FreeSearch
import RateClock
import TimeChange
import Isogauss
import MotionExists
import Caged
import CoarseView
import CoarseRows
import FreeCapacity
import Horizon
import GridBound
import ListFail
import ListFit
import StieltjesSum
import MatrixPrice
import MatrixParts
import PathMotion
import PathWalk
import PathRows
import PathRealize
import WideLists
import WideCompact
import RegionCompact
import PathLimit
import PathJoin
import PathVectors
import PathExists
import PathForward
import PathSplit
import PathRamp
import PathConverse
import OneSchedule
import QueryAdaptive
import QueryTensor
import QueryGrow
import QueryPick
import QueryState
import QueryInv
import QueryMoves
import QueryChain
import QueryWalk
import QueryRounding
import QueryOpnorm
import QueryCover
import QueryCouple
import QuerySurvey
import QueryProtocol
import QuerySimulation
import QueryConfined
import QueryCapacity
import SmallMargin
import StableCapacity
import StableLists

/-! ### Prices -/

#check @Band.split_identity
#print axioms Band.split_identity
#check @Band.split_minimum
#print axioms Band.split_minimum
#check @Band.harmonic
#print axioms Band.harmonic
/-! ### Geometry -/

#print Band.Mat
#print axioms Band.Mat
#print Band.gram
#print axioms Band.gram
#print Band.Frame
#print axioms Band.Frame
#print Band.tangent
#print axioms Band.tangent
#check @Band.orthogonal
#print axioms Band.orthogonal
#check @Band.tangent_gram
#print axioms Band.tangent_gram
#check @Band.retract
#print axioms Band.retract
#print Band.stack
#print axioms Band.stack
#check @Band.stack_gram
#print axioms Band.stack_gram
#check @Band.fresh_frame
#print axioms Band.fresh_frame
#check @Band.fresh_mean
#print axioms Band.fresh_mean
/-! ### Descent -/

#print Band.energy
#print axioms Band.energy
#check @Band.tangent_bound
#print axioms Band.tangent_bound
#check @Band.descent
#print axioms Band.descent
#check @Band.contraction
#print axioms Band.contraction
#check @Band.repair
#print axioms Band.repair
#check @Band.parallel_step
#print axioms Band.parallel_step
/-! ### Shrink -/

#print Band.shrink
#print axioms Band.shrink
#print Band.pairing
#print axioms Band.pairing
#print Band.row
#print axioms Band.row
#print Band.keep
#print axioms Band.keep
#print Band.resid
#print axioms Band.resid
#print Band.viol
#print axioms Band.viol
#print Band.move
#print axioms Band.move
#check @Band.move_frame
#print axioms Band.move_frame
#check @Band.move_error
#print axioms Band.move_error
/-! ### Patch -/

#print Band.Tame
#print axioms Band.Tame
#print Band.ask
#print axioms Band.ask
#print Band.fix
#print axioms Band.fix
#print Band.patch
#print axioms Band.patch
#check @Band.fix_step
#print axioms Band.fix_step
#check @Band.patch_all
#print axioms Band.patch_all
/-! ### TameEvent -/

#print Band.oper
#print axioms Band.oper
#print Band.ext0
#print axioms Band.ext0
#check @Band.tame_event
#print axioms Band.tame_event
/-! ### RowCorrection -/

#print Band.correct
#print axioms Band.correct
#print Band.Corrects
#print axioms Band.Corrects
#print Band.Ready
#print axioms Band.Ready
#print Band.Prepares
#print axioms Band.Prepares
#check @Band.correction_ready
#print axioms Band.correction_ready
#check @Band.row_correction
#print axioms Band.row_correction
/-! ### Pursue -/

#print Band.recent
#print axioms Band.recent
#print Band.frameAt
#print axioms Band.frameAt
#print Band.follow
#print axioms Band.follow
#print Band.Trail
#print axioms Band.Trail
#check @Band.follow_output
#print axioms Band.follow_output
/-! ### Learn -/

#print Band.Learn
#print axioms Band.Learn
#print Band.idle
#print axioms Band.idle
#print Band.proceed
#print axioms Band.proceed
#check @Band.Learn.procedure
#print axioms Band.Learn.procedure
#print Band.sel
#print axioms Band.sel
#print Band.pad
#print axioms Band.pad
#print Band.crop
#print axioms Band.crop
/-! ### ScoreLaw -/

#print Band.asJoint
#print axioms Band.asJoint
/-! ### HeatDrop -/

#print Band.gauss
#print axioms Band.gauss
#print Band.heat
#print axioms Band.heat
#print Band.drop
#print axioms Band.drop
#check @Band.drop_eq
#print axioms Band.drop_eq
#print Band.Profile
#print axioms Band.Profile
#check @Band.drop_drop
#print axioms Band.drop_drop
#check @Band.Profile.drop
#print axioms Band.Profile.drop
#check @Band.heat_heat
#print axioms Band.heat_heat
#check @Band.heat_drop_le
#print axioms Band.heat_drop_le
/-! ### HeatShape -/

#print Band.mass
#print axioms Band.mass
#print Band.dens
#print axioms Band.dens
#check @Band.heat_le
#print axioms Band.heat_le
#check @Band.heat_slope
#print axioms Band.heat_slope
#check @Band.heat_mass
#print axioms Band.heat_mass
#check @Band.Profile.heat
#print axioms Band.Profile.heat
#check @Band.translate_loss
#print axioms Band.translate_loss
#check @Band.drop_loss
#print axioms Band.drop_loss
#check @Band.drop_height_loss
#print axioms Band.drop_height_loss
/-! ### PriceList -/

#print Band.base
#print axioms Band.base
#print Band.evolve
#print axioms Band.evolve
#print Band.answer
#print axioms Band.answer
#print Band.span
#print axioms Band.span
#print Band.budget
#print axioms Band.budget
#print Band.IsPrice
#print axioms Band.IsPrice
#print Band.Steps
#print axioms Band.Steps
#print Band.last
#print axioms Band.last
#check @Band.evolve_affine
#print axioms Band.evolve_affine
#check @Band.evolve_le_heat
#print axioms Band.evolve_le_heat
/-! ### PriceOrder -/

#check @Band.evolve_below
#print axioms Band.evolve_below
#check @Band.answer_below
#print axioms Band.answer_below
/-! ### PriceTrack -/

#print Band.Track
#print axioms Band.Track
#check @Band.track
#print axioms Band.track
#check @Band.answer_track
#print axioms Band.answer_track
/-! ### NextStep -/

/-! ### BandCost -/

#print Band.pred
#print axioms Band.pred
#print Band.explained
#print axioms Band.explained
#print Band.rate
#print axioms Band.rate
#print Band.place
#print axioms Band.place
#print Band.inside
#print axioms Band.inside
#check @Band.answer_le
#print axioms Band.answer_le
/-! ### GaussFacts -/

#check @Band.stein_gap
#print axioms Band.stein_gap
#check @Band.variance_le
#print axioms Band.variance_le
/-! ### Envelope -/

#print Band.gap
#print axioms Band.gap
#print Band.part
#print axioms Band.part
#check @Band.gap_sq_heat
#print axioms Band.gap_sq_heat
#print Band.Enveloped
#print axioms Band.Enveloped
#check @Band.Enveloped.evolve
#print axioms Band.Enveloped.evolve
#check @Band.enveloped_answer
#print axioms Band.enveloped_answer
#print Band.cover
#print axioms Band.cover
#check @Band.answer_le_cover
#print axioms Band.answer_le_cover
/-! ### CoverMass -/

#print Band.slab
#print axioms Band.slab
#check @Band.cover_bounds
#print axioms Band.cover_bounds
/-! ### MassLimit -/

#print Band.masses
#print axioms Band.masses
#print Band.horizonMass
#print axioms Band.horizonMass
#print Band.limitMass
#print axioms Band.limitMass
#check @Band.mass_le_eight
#print axioms Band.mass_le_eight
#check @Band.horizonMass_anti
#print axioms Band.horizonMass_anti
#check @Band.horizonMass_tendsto
#print axioms Band.horizonMass_tendsto
#check @Band.heat_second
#print axioms Band.heat_second
#check @Band.second_moment
#print axioms Band.second_moment
/-! ### HeightLimit -/

#print Band.peak
#print axioms Band.peak
#check @Band.peak_ge
#print axioms Band.peak_ge
#check @Band.peak_tendsto
#print axioms Band.peak_tendsto
/-! ### Necessity -/

#check @Band.region_far
#print axioms Band.region_far
#print Band.Clears
#print axioms Band.Clears
#print Band.Confined
#print axioms Band.Confined
#check @Band.confined_fail
#print axioms Band.confined_fail
#check @Band.products_fail
#print axioms Band.products_fail
/-! ### Moments -/

#print Band.beyond
#print axioms Band.beyond
/-! ### RowEnergy -/

#check @Band.rows_attained
#print axioms Band.rows_attained
/-! ### Permute -/

#print Band.times
#print axioms Band.times
#print Band.spread
#print axioms Band.spread
#check @Band.perm_cost
#print axioms Band.perm_cost
#check @Band.exists_perm
#print axioms Band.exists_perm
/-! ### Lists -/

#check @Band.exists_lists
#print axioms Band.exists_lists
#check @Band.exists_targets
#print axioms Band.exists_targets
/-! ### Counting -/

#print Band.trials
#print axioms Band.trials
#check @Band.count_trials
#print axioms Band.count_trials
#check @Band.union_estimate
#print axioms Band.union_estimate
#check @Band.outer_max
#print axioms Band.outer_max
#check @Band.outer_bound
#print axioms Band.outer_bound
/-! ### Survival -/

#check @Band.many_light
#print axioms Band.many_light
#check @Band.cannot_escape
#print axioms Band.cannot_escape
#check @Band.expected_count
#print axioms Band.expected_count
#print Band.tower
#print axioms Band.tower
#check @Band.tower_pos
#print axioms Band.tower_pos
#check @Band.tower_mono
#print axioms Band.tower_mono
#check @Band.survival_tower
#print axioms Band.survival_tower
#check @Band.recovery_tower
#print axioms Band.recovery_tower
/-! ### Thinning -/

/-! ### Survivors -/

#print Band.block
#print axioms Band.block
#print Band.share
#print axioms Band.share
#print Band.alive
#print axioms Band.alive
#print Band.shift
#print axioms Band.shift
#check @Band.alive_prob
#print axioms Band.alive_prob
/-! ### RoundFit -/

#check @Band.some_near
#print axioms Band.some_near
/-! ### RoundBound -/

/-! ### RoundCount -/

#print Band.rest
#print axioms Band.rest
#check @Band.rounds_bound
#print axioms Band.rounds_bound
/-! ### FirstMoment -/

#print Band.sample
#print axioms Band.sample
#print Band.Feasible
#print axioms Band.Feasible
#print Band.band
#print axioms Band.band
#print Band.point
#print axioms Band.point
#print Band.signs
#print axioms Band.signs
#check @Band.active
#print axioms Band.active
#check @Band.first_moment
#print axioms Band.first_moment
/-! ### DirectionLaw -/

#print Band.cosine
#print axioms Band.cosine
#print Band.coords
#print axioms Band.coords
#print Band.size
#print axioms Band.size
#check @Band.angle_law
#print axioms Band.angle_law
/-! ### PairBand -/

#print Band.both
#print axioms Band.both
#print Band.shifted
#print axioms Band.shifted
#check @Band.both_moderate
#print axioms Band.both_moderate
#print Band.far
#print axioms Band.far
#check @Band.both_parallel
#print axioms Band.both_parallel
#check @Band.both_small
#print axioms Band.both_small
/-! ### SecondMoment -/

#print Band.out
#print axioms Band.out
#print Band.Good
#print axioms Band.Good
#check @Band.second_moment_bound
#print axioms Band.second_moment_bound
/-! ### SearchCapacity -/

#print Band.lev
#print axioms Band.lev
#print Band.lead
#print axioms Band.lead
#print Band.edge
#print axioms Band.edge
/-! ### SearchLimit -/

#print Band.Proportional
#print axioms Band.Proportional
#print Band.success
#print axioms Band.success
#check @Band.search_lower
#print axioms Band.search_lower
#check @Band.search_upper
#print axioms Band.search_upper
#print Band.IsSearchCapacity
#print axioms Band.IsSearchCapacity
#check @Band.search_capacity
#print axioms Band.search_capacity
/-! ### RoundFail -/

#print Band.logStar
#print axioms Band.logStar
#check @Band.logStar_least
#print axioms Band.logStar_least
#check @Band.rounds_near
#print axioms Band.rounds_near
#check @Band.rounds_fail
#print axioms Band.rounds_fail
/-! ### Excess -/

#print Band.excess
#print axioms Band.excess
#check @Band.excess_markov
#print axioms Band.excess_markov
#check @Band.excess_cheb
#print axioms Band.excess_cheb
/-! ### Columns -/

#check @Band.fresh_bound
#print axioms Band.fresh_bound
/-! ### Renew -/

#print Band.firstSq
#print axioms Band.firstSq
#print Band.gain
#print axioms Band.gain
#print Band.full
#print axioms Band.full
#print Band.risk
#print axioms Band.risk
#print Band.cost
#print axioms Band.cost
#print Band.Rows
#print axioms Band.Rows
#print Band.act
#print axioms Band.act
#print Band.bad
#print axioms Band.bad
#print Band.swap
#print axioms Band.swap
#print Band.loud
#print axioms Band.loud
#check @Band.renew_prob
#print axioms Band.renew_prob
/-! ### Stage -/

#print Band.State
#print axioms Band.State
#print Band.wish
#print axioms Band.wish
#print Band.entry
#print axioms Band.entry
#print Band.piece
#print axioms Band.piece
#print Band.next
#print axioms Band.next
/-! ### Chain -/

#print Band.Near
#print axioms Band.Near
#check @Band.next_prob
#print axioms Band.next_prob
#print Band.chain
#print axioms Band.chain
#print Band.used
#print axioms Band.used
#print Band.Separate
#print axioms Band.Separate
#check @Band.chain_frame
#print axioms Band.chain_frame
#check @Band.chain_prob
#print axioms Band.chain_prob
/-! ### CostBound -/

#print Band.ratio
#print axioms Band.ratio
#check @Band.cost_late
#print axioms Band.cost_late
#check @Band.cost_early
#print axioms Band.cost_early
/-! ### Blocks -/

#print Band.halves
#print axioms Band.halves
#print Band.slot
#print axioms Band.slot
#print Band.locate
#print axioms Band.locate
/-! ### Phase -/

#print Band.level
#print axioms Band.level
#print Band.rise
#print axioms Band.rise
#print Band.stretch
#print axioms Band.stretch
#print Band.err
#print axioms Band.err
#print Band.phase
#print axioms Band.phase
#print Band.loss
#print axioms Band.loss
#check @Band.phase_prob
#print axioms Band.phase_prob
#print Band.fade
#print axioms Band.fade
#check @Band.loss_le
#print axioms Band.loss_le
/-! ### Growth -/

/-! ### LearnChain -/

#print Band.join
#print axioms Band.join
#check @Band.learn_chain
#print axioms Band.learn_chain
#print Band.redo
#print axioms Band.redo
#check @Band.learn_redo
#print axioms Band.learn_redo
/-! ### SmoothStep -/

#print Band.slope
#print axioms Band.slope
#check @Band.fix_dist
#print axioms Band.fix_dist
#check @Band.runs_close
#print axioms Band.runs_close
/-! ### Dims -/

#check @Band.split_dims
#print axioms Band.split_dims
/-! ### NoiseStable -/

#print Band.blur
#print axioms Band.blur
#check @Band.blur_law
#print axioms Band.blur_law
#print Band.drift
#print axioms Band.drift
#print Band.trial
#print axioms Band.trial
#print Band.jolt
#print axioms Band.jolt
#print Band.Stable
#print axioms Band.Stable
#print Band.Steady
#print axioms Band.Steady
#check @Band.stable_of_steady
#print axioms Band.stable_of_steady
#check @Band.steady_of_stable
#print axioms Band.steady_of_stable
#print Band.Admits
#print axioms Band.Admits
#check @Band.correct_steady
#print axioms Band.correct_steady
#check @Band.stable_correction
#print axioms Band.stable_correction
/-! ### Nudge -/

#print Band.nm
#print axioms Band.nm
#print Band.past
#print axioms Band.past
#print Band.Big
#print axioms Band.Big
/-! ### FullNear -/

#print Band.inits
#print axioms Band.inits
#check @Band.full_near
#print axioms Band.full_near
/-! ### Move -/

#check @Band.phase_move
#print axioms Band.phase_move
#check @Band.phase_near
#print axioms Band.phase_near
/-! ### Reserve -/

#print Band.seed
#print axioms Band.seed
#print Band.firsts
#print axioms Band.firsts
#print Band.Begun
#print axioms Band.Begun
#check @Band.one_phase
#print axioms Band.one_phase
#check @Band.two_phases
#print axioms Band.two_phases
/-! ### Settle -/

/-! ### Start -/

/-! ### RowRounds -/

#print Band.Reaches
#print axioms Band.Reaches
#check @Band.fit_rounds
#print axioms Band.fit_rounds
#check @Band.fit_short
#print axioms Band.fit_short
#print Band.still
#print axioms Band.still
#print Band.cap
#print axioms Band.cap
#check @Band.one_size
#print axioms Band.one_size
#check @Band.one_each
#print axioms Band.one_each
/-! ### Bounded -/

#print Band.Winf
#print axioms Band.Winf
#check @Band.Winf_rows_iff
#print axioms Band.Winf_rows_iff
#check @Band.near_lists
#print axioms Band.near_lists
/-! ### Compact -/

#print Band.root
#print axioms Band.root
#check @Band.limit_coupling
#print axioms Band.limit_coupling
#check @Band.limit_matched
#print axioms Band.limit_matched
/-! ### Wide -/

#print Band.rowProb
#print axioms Band.rowProb
#check @Band.search_apart
#print axioms Band.search_apart
#check @Band.search_fit
#print axioms Band.search_fit
/-! ### Caught -/

#check @Band.laws_sure
#print axioms Band.laws_sure
#check @Band.caught
#print axioms Band.caught
/-! ### Approached -/

#print Band.flat
#print axioms Band.flat
#check @Band.approached
#print axioms Band.approached
/-! ### Dyadic -/

#check @Band.geom_bound
#print axioms Band.geom_bound
#check @Band.quarter_root
#print axioms Band.quarter_root
#check @Band.eighth_root
#print axioms Band.eighth_root
#check @Band.geometric_seven
#print axioms Band.geometric_seven
#check @Band.geometric_thirteen
#print axioms Band.geometric_thirteen
#check @Band.survives_drop
#print axioms Band.survives_drop
#check @Band.normalized_mass
#print axioms Band.normalized_mass
/-! ### PositiveMass -/

#print Band.dyad
#print axioms Band.dyad
#check @Band.limitMass_ge
#print axioms Band.limitMass_ge
/-! ### Control -/

#print Band.push
#print axioms Band.push
#print Band.stages
#print axioms Band.stages
#print Band.walk
#print axioms Band.walk
#print Band.spot
#print axioms Band.spot
#check @Band.shifts_pay
#print axioms Band.shifts_pay
#check @Band.price_control
#print axioms Band.price_control
/-! ### SeedMix -/

#print Band.mix
#print axioms Band.mix
#print Band.Splits
#print axioms Band.Splits
#print Band.Leaves
#print axioms Band.Leaves
#print Band.bounds
#print axioms Band.bounds
#print Band.priceOf
#print axioms Band.priceOf
#print Band.least
#print axioms Band.least
#check @Band.common_control
#print axioms Band.common_control
/-! ### Outside -/

#print Band.incr
#print axioms Band.incr
#print Band.even
#print axioms Band.even
#print Band.GridDisp
#print axioms Band.GridDisp
#check @Band.grid_disp
#print axioms Band.grid_disp
/-! ### Coarse -/

#print Band.lump
#print axioms Band.lump
#print Band.mark
#print axioms Band.mark
#print Band.coarse
#print axioms Band.coarse
/-! ### Attained -/

#print Band.outcome
#print axioms Band.outcome
#print Band.Seen
#print axioms Band.Seen
#check @Band.attained
#print axioms Band.attained
/-! ### NearPlan -/

#print Band.rawL
#print axioms Band.rawL
#print Band.rawR
#print axioms Band.rawR
#print Band.Firm
#print axioms Band.Firm
#check @Band.dirs_near
#print axioms Band.dirs_near
#check @Band.finish_near
#print axioms Band.finish_near
/-! ### FirmPlan -/

#check @Band.firm_track
#print axioms Band.firm_track
#check @Band.firm_uniform
#print axioms Band.firm_uniform
/-! ### PlanSeeds -/

#check @Band.typical_seeds
#print axioms Band.typical_seeds
#check @Band.good_seeds
#print axioms Band.good_seeds
#check @Band.plan_run
#print axioms Band.plan_run
/-! ### Success -/

#print Band.clear
#print axioms Band.clear
#print Band.targets
#print axioms Band.targets
#check @Band.products_succeed
#print axioms Band.products_succeed
#check @Band.price_formula
#print axioms Band.price_formula
#print Band.IsProductCapacity
#print axioms Band.IsProductCapacity
#check @Band.product_capacity
#print axioms Band.product_capacity
/-! ### Cut -/

#print Band.evade
#print axioms Band.evade
#print Band.evades
#print axioms Band.evades
#print Band.hits
#print axioms Band.hits
/-! ### StableBand -/

#print Band.Search
#print axioms Band.Search
#print Band.Search.law
#print axioms Band.Search.law
#print Band.Search.rows
#print axioms Band.Search.rows
#print Band.Search.Approaches
#print axioms Band.Search.Approaches
#check @Band.rows_steady
#print axioms Band.rows_steady
/-! ### Sway -/

#check @Band.big_event
#print axioms Band.big_event
#print Band.Calm
#print axioms Band.Calm
#check @Band.calm_through
#print axioms Band.calm_through
#check @Band.plan_calm
#print axioms Band.plan_calm
#check @Band.products_calm
#print axioms Band.products_calm
#print Band.Search.ofRun
#print axioms Band.Search.ofRun
#check @Band.region_stable
#print axioms Band.region_stable
/-! ### Calm -/

#print Band.Fair
#print axioms Band.Fair
#check @Band.next_calm
#print axioms Band.next_calm
/-! ### Stages -/

#print Band.Stages
#print axioms Band.Stages
#check @Band.Stages.calm
#print axioms Band.Stages.calm
/-! ### Partner -/

#print Band.tagged
#print axioms Band.tagged
#print Band.tagLaw
#print axioms Band.tagLaw
/-! ### Guide -/

#check @Band.exists_guides
#print axioms Band.exists_guides
/-! ### Seeded -/

#print Band.reorder
#print axioms Band.reorder
#print Band.Typical
#print axioms Band.Typical
#check @Band.partner_fixed
#print axioms Band.partner_fixed
#check @Band.fresh_typical
#print axioms Band.fresh_typical
/-! ### Tags -/

#check @Band.fixed_typical
#print axioms Band.fixed_typical
/-! ### CalmStart -/

#print Band.Aims
#print axioms Band.Aims
#print Band.Starts
#print axioms Band.Starts
#check @Band.starts_aims
#print axioms Band.starts_aims
/-! ### CalmRounds -/

#check @Band.Stages.late
#print axioms Band.Stages.late
#check @Band.rounds_calm
#print axioms Band.rounds_calm
/-! ### BandRounds -/

#check @Band.starts_band
#print axioms Band.starts_band
#check @Band.rounds_suffice
#print axioms Band.rounds_suffice
#check @Band.both_restrictions
#print axioms Band.both_restrictions
/-! ### Motion -/

#print Band.Motion
#print axioms Band.Motion
#print Band.Price
#print axioms Band.Price
#print Band.Price.clock
#print axioms Band.Price.clock
#print Band.Price.budget
#print axioms Band.Price.budget
#print Band.Motion.miss
#print axioms Band.Motion.miss
#print Band.Motion.cost
#print axioms Band.Motion.cost
#print Band.Motion.Admits
#print axioms Band.Motion.Admits
#print Band.Motion.sample
#print axioms Band.Motion.sample
/-! ### Records -/

#print Band.Motion.mark
#print axioms Band.Motion.mark
#print Band.Motion.record
#print axioms Band.Motion.record
/-! ### GridLimit -/

#print Band.Motion.joint
#print axioms Band.Motion.joint
#check @Band.Motion.grid_limit
#print axioms Band.Motion.grid_limit
/-! ### GridPrice -/

#print Band.tick
#print axioms Band.tick
#print Band.Price.rise
#print axioms Band.Price.rise
/-! ### PriceMix -/

#print Band.Price.mix
#print axioms Band.Price.mix
#print Band.Price.flat
#print axioms Band.Price.flat
/-! ### ManyPrices -/

#check @Band.Motion.many_prices
#print axioms Band.Motion.many_prices
/-! ### FreePrice -/

#print Band.Motion.least
#print axioms Band.Motion.least
#print Band.Motion.free
#print axioms Band.Motion.free
#print Band.Motion.height
#print axioms Band.Motion.height
#check @Band.Motion.follow
#print axioms Band.Motion.follow
#check @Band.Motion.free_attained
#print axioms Band.Motion.free_attained
#check @Band.Motion.free_bound
#print axioms Band.Motion.free_bound
#check @Band.Motion.free_price
#print axioms Band.Motion.free_price
#check @Band.Motion.transport
#print axioms Band.Motion.transport
#check @Band.Motion.free_eq
#print axioms Band.Motion.free_eq
#check @Band.Motion.height_eq
#print axioms Band.Motion.height_eq
/-! ### StepPrice -/

#check @Band.Motion.cost_mono
#print axioms Band.Motion.cost_mono
#print Band.clamp
#print axioms Band.clamp
#print Band.Price.ofRate
#print axioms Band.Price.ofRate
#print Band.cell
#print axioms Band.cell
#print Band.Price.drop
#print axioms Band.Price.drop
#print Band.Price.rates
#print axioms Band.Price.rates
#print Band.Price.interp
#print axioms Band.Price.interp
#check @Band.Motion.free_of_interp
#print axioms Band.Motion.free_of_interp
#check @Band.Motion.free_iff_steps
#print axioms Band.Motion.free_iff_steps
/-! ### FreeHeight -/

#check @Band.Motion.height_le
#print axioms Band.Motion.height_le
#check @Band.Motion.height_pos
#print axioms Band.Motion.height_pos
#check @Band.Motion.free_wider
#print axioms Band.Motion.free_wider
/-! ### FreeSearch -/

#print Band.Motion.search
#print axioms Band.Motion.search
#print Band.Wins
#print axioms Band.Wins
#print Band.rowsEquiv
#print axioms Band.rowsEquiv
#check @Band.Motion.search_wins
#print axioms Band.Motion.search_wins
#check @Band.Motion.search_loses
#print axioms Band.Motion.search_loses
/-! ### RateClock -/

#print Band.speed
#print axioms Band.speed
#check @Band.Motion.cost_ofRate
#print axioms Band.Motion.cost_ofRate
/-! ### TimeChange -/

#print Band.growth
#print axioms Band.growth
#print Band.elapsed
#print axioms Band.elapsed
#print Band.stage
#print axioms Band.stage
#print Band.pace
#print axioms Band.pace
#print Band.tariff
#print axioms Band.tariff
#print Band.Motion.system
#print axioms Band.Motion.system
#print Band.Motion.systems
#print axioms Band.Motion.systems
#check @Band.Motion.system_cost
#print axioms Band.Motion.system_cost
#check @Band.Motion.system_least
#print axioms Band.Motion.system_least
#check @Band.Motion.search_sched
#print axioms Band.Motion.search_sched
/-! ### Isogauss -/

#print Band.wave
#print axioms Band.wave
#print Band.white
#print axioms Band.white
#print Band.axis
#print axioms Band.axis
#check @Band.exists_isogauss
#print axioms Band.exists_isogauss
#print Band.stair
#print axioms Band.stair
#check @Band.exists_brownian
#print axioms Band.exists_brownian
/-! ### MotionExists -/

#print Band.history
#print axioms Band.history
#print Band.Motion.ofBrownian
#print axioms Band.Motion.ofBrownian
#check @Band.motion_exists
#print axioms Band.motion_exists
/-! ### Caged -/

#print Band.Price.sched
#print axioms Band.Price.sched
#check @Band.Motion.search_iff_scheds
#print axioms Band.Motion.search_iff_scheds
#check @Band.Motion.limits_mem
#print axioms Band.Motion.limits_mem
#check @Band.Motion.trapped
#print axioms Band.Motion.trapped
/-! ### CoarseView -/

#print Band.swapAt
#print axioms Band.swapAt
#print Band.jumpAt
#print axioms Band.jumpAt
#print Band.levels
#print axioms Band.levels
#print Band.guess
#print axioms Band.guess
/-! ### CoarseRows -/

#print Band.runSum
#print axioms Band.runSum
#print Band.runMark
#print axioms Band.runMark
#print Band.runRows
#print axioms Band.runRows
#print Band.Times
#print axioms Band.Times
/-! ### FreeCapacity -/

#check @Band.Motion.reached
#print axioms Band.Motion.reached
#check @Band.Motion.free_capacity
#print axioms Band.Motion.free_capacity
#check @Band.Motion.free_expansion
#print axioms Band.Motion.free_expansion
/-! ### Horizon -/

#print Band.raise
#print axioms Band.raise
#print Band.tail
#print axioms Band.tail
#check @Band.horizon_error
#print axioms Band.horizon_error
/-! ### GridBound -/

#print Band.upper
#print axioms Band.upper
#check @Band.early
#print axioms Band.early
#print Band.grid
#print axioms Band.grid
#print Band.gridMasses
#print axioms Band.gridMasses
#print Band.gridMass
#print axioms Band.gridMass
#check @Band.gridMass_greatest
#print axioms Band.gridMass_greatest
#check @Band.grid_bounds
#print axioms Band.grid_bounds
/-! ### ListFail -/

#check @Band.exists_nearest
#print axioms Band.exists_nearest
#check @Band.lists_apart
#print axioms Band.lists_apart
#check @Band.confined_lists
#print axioms Band.confined_lists
#check @Band.lists_fail
#print axioms Band.lists_fail
#check @Band.lists_rounds
#print axioms Band.lists_rounds
/-! ### ListFit -/

#check @Band.starts_lists
#print axioms Band.starts_lists
#check @Band.lists_fit
#print axioms Band.lists_fit
#check @Band.lists_both
#print axioms Band.lists_both
/-! ### StieltjesSum -/

#print Band.tagOf
#print axioms Band.tagOf
#check @Band.stieltjes_lim
#print axioms Band.stieltjes_lim
/-! ### MatrixPrice -/

#print Band.tracePair
#print axioms Band.tracePair
#print Band.MatrixPath
#print axioms Band.MatrixPath
#print Band.PathSchedule
#print axioms Band.PathSchedule
#print Band.PathPrice
#print axioms Band.PathPrice
#print Band.MatrixPath.form
#print axioms Band.MatrixPath.form
#print Band.MatrixPath.entry
#print axioms Band.MatrixPath.entry
#print Band.MatrixPath.integral
#print axioms Band.MatrixPath.integral
#print Band.PathSchedule.budget
#print axioms Band.PathSchedule.budget
#print Band.Gentle
#print axioms Band.Gentle
#check @Band.MatrixPath.integral_tendsto
#print axioms Band.MatrixPath.integral_tendsto
/-! ### MatrixParts -/

#check @Band.PathSchedule.budget_parts
#print axioms Band.PathSchedule.budget_parts
/-! ### PathMotion -/

#print Band.PathMotion
#print axioms Band.PathMotion
#print Band.secondMoment
#print axioms Band.secondMoment
#print Band.PathMotion.miss
#print axioms Band.PathMotion.miss
#print Band.PathMotion.cost
#print axioms Band.PathMotion.cost
#print Band.PathMotion.Admits
#print axioms Band.PathMotion.Admits
#print Band.PathMotion.reach
#print axioms Band.PathMotion.reach
#print Band.PathMotion.least
#print axioms Band.PathMotion.least
#check @Band.PathMotion.cost_le
#print axioms Band.PathMotion.cost_le
/-! ### PathWalk -/

#print Band.Dates
#print axioms Band.Dates
#print Band.PathMotion.sample
#print axioms Band.PathMotion.sample
#print Band.PathMotion.event
#print axioms Band.PathMotion.event
#check @Band.PathMotion.sample_law
#print axioms Band.PathMotion.sample_law
/-! ### PathRows -/

#print Band.FreshSteps
#print axioms Band.FreshSteps
#print Band.PathMotion.guess
#print axioms Band.PathMotion.guess
#print Band.PathMotion.mark
#print axioms Band.PathMotion.mark
#print Band.PathMotion.rows
#print axioms Band.PathMotion.rows
#check @Band.PathMotion.rows_steps
#print axioms Band.PathMotion.rows_steps
/-! ### PathRealize -/

#check @Band.PathMotion.realize
#print axioms Band.PathMotion.realize
/-! ### WideLists -/

#print Band.wideRegion
#print axioms Band.wideRegion
#check @Band.wide_closed
#print axioms Band.wide_closed
#check @Band.wide_nearest
#print axioms Band.wide_nearest
#check @Band.wide_apart
#print axioms Band.wide_apart
#check @Band.wide_fit
#print axioms Band.wide_fit
#check @Band.wide_fail
#print axioms Band.wide_fail
/-! ### WideCompact -/

#check @Band.wide_moment
#print axioms Band.wide_moment
#check @Band.wide_compact
#print axioms Band.wide_compact
/-! ### RegionCompact -/

#check @Band.outputs_limit
#print axioms Band.outputs_limit
#check @Band.region_closed
#print axioms Band.region_closed
#check @Band.region_moment_le
#print axioms Band.region_moment_le
#check @Band.region_compact
#print axioms Band.region_compact
/-! ### PathLimit -/

#print Band.clip
#print axioms Band.clip
#check @Band.rows_limit
#print axioms Band.rows_limit
/-! ### PathJoin -/

#print Band.stepTime
#print axioms Band.stepTime
#print Band.stepPart
#print axioms Band.stepPart
#print Band.joinPath
#print axioms Band.joinPath
#print Band.joinSchedule
#print axioms Band.joinSchedule
#check @Band.join_displacement
#print axioms Band.join_displacement
/-! ### PathVectors -/

#print Band.pathKernel
#print axioms Band.pathKernel
#check @Band.path_vectors
#print axioms Band.path_vectors
/-! ### PathExists -/

#print Band.PathMotion.Natural
#print axioms Band.PathMotion.Natural
#print Band.gaussPath
#print axioms Band.gaussPath
#print Band.gaussMotion
#print axioms Band.gaussMotion
#check @Band.pathMotion_exists
#print axioms Band.pathMotion_exists
/-! ### PathForward -/

#print Band.gridDate
#print axioms Band.gridDate
#print Band.PathMotion.Meets
#print axioms Band.PathMotion.Meets
#check @Band.region_schedule
#print axioms Band.region_schedule
#check @Band.region_costs
#print axioms Band.region_costs
#check @Band.region_prices
#print axioms Band.region_prices
/-! ### PathSplit -/

#print Band.rowLaws
#print axioms Band.rowLaws
#print Band.remains
#print axioms Band.remains
#print Band.moments
#print axioms Band.moments
#check @Band.rows_or_weights
#print axioms Band.rows_or_weights
/-! ### PathRamp -/

#print Band.climb
#print axioms Band.climb
#print Band.climbPrice
#print axioms Band.climbPrice
/-! ### PathConverse -/

#print Band.boundDate
#print axioms Band.boundDate
#print Band.boundMiss
#print axioms Band.boundMiss
#check @Band.rows_of_prices
#print axioms Band.rows_of_prices
#check @Band.region_of_prices
#print axioms Band.region_of_prices
/-! ### OneSchedule -/

#check @Band.reach_nonempty
#print axioms Band.reach_nonempty
#print Band.PathSchedule.Passes
#print axioms Band.PathSchedule.Passes
#print Band.pricedRegion
#print axioms Band.pricedRegion
#check @Band.pricedRegion_eq
#print axioms Band.pricedRegion_eq
#check @Band.one_schedule
#print axioms Band.one_schedule
#check @Band.one_sequence
#print axioms Band.one_sequence
/-! ### QueryAdaptive -/

#print Simulate.coins
#print axioms Simulate.coins
#print Simulate.Predictable
#print axioms Simulate.Predictable
#check @Simulate.coin_law
#print axioms Simulate.coin_law
#check @Simulate.exp_one
#print axioms Simulate.exp_one
#check @Simulate.Predictable.glue_eq
#print axioms Simulate.Predictable.glue_eq
#check @Simulate.exp_sum
#print axioms Simulate.exp_sum
#check @Simulate.char_sum
#print axioms Simulate.char_sum
#check @Simulate.char_const
#print axioms Simulate.char_const
#check @Simulate.law_one
#print axioms Simulate.law_one
#check @Simulate.law_two
#print axioms Simulate.law_two
/-! ### QueryTensor -/

#print Simulate.Mx
#print axioms Simulate.Mx
#print Simulate.Vc
#print axioms Simulate.Vc
#print Simulate.ten
#print axioms Simulate.ten
#check @Simulate.ten_apply
#print axioms Simulate.ten_apply
#check @Simulate.ten_add_left
#print axioms Simulate.ten_add_left
#check @Simulate.ten_add_right
#print axioms Simulate.ten_add_right
#check @Simulate.ten_sub_left
#print axioms Simulate.ten_sub_left
#check @Simulate.ten_sub_right
#print axioms Simulate.ten_sub_right
#check @Simulate.ten_smul_left
#print axioms Simulate.ten_smul_left
#check @Simulate.ten_smul_right
#print axioms Simulate.ten_smul_right
#check @Simulate.ten_zero_left
#print axioms Simulate.ten_zero_left
#check @Simulate.ten_zero_right
#print axioms Simulate.ten_zero_right
#check @Simulate.inner_ten
#print axioms Simulate.inner_ten
#check @Simulate.norm_ten
#print axioms Simulate.norm_ten
#print Simulate.unit
#print axioms Simulate.unit
#check @Simulate.sum_unit
#print axioms Simulate.sum_unit
#check @Simulate.ten_left_sum
#print axioms Simulate.ten_left_sum
#check @Simulate.ten_right_sum
#print axioms Simulate.ten_right_sum
#print Simulate.form
#print axioms Simulate.form
#check @Simulate.form_add_le
#print axioms Simulate.form_add_le
#check @Simulate.form_cont
#print axioms Simulate.form_cont
/-! ### QueryGrow -/

#print Simulate.dyad
#print axioms Simulate.dyad
#check @Simulate.dyad_apply
#print axioms Simulate.dyad_apply
#check @Simulate.dyad_cont
#print axioms Simulate.dyad_cont
#print Simulate.IsP
#print axioms Simulate.IsP
#check @Simulate.IsP.norm_sq
#print axioms Simulate.IsP.norm_sq
#check @Simulate.IsP.norm_le
#print axioms Simulate.IsP.norm_le
#check @Simulate.IsP.zero
#print axioms Simulate.IsP.zero
#check @Simulate.IsP.one
#print axioms Simulate.IsP.one
#check @Simulate.IsP.drop
#print axioms Simulate.IsP.drop
#print Simulate.grow
#print axioms Simulate.grow
#check @Simulate.grow_apply
#print axioms Simulate.grow_apply
#check @Simulate.scale
#print axioms Simulate.scale
#check @Simulate.res_zero
#print axioms Simulate.res_zero
#check @Simulate.res_orth
#print axioms Simulate.res_orth
#check @Simulate.grow_up
#print axioms Simulate.grow_up
#check @Simulate.grow_fix
#print axioms Simulate.grow_fix
#check @Simulate.grow_self
#print axioms Simulate.grow_self
#check @Simulate.grow_isP
#print axioms Simulate.grow_isP
#check @Simulate.grow_mem
#print axioms Simulate.grow_mem
#check @Simulate.grow_norm
#print axioms Simulate.grow_norm
#check @Simulate.grow_meas
#print axioms Simulate.grow_meas
#print Simulate.growAll
#print axioms Simulate.growAll
#check @Simulate.growAll_isP
#print axioms Simulate.growAll_isP
#check @Simulate.growAll_fix
#print axioms Simulate.growAll_fix
#check @Simulate.growAll_self
#print axioms Simulate.growAll_self
#check @Simulate.growAll_mem
#print axioms Simulate.growAll_mem
#check @Simulate.growAll_meas
#print axioms Simulate.growAll_meas
#check @Simulate.mx_sum
#print axioms Simulate.mx_sum
#print Simulate.act
#print axioms Simulate.act
#check @Simulate.act_apply
#print axioms Simulate.act_apply
#check @Simulate.act_ten
#print axioms Simulate.act_ten
#check @Simulate.act_ext
#print axioms Simulate.act_ext
#check @Simulate.act_act
#print axioms Simulate.act_act
#check @Simulate.act_sym
#print axioms Simulate.act_sym
#check @Simulate.act_isP
#print axioms Simulate.act_isP
#check @Simulate.ten_cont
#print axioms Simulate.ten_cont
#check @Simulate.act_cont
#print axioms Simulate.act_cont
#check @Simulate.act_dyad_left
#print axioms Simulate.act_dyad_left
#check @Simulate.act_dyad_right
#print axioms Simulate.act_dyad_right
#check @Simulate.act_sub_left
#print axioms Simulate.act_sub_left
#check @Simulate.act_sub_right
#print axioms Simulate.act_sub_right
#check @Simulate.trace_drop
#print axioms Simulate.trace_drop
/-! ### QueryPick -/

#print Simulate.marg
#print axioms Simulate.marg
#check @Simulate.inner_marg
#print axioms Simulate.inner_marg
#check @Simulate.marg_sym
#print axioms Simulate.marg_sym
#check @Simulate.marg_meas
#print axioms Simulate.marg_meas
#check @Simulate.top_vector
#print axioms Simulate.top_vector
#print Simulate.Good
#print axioms Simulate.Good
#print Simulate.cand
#print axioms Simulate.cand
#print Simulate.Hit
#print axioms Simulate.Hit
#print Simulate.pick
#print axioms Simulate.pick
#check @Simulate.pick_spec
#print axioms Simulate.pick_spec
#check @Simulate.pick_zero
#print axioms Simulate.pick_zero
#check @Simulate.pick_meas
#print axioms Simulate.pick_meas
/-! ### QueryState -/

#print Simulate.Pr
#print axioms Simulate.Pr
#print Simulate.fst₀
#print axioms Simulate.fst₀
#check @Simulate.inner_fst₀
#print axioms Simulate.inner_fst₀
#print Simulate.tilt
#print axioms Simulate.tilt
#check @Simulate.tilt_apply
#print axioms Simulate.tilt_apply
#check @Simulate.inner_tilt
#print axioms Simulate.inner_tilt
#check @Simulate.norm_tilt
#print axioms Simulate.norm_tilt
#print Simulate.St
#print axioms Simulate.St
#print Simulate.St.K
#print axioms Simulate.St.K
#print Simulate.St.q
#print axioms Simulate.St.q
#print Simulate.St.p
#print axioms Simulate.St.p
#print Simulate.St.r
#print axioms Simulate.St.r
#print Simulate.St.x
#print axioms Simulate.St.x
#print Simulate.St.j
#print axioms Simulate.St.j
#print Simulate.St.m
#print axioms Simulate.St.m
#print Simulate.St.y
#print axioms Simulate.St.y
#print Simulate.St.P
#print axioms Simulate.St.P
#print Simulate.St.rows
#print axioms Simulate.St.rows
#print Simulate.St.wp
#print axioms Simulate.St.wp
#print Simulate.St.zp
#print axioms Simulate.St.zp
#print Simulate.St.shift
#print axioms Simulate.St.shift
#print Simulate.start
#print axioms Simulate.start
#print Simulate.ask
#print axioms Simulate.ask
#print Simulate.colK
#print axioms Simulate.colK
#print Simulate.rowK
#print axioms Simulate.rowK
#print Simulate.col
#print axioms Simulate.col
#print Simulate.row
#print axioms Simulate.row
#print Simulate.fin
#print axioms Simulate.fin
#check @Simulate.ap_meas
#print axioms Simulate.ap_meas
#check @Simulate.ten_meas
#print axioms Simulate.ten_meas
#check @Simulate.dyad_meas
#print axioms Simulate.dyad_meas
#check @Simulate.update_meas
#print axioms Simulate.update_meas
#check @Simulate.K_meas
#print axioms Simulate.K_meas
#check @Simulate.q_meas
#print axioms Simulate.q_meas
#check @Simulate.p_meas
#print axioms Simulate.p_meas
#check @Simulate.r_meas
#print axioms Simulate.r_meas
#check @Simulate.tail_meas
#print axioms Simulate.tail_meas
#check @Simulate.x_meas
#print axioms Simulate.x_meas
#check @Simulate.j_meas
#print axioms Simulate.j_meas
#check @Simulate.m_meas
#print axioms Simulate.m_meas
#check @Simulate.y_meas
#print axioms Simulate.y_meas
#check @Simulate.P_meas
#print axioms Simulate.P_meas
#check @Simulate.rows_meas
#print axioms Simulate.rows_meas
#check @Simulate.wp_meas
#print axioms Simulate.wp_meas
#check @Simulate.zp_meas
#print axioms Simulate.zp_meas
#check @Simulate.shift_meas
#print axioms Simulate.shift_meas
#check @Simulate.colK_meas
#print axioms Simulate.colK_meas
#check @Simulate.rowK_meas
#print axioms Simulate.rowK_meas
#check @Simulate.col_meas
#print axioms Simulate.col_meas
#check @Simulate.row_meas
#print axioms Simulate.row_meas
#check @Simulate.fin_meas
#print axioms Simulate.fin_meas
#check @Simulate.ask_meas
#print axioms Simulate.ask_meas
/-! ### QueryInv -/

#check @Simulate.ten_map_left
#print axioms Simulate.ten_map_left
#check @Simulate.ten_map_right
#print axioms Simulate.ten_map_right
#print Simulate.reach
#print axioms Simulate.reach
#check @Simulate.reach_tilt
#print axioms Simulate.reach_tilt
#check @Simulate.reach_fst
#print axioms Simulate.reach_fst
#check @Simulate.reach_elim
#print axioms Simulate.reach_elim
#check @Simulate.reach_mono
#print axioms Simulate.reach_mono
#print Simulate.Inv
#print axioms Simulate.Inv
#check @Simulate.inner_tilt_fst
#print axioms Simulate.inner_tilt_fst
#check @Simulate.Inv.PP
#print axioms Simulate.Inv.PP
#check @Simulate.Inv.upper
#print axioms Simulate.Inv.upper
#check @Simulate.Inv.lower
#print axioms Simulate.Inv.lower
#check @Simulate.Inv.P_fix
#print axioms Simulate.Inv.P_fix
#check @Simulate.inner_rows
#print axioms Simulate.inner_rows
#check @Simulate.inner_cols
#print axioms Simulate.inner_cols
#check @Simulate.rows_range
#print axioms Simulate.rows_range
#check @Simulate.cols_range
#print axioms Simulate.cols_range
#check @Simulate.rows_small
#print axioms Simulate.rows_small
#check @Simulate.cols_small
#print axioms Simulate.cols_small
#check @Simulate.sum_right
#print axioms Simulate.sum_right
#check @Simulate.sum_left
#print axioms Simulate.sum_left
#check @Simulate.sum_both
#print axioms Simulate.sum_both
#print Simulate.phi
#print axioms Simulate.phi
#print Simulate.Step
#print axioms Simulate.Step
#check @Simulate.Step.refl
#print axioms Simulate.Step.refl
/-! ### QueryMoves -/

#check @Simulate.ask_inv
#print axioms Simulate.ask_inv
#check @Simulate.proj_drop
#print axioms Simulate.proj_drop
#check @Simulate.col_inv
#print axioms Simulate.col_inv
#check @Simulate.row_inv
#print axioms Simulate.row_inv
#check @Simulate.start_inv
#print axioms Simulate.start_inv
#check @Simulate.start_phi
#print axioms Simulate.start_phi
#check @Simulate.phi_nonneg
#print axioms Simulate.phi_nonneg
/-! ### QueryChain -/

#print Simulate.Chain
#print axioms Simulate.Chain
#check @Simulate.Chain.Kle
#print axioms Simulate.Chain.Kle
#check @Simulate.Chain.Kle'
#print axioms Simulate.Chain.Kle'
#check @Simulate.Chain.Ple
#print axioms Simulate.Chain.Ple
#check @Simulate.Chain.Ple'
#print axioms Simulate.Chain.Ple'
#check @Simulate.Chain.Knorm
#print axioms Simulate.Chain.Knorm
#check @Simulate.Chain.Pnorm
#print axioms Simulate.Chain.Pnorm
#check @Simulate.Chain.Nnorm
#print axioms Simulate.Chain.Nnorm
#check @Simulate.Chain.Dnorm
#print axioms Simulate.Chain.Dnorm
#check @Simulate.Chain.Nsum
#print axioms Simulate.Chain.Nsum
#check @Simulate.Chain.Dsum
#print axioms Simulate.Chain.Dsum
#check @Simulate.Chain.Nsym
#print axioms Simulate.Chain.Nsym
#check @Simulate.Chain.Dsym
#print axioms Simulate.Chain.Dsym
#check @Simulate.Chain.cross
#print axioms Simulate.Chain.cross
#check @Simulate.Chain.error
#print axioms Simulate.Chain.error
#check @Simulate.Chain.error_le
#print axioms Simulate.Chain.error_le
#check @Simulate.Chain.error_shift
#print axioms Simulate.Chain.error_shift
#check @Simulate.Chain.known_part
#print axioms Simulate.Chain.known_part
#check @Simulate.Chain.block
#print axioms Simulate.Chain.block
/-! ### QueryWalk -/

#print Simulate.Setup
#print axioms Simulate.Setup
#print Simulate.Setup.T
#print axioms Simulate.Setup.T
#print Simulate.Setup.tick
#print axioms Simulate.Setup.tick
#print Simulate.Setup.walk
#print axioms Simulate.Setup.walk
#check @Simulate.Setup.tick_cases
#print axioms Simulate.Setup.tick_cases
#check @Simulate.Setup.tick_inv
#print axioms Simulate.Setup.tick_inv
#check @Simulate.Setup.walk_inv
#print axioms Simulate.Setup.walk_inv
#check @Simulate.Setup.walk_step
#print axioms Simulate.Setup.walk_step
#check @Simulate.Setup.walk_fin
#print axioms Simulate.Setup.walk_fin
#check @Simulate.Setup.walk_end
#print axioms Simulate.Setup.walk_end
#check @Simulate.Setup.act_zero
#print axioms Simulate.Setup.act_zero
#check @Simulate.Setup.end_K
#print axioms Simulate.Setup.end_K
#check @Simulate.Setup.end_P
#print axioms Simulate.Setup.end_P
#check @Simulate.Setup.chain
#print axioms Simulate.Setup.chain
#check @Simulate.Setup.ask_j
#print axioms Simulate.Setup.ask_j
#check @Simulate.Setup.col_j
#print axioms Simulate.Setup.col_j
#check @Simulate.Setup.row_j
#print axioms Simulate.Setup.row_j
#check @Simulate.Setup.j_le
#print axioms Simulate.Setup.j_le
#check @Simulate.Setup.pot_le
#print axioms Simulate.Setup.pot_le
#check @Simulate.Setup.count
#print axioms Simulate.Setup.count
#print Simulate.Setup.Done
#print axioms Simulate.Setup.Done
#check @Simulate.Setup.done_tick
#print axioms Simulate.Setup.done_tick
#check @Simulate.Setup.done_walk
#print axioms Simulate.Setup.done_walk
#check @Simulate.Setup.T_lt
#print axioms Simulate.Setup.T_lt
#check @Simulate.Setup.mod_eq
#print axioms Simulate.Setup.mod_eq
#check @Simulate.Setup.tick_ask
#print axioms Simulate.Setup.tick_ask
#check @Simulate.Setup.tick_col
#print axioms Simulate.Setup.tick_col
#check @Simulate.Setup.tick_row
#print axioms Simulate.Setup.tick_row
#check @Simulate.Setup.asks
#print axioms Simulate.Setup.asks
#check @Simulate.Setup.round
#print axioms Simulate.Setup.round
#check @Simulate.Setup.done
#print axioms Simulate.Setup.done
#print Simulate.Setup.err
#print axioms Simulate.Setup.err
#print Simulate.Setup.cap
#print axioms Simulate.Setup.cap
#check @Simulate.Setup.err_le
#print axioms Simulate.Setup.err_le
#check @Simulate.Setup.err_row
#print axioms Simulate.Setup.err_row
#check @Simulate.Setup.err_col
#print axioms Simulate.Setup.err_col
#check @Simulate.Setup.walk_x
#print axioms Simulate.Setup.walk_x
#print Simulate.Setup.whole
#print axioms Simulate.Setup.whole
#check @Simulate.Setup.known_x
#print axioms Simulate.Setup.known_x
#print Simulate.Setup.reply
#print axioms Simulate.Setup.reply
#check @Simulate.Setup.walk_y
#print axioms Simulate.Setup.walk_y
#check @Simulate.Setup.answers
#print axioms Simulate.Setup.answers
#check @Simulate.Setup.walk_past
#print axioms Simulate.Setup.walk_past
#check @Simulate.Setup.tick_meas
#print axioms Simulate.Setup.tick_meas
#check @Simulate.Setup.walk_meas
#print axioms Simulate.Setup.walk_meas
/-! ### QueryRounding -/

#print Simulate.rnd
#print axioms Simulate.rnd
#check @Simulate.rnd_int
#print axioms Simulate.rnd_int
#check @Simulate.rnd_mean
#print axioms Simulate.rnd_mean
#check @Simulate.rnd_centered
#print axioms Simulate.rnd_centered
#check @Simulate.rnd_square
#print axioms Simulate.rnd_square
#check @Simulate.rnd_abs
#print axioms Simulate.rnd_abs
#print Simulate.rounds
#print axioms Simulate.rounds
#check @Simulate.rounds_one
#print axioms Simulate.rounds_one
#check @Simulate.rounds_pair
#print axioms Simulate.rounds_pair
#check @Simulate.rounds_quad
#print axioms Simulate.rounds_quad
#print Simulate.grid
#print axioms Simulate.grid
#check @Simulate.grid_diff
#print axioms Simulate.grid_diff
#check @Simulate.quad_left
#print axioms Simulate.quad_left
#check @Simulate.quad_right
#print axioms Simulate.quad_right
#check @Simulate.grid_mean
#print axioms Simulate.grid_mean
#print Simulate.pen
#print axioms Simulate.pen
#check @Simulate.pen_mean
#print axioms Simulate.pen_mean
/-! ### QueryOpnorm -/

#check @Simulate.norm_grid_mean
#print axioms Simulate.norm_grid_mean
#check @Simulate.average
#print axioms Simulate.average
#check @Simulate.grid_bound
#print axioms Simulate.grid_bound
/-! ### QueryCover -/

#check @Simulate.weight_one
#print axioms Simulate.weight_one
#check @Simulate.tsum_vec
#print axioms Simulate.tsum_vec
#check @Simulate.weights_one
#print axioms Simulate.weights_one
#check @Simulate.grid_tail
#print axioms Simulate.grid_tail
#check @Simulate.norm_tail
#print axioms Simulate.norm_tail
/-! ### QueryCouple -/

#print Simulate.Cn
#print axioms Simulate.Cn
#print Simulate.zs
#print axioms Simulate.zs
#check @Simulate.zs_meas
#print axioms Simulate.zs_meas
#check @Simulate.snd_meas
#print axioms Simulate.snd_meas
#check @Simulate.pfst_meas
#print axioms Simulate.pfst_meas
#check @Simulate.psnd_meas
#print axioms Simulate.psnd_meas
#print Simulate.join
#print axioms Simulate.join
#check @Simulate.inner_join
#print axioms Simulate.inner_join
#check @Simulate.norm_join
#print axioms Simulate.norm_join
#check @Simulate.join_meas
#print axioms Simulate.join_meas
#check @Simulate.inner_fst₀'
#print axioms Simulate.inner_fst₀'
#check @Simulate.fst_add
#print axioms Simulate.fst_add
#check @Simulate.fst_sub
#print axioms Simulate.fst_sub
#check @Simulate.fst_fst₀
#print axioms Simulate.fst_fst₀
#print Simulate.Setup.D
#print axioms Simulate.Setup.D
#print Simulate.Setup.N
#print axioms Simulate.Setup.N
#check @Simulate.Setup.tick_KP
#print axioms Simulate.Setup.tick_KP
#check @Simulate.Setup.D_past
#print axioms Simulate.Setup.D_past
#check @Simulate.Setup.N_past
#print axioms Simulate.Setup.N_past
#check @Simulate.Setup.D_meas
#print axioms Simulate.Setup.D_meas
#check @Simulate.Setup.N_meas
#print axioms Simulate.Setup.N_meas
#check @Simulate.Setup.whole_meas
#print axioms Simulate.Setup.whole_meas
#check @Simulate.Setup.D_add
#print axioms Simulate.Setup.D_add
#check @Simulate.Setup.D_sub
#print axioms Simulate.Setup.D_sub
#check @Simulate.Setup.D_sym
#print axioms Simulate.Setup.D_sym
#check @Simulate.Setup.N_sym
#print axioms Simulate.Setup.N_sym
#check @Simulate.Setup.D_idem
#print axioms Simulate.Setup.D_idem
#print Simulate.Setup.X
#print axioms Simulate.Setup.X
#print Simulate.Setup.G
#print axioms Simulate.Setup.G
#print Simulate.Setup.Sd
#print axioms Simulate.Setup.Sd
#print Simulate.Setup.seed
#print axioms Simulate.Setup.seed
#check @Simulate.Setup.X_meas
#print axioms Simulate.Setup.X_meas
#check @Simulate.Setup.z_meas
#print axioms Simulate.Setup.z_meas
#check @Simulate.Setup.G_meas
#print axioms Simulate.Setup.G_meas
#check @Simulate.Setup.seed_meas
#print axioms Simulate.Setup.seed_meas
#check @Simulate.Setup.inner_X
#print axioms Simulate.Setup.inner_X
#check @Simulate.Setup.inner_G
#print axioms Simulate.Setup.inner_G
#check @Simulate.Setup.zs_past
#print axioms Simulate.Setup.zs_past
#check @Simulate.Setup.X_law
#print axioms Simulate.Setup.X_law
#print Simulate.Setup.coef
#print axioms Simulate.Setup.coef
#check @Simulate.Setup.seed_law
#print axioms Simulate.Setup.seed_law
#check @Simulate.Setup.restore
#print axioms Simulate.Setup.restore
#print Simulate.Setup.lin
#print axioms Simulate.Setup.lin
#check @Simulate.Setup.lin_apply
#print axioms Simulate.Setup.lin_apply
#print Simulate.Setup.vr
#print axioms Simulate.Setup.vr
#check @Simulate.Setup.form_vr
#print axioms Simulate.Setup.form_vr
#check @Simulate.Setup.shift_norm
#print axioms Simulate.Setup.shift_norm
#check @Simulate.Setup.form_err
#print axioms Simulate.Setup.form_err
#check @Simulate.Setup.form_le
#print axioms Simulate.Setup.form_le
#check @Simulate.Setup.form_col
#print axioms Simulate.Setup.form_col
#check @Simulate.Setup.form_row
#print axioms Simulate.Setup.form_row
#check @Simulate.Setup.lin_meas
#print axioms Simulate.Setup.lin_meas
#check @Simulate.Setup.diff_exp
#print axioms Simulate.Setup.diff_exp
#check @Simulate.Setup.diff_pred
#print axioms Simulate.Setup.diff_pred
#check @Simulate.close
#print axioms Simulate.close
/-! ### QuerySurvey -/

#print Multi.answer
#print axioms Multi.answer
#check @Multi.answer_sum
#print axioms Multi.answer_sum
#check @Multi.answer_meas
#print axioms Multi.answer_meas
#print Multi.tell
#print axioms Multi.tell
#check @Multi.tell_ge
#print axioms Multi.tell_ge
#check @Multi.tell_lt
#print axioms Multi.tell_lt
#check @Multi.tell_meas
#print axioms Multi.tell_meas
#print Multi.Survey
#print axioms Multi.Survey
#print Multi.Survey.output
#print axioms Multi.Survey.output
#check @Multi.Survey.output_meas
#print axioms Multi.Survey.output_meas
#print Multi.Reads
#print axioms Multi.Reads
#check @Multi.reads_const
#print axioms Multi.reads_const
#check @Multi.Reads.map
#print axioms Multi.Reads.map
#print Multi.keep
#print axioms Multi.keep
#check @Multi.keep_meas
#print axioms Multi.keep_meas
#check @Multi.Reads.more
#print axioms Multi.Reads.more
#print Multi.rowAsk
#print axioms Multi.rowAsk
#print Multi.colAsk
#print axioms Multi.colAsk
#check @Multi.rowAsk_answer
#print axioms Multi.rowAsk_answer
#check @Multi.colAsk_answer
#print axioms Multi.colAsk_answer
#check @Multi.replies_read
#print axioms Multi.replies_read
#check @Multi.survey_exists
#print axioms Multi.survey_exists
/-! ### QueryProtocol -/

#print Simulate.mat
#print axioms Simulate.mat
#print Simulate.unmat
#print axioms Simulate.unmat
#check @Simulate.mat_meas
#print axioms Simulate.mat_meas
#check @Simulate.unmat_meas
#print axioms Simulate.unmat_meas
#check @Simulate.mat_sub
#print axioms Simulate.mat_sub
#check @Simulate.inner_unmat
#print axioms Simulate.inner_unmat
#check @Simulate.mat_law
#print axioms Simulate.mat_law
#print Simulate.column
#print axioms Simulate.column
#print Simulate.uncol
#print axioms Simulate.uncol
#check @Simulate.column_meas
#print axioms Simulate.column_meas
#check @Simulate.uncol_meas
#print axioms Simulate.uncol_meas
#check @Simulate.act_col
#print axioms Simulate.act_col
#check @Simulate.act_row
#print axioms Simulate.act_row
#check @Simulate.big_of
#print axioms Simulate.big_of
#print Simulate.Setup.shown
#print axioms Simulate.Setup.shown
#check @Simulate.Setup.shown_eq
#print axioms Simulate.Setup.shown_eq
#print Simulate.Setup.coin
#print axioms Simulate.Setup.coin
#print Simulate.Setup.run
#print axioms Simulate.Setup.run
#check @Simulate.Setup.run_meas
#print axioms Simulate.Setup.run_meas
#print Simulate.Setup.Right
#print axioms Simulate.Setup.Right
#check @Simulate.Setup.run_eq
#print axioms Simulate.Setup.run_eq
#print Simulate.Setup.proc
#print axioms Simulate.Setup.proc
#check @Simulate.Setup.replies_right
#print axioms Simulate.Setup.replies_right
#print Simulate.Setup.read
#print axioms Simulate.Setup.read
#check @Simulate.Setup.read_meas
#print axioms Simulate.Setup.read_meas
#check @Simulate.Setup.read_eq
#print axioms Simulate.Setup.read_eq
/-! ### QuerySimulation -/

#check @Simulate.big_meas
#print axioms Simulate.big_meas
#check @Simulate.reply_tell
#print axioms Simulate.reply_tell
#check @Simulate.params
#print axioms Simulate.params
#check @Simulate.questions_by_products
#print axioms Simulate.questions_by_products
/-! ### QueryConfined -/

#print Band.reframe
#print axioms Band.reframe
#check @Band.queries_products
#print axioms Band.queries_products
#print Band.fixSeed
#print axioms Band.fixSeed
#check @Band.queries_upper
#print axioms Band.queries_upper
#check @Band.queries_confined
#print axioms Band.queries_confined
/-! ### QueryCapacity -/

#check @Band.queries_fail
#print axioms Band.queries_fail
#check @Band.queries_lists_fail
#print axioms Band.queries_lists_fail
#check @Band.rounds_questions
#print axioms Band.rounds_questions
#check @Band.queries_succeed
#print axioms Band.queries_succeed
#check @Band.queries_lists_fit
#print axioms Band.queries_lists_fit
#print Band.IsQueryCapacity
#print axioms Band.IsQueryCapacity
#check @Band.query_capacity
#print axioms Band.query_capacity
/-! ### SmallMargin -/

#check @Band.small_margin
#print axioms Band.small_margin
/-! ### StableCapacity -/

#check @Band.search_confined
#print axioms Band.search_confined
#check @Band.stable_fail
#print axioms Band.stable_fail
#print Band.IsStableCapacity
#print axioms Band.IsStableCapacity
#check @Band.stable_capacity
#print axioms Band.stable_capacity
/-! ### StableLists -/

#check @Band.stable_lists_fit
#print axioms Band.stable_lists_fit
#check @Band.stable_lists_fail
#print axioms Band.stable_lists_fail
