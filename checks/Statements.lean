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
import FreeCapacity
import Horizon
import GridBound
import ListFail
import ListFit
import SmallMargin
import StableCapacity
import StableLists
import WideLists
import WideCompact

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
