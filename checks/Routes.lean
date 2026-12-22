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
import Prices
import Dyadic
import PositiveMass
import Control
import SeedMix
import Outside
import Coarse
import Necessity
import Attained
import Counting
import Geometry
import Descent
import FirstMoment
import DirectionLaw
import Shrink
import Patch
import TameEvent
import RowCorrection
import Pursue
import Moments
import RowEnergy
import Horizon
import GridBound
import PairBand
import SecondMoment
import SearchCapacity
import SearchLimit
import Success
import SmallMargin
import Survival
import RoundFail
import BandRounds
import ListFail
import Wide
import StableBand
import StableCapacity
import ListFit
import StableLists
import FreeCapacity
import StepPrice
import MotionExists
import WideCompact
import RegionCompact
import QueryCapacity
import OneSchedule
import Lean
/-! Supplementary dependency diagnostic. Traverse references in declaration
bodies inside the namespaces Band, Simulate, Multi, Access and Projection, including opaque theorem proofs.
Type signatures alone are not traversed as separate dependencies. -/
open Lean
namespace Routes

def localName (n : Name) : Bool :=
  let spaces := ["Band.", "Simulate.", "Multi.", "Access.", "Projection."]
  spaces.any (n.toString.startsWith ·) ||
    (n.toString.startsWith "_private." && spaces.any (n.toString.contains ·))

partial def routes (env : Environment) (root : Name) :
    Std.HashMap Name (List Name) := Id.run do
  let mut table := (∅ : Std.HashMap Name (List Name)).insert root [root]
  let mut queue := #[root]
  let mut i := 0
  while h : i < queue.size do
    let cur := queue[i]
    i := i + 1
    let some info := env.find? cur | continue
    let some e := info.value? true | continue
    for child in e.getUsedConstants do
      if localName child && !table.contains child then
        table := table.insert child (child :: table.getD cur [])
        queue := queue.push child
  return table

def tests : List (Name × List Name × List Name) :=
  [(`Band.limitMass_ge, [`Band.survives_drop, `Band.drop_loss, `Band.heat_mass],
      [`Band.row_correction, `Band.answer_le]),
   (`Band.horizonMass_tendsto, [`Band.horizonMass_anti, `Band.answer_le_cover],
      [`Band.limitMass_ge]),
   (`Band.grid_bounds, [`Band.horizon_error, `Band.answer_below, `Band.second_moment],
      [`Band.row_correction]),
   (`Band.peak_tendsto, [`Band.horizonMass_tendsto, `Band.peak_ge], [`Band.row_correction]),
   (`Band.search_capacity, [`Band.first_moment, `Band.count_trials, `Band.second_moment_bound,
      `Band.angle_law, `Band.both_parallel], [`Band.product_capacity, `Band.row_correction]),
   (`Band.row_correction, [`Band.tame_event, `Band.fix_step, `Band.move_frame, `Band.move_error],
      [`Band.answer_le, `Band.attained]),
   (`Band.products_fail, [`Band.confined_fail, `Band.answer_le, `Band.answer_track, `Access.products_confined],
      [`Band.attained, `Band.row_correction]),
   (`Band.attained, [`Band.common_control, `Band.price_control, `Access.limit_loose,
      `Access.tighten], [`Band.row_correction]),
   (`Band.product_capacity, [`Band.products_fail, `Band.attained, `Band.row_correction,
      `Band.follow_output, `Access.products_attained], [`Band.search_capacity, `Band.limitMass_ge]),
   (`Band.small_margin, [`Band.peak_tendsto, `Band.limitMass_ge], [`Band.product_capacity]),
   (`Band.rounds_fail, [`Band.rounds_bound, `Band.alive_prob, `Band.some_near, `Band.tower_index],
      [`Band.answer_le, `Band.row_correction, `Band.attained]),
   (`Band.rounds_calm, [`Band.phase_prob, `Band.chain_frame, `Band.learn_chain, `Band.learn_redo,
      `Band.Learn.procedure, `Band.loss_le, `Band.Stages.calm, `Band.phase_move],
      [`Band.row_correction, `Band.attained]),
   (`Band.products_calm, [`Band.plan_run, `Band.firm_uniform, `Access.plan_exists],
      [`Band.next_calm, `Band.row_correction, `Access.products_attained]),
   (`Band.starts_aims, [`Band.products_calm, `Band.correct_steady, `Band.patch_all,
      `Band.fixed_typical], [`Band.next_calm, `Band.attained]),
   (`Band.rounds_suffice, [`Band.rounds_calm, `Band.starts_aims, `Band.products_calm,
      `Band.few_hits, `Band.attained], [`Band.row_correction, `Band.rounds_fail]),
   (`Band.both_restrictions, [`Band.rounds_suffice, `Band.stable_of_steady],
      [`Band.product_capacity, `Band.row_correction]),
   (`Band.lists_fit, [`Band.rounds_calm, `Band.starts_aims, `Band.partner_fixed,
      `Band.exists_guides, `Band.exists_lists, `Band.perm_cost, `Access.empirical_ae],
      [`Band.row_correction, `Band.attained]),
   (`Band.lists_fail, [`Band.limit_coupling, `Band.confined_lists, `Access.products_confined],
      [`Band.row_correction, `Band.lists_fit]),
   (`Band.lists_rounds, [`Band.rounds_bound, `Band.Winf_rows_iff],
      [`Band.row_correction, `Band.lists_fit]),
   (`Band.search_fit, [`Band.row_correction, `Band.exists_lists, `Band.perm_cost],
      [`Access.products_attained, `Band.lists_fit]),
   (`Band.search_apart, [`Band.limit_coupling],
      [`Band.row_correction, `Access.products_confined]),
   (`Band.stable_correction, [`Band.runs_close, `Band.fix_dist, `Band.blur_law, `Band.tame_event],
      [`Band.attained, `Access.products_attained]),
   (`Band.stable_capacity, [`Band.both_restrictions, `Band.confined_fail, `Access.stable_confined],
      [`Access.products_confined]),
   (`Simulate.questions_by_products, [`Simulate.close, `Simulate.Setup.read_eq, `Simulate.reply_tell,
      `Simulate.Setup.X_law], [`Access.products_upper]),
   (`Band.queries_confined, [`Band.queries_products, `Simulate.questions_by_products, `Access.products_upper,
      `Band.W2_frame], [`Access.products_confined, `Access.stable_confined]),
   (`Band.query_capacity, [`Band.queries_confined, `Band.confined_fail, `Band.both_restrictions,
      `Multi.survey_exists], [`Band.product_capacity, `Access.stable_confined]),
   (`Band.queries_lists_fail, [`Band.queries_confined, `Band.confined_lists, `Band.limit_coupling],
      [`Band.lists_fail, `Band.row_correction]),
   (`Band.queries_lists_fit, [`Band.lists_both, `Multi.survey_exists], [`Band.queries_confined]),
   (`Band.region_stable, [`Band.products_calm, `Band.stable_of_steady],
      [`Access.products_confined, `Band.next_calm]),
   (`Band.stable_lists_fail, [`Band.confined_lists, `Band.limit_coupling, `Access.stable_confined],
      [`Band.row_correction, `Access.products_confined]),
   (`Band.Motion.free_price, [`Band.Motion.many_prices, `Band.Motion.follow, `Band.harmonic_mean,
      `Band.separated], [`Band.price_control, `Band.row_correction]),
   (`Band.Motion.free_capacity, [`Band.Motion.free_price, `Band.row_correction,
      `Band.Motion.cost_combine, `Band.Motion.trapped, `Band.approached, `Band.Motion.search_sched],
      [`Band.first_moment, `Access.products_confined]),
   (`Band.Motion.trapped, [`Band.caught, `Band.Motion.search_iff_scheds, `Projection.Law.possible_laws_sure,
      `Projection.Gibbs.pressure_sure], [`Band.row_correction]),
   (`Band.approached, [`Projection.Law.trimming_frames, `Projection.Law.possible_laws_sure],
      [`Band.row_correction, `Band.caught]),
   (`Band.wide_fail, [`Band.search_apart, `Band.caught], [`Band.row_correction]),
   (`Band.wide_fit, [`Band.approached, `Band.search_fit], [`Access.products_attained]),
   (`Band.wide_nearest, [`Band.wide_closed, `Band.limit_coupling], [`Band.caught]),
   (`Band.wide_compact, [`Band.wide_closed, `Band.wide_moment], [`Band.caught]),
   (`Band.outputs_limit, [`Band.rows_converge, `Band.near_of_rows, `Band.exists_times, `Band.cos_run,
      `Access.limit_loose, `Access.tighten], [`Access.stable_confined, `Access.products_confined]),
   (`Band.region_compact, [`Band.region_closed, `Band.region_moment_le, `Band.outputs_limit],
      [`Band.wide_closed, `Access.stable_confined]),
   (`Band.pricedRegion_eq, [`Band.region_prices, `Band.region_of_prices, `Band.pathMotion_exists],
      [`Band.region_compact, `Access.products_confined, `Access.stable_confined]),
   (`Band.region_prices, [`Band.join_displacement, `Band.schedule_limit, `Band.rows_limit,
      `Band.PathMotion.realize, `Band.PathMotion.cost_le], [`Band.rows_or_weights]),
   (`Band.region_of_prices, [`Band.rows_or_weights, `Band.climbPrice_cost, `Band.climbPrice_budget,
      `Band.near_of_rows], [`Band.join_displacement, `Band.rows_limit]),
   (`Band.Motion.free_iff_steps, [`Band.Motion.cost_mono, `Band.remaining_concave],
      [`Band.Motion.free_price]),
   (`Band.motion_exists, [`Band.exists_isogauss, `Band.wave_sum], [`Band.Motion.free_price]),
   (`Band.fresh_frame, [`Band.stack_gram], [`Band.product_capacity]),
   (`Band.survival_tower, [`Band.tower_mono], [`Band.product_capacity])]

set_option maxHeartbeats 20000000 in
run_cmd do
  let env ← getEnv
  for (root,yes,no) in tests do
    unless env.contains root do throwError "Unknown root {root}"
    let t := routes env root
    logInfo m!"{root} reaches {t.size} project constants including itself"
    for n in yes ++ no do
      unless env.contains n do throwError "Unknown declaration {n}"
      unless t.contains n == yes.contains n do throwError "Dependency mismatch {root} -> {n}"
      match t[n]? with
      | some path => logInfo m!"    {String.intercalate " -> " (path.reverse.map fun x => x.toString)}"
      | none => logInfo m!"    NO ROUTE to {n}"
  logInfo "Proof dependency routes passed."
end Routes
