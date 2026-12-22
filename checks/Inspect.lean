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
import Lean
/-! Every constant of every project module. Follow all references from them, through the
projection-access modules and Mathlib, and list the axioms that are reached. -/
open Lean

def wanted : List Name := [
  `Prices,
  `Geometry,
  `Descent,
  `Shrink,
  `Patch,
  `TameEvent,
  `RowCorrection,
  `Pursue,
  `Learn,
  `ScoreLaw,
  `HeatDrop,
  `HeatShape,
  `PriceList,
  `PriceOrder,
  `PriceTrack,
  `NextStep,
  `BandCost,
  `GaussFacts,
  `Envelope,
  `CoverMass,
  `MassLimit,
  `HeightLimit,
  `Necessity,
  `Moments,
  `RowEnergy,
  `Permute,
  `Lists,
  `Counting,
  `Survival,
  `Thinning,
  `Survivors,
  `RoundFit,
  `RoundBound,
  `RoundCount,
  `FirstMoment,
  `DirectionLaw,
  `PairBand,
  `SecondMoment,
  `SearchCapacity,
  `SearchLimit,
  `RoundFail,
  `Excess,
  `Columns,
  `Renew,
  `Stage,
  `Chain,
  `CostBound,
  `Blocks,
  `Phase,
  `Growth,
  `LearnChain,
  `SmoothStep,
  `Dims,
  `NoiseStable,
  `Nudge,
  `FullNear,
  `Move,
  `Reserve,
  `Settle,
  `Start,
  `RowRounds,
  `Bounded,
  `Compact,
  `Wide,
  `Caught,
  `Approached,
  `Dyadic,
  `PositiveMass,
  `Control,
  `SeedMix,
  `Outside,
  `Coarse,
  `Attained,
  `NearPlan,
  `FirmPlan,
  `PlanSeeds,
  `Success,
  `Cut,
  `StableBand,
  `Sway,
  `Calm,
  `Stages,
  `Partner,
  `Guide,
  `Seeded,
  `Tags,
  `CalmStart,
  `CalmRounds,
  `BandRounds,
  `Motion,
  `Records,
  `GridLimit,
  `GridPrice,
  `PriceMix,
  `ManyPrices,
  `FreePrice,
  `StepPrice,
  `FreeHeight,
  `FreeSearch,
  `RateClock,
  `TimeChange,
  `Isogauss,
  `MotionExists,
  `Caged,
  `CoarseView,
  `CoarseRows,
  `FreeCapacity,
  `Horizon,
  `GridBound,
  `ListFail,
  `ListFit,
  `StieltjesSum,
  `MatrixPrice,
  `MatrixParts,
  `PathMotion,
  `PathWalk,
  `PathRows,
  `PathRealize,
  `WideLists,
  `WideCompact,
  `RegionCompact,
  `PathLimit,
  `PathJoin,
  `PathVectors,
  `PathExists,
  `PathForward,
  `PathSplit,
  `PathRamp,
  `PathConverse,
  `OneSchedule,
  `QueryAdaptive,
  `QueryTensor,
  `QueryGrow,
  `QueryPick,
  `QueryState,
  `QueryInv,
  `QueryMoves,
  `QueryChain,
  `QueryWalk,
  `QueryRounding,
  `QueryOpnorm,
  `QueryCover,
  `QueryCouple,
  `QuerySurvey,
  `QueryProtocol,
  `QuerySimulation,
  `QueryConfined,
  `QueryCapacity,
  `SmallMargin,
  `StableCapacity,
  `StableLists]

def allowed : List Name := [`propext, `Classical.choice, `Quot.sound]

set_option maxHeartbeats 100000000 in
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut files := 0
  let mut count := 0
  let mut proofs := 0
  let mut seen : Std.HashSet Name := {}
  let mut queue : Array Name := #[]
  for i in [:mods.size] do
    let modName := mods[i]!
    if wanted.contains modName then
      files := files + 1
      let entries := env.header.moduleData[i]!.constants
      IO.println s!"MODULE {modName} {entries.size}"
      for ci in entries do
        if let .axiomInfo _ := ci then throwError "Project axiom {ci.name}"
        let some found := env.find? ci.name | throwError "Missing constant {ci.name}"
        if found.type != ci.type then throwError "Unequal types for {ci.name}"
        count := count + 1
        if ci.isTheorem then proofs := proofs + 1
        IO.println s!"CHECK {modName} {if ci.isTheorem then "proof" else "other"} {ci.name}"
        for n in ci.getUsedConstantsAsSet.toList ++ [ci.name] do
          unless seen.contains n do
            seen := seen.insert n
            queue := queue.push n
  let mut i := 0
  let mut axs : Array Name := #[]
  while h : i < queue.size do
    let some ci := env.find? queue[i] | throwError "Missing constant {queue[i]}"
    i := i + 1
    if let .axiomInfo _ := ci then
      axs := axs.push ci.name
      unless allowed.contains ci.name do throwError "Unexpected axiom {ci.name}"
    let more := match ci with
      | .inductInfo v => v.ctors
      | _ => []
    for n in ci.getUsedConstantsAsSet.toList ++ more do
      unless seen.contains n do
        seen := seen.insert n
        queue := queue.push n
  IO.println s!"AXIOMS {" ".intercalate (axs.toList.map toString).mergeSort}"
  unless files == wanted.length do
    throwError "Visited {files} project modules, expected {wanted.length}"
  IO.println s!"PASS {files} modules, {count} entries, {proofs} theorem entries, {queue.size} constants reached"
