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
import Geometry
import Descent
import Shrink
import Patch
import TameEvent
import RowCorrection
import SmoothStep
import Pursue
import Moments
import RowEnergy
import Dims
import NoiseStable
import Nudge
import NearPlan
import FirmPlan
import PlanSeeds
import Counting
import FirstMoment
import DirectionLaw
import PairBand
import SecondMoment
import SearchCapacity
import SearchLimit
import Success
import Cut
import StableBand
import Sway
import Excess
import Columns
import Renew
import Stage
import FullNear
import Chain
import CostBound
import Blocks
import Survival
import Phase
import Calm
import Thinning
import Survivors
import RoundFit
import RoundBound
import RoundCount
import RoundFail
import Growth
import Learn
import LearnChain
import Move
import Reserve
import Settle
import Start
import RowRounds
import Stages
import Permute
import Lists
import Partner
import Guide
import Bounded
import Seeded
import Tags
import CalmStart
import CalmRounds
import BandRounds
import Compact
import Motion
import Records
import GridLimit
import GridPrice
import PriceMix
import ManyPrices
import FreePrice
import FreeHeight
import Wide
import FreeSearch
import FreeCapacity
import Horizon
import GridBound
import Isogauss
import ListFail
import ListFit
import MotionExists
import SmallMargin
import StableCapacity
import StableLists
import StepPrice
import Lean
/-! Every constant of every project module. Follow all references from them, through the
projection-access modules and Mathlib, and list the axioms that are reached. -/
open Lean

def wanted : List Name := [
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
  `Prices,
  `Dyadic,
  `PositiveMass,
  `Control,
  `SeedMix,
  `Outside,
  `Coarse,
  `Necessity,
  `Attained,
  `Geometry,
  `Descent,
  `Shrink,
  `Patch,
  `TameEvent,
  `RowCorrection,
  `SmoothStep,
  `Pursue,
  `Moments,
  `RowEnergy,
  `Dims,
  `NoiseStable,
  `Nudge,
  `NearPlan,
  `FirmPlan,
  `PlanSeeds,
  `Counting,
  `FirstMoment,
  `DirectionLaw,
  `PairBand,
  `SecondMoment,
  `SearchCapacity,
  `SearchLimit,
  `Success,
  `Cut,
  `StableBand,
  `Sway,
  `Excess,
  `Columns,
  `Renew,
  `Stage,
  `FullNear,
  `Chain,
  `CostBound,
  `Blocks,
  `Survival,
  `Phase,
  `Calm,
  `Thinning,
  `Survivors,
  `RoundFit,
  `RoundBound,
  `RoundCount,
  `RoundFail,
  `Growth,
  `Learn,
  `LearnChain,
  `Move,
  `Reserve,
  `Settle,
  `Start,
  `RowRounds,
  `Stages,
  `Permute,
  `Lists,
  `Partner,
  `Guide,
  `Bounded,
  `Seeded,
  `Tags,
  `CalmStart,
  `CalmRounds,
  `BandRounds,
  `Compact,
  `Motion,
  `Records,
  `GridLimit,
  `GridPrice,
  `PriceMix,
  `ManyPrices,
  `FreePrice,
  `FreeHeight,
  `Wide,
  `FreeSearch,
  `FreeCapacity,
  `Horizon,
  `GridBound,
  `Isogauss,
  `ListFail,
  `ListFit,
  `MotionExists,
  `SmallMargin,
  `StableCapacity,
  `StableLists,
  `StepPrice]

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
