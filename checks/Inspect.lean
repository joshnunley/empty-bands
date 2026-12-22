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
import Mixture
import Outside
import Coarse
import Necessity
import Attained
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
import Geometry
import Descent
import Shrink
import Patch
import TameEvent
import Columns
import Renew
import RowCorrection
import Pursue
import Stage
import Chain
import CostBound
import Blocks
import Phase
import Growth
import Learn
import LearnChain
import Reserve
import Moments
import Energy
import Settle
import Start
import Dims
import RowRounds
import Success
import BandRounds
import Permute
import Lists
import Bounded
import Compact
import Smooth
import Stable
import Cut
import Horizon
import GridBound
import Partner
import Guide
import ListFail
import Seeded
import SmallMargin
import StableBand
import StableLists
import Wide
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
  `Mixture,
  `Outside,
  `Coarse,
  `Necessity,
  `Attained,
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
  `Geometry,
  `Descent,
  `Shrink,
  `Patch,
  `TameEvent,
  `Columns,
  `Renew,
  `RowCorrection,
  `Pursue,
  `Stage,
  `Chain,
  `CostBound,
  `Blocks,
  `Phase,
  `Growth,
  `Learn,
  `LearnChain,
  `Reserve,
  `Moments,
  `Energy,
  `Settle,
  `Start,
  `Dims,
  `RowRounds,
  `Success,
  `BandRounds,
  `Permute,
  `Lists,
  `Bounded,
  `Compact,
  `Smooth,
  `Stable,
  `Cut,
  `Horizon,
  `GridBound,
  `Partner,
  `Guide,
  `ListFail,
  `Seeded,
  `SmallMargin,
  `StableBand,
  `StableLists,
  `Wide]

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
