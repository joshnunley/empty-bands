import Prices
import Dyadic
import Drop
import Profiles
import Comparison
import Grid
import Tail
import Geometry
import Descent
import Counting
import Survival
import Capacity
import Lean
/-! Supplementary dependency diagnostic. Traverse references in declaration
bodies inside the Band namespace, including opaque theorem proofs.
Type signatures alone are not traversed as separate dependencies. -/
open Lean
namespace Routes

def localName (n : Name) : Bool :=
  (`Band).isPrefixOf n ||
    (n.toString.startsWith "_private." && n.toString.contains "Band.")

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
  [(`Band.split_minimum, [`Band.split_identity], [`Band.separated]),
   (`Band.positive_mass, [`Band.normalized_mass,`Band.survives_drop,`Band.geometric_seven,`Band.drop_loss,`Band.translate_loss,`Band.drop_below], [`Band.separated]),
   (`Band.extension_loss, [`Band.drop_height_loss,`Band.translate_loss,`Band.geometric_thirteen], [`Band.separated]),
   (`Band.finite_grid, [`Band.tail_mass,`Band.horizon,`Band.grid_upper,`Band.compare_masses,`Band.propagate,`Band.cut_comparison,`Band.initial_bound,`Band.propagate_heat,`Band.propagate_drop], [`Band.separated]),
   (`Band.tangent_bound, [`Band.tangent_gram,`Band.orthogonal], [`Band.separated]),
   (`Band.fresh_frame, [`Band.stack_gram], [`Band.separated]),
   (`Band.union_estimate, [`Band.count_trials], [`Band.separated]),
   (`Band.outer_bound, [`Band.outer_max], [`Band.separated]),
   (`Band.survival_tower, [`Band.tower_mono], [`Band.separated])]

set_option maxHeartbeats 2000000 in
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
