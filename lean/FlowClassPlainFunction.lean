import FlowClassPlainExact
import FlowClassScriptFunctionCell
import FlowClassStringPatternPairClosure

/-! The function and its prototype occupy two consecutive fresh cells.
    An immediate function allocates one cell and then runs its return body. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringReplacePlain.PlainFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms)
open StringScripts (World State operations)
open StringScripts.StringFlow (Code V OutcomeCode)
open RegExpMatch.AccessFlow (checked check_effect resolves path path_effect)
open StringPatternBorrow (Frame initial)
open StringPatternOrder (receiver)
open RegExpIterator (globalId)
open PrimitiveHome (key)

def make (name : String) : Code ObjectId :=
  .read fun h =>
    (StringScripts.StringFlow.allocate (node name h.nodes.length)).bind fun i =>
      (StringScripts.StringFlow.allocate (parent i)).bind fun _ => .done i

theorem make_iff {h name i t} :
    Runs machine (make name) h i t ↔ Allocated h name i t := by
  rw [Flow.Linear.runs_iff,allocated_iff]
  change some (allocate h name) = some (i,t) ↔ _
  rw [Option.some.injEq]

def iife (d : Datum) : Code V :=
  (StringPatternPair.PairFlow.immediate .allocate d).bind fun v => .done (.primitive v)

theorem iife_iff {d h v t} :
    Runs machine (iife d) h v t ↔ Immediate h d v t := by
  rw [Flow.Linear.runs_iff,immediate_iff]
  change some (immediate h d) = some (v,t) ↔ _
  rw [Option.some.injEq]

theorem initial_global : initial.node globalId = some global := rfl

theorem global_after {name i h}
    (created : Runs machine (make name) initial i h) :
    h.node globalId = some global :=
  (preserves (make_iff.mp created)).2 _ _ initial_global

end JsProof.Test262.StringReplacePlain.PlainFlow
