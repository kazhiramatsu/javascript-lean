import FlowClassMatchSnapshotEntry
import FlowClassExecMonitor

/-! A fresh arguments object is allocated before counting the call and retaining its reference. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatchSnapshot.SnapshotFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Linear (machine effect sequence isolate expectTrue Confirms)
open RegExpContext.ContextFlow (Plan heapCell allocate_effect)
open RegExpMatch (Site Literal regular literalId)
open RegExpMatch.SpeciesFlow (Handler Handles startWith start_with register register_effect
  record record_result set_effect snapshot SetsUp Returned returned_iff)
open RegExpMatchAll (Matcher)
open StringScripts (World)
open StringScripts.StringFlow (Code V allocate tick tick_effect)
open RegExpExec (lastKey)
open RegExpMatchReject (put)
variable {p : Program} {x : Literal} {b : Body} {h t : World} {d : Datum}
  {a : Action} {q : RegExpMatchAll.Result}

def literal (x : Literal) : Code Matcher :=
  .read fun h =>
    (isolate ⟨h,{}⟩ (RegExpContext.ContextFlow.allocate x.flags)).bind fun pair =>
      .write pair.2.heap (.done ⟨pair.1,some x.pattern.source,some x.flags⟩)

theorem literal_effect (x h) :
    effect (literal x) h =
      let pair := StringFlags.create ⟨h,{}⟩ x.flags
      some (Matcher.mk pair.1 (some x.pattern.source) (some x.flags),pair.2.heap) := by
  rw [literal,effect,sequence,Flow.Linear.isolate_eq,allocate_effect]
  rfl

def body : Handler Body := fun b _ args =>
  (allocate (Arguments.visible 0 args)).bind fun i =>
  (tick (some b.slots.count)).bind fun _ => .read fun t =>
    .write {t with extra.locals := ⟨b.slots.args,.object i,false⟩ :: t.extra.locals}
      ((literal b.returned).bind fun m => .done (.normal m))

theorem handles : Handles body invoke := by
  intro b self args h out t
  rw [Flow.Linear.runs_iff]
  suffices effect (body b self args) h = invoke b h self args by rw [this]
  rw [body,sequence,show effect (allocate (Arguments.visible 0 args)) h =
    some (h.allocate (Arguments.visible 0 args)) from rfl]
  dsimp only [invoke,Option.bind_eq_bind,Option.bind_some]
  rw [sequence,tick_effect]
  generalize StringScripts.bump _ _ = result
  cases result with
  | none => rfl
  | some u =>
    dsimp only [Option.map_some,Flow.Linear.Commands.receipt,Option.bind_eq_bind,Option.bind_some]
    rw [effect,effect,sequence,literal_effect]
    rfl

end JsProof.Test262.RegExpMatchSnapshot.SnapshotFlow
