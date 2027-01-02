import FlowClassMatchLogBuild

/-! Allocate the private log, the receiver and both accessor functions before constructing the argument. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatchOrder.OrderFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.Linear (machine effect sequence onBlocked resume_effect expectTrue Confirms)
open Flow.Linear.Commands (receipt)
open RegExpCursor.CursorFlow (literalFields record_effect)
open RegExpMatch.AccessFlow (check_effect path path_effect resolves)
open StringScripts (World State proto matchKey)
open StringScripts.StringFlow (Code V OutcomeCode allocate dispatch dispatch_effect fire fires)
open RegExpCoercion.CoerceFlow (native native_iff)
variable {h t : World} {l : Log} {s : Text} {c : Context} {x : Actions}
open RegExpMatch (initial borrowedBase loan)
open RegExpMatchError.ErrorFlow (inherit inherited)
open RegExpContext.ContextFlow (Plan heapCell)
open StringFlags.FlagFlow (definePlan define_effect)
open PrimitiveHome (key)
open RegExpIterator (functionPrototype)
open RegExpArray.ArrayFlow (sample sample_effect saw_iff)
variable {p : Program} {q : RegExpMatchAll.Result}

def provision (scope : StringFlags.Scope) (array : Object) : Code Context :=
  (allocate (proto functionPrototype)).bind fun fn => .read fun t =>
    .write (t.setNode 1 (array.put (key "push") (BoxedBrand.link fn))) <|
      (allocate (Arrays.build (some 1) 0 [])).bind fun log =>
      (allocate (proto 0)).bind fun i =>
      (allocate (proto functionPrototype)).bind fun m =>
      (allocate (proto functionPrototype)).bind fun f => .read fun w =>
        .write (w.setNode i (pair m f)) <|
          (convertible .undef).bind fun a =>
            .done ⟨scope,⟨log,fn⟩,i,m,f,a⟩

def populate (scope : StringFlags.Scope) : Code Context :=
  .read fun h => Flow.Linear.fetch (h.node 1) (provision scope)

theorem provisioned (r : StringFlags.Realm) :
    effect (populate r.scope) r.heap = install r := by
  rw [populate,effect,Flow.Linear.lookup,install]
  cases r.heap.node 1 with
  | none => rfl
  | some array =>
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [provision,sequence]
    dsimp only [effect,Flow.Plan.bind,allocate,Flow.Linear.emit,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,convert_effect]
    generalize convertObject _ _ = result
    rcases result with _ | ⟨i,h⟩ <;> rfl

end JsProof.Test262.RegExpMatchOrder.OrderFlow
