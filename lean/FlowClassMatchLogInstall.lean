import FlowClassMatchLogRealm

/-! Attach a counter to the prototype first. Install the receiver and argument with precisely that callback table. -/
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

def prepare (x : Actions) : Plan Context :=
  inherit.bind fun _ =>
  (definePlan StringFlags.prototype matchKey (poison x.prototype)).bind fun _ =>
  .read fun r => heapCell.embed (populate r.scope)

theorem populated (r : StringFlags.Realm) :
    effect (heapCell.embed (populate r.scope)) r =
      (install r).map (fun p => (p.1,{r with heap := p.2})) := by
  rw [Flow.Linear.Cell.embedded]
  dsimp only [heapCell]
  rw [provisioned]

theorem prepare_iff :
    (∃ r, Runs machine (prepare x) initial c r ∧ r.heap = h) ↔ setup x = some (c,h) := by
  rw [setup]
  have init : ∀ r, Runs machine (prepare x) initial c r ↔
      (do
        let prev ← StringFlags.define borrowedBase StringFlags.prototype matchKey (poison x.prototype)
        let (ctx,t) ← install prev
        return (ctx,{prev with heap := t})) = some (c,r) := by
    intro r
    rw [Flow.Linear.runs_iff,prepare,sequence,inherited]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,define_effect]
    generalize StringFlags.define _ _ _ _ = updated
    cases updated with
    | none => exact Iff.rfl
    | some u =>
      dsimp only [Option.map_some,receipt,Option.bind_eq_bind,Option.bind_some]
      rw [effect,populated]
      rcases install u with _ | ⟨_,_⟩ <;> exact Iff.rfl
  constructor
  · rintro ⟨r,run,rfl⟩
    obtain ⟨u,made,rest⟩ := Assign.bind_some_iff.mp ((init _).mp run)
    obtain ⟨⟨_,_⟩,hit,last⟩ := Assign.bind_some_iff.mp rest
    cases last
    rw [made]; exact hit
  intro ok
  obtain ⟨u,made,rest⟩ := Assign.bind_some_iff.mp ok
  refine ⟨{u with heap := h},(init _).mpr ?_,rfl⟩
  rw [made,Option.bind_eq_bind,Option.bind_some,rest]
  rfl

end JsProof.Test262.RegExpMatchOrder.OrderFlow
