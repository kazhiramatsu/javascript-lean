import FlowKeyedEachObserve

/-!
Script-level transitions consume the post-state from forEach. An
abrupt callback has a final invocation, whereas a non-callable argument
leaves the invocation log empty. The same command can check either exit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedEachComposition
open Values Objects Flow.Linear KeyedEach
open GeneratorMeta (V key flag num)
open ObjectBox (World)
open KeyedTable (Brand Binding Leaf)
open Keyed (Entry)
open KeyedGate (Trace)
variable {s t : KeyedEach.State} {h u : World} {x : String} {i : ObjectId} {v : V}
  {site : Site} {f : KeyedEach.Frame} {e : Entry} {err : Option Fault}
  {c : Call} {r : KeyedEach.History} {cmd : Command} {strict : Bool}
  {xs ys : List Command} {p : KeyedEach.Program}


def command (strict : Bool) : Command → Plan Unit
  | .regular cmd => data.lift id (KeyedTableComposition.command cmd)
  | .array b x vs => buffer b x vs
  | .fromArray x => fromArray x
  | .saveThis => modify fun s => s.put "globalObject" (.object global)
  | .receiver x => (allocated KeyedTable.object).bind fun v => modify fun s => s.put x v
  | .callback fn => modify fun s => {s with fn := some fn}
  | .counter x => modify fun s => s.setCount x 0
  | .invoke c ch => (invoke strict c).bind fun result => check result ch
  | .pop b => (array "results" .pop []).bind (assign b "result")
  | .observe a e => observe a e

theorem command_eq (strict : Bool) (cmd : Command) (s : KeyedEach.State) :
    store (command strict cmd) s = run strict s cmd := by
  cases cmd with
  | regular cmd =>
    rw [command,lift_store,KeyedTableComposition.command_eq,run]
    dsimp only [data,projection]
    cases KeyedTable.run s.store cmd <;> rfl
  | array => exact buffer_eq ..
  | fromArray => exact from_eq ..
  | invoke c ch =>
    rw [command,store_bind,invoke_eq,run]
    cases KeyedEach.invoke strict s c with
    | none => rfl
    | some r => exact check_eq ..
  | pop =>
    rw [command,run]
    apply store_on (array_eq ..)
    intro _ _;exact assign_eq ..
  | observe => exact observe_eq ..
  | _ => rfl

theorem command_iff : Trace (command strict cmd) s () t ↔ Step strict s t cmd := by
  rw [Trace,store_trace,command_eq,step_iff]

theorem checked {ch : Check} :
    Trace (command strict (.invoke c ch)) s () t ↔
      ∃ r : KeyedEach.History, Trace (invoke strict c) s (r.log,r.error) r.state ∧
        Trace (check (r.log,r.error) ch) r.state () t := by
  rw [command_iff,Step]
  exact exists_congr fun _ => and_congr invoke_iff.symm outcome_iff.symm

theorem noncallable {leaf : Leaf} (bad : c.callback = .noncallable leaf)
    (ran : Trace (invoke strict c) s (r.log,r.error) r.state) :
    r.log = [] ∧ r.error = some .typeError :=
  Invoked.noncallable bad (invoke_iff.mp ran)

theorem last_throw {m : Method} {fn : Closure} {fault : Fault}
    (ran : Trace (dispatch strict m v (some fn)) s (r.log,r.error) r.state)
    (failed : r.error = some fault) :
    ∃ before e u, r.log = before ++ [e] ∧
      Trace (action ⟨strict,m.owner,m.kind,fn,v⟩ e) u (some fault) r.state := by
  obtain ⟨before,e,u,eq,last⟩ := (dispatch_iff.mp ran).abrupt failed
  exact ⟨before,e,u,eq,called.mpr last⟩

end JsProof.Test262.KeyedEachComposition
