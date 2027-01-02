import FlowKeyedEachBody
import FlowCallbackReceiver

/-!
An arrow captures the global this. An ordinary callback binds its
receiver under the script's mode. The live scan has an exact history
and a maximum cost of 64, including the terminating scan when normal.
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


def enter (site : Site) (e : Entry) : Plan KeyedEach.Frame :=
  if site.fn.params = .arrow then .done (frame site e (.object global))
  else heap.lift (frame site e)
    (JsProof.Flow.CallbackReceiver.bind noBox global site.strict site.receiver)

theorem enter_eq (site : Site) (e : Entry) (s : KeyedEach.State) :
    effect (enter site e) s = KeyedEach.enter site s e := by
  unfold enter KeyedEach.enter
  split
  · rfl
  · rw [lift_eq,JsProof.Flow.CallbackReceiver.bind_eq]
    dsimp only [heap,projection]
    cases ArrayCallback.bindThis noBox global site.strict s.heap site.receiver <;> rfl

theorem enter_iff : Trace (enter site e) s f t ↔ Entered site s e f t := by
  rw [Trace,trace_iff,enter_eq,KeyedEach.enter_iff]

def action (site : Site) : KeyedWalk.Handler KeyedEach.State Fault :=
  fun e => (enter site e).bind fun f => body f site.fn.body

theorem models_action (site : Site) : KeyedWalk.Models (action site) (KeyedEach.action site) := by
  intro e s
  rw [action,JsProof.Flow.Linear.sequence,enter_eq,KeyedEach.action]
  apply continue_eq;rintro ⟨f,t⟩;exact body_eq ..

theorem called : Trace (action site e) s err t ↔ Called site s e err t := by
  rw [Trace,trace_iff,models_action,action_iff]

abbrev Result := KeyedWalk.Result Fault

def dispatch (strict : Bool) (m : Method) (v : V) : Option Closure → Plan Result
  | none => .done ([],some .typeError)
  | some fn =>
    let site : Site := ⟨strict,m.owner,m.kind,fn,v⟩
    KeyedWalk.walk (read site) (action site) budget 0

theorem dispatch_eq (strict : Bool) (m : Method) (v : V) (fn : Option Closure)
    (s : KeyedEach.State) :
    effect (dispatch strict m v fn) s = (KeyedEach.dispatch strict s m v fn).map KeyedWalk.unpack := by
  cases fn with
  | none => rfl
  | some f => exact KeyedWalk.walk_eq (models_action ⟨strict,m.owner,m.kind,f,v⟩) ..

theorem dispatch_iff {m : Method} {fn : Option Closure} :
    Trace (dispatch strict m v fn) s (r.log,r.error) r.state ↔ Dispatched strict s m v r fn := by
  cases fn with
  | some f => exact KeyedWalk.walk_iff (models_action ⟨strict,m.owner,m.kind,f,v⟩)
  | none =>
    cases r
    rw [Trace,trace_iff,dispatch,effect,Dispatched]
    constructor <;> intro eq <;> cases eq <;> rfl

end JsProof.Test262.KeyedEachComposition
