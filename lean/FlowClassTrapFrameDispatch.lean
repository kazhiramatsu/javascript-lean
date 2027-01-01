import FlowClassTrapFrameRun
import FlowClassTrapFrameRoute

/-! An ordinary prototype attachment has no trap event. A trap on an
    inherited assignment observes both target and original receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.ProxyCall.TrapFlow
open Objects
open GeneratorMeta (V Store key flag num)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)

open Flow.Linear.Gate (allow found)

def attachChild (x y : String) : Code Unit :=
  .read fun s => fetch (s.idOf x) fun i => fetch (s.data i) fun o =>
  (direct y).bind fun _ =>
  insist (o.extensible || o.prototype == some s.proxy) <|
  .write (s.replace i {o with prototype := some s.proxy}) (.done ())

theorem attach_effect (x y s) :
    effect (attachChild x y) s = (attach s x y).map receipt := by
  rw [attachChild,effect,attach]
  apply found
  intro i
  apply found
  intro o
  apply Flow.Linear.Gate.after (direct_read y s)
  intro _
  apply allow
  intro _
  rfl

def issue (trap : Trap) (req : Request) : Code Answer :=
  .read fun s => match attachment s req with
  | some (x,y) => fetch (s.idOf x) fun i =>
    (attachChild x y).bind fun _ => .done (.object i,[])
  | none => (select req).bind (invokeTrap trap)

theorem issue_effect (trap req s) :
    effect (issue trap req) s = (dispatch ⟨trap,s⟩ req).map pack := by
  rw [issue,effect,dispatch]
  dsimp only
  cases attachment s req with
  | none =>
    rw [sequence,route_read]
    cases route s req with
    | none => rfl
    | some op => exact invoke_effect ..
  | some p =>
    obtain ⟨x,y⟩ := p
    dsimp only
    cases s.idOf x with
    | none => rfl
    | some i =>
      dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
      rw [sequence,attach_effect]
      cases attach s x y <;> rfl

theorem issued {trap req s v es t} :
    Flow.Runs machine (issue trap req) s (v,es) t ↔
      Dispatched ⟨trap,s⟩ req (v,es,t) := by
  rw [Flow.Linear.runs_iff,issue_effect,← dispatch_iff]
  cases dispatch ⟨trap,s⟩ req with
  | none => constructor <;> intro no <;> cases no
  | some p =>
    obtain ⟨a,xs,r⟩ := p
    constructor <;> intro ok <;> cases ok <;> rfl

theorem child_receives {s : StoreState} {trap x i k o} {link : Link} {a : Term} {v z es t}
    (binding : s.idOf x = some i) (child : i ≠ s.proxy) (slot : s.data i = some o)
    (parent : o.prototype = some s.proxy) (hole : o.own k = none)
    (prop : link.resolve s = some k) (rhs : (topLevel s).evaluate a = some v)
    (trace : Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (issue trap (.write x link a)) s)
      (Flow.VM.start (.done (z,es)) t)) :
    es.head? = some (.call .set (.object s.handler)
      [.object s.target,fromKey k,v,.object i]) :=
  (issued.mp (Flow.VM.execution_iff.mp trace)).inherited_write binding child slot parent hole prop rhs

end JsProof.Test262.ProxyCall.TrapFlow
