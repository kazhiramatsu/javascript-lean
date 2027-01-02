import FlowClassRegExpAdvance

/-! One RegExp execution request covers single, repeated and exhausted matches. Only active global successes require Get(result,0) and ToString. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.ReplacementSchedule
open Objects
open Values (Text)
open ObjectEffect (Code next)
open Effect (Implements)
open PatternProtocol (Models Methods)
open RegExpReplace (Capture Captures Material)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : RegExpExec.Ops S}
open RegExpExec (Request)
open OrdinaryAccess (Dispatcher Dispatches)
variable {set : Dispatcher S Q R}

open RegExpExec (Phase)

def finish (m : Methods S Q R) (set : Dispatcher S Q R) (ops : RegExpExec.Ops S)
    (q : Request) : Option ObjectId → Code S Q R (Option ObjectId)
  | none => .done (.normal none)
  | some i =>
    if q.global then next (get m ops i RegExpExec.zeroKey) fun v =>
      next (PatternActions.text m.conversion ops.strings v) (advance m set ops q i)
    else .done (.normal (some i))

theorem finish_iff (ok : Models sys m ops) (store : Dispatches sys set ops.setter) (q i) :
    Implements sys (finish m set ops q i) (RegExpExec.finish ops q i) := by
  cases i with
  | none => exact Implements.done _
  | some i =>
    intro h out t
    rw [finish,RegExpExec.finish]
    cases q.global with
    | false => exact Implements.done _
    | true =>
      rw [ite_eq_left rfl,ite_eq_left rfl]
      refine proceed (get_iff ok i RegExpExec.zeroKey) ?_
      intro v
      exact proceed (PatternActions.text_iff (ops := ops.strings) ok.conversion v)
        (advance_iff ok store q i)

def request (m : Methods S Q R) (set : Dispatcher S Q R) (ops : RegExpExec.Ops S)
    (q : Request) : Phase → Code S Q R (Option ObjectId)
  | .active => next (PatternProtocol.run m ops q.receiver q.subject) (finish m set ops q)
  | .afterSingle | .completed => .done (.normal none)

theorem request_iff (ok : Models sys m ops) (store : Dispatches sys set ops.setter) (q phase) :
    Implements sys (request m set ops q phase) (fun h => RegExpExec.request ops q h phase) := by
  cases phase with
  | afterSingle | completed => exact Implements.done _
  | active => exact proceed (PatternProtocol.run_iff ok q.receiver q.subject) (finish_iff ok store q)

theorem requested (ok : Models sys m ops) (store : Dispatches sys set ops.setter) {h q phase out t} :
    Runs sys (request m set ops q phase) h out t ↔ RegExpExec.Requested ops q h phase (out,t) :=
  (request_iff ok store q phase).trans RegExpExec.request_iff

end JsProof.Flow.ReplacementSchedule
