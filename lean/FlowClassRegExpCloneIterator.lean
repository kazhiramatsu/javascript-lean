import FlowClassRegExpCloneOffset

/-! Share species selection with split. MatchAll passes the observed flags
    unchanged. The original lastIndex read occurs only after construction. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.MatchAllSchedule
open Objects
open Values (Text Number)
open ObjectEffect (Code next)
open Effect (Implements)
open OrdinaryAccess (Dispatcher Dispatches)
open PatternClone (Methods Models)
open RegExpMatchAll (Matcher offset Ops)
open RegExpExec (lastKey)
open ReplacementSchedule (proceed)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : Ops S} {set : Dispatcher S Q R}

def run (m : Methods S Q R) (set : Dispatcher S Q R) (ops : Ops S) (receiver arg : Objects.Value) :
    Code S Q R RegExpMatchAll.Result :=
  match receiver with
  | .object i => PatternClone.enter m ops i arg id (finish m set ops i)
  | _ => .done .typeError

theorem run_iff (ok : Models sys m ops) (put : Dispatches sys set ops.setter) (receiver arg) :
    Implements sys (run m set ops receiver arg) (fun h => RegExpMatchAll.run ops h receiver arg) := by
  cases receiver with
  | object i =>
    exact PatternClone.enter_iff ok i arg id (finish m set ops i) (f := RegExpMatchAll.finish ops i)
      (finish_iff ok put i)
  | _ => exact Implements.done _

theorem applied (ok : Models sys m ops) (put : Dispatches sys set ops.setter) {v arg h out t} :
    Runs sys (run m set ops v arg) h out t ↔ RegExpMatchAll.Applied ops h v arg (out,t) :=
  (run_iff ok put v arg).trans RegExpMatchAll.run_iff

theorem unique (ok : Models sys m ops) (put : Dispatches sys set ops.setter)
    (left : Runs sys (run m set ops v arg) h a s)
    (right : Runs sys (run m set ops v arg) h b t) : (a,s) = (b,t) :=
  RegExpMatchAll.unique ((applied ok put).mp left) ((applied ok put).mp right)

end JsProof.Flow.MatchAllSchedule
