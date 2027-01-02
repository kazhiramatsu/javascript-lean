import FlowClassRegExpSplitLoop

/-! A zero limit permits no exec. On the empty subject there is a
    single exec with no trial offset write and no result field read. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.SplitSchedule
open Objects
open Values (Text Number)
open ObjectEffect (Code next)
open Effect (Implements)
open PatternProtocol (Models Methods)
open ReplacementSchedule (proceed get get_iff write write_iff number number_iff)
open RegExpSplit (Request Cursor)
open OrdinaryAccess (Dispatcher Dispatches)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : RegExpExec.Ops S}
variable {set : Dispatcher S Q R}

def empty (q : Request) : Option ObjectId → Code S Q R Objects.Value
  | some _ => .done (.normal (.object q.array))
  | none => finish q.array 0 RegExpSplit.emptyValue (.object q.array)

theorem empty_iff (q hit) :
    Implements sys (empty q hit) (RegExpSplit.finishEmpty q hit) := by
  cases hit with
  | none => exact finish_iff ..
  | some => exact Implements.done _

def start (m : Methods S Q R) (set : Dispatcher S Q R) (ops : RegExpExec.Ops S)
    (q : Request) (fuel : Nat) : Code S Q R Objects.Value :=
  if q.limit = 0 then .done (.normal (.object q.array))
  else if q.subject = [] then next (PatternProtocol.run m ops q.splitter []) (empty q)
  else loop m set ops q fuel ⟨0,0,0⟩

theorem start_iff (ok : Models sys m ops) (store : Dispatches sys set ops.setter) (q fuel) :
    Implements sys (start m set ops q fuel) (RegExpSplit.start ops q fuel) := by
  intro h out t
  rw [start,RegExpSplit.start]
  by_cases stop : q.limit = 0
  · rw [ite_eq_left stop,ite_eq_left stop]
    exact Implements.done _
  rw [ite_eq_right stop,ite_eq_right stop]
  by_cases nil : q.subject = []
  · rw [ite_eq_left nil,ite_eq_left nil]
    exact proceed (PatternProtocol.run_iff ok _ []) (empty_iff q)
  rw [ite_eq_right nil,ite_eq_right nil]
  exact scan_iff ok store ..

theorem zero_limit {q : Request} (stop : q.limit = 0) (h fuel) :
    Runs sys (start m set ops q fuel) h (.normal (.object q.array)) h := by
  rw [start,ite_eq_left stop]
  exact .done

end JsProof.Flow.SplitSchedule
