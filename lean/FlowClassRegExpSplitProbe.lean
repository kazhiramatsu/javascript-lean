import FlowClassRegExpSplitSeparator

/-! For each candidate offset, first perform the strict cursor write,
    then resolve and call exec afresh. Only a non-null result triggers
    a lastIndex read. Stationary hits and misses share cursor advancement. -/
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

def consume (m : Methods S Q R) (ops : RegExpExec.Ops S) (q : Request) (x : Cursor)
    (i : Nat) (n : Number) : Code S Q R (Option Cursor) :=
  let e := RegExpSplit.stopAt q n
  if e = x.prev then .done (.normal (some (RegExpSplit.skip q x)))
  else separator m ops q x i e

theorem consume_iff (ok : Models sys m ops) (q x i n) :
    Implements sys (consume m ops q x i n) (RegExpSplit.consume ops q x i n) := by
  intro h out t
  dsimp only [consume,RegExpSplit.consume]
  by_cases same : RegExpSplit.stopAt q n = x.prev
  · rw [ite_eq_left same,ite_eq_left same]
    exact Implements.done _
  rw [ite_eq_right same,ite_eq_right same]
  exact separator_iff ok ..

def accept (m : Methods S Q R) (ops : RegExpExec.Ops S) (q : Request) (x : Cursor) :
    Option ObjectId → Code S Q R (Option Cursor)
  | none => .done (.normal (some (RegExpSplit.skip q x)))
  | some i => next (number m ops q.splitter RegExpExec.lastKey) (consume m ops q x i)

theorem accept_iff (ok : Models sys m ops) (q x a) :
    Implements sys (accept m ops q x a) (RegExpSplit.accept ops q x a) := by
  cases a with
  | none => exact Implements.done _
  | some i => exact proceed (number_iff ok _ _) (consume_iff ok q x i)

def probe (m : Methods S Q R) (set : Dispatcher S Q R) (ops : RegExpExec.Ops S)
    (q : Request) (x : Cursor) : Code S Q R (Option Cursor) :=
  next (write set ops q.splitter (RegExpSplit.cursorValue x) ()) fun _ =>
    next (PatternProtocol.run m ops q.splitter q.subject) (accept m ops q x)

theorem probe_iff (ok : Models sys m ops) (store : Dispatches sys set ops.setter) (q x) :
    Implements sys (probe m set ops q x) (RegExpSplit.probe ops q x) := by
  intro h out t
  rw [probe,RegExpSplit.probe]
  refine proceed (write_iff store _ _ ()) ?_
  intro _
  exact proceed (PatternProtocol.run_iff ok _ _) (accept_iff ok q x)

theorem probe_trace (ok : Models sys m ops) (store : Dispatches sys set ops.setter)
    {q x h answer t} :
    Runs sys (probe m set ops q x) h answer t ↔ RegExpSplit.Probe ops q x h (answer,t) :=
  (probe_iff ok store q x).trans RegExpSplit.probe_iff

end JsProof.Flow.SplitSchedule
