import FlowClassRegExpAdvance
import ObjectRegExpQuery

/-! Symbol.search saves lastIndex, skips SameValue writes and restores it before reading index. An abrupt exec bypasses restoration. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.QuerySchedule
open Objects
open Values (Text)
open ObjectEffect (Code next)
open Effect (Implements)
open PatternProtocol (Models Methods)
open ReplacementSchedule (proceed get get_iff write write_iff)
open RegExpExec (lastKey)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : RegExpExec.Ops S}
open RegExpExec (Request)
open OrdinaryAccess (Dispatcher Dispatches)
variable {set : Dispatcher S Q R}

def adjust (set : Dispatcher S Q R) (ops : RegExpExec.Ops S) (i : ObjectId)
    (prev target : Objects.Value) : Code S Q R Unit :=
  if prev = target then .done (.normal ()) else write set ops i target ()

theorem adjust_iff (store : Dispatches sys set ops.setter) (i prev target) :
    Implements sys (adjust set ops i prev target)
      (fun h => RegExpQuery.adjust ops h i prev target) := by
  intro h out t
  dsimp only
  rw [adjust,RegExpQuery.adjust]
  by_cases eq : prev = target
  · rw [ite_eq_left eq,ite_eq_left eq]
    exact Implements.done _
  rw [ite_eq_right eq,ite_eq_right eq]
  exact write_iff store i target ()

def result (m : Methods S Q R) (ops : RegExpExec.Ops S) : Option ObjectId →
    Code S Q R Objects.Value
  | none => .done (.normal RegExpQuery.miss)
  | some i => get m ops i RegExpUnit.indexKey

theorem result_iff (ok : Models sys m ops) (a) :
    Implements sys (result m ops a) (fun h => RegExpQuery.result ops h a) := by
  cases a with
  | none => exact Implements.done _
  | some i => exact get_iff ok i RegExpUnit.indexKey

def restore (m : Methods S Q R) (set : Dispatcher S Q R) (ops : RegExpExec.Ops S)
    (i : ObjectId) (saved : Objects.Value) (a : Option ObjectId) :=
  next (get m ops i lastKey) fun current =>
    next (adjust set ops i current saved) fun _ => result m ops a

theorem restore_iff (ok : Models sys m ops) (store : Dispatches sys set ops.setter) (i saved a) :
    Implements sys (restore m set ops i saved a) (RegExpQuery.restore ops i saved a) := by
  intro h out t
  rw [restore,RegExpQuery.restore]
  refine proceed (get_iff ok i lastKey) ?_
  intro current
  refine proceed (adjust_iff store i current saved) ?_
  exact fun _ => result_iff ok a

def search (m : Methods S Q R) (set : Dispatcher S Q R) (ops : RegExpExec.Ops S)
    (i : ObjectId) (s : Text) :=
  next (get m ops i lastKey) fun prev =>
  next (adjust set ops i prev RegExpQuery.zero) fun _ =>
    next (PatternProtocol.run m ops i s) (restore m set ops i prev)

theorem search_iff (ok : Models sys m ops) (store : Dispatches sys set ops.setter) (i s) :
    Implements sys (search m set ops i s) (RegExpQuery.search ops i s) := by
  intro h out t
  rw [search,RegExpQuery.search]
  refine proceed (get_iff ok i lastKey) ?_
  intro prev
  refine proceed (adjust_iff store i prev RegExpQuery.zero) ?_
  intro _
  exact proceed (PatternProtocol.run_iff ok i s) (restore_iff ok store i prev)

theorem no_restore {h i prev t u s e z}
    (read : Runs sys (get m ops i lastKey) h (.normal prev) t)
    (start : Runs sys (adjust set ops i prev RegExpQuery.zero) t (.normal ()) u)
    (failed : Runs sys (PatternProtocol.run m ops i s) u (.throwValue e) z) :
    Runs sys (search m set ops i s) h (.throwValue e) z :=
  Runs.bind read (Runs.bind start (Runs.bind failed .done))

def invoke (m : Methods S Q R) (set : Dispatcher S Q R) (ops : RegExpExec.Ops S)
    (receiver arg : Objects.Value) : Code S Q R Objects.Value :=
  match receiver with
  | .object i => next (PatternActions.text m.conversion ops.strings arg) (search m set ops i)
  | _ => .done .typeError

theorem invoked (ok : Models sys m ops) (store : Dispatches sys set ops.setter)
    {receiver arg h out t} :
    Runs sys (invoke m set ops receiver arg) h out t ↔
      RegExpQuery.Executed ops h receiver arg (out,t) := by
  rw [← RegExpQuery.run_iff]
  cases receiver with
  | object i =>
    rw [invoke,RegExpQuery.run]
    exact proceed (PatternActions.text_iff (ops := ops.strings) ok.conversion arg)
      (search_iff ok store i)
  | _ => exact Implements.done _

end JsProof.Flow.QuerySchedule
