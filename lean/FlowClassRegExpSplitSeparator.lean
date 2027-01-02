import FlowClassRegExpSplitPrefix

/-! Commit the gap before touching captures. Hitting the limit here
    suppresses the result length getter and every numbered accessor. -/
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

def captures (m : Methods S Q R) (ops : RegExpExec.Ops S) (q : Request)
    (i e n : Nat) (len : Number) : Code S Q R (Option Cursor) :=
  let k := RegExpSplit.needed q n len
  if k ≤ q.capacity then copy m ops q i e k 1 n else .blocked "capture budget"

theorem captures_iff (ok : Models sys m ops) (q i e n len) :
    Implements sys (captures m ops q i e n len) (RegExpSplit.gathers ops q i e n len) := by
  intro h out t
  dsimp only [captures,RegExpSplit.gathers]
  by_cases enough : RegExpSplit.needed q n len ≤ q.capacity
  · rw [ite_eq_left enough,ite_eq_left enough]
    exact copy_iff ok ..
  rw [ite_eq_right enough,ite_eq_right enough]
  exact Implements.blocked _

def more (m : Methods S Q R) (ops : RegExpExec.Ops S) (q : Request) (i e n : Nat) :
    Code S Q R (Option Cursor) :=
  if n = q.limit then .done (.normal none)
  else next (number m ops i Assign.lengthKey) (captures m ops q i e n)

theorem more_iff (ok : Models sys m ops) (q i e n) :
    Implements sys (more m ops q i e n) (RegExpSplit.more ops q i e n) := by
  intro h out t
  rw [more,RegExpSplit.more]
  by_cases full : n = q.limit
  · rw [ite_eq_left full,ite_eq_left full]
    exact Implements.done _
  rw [ite_eq_right full,ite_eq_right full]
  exact proceed (number_iff ok i _) (captures_iff ok q i e n)

def separator (m : Methods S Q R) (ops : RegExpExec.Ops S) (q : Request)
    (x : Cursor) (i e : Nat) : Code S Q R (Option Cursor) :=
  (append q.array x.count (RegExpSplit.gap q x)).bind fun _ => more m ops q i e (x.count+1)

theorem separator_iff (ok : Models sys m ops) (q x i e) :
    Implements sys (separator m ops q x i e) (RegExpSplit.separator ops q x i e) :=
  after_append _ _ _ (more_iff ok q i e _)

theorem limit (ok : Models sys m ops) {h} {q : Request} {x : Cursor} {t} (i e : Nat)
    (push : RegExpSplit.Appended h q.array x.count (RegExpSplit.gap q x) t)
    (stop : x.count+1 = q.limit) : Runs sys (separator m ops q x i e) h (.normal none) t :=
  (separator_iff ok ..).mpr (RegExpSplit.limit_reached push stop ops i e)

theorem length_error (ok : Models sys m ops) {h} {q : Request} {x : Cursor} {t err u} (i e : Nat)
    (push : RegExpSplit.Appended h q.array x.count (RegExpSplit.gap q x) t)
    (more : x.count+1 ≠ q.limit)
    (failed : RegExpReplace.NumberRead ops t i Assign.lengthKey (.throwValue err,u)) :
    Runs sys (separator m ops q x i e) h (.throwValue err) u :=
  (separator_iff ok ..).mpr (RegExpSplit.length_failed push more failed e)

end JsProof.Flow.SplitSchedule
