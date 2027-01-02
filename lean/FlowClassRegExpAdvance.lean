import FlowClassRegExpCapture

/-! RegExp string iteration. A global empty match reads lastIndex after both the lookup of 0 and its ToString. A rejected write throws TypeError. -/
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

open Values (Number)
open RegExpExec (lastKey)

def write (set : Dispatcher S Q R) (ops : RegExpExec.Ops S) (r : ObjectId)
    (v : Objects.Value) {A : Type} (a : A) : Code S Q R A :=
  next (OrdinaryAccess.set set r lastKey v (.object r) ops.fuel) fun yes =>
    if yes then .done (.normal a) else .done .typeError

theorem write_iff (ok : Dispatches sys set ops.setter) (r v) {A : Type} (a : A) :
    Implements sys (write set ops r v a)
      (fun h => Outcome.after (Objects.set ops.setter h r lastKey v (.object r) ops.fuel)
        fun yes t => some (if yes then (Objects.Completion.normal a,t) else (.typeError,t))) := by
  apply proceed (OrdinaryAccess.set_iff ok r lastKey v (.object r) ops.fuel)
  intro b
  cases b <;> exact Implements.done _

def update (set : Dispatcher S Q R) (ops : RegExpExec.Ops S) (q : Request)
    (i : ObjectId) (n : Number) :=
  write set ops q.receiver (.primitive (.number (RegExpExec.index q.subject q.unicode n))) (some i)

theorem update_iff (ok : Dispatches sys set ops.setter) (q : Request) (i n) :
    Implements sys (update set ops q i n)
      (RegExpExec.update ops q.subject q.unicode q.receiver i n) :=
  write_iff ok q.receiver _ (some i)

def advance (m : Methods S Q R) (set : Dispatcher S Q R) (ops : RegExpExec.Ops S)
    (q : Request) (i : ObjectId) (s : Text) :=
  if s.isEmpty then
    next (get m ops q.receiver lastKey) fun v =>
    next (PatternActions.number m.conversion ops.strings v) (update set ops q i)
  else .done (.normal (some i))

theorem advance_iff (ok : Models sys m ops) (store : Dispatches sys set ops.setter) (q i s) :
    Implements sys (advance m set ops q i s) (RegExpExec.advanceIfEmpty ops q i s) := by
  intro h result t
  rw [advance,RegExpExec.advanceIfEmpty]
  cases s.isEmpty with
  | false => exact Implements.done _
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl,RegExpExec.bump]
    refine proceed (get_iff ok q.receiver lastKey) ?_
    intro v
    exact proceed (PatternActions.number_iff (ops := ops.strings) ok.conversion v)
      (update_iff store q i)

end JsProof.Flow.ReplacementSchedule
