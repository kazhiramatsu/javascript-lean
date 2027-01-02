import FlowClassOrdinaryGet
import ObjectRegExpDispatch

/-! When copying an object, internal slots take precedence over
    ordinary source and flags getters. An explicit flags argument
    suppresses the latter lookup even when no slots are present. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.PatternDispatch
open Objects
open RegExpConstructor (Ops)
open RegExpDispatch (Slots Mode Choice text)
open OrdinaryAccess (Dispatcher Dispatches)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Dispatcher S Q R} {ops : Ops S}

def read (m : Dispatcher S Q R) (ops : Ops S) (i : ObjectId) (k : Key) :=
  OrdinaryAccess.get m i k (.object i) ops.fuel

def pattern (m : Dispatcher S Q R) (ops : Ops S) (i : ObjectId) (rx : Bool) :
    Code S Q R Objects.Value :=
  match ops.original i with
  | some s => .done (.normal (text s))
  | none => if rx then read m ops i RegExpConstructor.sourceKey else .done (.normal (.object i))

theorem pattern_iff (ok : Dispatches sys m ops.getter) (i rx) :
    Implements sys (pattern m ops i rx) (RegExpConstructor.select ops i rx) := by
  intro h out t
  rw [pattern,RegExpConstructor.select]
  cases ops.original i with
  | some => exact Implements.done _
  | none =>
    cases rx
    · exact Implements.done _
    exact OrdinaryAccess.get_iff ok _ _ _ _

def flags (m : Dispatcher S Q R) (ops : Ops S) (slots : Slots) (i : ObjectId)
    (rx : Bool) (f p : Objects.Value) : Code S Q R Choice :=
  if f ≠ .undef then .done (.normal (.prepare p f))
  else if (ops.original i).isSome then
    match slots i with
    | none => .blocked "missing original flags"
    | some s => .done (.normal (.prepare p (text s)))
  else if rx then
    next (read m ops i Strings.Protocol.flags) fun v => .done (.normal (.prepare p v))
  else .done (.normal (.prepare p .undef))

theorem flags_iff (ok : Dispatches sys m ops.getter) (slots i rx f p) :
    Implements sys (flags m ops slots i rx f p) (RegExpDispatch.finish ops slots i rx f p) := by
  intro h out t
  rw [flags,RegExpDispatch.finish]
  by_cases override : f ≠ .undef
  · rw [ite_eq_left override,ite_eq_left override]
    exact Implements.done _
  rw [ite_eq_right override,ite_eq_right override]
  cases (ops.original i).isSome
  · cases rx
    · exact Implements.done _
    exact chain (OrdinaryAccess.get_iff ok i Strings.Protocol.flags _ _)
      (k := fun v => .done (.normal (Choice.prepare p v)))
      (g := fun v u => some (.normal (Choice.prepare p v),u)) (fun _ => Implements.done _)
  cases slots i
  · exact Implements.blocked _
  exact Implements.done _

def copy (m : Dispatcher S Q R) (ops : Ops S) (slots : Slots) (i : ObjectId)
    (rx : Bool) (f : Objects.Value) : Code S Q R Choice :=
  next (pattern m ops i rx) (flags m ops slots i rx f)

theorem copy_iff (ok : Dispatches sys m ops.getter) (slots i rx f) :
    Implements sys (copy m ops slots i rx f) (RegExpDispatch.copy ops slots i rx f) :=
  chain (pattern_iff (ops := ops) ok i rx) (flags_iff (ops := ops) ok slots i rx f)

end JsProof.Flow.PatternDispatch
