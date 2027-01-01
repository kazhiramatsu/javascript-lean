import FlowPromiseLiftRegister
import Test262PromiseLiftDispatch

/-!
A forbidden receiver fails before the lookup. A missing or noncallable
then fails before logging a call. Finally remembers its constructor and
handler before invoking then, even if this second lookup throws.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseLiftComposition
open PromiseLift
open Objects (ObjectId)
open Flow.Linear (Code effect store machine expansion fetch insist)


def enter (base : Target) (a b fn : Val) : Call :=
  if callable fn then
    match fn with
    | .object id =>
      .read fun h => .write (log h (.invoke id base.value [a,b])) <|
        if id == watch then .done (.normal (.object payload))
        else if id == voidHook then .done (.normal undef)
        else if id == thrower then .done (.throwValue (.object errorId))
        else if id == builtin then thenCall base a b
        else .blocked "unsupported then"
    | _ => .blocked "bad callable"
  else .done .typeError

theorem enter_eq (base : Target) (a b fn : Val) (h : Heap) :
    effect (enter base a b fn) h = dispatch base a b fn h := by
  cases fn with
  | object id =>
    rw [enter,dispatch]
    cases (callable (.object id)) with
    | false => rfl
    | true =>
      cases (id == watch) <;> cases (id == voidHook) <;> cases (id == thrower) <;>
        cases (id == builtin) <;> first | rfl | exact then_eq base a b _
  | _ => rfl

def send (base : Target) (a b : Val) : Call :=
  match base.value with
  | .primitive .null | .primitive .undef => .done .typeError
  | _ => Flow.ObjectEffect.next (access base.location thenKey base.value) (enter base a b)

theorem send_eq (base : Target) (a b : Val) (h : Heap) :
    effect (send base a b) h = invoke h base a b := by
  have stage (v : Val) : effect (Flow.ObjectEffect.next
      (access base.location thenKey v) (enter base a b)) h =
      resume (read h base.location thenKey v) (dispatch base a b) := by
    rw [next_eq (enter_eq base a b),access_eq]
  unfold send invoke
  cases base.value with
  | primitive p => cases p <;> first | rfl | exact stage _
  | _ => exact stage _

def wrap (base : Target) (f ctor : Val) : Call :=
  .read fun h =>
    let t := if callable f then {h with extra := {h.extra with captures := some (ctor,f)}} else h
    .write t (send base (arguments f).1 (arguments f).2)

theorem wrap_eq (base : Target) (f ctor : Val) (h : Heap) :
    effect (wrap base f ctor) h = closing base f ctor h := by
  rw [wrap,effect,effect,send_eq]; rfl

def onFinally (base : Target) (xs : List Val) : Call :=
  if isObject base.value then
    Flow.ObjectEffect.next (lookup base.location base.value) (wrap base (first xs))
  else .done .typeError

theorem finally_eq (base : Target) (xs : List Val) (h : Heap) :
    effect (onFinally base xs) h = cleanup h base xs := by
  rw [onFinally,cleanup]
  cases isObject base.value with
  | false => rfl
  | true => rw [ite_eq_left rfl,ite_eq_left rfl,next_eq (wrap_eq base _),lookup_eq]

end JsProof.Test262.PromiseLiftComposition
