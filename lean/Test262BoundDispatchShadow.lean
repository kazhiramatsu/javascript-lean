import Test262BoundDispatchCore

/-! The projection adds Function.prototype.apply and a fresh user
function. Ordinary Set on the target shadows the inherited writable
property. Bound [[Call]] still dispatches to the original function. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundDispatch
open Objects
open BoundSurface (Store Declaration)
open Values (Datum)

def applyKey := Key.string (Assignments.ascii "apply")
def builtinApply : ObjectId := 6
def replacement : ObjectId := 7
def fn : Object := {prototype := some BoundSurface.parent}

def ready (d : Declaration) (receiver : Objects.Value) : Store :=
  let h := create d receiver
  let proto := BoundProperties.intrinsic BoundSurface.root BoundSurface.thrower
  let i := h.setNode BoundSurface.parent
    (proto.put applyKey (.data (.object builtinApply) true false true))
  let (orig,t) := i.allocate fn
  let (shadow,u) := t.allocate fn
  BoundSurface.register (BoundSurface.register u orig .ordinary) shadow .ordinary

def after (d : Declaration) (receiver : Objects.Value) : Store :=
  (ready d receiver).setNode BoundSurface.target
    (fn.put applyKey (.fresh (.object replacement)))

def Reading (h : Store) (id : ObjectId) :=
  Objects.Get BoundSurface.invoke h BoundSurface.target applyKey
    (.object BoundSurface.target) h.nodes.length (.normal (.object id),h)

def Replaced (d : Declaration) (receiver : Objects.Value) :=
  let h := ready d receiver
  let t := after d receiver
  Reading h builtinApply ∧
    Objects.Set BoundSurface.invoke h BoundSurface.target applyKey (.object replacement)
      (.object BoundSurface.target) h.nodes.length (.normal true,t) ∧
    Reading t replacement ∧ builtinApply ≠ replacement ∧
    t.extra.captured = some (binding d receiver)

theorem replaced (d : Declaration) (self : Objects.Value) : Replaced d self :=
  ⟨Objects.get_iff.mpr rfl,Objects.set_iff.mpr rfl,Objects.get_iff.mpr rfl,by decide,rfl⟩

theorem still_calls (d : Declaration) (self : Objects.Value) (xs : List Datum) :
    invoke (after d self) none xs = some (.normal .undef,after d self) :=
  direct (replaced d self).2.2.2.2 rfl xs

end JsProof.Test262.BoundDispatch
