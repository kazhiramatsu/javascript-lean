import ObjectInvoke
import Test262DescriptorCopies
import Test262ArrayPrototypeIndexRead

/-!
The guarded document probe has a host-free branch. The other host
contracts expose an ordinary document, with no createElement method or
with a method returning a fresh ordinary object. The object may refuse
a new property. This does not model arbitrary DOM implementations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.DocumentFormHook
open Objects Values
open Objects.Properties (Field)
open EnumerateOwnFlag (fresh)
open Assignments (ascii)
abbrev V := Objects.Value
abbrev Memory := Heap Nat

inductive Host where
  | unbound
  | noMethod
  | form (extensible : Bool)
  deriving Repr

structure Program where
  injected : Bool
  value : Text
  key : Text
  readGetter : Bool
  deriving Repr, Lean.ToExpr

def methodKey := Key.string (ascii "createElement")
def arguments : List V := [.primitive (.text (ascii "form"))]
def form (enabled : Bool) : Object := {prototype := some 0,extensible := enabled}
def attrs :=
  (fresh.put Field.getter.key (.fresh (.object 1))).put Field.setter.key
    (.fresh (.primitive .undef))

def callable (i : ObjectId) := i == 1 || i == 3
def initial (host : Host) : Memory :=
  let doc := match host with
    | .form _ => fresh.put methodKey (.fresh (.object 3))
    | _ => fresh
  ⟨[{},fresh,doc,fresh,attrs],0⟩

def operations (enabled : Bool) : Invocation.Operations Nat :=
  ⟨⟨0,fun _ => none,fun _ s _ => s⟩,
    fun h i k x => get ArraySize.inert h i k x 3,fun _ i => callable i,
    fun h i x args => do
      guard (i == 3 && decide (x = .object 2) && decide (args = arguments))
      let (id,t) := h.allocate (form enabled)
      return (.normal (.object id),t)⟩

def methods : Host → Option Bool
  | .form enabled => some enabled
  | _ => none

def after (enabled : Bool) : Memory :=
  ((initial (.form enabled)).allocate (form enabled)).2

/- typeof on an unresolvable reference yields "undefined". Otherwise
the receiver is a non-callable object. The method lookup is evaluated
only on that second path. A successful call reads the property again. -/
def guardThenCall (host : Host) : Option (Option (ObjectId × Memory)) := do
  let doc : Option V := match host with | .unbound => none | _ => some (.object 2)
  let some x := doc | return none
  let h := initial host
  let (.normal v,t) ← get ArraySize.inert h 2 methodKey x 3 | none
  let .object method := v | return none
  if !callable method then return none
  let (.normal (.object id),z) ← Invocation.invoke (operations ((methods host).getD false))
    t x methodKey arguments | none
  return some (id,z)

theorem skips_absent : guardThenCall .unbound = some none := rfl

theorem skips_missing :
    guardThenCall .noMethod = some none ∧
    Get ArraySize.inert (initial .noMethod) 2 methodKey (.object 2) 3
      (.normal .undef,initial .noMethod) := ⟨rfl,get_iff.mpr rfl⟩

theorem creates (b : Bool) :
    let h := initial (.form b)
    guardThenCall (.form b) = some (some (5,after b)) ∧
    Get ArraySize.inert h 2 methodKey (.object 2) 3 (.normal (.object 3),h) ∧
    Invocation.Invoked (operations b) h (.object 2) methodKey arguments
      (.normal (.object 5),after b) ∧ h.node 5 = none ∧ (after b).node 5 = some (form b) :=
  ⟨rfl,get_iff.mpr rfl,Invocation.invoke_iff.mp rfl,rfl,rfl⟩

def hooks (p : Program) : Objects.Properties.Hooks Nat :=
  ⟨fun i _ args h =>
    if i == 1 && args.isEmpty then
      (.normal (.primitive (.text p.value)),{h with extra := h.extra+1})
    else (.typeError,h),fun _ i => callable i⟩

end JsProof.Test262.DocumentFormHook
