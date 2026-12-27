import Test262StringCallbackRealm

/-! Distinguish a thrown callback from a successful callback returning
an object. The latter allocates an own toString method. ToPrimitive
can invoke it, throw, or receive a fresh primitive symbol, whose
abstract ToString conversion raises TypeError. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringCallback
open Objects
open Values (Text)
open StringScripts (World State proto)
open Strings.Functional (Applied)

inductive Behavior where
  | raise
  | convertError
  | symbol
  | fixed (s : Text)
  deriving Repr, Lean.ToExpr

def method (failure : Bool) : StringScripts.Body :=
  ⟨none,if failure then .raise else .give (.atom (.symbol none))⟩

def returned (h : World) (failure : Bool) : World :=
  let (i,t) := h.allocate (proto 0)
  let (j,u) := t.allocate {}
  let obj := proto 0 [(Conversion.toStringKey,.fresh (.object j))]
  let v := u.setNode i obj
  {v with extra.bodies := (j,method failure) :: v.extra.bodies}

def Behavior.call (b : Behavior) : Callback := fun h _ =>
  match b with
  | .raise => some (StringScripts.raiseError h)
  | .convertError => some (.normal (.object h.nodes.length),returned h true)
  | .symbol => some (.normal (.object h.nodes.length),returned h false)
  | .fixed s => some (.normal (.primitive (.text s)),h)

theorem immediate (fn : ObjectId) (s q : Text) (h : World) (i : Nat) :
    Applied (ops fn Behavior.raise.call).strings ⟨.object fn,s,q⟩ h i
      (.throwValue (.object h.nodes.length),(h.allocate (proto 6)).2) :=
  .thrown (invoke fn _ h _)

theorem converted {h : World} {fn : ObjectId} {i : Nat} {s q : Text}
    (pick : b = Behavior.convertError ∨ b = .symbol)
    (ran : Applied (ops fn b.call).strings ⟨.object fn,s,q⟩ h i out) :
    ∃ failure, (if failure then Behavior.convertError else .symbol) = b ∧
      Strings.Coerced (ops fn b.call).strings (returned h failure)
        (.object h.nodes.length) .string StringScripts.codec.asText out := by
  rcases pick with rfl|rfl <;> cases ran with
  | invalid called | thrown called =>
    rw [invoke] at called
    cases called
  | returned called result =>
    rw [invoke] at called
    cases called
    first | exact ⟨true,rfl,result⟩ | exact ⟨false,rfl,result⟩

inductive Expected where
  | text (value : Text)
  | harness
  | typeError
  deriving Repr, Lean.ToExpr

abbrev Trace := Strings.Functional.Trace State

def observe (t : Trace) (expected : Expected) :=
  match t.result,expected with
  | .normal result,.text goal => decide (result = goal)
  | .typeError,.typeError => true
  | .throwValue (.object i),.harness =>
    match StringScripts.lookup t.heap i (PrimitiveHome.key "constructor") with
    | some (.normal (.object 5),_) => true
    | _ => false
  | _,_ => false

inductive Observed (t : Trace) : Expected → Prop where
  | normal : t.result = .normal text → Observed t (.text text)
  | error : t.result = .typeError → Observed t .typeError
  | harness : t.result = .throwValue (.object i) →
      Get StringScripts.getter t.heap i (PrimitiveHome.key "constructor") (.object i) 3
        (.normal (.object 5),t.heap) → Observed t .harness

theorem observed (ok : observe t e = true) : Observed t e := by
  unfold observe at ok
  split at ok
  next result goal hit =>
    have same := of_decide_eq_true ok
    cases same
    exact .normal hit
  next hit => exact .error hit
  next i hit =>
    split at ok
    next u lookup =>
      have read := StringScripts.lookup_iff.mp lookup
      have stable : t.heap = u := by
        obtain ⟨_,_,prop⟩ := read
        generalize Option.map _ _ = d at prop
        cases prop <;> rfl
      subst u
      exact .harness hit read
    next => cases ok
  next => cases ok

end JsProof.Test262.StringCallback
