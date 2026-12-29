import Test262StringPatternRealm

/-! Two ordinary own methods with nullary, closed bodies. Returning
an object allocates a fresh ordinary object and permits valueOf to
be consulted. A throw passes its actual primitive payload to catch.
Both keys are strings. The object never supplies symbol hooks. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.StringPatternMethods
open Objects
open Values (Datum)
open StringScripts (World State proto)
open StringPattern (initial)
open Conversion (toStringKey valueOfKey)

inductive Exit where
  | primitive (value : Datum)
  | empty
  | thrown (value : Datum)
  deriving Lean.ToExpr

structure Methods where
  first : Exit
  second : Option Exit
  deriving Lean.ToExpr

def run (h : World) : Exit → Outcome State Objects.Value
  | .primitive d => (.normal (.primitive d),h)
  | .thrown d => (.throwValue (.primitive d),h)
  | .empty =>
    let (i,t) := h.allocate (proto 0)
    (.normal (.object i),t)

theorem fresh (h : World) :
    ∃ i t, run h .empty = (.normal (.object i),t) ∧ h.node i = none ∧
      t.node i = some (proto 0) :=
  ⟨_,_,rfl,h.allocate_fresh (proto 0),h.node_allocate (proto 0)⟩

def id : ObjectId := initial.nodes.length
def first := id + 1
def second := id + 2

def fn := proto RegExpIterator.functionPrototype

def target (m : Methods) := proto 0
  ([(toStringKey,.fresh (.object first))] ++
   if m.second.isSome then [(valueOfKey,.fresh (.object second))] else [])

def install (m : Methods) : World :=
  let u := (initial.allocate (target m)).2
  let t := (u.allocate fn).2
  if m.second.isSome then (t.allocate fn).2 else t

theorem installed (m : Methods) :
    initial.node id = none ∧ (install m).node id = some (target m) ∧
    (install m).node first = some fn ∧ (install m).node second =
      (if m.second.isSome then some fn else none) ∧
    (target m).own toStringKey = some (.fresh (.object first)) ∧
    (target m).own valueOfKey =
      (if m.second.isSome then some (.fresh (.object second)) else none) := by
  cases m with
  | mk _ opt => cases opt <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def body (m : Methods) (i : ObjectId) :=
  if i = first then some m.first else if i = second then m.second else none

def callable (m : Methods) (h : World) : Objects.Value → Bool
  | .object i => (body m i).isSome || StringScripts.callable h (.object i)
  | _ => false

def call (m : Methods) (h : World) (f self : Objects.Value) (args : List Objects.Value) :
    Option (Outcome State Objects.Value) := do
  let .object i := f | none
  match body m i with
  | some b =>
    guard (self = .object id ∧ args = [])
    return run h b
  | none => StringScripts.call h f self args

def ops (m : Methods) : Strings.Ops State :=
  {StringScripts.operations with conversion := ⟨StringScripts.lookup,callable m,call m⟩}

theorem invoked {m i b} (defined : body m i = some b) (h : World) :
    (ops m).conversion.callable h (.object i) = true ∧
      (ops m).conversion.call h (.object i) (.object id) [] = some (run h b) := by
  constructor
  · change ((body m i).isSome || _) = true
    rw [defined];rfl
  · change call m h (.object i) _ _ = _
    simp only [call,defined]
    rfl

end JsProof.Test262.StringPatternMethods
