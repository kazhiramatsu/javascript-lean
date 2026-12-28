import ObjectReflectTrap
import ObjectProxyDispatch
import Test262Descriptor

/-! A fresh script realm. Every script-defined callable in this
fragment has the single body throw new Test262Error(). Proxies have
plain targets and fresh ordinary handlers. A symbol description can
only be a pure primitive and is unobservable in these scripts. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ReflectAbrupt
open Objects
open Objects.Reflection (Method)
open Values (Datum Text)

inductive Expected where
  | typeError | testError
  deriving Repr, Lean.ToExpr

inductive Argument where
  | literal (value : Datum)
  | symbol
  | name (x : String)
  | empty
  deriving Repr, Lean.ToExpr

inductive Seed where
  | empty
  | raisingKey
  | inheritFrom (name : String)
  | proxy (target : String) (trap : Method)
  deriving Repr, Lean.ToExpr

inductive Statement where
  | declare (x : String) (seed : Seed)
  | accessor (name : String) (key : Text) (setter : Bool)
  | check (expected : Expected) (method : Method) (args : List Argument)
  deriving Repr, Lean.ToExpr

structure State where
  locals : List (String × ObjectId) := []
  functions : List ObjectId := []
  links : List (ObjectId × (ObjectId × ObjectId)) := []
  symbols : Nat := 1
  invalid : Bool := false

abbrev Store := Heap State
abbrev V := Objects.Value
abbrev Reply := Outcome State V

def root : ObjectId := 0
def errorProto : ObjectId := 1
def primitiveHook : SymbolId := 0
def empty : Object := {prototype := some root}
def fresh : Store := ⟨[{},empty],{}⟩

def live (h : Store) (i : ObjectId) : Proxies.Link :=
  match h.extra.links.lookup i with
  | some (t,handler) => .live t handler
  | none => .ordinary

def ordinary (h : Store) (i : ObjectId) : Bool :=
  (h.extra.links.lookup i).isNone

def plain (h : Store) : V → Bool
  | .object i => ordinary h i
  | _ => true

def localObject (h : Store) (name : String) : Option ObjectId := do
  let i ← h.extra.locals.lookup name
  guard (ordinary h i)
  return i

def closure (h : Store) : ObjectId × Store :=
  let (f,t) := h.allocate empty
  (f,{t with extra := {t.extra with functions := f :: t.extra.functions}})

def known (h : Store) (i : ObjectId) := h.extra.functions.contains i

def calls : Calls State := fun f _ _ h =>
  if known h f then
    let (i,t) := h.allocate { prototype := some errorProto }
    (.throwValue (.object i),t)
  else (.typeError,{h with extra := {h.extra with invalid := true}})

def invoke : Reflection.Trap.Invoke State := fun h f receiver args =>
  if known h f then some (calls f receiver args h) else none

theorem thrown {h : Store} {f : ObjectId} (ok : known h f = true) (receiver : V)
    (args : List V) : ∃ i t, calls f receiver args h = (.throwValue (.object i),t) ∧
      h.node i = none ∧ t.node i = some {prototype := some errorProto} := by
  rw [calls,ite_eq_left ok]
  exact ⟨_,_,rfl,h.allocate_fresh {prototype := some errorProto},
    h.node_allocate {prototype := some errorProto}⟩

end JsProof.Test262.ReflectAbrupt
