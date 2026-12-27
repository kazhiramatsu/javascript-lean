import Test262ClassReturnConstruct
import ObjectPrototypeWalk

/-!
Observe the resulting object and state through data properties, counters,
class identities, typeof, getPrototypeOf and instanceof. All visited objects
are ordinary. Proxy traps and modified @@hasInstance methods are excluded.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Derived
open Values Objects

def State.read (s : State) (name : String) : Option JSVal := do
  if name == "Object" then return .object objectConstructor
  if name == "Function" then return .object functionConstructor
  if let some c := lookup name s.env.h.extra.classes then return .object c.ctor
  match s.variable name with
  | some (.counter n) => some (numeric n)
  | some (.value v) => some v
  | _ => none

def State.property (s : State) (id : ObjectId) (name : String) : Option JSVal := do
  let key ← nameKey name
  match ← Objects.search s.env.h id key s.env.h.nodes.length with
  | none => some .undef
  | some ⟨_,.data v ..⟩ => some v
  | some ⟨_,.accessor ..⟩ => none

def State.follow (s : State) (v : JSVal) : List String → Option JSVal
  | [] => some v
  | k::ks => do
    let .object id := v | none
    s.follow (← s.property id k) ks

def Path.evaluate (p : Path) (s : State) : Option JSVal := do
  s.follow (← s.read p.root) p.keys

def State.callable (s : State) (id : ObjectId) : Bool :=
  id == functionPrototype || id == functionConstructor || id == objectConstructor ||
  id == s.child.ctor || s.parent.any (fun p => id == p.ctor) || s.arrow.any (fun a => id == a.2)

def State.typeOf (s : State) : JSVal → String
  | .primitive .undef => "undefined"
  | .primitive .null => "object"
  | .primitive (.flag _) => "boolean"
  | .primitive (.big _) => "bigint"
  | .primitive (.number _) => "number"
  | .primitive (.text _) => "string"
  | .object id => if s.callable id then "function" else "object"
  | .symbol _ => "symbol"

def State.instanceOf (s : State) (id : ObjectId) (c : Installed) : Option Bool := do
  let o ← s.env.h.node id
  Prototypes.walk s.env.h c.proto o.prototype s.env.h.nodes.length

def Operand.eval (s : State) : Operand → Option JSVal
  | .literal v => some (.primitive v)
  | .path p => p.evaluate s
  | .typeOf p => do return stringValue (s.typeOf (← p.evaluate s))
  | .prototypeOf p => do
    let .object id ← p.evaluate s | none
    let obj ← s.env.h.node id
    if let some k := obj.prototype then return .object k
    return .primitive .null
  | .instanceOf name target => do
    let c ← lookup target s.env.h.extra.classes
    let v ← s.read name
    let .object id := v | return .primitive (.flag false)
    return .primitive (.flag (← s.instanceOf id c))

theorem State.instance_path {s : State} {id c hit}
    (ok : s.instanceOf id c = some hit) :
    ∃ o, s.env.h.node id = some o ∧
      (hit = true ↔ Prototypes.leads s.env.h o.prototype c.proto) := by
  rw [State.instanceOf] at ok
  obtain ⟨o,holder,walk⟩ := splitBind ok
  exact ⟨o,holder,Prototypes.walk_iff walk⟩

def Assertion.run (s : State) (a : Assertion) : Option State := do
  let left ← a.lhs.eval s
  let right ← a.rhs.eval s
  s.compare left right

inductive Verified : State → List Assertion → State → Prop where
  | done : Verified s [] s
  | next {a : Assertion} {s : State} :
      a.lhs.eval s = some v → a.rhs.eval s = some v →
      Verified (s.note (.same v v)) rest last → Verified s (a::rest) last

def runChecks (s : State) : List Assertion → Option State
  | [] => some s
  | a::rest => do runChecks (← a.run s) rest

theorem verified {s tests last} (ok : runChecks s tests = some last) :
    Verified s tests last := by
  induction tests generalizing s with
  | nil => cases ok; exact .done
  | cons a rest ih =>
    rw [runChecks] at ok
    obtain ⟨_,first,tail⟩ := splitBind ok
    rw [Assertion.run] at first
    obtain ⟨x,left,first⟩ := splitBind first
    obtain ⟨y,right,first⟩ := splitBind first
    obtain ⟨rfl,rfl⟩ := State.compared first
    exact .next left right (ih tail)

theorem Verified.effects {s tests last} (ok : Verified s tests last) :
    last.env = s.env ∧ last.self = s.self := by
  induction ok with
  | done => exact ⟨rfl,rfl⟩
  | next _ _ _ ih => exact ih
end JsProof.Test262.Classes.Derived
