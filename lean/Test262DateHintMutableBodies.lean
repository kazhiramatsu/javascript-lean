import Test262DateHintMutableRealm

/-! Function identities, captured receiver assertions and the generic
conversion operations. A failed harness assertion is never treated as
the TypeError expected from a conversion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.DateHintMutable
open Objects Objects.Dates
open Values (Number Text Datum)
open GeneratorMeta (key V flag str)
open DateHintRealm (symbol fn)
open Dates.CallNow (Reading)
open Conversion (Operations)

inductive Body where
  | constant (value : Datum)
  | checked (expected : ObjectId) (value : Datum)
  | poison (value : Text)
  deriving Lean.ToExpr

structure State where
  heap : H
  receiver : ObjectId
  methods : ObjectId → Option Body

def start : State := ⟨initial,0,fun _ => none⟩

def State.register (s : State) (i : ObjectId) (b : Body) : State :=
  {s with methods:=fun j => if i = j then some b else s.methods j}

def State.fresh (s : State) (o : Object) : State := {s with heap:=(s.heap.allocate o).2}

def State.next (s : State) := s.heap.nodes.length

def returns (h : H) (self : V) : Body → Option (Outcome Unit V)
  | .constant x => some (.normal (.primitive x),h)
  | .checked i x => do
      guard (self = .object i)
      return (.normal (.primitive x),h)
  | .poison x => some (.throwValue (.primitive (.text x)),h)

def functions (s : State) : Operations Unit where
  get h i k := Objects.get inert h i k (.object i) 2
  callable _ v := match v with
    | .object j => (s.methods j).isSome || DateJSONRealm.realm.calls j || j == 20
    | _ => false
  call h f self args := match f,args with
    | .object j,[] => (s.methods j).bind (returns h self)
    | _,_ => none

def exotic (s : State) : Operations Unit :=
  {functions s with call := fun h f self args =>
    match f,args with
    | .object 9,[hint] => ToPrimitive.run (functions s) h self hint
    | _,_ => (functions s).call h f self args}

theorem checkedThis {s : State} {j i x self args h out}
    (defined : s.methods j = some (.checked i x))
    (ok : (functions s).call h (.object j) self args = some out) :
    args = [] ∧ self = .object i ∧ out = (.normal (.primitive x),h) := by
  cases args with
  | cons => cases ok
  | nil =>
    change (s.methods j).bind (returns h self) = some out at ok
    rw [defined] at ok
    change returns h self (.checked i x) = some out at ok
    obtain ⟨_,good,r⟩ := Assign.bind_some_iff.mp ok
    cases r
    exact ⟨rfl,guarded good,rfl⟩

theorem registered {s : State} {j b} (defined : s.methods j = some b) (h : H) :
    (functions s).callable h (.object j) = true := by
  change ((s.methods j).isSome || _ || _) = _
  rw [defined]
  rfl

theorem poison {s : State} {j x} (defined : s.methods j = some (.poison x))
    (h : H) (self : V) :
    (functions s).call h (.object j) self [] = some (.throwValue (.primitive (.text x)),h) := by
  change (s.methods j).bind (returns h self) = _
  rw [defined];rfl

end JsProof.Test262.DateHintMutable
