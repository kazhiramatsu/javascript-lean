import Test262JSONBigIntMethods

/-! BigInt.prototype.toString reads the unforgeable BigInt slot. A
strict getter captures the incoming receiver for an arrow returning
its typeof. An instrumented hook and replacer expose a checked counter
and the actual value passed between the two calls. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONBigInt
open Objects
open Values (Text)
open GeneratorMeta (V ascii)
open BigIntMethod (Origin Receiver)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)

def receiver (s : State) : V → Option Receiver
  | .primitive (.big z) => some (.direct (.primitive (.big z)))
  | .object id => do
    let box ← slot s id
    return .boxed box.origin (.primitive (.big box.value))
  | _ => none

def display (reserved : ObjectId) (strict : Bool) (s : State) (self : V) :
    Option (Outcome Info V) := do
  let (thisArg,t) ← bindThis strict s self
  let (.normal (.object fn),u) ← getV reserved t thisArg (ascii "toString") | none
  guard (fn == formatter .current || fn == formatter .foreign)
  let x ← receiver u thisArg
  let .value (.text text) ← BigIntMethod.invoke x .toString (.direct .undef) | none
  return (.normal (.primitive (.text text)),u)

def Displayed (reserved : ObjectId) (strict : Bool) (s : State) (self : V)
    (out : Outcome Info V) :=
  ∃ thisArg t fn u x text,
    bindThis strict s self = some (thisArg,t) ∧
    getV reserved t thisArg (ascii "toString") = some (.normal (.object fn),u) ∧
    (fn == formatter .current || fn == formatter .foreign) = true ∧
    receiver u thisArg = some x ∧
    BigIntMethod.Called x .toString (.direct .undef) (.value (.text text)) ∧
    out = (.normal (.primitive (.text text)),u)

theorem displayed {reserved strict s self out}
    (ok : display reserved strict s self = some out) : Displayed reserved strict s self out := by
  unfold display at ok
  obtain ⟨⟨thisArg,t⟩,boundThis,ok⟩ := bind_some_iff.mp ok
  obtain ⟨⟨answer,u⟩,got,ok⟩ := bind_some_iff.mp ok
  cases answer with
  | normal v =>
    cases v with
    | object fn =>
      obtain ⟨_,fmt,ok⟩ := bind_some_iff.mp ok
      obtain ⟨x,branded,ok⟩ := bind_some_iff.mp ok
      obtain ⟨result,called,last⟩ := bind_some_iff.mp ok
      cases result with
      | value d =>
        cases d with
        | text text =>
          exact ⟨thisArg,t,fn,u,x,text,boundThis,got,acceptedGuard fmt,branded,
            BigIntMethod.invoke_iff.mp called,(Option.some.inj last).symm⟩
        | _ => cases last
      | _ => cases last
    | _ => cases ok
  | _ => cases ok

def capture (s : State) (reserved : ObjectId) : Option V :=
  (s.extra.captures.find? fun p => decide (p.1 = reserved)).map Prod.snd

def arrow (s : State) (reserved : ObjectId) : Option (Outcome Info V) :=
  match capture s reserved with
  | some (.primitive (.big _)) => some (.normal (.primitive (.text (ascii "bigint"))),s)
  | some (.object _) => some (.normal (.primitive (.text (ascii "object"))),s)
  | _ => none

theorem captured_this (s : State) (reserved : ObjectId) (v : V) :
    capture (captured s reserved v) reserved = some v := by
  dsimp only [capture,captured]
  rw [List.find?_cons,decide_eq_true (Eq.refl _)]
  rfl

theorem getter_type (s : State) (reserved : ObjectId) (z : Int) :
    let t := captured s reserved (.primitive (.big z))
    arrow t reserved = some (.normal (.primitive (.text (ascii "bigint"))),t) := by
  dsimp only
  rw [arrow,captured_this]

theorem boxed_type (s : State) (reserved i : ObjectId) :
    let t := captured s reserved (.object i)
    arrow t reserved = some (.normal (.primitive (.text (ascii "object"))),t) := by
  dsimp only
  rw [arrow,captured_this]

def increment (s : State) (before : Nat) : Option State := do
  guard (decide (s.extra.counter = some before) && decide (before < 9007199254740991))
  return {s with extra := {s.extra with counter := some (before+1)}}

theorem increments {s t before} (ok : increment s before = some t) :
    s.extra.counter = some before ∧ before < 9007199254740991 ∧
      t.extra.counter = some (before+1) ∧ t.nodes = s.nodes ∧ t.extra.slots = s.extra.slots := by
  unfold increment at ok
  obtain ⟨_,good,last⟩ := bind_some_iff.mp ok
  obtain ⟨atIndex,small⟩ := Bool.and_eq_true_iff.mp (acceptedGuard good)
  cases last
  exact ⟨of_decide_eq_true atIndex,of_decide_eq_true small,rfl,rfl,rfl⟩

structure Replacer where
  before : Nat
  expected : Int
  boxed : Bool
  answer : Int
  deriving Repr, Lean.ToExpr

def supply (s : State) (wrap : Bool) (value : Int) : V × State :=
  if wrap then
    let (i,t) := box .current s value
    (.object i,t)
  else (.primitive (.big value),s)

def record (s : State) (e : Event) : State :=
  {s with extra := {s.extra with events := e :: s.extra.events}}

def dispatch (s : State) (r : Replacer) (self : V) (key : Text) (v : V) :
    Option (Outcome Info V) := do
  let (x,t) := supply (record s (.dispatch self key v)) r.boxed r.answer
  let u ← increment t r.before
  guard (decide (v = .primitive (.big r.expected)))
  return (.normal x,u)

theorem dispatched {s r self key v out}
    (ok : dispatch s r self key v = some out) :
    v = .primitive (.big r.expected) ∧
    ∃ x t u, supply (record s (.dispatch self key v)) r.boxed r.answer = (x,t) ∧
      increment t r.before = some u ∧ out = (.normal x,u) := by
  unfold dispatch at ok
  obtain ⟨u,step,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,matched,last⟩ := bind_some_iff.mp ok
  exact ⟨of_decide_eq_true (acceptedGuard matched),_,_,u,rfl,step,(Option.some.inj last).symm⟩

end JsProof.Test262.JSONBigInt
