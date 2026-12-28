import ObjectTemporalTransforms
import Test262TemporalHelpers
import Test262TemporalInvalidLex

/-!
An intrinsic call is evaluated before the helper's callback. Its only
inputs are the internal slots of the instance and closed data. There
is no receiver coercion on the static path, even for a function value.
Each successful transformation has to preserve the family and the
validity of the result. UTC input is distinguished from changing the
zone on the returned object.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSubclass
open Objects Objects.Temporal
open TemporalConstruct (Input Literal)
open GeneratorMeta (ascii)
open Values (Text)

inductive Argument where
  | empty
  | scalar (val : Literal)
  | bag (entries : List (String × Literal))
  deriving Repr, Lean.ToExpr

def Argument.values : Argument → List Literal
  | .empty => []
  | .scalar x => [x]
  | .bag xs => xs.map Prod.snd

structure Request where
  family : Family
  init : Option (List Literal)
  method : String
  arg : Argument
  deriving Repr, Lean.ToExpr

structure ResultValue where
  payload : Payload
  zone : ZoneString.Zone := none
  deriving Repr, Lean.ToExpr

def Request.owner (p : Request) :=
  ["Temporal",p.family.name] ++ if p.init.isSome then ["prototype"] else []

def Request.table (p : Request) := TemporalAPI.methods p.family.name

def Request.attached (p : Request) :=
  TemporalBuiltin.attached p.table p.owner p.method

def Request.prepare (p : Request) : Option (Option Payload) :=
  match p.init with
  | none => some none
  | some xs => (Input.evaluate ⟨p.family,xs⟩).map some

def fromText (f : Family) (s : Text) : Option Payload := do
  if f = .duration then return .duration (← FullDuration.parse s)
  let a ← ISO.convert f s
  guard (a.zone = .utc)
  return a.payload

def staticCall (f : Family) (m : String) (a : Argument) : Option Payload :=
  match f,m,a with
  | _,"from",.scalar (.text s) => fromText f s
  | .instant,"fromEpochMilliseconds",.scalar (.integer ms) => some (.instant (ms * 1000000))
  | .instant,"fromEpochNanoseconds",.scalar (.big ns) => some (.instant ns)
  | _,_,_ => none

def unitMode (a : List (String × Literal)) : Option Rounding.Mode := do
  let ("smallestUnit",.text s)::xs := a | none
  guard (s = ascii "second" ∨ s = ascii "seconds")
  if xs.isEmpty then return .halfExpand
  let [("roundingMode",.text m)] := xs | none
  Rounding.modes.find? (fun k => ascii k.name == m)

def change (x : Payload) (m : String) (a : Argument) : Option Payload := do
  match m,a with
  | "add",.bag [(key,.integer n)] => Transform.shift key n x
  | "subtract",.bag [(key,.integer n)] => Transform.shift key (-n) x
  | "round",.bag fields => Transform.round (← unitMode fields) x
  | "with",.bag [(key,.integer n)] => Transform.replace key n x
  | "withCalendar",.scalar (.text calendar) =>
    guard (calendar = ascii "iso8601")
    return x
  | "withPlainTime",.scalar (.text s) => Transform.replaceTime s x
  | "startOfDay",.empty =>
    let .zonedUTC n := x | none
    return .zonedUTC (ISO.midnight n)
  | "abs",.empty =>
    let .duration d := x | none
    return .duration (Transform.mapDuration (fun n => n.natAbs) d)
  | "negated",.empty =>
    let .duration d := x | none
    return .duration (Transform.mapDuration Neg.neg d)
  | _,_ => none

def Request.invoke (p : Request) (slots : Option Payload) : Option ResultValue := do
  match slots with
  | none => return ⟨← staticCall p.family p.method p.arg,none⟩
  | some x =>
    if p.method = "withTimeZone" then
      let .zonedUTC _ := x | none
      let .scalar (.text s) := p.arg | none
      let .valid z ← ZoneString.identifier s | none
      return ⟨x,z⟩
    return ⟨← change x p.method p.arg,none⟩

def Request.execute (p : Request) : Option ResultValue :=
  if p.attached && p.arg.values.all Literal.safe then
    match p.prepare with
    | none => none
    | some base =>
      match p.invoke base with
      | none => none
      | some y =>
        if y.payload.family = p.family ∧ y.payload.valid = true then some y else none
  else none

end JsProof.Test262.TemporalSubclass
