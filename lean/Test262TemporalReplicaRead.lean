import Test262TemporalReplicaGet

/-!
Read one constructor and the same family's factory applied to the bound value. Require a direct identity comparison in addition to value checks. Reject a substituted receiver, a lost reference argument, and trailing code.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalReplica
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalHelpers (Helper)
open Projection (Scalar)
open TemporalBuiltin (ValueSlot PrototypeSlot)
open IntrinsicOwn (HasSlot)
variable {S : Type} {w t z : World S} {f : Family} {i j : ObjectId} {v : Payload}
variable {r : Realm} {a b : World S} {strict : Bool}

open TemporalLex (Reader word take string endTest)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalAccessor.lexAll

structure Program where
  first : String
  second : String
  input : Input
  expect : Expect
  deriving Lean.ToExpr

def helperFor : Family → Option Helper
  | .date => some .date
  | .time => some .time
  | .dateTime => some .dateTime
  | .yearMonth => some .yearMonth
  | .monthDay => some .monthDay
  | .duration => some .duration
  | _ => none

def width : Family → Nat
  | .instant => 1
  | .date => 3
  | .time => 6
  | .dateTime => 9
  | .monthDay | .yearMonth => 4
  | .zonedDateTime => 2
  | .duration => 10

def expected : Reader Literal := fun ts => do
  let (v,t) ← TemporalConstruct.literal ts
  guard (v ≠ .integer 0 ∨ (take [.minus] ts).isNone)
  return (v,t)

def args : Nat → Reader (List Literal)
  | 0 => fun ts => some ([],ts)
  | n+1 => fun ts => do
    let (x,t) ← expected (← take [.comma] ts)
    let (xs,t) ← args n t
    return (x::xs,t)

def referenceArg (h : Helper) : Reader (Option Int) := fun ts => do
  if h = .monthDay ∨ h = .yearMonth then
    let t ← if h = .yearMonth then take [.comma,.word "undefined",.comma,.word "undefined"] ts
      else some ts
    let (.integer n,t) ← expected (← take [.comma] t) | none
    return (some n,t)
  return (none,ts)

def same := take [.word "assert",.dot,.word "sameValue",.lp]

def assertion (f : Family) (name : String) : Reader Expect := fun ts => do
  if let some h := helperFor f then
    let t ← take [.word "TemporalHelpers",.dot,.word h.name,.lp,.word name] ts
    let (xs,t) ← args h.arity t
    let (_,t) ← string (← take [.comma] t)
    let (ref,t) ← referenceArg h t
    return (.plain h xs ref,← take [.rp,.semi] t)
  let t ← take [.word name,.dot,.word "epochNanoseconds",.comma] (← same ts)
  let (.big n,t) ← TemporalConstruct.literal t | none
  return (.epoch n,← endTest t)

def pair (x y field : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word y,.dot,.word field,.comma,.word x,.dot,.word field] (← same ts)
  endTest t

def compareIds (f : Family) (x y : String) (ts : Tokens) : Option Tokens := do
  match f with
  | .instant | .time | .duration => return ts
  | .zonedDateTime => pair x y "calendarId" (← pair x y "timeZoneId" ts)
  | _ => pair x y "calendarId" ts

def binding : Reader String := fun ts => do
  let (x,t) ← word (← take [.word "const"] ts)
  guard (JsProof.Test262.Realm.available x)
  return (x,← take [.eq] t)

def parse (ts : Tokens) : Option Program := do
  let (x,t) ← binding ts
  let (p,t) ← TemporalConstruct.construct t
  guard (p.args.length = width p.family)
  let (y,t) ← binding (← take [.semi] t)
  let t ← take [.word "Temporal",.dot,.word p.family.name,.dot,.word "from",.lp,.word x,.rp,.semi] t
  let (e,t) ← assertion p.family y t
  let t ← compareIds p.family x y t
  let t ← take [.word "assert",.dot,.word "notSameValue",.lp,.word y,.comma,.word x] t
  let [] ← endTest t | none
  return ⟨x,y,p,e⟩

end JsProof.Test262.TemporalReplica
