import Test262TemporalFactoryOption
import Test262TemporalInlineOptions
import Test262TemporalReplica

/-!
Read both array elements, each callback binding, and the independent post-loop bag. The three option expressions have distinct syntax and allocation paths. A zoned bag has one assertion.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFactoryDefaults
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalInvalid (Realm Site Live)
open TemporalTypes (Bag Part Atom Clean)
open TemporalDefault (Expect)
open TemporalOverflow (Item Held Backed factoryOK)
open TemporalInlineOptions (Parents)
open Constrain (Form)
open TemporalHelpers (Helper)
variable {S : Type} {w t u z : World S} {f : Family} {i j k func : ObjectId} {v : Payload}
variable {r : Realm} {strict : Bool} {x : Item} {y : V} {b : Bag}

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalAccessor.lexAll

structure Row where
  form : Form
  result : Expect
  deriving Lean.ToExpr

structure Program where
  input : Input
  iso : Text
  loop : List Row
  bag : Bag
  tail : List Row
  deriving Lean.ToExpr

def Program.helper (p : Program) := (TemporalReplica.helperFor p.input.family).isSome
def Program.items (p : Program) : List Item := [.temporal p.input,.text p.iso]

open TemporalLex (Reader take arrow string endTest)
open TemporalReplica (args helperFor)

def expect (f : Family) (name : String) : Reader Expect := fun ts => do
  if let some h := helperFor f then
    let t ← take [.word "TemporalHelpers",.dot,.word h.name,.lp,.word name] ts
    let (xs,t) ← args h.arity t
    return (.helper h xs,← endTest t)
  guard (f = Family.zonedDateTime)
  let t ← take [.word name,.dot,.word "epochNanoseconds",.comma] (← TemporalReplica.same ts)
  let (.big n,t) ← TemporalConstruct.literal t | none
  return (.same "epochNanoseconds" (.big n),← endTest t)

def row (f : Family) (arg name : String) (form : Form) : Reader Row := fun ts => do
  let t ← take [.word "const",.word name,.eq,.word "Temporal",.dot,.word f.name,
    .dot,.word "from",.lp,.word arg,.comma] ts
  let t ← if form = .literal then take [.lc,.word "overflow",.colon,.word "undefined",.rc,.rp] t
    else do
      let (a,t) ← TemporalInlineOptions.settings t
      guard (a = form)
      pure t
  let (exp,t) ← expect f name (← take [.semi] t)
  return (⟨form,exp⟩,t)

def three (f : Family) (arg : String) (one : Bool) : Reader (List Row) := fun ts => do
  let (a,t) ← row f arg "explicit" .literal ts
  if one then return ([a],t)
  let (b,t) ← row f arg "implicit" .empty t
  let (c,t) ← row f arg "lambda" .arrow t
  return ([a,b,c],t)

def parse (ts : Tokens) : Option Program := do
  let (p,t) ← TemporalConstruct.construct (← take [.word "const",.word "validValues",.eq,.lb] ts)
  let (s,t) ← string (← take [.comma] t)
  let t ← take [.comma,.rb,.semi,.word "validValues",.dot,.word "forEach",
    .lp,.lp,.word "value",.rp] t
  let (first,t) ← three p.family "value" false (← take [.lc] (← arrow t))
  let t ← take [.rc,.rp,.semi,.word "const",.word "propertyBag",.eq] t
  let (xs,t) ← TemporalTypes.Read.literal t
  let (last,[]) ← three p.family "propertyBag" (decide (p.family = .zonedDateTime)) (← take [.semi] t)
    | none
  return ⟨p,s,first,xs,last⟩

end JsProof.Test262.TemporalFactoryDefaults
