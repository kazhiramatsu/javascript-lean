import Test262StringNumberSplitPowerRun
import Test262StringPatternPairRead

/-! Bare Number construction and an ordinary borrowed method, followed
by a call to the realm's Math.pow. Check both sides of every assertion.
The loop index is fresh even with var hoisting. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringNumberSplitPower
open Objects
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open StringSplit (splitFn splitKey arrayFn)

open Objects.Compound.Power (Engine Inputs ExactAt)

open StringSplitPower (Power)

open TypedArrayBrands (Tokens Reader)
open StringSplitTagged (assertion close)

structure Names where
  instanceName : String
  actual : String
  expected : String

def fresh (id : String) := StringSplitPower.valid id && id != "Math"

def Names.valid (n : Names) :=
  fresh n.instanceName && fresh n.actual && fresh n.expected &&
    n.instanceName != n.actual && n.actual != n.expected && n.expected != n.instanceName

def Names.index (n : Names) (i : String) :=
  fresh i && i != n.instanceName && i != n.actual && i != n.expected

def limit : Reader Power
  | .sign true::.word "Math"::.dot::.word "pow"::.lp::.decimal 2::.comma::.decimal exp::
      .rp::.sign false::.decimal 1::t => do
    guard (exp ≤ 53)
    return (⟨exp,.negPlusOne⟩,t)
  | .word "Math"::.dot::.word "pow"::.lp::.decimal 2::.comma::.decimal exp::
      .rp::.sign true::.decimal 1::t => do
    guard (exp ≤ 53)
    return (⟨exp,.minusOne⟩,t)
  | _ => none

def assertions (n : Names) (ts : Tokens) : Option Tokens := do
  let .dot::.word "constructor"::.comma::.word "Array"::t ← assertion n.actual ts | none
  let .dot::.word "length"::.comma::.word id::.dot::.word "length"::t ←
    assertion n.actual (← close t) | none
  guard (id == n.expected)
  close t

def indexed (n : Names) (size : Nat) (ts : Tokens) : Option Inspection := do
  if let .word "for"::.lp::.word "var"::.word i::.gt::.decimal 0::.semi::.word test::
      .logical .coalesce::.word bound::.dot::.word "length"::.semi::.word update::.question::
      .rp::.lc::t := ts then
    guard (n.index i && test == i && bound == n.expected && update == i)
    let .lb::.word lhs::.rb::.comma::.word right::.lb::.word rhs::.rb::t ←
      assertion n.actual t | none
    guard (lhs == i && rhs == i && right == n.expected)
    let [.rc] ← close t | none
    return .all
  let .lb::.decimal 0::.rb::.comma::.word right::.lb::.decimal 0::.rb::t ←
    assertion n.actual ts | none
  guard (size == 1 && right == n.expected)
  let [] ← close t | none
  return .item

end JsProof.Test262.StringNumberSplitPower
