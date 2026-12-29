import Test262YieldLiteralScan

/-!
Read the complete Script. There are no free identifiers other than
assert and undefined, no assignment across a lexical scope change,
and no exposure of the sent object except for an identity assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldLiteral
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open KeyedTable.Read (Reader take word datum text label)

def boolean : Reader Bool := fun t => do
  let (.flag b,t) ← datum t | none
  return (b,t)

def complete := take [.word "complete",.eq]

def declarations : Reader (Bool × Bool) := fun t => do
  let (b,t) ← boolean (← complete (← take [.word "var"] t))
  let t ← take [.semi] t
  let box := take [.word "var",.word "sent",.eq,.lc,.rc,.semi] t
  let t ← take [.word "var",.word "iter",.comma,.word "iterResult",.comma] (box.getD t)
  let t ← if box.isSome then
    take [.word "received",.semi,.word "var",.word "abc",.comma,.word "i",.semi] t
    else take [.word "str",.semi] t
  return ((b,box.isSome),t)

inductive Right where
  | pattern (rx : Test262.RegExpContext.Literal)
  | interpolate (fmt : Template)

def target (box : Bool) := if box then "received" else "str"

def body (box : Bool) : Reader (Right × Bool) := fun t => do
  let t ← take [.word "function",.word "*",.word "g",.lp,.rp,.lc,.word (target box),.eq] t
  let (value,t) ← if box then do
    let ⟨.word raw,_,false⟩::t ← take [.word "yield"] t | none
    pure (Right.pattern (← regexp raw),t)
  else do
    let (raw,t) ← word t
    pure (Right.interpolate (← template raw),t)
  let (b,t) ← boolean (← complete (← take [.semi] t))
  return ((value,b),← take [.semi,.rc,.word "iter",.eq,.word "g",.lp,.rp,.semi] t)

def same := take [.word "assert",.dot,.word "sameValue",.lp]

def expected (allowSent : Bool) : Reader Expected := fun t => do
  let t ← take [.comma] t
  if allowSent then
    if let some t := take [.word "sent"] t then return (.sent,← take [.semi] (← label t))
  let (d,t) ← datum t
  match d with
  | .flag .. | .text .. | .undef => return (.literal d,← take [.semi] (← label t))
  | _ => none

def variableValue (name : String) (allowSent : Bool) : Reader Expected := fun t => do
  expected allowSent (← take [.word name] (← same t))

def result (field : String) (t : Tokens) := do
  take [.word "iterResult",.dot,.word field] (← same t)

def doneValue : Reader Expected := fun t => do
  expected false (← result "done" t)

def pull := take [.word "iterResult",.eq,.word "iter",.dot,.word "next",.lp]
def endPull := take [.rp,.semi]

def firstValue (r : Right) : Reader (Form × Expected) := fun t => do
  let t ← result "value" t
  match r with
  | .pattern rx =>
    let (s,t) ← text (← take [.dot,.word "test",.lp] t)
    let (e,t) ← expected false (← take [.rp] t)
    let t ← take [.word "sent"] (← pull t)
    return ((.regexp rx s,e),← endPull t)
  | .interpolate fmt =>
    let (e,t) ← expected false t
    let ⟨.decimal n,_,_⟩::t ← pull t | none
    guard (n ≤ 9)
    return ((.template fmt n,e),← endPull t)

end Read

open Read in
def parse (t : Tokens) : Option Program := do
  let ((initial,box),t) ← declarations t
  let ((r,final),t) ← body box t
  let (a,t) ← variableValue "complete" false t
  let (b,t) ← variableValue (target box) false t
  let t ← endPull (← pull t)
  let (c,t) ← variableValue "complete" false t
  let (d,t) ← variableValue (target box) false t
  let (e,t) ← doneValue t
  let ((form,f),t) ← firstValue r t
  let (g,t) ← variableValue (target box) box t
  let (h,t) ← variableValue "complete" false t
  let (i,t) ← doneValue t
  let (j,[]) ← expected false (← result "value" t) | none
  return ⟨⟨form,initial,final⟩,[a,b,c,d,e,f,g,h,i,j]⟩
end JsProof.Test262.YieldLiteral
