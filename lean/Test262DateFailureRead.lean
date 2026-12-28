import Test262DateFailureStop
import Test262DateExpr

/-!
Parse the throwing valueOf, preserving the restricted line boundary
after throw. Every prefix argument is a number. All later arguments,
when present, refer to the same declared counter object.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateFailure
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open TemporalLex (Tokens Reader word take endTest)
open DateExpr.Parser (signed)

structure Program where
  start : Int
  method : Method
  values : List Epoch
  later : Nat
  count : Nat
  deriving Lean.ToExpr

namespace Parser

def before : Nat → Reader (List Epoch)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.word "obj"] ts then return ([],t)
    let (x,t) ← signed ts
    let (xs,t) ← before n (← take [.comma] t)
    return (.finite x::xs,t)

def after : Nat → Reader Nat
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.rp] ts then return (0,t)
    let (k,t) ← after n (← take [.comma,.word "counter"] ts)
    return (k+1,t)

def object (x : String) (ts : Tokens) := take [.word "var",.word x,.eq,.lc,.word "valueOf",
  .colon,.word "function",.lp,.rp,.lc] ts

def receiver (ts : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word "originalValue",.eq,.word "date",.dot,.word "getTime",
    .lp,.rp,.semi] ts
  let t ← take [.word "throw"] (← object "obj" t)
  let ⟨.js (.word "new"),false⟩::t := t | none
  take [.word "Test262Error",.lp,.rp,.semi,.rc,.rc,.semi] t

def observed (counter : Bool) (ts : Tokens) : Option Nat := do
  let t ← take [.semi,.rc,.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,
    .word "date",.dot,.word "getTime",.lp,.rp,.comma,.word "originalValue"] ts
  let t ← endTest t
  if !counter then
    guard t.isEmpty
    return 0
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "callCount",.comma] t
  let ⟨.js (.number n),_⟩::t := t | none
  guard (← endTest t).isEmpty
  return n

end Parser

def parse (ts : Tokens) : Option Program := do
  let (start,t) ← signed (← take [.word "var",.word "date",.eq,.word "new",.word "Date",.lp] ts)
  let t ← take [.rp,.semi] t
  let count := take [.word "var",.word "callCount",.eq,.number 0,.semi] t
  let t ← Parser.receiver (count.getD t)
  let t ← if count.isSome then do
      take [.word "callCount",.addEq,.number 1,.semi,.rc,.rc,.semi] (← Parser.object "counter" t)
    else some t
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "Test262Error",.comma,
    .word "function",.lp,.rp,.lc,.word "date",.dot] t
  let (x,t) ← word t
  let m ← Method.read x
  let (xs,t) ← Parser.before t.length (← take [.lp] t)
  let (k,t) ← Parser.after t.length t
  guard (count.isSome == (k != 0))
  return ⟨start,m,xs,k,← Parser.observed count.isSome t⟩

end JsProof.Test262.DateFailure
