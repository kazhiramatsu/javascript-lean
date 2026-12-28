import Test262DateHook
import Test262GlobalNames

/-!
The order of the argument references and the expected callback log
are read independently. A line terminator after return would change
the result to undefined. A restricted name space prevents shadowing
the observed variables, callbacks and harness.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateOrder
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open TemporalLex (take word string Tokens Reader endTest)
open Values (Text)

structure Binding where
  name : String
  message : Option Text
  deriving Lean.ToExpr

inductive Claim where
  | count (n : Nat)
  | items (xs : List Text)
  deriving Lean.ToExpr

structure Program where
  bindings : List Binding
  method : Method
  args : List String
  goal : Claim
  deriving Lean.ToExpr

namespace Parser

def names (logged : Bool) : Nat → List String → Reader (List Binding)
  | 0,_ => fun _ => none
  | n+1,seen => fun ts => do
    let (id,t) ← word (← take [.word "var"] ts)
    let t ← take [.eq] t
    if id == "returnValue" then return ([],t)
    guard (Realm.scriptIdentifier id && (bytes id).take 3 == ['a','r','g'] && !seen.contains id)
    let t ← take [.lc,.word "valueOf",.colon,.word "function",.lp,.rp,.lc] t
    let (message,t) ← if logged then do
        let (s,t) ← string (← take [.word "effects",.dot,.word "push",.lp] t)
        pure (some s,← take [.rp,.semi] t)
      else do
        pure (none,← take [.word "callCount",.addEq,.number 1,.semi] t)
    let ⟨.js (.number 0),false⟩::t ← take [.word "return"] t | none
    let (xs,t) ← names logged n (id::seen) (← take [.semi,.rc,.rc,.semi] t)
    return (⟨id,message⟩::xs,t)

def separated (read : Reader α) (close : Runtime.Lexeme) : Nat → Reader (List α)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    let (x,t) ← read ts
    if let some t := take [close,.semi] t then return ([x],t)
    let (xs,t) ← separated read close n (← take [.comma] t)
    return (x::xs,t)

def goal (logged : Bool) (t : Tokens) : Option (Claim × Tokens) := do
  if logged then
    let (xs,t) ← separated string .rb 4
      (← take [.word "var",.word "expectedEffects",.eq,.lb] t)
    return (.items xs,← endTest (← take [.word "assert",.dot,.word "compareArray",.lp,
      .word "effects",.comma,.word "expectedEffects"] t))
  let ⟨.js (.number n),_⟩::t ← take [.word "assert",.dot,.word "sameValue",.lp,
    .word "callCount",.comma] t | none
  return (.count n,← endTest t)

def invalid (xs : List Runtime.Lexeme) (t : Tokens) : Option Tokens := do
  endTest (← take ([.word "assert",.dot,.word "sameValue",.lp] ++ xs ++ [.comma,.word "NaN"]) t)

end Parser

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "date",.eq,.word "new",.word "Date",.lp,.word "NaN",.rp,
    .semi,.word "var"] ts
  let (logged,t) ← if let some t := take [.word "effects",.eq,.lb,.rb,.semi] t then
      some (true,t)
    else do pure (false,← take [.word "callCount",.eq,.number 0,.semi] t)
  let (decls,t) ← Parser.names logged 5 [] t
  let (method,t) ← word (← take [.word "date",.dot] t)
  let (args,t) ← Parser.separated word .rp 4 (← take [.lp] t)
  let (claim,t) ← Parser.goal logged t
  let t ← Parser.invalid [.word "returnValue"] t
  let [] ← Parser.invalid [.word "date",.dot,.word "getTime",.lp,.rp] t | none
  return ⟨decls,← Method.read method,args,claim⟩

end JsProof.Test262.DateOrder
