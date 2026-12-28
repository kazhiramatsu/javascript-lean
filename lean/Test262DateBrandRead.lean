import Test262DateRealm

/-!
Read the full declaration, the optional counting valueOf, and every
assertion in order. A line terminator between return and its operand
would change the program. Each call must use the captured method.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateBrand
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open TemporalLex

inductive Receiver where
  | scalar (d : Values.Datum)
  | saved
  | plain
  | array
  deriving Lean.ToExpr

structure Program where
  method : Method
  symbol : Bool
  expected : Values.Text
  calls : List Receiver
  count : Nat
  deriving Lean.ToExpr

def check (p : Program) : Bool :=
  p.method.listed && !p.calls.isEmpty && decide (p.expected = ascii "function") && p.count == 0

namespace Read

def tight : Tokens → Option Tokens
  | t@(⟨_,false⟩::_) => some t
  | _ => none

def argument (t : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word "callCount",.eq,.number 0,.semi,
    .word "var",.word "arg",.eq,.lc,.word "valueOf",.colon,.word "function",.lp,.rp,.lc,
    .word "callCount",.addEq,.number 1,.semi,.word "return"] t
  take [.number 1,.semi,.rc,.rc,.semi] (← tight t)

def environment (t : Tokens) : Option (Bool × Tokens) := do
  let t ← take [.word "var"] t
  if let some t := take [.word "symbol",.eq,.word "Symbol",.lp,.rp,.semi] t then return (true,t)
  let t ← take [.word "args",.eq,.lp,.word "function",.lp,.rp,.lc,.word "return"] t
  return (false,← take [.word "arguments",.semi,.rc,.lp,.rp,.rp,.semi] (← tight t))

def receiver (symbol : Bool) : Reader Receiver
  | ⟨.js (.number 0),_⟩::ts => some (.scalar (.number (.ofNat 0)),ts)
  | ⟨.js (.word "true"),_⟩::ts => some (.scalar (.flag true),ts)
  | ⟨.js (.word "null"),_⟩::ts => some (.scalar .null,ts)
  | ⟨.js (.word "undefined"),_⟩::ts => some (.scalar .undef,ts)
  | ⟨.js (.str []),_⟩::ts => some (.scalar (.text []),ts)
  | ⟨.js .lc,_⟩::⟨.js .rc,_⟩::ts => some (.plain,ts)
  | ⟨.js .lb,_⟩::⟨.js .rb,_⟩::ts => some (.array,ts)
  | ts => do return (.saved,← take [.word (if symbol then "symbol" else "args")] ts)

def assertions (m : Method) (symbol : Bool) : Nat → Reader (List Receiver)
  | 0 => fun _ => none
  | n+1 => fun t => do
    let some t := take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
      .word "function",.lp,.rp,.lc,.word m.name,.dot,.word "call",.lp] t | return ([],t)
    let (x,t) ← receiver symbol t
    let t ← if m.setter then take [.comma,.word "arg"] t else some t
    let t ← endTest (← take [.rp,.semi,.rc] t)
    let (xs,t) ← assertions m symbol n t
    return (x::xs,t)

def counter (m : Method) (t : Tokens) : Option Nat := do
  if !m.setter then
    guard t.isEmpty
    return 0
  let ⟨.js (.number n),_⟩::t ← take [.word "assert",.dot,.word "sameValue",.lp,
    .word "callCount",.comma] t | none
  guard (← endTest t).isEmpty
  return n

end Read

def parse (ts : Tokens) : Option Program := do
  let (x,t) ← word (← take [.word "var"] ts)
  let m ← Method.read x
  let t ← take [.eq,.word "Date",.dot,.word "prototype",.dot,.word m.name,.semi] t
  let t ← if m.setter then Read.argument t else some t
  let (symbol,t) ← Read.environment t
  let (expected,t) ← string (← take [.word "assert",.dot,.word "sameValue",.lp,
    .word "typeof",.word m.name,.comma] t)
  let (xs,t) ← Read.assertions m symbol t.length (← endTest t)
  return ⟨m,symbol,expected,xs,← Read.counter m t⟩

end JsProof.Test262.DateBrand
