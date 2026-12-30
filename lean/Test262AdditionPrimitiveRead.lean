import Test262AdditionPrimitiveProgram

/-!
Parse complete object and getter definitions, both operand orders, and assertion operands and messages. Return and throw enforce the line-terminator restriction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AdditionPrimitive
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open GeneratorMeta (V key fn hidden num str)
open Assignments (ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take start finish textToken numberToken)

abbrev lex := AsyncFromSync.lexAll

namespace Read

def same : List Lexeme := [.word "assert",.dot,.word "sameValue",.lp]
def throws : List Lexeme := [.word "assert",.dot,.word "throws",.lp]
def fnHead : List Lexeme := [.word "function",.lp,.rp,.lc]
def symbol : List Lexeme := [.word "Symbol",.dot,.word "toPrimitive"]
def lvalue (name : String) : List Lexeme := [.word name,.lb] ++ symbol ++ [.rb,.eq] ++ fnHead

def atom : Tokens → Option (Atom × Tokens)
  | ⟨.number n,_⟩::t => do guard (n ≤ 2^53); pure (.number n,t)
  | ⟨.str s,_⟩::t => some (.text s,t)
  | _ => none

def closeMessage (ts : Tokens) : Option Tokens := do
  let (_,t) ← textToken (← take [.comma] ts)
  take [.rp,.semi] t

def check (expr : List Lexeme) (field : Field) (message : Bool)
    (ts : Tokens) : Option (Action × Tokens) := do
  let (expected,t) ← atom (← take (same ++ expr ++ [.comma]) ts)
  let t ← if message then closeMessage t else take [.rp,.semi] t
  pure (.same field expected,t)

def observes (left : Bool) (ts : Tokens) : Option (List Action × Tokens) := do
  let name := if left then "left" else "right"
  let ref := Lexeme.word (name ++ "Args")
  let t ← take (same ++ [.word (name ++ "ThisVal"),.comma,.word name]) ts
  let receiver := Action.same (.receiver left) (if left then .first else .second)
  let (length,t) ← check [ref,.dot,.word "length"] (.length left) true (← closeMessage t)
  let (first,t) ← check [ref,.lb,.number 0,.rb] (.first left) true t
  pure ([receiver,length,first],t)

def recordMethod (name : String) : List Lexeme := lvalue name ++
  [.word "log",.addEq,.str (ascii name),.semi,
    .word (name ++ "ThisVal"),.eq,.word "this",.semi,
    .word (name ++ "Args"),.eq,.word "arguments",.semi,.rc,.semi]

def inspect (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "left",.eq,.lc,.rc,.semi,
    .word "var",.word "right",.eq,.lc,.rc,.semi,.word "var",.word "log",.eq,.str [],.semi,
    .word "var",.word "leftThisVal",.comma,.word "rightThisVal",.comma,.word "leftArgs",
    .comma,.word "rightArgs",.semi] ts
  let t ← take (recordMethod "left") t
  let t ← take (recordMethod "right") t
  let t ← take [.word "left",.plus,.word "right",.semi] t
  let (log,t) ← check [.word "log"] .log true t
  let (a,t) ← observes true t
  let (b,[]) ← observes false t | none
  pure ⟨.inspect,.add .first .second .ignored :: log :: (a ++ b)⟩

def error (ts : Tokens) : Option Tokens := do
  let t ← start "throw" ts
  take [.word "new",.word "Test262Error",.lp,.rp,.semi] t

def getter (method thrower : Bool) (ts : Tokens) : Option Tokens := do
  let name := if thrower then "thrower" else "counter"
  let t ← take ([.word "Object",.dot,.word "defineProperty",.lp,.word name,.comma] ++
    symbol ++ [.comma,.lc,.word "get",.colon] ++ fnHead) ts
  let t ← if method then do
      let label := if thrower then "accessThrower" else "accessCounter"
      let t ← take [.word "log",.addEq,.str (ascii label),.semi] t
      let t ← take fnHead (← start "return" t)
      let t ← if thrower then error t else
        take [.word "log",.addEq,.str (ascii "callCounter"),.semi] t
      take [.rc,.semi] t
    else if thrower then error t
    else take [.word "callCount",.addEq,.number 1,.semi] t
  take [.rc,.rc,.rp,.semi] t

def trial (method first : Bool) (ts : Tokens) : Option (List Action × Tokens) := do
  let t ← if method then take [.word "log",.eq,.str [],.semi] ts else some ts
  let a := if first then "thrower" else "counter"
  let b := if first then "counter" else "thrower"
  let t ← take (throws ++ [.word "Test262Error",.comma] ++ fnHead ++
    [.word a,.plus,.word b,.semi,.rc]) t
  let t ← closeMessage t
  let (seen,t) ← if method then check [.word "log"] .log false t
    else check [.word "callCount"] .count false t
  let run := if first then Action.add .first .second .testError
    else Action.add .second .first .testError
  pure (if method then [.reset,run,seen] else [run,seen],t)

def fails (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "thrower",.eq,.lc,.rc,.semi,
    .word "var",.word "counter",.eq,.lc,.rc,.semi,.word "var"] ts
  let (method,t) ← match t with
    | ⟨.word "log",_⟩::⟨.semi,_⟩::t => some (true,t)
    | _ => do pure (false,← take [.word "callCount",.eq,.number 0,.semi] t)
  let t ← getter method true t
  let t ← getter method false t
  let (first,t) ← trial method true t
  let (second,[]) ← trial method false t | none
  pure ⟨if method then .method else .getter,first ++ second⟩

end Read

end JsProof.Test262.AdditionPrimitive
