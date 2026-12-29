import Test262AggregateIterRun
import Test262GlobalPrimitiveRead

/-!
Consume the supported getter and method bodies recursively. Enforce the no-line-terminator restrictions on return values, throw expressions and arrow function syntax. Each assertion names its actual input. The expected exception is a separate input to the semantic checker.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AggregateIter
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorCause (hidden)
open Assignment.Closing (Hooks)
open Keyed.Constructor (Reason nextKey doneKey valueKey)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GlobalVisibility (take)
open GlobalPrimitive (numberLit string message)

def lex (s : String) : Result Tokens :=
  let input := bytes s
  match Runtime.Lex.scan false (input.length+1) false input with
  | none => reject "aggregate-iter" "unsupported token"
  | some ts => .ok ts

def tagName := [Lexeme.lb,.word "Symbol",.dot,.word "iterator",.rb]
def methodHead := [Lexeme.lp,.rp,.lc]
def finishMethod := [Lexeme.semi,.rc]
def ends := [Lexeme.rc,.semi]
def attempt := [Lexeme.word "assert",.dot,.word "throws",.lp]

def raises (ts : Tokens) : Option Tokens := do
  let ⟨.word "throw",_⟩::⟨.word "new",false⟩::t := ts | none
  take [.word "Test262Error",.lp,.rp,.semi,.rc] t

def returnsObject (ts : Tokens) : Option Tokens := do
  let ⟨.word "return",_⟩::⟨.lc,false⟩::t := ts | none
  pure t

def getterBody (whereAt : Bool) (ts : Tokens) : Option (Failure × Tokens) := do
  match ts with
  | ⟨.word "throw",_⟩::_ =>
    return (if whereAt then .methodGetThrows else .nextGetThrows,← raises ts)
  | _ =>
    let t ← returnsObject ts
    return (if whereAt then .methodNotCallable else .nextNotCallable,← take [.rc,.semi,.rc] t)

def primitive (atMethod : Bool) (ts : Tokens) : Option (Failure × Tokens) := do
  match ts with
  | ⟨.word "throw",_⟩::_ =>
    return (if atMethod then .methodThrows else .nextThrows,← raises ts)
  | ⟨.word "return",_⟩::⟨.word "undefined",false⟩::t =>
    return (if atMethod then .methodUndef else .nextUndef,← take finishMethod t)
  | ⟨.word "return",_⟩::⟨.str s,false⟩::t =>
    return (if atMethod then .methodText s else .nextText s,← take finishMethod t)
  | _ => none

def nextBody (ts : Tokens) : Option (Failure × Tokens) := do
  match ts with
  | ⟨.word "get",_⟩::t => getterBody false (← take ([.word "next"] ++ methodHead) t)
  | _ =>
    let t ← take ([.word "next"] ++ methodHead) ts
    match returnsObject t with
    | none => primitive false t
    | some more =>
      let u ← raises (← take ([.word "get",.word "done"] ++ methodHead) more)
      return (.doneThrows,← take [.rc,.semi,.rc] u)

def readFailure (ts : Tokens) : Option (Failure × Tokens) := do
  match ts with
  | ⟨.word "get",_⟩::t => getterBody true (← take (tagName ++ methodHead) t)
  | _ =>
    let t ← take (tagName ++ methodHead) ts
    match returnsObject t with
    | none => primitive true t
    | some more =>
      let (f,u) ← nextBody more
      -- §12.10.1. After the complete object expression, } closes the
      -- method even if the semicolon was inserted just before that brace.
      let close ← take [.rc] u
      let rest ← take [.semi,.rc] close <|> take [.rc] close
      return (f,rest)

def arrow (ts : Tokens) : Option Tokens := do
  let ⟨.arrow,false⟩::⟨.lc,_⟩::u ← take [.comma,.lp,.rp] ts | none
  pure u

def unitCase (ts : Tokens) : Option (Check × Tokens) := do
  let ⟨.word "var",_⟩::⟨.word label,_⟩::⟨.eq,_⟩::⟨.lc,_⟩::t := ts | none
  let (f,a) ← readFailure t
  let ⟨.word kind,_⟩::b ← take (ends ++ attempt) a | none
  let user ← match kind with
    | "Test262Error" => some true
    | "TypeError" => some false
    | _ => none
  let c ← take [.word "var",.word "obj",.eq,.word "new",.word "AggregateError",.lp,.word label,
    .rp,.semi,.rc] (← arrow b)
  return (⟨label,f,user⟩,← message c)

def casesRead : Nat → Tokens → Option (List Check)
  | 0,_ => none
  | _+1,[] => some []
  | n+1,t => do
    let (x,u) ← unitCase t
    return x :: (← casesRead n u)

end JsProof.Test262.AggregateIter
