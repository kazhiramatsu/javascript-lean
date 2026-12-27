import Test262AsyncDelegateSyntax

/-!
A saved object is thrown by the delegated expression, or a native
Promise.reject(error) reaches the outer generator. A source-level catch
differs from the second argument of then by an actual forwarding job.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncReject
open AsyncDelegate (Form Expected)
open Destructuring.Read (take)

abbrev Tokens := AsyncDelegate.Tokens
abbrev Reader := AsyncDelegate.Reader
abbrev lexAll := AsyncDelegate.lexAll

inductive Producer where
  | nested
  | array
  deriving Lean.ToExpr, DecidableEq

inductive Use where
  | delegate
  | loop
  deriving Lean.ToExpr, DecidableEq

inductive Source where
  | expression
  | direct
  | via (producer : Producer) (use : Use)
  deriving Lean.ToExpr, DecidableEq

inductive Listener where
  | separate
  | inlineThen (extraDone : Bool)
  deriving Lean.ToExpr, DecidableEq

structure Program where
  source : Source
  form : Form
  listener : Listener
  expected : Expected
  expectedCount : Nat
  deriving Lean.ToExpr, DecidableEq

inductive Prelude where
  | throwing
  | simple
  | iterator (p : Producer)

def raiseCall := take [.word "Promise",.dot,.word "reject",.lp,.word "error",.rp]

def afterYield : Tokens → Option Tokens
  | ⟨.word "yield",_⟩ :: ⟨k,false⟩ :: ts => some (⟨k,false⟩ :: ts)
  | _ => none

def unreachableLiteral : Tokens → Option Tokens
  | ⟨.str _,_⟩ :: ts => some ts
  | _ => none

def rejectedYield (ts : Tokens) : Option Tokens := do
  let ts ← take [.semi] (← raiseCall (← afterYield ts))
  take [.semi,.rc] (← unreachableLiteral (← afterYield ts))

def nested : Tokens → Option Tokens
  | ⟨.word "async",_⟩ :: ⟨.word "function",false⟩ :: ts => do
    rejectedYield (← take [.star,.word "readFile",.lp,.rp,.lc] ts)
  | _ => none

def array (ts : Tokens) : Option Tokens := do
  let ts ← raiseCall (← take [.word "let",.word "iterable",.eq,.lb] ts)
  take [.rb,.semi] (← unreachableLiteral (← take [.comma] ts))

def throwExpr (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "var",.word "obj",.eq,.lc,.rc,.semi,.word "var",.word "abrupt",
    .eq,.word "function",.lp,.rp,.lc,.word "throw"] ts
  let ⟨.word "obj",false⟩::ts := ts | none
  take [.semi,.rc,.semi] ts

def prelude (ts : Tokens) : Option (Prelude × Tokens) := do
  if let some tail := throwExpr ts then return (.throwing,tail)
  let ts ← take [.word "let",.word "error",.eq,.word "new",.word "Error",.lp,.rp,.semi] ts
  if let some tail := nested ts then return (.iterator .nested,tail)
  if let some tail := array ts then return (.iterator .array,tail)
  return (.simple,ts)

def acquire (p : Producer) :=
  match p with
  | .nested => take [.word "readFile",.lp,.rp]
  | .array => take [.word "iterable"]

def useIterator (p : Producer) (ts : Tokens) : Option (Source × Tokens) := do
  if let some ts := afterYield ts then
    let ts ← acquire p (← take [.star] ts)
    return (.via p .delegate,← take [.semi,.rc] ts)
  let localName := match p with | .nested => "line" | .array => "value"
  let ts ← take [.word "for",.word "await",.lp,.word "let",.word localName,.word "of"] ts
  let ts ← afterYield (← take [.rp,.lc] (← acquire p ts))
  return (.via p .loop,← take [.word localName,.semi,.rc,.rc] ts)

def body (init : Prelude) (ts : Tokens) : Option (Source × Tokens) := do
  let ts ← take [.lp,.rp,.lc,.word "callCount",.addEq,.number 1,.semi] ts
  match init with
  | .throwing =>
    let ts ← take [.star,.word "abrupt",.lp,.rp,.semi] (← afterYield ts)
    return (.expression,← take [.rc] (← AsyncDelegate.raiseTest ts))
  | .simple => return (.direct,← rejectedYield ts)
  | .iterator p => useIterator p ts

theorem no_yield_asi (k : Runtime.Lexeme) (rest : Tokens) (line : Bool) :
    afterYield (⟨.word "yield",line⟩ :: ⟨k,true⟩ :: rest) = none := rfl

end JsProof.Test262.AsyncReject
