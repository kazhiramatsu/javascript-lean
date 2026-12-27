import Test262AsyncActivationPost
import Test262AsyncFromSyncSyntax

/-!
Full Script token consumption for the pristine intrinsic fragment.
Fixed binding names keep helper calls and the global receiver distinct.
Disallow a line terminator (including through a block comment) in the
async function prefix. Every numeric payload is a small natural.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncActivation
open JsProof.Test262.Runtime (Lexeme)
open AsyncFromSync (take tight finish numberToken booleanToken)
open GeneratorMeta (ascii)

deriving instance Lean.ToExpr for Writes
deriving instance Lean.ToExpr for Program

def lexAll := AsyncFromSync.lexAll
abbrev Tokens := Runtime.Tokens

def functionHead (ts : Tokens) : Option Tokens := do
  let ts ← tight (← take [.word "async"] ts)
  take [.word "function",.word "foo",.lp] ts

def done : List Lexeme :=
  [.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi]

def emptyCall (declaration : Bool) (ts : Tokens) : Option Program := do
  let [] ← take [.word "assert",.lp,.word "p",.word "instanceof",.word "Promise",.comma,
    .str (ascii "async functions return promise instances"),.rp,.semi] ts | none
  return .fresh declaration

def anonymous (ts : Tokens) : Option Program := do
  let ts ← tight (← take [.word "var",.word "p",.eq,.word "async"] ts)
  emptyCall false (← take [.word "function",.lp,.rp,.lc,.rc,.lp,.rp,.semi] ts)

def named (ts : Tokens) : Option Program := do
  emptyCall true (← take [.rp,.lc,.rc,.semi,.word "var",.word "p",.eq,.word "foo",.lp,
    .rp,.semi] (← functionHead ts))

def rejection (ts : Tokens) : Option Program := do
  let ts ← functionHead (← take [.word "var",.word "y",.eq,.word "null",.semi] ts)
  let [] ← take [.word "x",.eq,.word "y",.lp,.rp,.rp,.lc,.rc,
    .word "foo",.lp,.rp,.dot,.word "then",.lp,.word "function",.lp,.rp,.lc,
    .word "$DONE",.lp,.str (ascii "promise should be rejected"),.rp,.semi,.rc,.comma,
    .word "function",.lp,.rp,.lc,.word "$DONE",.lp,.rp,.semi,.rc,.rp,.semi] ts | none
  return .expectRejection

def same : List Lexeme := [.word "assert",.dot,.word "sameValue",.lp]

def globalCall (ts : Tokens) : Option Program := do
  let ts ← functionHead (← take [.word "var",.word "glob",.eq,.word "this",.semi] ts)
  let ts ← take ([.rp,.lc] ++ same ++ [.word "this",.comma,.word "glob",.rp]) ts
  let [] ← take [.rc,.word "asyncTest",.lp,.word "foo",.rp,.semi] (← finish ts) | none
  return .direct

def explicitCall (ts : Tokens) : Option Program := do
  let ts ← take ([.word "a",.rp,.lc] ++ same ++ [.word "this",.comma,.word "a",.rp])
    (← functionHead ts)
  let [] ← take ([.rc,.word "var",.word "obj",.eq,.lc,.rc,.semi,
    .word "foo",.dot,.word "call",.lp,.word "obj",.comma,.word "obj",.rp] ++ done)
    (← finish ts) | none
  return .receives

def small (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,ts) ← numberToken ts
  guard (n ≤ 1000)
  return (n,ts)

def initializer (ts : Tokens) : Option (Option Nat × Tokens) := do
  match take [.eq] ts with
  | none => pure (none,ts)
  | some us =>
    let (n,vs) ← small us
    pure (some n,vs)

def indexZero : List Lexeme := [.word "arguments",.lb,.number 0,.rb]

def writes (ts : Tokens) : Option Program := do
  let (optional,ts) ← initializer (← take [.word "a"] (← functionHead ts))
  let (i,ts) ← small (← take ([.rp,.lc] ++ indexZero ++ [.eq]) ts)
  let (a,ts) ← small (← take ([.semi] ++ same ++ [.word "a",.comma]) ts)
  let (p,ts) ← small (← take [.rp,.semi,.word "a",.eq] ts)
  let (b,ts) ← small (← take ([.semi] ++ same ++ indexZero ++ [.comma]) ts)
  let (n,ts) ← small (← take [.rp,.semi,.rc,.word "foo",.lp] ts)
  let [] ← take ([.rp] ++ done) ts | none
  return .arguments ⟨optional,i,a,p,b,n⟩

def parse (ts : Tokens) : Option Program :=
  anonymous ts <|> named ts <|> rejection ts <|> globalCall ts <|> explicitCall ts <|> writes ts

/-- Deliberately a distinct reader. This body cannot be proposed as a
successful asynchronous test by the regular program parser. -/
def parseFault (ts : Tokens) : Option Bool := do
  let ts ← functionHead (← take [.word "let",.word "called",.semi] ts)
  let (b,ts) ← booleanToken (← take [.rp,.lc,.word "called",.eq] ts)
  let [] ← take [.semi,.word "await",.word "new",.word "Promise",.lp,.rp,.semi,.rc,
    .word "foo",.lp,.rp,.semi,.word "assert",.lp,.word "called",.rp,.semi] ts | none
  return b

end JsProof.Test262.AsyncActivation
