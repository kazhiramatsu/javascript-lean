import Test262AsyncYieldIdentifierClients
import Test262BindingLex
import Test262AsyncFromSyncSyntax

/-!
Sloppy Script generator declarations, expressions and object methods. The common destructuring scanner recognizes contiguous ellipses and keeps line information through comments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldIdentifier
open JsProof.Test262.Runtime (Lexeme)
open AsyncFromSync (take start tight numberToken)
open GeneratorMeta (ascii num)
abbrev Tokens := Runtime.Tokens
def lexAll := Destructuring.lexAll

deriving instance Lean.ToExpr for Sources
deriving instance Lean.ToExpr for Body
deriving instance Lean.ToExpr for Layout
deriving instance Lean.ToExpr for Fields
deriving instance Lean.ToExpr for Check
deriving instance Lean.ToExpr for Program

def limit (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,ts) ← numberToken ts
  guard (n ≤ 1000)
  return (n,ts)

def asyncPrefix (ts : Tokens) : Option (Bool × Tokens) := do
  match take [.word "async"] ts with
  | some ts => pure (true,← tight ts)
  | none => pure (false,ts)

def parameters : List Lexeme := [.lp,.rp,.lc,.word "callCount",.addEq,.number 1,.semi]

def header (ts : Tokens) : Option (Layout × Bool × Tokens) := do
  let ts ← take [.word "var",.word "callCount",.eq,.number 0,.semi] ts
  match take [.word "var",.word "gen",.eq] ts with
  | none =>
    let (asyn,ts) ← asyncPrefix ts
    let ts ← take [.word "function",.star,.word "gen"] ts
    pure (.declaration,asyn,← take parameters ts)
  | some ts =>
    match take [.lc] ts with
    | some ts =>
      let (asyn,ts) ← asyncPrefix ts
      let ts ← take [.star,.word "method"] ts
      pure (.method,asyn,← take parameters ts)
    | none =>
      let (asyn,ts) ← asyncPrefix ts
      let ts ← take [.word "function",.star] ts
      match take [.word "g"] ts with
      | some ts => pure (.named,asyn,← take parameters ts)
      | none => pure (.anonymous,asyn,← take parameters ts)

def endDefinition : Layout → List Lexeme
  | .method => [.rc,.rc,.dot,.word "method",.semi]
  | .declaration => [.rc]
  | _ => [.rc,.semi]

/-- Clear the Yield parameter only for the ordinary function's body.
The immediately following argument list uses the generator's Yield. -/
def inner (strict spread : Bool) (ts : Tokens) : Option Tokens := do
  let ts ← take [.lp,.word "function",.lp,.word "arg",.rp,.lc,.word "var"] ts
  guard (bindingAllowed strict .nested)
  let ts ← take [.word "yield",.eq,.word "arg"] ts
  let ts ← if spread then pure ts else take [.plus,.number 1] ts
  let ts ← start "return" (← take [.semi] ts)
  let ts ← if spread then take [.lc,.word "...",.word "yield",.rc] ts
    else take [.word "yield"] ts
  guard (!bindingAllowed strict .operand)
  take [.semi,.rc,.lp,.word "yield",.rp,.rp] ts

def definition (strict spread : Bool) (form : Layout) (ts : Tokens) : Option Tokens := do
  let ts ← if spread then do
    let ts ← start "yield" ts
    let ts ← start "yield" (← take [.lc,.word "..."] ts)
    let ts ← take [.word "yield",.comma,.word "..."] ts
    take [.comma,.word "...",.word "yield",.comma,.rc] (← inner strict true ts)
  else do
    inner strict false (← start "return" ts)
  take (endDefinition form) ts

def iterator : List Lexeme :=
  [.word "var",.word "iter",.eq,.word "gen",.lp,.rp,.semi]

def nextToken : List Lexeme := [.word "iter",.dot,.word "next",.lp]

def endNext : List Lexeme := [.rp,.semi]

def beginItem : List Lexeme := [.word "var",.word "item",.eq]

def spreadArgs (ts : Tokens) : Option (Sources × Tokens) := do
  let ts ← take (iterator ++ nextToken ++ endNext ++ nextToken ++ endNext ++ nextToken) ts
  let (x,ts) ← limit (← take [.lc,.word "x",.colon] ts)
  let (a₁,ts) ← limit (← take [.comma,.word "a",.colon] ts)
  let (b₁,ts) ← limit (← take [.comma,.word "b",.colon] ts)
  let (s₁,ts) ← limit (← take [.comma,.lb,.word "s",.rb,.colon] ts)
  let ts ← take ([.rc] ++ endNext ++ nextToken) ts
  let (y,ts) ← limit (← take [.lc,.word "y",.colon] ts)
  let (a₂,ts) ← limit (← take [.comma,.word "a",.colon] ts)
  let (b₂,ts) ← limit (← take [.comma,.word "b",.colon] ts)
  let (s₂,ts) ← limit (← take [.comma,.lb,.word "s",.rb,.colon] ts)
  let ts ← take ([.rc] ++ endNext ++ beginItem ++ nextToken) ts
  let (z,ts) ← limit (← take [.lc,.word "z",.colon] ts)
  let (b₃,ts) ← limit (← take [.comma,.word "b",.colon] ts)
  let ts ← take ([.rc] ++ endNext) ts
  return (⟨num x,num a₁,num b₁,num s₁,num y,num a₂,num b₂,num s₂,num z,num b₃⟩,ts)

end JsProof.Test262.AsyncYieldIdentifier
