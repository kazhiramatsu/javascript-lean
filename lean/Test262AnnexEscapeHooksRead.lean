import Test262AnnexEscapeHooksProgram

/-!
The full Script grammar preserves the restricted productions after throw and return, including intervening comments. User callbacks cannot name earlier objects, change bindings beyond the logged append, or alter the intrinsic conversion machinery.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexEscapeHooks
open JsProof.Values (Text)
open JsProof.Objects
open GeneratorMeta (key fn hidden num str V)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken)
open AnnexEscape (Native Signature signature)
open Assignments (ascii)

open AsyncFromSync (start)
abbrev lex := AsyncFromSync.lexAll

namespace Read

def native : Tokens → Option (Native × Tokens)
  | ⟨.word "escape",_⟩::ts => some (.encode,ts)
  | ⟨.word "unescape",_⟩::ts => some (.decode,ts)
  | _ => none

def same : List Lexeme := [.word "assert",.dot,.word "sameValue",.lp]

def caught (x : Input) (name : String) (ts : Tokens) : Option Program := do
  let ts ← take [.word "assert",.dot,.word "throws",.lp] ts
  let (e,ts) ← match ts with
    | ⟨.word "TypeError",_⟩::t => some (Expect.typeError,t)
    | ⟨.word "Test262Error",_⟩::t => some (Expect.testError,t)
    | _ => none
  let (k,ts) ← native (← take [.comma,.word "function",.lp,.rp,.lc] ts)
  let [] ← take [.lp,.word name,.rp,.semi,.rc,.rp,.semi] ts | none
  return .one k x e

def symbol (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "s",.eq,.word "Symbol",.lp,.str [],.rp,.semi] ts
  caught .symbol "s" ts

def throwHead (ts : Tokens) : Option Tokens := do
  take [.word "new",.word "Test262Error",.lp] (← start "throw" ts)

def poison (name : String) (ts : Tokens) : Option (Text × Tokens) := do
  let ts ← take [.word name,.lp,.rp,.lc] ts
  let (s,ts) ← textToken (← throwHead ts)
  return (s,← take [.rp,.semi,.rc,.comma] ts)

def exotic (ts : Tokens) : Option Program := do
  let (s,ts) ← poison "toString" ts
  let (v,ts) ← poison "valueOf" ts
  let ts ← take [.lb,.word "Symbol",.dot,.word "toPrimitive",.rb,.lp,.rp,.lc] ts
  let ts ← start "return" ts
  if let some rest := take [.word "function",.lp,.rp,.lc,.rc,.semi,.rc,.rc,.semi] ts then
    caught (.exotic s v none) "obj" rest
  else
    let (answer,ts) ← textToken ts
    let (k,ts) ← native (← take ([.semi,.rc,.rc,.semi] ++ same) ts)
    let (expected,ts) ← textToken (← take [.lp,.word "obj",.rp,.comma] ts)
    let [] ← take [.rp,.semi] ts | none
    return .one k (.exotic s v (some answer)) (.text expected)

def raises (ts : Tokens) : Option Program := do
  let ts ← throwHead (← take [.word "toString",.colon,.word "function",.lp,.rp,.lc] ts)
  caught .raises "obj" (← take [.rp,.semi,.rc,.rc,.semi] ts)

def log (name : String) : List Lexeme :=
  [.word "function",.lp,.rp,.lc,.word "log",.addEq,.str (ascii name),.semi]

def row (m : Order) (ts : Tokens) : Option (Native × Text × Tokens) := do
  let ts ← take [.word "log",.eq,.str [],.semi,.word "obj",.eq,.lc,.word "toString",.colon] ts
  let ts ← match m with
    | .skip => take [.word "null"] ts
    | .string => take (log "toString" ++ [.rc]) ts
    | .retry => do
      let ts ← start "return" (← take (log "toString") ts)
      take [.lc,.rc,.semi,.rc] ts
  let (k,ts) ← native (← take ([.comma,.word "valueOf",.colon] ++ log "valueOf" ++
    [.rc,.rc,.semi]) ts)
  let ts ← take ([.lp,.word "obj",.rp,.semi] ++ same ++ [.word "log",.comma]) ts
  let (s,ts) ← textToken ts
  return (k,s,← take [.rp,.semi] ts)

def sequence (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "log",.comma,.word "obj",.semi] ts
  let (k,a,ts) ← row .string ts
  let (l,b,ts) ← row .skip ts
  let (m,c,[]) ← row .retry ts | none
  guard (k.name = l.name ∧ l.name = m.name)
  return .sequence k a b c

end Read

def parse (ts : Tokens) : Option Program := do
  if let some fields := take [.word "var",.word "obj",.eq,.lc] ts then
    Read.exotic fields <|> Read.raises fields
  else Read.symbol ts <|> Read.sequence ts

end JsProof.Test262.AnnexEscapeHooks
