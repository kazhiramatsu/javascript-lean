import Test262AdditionPrimitiveRead

/-!
Parse the shared closure once and require a nonempty list of additions for every subsequent value of the captured binding. Number, text, well-known symbol, fresh object and arguments results have distinct constructors.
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

namespace Read

def payload (ts : Tokens) : Option (Payload × Tokens) := do
  if let some t := take [.lc,.rc,.semi] ts then return (.ordinary,t)
  if let some t := take (symbol ++ [.semi]) ts then return (.data .symbol,t)
  if let some t := take ([.lp] ++ fnHead) ts then
    let t ← start "return" t
    let t ← take [.word "arguments",.semi,.rc,.lp,.rp,.rp,.semi] t
    return (.arguments,t)
  let (v,t) ← atom ts
  pure (.data v,← take [.semi] t)

def pair (ts : Tokens) : Option (Atom × Atom × Tokens) := do
  if let some t := take [.word "y",.plus] ts then
    let (v,t) ← atom t
    return (.first,v,t)
  let (v,t) ← atom ts
  pure (v,.first,← take [.plus,.word "y"] t)

def result (ts : Tokens) : Option (Action × Tokens) := do
  if let some t := take same ts then
    let (a,b,t) ← pair t
    let (v,t) ← atom (← take [.comma] t)
    return (.add a b (.same v),← take [.rp,.semi] t)
  let t ← take (throws ++ [.word "TypeError",.comma] ++ fnHead) ts
  let (a,b,t) ← pair t
  pure (.add a b .typeError,← closeMessage (← take [.semi,.rc] t))

def tail : Nat → Tokens → Option (List Action)
  | _,[] => some []
  | 0,_::_ => none
  | n+1,first::more => do
    let ts := first::more
    if let some t := take [.word "retVal",.eq] ts then
      let (v,t) ← payload t
      let (a,t) ← result t
      return .store v::a::(← tail n t)
    let (a,t) ← result ts
    pure (a::(← tail n t))

def outcome (ts : Tokens) : Option Program := do
  let t ← take ([.word "var",.word "y",.eq,.lc,.rc,.semi,
    .word "var",.word "retVal",.semi] ++ lvalue "y") ts
  let t ← start "return" t
  let t ← take [.word "retVal",.semi,.rc,.semi,.word "retVal",.eq] t
  let (v,t) ← payload t
  let (a,t) ← result t
  pure ⟨.outcome,.store v::a::(← tail t.length t)⟩

end Read

def parse (ts : Tokens) : Option Program := Read.fails ts <|> Read.inspect ts <|> Read.outcome ts

end JsProof.Test262.AdditionPrimitive
