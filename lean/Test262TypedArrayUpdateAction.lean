import Test262TypedArrayUpdateFields

/-! Reflect returns the Boolean status. Object.defineProperty is
admitted only in an exception assertion, since a successful return
would expose object identity. Bare assignments do not inspect the
assignment expression's value. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000

namespace JsProof.Test262.TypedArrayUpdate.Parser
open Objects
open TypedArrayBrands (Tokens Reader)
open TypedArrayIndex.Parser (key literal descriptor field assertion)
open AccessorScripts.Parser (endAssertion)
open TypedArrayDetach.Parser (declaration distinct)

def checked (s : Scope) : Reader Op
  | .word "Reflect" :: .dot :: .word method :: xs => do
    if method == "has" then
      let (q,rest) ← assertion s.sample [] (.word "assert" :: .dot :: .word "sameValue" ::
        .lp :: .word "Reflect" :: .dot :: .word method :: xs)
      return (.query q,rest)
    let ((k,event),.comma :: xs) ← invoke s (.word "Reflect" :: .dot :: .word method :: xs) | none
    let (b,rest) ← boolean xs
    return (.edit k event (.normal b),← endAssertion rest)
  | .word base :: .dot :: .word "hasOwnProperty" :: .lp :: xs => do
    guard (base == s.sample)
    let (k,.rp :: .comma :: xs) ← key xs | none
    let (b,rest) ← boolean xs
    return (.query ⟨.has,k,.flag b⟩,← endAssertion rest)
  | .word name :: .dot :: .word prop :: .comma :: xs => do
    guard (s.captured == some name)
    let (expect,rest) ← literal xs
    return (.field (← field prop) expect,← endAssertion rest)
  | xs => do
    let (q,rest) ← assertion s.sample []
      (.word "assert" :: .dot :: .word "sameValue" :: .lp :: xs)
    return (.query q,rest)

def exception : String → Option Verdict
  | "TypeError" => some .typeError
  | "Test262Error" => some (.throwValue (.object failure))
  | _ => none

def command (s : Scope) : Reader Op
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => checked s xs
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word err :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: xs => do
    let ((k,event),.semi :: .rc :: rest) ← (invoke s xs <|> direct s xs) | none
    return (.edit k event (← exception err),← endAssertion rest)
  | xs => do
    let ((k,event),.semi :: rest) ← direct s xs | none
    return (.edit k event (.normal true),rest)

def binding (s : Scope) (name : String) (ts : Tokens) : Option (Scope × Option Op × Tokens) := do
  if let some rest := poison ts then
    guard s.poison.isNone
    return ({s with poison := some name},none,rest)
  let (k,.semi :: rest) ← descriptor s.sample ts | none
  guard s.captured.isNone
  return ({s with captured := some name},some (.capture k),rest)

def actions : Nat → Scope → Reader (List Op)
  | 0,_,_ => none
  | _+1,s,.rc :: tail => if distinct s.names then some ([],tail) else none
  | n+1,s,xs => do
    if let some (name,body) := declaration xs then
      let (next,op,rest) ← binding s name body
      let (ops,tail) ← actions n next rest
      return (op.toList ++ ops,tail)
    let (op,rest) ← command s xs
    let (ops,tail) ← actions n s rest
    return (op :: ops,tail)

end JsProof.Test262.TypedArrayUpdate.Parser
