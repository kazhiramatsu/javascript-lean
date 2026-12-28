import Test262RegExpMatchRejectRun
import Test262RegExpWordInput

/-! A single helper reads the current receiver and calls @@matchAll.
A function expression assigned to a variable requires either a real
semicolon or an eligible line terminator. No captured name is rebound. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpMatchReject.Parser
open RegExpWord.Parser (fresh)
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd)

structure Names where
  gate : Gate
  variableName : String
  helper : String
  text : Values.Text

def direct (name : String) : Reader Values.Text
  | .word obj :: .lb :: .word "Symbol" :: .dot :: .word "matchAll" :: .rb ::
      .lp :: .text text :: .rp :: xs => do
    guard (name = obj)
    return (text,← blockEnd xs)
  | _ => none

def borrowed (name : String) : Reader Names
  | .word "var" :: .word fn :: .gt :: .word "function" :: .lp :: .rp :: .lc ::
      .word "RegExp" :: .dot :: .word "prototype" :: .lb :: .word "Symbol" :: .dot ::
      .word "matchAll" :: .rb :: .dot :: .word "call" :: .lp :: .word obj :: .comma ::
      .text text :: .rp :: tail => do
    guard (name = obj ∧ fresh [name] fn)
    let .semi :: xs ← blockEnd tail | none
    return (⟨.borrowed,name,fn,text⟩,xs)
  | _ => none

def initialized (name : String) : Reader Names
  | .word "function" :: .word fn :: .lp :: .rp :: .lc :: xs => do
    guard (fresh [name] fn)
    let (s,tail) ← direct name xs
    let rest := match tail with | .semi :: ts => ts | ts => ts
    return (⟨.constructor,name,fn,s⟩,rest)
  | .word "var" :: .word holder :: .gt :: .lc :: .rc :: .semi :: .word obj ::
      .dot :: .word "constructor" :: .gt :: .word rhs :: .semi :: .word "var" ::
      .word fn :: .gt :: .word "function" :: .lp :: .rp :: .lc :: xs => do
    guard (fresh [name] holder ∧ fresh [name,holder] fn ∧ obj = name ∧ rhs = holder)
    let (s,.semi :: tail) ← direct name xs | none
    return (⟨.species,holder,fn,s⟩,tail)
  | _ => none

def setup : Reader Names
  | .word "var" :: .word name :: .semi :: xs => do
    guard (fresh [] name)
    borrowed name xs
  | .word "var" :: .word name :: .gt :: .word "/./" :: .semi :: xs => do
    guard (fresh [] name)
    initialized name xs
  | _ => none

def kinds (brace : Bool) : Lex.Tokens → Tokens
  | [] => []
  | t :: ts =>
    let closed := match t.kind with | .rc => true | _ => false
    let tail := t.kind :: kinds closed ts
    let word := match t.kind with | .word _ => true | _ => false
    if brace && t.line && word then .semi :: tail else tail

end JsProof.Test262.RegExpMatchReject.Parser
