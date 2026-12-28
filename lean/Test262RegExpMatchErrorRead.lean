import Test262RegExpMatchErrorTerms

/-! Direct calls on literals, borrowed calls on objects, and a
poisoned argument. Setup and callback syntax must match exactly.
No extra statement or unbound argument name is admitted. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpMatchError
abbrev lexAll := RegExpMatchScan.lexAll
namespace Parser
open RegExpMatch (Pattern)
open TypedArrayBrands (Tokens)
open BigIntMethod.Parser (blockEnd)

def direct (name : String) (p : Pattern) (ts : Tokens) : Option Program := do
  let (op,tail) ← change name ts
  let (harness,xs) ← expect tail
  let (s,rest) ← RegExpMatchReject.Parser.direct name xs
  endCase rest
  return ⟨.direct p op s,harness⟩

def borrowed (name : String) (getter : Bool) (ts : Tokens) : Option Program := do
  let .rc :: .semi :: xs ← raiseBody ts | none
  let (harness,.word "RegExp" :: .dot :: .word "prototype" :: .lb :: .word "Symbol" ::
      .dot :: .word "matchAll" :: .rb :: .dot :: .word "call" :: .lp :: .word obj ::
      .comma :: .text text :: .rp :: tail) ← expect xs | none
  guard (obj = name)
  endCase (← blockEnd tail)
  return ⟨.borrowed getter text,harness⟩

def subject (name : String) (ts : Tokens) : Option Program := do
  let .comma :: tail ← raiseBody ts | none
  let .rc :: .semi :: xs ← member "toString" tail | none
  let (harness,.word pat :: .lb :: .word "Symbol" :: .dot :: .word "matchAll" :: .rb ::
      .lp :: .word arg :: .rp :: rest) ← expect xs | none
  guard (name = arg)
  endCase (← blockEnd rest)
  return ⟨.subject (← Pattern.parse pat),harness⟩

def read : Tokens → Option Program
  | .word "var" :: .word name :: .gt :: xs => do
    guard (Realm.scriptIdentifier name)
    match xs with
    | .word pat :: .semi :: tail => direct name (← Pattern.parse pat) tail
    | .lc :: .word "get" :: .lb :: .word "Symbol" :: .dot :: .word "match" :: .rb :: tail =>
      borrowed name true tail
    | .lc :: .word "toString" :: tail => borrowed name false tail
    | .lc :: .word "valueOf" :: tail => subject name tail
    | _ => none
  | _ => none

end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)
end JsProof.Test262.RegExpMatchError
