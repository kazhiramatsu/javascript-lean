import Test262RegExpMatchPoisonRun
import Test262RegExpMatchErrorRead

/-! A real function expression in the computed species slot. The
returned expression defines an accessor on a new regular expression.
The final call and an optional assertion of a throw are distinct. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpMatchPoison
abbrev lexAll := RegExpMatchScan.lexAll
namespace Parser
open Objects
open RegExpMatch
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd)
open RegExpMatchError.Parser (raiseBody expect endCase)
open RegExpMatchReject.Parser (direct)

def result : Reader Return
  | .word "return" :: .word "Object" :: .dot :: .word "defineProperty" :: .lp ::
      .word literalName :: .comma :: .text property :: .comma :: .lc :: .word "get" :: tail => do
    let .rc :: .rp :: rest ← raiseBody tail | none
    let .rc :: .semi :: xs ← blockEnd rest | none
    let f ← RegExpFlags.order.find? (fun f => decide (f.key = .string property))
    return (⟨← Literal.read literalName,f⟩,xs)
  | _ => none

def install (name : String) : Reader Return
  | .word receiver :: .dot :: .word "constructor" :: .gt :: .lc :: .lb ::
      .word "Symbol" :: .dot :: .word "species" :: .rb :: .colon :: .word "function" ::
      .lp :: .rp :: .lc :: tail => do
    guard (receiver = name)
    result tail
  | _ => none

def invoke (name : String) : Tokens → Option (Values.Text × Bool)
  | .word obj :: .lb :: .word "Symbol" :: .dot :: .word "matchAll" :: .rb ::
      .lp :: .text subject :: .rp :: tail => do
    guard (obj = name)
    match tail with
    | [] | [.semi] => pure ()
    | _ => none
    return (subject,false)
  | xs => do
    let (_,tail) ← expect xs
    let (subject,rest) ← direct name tail
    endCase rest
    return (subject,true)

def read : Tokens → Option Program
  | .word "var" :: .word name :: .gt :: .word pat :: .semi :: xs => do
    guard (Realm.scriptIdentifier name)
    let (value,tail) ← install name xs
    let (s,expectThrow) ← invoke name tail
    return ⟨← Literal.read pat,value,s,expectThrow⟩
  | _ => none

end Parser
def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpMatchPoison
