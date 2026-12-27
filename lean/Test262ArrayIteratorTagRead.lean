import Test262ArrayIteratorTagRun
import Test262IteratorLineageRead

/-! Distinguish direct symbol access on the prototype from borrowing
Object.prototype.toString on the actual generator. No free aliases. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.ArrayIteratorTag
abbrev lexAll := StringRegExpScan.lexAll
namespace Parser
open IteratorObjects.Parser (array arrayParent)
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close)
open Values (Text)

def name : Reader String
  | .word "var" :: .word id :: .gt :: tail => do
    guard (Realm.scriptIdentifier id)
    return (id,tail)
  | _ => none

def assertion : Reader Text
  | .semi :: .word "assert" :: .dot :: .word "sameValue" :: .lp :: .text v :: .comma :: tail =>
    some (v,tail)
  | _ => none

def tag (ts : Tokens) : Option (String × Text × Tokens) := do
  let (n,xs) ← name ts
  let (s,.word p :: .lb :: .word "Symbol" :: .dot :: .word "toStringTag" ::
    .rb :: tail) ← assertion (← arrayParent xs) | none
  guard (n = p)
  return (n,s,← close none tail)

def read (ts : Tokens) : Option Program := do
  if let some (_,s,[]) := tag ts then return .tag s
  let (n,xs) ← name ts
  let (s,.word "Object" :: .dot :: .word "prototype" :: .dot :: .word "toString" ::
    .dot :: .word "call" :: .lp :: .word p :: .rp :: tail) ← assertion (← array xs) | none
  guard (n = p)
  let [] ← close none tail | none
  return .rendered s

end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)

end JsProof.Test262.ArrayIteratorTag
