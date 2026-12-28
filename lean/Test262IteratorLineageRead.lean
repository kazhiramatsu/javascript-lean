import Test262IteratorLineageCheck
import Test262IteratorInput

/-! One binding for each prototype. Parent queries and direct uses of
the concrete prototype are distinguished in the syntax. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.IteratorObjects.Parser
open TypedArrayBrands (Tokens Reader)

def array : Tokens → Option Tokens
  | .lb :: .rb :: .lb :: .word "Symbol" :: .dot :: .word "iterator" :: .rb ::
      .lp :: .rp :: rest => some rest
  | _ => none

def parentOpen : Tokens → Option Tokens
  | .word "Object" :: .dot :: .word "getPrototypeOf" :: .lp :: xs => some xs
  | _ => none

def arrayParent : Tokens → Option Tokens := fun ts => do
  let .rp :: tail ← array (← parentOpen ts) | none
  return tail

end JsProof.Test262.IteratorObjects.Parser

namespace JsProof.Test262.IteratorLineage
abbrev lexAll := StringRegExpScan.lexAll
namespace Parser
open TypedArrayBrands (Tokens Reader)
open IteratorObjects.Parser (parent parentOpen arrayParent)

def first (name : String) : Reader Bool
  | .word n :: .comma :: xs => do
    guard (name = n)
    return (false,xs)
  | ts => do
    let .word n :: .rp :: .comma :: xs ← parentOpen ts | none
    guard (name = n)
    return (true,xs)

def second (ts : Tokens) : Option (Bool × Tokens) := do
  if let some (.semi :: rest) := arrayParent ts then return (false,rest)
  let .rp :: .semi :: rest ← arrayParent (← parentOpen ts) | none
  return (true,rest)

def read (ts : Tokens) : Option Program := do
  let ((name,x),.word "var" :: .word other :: .gt :: xs) ← parent ts | none
  guard (Realm.scriptIdentifier other ∧ name ≠ other)
  let (deep,.word "assert" :: .dot :: .word "sameValue" :: .lp :: t) ← second xs | none
  let (up,.word r :: tail) ← first name t | none
  guard (other = r)
  let [] ← BigIntMethod.Parser.close none tail | none
  return ⟨x,deep,up⟩

end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)

end JsProof.Test262.IteratorLineage
