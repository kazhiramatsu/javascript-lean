import Test262StringCreationInput

/-! Full consumption of either a sequence of harness comparisons or
a legacy single-binding script. Name matching is checked again at
each test, diagnostic and reassignment. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.StringCreation
abbrev lexAll := StringCreationScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd close)

def message (name : String) : Tokens → Option Tokens
  | .rp :: tail => blockEnd tail
  | .sign false :: .text _ :: tail => message name tail
  | .sign false :: .word "typeof" :: .word localName :: tail
  | .sign false :: .word localName :: .dot :: .word "constructor" :: tail
  | .sign false :: .word localName :: tail => do
    guard (name = localName)
    message name tail
  | _ => none

def diagnostic (name : String) : Tokens → Option Tokens
  | .rp :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" ::
      .lp :: .text _ :: tail => message name tail
  | _ => none

def condition (name : String) : Reader Test
  | .word "typeof" :: .word id :: .equal true true :: .text s :: tail => do
    guard (name = id)
    return (.typeOf s,tail)
  | .word id :: .dot :: .word "constructor" :: .equal true true :: .word "String" :: tail => do
    guard (name = id)
    return (.constructorIsString,tail)
  | .bang :: .lp :: .word "String" :: .dot :: .word "prototype" :: .dot ::
      .word "isPrototypeOf" :: .lp :: .word id :: .rp :: .rp :: tail => do
    guard (name = id)
    return (.prototypeInChain,tail)
  | .word id :: .equal strict negate :: xs => do
    guard (name = id)
    let (s,rest) ← text xs
    return (.compareText strict negate s,rest)
  | _ => none

def tests (name : String) : Nat → Reader (List Test)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    let .word "if" :: .lp :: xs := ts | return ([],ts)
    let (x,tail) ← condition name xs
    let (next,rest) ← tests name n (← diagnostic name tail)
    return (x :: next,rest)

def legacy (name : String) : Reader Row := fun ts => do
  let (call,.semi :: xs) ← invocation ts | none
  let (x :: more,rest) ← tests name (xs.length+1) xs | none
  return (⟨call,.checks x more⟩,rest)

def assign (name : String) : Nat → Tokens → Option Program
  | 0,_ => none
  | _+1,[] => some []
  | n+1,.word "var" :: .word id :: .gt :: xs
  | n+1,.word id :: .gt :: xs => do
    guard (name = id)
    let (row,tail) ← legacy name xs
    return row :: (← assign name n tail)
  | _,_ => none

def assertion : Reader Row
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let (call,.comma :: ys) ← invocation xs | none
    let (s,tail) ← text ys
    return (⟨call,.checks (.same s) []⟩,← close none tail)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" ::
      .comma :: .word "function" :: .lp :: .rp :: .lc :: xs => do
    let (call,tail) ← invocation xs
    return (⟨call,.typeError⟩,← close none (← blockEnd tail))
  | _ => none

def assertions : Nat → Tokens → Option Program
  | 0,_ => none
  | _+1,[] => some []
  | n+1,ts => do
    let (row,tail) ← assertion ts
    return row :: (← assertions n tail)

def program : Tokens → Option Program
  | [] => none
  | .word "var" :: .word name :: .gt :: xs => do
    guard (Realm.scriptIdentifier name && !["undefined","arguments","eval","assert"].contains name)
    let (row,tail) ← legacy name xs
    return row :: (← assign name (tail.length+1) tail)
  | ts => assertions (ts.length+1) ts

end Parser
def parse (ts : Lex.Tokens) := Parser.program (ts.map Lex.Token.kind)

end JsProof.Test262.StringCreation
