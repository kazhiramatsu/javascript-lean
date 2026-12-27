import Test262IteratorBrandRun
import Test262IteratorInput

/-! The child inherits from the actual generator instance. The borrowed
method uses one zero-argument closure over one mutable outer variable.
All bindings are fresh and all error assertions consume their arguments. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.IteratorBrand
abbrev lexAll := StringRegExpScan.lexAll
namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close blockEnd)
open IteratorObjects.Parser (source parent)

def child (name : String) : Tokens → Option Bool
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word ctor :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: .word other :: .dot :: .word "next" ::
      .lp :: .rp :: xs => do
    guard (name = other ∧ (ctor = "TypeError" ∨ ctor = "Test262Error"))
    let [] ← close none (← blockEnd xs) | none
    return decide (ctor = "TypeError")
  | _ => none

def derived : Tokens → Option Program
  | .word "var" :: .word name :: .gt :: ts => do
    guard (Realm.scriptIdentifier name)
    let (x,.semi :: .word "var" :: .word other :: .gt :: .word "Object" :: .dot ::
      .word "create" :: .lp :: .word it :: .rp :: .semi :: tail) ← source ts | none
    guard (Realm.scriptIdentifier other ∧ name ≠ other ∧ it = name)
    return .derived x (← child other tail)
  | _ => none

def requests (slot fn : String) : Nat → Tokens → Option (List Request)
  | _,[] => some []
  | n+1,.word dest :: .gt :: xs => do
    guard (dest = slot)
    let (value,.semi :: .word "assert" :: .dot :: .word "throws" :: .lp ::
      .word ctor :: .comma :: .word arg :: rest) ← StringScripts.Parser.primitive xs | none
    guard (arg = fn ∧ (ctor = "TypeError" ∨ ctor = "Test262Error"))
    let more ← requests slot fn n (← close none rest)
    return ⟨value,decide (ctor = "TypeError")⟩ :: more
  | _,_ => none

def borrowed (ts : Tokens) : Option Program := do
  let ((name,x),.word "var" :: .word slot :: .semi :: .word "var" :: .word fn :: .gt ::
    .word "function" :: .lp :: .rp :: .lc :: .word obj :: .dot :: .word "next" ::
    .dot :: .word "call" :: .lp :: .word actual :: .rp :: xs) ← parent ts | none
  guard (Realm.scriptIdentifier slot ∧ Realm.scriptIdentifier fn ∧
    name ≠ slot ∧ name ≠ fn ∧ slot ≠ fn ∧ name = obj ∧ actual = slot)
  let .semi :: tail ← blockEnd xs | none
  let rs ← requests slot fn tail.length tail
  guard (!rs.isEmpty)
  return .borrowed x rs

end Parser

def parse (ts : Lex.Tokens) : Option Program :=
  let ks := ts.map Lex.Token.kind
  Parser.derived ks <|> Parser.borrowed ks

end JsProof.Test262.IteratorBrand
