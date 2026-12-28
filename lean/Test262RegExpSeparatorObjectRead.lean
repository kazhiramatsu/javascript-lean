import Test262RegExpSeparatorObjectRun

/-! The closed hook contains one return or throw with a same-line
regexp literal. A normal completion of split would reach a separate
harness call, whose code is unreachable by the conversion theorem. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpSeparatorObject
abbrev lexAll := RegExpScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens Reader)
open RegExpNumberSplit.Parser (declaration assignment literal)

def lineSafe : Lex.Tokens → Bool
  | [] => true
  | ⟨.word "throw",_,_⟩ :: ⟨_,_,true⟩ :: _ => false
  | ⟨.word "return",_,_⟩ :: ⟨_,_,true⟩ :: _ => false
  | _ :: tail => lineSafe tail

def action : Reader Method
  | .lc :: .word "toString" :: .colon :: .word "function" :: .lp :: .rp ::
      .lc :: .word kind :: .word raw :: .semi :: .rc :: .rc :: .semi :: xs => do
    guard (kind = "return" ∨ kind = "throw")
    let s ← literal raw
    return (⟨s,decide (kind = "throw")⟩,xs)
  | _ => none

def expected : Reader Bool
  | .word "true" :: xs => some (true,xs)
  | .word "false" :: xs => some (false,xs)
  | _ => none

def family : Reader Family
  | .word "TypeError" :: xs => some (.typeError,xs)
  | .word "RegExp" :: xs => some (.regexp,xs)
  | _ => none

def assertion (name : String) : Reader (Family × Bool)
  | .word "assert" :: .lp :: .word ref :: .word "instanceof" :: xs => do
    guard (name = ref)
    let (f,tail) ← family xs
    return ((f,true),← BigIntMethod.Parser.close none tail)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word ref ::
      .word "instanceof" :: xs => do
    guard (name = ref)
    let (f,.comma :: tail) ← family xs | none
    let (b,rest) ← expected tail
    return ((f,b),← BigIntMethod.Parser.close none rest)
  | _ => none

def read (ts : Tokens) : Option Program := do
  let (sep,xs) ← declaration ts
  let (m,rest) ← action xs
  let .word "try" :: .lc :: xs ← assignment rest | none
  let (name,xs) ← declaration xs
  guard (name ≠ sep)
  let (n,.rp :: .semi :: xs) ← RegExpNumberSplit.Parser.invoke sep xs | none
  let .word "Test262Error" :: .dot :: .word "thrower" ::
      .lp :: .text _ :: .rp :: .semi :: .rc :: .word "catch" ::
      .lp :: .word e :: .rp :: .lc :: xs := xs | none
  guard (Realm.scriptIdentifier e && decide (e ≠ sep ∧ e ≠ name))
  let ((f,b),[.rc]) ← assertion e xs | none
  return ⟨n,m,f,b⟩

end Parser

def parse (ts : Lex.Tokens) :=
  if Parser.lineSafe ts then Parser.read (ts.map Lex.Token.kind) else none

end JsProof.Test262.RegExpSeparatorObject
