import Test262RegExpIdentityInput

/-! A call uses an ordinary property write and a read through
the other name. A construction compares like-named properties.
Only the same complete statement grammar is accepted in both modes. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpIdentity
abbrev lexAll := RegExpUnicodeScan.lexAll
namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close)
open RegExpObservation (Field field)

def probe (b : Header) : Tokens → Option Goal
  | .word receiver :: .dot :: .word key :: .gt :: .decimal v :: .semi ::
      .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word other ::
      .dot :: .word fieldName :: .comma :: .decimal expected :: tail => do
    guard (receiver = b.first ∧ other = b.second ∧ key = fieldName)
    guard (Realm.scriptIdentifier key ∧ key ≠ "__proto__" ∧
      v ≤ 9007199254740991 ∧ expected ≤ 9007199254740991)
    guard (endOf b.flags (← close none tail))
    return .aliasing ⟨key,v,expected⟩
  | _ => none

def compare (b : Header) : Nat → Tokens → Option (List Field)
  | k+1,.word "assert" :: .dot :: .word "sameValue" :: .lp :: .word left :: .dot ::
      .word a :: .comma :: .word right :: .dot :: .word z :: tail => do
    guard (left = b.second ∧ right = b.first ∧ a = z)
    let f ← field a
    return f :: (← compare b k (← close none tail))
  | _,ts => if endOf b.flags ts then some [] else none

def read (ts : Tokens) : Option Program := do
  let (b,tail) ← head ts
  if b.construct then
    let fs ← compare b tail.length tail
    guard (!fs.isEmpty)
    return ⟨b.source,b.flags,.copy fs⟩
  else return ⟨b.source,b.flags,← probe b tail⟩

end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpIdentity
