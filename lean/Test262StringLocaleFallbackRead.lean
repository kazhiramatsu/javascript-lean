import Test262StringLocaleFallbackRun

/-! The shared pair of comparison guards is validated against the
actual locale method. The object must define both conversion methods. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.StringLocaleFallback
abbrev lexAll := StringLiteralScan.lexAll
namespace Parser
open TypedArrayBrands (Tokens)
open StringSplitOrder (Entries)

def normal (src : String) (fields : Entries) : Tokens → Option Program
  | .word obj :: .dot :: .word target :: .gt :: .word "String" :: .dot ::
    .word "prototype" :: .dot :: .word method :: .semi :: xs => do
    guard (obj = src ∧ target = method)
    return ⟨src,fields,← StringLocale.direction method,← StringCaseFallback.Parser.compare src method xs⟩
  | _ => none

def abrupt (src : String) (fields : Entries) (xs : Tokens) : Option Program := do
  -- The handler grammar only uses the object name and method key.
  -- The conversion methods were already read by the broader parser.
  let .handler p ← StringLocaleFields.Parser.trying src [] xs | none
  return ⟨src,fields,p.direction,.caught p.result p.binder p.expected⟩

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let .word "var" :: .word name :: .gt :: .lc :: xs := StringCalls.Parser.kinds false ts | none
  guard (Realm.scriptIdentifier name)
  let (fields,.semi :: tail) ← StringSplitOrder.Parser.entries [] 3 xs | none
  guard (fields.length = 2)
  let some (_, .fresh) := fields.find? (fun p => p.1 == Objects.Conversion.toStringKey) | none
  guard (fields.any fun p => p.1 == Objects.Conversion.valueOfKey)
  if let some p := Parser.normal name fields tail then return p
  Parser.abrupt name fields tail

end JsProof.Test262.StringLocaleFallback
