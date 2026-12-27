import Test262StringCaseFallbackRun
import Test262StringSplitOrderTerms

/-! Restrict the source object to two ordinary conversion methods.
Its toString returns a fresh object each time. The valueOf method may
return a literal or throw. Check the assignment, every use of the
borrower and both diagnostic projections before accepting the script. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.StringCaseFallback
abbrev lexAll := StringLiteralScan.lexAll
namespace Parser
open TypedArrayBrands (Tokens)
open StringSplitOrder (Entries)
open BigIntMethod.Parser (blockEnd)
open StringCaseChecks.Parser (endGuard)

def project (src method : String) (size : Bool) : Tokens → Option Tokens
  | .word obj :: .dot :: .word key :: .lp :: .rp :: rest => do
    guard (src = obj ∧ key = method)
    if size then
      let .dot :: .word "length" :: tail := rest | none
      return tail
    return rest
  | _ => none

def message (src method : String) (size : Bool) : Tokens → Option Tokens
  | .text _ :: .sign false :: rest => do
    let .rp :: tail ← project src method size rest | none
    blockEnd tail
  | .text _ :: .rp :: tail => blockEnd tail
  | _ => none

def branch (src method : String) (size : Bool) : Tokens → Option Tokens
  | .rp :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: rest =>
    message src method size rest
  | _ => none

def compare (src method : String) (xs : Tokens) : Option Goal := do
  let .word "if" :: .lp :: tail := xs | none
  let .equal true true :: .text want :: error ← project src method false tail | none
  let .word "if" :: .lp :: next := endGuard (← branch src method false error) | none
  let .equal true true :: .decimal n :: why ← project src method true next | none
  guard (n ≤ 9007199254740991)
  let [] ← branch src method true why | none
  return .value want n

def normal (src : String) (fields : Entries) : Tokens → Option Program
  | .word obj :: .dot :: .word target :: .gt :: .word "String" :: .dot ::
    .word "prototype" :: .dot :: .word method :: .semi :: xs => do
    guard (obj = src ∧ target = method)
    return ⟨src,fields,← StringCase.Parser.direction method,← compare src method xs⟩
  | _ => none

def abrupt (src : String) (fields : Entries) (xs : Tokens) : Option Program := do
  -- The handler grammar only uses the object name and method key.
  -- The conversion methods were already read by the broader parser.
  let .handler p ← StringCaseChecks.Parser.trying src [] xs | none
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

end JsProof.Test262.StringCaseFallback
