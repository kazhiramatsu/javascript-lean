import Test262PrototypeImmutableRun
import Test262Descriptor

/-! The optional legacy __proto__ accessor is not used here. An
object initializer with a colon and null sets the new object's
prototype as part of the standard object literal semantics. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeImmutable
open DescriptorScripts.Parser (Tokens Reader)
open Objects.Prototypes.Change (API)

abbrev lexAll := SearchScripts.lexAll

def proposal (x : String) : Reader Proposal
  | .word "null" :: ts => some (.nilLink,ts)
  | .word "Array" :: .dot :: .word "prototype" :: ts => some (.array,ts)
  | .lc :: .rc :: ts => some (.ordinary,ts)
  | .lc :: .word "__proto__" :: .colon :: .word "null" :: .rc :: ts => some (.literal,ts)
  | .word "Object" :: .dot :: .word "create" :: .lp :: .word "null" :: .rp :: ts =>
    some (.created,ts)
  | .word y :: ts => do guard (x == y);return (.root,ts)
  | _ => none

def call (x : String) : Reader (API × Proposal)
  | .word name :: .dot :: .word "setPrototypeOf" :: .lp :: .word receiver :: .comma :: ts => do
    guard (x == receiver && (name == "Object" || name == "Reflect"))
    let (p,.rp :: rest) ← proposal x ts | none
    return ((if name == "Object" then .object else .reflect,p),rest)
  | _ => none

def finish : Tokens → Option Tokens
  | .comma :: .text _ :: .rp :: .semi :: rest | .rp :: .semi :: rest => some rest
  | _ => none

def wanted (x : String) : String → Option Expect
  | "true" => some (.truth true)
  | "false" => some (.truth false)
  | y => do guard (x == y);return .receiver

def assertion (x : String) : Reader Instruction
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" :: .comma ::
    .word "function" :: .lp :: .rp :: .lc :: ts => do
    let ((api,p),.semi :: .rc :: rest) ← call x ts | none
    return (.update api p .fail,← finish rest)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let ((api,p),.comma :: .word y :: rest) ← call x ts | none
    return (.update api p (← wanted x y),← finish rest)
  | .word "assert" :: .lp :: .word "Object" :: .dot :: .word "isExtensible" ::
    .lp :: .word y :: .rp :: rest => do
    guard (x == y)
    return (.extensible,← finish rest)
  | _ => none

def read (x : String) : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (stmt,rest) ← assertion x ts
    return stmt :: (← read x n rest)

def parse (ts : Lex.Tokens) : Option Program := do
  guard (DescriptorScripts.contiguous ts)
  let .word "var" :: .word x :: .gt :: .word "Object" :: .dot ::
    .word "prototype" :: .semi :: xs := ts.map Lex.Token.kind | none
  guard (Realm.scriptIdentifier x)
  let p ← read x 257 xs
  guard (!p.isEmpty)
  return p

end JsProof.Test262.PrototypeImmutable
