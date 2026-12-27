import Test262TypedArrayObjects

/-! The restricted helper invokes a single-parameter ordinary callback
with the initial constructors and only the passthrough argument factory.
Both helper arguments and the complete assertion body are checked. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.TypedArrayInheritance
open Objects.TypedArrays TypedArrayBrands TypedArrayFamily

abbrev lexAll := AccessorScan.lexAll

structure Subject where
  side : Side
  key : Member
  deriving Repr, DecidableEq, Lean.ToExpr

structure Callback where
  subject : Subject
  present : Bool
  identity : Option Subject
  deriving Repr, Lean.ToExpr

inductive Program where
  | link (kind : Element) (target expected : Side)
  | helper (family : Family) (callback : Callback)
  deriving Repr, Lean.ToExpr

namespace Parser

def side (r : Root) : Side := if r.prototype then .prototype else .constructor

def start : Tokens → Option Tokens
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => some xs
  | _ => none

def link (ts : Tokens) : Option Program := do
  let .word "Object" :: .dot :: .word "getPrototypeOf" :: .lp :: xs ← start ts | none
  let (receiver,.rp :: .comma :: tail) ← TypedArrayBrands.Parser.root xs | none
  let (expected,tail) ← TypedArrayBrands.Parser.root tail
  guard (expected.name = "TypedArray")
  let [] ← AccessorScripts.Parser.endAssertion tail | none
  return .link (← TypedArrayConstructors.concrete receiver.name) (side receiver) (side expected)

def hadOwn (param : String) (ts : Tokens) : Option ((Subject × Bool) × Tokens) := do
  let (base,.dot :: .word "hasOwnProperty" :: .lp :: tail) ←
    TypedArrayBrands.Parser.root (← start ts) | none
  guard (base.name = param)
  let (key,.rp :: .comma :: .word expected :: tail) ← TypedArrayBrands.Parser.key tail | none
  guard (expected == "true" || expected == "false")
  return ((⟨side base,key⟩,expected == "true"),← AccessorScripts.Parser.endAssertion tail)

def readMember (expected : String) (ts : Tokens) : Option (Subject × Tokens) := do
  let (r,tail) ← TypedArrayBrands.Parser.reference ts
  guard (r.base.name = expected)
  return (⟨side r.base,← r.member⟩,tail)

def callback (param : String) (ts : Tokens) : Option (Callback × Tokens) := do
  if let some ((subject,expected),tail) := hadOwn param ts then
    return (⟨subject,expected,none⟩,tail)
  let (lhs,.comma :: rest) ← readMember param (← start ts) | none
  let (rhs,tail) ← readMember "TypedArray" rest
  let ((subject,expected),tail) ← hadOwn param (← AccessorScripts.Parser.endAssertion tail)
  guard (lhs = subject)
  return (⟨subject,expected,some rhs⟩,tail)

def family : String → Option Family
  | "testWithTypedArrayConstructors" => some .numeric
  | "testWithBigIntTypedArrayConstructors" => some .big
  | "testWithAllTypedArrayConstructors" => some .all
  | _ => none

def program : Tokens → Option Program
  | .word helper :: .lp :: .word "function" :: .lp :: .word param ::
    .rp :: .lc :: xs => do
    let group ← family helper
    guard (bindingName param)
    let (body,[.rc,.comma,.word "null",.comma,.lb,.text selector,.rb,.rp,.semi]) ←
      callback param xs | none
    guard (selector = Assignments.ascii "passthrough")
    return .helper group body
  | ts => link ts

end Parser

def parse (ts : Lex.Tokens) := Parser.program (ts.map Lex.Token.kind)

end JsProof.Test262.TypedArrayInheritance
