import Test262ThrowerIntrinsicTerms

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ThrowerIntrinsic
open BoundInvocation (Reader Input)
open JsProof.Test262.Runtime (Tokens)
open PrototypeGuards (consume field details)
open PrototypeGlobals (finish)

def restriction (k : Values.Text) : Option Objects.BoundProperties.Restricted := do
  if k == Assignments.ascii "arguments" then return .arguments
  guard (k == Assignments.ascii "caller")
  return .caller

def observation (x : String) : Reader Observation
  | .word "typeof" :: .word y :: ts => do
    guard (x == y)
    return (.typeofValue,ts)
  | .word "Object" :: .dot :: .word "prototype" :: .dot ::
    .word "hasOwnProperty" :: .dot :: .word "call" :: .lp ::
    .word y :: .comma :: .str k :: .rp :: ts => do
    guard (x == y)
    return (.own (← restriction k),ts)
  | .word "Object" :: .dot :: .word method :: .lp :: .word y :: .rp :: ts => do
    guard (x == y)
    match method with
    | "isFrozen" => return (.frozen,ts)
    | "isExtensible" => return (.extensible,ts)
    | "getPrototypeOf" => return (.prototype,ts)
    | _ => none
  | _ => none

def expected : Reader Expected
  | .word "Function" :: .dot :: .word "prototype" :: rest => some (.parent,rest)
  | ts => do
    let (d,rest) ← BoundInvocation.scalar ts
    return (.scalar d,rest)

def statement (x : String) : Input → Option Program
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (o,.comma :: more) ← observation x ts | none
    let (w,tail) ← expected more
    let [] ← finish tail | none
    return .inspect o w
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word ctor :: ts => do
    guard (ctor == "TypeError" || ctor == "Test262Error")
    let rest ← consume [.comma,.word "function",.lp,.rp,.lc,.word x,.lp,.rp,.semi,.rc] ts
    let [] ← finish rest | none
    return .invoke (ctor == "TypeError")
  | .word "verifyProperty" :: .lp :: .word y :: .comma :: .str k :: .comma :: ts => do
    guard (x == y)
    return .metadata (← field k) (← details ts)
  | .word "function" :: .word f :: .lp :: ts => second x f ts
  | ts => propertyOrder (some x) ts

def decode (ts : Input) : Option Program := do
  match start ts with
  | some (x,tail) => statement x tail
  | none => propertyOrder none ts

def parse (ts : Tokens) : Option Program := do
  guard (BoundInvocation.safeReturn ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    BoundInvocation.safeReturn ts = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.ThrowerIntrinsic
