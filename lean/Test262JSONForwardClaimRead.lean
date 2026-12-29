import Test262JSONForwardBodyRead

/-! Result assertions read the exact bound name, numeric slots,
replacement identity and string-only own key lists. A diagnostic may
interpolate the loop item, whose primitive conversion is inert for
the accepted literals in this realm. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.JSONForwardReplace
open BoundInvocation (Reader Input)
open PrototypeGuards (consume)
open JSONForwardClaims (Claim Want)

def want (item : String) : Reader Want
  | .number n :: rest => some (.number n,rest)
  | .word name :: rest => if name = item then some (.input,rest) else none
  | _ => none

def items (item : String) : Nat → Reader (List Want)
  | 0,_ => none
  | _+1,.rb :: ts => some ([],ts)
  | n+1,ts => do
    let (x,ts) ← want item ts
    match ts with
    | .rb :: rest => return ([x],rest)
    | .comma :: rest =>
      let (more,rest) ← items item n rest
      return (x::more,rest)
    | _ => none

def endClaim (item : String) : Input → Option Input
  | .comma :: .word "#template" :: .word name :: .rp :: .semi :: rest =>
    if name = item then some rest else none
  | ts => PrototypeGlobals.finish ts

def arrayExpectation (item : String) : Reader Claim
  | .comma :: .lb :: ts => do
    let (values,ts) ← items item 257 ts
    return (.array values,← endClaim item ts)
  | _ => none

def assertion (scope : Scope) (b : Binding) (name : String) : Reader Claim
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word id :: ts => do
    if id = b.keys then
      guard b.loop
      let .dot :: .word "length" :: .comma :: .number n :: ts := ts | none
      return (.pending n,← endClaim b.item ts)
    guard (id = name)
    let (k,.comma :: ts) ← JSONMember.field ts | none
    let (expected,ts) ← want b.item ts
    return (.field k expected,← endClaim b.item ts)
  | .word "assert" :: .dot :: .word "compareArray" :: .lp :: .word id :: ts => do
    guard (id = name)
    arrayExpectation b.item ts
  | .word fn :: .lp :: .word id :: .comma :: .lb :: ts => do
    guard (fn = scope.helper && id = name)
    let (xs,ts) ← JSONReviver.names 257 ts
    let .comma :: _ := ts | none
    return (.own xs,← endClaim b.item ts)
  | _ => none

def assertions (scope : Scope) (b : Binding) (name : String) : Nat → Reader (List Claim)
  | 0,_ => none
  | _+1,.rc :: rest => some ([],rest)
  | n+1,ts => do
    let (x,ts) ← assertion scope b name ts
    let (more,ts) ← assertions scope b name n ts
    return (x::more,ts)

end JsProof.Test262.JSONForwardReplace
