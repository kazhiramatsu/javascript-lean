import Test262RegExpShieldRun
import Test262RegExpScan
import Test262GlobalNames

/-! Parse deletions and the indexed accessor loop. An unobserved
message suffix is a literal. A loop binding cannot be replaced by
the setter parameter or shadow a harness or realm property. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpShield.Parser
open TypedArrayBrands (Reader Tokens)

def member : Reader Target
  | .word "Array" :: .dot :: .word "prototype" :: .dot :: .word "push" :: ts =>
    some (.push,ts)
  | .word "Array" :: .dot :: .word "prototype" :: .dot :: .word "concat" :: ts =>
    some (.concat,ts)
  | .word "Array" :: .dot :: .word "prototype" :: .lb :: .word "Symbol" :: .dot ::
      .word "iterator" :: .rb :: ts => some (.iterator,ts)
  | .word "Function" :: .dot :: .word "prototype" :: .dot :: .word "apply" :: ts =>
    some (.apply,ts)
  | .word "String" :: .dot :: .word "prototype" :: .dot :: .word s :: ts => do
    let m ← match s with
      | "charAt" => some Target.charAt | "charCodeAt" => some .charCodeAt
      | "indexOf" => some .indexOf | "slice" => some .slice
      | "substring" => some .substring | _ => none
    return (m,ts)
  | _ => none

def deletions : Nat → Reader (List Target)
  | _,.word "for" :: ts => some ([],.word "for" :: ts)
  | fuel+1,.word "assert" :: .lp :: .word "delete" :: ts => do
    let (x,.rp :: .semi :: tail) ← member ts | none
    let (xs,rest) ← deletions fuel tail
    guard (!xs.contains x)
    return (x::xs,rest)
  | _,_ => none

def failure (i : String) : Tokens → Option Tokens
  | .lc :: .word "throw" :: .word "new" :: .word "Test262Error" :: .lp ::
      .word index :: .sign false :: .text _ :: .rp :: .semi :: .rc :: .comma :: ts => do
    guard (index = i)
    return ts
  | _ => none

def descriptor (i : String) : Tokens → Option Tokens
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word "Array" :: .dot ::
      .word "prototype" :: .comma :: .word k :: .comma :: .lc :: .word "get" ::
      .colon :: .word "function" :: .lp :: .rp :: ts => do
    guard (k = i)
    let .word "set" :: .colon :: .word "function" :: .lp :: .word v :: .rp :: tail ←
      failure i ts | none
    guard (Realm.scriptIdentifier v ∧ v ≠ i)
    let .rc :: .rp :: .semi :: .rc :: rest ← failure i tail | none
    return rest
  | _ => none

def loop : Reader (String × Nat)
  | .word "for" :: .lp :: .word "let" :: .word i :: .gt :: .decimal 0 :: .semi ::
      .word j :: .logical .coalesce :: .decimal n :: .semi :: .question :: .word k ::
      .rp :: .lc :: ts => do
    guard (Realm.scriptIdentifier i ∧ i = j ∧ i = k ∧ 0 < n ∧ n ≤ 8)
    return ((i,n),← descriptor i ts)
  | _ => none

end JsProof.Test262.RegExpShield.Parser
