import Test262NumberSurfaceHelper

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.NumberSurface
open BoundInvocation (Input)
open JsProof.Test262.Runtime (Tokens)
open PrototypeGuards (consume bool lines)
open PrototypeGlobals (finish)

def same : Input → Option Program
  | .word "Function" :: .dot :: .word "prototype" :: ts => inherited ts
  | .word "isFinite" :: .lp :: .word owner :: .dot :: .word prop :: .rp ::
    .comma :: .word yes :: ts => do
    let [] ← finish ts | none
    return .finite (← constant owner (Assignments.ascii prop)) none (← bool yes)
  | .word "Number" :: .dot :: .word first :: .comma :: .word second :: ts =>
    together first second ts
  | _ => none

def decode : Input → Option Program
  | .word "assert" :: .lp :: .word "Number" :: .dot :: .word "hasOwnProperty" :: .lp ::
    .str name :: .rp :: ts => ownScript name ts
  | .word "assert" :: .lp :: .word "Function" :: .dot :: .word "prototype" :: ts => do
    let [] ← finish (← consume [.dot,.word "isPrototypeOf",.lp,.word "Number",.rp] ts) | none
    return .parent true
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => same ts
  | .word "for" :: .lp :: .word "var" :: .word id :: ts => enumerate id ts
  | .word "var" :: .word id :: .eq :: .word owner :: .dot :: .word prop :: .semi :: ts =>
    unchanged id owner prop ts
  | .word "var" :: .word id :: .eq :: ts => descriptor id ts
  | .word "verifyNotConfigurable" :: .lp :: .word owner :: .comma :: .str prop ::
    .rp :: .semi :: ts => deletion owner prop ts
  | .word "verifyNotEnumerable" :: .lp :: .word owner :: .comma :: .str prop ::
    .rp :: .semi :: ts => do
    let k ← constant owner prop
    frozenSuffix k ts
    return .frozen k
  | .word "verifyNotWritable" :: .lp :: .word owner :: .comma :: .str prop ::
    .comma :: .word "null" :: .comma :: .number n :: .rp :: .semi :: ts => do
    testFinite (← constant owner prop) n ts
  | _ => none

def parse (ts : Tokens) : Option Program := do
  guard (lines ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    lines ts = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.NumberSurface
