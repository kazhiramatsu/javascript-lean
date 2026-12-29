import Test262JSONMemberRun

/-! The source contains exactly one fresh binding followed by reads
from that same result. Expectations and JSON text are read separately. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONMember
open Values Objects
open BoundInvocation (Input Reader)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)

abbrev lexAll := JSONDirect.lexAll

-- A word token may represent punctuation or an internal marker.
-- Dot access and unquoted keys require an IdentifierName. Keywords
-- remain admissible here, and quoted keys use a separate branch.
def propertyName (name : String) : Bool :=
  match bytes name with
  | [] => false
  | c :: cs => idStart c && cs.all idPart

def field : Reader Key
  | .dot :: .word name :: ts => do
    guard (propertyName name)
    return (GeneratorMeta.key name,ts)
  | .lb :: .str name :: .rb :: ts => some (.string name,ts)
  | .lb :: .number n :: .rb :: ts => some (Assign.indexKey n,ts)
  | _ => none

def same (name : String) : Reader Claim
  | .word "Object" :: .dot :: .word "getPrototypeOf" :: ts => do
    let after ← consume [.lp,.word name,.rp,.comma,.word "Object",.dot,.word "prototype"] ts
    return (.objectPrototype,← finish after)
  | .word base :: ts => do
    guard (name = base)
    let (k,.comma::rest) ← field ts | none
    let (v,endOfLiteral) ← JSONDirect.literal rest
    return (.same k v,← finish endOfLiteral)
  | _ => none

def claim (name : String) : Reader Claim
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => same name ts
  | .word "assert" :: .lp :: .word "Array" :: .dot :: .word "isArray" ::
      .lp :: .word base :: ts => do
    guard (name = base)
    let (k,.rp::rest) ← field ts | none
    return (.array k,← finish rest)
  | _ => none

def claims (name : String) : Nat → Input → Option (List Claim)
  | 0,_ => none
  | _+1,[] => some []
  | fuel+1,ts => do
    let (q,left) ← claim name ts
    return q :: (← claims name fuel left)

def parse (ts : Runtime.Tokens) : Option Program := do
  let .word "var" :: .word name :: .eq :: .word "JSON" :: .dot :: .word "parse" ::
      .lp :: .str source :: .rp :: .semi :: tail := NumberRange.separated ts | none
  guard (BoundInvocation.identifier name)
  let tests ← claims name (tail.length+1) tail
  guard (!tests.isEmpty)
  return ⟨source,tests⟩

end JsProof.Test262.JSONMember
