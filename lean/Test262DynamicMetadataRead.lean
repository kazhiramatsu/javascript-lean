import Test262DynamicMetadataRun

set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.DynamicMetadata
open BoundInvocation (Input Reader)
open JsProof.Test262.Runtime (Tokens)
open PrototypeGuards (consume lines)
open PrototypeGlobals (finish)

abbrev lexAll := BoundInvocation.lexAll

def generated : Reader DynamicFunction.Form
  | .word "new" :: .word "Function" :: .lp :: .rp :: .semi :: ts
  | .word "new" :: .word "Function" :: .semi :: ts => some (.construct,ts)
  | .word "Function" :: .lp :: .rp :: .semi :: ts => some (.call,ts)
  | _ => none

def query (x : String) : Reader Select
  | .word "Object" :: .dot :: ts => do
    let rest ← consume [.word "prototype",.dot,.word "toString",.dot,.word "call",
      .lp,.word x,.rp,.comma] ts
    return (.text,rest)
  | .word "typeof" :: .word y :: .dot :: .word "call" :: tail => do
    guard (x == y)
    match tail with
    | .dot :: .word "length" :: .comma :: ts => return (.lengthKind,ts)
    | .comma :: ts => return (.callKind,ts)
    | _ => none
  | .word y :: tail => do
    guard (x == y)
    match tail with
    | .comma :: ts => return (.current,ts)
    | .dot :: .word "constructor" :: .comma :: ts => return (.constructorRef,ts)
    | .dot :: .word "call" :: .dot :: .word "length" :: .comma :: ts => return (.length,ts)
    | _ => none
  | _ => none

def expected : Reader (Option Values.Datum)
  | .word "Function" :: ts => some (none,ts)
  | .word "undefined" :: ts => some (some .undef,ts)
  | .str s :: ts => some (some (.text s),ts)
  | .number n :: ts => do
    guard (n ≤ 9007199254740991)
    return (some (.number (.ofNat n)),ts)
  | _ => none

def claim (x : String) : Reader Claim
  | .word "assert" :: .dot :: .word test :: .lp :: ts => do
    guard (test == "sameValue" || test == "notSameValue")
    let (q,next) ← query x ts
    let (target,tail) ← expected next
    return (⟨q,test == "sameValue",target⟩,← finish tail)
  | _ => none

def claims (x : String) : Nat → Input → Option (List Claim)
  | _, [] => some []
  | 0, _ => none
  | n+1, ts => do
    let (c,tail) ← claim x ts
    return c :: (← claims x n tail)

def helper (method : String) := consume [.word method,.lp,.word "Function",.lp,.rp,
  .comma,.str (Assignments.ascii "name"),.rp,.semi]

def decode : Input → Option Program
  | .word "var" :: .word x :: .eq :: ts => do
    guard (BoundInvocation.identifier x && x != "assert" && x != "Function" &&
      x != "Object" && x != "undefined")
    let (m,next) ← generated ts
    let (c,rest) ← claim x next
    return .sequence m (c :: (← claims x rest.length rest))
  | ts => do
    let .str s :: tail ← consume [.word "assert",.dot,.word "sameValue",.lp,
      .word "Function",.lp,.rp,.dot,.word "name",.comma] ts | none
    let rest ← helper "verifyNotEnumerable" (← finish tail)
    let next ← helper "verifyNotWritable" rest
    let [] ← helper "verifyConfigurable" next | none
    return .probes s

def parse (ts : Tokens) : Option Program := do
  guard (lines ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    lines ts = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.DynamicMetadata
