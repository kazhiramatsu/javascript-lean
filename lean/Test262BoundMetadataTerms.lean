import Test262BoundMetadataValues

set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundMetadata
open DescriptorScripts.Parser (Tokens Reader)

def parameters : Nat → List String → Reader Nat
  | _,seen,.rp :: ts => some (seen.length,ts)
  | fuel+1,seen,.word x :: .comma :: ts => do
    guard (localName x && !seen.contains x)
    parameters fuel (x::seen) ts
  | _+1,seen,.word x :: .rp :: ts => do
    guard (localName x && !seen.contains x)
    return (seen.length+1,ts)
  | _,_,_ => none

def arguments : Nat → Nat → Reader Nat
  | _,n,.rp :: ts => some (n,ts)
  | fuel+1,n,ts => do
    let (_,rest) ← primitive ts
    match rest with
    | .comma :: tail => arguments fuel (n+1) tail
    | .rp :: tail => return (n+1,tail)
    | _ => none
  | _,_,_ => none

def links : Nat → Reader (List Link)
  | fuel+1,.dot :: .word "bind" :: .lp :: ts => do
    let (n,rest) ← arguments ts.length 0 ts
    let (qs,tail) ← links fuel rest
    return (.member (n-1) :: qs,tail)
  | _+1,ts => some ([],ts)
  | _,_ => none

def request : Reader Request
  | .word "Function" :: .dot :: .word "prototype" :: .dot :: .word "bind" ::
    .dot :: .word "call" :: .lp :: .word x :: .comma :: ts => do
    guard (localName x)
    let (n,rest) ← arguments ts.length 0 ts
    let (qs,tail) ← links (rest.length+1) rest
    return (⟨x,.borrowed (n-1) :: qs⟩,tail)
  | .word x :: ts => do
    guard (localName x)
    let (qs,rest) ← links (ts.length+1) ts
    return (⟨x,qs⟩,rest)
  | _ => none

def observedValue (ts : Tokens) : Option (Command × Tokens) := do
  let (r,.dot :: .word key :: .comma :: values) ← request ts | none
  let (v,rest) ← primitive values
  return (.observe r (← keyName key) v,← finish rest)

def expectedValue : Reader ArrayScripts.Constant
  | .word "true" :: ts => some (.flag true,ts)
  | .word "false" :: ts => some (.flag false,ts)
  | .decimal n :: ts => do
    guard (n < 10^20)
    return (.whole false n,ts)
  | .text s :: ts => some (.text s,ts)
  | _ => none

def descriptorField (key : String) (value : ArrayScripts.Constant) :=
  match key,value with
  | "value",_ => true
  | "writable",.flag _ | "enumerable",.flag _ | "configurable",.flag _ => true
  | _,_ => false

def expectedFields : Nat → List String → DescriptorScripts.Expr → Reader DescriptorScripts.Expr
  | _,_::_,e,.rc :: ts => some (e,ts)
  | fuel+1,seen,e,.word k :: .colon :: ts => do
    let (v,rest) ← expectedValue ts
    guard (descriptorField k v && !seen.contains k)
    let next := DescriptorScripts.Expr.field e (Assignments.ascii k) (.scalar (.constant v))
    match rest with
    | .rc :: tail => return (next,tail)
    | .comma :: tail => expectedFields fuel (k::seen) next tail
    | _ => none
  | _,_,_,_ => none

def probeName : String → Option DescriptorScripts.Probe
  | "verifyNotEnumerable" => some (.enumerable false)
  | "verifyEnumerable" => some (.enumerable true)
  | "verifyNotWritable" => some (.writable false)
  | "verifyWritable" => some (.writable true)
  | "verifyConfigurable" => some (.configurable true)
  | "verifyNotConfigurable" => some (.configurable false)
  | _ => none

def helperCall (fn : String) (ts : Tokens) : Option (Command × Tokens) := do
  let (r,.comma :: .text k :: tail) ← request ts | none
  guard (!r.chain.isEmpty)
  let key ← keyText k
  if fn == "verifyProperty" then
    let .comma :: .lc :: fields := tail | none
    let (expected,.rp :: .semi :: rest) ← expectedFields 5 [] .literal fields | none
    return (.verify r key expected,rest)
  let .rp :: .semi :: rest := tail | none
  return (.probe r key (← probeName fn),rest)

end JsProof.Test262.BoundMetadata
