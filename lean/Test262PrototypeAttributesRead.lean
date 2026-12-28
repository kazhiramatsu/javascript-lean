import Test262PrototypeAttributesRun

set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeAttributes
open DescriptorScripts.Parser (Tokens Reader)
open Values (Text)
open Assignments (ascii)

abbrev lexAll := SearchScripts.lexAll

def accessor (name : String) : Reader Bool
  | .word x :: .dot :: .word k :: more => do
    guard (x == name && (k == "get" || k == "set"))
    return (k == "set",more)
  | _ => none

def evidence (name : String) : Reader Check
  | .word "typeof" :: ts => do
    let (write,.comma :: .text kind :: more) ← accessor name ts | none
    return (.kind write kind,← PrototypeChange.finish more)
  | .word x :: .dot :: .word "value" :: .comma :: ts => do
    guard (x == name)
    let (d,more) ← PrototypeChange.literal ts
    return (.value d,← PrototypeChange.finish more)
  | _ => none

def checks (name : String) : Nat → Reader (List Check)
  | n+1,.word "assert" :: .dot :: .word "sameValue" :: .lp :: rest => do
    let (first,ts) ← evidence name rest
    let (others,more) ← checks name n ts
    return (first::others,more)
  | _,ts => some ([],ts)

def target (name : String) : Reader Target
  | .word "Object" :: .dot :: .word "prototype" :: .comma :: .text key :: .comma :: ts => do
    guard (decide (key = ascii "__proto__"))
    return (.accessor,ts)
  | ts => do
    let (write,.comma :: .text key :: .comma :: more) ← accessor name ts | none
    guard (key == ascii "name" || key == ascii "length")
    return (.method write (key == ascii "length"),more)

def field (dest : Target) (name : Text) : DescriptorScripts.Expr → Bool
  | .scalar (.constant (.flag _)) =>
    name == ascii "enumerable" || name == ascii "configurable" ||
      (name == ascii "writable" && (match dest with | .method .. => true | _ => false))
  | .scalar (.constant (.text _)) =>
    name == ascii "value" && match dest with | .method _ false => true | _ => false
  | .scalar (.constant (.whole false n)) =>
    name == ascii "value" && n ≤ 9007199254740991 &&
      match dest with | .method _ true => true | _ => false
  | _ => false

def names (dest : Target) : DescriptorScripts.Expr → Option (List Text)
  | .literal => some []
  | .field prior k v => do
    let keys ← names dest prior
    guard (!keys.contains k && field dest k v)
    return k::keys
  | _ => none

def reader : Tokens → Option Code
  | .word "var" :: .word name :: .gt :: ts => do
    guard (DescriptorScripts.localName name)
    let .semi :: more ← PrototypeChange.descriptorInput ts | none
    let (tests,.word "verifyProperty" :: .lp :: args) ← checks name (more.length+1) more | none
    let (dest,fields) ← target name args
    let (expected,[.rp,.semi]) ← DescriptorScripts.Parser.expr fields | none
    guard (!(← names dest expected).isEmpty)
    return ⟨tests,dest,expected⟩
  | _ => none

def parse (ts : Lex.Tokens) : Option (List Code) := do
  return [← reader (ts.map Lex.Token.kind)]

theorem parsed (ok : parse ts = some p) :
    ∃ c, reader (ts.map Lex.Token.kind) = some c ∧ p = [c] := by
  obtain ⟨c,which,eq⟩ := Objects.Assign.bind_some_iff.mp ok
  cases eq
  exact ⟨c,which,rfl⟩

end JsProof.Test262.PrototypeAttributes
