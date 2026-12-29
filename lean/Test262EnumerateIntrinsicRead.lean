import Test262EnumerateIntrinsicRun

/-! Closed Script profiles for replacing the global Array binding
before enumerating an ordinary object literal with scalar fields. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.EnumerateIntrinsic
open DescriptorScripts
open DescriptorScripts.Parser (Tokens Reader)

abbrev lexAll := SearchScripts.lexAll

def literal : DescriptorScripts.Expr → Bool
  | .literal => true
  | .field e k (.scalar _) => ordinaryName k && literal e
  | _ => false

def binding : Reader (Install × Option String)
  | .word "function" :: .word "Array" :: .lp :: .rp :: .lc :: .rc :: rest =>
    some ((.declaration,none),rest)
  | .word "var" :: .word alias :: .gt :: .word "Array" :: .semi ::
    .word "Array" :: .gt :: .word "function" :: .lp :: .rp :: .lc ::
    .word "throw" :: .word "new" :: .word "Error" :: .lp :: .text msg :: .rp ::
    .semi :: .rc :: .semi :: rest => do
    guard (localName alias)
    return ((.assignment msg,some alias),rest)
  | _ => none

def tagCall (x : String) : Tokens → Option Tokens
  | .word "Object" :: .dot :: .word "prototype" :: .dot :: .word "toString" ::
    .dot :: .word "call" :: .lp :: .word y :: .rp :: rest => do
    guard (x == y)
    return rest
  | _ => none

def test : Tokens → Option Tokens
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: rest => some rest
  | _ => none

def observation (alias : Option String) (obj arr : String) : Tokens → Option Tokens
  | .word "var" :: .word name :: .gt :: ts => do
    guard (localName name && name != obj && name != arr && some name != alias)
    let .semi :: rest ← tagCall arr ts | none
    let .word read :: tail ← test rest | none
    guard (read == name)
    return tail
  | ts => do tagCall arr (← test ts)

def finish : Tokens → Bool
  | [.rp,.semi] | [.comma,.text _,.rp,.semi] => true
  | _ => false

def parse (ts : Lex.Tokens) : Option Program := do
  guard (DescriptorScripts.contiguous ts)
  let ((setup,alias),.word "var" :: .word source :: .gt :: xs) ←
    binding (ts.map Lex.Token.kind) | none
  guard (localName source && some source != alias)
  let (obj,.semi :: .word "var" :: .word result :: .gt :: .word "Object" ::
    .dot :: .word api :: .lp :: .word target :: .rp :: .semi :: tail) ← Parser.expr xs | none
  guard (literal obj && target == source && localName result && source != result && some result != alias)
  let op ← match api with
    | "keys" => some Objects.Enumerate.NameList.keys
    | "getOwnPropertyNames" => some .names
    | _ => none
  let .comma :: .text expected :: rest ← observation alias source result tail | none
  guard (finish rest)
  return [⟨setup,obj,op,expected⟩]

end JsProof.Test262.EnumerateIntrinsic
