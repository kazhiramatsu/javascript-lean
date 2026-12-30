import Test262RegExpLegacyDescriptorModel
import Test262RegExpLegacyReceiverRead

/-! The two assertion orders may differ. The tested and verified keys
must agree, and loop-local references cannot escape to Script scope. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpLegacyDescriptor
open Objects
open Values (Text Number)
open Objects.RegExpLegacyAccess
open RegExpLegacyRealm
open IntrinsicOwn (Part Fresh Reads)

abbrev Tokens := List Lex.Kind
abbrev lexAll := StringLiteralScan.lexAll

def head : Tokens → Option Tokens
  | .word "Object" :: .dot :: .word "getOwnPropertyDescriptor" :: .lp ::
    .word "RegExp" :: .comma :: ts => some ts
  | _ => none

def finish : Option Name → Tokens → Option Tokens
  | some n,.text k :: .rp :: .semi :: t => do guard (n.units = k);return t
  | none,.word "property" :: .rp :: .semi :: t => some t
  | _,_ => none

def keyEnd : Option Name → Tokens → Option Tokens
  | some n,.text k :: .comma :: t => do guard (n.units = k);return t
  | none,.word "property" :: .comma :: t => some t
  | _,_ => none

def message : Option Name → Tokens → Option Tokens
  | some _,.text _ :: .rp :: .semi :: t => some t
  | none,.word "property" :: .sign false :: .text msg :: .rp :: .semi :: t => do
    guard (msg.length + 2 ≤ 9007199254740991)
    return t
  | _,_ => none

def field : String → Option Bool
  | "get" => some true
  | "set" => some false
  | _ => none

def test (key : Option Name) : Tokens → Option (Bool × Bool × Tokens)
  | .word "typeof" :: .word "desc" :: .dot :: .word part :: .comma :: .text ty ::
      .comma :: ts => do
    let isGet ← field part
    guard (ty = (bytes "function").map Char.toNat ∨ ty = (bytes "undefined").map Char.toNat)
    return (isGet,decide (ty = (bytes "function").map Char.toNat),← message key ts)
  | .word "desc" :: .dot :: .word part :: .comma :: .word "undefined" :: .comma :: ts => do
    return (← field part,false,← message key ts)
  | _ => none

def assertion (key : Option Name) : Tokens → Option (Bool × Bool × Tokens)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: t => test key t
  | _ => none

def flag : String → Option Bool
  | "true" => some true
  | "false" => some false
  | _ => none

def flags : Tokens → Option (Bool × Bool × Tokens)
  | .lc :: .word "enumerable" :: .colon :: .word e :: .comma ::
    .word "configurable" :: .colon :: .word c :: .rc :: .rp :: .semi :: ts => do
    return (← flag e,← flag c,ts)
  | _ => none

def verify (key : Option Name) (t : Tokens) : Option (Want × Tokens) := do
  let (isGet,f,t) ← assertion key t
  let (other,s,.word "verifyProperty" :: .lp :: .word "RegExp" :: .comma :: more) ←
    assertion key t | none
  guard (isGet ≠ other)
  let (e,c,tail) ← flags (← keyEnd key more)
  return (⟨if isGet then f else s,if isGet then s else f,e,c⟩,tail)

def row : Tokens → Option (Entry × Tokens)
  | .word "desc" :: .gt :: t => do
    let (.text k :: more) ← head t | none
    let n ← resolve k
    let (w,rest) ← verify (some n) (← finish (some n) (.text k :: more))
    return ((n,w),rest)
  | _ => none

def rest : Nat → Tokens → Option (List Entry)
  | _,[] => some []
  | n+1,t => do
    let (x,more) ← row t
    return x :: (← rest n more)
  | _,_ => none

def read : Tokens → Option Program
  | .word "var" :: t => do
    let (x,more) ← row t
    return .sequence (x::(← rest more.length more))
  | t => do
    let (.word "const" :: .word "desc" :: .gt :: inner) ← RegExpLegacyReceiver.beginLoop t | none
    let (w,[.rc]) ← verify none (← finish none (← head inner)) | none
    return .loop w

def parse (ts : Lex.Tokens) : Option Program := do
  guard (ts.all RegExpLegacyReceiver.restricted)
  read (ts.map (·.kind))

end JsProof.Test262.RegExpLegacyDescriptor
