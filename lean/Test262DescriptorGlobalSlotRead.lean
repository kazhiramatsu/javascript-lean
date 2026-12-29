import Test262DescriptorGlobalSlotRun

/-! Bind this syntactically only at Script top level. Restrict the
reference route to two distinct fresh var names and the update route
to a fresh key with no user variable declarations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.DescriptorGlobalSlot
open Values (Text)
open DescriptorScripts.Parser (Tokens)
open DescriptorIntrinsicSlot (form close)
open Assignments (ascii)

abbrev lexAll := SearchScripts.lexAll

def compare (x : String) (key : Text) : Tokens → Option Tokens
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word name :: .dot ::
      .word k :: .comma :: .word "this" :: rest => do
    guard (x == name && key == ascii k)
    close rest
  | _ => none

def reference : Tokens → Option Job
  | .word "var" :: .word x :: .gt :: .lc :: .rc :: .semi ::
      .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word obj ::
      .comma :: .text key :: .comma :: .lc :: .word "value" :: .colon :: .word "this" ::
      .rc :: .rp :: .semi :: .word "var" :: .word d :: .gt :: .word "Object" ::
      .dot :: .word "getOwnPropertyDescriptor" :: .lp :: .word receiver ::
      .comma :: .text label :: .rp :: .semi :: ts => do
    guard (Realm.scriptIdentifier x && Realm.scriptIdentifier d && x != d)
    guard (obj == x && receiver == x && DescriptorScripts.ordinaryName key && key == label)
    let ts ← compare x key ts
    guard (← compare d (ascii "value") ts).isEmpty
    return .reference x d key
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (DescriptorScripts.contiguous ts)
  let tokens := ts.map Lex.Token.kind
  if let some q := reference tokens then return [q]
  let ("this",key,.probe a update expected cleanup) ← form tokens | none
  guard (freshKey key)
  return [.change key (.probe a update expected cleanup)]

end JsProof.Test262.DescriptorGlobalSlot
