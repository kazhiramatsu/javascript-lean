import Test262ArgumentProbeGuard

/-! Strictness is supplied by the enclosing Script. A type-error
handler has its own arguments binding. A separate production requires
an escaped object to be the receiver of an assignment inside the handler. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.ArgumentProbes.Read
open Objects DescriptorScripts

open DescriptorScripts.Parser

private def throws (ts : Tokens) : Option Tokens := do
  let .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" ::
    .comma :: .word "function" :: .lp :: .rp :: .lc :: rest := ts | none
  return rest

private def direct (ts : Tokens) : Option Program := do
  let .word "arguments" :: .dot :: more ← throws ts | none
  let (slot,[.semi,.rc,.rp,.semi]) ← getSlot more | none
  return [⟨.read slot,[],.throws⟩]

private def named (fn : String) : Tokens → Option Program
  | .word "return" :: .word "arguments" :: .dot :: more => do
    let (slot,.semi :: .rc :: tail) ← getSlot more | none
    let (args,[.semi,.rc,.rp,.semi]) ← argumentsOf fn (← throws tail) | none
    return [⟨.read slot,args,.throws⟩]
  | .word "arguments" :: .dot :: more => do
    let (slot,.semi :: .rc :: tail) ← getSlot more | none
    let (args,[.semi]) ← argumentsOf fn tail | none
    return [⟨.read slot,args,.completes⟩]
  | _ => none

private def captured (x : String) (vs : List Scalar) : Tokens → Option Program
  | .word "verifyProperty" :: .lp :: .word y :: .comma :: ts => do
    guard (x == y)
    let (slot,.comma :: .lc :: .word "enumerable" :: .colon :: .word b :: more) ←
      quotedSlot ts | none
    guard (b == "true" || b == "false")
    let tail := match more with
      | .comma :: rest => rest
      | _ => more
    let [.rc,.rp,.semi] := tail | none
    return [⟨.escape,vs,.verifyEnumerable slot (b == "true")⟩]
  | ts => do
    let .word y :: .dot :: rest ← throws ts | none
    guard (y == x)
    let (slot,[.gt,.lc,.rc,.semi,.rc,.rp,.semi]) ← getSlot rest | none
    return [⟨.escape,vs,.throwsOnWrite slot⟩]

private def immediate (x : String) : Tokens → Option Program
  | .word "return" :: .word "arguments" :: .semi :: .rc :: .lp :: ts => do
    let (vs,.semi :: more) ← actualList ts.length ts | none
    captured x vs more
  | _ => none

private def nested (fn : String) : Tokens → Option Program
  | .word "var" :: .word "arguments" :: .gt :: .word "undefined" :: .semi ::
    .lp :: .word "function" :: .lp :: xs => do
    let (names,.lc :: .word "assert" :: .dot :: .word "sameValue" :: .lp :: tail) ←
      formals xs.length xs | none
    let .word "arguments" :: .dot :: .word "length" :: .comma :: .decimal n ::
      .rp :: .semi :: .rc :: rest := tail | none
    guard (n < 10^10)
    let (vs,.semi :: .rc :: caller) ← invocationTail rest | none
    guard vs.isEmpty
    let ([],[.semi]) ← argumentsOf fn caller | none
    return [⟨.nested names,vs,.same (.value (.constant (.whole false n)))⟩]
  | _ => none

def program (ts : Lex.Tokens) : Option Program := do
  guard (contiguous ts)
  let xs := tokens ts
  if let some p := guardedCalls xs then return p
  match xs with
  | .word "function" :: .word fn :: .lp :: .rp :: .lc :: rest => do
    guard (localName fn)
    named fn rest <|> nested fn rest
  | .word "var" :: .word x :: .gt :: .word "function" :: .lp :: .rp :: .lc :: rest => do
    guard (localName x)
    immediate x rest
  | _ => direct xs

end JsProof.Test262.ArgumentProbes.Read
