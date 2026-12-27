import Test262EvalErrorsInner

/-! The outer grammar contains a single assert.throws callback. A
following call in that callback is syntax-checked even when a successful
certificate proves it cannot run. No alias or indirect call is admitted. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.EvalErrors
open Values Negative DescriptorScripts

open DescriptorScripts.Parser

private def directive : Tokens → Option (Bool × Tokens)
  | .text text :: .semi :: tail => do
    guard (text == Assignments.ascii "use strict")
    return (true,tail)
  | xs => some (false,xs)

private def follow : Tokens → Option (Option String)
  | [.rc,.rp,.semi] | [.rc,.rp]
  | [.semi,.rc,.rp,.semi] | [.semi,.rc,.rp] => some none
  | [.semi,.word x,.lp,.rp,.semi,.rc,.rp,.semi] =>
    if localName x then some (some x) else none
  | _ => none

def parseProgram (ts : Lex.Tokens) : Option Program := do
  guard (contiguous ts)
  let (outer,.word "assert" :: .dot :: .word "throws" :: .lp :: .word "SyntaxError" ::
    .comma :: .word "function" :: .lp :: .rp :: .lc :: inside) ← directive (ts.map Lex.Token.kind) | none
  let (callback,.word "eval" :: .lp :: .text s :: .rp :: tail) ← directive inside | none
  return ⟨outer,callback,s,← follow tail⟩

def check (m : Modes) (helper : Bool) (p : Program) : Bool :=
  !helper && (!m.includes false || (Inner.reason p false).isSome) &&
    (!m.includes true || (Inner.reason p true).isSome)

end JsProof.Test262.EvalErrors
