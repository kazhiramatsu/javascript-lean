import Test262RegExpBufferFormsModel
import Test262RegExpArrowScan

/-! A straight line of complete literal or constructor expression
statements. The flag suffix stays in the literal token. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000
namespace JsProof.Test262.RegExpBufferForms
open Objects RegExpBuffer
open Values (Text)
open Negative.RegExp (Permitted)
open StringScripts (World getter)
open RegExpTemplate (text initial path)
open RegExpConstructor (raw ready Initialized)
open RegExpMatch (resolve Resolved resolved)
open StringFlags (prototype)

abbrev lexAll := RegExpArrowScan.lexAll

def regex (token : String) : Option Form := do
  let '/' :: '\\' :: a :: '/' :: cs := bytes token | none
  return ⟨true,[92,a.toNat],cs.map Char.toNat⟩

def forms : List Lex.Kind → Option Program
  | [] => some []
  | .word token :: .semi :: rest => do
    let x ← regex token
    return x :: (← forms rest)
  | .word "new" :: .word "RegExp" :: .lp :: .text s :: .comma :: .text f ::
      .rp :: .semi :: rest => do
    return ⟨false,s,f⟩ :: (← forms rest)
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  let x :: xs ← forms (ts.map Lex.Token.kind) | none
  return x :: xs

end JsProof.Test262.RegExpBufferForms
