import Test262AnnexBindingBodyRead

/-!
Only the ordinary procedure variant can have a parameter, global capture or a check for an unresolvable global. The linked statement retains the complete argument and all observations even when they occur outside the call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexBinding
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take numberToken)
open AnnexEval (Route Reader actual globalCall message)
open AnnexConflict (textArgument Decoded wrapper)
open Values (Text)
open GeneratorMeta (unpack)

abbrev Call := Caller × List Text

def throwsReference (ts : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "ReferenceError",.comma,
    .word "function",.lp,.rp,.lc,.word "f",.semi,.rc] ts
  take [.rp,.semi] (message t)

def captureCall (changed : Bool) (ts : Tokens) : Option Call := do
  let t ← take [.semi,.lp,.word "function",.lp] ts
  let t ← if changed then take [.rp,.lc] t else pure t
  if changed then
    let (chunks,t) ← actual t
    let t ← take [.rc,.lp,.rp,.rp,.semi] t
    let (a,t) ← claim [.word "init"] t
    let (b,t) ← claim [.word "changed"] t
    let [] ← throwsReference t | none
    pure (.freshCapture a b,chunks)
  else
    match t with
    | ⟨.word "f",_⟩::t => do
      let (chunks,t) ← actual (← take [.rp,.lc] t)
      let (n,t) ← numberToken (← take [.rc,.lp] t)
      let (a,t) ← claim [.word "init"] (← take [.rp,.rp,.semi] t)
      let (b,[]) ← claim [.word "typeof",.word "after"] t | none
      pure (.parameterized n a b,chunks)
    | _ => do
      let (chunks,t) ← actual (← take [.rp,.lc] t)
      let (a,t) ← claim [.word "init"] (← take [.rc,.lp,.rp,.rp,.semi] t)
      let (b,[]) ← claim [.word "after"] t | none
      pure (.lexicalCapture a b,chunks)

def source (ts : Tokens) : Option Call :=
  match ts with
  | ⟨.word "var",_⟩::_ => do
    let t ← take [.word "var",.word "init",.comma] ts
    match t with
    | ⟨.word "changed",_⟩::u => captureCall true u
    | ⟨.word "after",_⟩::u => captureCall false u
    | _ => none
  | ⟨.lp,_⟩::⟨.word "function",_⟩::_ => do
    let (chunks,[]) ← wrapper ts | none
    pure (.noCapture .procedure,chunks)
  | _ => do
    let ((route,chunks),[]) ← globalCall ts | none
    pure (.noCapture route,chunks)

def parse (ts : Tokens) : Option Program := do
  let (caller,chunks) ← source ts
  textArgument (readCode caller) chunks

theorem linked {ts p} (ok : parse ts = some p) :
    ∃ caller chunks, source ts = some (caller,chunks) ∧ Decoded (readCode caller) chunks p := by
  obtain ⟨⟨_,_⟩,a,b⟩ := unpack ok
  exact ⟨_,_,a,AnnexConflict.text_sound b⟩

end JsProof.Test262.AnnexBinding
