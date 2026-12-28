import Test262WithCaptureLookupRead

/-!
Cover boxed primitive operands, nullish failure, a missing binding after leaving with, and an update followed by a throw. Parse every skipped statement and both postcondition guards.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WithCapture
open GeneratorMeta (flag)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight)

def boxRead (ts : Tokens) : Option Program := do
  let (input,t) ← bind "o" ts
  match input with
  | .primitive .undef | .primitive .null => none
  | _ => do
    let (old,t) ← bind "foo" t
    let (next,t) ← literal (← take [.word "foo",.eq] (← brace t))
    let (expected,[]) ← assertion [.word "foo"] none (← take [.semi,.rc] t) | none
    pure ⟨.primitive input old next,[expected]⟩

def invalid (ts : Tokens) : Option Program := do
  let (v,t) ← literal (← take [.word "try",.lc,.word "with",.lp] ts)
  guard (v = .undef ∨ v = .primitive .null)
  let (n,t) ← literal (← take [.rp,.word "x",.eq] t)
  let t ← ForInGuard.testError [.plus,.lp,.word "x",.rp] (← take [.semi] t)
  let t ← take [.rc,.word "catch",.lp,.word "e",.rp,.lc,.word "if",.lp,.lp,
    .word "e",.word "instanceof",.word "TypeError",.rp,ForInGuard.ne,.word "true",
    .rp,.lc] t
  let [] ← take [.rc,.rc] (← ForInGuard.testError [.plus,.lp,.word "e",.rp] t) | none
  pure ⟨.invalid v n,[]⟩

def objectField (x : String) (ts : Tokens) : Option (V × Tokens) := do
  let (v,t) ← literal (← take [.word "var",.word "o",.eq,.lc,.word x,.colon] ts)
  pure (v,← take [.rc,.semi] t)

def shadow (ts : Tokens) : Option Program := do
  let (old,t) ← objectField "foo" ts
  let (next,t) ← literal (← take [.word "foo",.eq] (← brace t))
  let t ← tight (← take [.semi,.rc,.word "try",.lc,.word "foo",.semi,.word "throw"] t)
  let [] ← take [.word "new",.word "Error",.lp,.rp,.semi,.rc,.word "catch",.lp,.word "e",
    .rp,.lc,.word "assert",.lp,.word "e",.word "instanceof",.word "ReferenceError",
    .rp,.semi,.rc] t | none
  pure ⟨.shadow old next,[flag true]⟩

def abrupt (ts : Tokens) : Option Program := do
  let (outside,t) ← bind "a" ts
  let (old,t) ← objectField "a" t
  let (next,t) ← literal (← take [.word "a",.eq] (← brace (← take [.word "try",.lc] t)))
  let (payload,t) ← literal (← tight (← take [.semi,.word "throw"] t))
  let (last,t) ← literal (← take [.semi,.word "a",.eq] t)
  let t ← take [.semi,.rc,.rc,.word "catch",.lp,.word "e",.rp,.lc,.rc] t
  let (a,t) ← assertion [.word "a"] (some "a") t
  let (b,[]) ← assertion [.word "o",.dot,.word "a"] (some "o.a") t | none
  pure ⟨.abrupt outside old next payload last,[a,b]⟩

end JsProof.Test262.WithCapture
