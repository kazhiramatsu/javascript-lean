import Test262AnnexCatchCheck
import Test262ForInGuardLex

/-!
The grammar deliberately requires a simple identifier catch parameter and an exact same-spelled var declaration. Reject patterns, let or const declarations, malformed comments, newlines after throw or return, and changed targets. Assertion literals and their order are retained.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexCatch
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take start textToken numberToken finish)
open Values (Text Datum)
open ForInGuard (ne)
abbrev lex := ForInGuard.lex
abbrev Reader (A : Type) := Tokens → Option (A × Tokens)

def literal : Reader Datum
  | ⟨.str s,_⟩::ts => some (.text s,ts)
  | ⟨.number n,_⟩::ts => some (.number (.ofNat n),ts)
  | _ => none

def assertion (target : List Lexeme) := take
  ([.word "assert",.dot,.word "sameValue",.lp] ++ target ++ [.comma])

def observation (name : String) : Reader Datum := fun ts => do
  let (d,t) ← literal (← assertion [.word name] ts)
  let t ← match t with
    | ⟨.comma,_⟩::⟨.str _,_⟩::us => pure us
    | _ => pure t
  pure (d,← take [.rp,.semi] t)

def header : Reader Kind
  | ⟨.word "in",_⟩::ts => do
    let t ← take [.lc,.word "propertyName",.colon,.word "null",.rc] ts
    pure (.keys,t)
  | ⟨.word "of",_⟩::ts => do
    let (n,t) ← numberToken (← take [.lb] ts)
    pure (.values n,← take [.rb] t)
  | ⟨.eq,_⟩::ts => do
    let (a,t) ← textToken ts
    let (b,t) ← textToken (← take [.semi,.word "err",ne] t)
    let (c,t) ← textToken (← take [.semi,.word "err",.eq] t)
    pure (.counted a b c,t)
  | _ => none

def loops (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "before",.comma,.word "during",.comma,.word "after",.semi,
    .word "try",.lc] ts
  let (seed,t) ← textToken (← start "throw" t)
  let (kind,t) ← header (← take [.semi,.rc,.word "catch",.lp,.word "err",.rp,.lc,
    .word "before",.eq,.word "err",.semi,.word "for",.lp,.word "var",.word "err"] t)
  let t ← take [.rp,.lc,.word "during",.eq,.word "err",.semi,.rc,
    .word "after",.eq,.word "err",.semi,.rc] t
  let (prior,t) ← observation "before" t
  let (middle,t) ← observation "during" t
  let (last,[]) ← observation "after" t | none
  pure (.loop ⟨seed,kind,prior,middle,last⟩)

def capture (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "capturedFoo",.lp,.rp,.lc] ts
  let t ← finish (← take [.word "foo"] (← start "return" t))
  take [.rc,.semi] t

def ordinary (closure : Bool) (ts : Tokens) : Option Program := do
  let (a,t) ← textToken (← take [.word "foo",.eq] ts)
  let t ← start "throw" (← take [.semi,.word "try",.lc] t)
  let (b,t) ← textToken (← take [.word "new",.word "Error",.lp,.rp,.semi,
    .rc,.word "catch",.lp,.word "foo",.rp,.lc,.word "var",.word "foo",.eq] t)
  let target := if closure then [Lexeme.word "capturedFoo",.lp,.rp] else [.word "foo"]
  let (expected,t) ← textToken (← assertion target (← take [.semi,.rc] t))
  let [] ← take [.rp,.semi] t | none
  pure (.simple ⟨closure,a,b,expected⟩)

def parse (ts : Tokens) : Option Program :=
  match ts with
  | ⟨.word "var",_⟩::_ => loops ts
  | ⟨.word "function",_⟩::_ => do ordinary true (← capture ts)
  | _ => ordinary false ts

end JsProof.Test262.AnnexCatch
