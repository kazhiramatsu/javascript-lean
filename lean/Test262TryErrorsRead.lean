import Test262TryErrorsTrace
import Test262ThrowAliasRead

/-!
One through sixteen calls or constructions with a String or small natural message. The trailing optional pair must consist of two inert string literals. Each protected block contains a comparison on the thrown value, optionally followed by a fin assignment and check. The mandatory first declaration and later resets are distinct.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryErrors
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take start textToken)
open ThrowAlias (Reader small)
open ErrorFamily (Family)
open ForInGuard (ne testError)

abbrev lex := ForInGuard.lex

def argument : Reader Argument := fun ts => do
  if let some (t,ts) := textToken ts then return (.text t,ts)
  let (n,ts) ← small ts
  pure (.number n,ts)

def invocation : Reader Invocation := fun ts => do
  let (wrapped,ts) := match take [.lp] ts with
    | none => (false,ts)
    | some ts => (true,ts)
  let (construct,ts) := match take [.word "new"] ts with
    | none => (false,ts)
    | some ts => (true,ts)
  let ⟨.word id,_⟩::ts := ts | none
  let f ← Family.read id
  let (arg,ts) ← argument (← take [.lp] ts)
  let (extra,ts) ← if let some ts := take [.comma] ts then do
      let (file,ts) ← textToken ts
      let (line,ts) ← textToken (← take [.comma] ts)
      pure (some (file,line),ts)
    else pure (none,ts)
  let ts ← take (if wrapped then [.rp,.rp] else [.rp]) ts
  pure (⟨f,construct,arg,extra⟩,ts)

def after : Reader Last := fun ts => do
  let (value,ts) ← small (← take [.word "finally",.lc,.word "fin",.eq] ts)
  let (want,ts) ← small (← take [.semi,.rc,.word "if",.lp,.word "fin",ne] ts)
  pure (⟨value,want⟩,← testError [] (← take [.rp] ts))

def mark (ts : Tokens) : Mark × Tokens :=
  match take [.word "var",.word "c3",.eq,.number 0,.semi] ts with
  | some ts => (.third,ts)
  | none =>
    match take [.word "var",.word "c6",.eq,.number 0,.semi] ts with
    | some ts => (.sixth,ts)
    | none => (.none,ts)

def one (cleanup : Bool) : Reader Trial := fun ts => do
  let (marker,ts) := mark ts
  let (call,ts) ← invocation (← start "throw" (← take [.word "try",.lc] ts))
  let ts ← take [.semi,.rc,.word "catch",.lp,.word "e",.rp,.lc,.word "if",.lp,.word "e",
    .dot,.word "toString",.lp,.rp,ne] ts
  let (expected,ts) ← textToken ts
  let ts ← take [.rc] (← testError [.plus,.word "e"] (← take [.rp] ts))
  if cleanup then
    let (last,ts) ← after ts
    return (⟨marker,call,expected,some last⟩,ts)
  pure (⟨marker,call,expected,none⟩,ts)

def tail (cleanup : Bool) : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let ts ← if cleanup then take [.word "fin",.eq,.number 0,.semi] ts else pure ts
    let (p,ts) ← one cleanup ts
    pure (p::(← tail cleanup n ts))

def parse (ts : Tokens) : Option Program := do
  let (cleanup,ts) := match take [.word "var",.word "fin",.eq,.number 0,.semi] ts with
    | some ts => (true,ts)
    | none => (false,ts)
  let (p,ts) ← one cleanup ts
  pure (p::(← tail cleanup 15 ts))

end JsProof.Test262.TryErrors
