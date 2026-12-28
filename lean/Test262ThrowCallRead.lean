import Test262ThrowCallTrace
import Test262TryLoopLex

/-!
Declarations and direct calls agree on a sequence of distinct fixed function names. The initial var is mandatory. Parentheses, argument presence, handler and post-try checks are read independently. A restricted postfix, throw or return with a line terminator is rejected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThrowCall
open AsyncFromSync (Tokens take start tight)
open ForInGuard (ne testError)
open TryLoop (integer Reader)
abbrev lex := TryLoop.lex

def initial : Reader (Option Int) := fun ts => do
  if let some ts := take [.word "var",.word "i",.eq] ts then
    let (n,ts) ← integer ts
    return (some n,← take [.semi] ts)
  pure (none,ts)

def bodyOf (name : String) : Reader (Bool × Answer) := fun ts => do
  let ts ← take [.word "function",.word name,.lp] ts
  let (localI,ts) := match take [.word "i"] ts with
    | some rest => (true,rest)
    | none => (false,ts)
  let ts ← take [.increment,.semi] (← tight (← take [.rp,.lc,.word "i"] ts))
  if let some ts := take [.rc] ts then return ((localI,.fall),ts)
  let ts ← start "return" ts
  if let some ts := take [.word "i",.semi,.rc] ts then return ((localI,.current),ts)
  let (n,ts) ← integer ts
  pure ((localI,.constant n),← take [.semi,.rc] ts)

def thrown (name : String) (hasParam : Bool) : Reader (Option Int) := fun ts => do
  let ts ← start "throw" (← take [.word "try",.lc] ts)
  let (wrapped,ts) := match take [.lp] ts with
    | some rest => (true,rest)
    | none => (false,ts)
  let ts ← take [.word name,.lp] ts
  let (value,ts) ← if hasParam then do
      let (n,tail) ← integer ts
      pure (some n,tail)
    else pure (none,ts)
  let ts ← take (if wrapped then [.rp,.rp] else [.rp]) ts
  pure (value,← take [.semi,.rc,.word "catch",.lp,.word "e",.rp,.lc] ts)

def assertion (x : String) : Reader Int := fun ts => do
  let (n,ts) ← integer (← take [.word "if",.lp,.word x,ne] ts)
  pure (n,← testError [.plus,.word x] (← take [.rp] ts))

def one (name : String) : Reader Trial := fun ts => do
  let (reset,ts) ← initial ts
  let ((formal,ret),ts) ← bodyOf name ts
  let (arg,ts) ← thrown name formal ts
  if let some ts := take [.rc] ts then
    let (n,ts) ← assertion "i" ts
    return (⟨reset,arg,ret,.outer n⟩,ts)
  let (n,ts) ← assertion "e" ts
  pure (⟨reset,arg,ret,.caught n⟩,← take [.rc] ts)

def suffix : List String → Tokens → Option Program
  | _,[] => some []
  | n::ns,ts => do
    let (p,ts) ← one n ts
    pure (p::(← suffix ns ts))
  | [],_ => none

def parse (ts : Tokens) : Option Program := do
  let (p,ts) ← one "adding1" ts
  guard p.reset.isSome
  pure (p::(← suffix ["adding2","adding3","adding4"] ts))

end JsProof.Test262.ThrowCall
