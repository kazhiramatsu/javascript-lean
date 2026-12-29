import Test262AnnexBarrierRun

/-!
Only a complete non-strict Script or a directly invoked anonymous wrapper is admitted. Assertions on f are read on both sides of the enclosing context. Nested function declarations reuse the eight-way branch reader, including its inactive-arm syntax checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexBarrier
open Values (Text)
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Home Name Form Literal Block enter allocate get)
open ScopeEval (allowed)
open AnnexProperty (permit)

abbrev lex := AsyncFromSync.lexAll
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take start numberToken textToken)
open AnnexEval (Reader)

namespace Parser

def opening : Reader Home
  | ⟨.lp,_⟩::ts => do
    pure (.caller,← take [.word "function",.lp,.rp,.lc] ts)
  | ts => some (.global,ts)

def close (home : Home) (t : Tokens) : Option Unit := do
  let rest ← match home with
    | .caller => take [.rc,.lp,.rp,.rp,.semi] t
    | .global => pure t
  guard (rest.isEmpty)

def same (t : Tokens) := take [.word "assert",.dot,.word "sameValue",.lp] t
def endProbe (t : Tokens) := take [.rp,.semi] (AnnexEval.message t)

def typed (name : String) (t : Tokens) : Option Tokens := do
  let t ← take [.word "typeof",.word "f",.comma,.str (ascii name)] (← same t)
  endProbe t

def missing (t : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "ReferenceError",.comma] t
  let t ← take [.word "function",.lp,.rp,.lc,.word "f",.semi,.rc] t
  typed "undefined" (← endProbe t)

def before : Reader Bool
  | ⟨.word "assert",_⟩::⟨.dot,_⟩::⟨.word "sameValue",_⟩::ts => do
    let t ← take [.lp,.word "f",.comma,.word "undefined"] ts
    pure (true,← endProbe t)
  | t => do pure (false,← missing t)

def after (updates : Bool) (ts : Tokens) : Option (Plan × Tokens) := do
  if updates then
    let t ← same (← typed "function" ts)
    let (v,t) ← AnnexEval.literal (← take [.word "f",.lp,.rp,.comma] t)
    pure (.updated v,← endProbe t)
  else
    pure (.missing,← missing ts)

def loop : Reader Scope
  | ⟨.semi,_⟩::ts => do pure (.counted,← take [.semi,.rp,.lc] ts)
  | ⟨.word "in",_⟩::ts => do
    let (n,t) ← numberToken (← take [.lc,.word "key",.colon] ts)
    pure (.keyLoop n,← take [.rc,.rp,.lc] t)
  | ⟨.word "of",_⟩::ts => do
    let (n,t) ← numberToken (← take [.lb] ts)
    pure (.valueLoop n,← take [.rb,.rp,.lc] t)
  | _ => none

def catching : Reader Scope
  | ⟨.word "null",_⟩::ts => do
    pure (.simple,← take [.semi,.rc,.word "catch",.lp,.word "f",.rp,.lc] ts)
  | ⟨.lc,_⟩::⟨.rc,_⟩::ts => do
    let ts ← take [.semi,.rc,.word "catch",.lp,.lc,.word "f",.rc] ts
    pure (.pattern,← take [.rp,.lc] ts)
  | _ => none

def context : Reader Scope
  | ⟨.lc,_⟩::ts => do
    let (n,t) ← numberToken (← take [.word "let",.word "f",.eq] ts)
    pure (.block n,← take [.semi] t)
  | ⟨.word "switch",_⟩::ts => do
    let t ← take [.lp,.number 0,.rp,.lc,.word "default",.colon] ts
    pure (.switched,← take [.word "let",.word "f",.semi] t)
  | ⟨.word "for",_⟩::ts => do
    loop (← take [.lp,.word "let",.word "f"] ts)
  | ⟨.word "try",_⟩::⟨.lc,_⟩::ts => do
    catching (← start "throw" ts)
  | _ => none

def finish (scope : Scope) :=
  match scope with
  | .counted => take [.word "break",.semi,.rc]
  | _ => take [.rc]

end Parser

def parse (ts : Tokens) : Option Program := do
  let (home,t) ← Parser.opening ts
  let (update,t) ← Parser.before t
  let (scope,t) ← Parser.context t
  let (b,t) ← AnnexEval.branch t
  let (plan,t) ← Parser.after update (← Parser.finish scope t)
  Parser.close home t
  pure ⟨home,scope,b,plan⟩

end JsProof.Test262.AnnexBarrier
