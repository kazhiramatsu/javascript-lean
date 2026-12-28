import Test262TryWithCheck
import Test262ThrowAliasRead

/-!
Complete Script reader for a fixed ordinary object, four with statements, inner and outer catch scopes and two normal finalizers. The property named eval is parsed as a method returning a string and is never used to execute code.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryWith
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Values (Text)
open AsyncFromSync (take textToken start finish)
open ThrowAlias (Reader constant functionField)
open ForInGuard (testError ne)

abbrev lex := ForInGuard.lex

def literal : Reader Literal := fun ts => do
  let ts ← take [.word "var",.word "myObj",.eq,.lc] ts
  let (a,ts) ← constant "p1" ts
  let (b,ts) ← constant "p2" ts
  let (c,ts) ← constant "p3" ts
  let (v,ts) ← constant "value" ts
  let (vo,ts) ← functionField "valueOf" ts
  let (pi,ts) ← functionField "parseInt" ts
  let (nan,ts) ← constant "NaN" ts
  let (inf,ts) ← constant "Infinity" ts
  let (ev,ts) ← functionField "eval" ts
  let (pf,ts) ← functionField "parseFloat" ts
  let (isn,ts) ← functionField "isNaN" ts
  let ts ← take [.word "isFinite",.colon,.word "function",.lp,.rp,.lc] ts
  let (fin,ts) ← textToken (← start "return" ts)
  let ts ← finish (← take [.semi,.rc,.rc] ts)
  pure (⟨a,b,c,v,nan,inf,⟨vo,pi,ev,pf,isn,fin⟩⟩,ts)

def scope := take [.word "with",.lp,.word "myObj",.rp,.lc]
def begin := take [.word "try",.lc]
def caught := take [.rc,.word "catch",.lp,.word "e",.rp,.lc]
def cleanup := take [.word "finally",.lc]

def assignment (x : String) : Reader Text := fun ts => do
  let (v,ts) ← textToken (← take [.word x,.eq] ts)
  pure (v,← take [.semi] ts)

def guardValue (expr tail : List Lexeme) : Reader Text := fun ts => do
  let (v,ts) ← textToken (← take ([.word "if",.lp] ++ expr ++ [ne]) ts)
  pure (v,← testError tail (← take [.rp] ts))

def exception := guardValue [.word "e"] [.plus,.word "e"]
def observation (x : String) := guardValue [.word "myObj",.dot,.word x] []
def transfer (x : String) (ts : Tokens) := do take [.word x,.semi] (← start "throw" ts)

def introTrial : Reader Trial := fun ts => do
  let (msg,ts) ← textToken (← start "throw" (← scope (← begin ts)))
  let (want,ts) ← exception (← caught (← take [.semi,.rc] ts))
  pure (⟨none,.literal msg,want,none,none⟩,← take [.rc] ts)

def secondTrial : Reader Trial := fun ts => do
  let (want,ts) ← exception (← caught (← transfer "p1" (← begin (← scope ts))))
  let (v,ts) ← assignment "p1" ts
  pure (⟨none,.reference "p1",want,some v,none⟩,← take [.rc,.rc] ts)

def thirdTrial : Reader Trial := fun ts => do
  let (u,ts) ← assignment "p1" (← begin (← scope ts))
  let (want,ts) ← exception (← caught (← transfer "p2" ts))
  let (v,ts) ← assignment "p1" ts
  let (w,ts) ← assignment "p2" (← cleanup (← take [.rc] ts))
  pure (⟨some u,.reference "p2",want,some v,some w⟩,← take [.rc,.rc] ts)

def parse (ts : Tokens) : Option Program := do
  let (obj,ts) ← literal ts
  let (a,ts) ← introTrial ts
  let (b,ts) ← secondTrial ts
  let (x,ts) ← observation "p1" ts
  let (c,ts) ← thirdTrial ts
  let (y,ts) ← observation "p1" ts
  let (z,ts) ← observation "p2" ts
  let (pre,ts) ← assignment "p1" (← take [.word "myObj",.dot] ts)
  let ts ← transfer "p3" (← begin (← scope (← begin ts)))
  let (post,ts) ← assignment "p1" (← cleanup (← take [.rc] ts))
  let ts ← caught (← take [.rc,.rc] ts)
  let (last,[]) ← observation "p1" (← take [.rc] ts) | none
  pure ⟨obj,a,b,x,c,y,z,pre,post,last⟩

end JsProof.Test262.TryWith
