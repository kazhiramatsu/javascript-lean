import Test262ThrowAliasLaws
import Test262ForInGuardLex

/-!
Read one ordinary literal and all trials, with the actual zero-argument method bodies, receiver syntax and writes. Strings may vary. Either spelling of the disabled error-message path is consumed in full. ASI can occur after the object and the i assignments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThrowAlias
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken numberToken optionalComma)
open ForInGuard (ne testError)
open JsProof.Values (Text)

abbrev lex := ForInGuard.lex
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def small : Reader Nat := fun ts => do
  let (n,ts) ← numberToken ts
  guard (decide (n ≤ 1000))
  pure (n,ts)

def constant (name : String) : Reader Text := fun ts => do
  let (msg,ts) ← textToken (← take [.word name,.colon] ts)
  pure (msg,← take [.comma] ts)

def functionField (name : String) : Reader Text := fun ts => do
  let ts ← take [.word name,.colon,.word "function",.lp,.rp,.lc,.word "return"] ts
  let (msg,ts) ← textToken (← tight ts)
  pure (msg,← take [.semi,.rc,.comma] ts)

def literal : Reader Literal := fun ts => do
  let ts ← take [.word "var",.word "myObj",.eq,.lc] ts
  let (p1,ts) ← constant "p1" ts
  let (p2,ts) ← constant "p2" ts
  let (p3,ts) ← constant "p3" ts
  let (v,ts) ← constant "value" ts
  let (a,ts) ← functionField "valueOf" ts
  let (b,ts) ← functionField "parseInt" ts
  let (nan,ts) ← constant "NaN" ts
  let (inf,ts) ← constant "Infinity" ts
  let (c,ts) ← functionField "eval" ts
  let (d,ts) ← functionField "parseFloat" ts
  let (e,ts) ← functionField "isNaN" ts
  let (f,ts) ← functionField "isFinite" ts
  let (n,ts) ← small (← take [.word "i",.colon] ts)
  let ts ← finish (← take [.rc] (optionalComma ts))
  pure (⟨p1,p2,p3,v,nan,inf,⟨a,b,c,d,e,f⟩,n⟩,ts)

def begin (ts : Tokens) : Option Tokens := do
  let ts ← tight (← take [.word "try",.lc,.word "throw"] ts)
  take [.word "myObj",.semi,.rc,.word "catch",.lp,.word "e",.rp,.lc] ts

def assertion (member : List Lexeme) : Reader Text := fun ts => do
  let ts ← take ([.word "if",.lp,.word "e",.dot] ++ member ++ [ne]) ts
  let (want,ts) ← textToken ts
  let ts ← take [.rp] ts
  let suffix := [.plus,.word "e",.dot] ++ member
  let ts ← if let some us := testError suffix ts then pure us
    else testError [.plus,.word "e",.dot,.word "p1"] ts
  pure (want,ts)

def claims : Reader Expectations := fun ts => do
  let (x,ts) ← assertion [.word "p1"] (← begin ts)
  let (y,ts) ← assertion [.word "value"] ts
  let (z,ts) ← assertion [.word "eval",.lp,.rp] ts
  pure (⟨x,y,z⟩,← take [.rc] ts)

def readRow : Reader Row := fun ts => do
  let (n,ts) ← small (← take [.word "myObj",.dot,.word "i",.eq] ts)
  let ts ← begin (← finish ts)
  let (change,ts) ← if let some tail := take [.word "e",.dot,.word "i",.eq] ts then do
    let (x,tail) ← small tail
    pure (some x,← finish tail)
  else pure (none,ts)
  let ts ← take [.rc,.word "if",.lp,.word "myObj",.dot,.word "i",ne] ts
  let (want,ts) ← small ts
  pure (⟨n,change,want⟩,← testError [] (← take [.rp] ts))

def others : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (row,ts) ← readRow ts
    pure (row :: (← others n ts))

def parse (ts : Tokens) : Option Program := do
  let (lit,ts) ← literal ts
  let (expected,ts) ← claims ts
  let (first,ts) ← readRow ts
  pure ⟨lit,expected,first,← others 15 ts⟩

end JsProof.Test262.ThrowAlias
