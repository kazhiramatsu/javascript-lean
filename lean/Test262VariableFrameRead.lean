import Test262VariableFrameRun
import Test262ThrowValueLex

/-!
Closed Script grammar for eager Boolean bitwise tests, hoisted declarations and nested calls. Preserve both branches and comparison values. Semicolon insertion is restricted to legal boundaries and return may not be followed by a line break before its reference.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.VariableFrame
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take finish textToken booleanToken numberToken tight start)
open ForInGuard (ne bitAnd testError)
open Values (Text)

abbrev lex := ThrowValue.lex
abbrev Reader (A : Type) := Tokens → Option (A × Tokens)

def failed (tail : List Lexeme) (ts : Tokens) : Option Tokens := do
  let t ← take [.rp,.lc] ts
  let u ← testError [] t <|> testError ([.plus] ++ tail) t
  take [.rc] u

def id := Lexeme.word "__var"
def introCall : List Lexeme := [.lp,.word "function",.lp,.rp,.lc]
def finishCall : List Lexeme := [.rc,.rp,.lp,.rp,.semi]

def assignment (declares : Bool) : Reader Text := fun ts => do
  let t ← take ((if declares then [.word "var"] else []) ++ [id,.eq]) ts
  let (value,u) ← textToken t
  pure (value,← finish u)

def inside (declares : Bool) : Reader Text := fun ts => do
  let (value,t) ← assignment declares (← take introCall ts)
  pure (value,← take finishCall t)

def probe : Reader Text := fun ts => do
  let (value,t) ← textToken (← take [.word "if",.lp,id,ne] ts)
  pure (value,← failed [id] t)

def round (declares : Bool) : Reader Round := fun ts => do
  let (first,t) ← assignment declares (← take introCall ts)
  let (shared,t) ← inside false t
  let (hidden,t) ← inside true t
  let (seen,t) ← probe t
  let (outside,t) ← probe (← take finishCall t)
  pure (⟨first,shared,hidden,seen,outside⟩,t)

def frames (ts : Tokens) : Option Program := do
  let (initial,t) ← assignment true ts
  let (left,t) ← round true t
  let (right,[]) ← round false t | none
  pure (.frames ⟨initial,left,right⟩)

def closure (free : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.lc,.word "var",.word "__func",.eq,.word "function",.lp,.rp,.lc] ts
  take [.word free,.semi,.rc,.semi,.rc] (← start "return" t)

def chooseRead (ts : Tokens) : Option Program := do
  let (a,t) ← textToken (← take [.word "var",.word "THERE",.eq] ts)
  let (b,t) ← textToken (← take [.semi,.word "var",.word "HERE",.eq] t)
  let t ← failed [.word "__func"] (← take [.semi,.word "if",.lp,.word "__func",ne,
    .word "undefined"] t)
  let (test,t) ← booleanToken (← take [.word "if",.lp] t)
  let t ← closure "HERE" (← take [.rp] t)
  let t ← closure "THERE" (← take [.word "else"] t)
  let [] ← failed [.word "__func",.lp,.rp] (← take [.semi,.word "if",.lp,.word "__func",
    .lp,.rp,ne,.word "HERE"] t) | none
  pure (.selection ⟨a,b,test⟩)

def question := Lexeme.word "?"

def comparisonFailure (ts : Tokens) : Option Tokens := do
  let ts ← take [.rp,.rp,.lc] ts
  let t ← testError [] ts <|> (do
    let t ← tight (← take [.word "throw"] ts)
    let (_,u) ← textToken (← take [.word "new",.word "Test262Error",.lp] t)
    let (_,w) ← textToken (← take [.plus,.word "__y",.plus] u)
    take [.plus,.word "__z",.rp,.semi] w)
  take [.rc] t

def choices (ts : Tokens) : Option Program := do
  let (a,t) ← textToken (← take [.word "try",.lc,.word "__x",.eq,.word "__x",.semi,
    .word "__y",.eq,.word "__x",question] ts)
  let (b,t) ← textToken (← take [.colon] t)
  let (c,t) ← numberToken (← take [.semi,.word "__z",.eq,.word "__z",.same,
    .word "__x",question] t)
  let (d,t) ← numberToken (← take [.colon] t)
  let t ← testError [] (← take [.semi,.rc,.word "catch",.lp,.word "e",.rp,.lc] t)
  let (y,t) ← textToken (← take [.rc,.word "assert",.dot,.word "throws",.lp,
    .word "ReferenceError",.comma,.word "function",.lp,.rp,.lc,
    .word "__something__undefined",.eq,.word "__something__undefined",.semi,
    .rc,.rp,.semi,.word "if",.lp,.lp,.word "__y",ne] t)
  let (z,t) ← numberToken (← take [.rp,bitAnd,.lp,.word "__z",ne] t)
  let t ← comparisonFailure t
  let (first,t) ← textToken (← take [.word "var",.word "__x",.comma,.word "__y",.eq,
    .word "true",.comma,.word "__z",.eq,.word "__y",question] t)
  let (second,t) ← textToken (← take [.colon] t)
  let (last,t) ← textToken (← take [.semi,.word "if",.lp,.bang,.word "__y",bitAnd,
    .bang,.lp,.word "__z",.eq] t)
  let [] ← take [.rc] (← testError [] (← take [.rp,.rp,.lc] t)) | none
  pure (.choices ⟨a,b,c,d,y,z,first,second,last⟩)

def parse (ts : Tokens) := frames ts <|> chooseRead ts <|> choices ts

end JsProof.Test262.VariableFrame
