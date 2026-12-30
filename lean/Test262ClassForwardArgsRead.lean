import Test262ClassForwardArgsRun

/-!
Keep every expectation separate from the inputs and the explicitly forwarded pair. Script and strict Script use the same lexical grammar and strict class bodies.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassForwardArgs
open JsProof.Objects
open JsProof.Values (Text)
open GeneratorMeta (V key num flag ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken)

open TargetSuper (fresh origin extendsFrom heritage build args Ran explicit explicit_done)
open FunctionNew (deny)
open CallTarget (Store)
open ClassCaptureArgs (OwnRead actual_length actual_index)

open AsyncFromSync (numberToken)

abbrev lex := AsyncFromSync.lexAll

def small (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,ts) ← numberToken ts
  guard (n ≤ 1000)
  pure (n,ts)

def assertion (subject : List Lexeme) (ts : Tokens) : Option (Nat × Tokens) := do
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp] ts
  let ts ← take subject ts
  let (n,ts) ← small (← take [.comma] ts)
  let (_,ts) ← textToken (← take [.comma] ts)
  pure (n,← take [.rp,.semi] ts)

def checks (field : String) (ts : Tokens) : Option (Observed × Tokens) := do
  let ts ← take [.lc,.word "constructCounts",.dot,.word field] ts
  let ts ← take [.increment,.semi] (← tight ts)
  let (n,ts) ← assertion [.word "arguments",.dot,.word "length"] ts
  let (a,ts) ← assertion [.word "arguments",.lb,.number 0,.rb] ts
  let (b,ts) ← assertion [.word "arguments",.lb,.number 1,.rb] ts
  pure (⟨n,a,b⟩,ts)

def pair (ts : Tokens) : Option (Pair × Tokens) := do
  let (a,ts) ← small (← take [.lp] ts)
  let (b,ts) ← small (← take [.comma] ts)
  pure (⟨a,b⟩,← take [.rp,.semi] ts)

def instanceLine (n name : String) (ts : Tokens) : Option (Pair × Tokens) := do
  pair (← take [.rc,.rc,.word "var",.word n,.eq,.word "new",.word name] ts)

def subclass (name counter result : String) (formals : List Lexeme) (ts : Tokens) :
    Option (Child × Tokens) := do
  let ts ← take [.word "class",.word name,.word "extends",.word "Base",.lc,
    .word "constructor",.lp] ts
  let (test,ts) ← checks counter (← take [.rp] (← take formals ts))
  let (sent,ts) ← pair (← take [.word "super"] ts)
  let (provided,ts) ← instanceLine result name ts
  let (arity,ts) ← assertion [.word name,.dot,.word "length"] ts
  pure (⟨provided,sent,test,arity⟩,ts)

def parse (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "constructCounts",.eq,.lc,.word "base",.colon,
    .number 0,.comma,.word "subclass",.colon,.number 0,.comma,.word "subclass2",
    .colon,.number 0,.rc,.semi] ts
  let (base,ts) ← checks "base" (← take [.word "class",.word "Base",.lc,
    .word "constructor",.lp,.rp] ts)
  let (initial,ts) ← instanceLine "b" "Base" ts
  let (sub,ts) ← subclass "Subclass" "subclass" "s" [] ts
  let (sub2,ts) ← subclass "Subclass2" "subclass2" "s2" [.word "x",.comma,.word "y"] ts
  let (n,ts) ← assertion [.word "constructCounts",.dot,.word "base"] ts
  let (a,ts) ← assertion [.word "constructCounts",.dot,.word "subclass"] ts
  let (b,[]) ← assertion [.word "constructCounts",.dot,.word "subclass2"] ts | none
  pure ⟨initial,base,sub,sub2,⟨n,a,b⟩⟩

end JsProof.Test262.ClassForwardArgs
