import Test262BindingLex
import Test262AsyncFromSyncSyntax
import Test262TargetSuperClass

/-!
Fixed constructor operations and independently checked expectations. No line terminator is allowed before a value returned explicitly.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DerivedReturn
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open Destructuring (Reader)
open AsyncFromSync (take textToken tight numberToken booleanToken)
open FunctionNew (Store deny)

abbrev lex := Destructuring.lexAll

theorem scanned (ok : lex b = .ok ts) : Destructuring.Scanned false (bytes b) ts := by
  unfold lex Destructuring.lexAll at ok
  dsimp only at ok
  cases step : Destructuring.scan ((bytes b).length+1) false (bytes b) with
  | none => rw [step] at ok;cases ok
  | some out => rw [step] at ok;cases ok;exact Destructuring.scan_sound step

def endAssert (ts : Tokens) : Option Tokens := do
  let (_,ts) ← textToken (← take [.comma] ts)
  take [.rp,.semi] ts

def same (term : List Lexeme) (ts : Tokens) : Option Tokens :=
  take ([.word "assert",.dot,.word "sameValue",.lp] ++ term ++ [.comma]) ts

def numeric (term : List Lexeme) (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,ts) ← numberToken (← same term ts)
  pure (n,← endAssert ts)

def bool (term : List Lexeme) (ts : Tokens) : Option (Bool × Tokens) := do
  let (n,ts) ← booleanToken (← same term ts)
  pure (n,← endAssert ts)

def reference := [Lexeme.word "exn",.word "instanceof",.word "ReferenceError"]

def missing (name : String) (ts : Tokens) : Option (Bool × Tokens) := do
  let ts ← endAssert (← take [.word "undefined"] (← same [.word name,.dot,.word "prp1"] ts))
  let (prop,ts) ← textToken (← take [.word "assert",.dot,.word "sameValue",.lp,
    .word name,.dot,.word "hasOwnProperty",.lp] ts)
  guard (prop = [112,114,112,49])
  let (v,ts) ← booleanToken (← take [.rp,.comma] ts)
  pure (v,← endAssert ts)

def firstClass (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "class",.word "Base",.lc,.word "constructor",.lp,.word "a",.comma,
    .word "b",.rp,.lc,.word "var",.word "o",.eq,.word "new",.word "Object",.lp,.rp,.semi,
    .word "o",.dot,.word "prp",.eq,.word "a",.plus,.word "b",.semi,.word "return"] ts
  take [.word "o",.semi,.rc,.rc] (← tight ts)

def derived (name : String) (params : List Lexeme) (ts : Tokens) : Option Tokens :=
  take ([.word "class",.word name,.word "extends",.word "Base",.lc,.word "constructor",.lp]
    ++ params ++ [.rp,.lc]) ts

def catchError (ts : Tokens) := take [.rc,.word "catch",.lp,.word "e",.rp,.lc,.word "exn",
  .eq,.word "e",.semi,.rc] ts

def secondClass (ts : Tokens) : Option (Bool × Bool × Tokens) := do
  let ts ← derived "Subclass" [.word "a",.comma,.word "b"] ts
  let ts ← take [.word "var",.word "exn",.semi,.word "try",.lc,.word "this",.dot,
    .word "prp1",.eq,.number 3,.semi] ts
  let (ex,ts) ← bool reference (← catchError ts)
  let ts ← take [.word "super",.lp,.word "a",.comma,.word "b",.rp,.semi] ts
  let ts ← endAssert (← take [.word "a",.plus,.word "b"]
    (← same [.word "this",.dot,.word "prp"] ts))
  let (own,ts) ← missing "this" ts
  let ts ← tight (← take [.word "return"] ts)
  pure (ex,own,← take [.word "this",.semi,.rc,.rc] ts)

def instantiate (v ctor : String) (xs : List Lexeme) (ts : Tokens) :
    Option (Nat × Tokens) := do
  let ts ← take ([.word "var",.word v,.eq,.word "new",.word ctor,.lp] ++ xs ++ [.rp,.semi]) ts
  numeric [.word v,.dot,.word "prp"] ts

def thirdClass (ts : Tokens) : Option (Bool × Bool × Tokens) := do
  let ts ← derived "Subclass2" [.word "x"] ts
  let ts ← take [.word "super",.lp,.number 1,.comma,.number 2,.rp,.semi,
    .word "if",.lp,.word "x",.word "<",.number 0,.rp,.word "return",.semi,
    .word "var",.word "called",.eq,.word "false",.semi,.word "function",.word "tmp",
    .lp,.rp,.lc,.word "called",.eq,.word "true",.semi,.word "return"] ts
  let ts ← take [.number 3,.semi,.rc,.word "var",.word "exn",.eq,.word "null",.semi,
    .word "try",.lc,.word "super",.lp,.word "tmp",.lp,.rp,.comma,.number 4,.rp,.semi] (← tight ts)
  let (ex,ts) ← bool reference (← catchError ts)
  let (side,ts) ← bool [.word "called"] ts
  pure (ex,side,← take [.rc,.rc] ts)

def throws (err : String) (term : List Lexeme) (ts : Tokens) : Option Tokens :=
  take ([.word "assert",.dot,.word "throws",.lp,.word err,.comma,.word "function",.lp,.rp,.lc]
    ++ term ++ [.semi,.rc,.rp,.semi]) ts

def refusedCall (name : String) (ts : Tokens) :=
  throws "TypeError" [.word name,.dot,.word "call",.lp,.word "new",.word "Object",.lp,.rp,
    .comma,.number 1,.comma,.number 2,.rp] ts

structure Program where
  unbound : Bool
  inside : Bool
  baseValue : Nat
  subValue : Nat
  outside : Bool
  duplicate : Bool
  called : Bool
  positive : Nat
  negative : Nat
  deriving Lean.ToExpr, Repr, DecidableEq

def parse (ts : Tokens) : Option Program := do
  let (ex,own,ts) ← secondClass (← firstClass ts)
  let (b,ts) ← instantiate "b" "Base" [.number 1,.comma,.number 2] ts
  let (s,ts) ← instantiate "s" "Subclass" [.number 2,.comma,.minus,.number 1] ts
  let (outside,ts) ← missing "s" ts
  let (ex',side,ts) ← thirdClass ts
  let (s2,ts) ← instantiate "s2" "Subclass2" [.number 1] ts
  let (s3,ts) ← instantiate "s3" "Subclass2" [.minus,.number 1] ts
  let ts ← refusedCall "Base" (← refusedCall "Subclass" ts)
  let ts ← take [.rc,.rc] (← derived "BadSubclass" [] ts)
  let [] ← throws "ReferenceError" [.word "new",.word "BadSubclass",.lp,.rp] ts | none
  pure ⟨ex,own,b,s,outside,ex',side,s2,s3⟩

end JsProof.Test262.DerivedReturn
