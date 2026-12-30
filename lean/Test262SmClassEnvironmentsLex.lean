import Test262SmFieldBinding
import Test262HarnessNativeRead

/-!
Read a named class with its explicit empty constructor, both for-of lists, strict write probes and complete eval operands. Non-substituting template literals reuse the ASCII cooking and line-ending scanner.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassEnvironments
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)

def piece (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  if c = '\u0060' then do
    let (s,t) ← HarnessNative.Decode.template cs
    pure (.symbol (.str s),t)
  else SmGeneratorSyntax.piece line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
abbrev lex := SmScanner.lex scheme

structure Assign where
  name : String
  keyName : String
  value : Nat
  deriving Lean.ToExpr

structure Loop where
  left : Assign
  right : Assign
  target : String
  deriving Lean.ToExpr

structure Nested where
  outer : String
  inner : String
  left : String
  right : String
  expected : Bool
  deriving Lean.ToExpr

structure Parameter where
  name : String
  formal : String
  body : String
  value : Nat
  expected : Nat
  deriving Lean.ToExpr

structure Shadow where
  existing : String
  message : Text
  name : String
  value : Nat
  used : String
  expected : Nat
  deriving Lean.ToExpr

structure Alias where
  className : String
  saved : String
  updated : Nat
  expected : Nat
  deriving Lean.ToExpr

structure Program where
  first : Loop
  second : Loop
  declaration : Text
  expression : Text
  distinct : Nested × Nested
  parameters : Parameter × Parameter
  shadow : Shadow
  saved : Alias
  deriving Lean.ToExpr

def beginClass (t : Tokens) : Option (String × Tokens) := do
  let (x,t) ← cls (← take [.word "class"] t)
  let t ← take [.lc,.word "constructor",.lp,.rp,.lc,.rc] t
  pure (x,(take [.semi] t).getD t)

def attempt (t : Tokens) : Option (Assign × Tokens) := do
  let (x,t) ← beginClass t
  let (y,t) ← cls (← take [.word "tryBreak",.lp,.rp,.lc] t)
  let (v,t) ← number (← take [.eq] t)
  pure (⟨x,y,v⟩,← take [.rc,.rc] (← finish t))

def throws (name : String) (t : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word name,.comma,.lp,.rp] t
  take [.arrow] (← tight t)

def call (x : String) (t : Tokens) := take [.word "new",.word x,.lp,.rp,.dot,.word "test",.lp] t

def loop (t : Tokens) : Option (Loop × Tokens) := do
  let (a,t) ← attempt t
  let (z,t) ← cls (← take [.word "for",.lp,.word "let"] t)
  guard (z != a.name)
  let (b,t) ← attempt (← take [.word "of",.lb,.word a.name,.comma] t)
  let t ← throws "TypeError" (← take [.rb,.rp] t)
  let t ← take [.word "new",.word z,.lp,.rp,.dot,.word "tryBreak",.lp,.rp,.rp] t
  pure (⟨a,b,z⟩,← finish t)

def hazard (t : Tokens) : Option (Text × Tokens) := do
  let t ← throws "ReferenceError" t
  let (s,t) ← textToken (← take [.word "eval",.lp] t)
  pure (s,← finish (← take [.rp,.rp] t))

end JsProof.Test262.SmClassEnvironments
