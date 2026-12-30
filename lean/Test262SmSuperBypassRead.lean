import Test262SmSuperSelectRead
import Test262SmSuperHomeMethod
import ObjectTag
import Test262IntrinsicOwnMaterialize

/-!
Require complete Script structure. Preserve all operand and expected values of three prototypes tests, including both class and object literal in the call pair.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperBypass
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open Objects.Iteration

abbrev lex := SmSuperSpread.lex
open SmSuperDelete (same endCheck ctor superCall method)
open SmSuperHome (parent)
open SmSuperDispatch (number)

structure Changes where
  initial : Text
  poison : Text
  next : Text
  check : Text
  prior : Text
  written : Text
  expected : Text
  locked : Text
  deriving Lean.ToExpr

structure StaticData where
  flag : Bool
  getter : Nat
  poison : Text
  getterPoison : Text
  observed : Bool
  expected : Nat
  deriving Lean.ToExpr

inductive Program where
  | basic (value : Text)
  | skips (changes : Changes)
  | statics (data : StaticData)
  deriving Lean.ToExpr

def finishLine (xs : List Lexeme) (t : Tokens) := do finish (← take xs t)
def throws (t : Tokens) : Option (Text × Tokens) := do
  let (m,t) ← textToken (← tight (← take [.word "throw"] t))
  pure (m,← take [.rc] (← finish t))

def assertions (t : Tokens) := do
  let t ← endCheck (← take [.word "super",.dot,.word "toString",.lp,.rp,.comma,
    .word "super",.lb,.str (ascii "toString"),.rb,.lp,.rp] (← same (← method "test" t)))
  let t ← endCheck (← take [.word "super",.dot,.word "toString",.lp,.rp,.comma,
    .word "this",.dot,.word "toString",.lp,.rp] (← same t))
  take [.rc,.rc] t

def basic (ts : Tokens) : Option Program := do
  let t ← ctor (← take [.word "class",.word "toStringTest",.lc] ts)
  let (v,t) ← textToken (← take [.word "this",.dot,.word "foo",.eq] t)
  let t ← assertions (← take [.rc] (← finish t))
  let t ← finishLine [.word "new",.word "toStringTest",.lp,.rp,.dot,.word "test",.lp,.rp] t
  let t ← assertions (← take [.word "let",.word "toStrOL",.eq,.lc] t)
  let [] ← finishLine [.word "toStrOL",.dot,.word "test",.lp,.rp] (← finish t) | none
  pure (.basic v)

def checkThis (field : String) (t : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← textToken (← take [.word "this",.dot,.word field,.comma] (← same t))
  pure (s,← endCheck t)
def write (target field : String) (t : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← textToken (← take [.word target,.dot,.word field,.eq] t)
  pure (s,← finish t)
def run (method : String) := finishLine [.word "instance",.dot,.word method,.lp,.rp]
def header (t : Tokens) :=
  take [.rc,.word "class",.word "derived",.word "extends",.word "base",.lc] t

def skips (ts : Tokens) : Option Program := do
  let t ← superCall (← ctor (← header (← parent "base" ts)))
  let (v,t) ← write "this" "prop" t
  let (e,t) ← throws (← method "toString" (← take [.rc] t))
  let t ← endCheck (← take [.word "super",.dot,.word "prop",.comma,.word "undefined"]
    (← same (← method "testSkipGet" t)))
  let t ← method "testSkipDerivedOverrides" (← take [.rc] t)
  let t ← endCheck (← take [.word "super",.lb,.str (ascii "toString"),.rb,.lp,.rp,.comma,
    .word "Object",.dot,.word "prototype",.dot,.word "toString",.dot,.word "call",.lp,
    .word "this",.rp] (← same t))
  let t ← method "testSkipSet" (← take [.rc] t)
  let (x,t) ← write "super" "prop" t
  let (a,t) ← checkThis "prop" t
  let (b,t) ← checkThis "nonWritableProp" t
  let (y,t) ← write "super" "nonWritableProp" t
  let (c,t) ← checkThis "nonWritableProp" t
  let (l,t) ← textToken (← take [.rc,.rc,.word "Object",.dot,.word "defineProperty",.lp,
    .word "derived",.dot,.word "prototype",.comma,.str (ascii "nonWritableProp"),.comma,.lc,
    .word "writable",.colon,.word "false",.comma,.word "value",.colon] t)
  let t ← finishLine [.word "let",.word "instance",.eq,.word "new",.word "derived",.lp,.rp]
    (← finishLine [.rc,.rp] t)
  let [] ← run "testSkipSet" (← run "testSkipDerivedOverrides" (← run "testSkipGet" t)) | none
  pure (.skips ⟨v,e,x,a,b,y,c,l⟩)

def funHead (name : String) (t : Tokens) := do
  method name (← take [.word "static"] t)
def getter (t : Tokens) := do method "accessor" (← take [.word "static",.word "get"] t)

def statics (t : Tokens) : Option Program := do
  let t ← funHead "found" (← parent "base" t)
  let (mark,t) ← SmSuperSelect.boolean (← take [.word "this",.dot,.word "foundCalled",.eq] t)
  let t ← getter (← take [.rc] (← finish t))
  let t ← endCheck (← take [.word "this",.comma,.word "derived"] (← same t))
  let (n,t) ← number (← tight (← take [.word "return"] t))
  let t ← method "notFound" (← take [.rc] (← finish t))
  let t ← ctor (← header (← take [.rc] t))
  let (e,t) ← throws (← funHead "found" (← take [.rc] t))
  let (f,t) ← throws (← getter t)
  let t ← funHead "test" t
  let t ← endCheck (← take [.word "super",.lb,.str (ascii "notFound"),.rb,.comma,.word "undefined"]
    (← same t))
  let t ← finishLine [.word "super",.dot,.word "found",.lp,.rp] t
  let t ← finishLine [.word "let",.word "calledDesc",.eq,.word "Object",.dot,
    .word "getOwnPropertyDescriptor",.lp,.word "derived",.comma,.str (ascii "foundCalled"),.rp] t
  let (yes,t) ← SmSuperSelect.boolean (← take [.word "calledDesc",.dot,.word "value",.comma] (← same t))
  let (want,t) ← number (← take [.word "super",.dot,.word "accessor",.comma] (← same (← endCheck t)))
  let [] ← finishLine [.rc,.rc,.word "derived",.dot,.word "test",.lp,.rp] (← endCheck t) | none
  pure (.statics ⟨mark,n,e,f,yes,want⟩)

def parse (t : Tokens) : Option Program :=
  if (take [.word "class",.word "toStringTest"] t).isSome then basic t
  else if (take [.word "class",.word "base",.lc,.word "constructor",.lp,.rp,.lc,.rc,.rc] t).isSome
    then skips t
    else statics t

end JsProof.Test262.SmSuperBypass
