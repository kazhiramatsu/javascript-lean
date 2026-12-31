import Test262SmTypedClone
import Test262TemplateValuesLex

/-!
Read every template delimiter, the unique identifier substitution and all three phases of the typed-copy Script. The resulting strings are independently parsed as indirect eval Scripts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedWrap
open Objects
open Values (Text Number Datum)
open GeneratorMeta (V key str flag num unpack repack guarded ascii)
open TypedArrays (Witness Element)
open TypedArrays.Species (big)
open TypedArrays.Construction (Initialized)
open TypedArrays.Copy (Path geometry target)
open TypedArrays.Transfer (Copied lane)
open TypedCtorCopy (destination readAt Converted)
open TypedArrayIndex (Filled region converted exactCell Snapshot)
open TypedArrayResize (format)
open ByteConversions (atIndex)
open DataViews (Bytes)
open SmTypedShell (Ctor roster Group)
open FunctionNew (Store deny)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open SmSuperSpread (number)


open SmTypedClone (bodyError nativeLoop)
open TemplateValues.Scanner (start boundary)
open SmGeneratorSyntax (rescan)
abbrev lex := TemplateValues.lex

/-- Only an unchanged cooked value may reach indirect eval in this profile. -/
def sectionText (head hole : Bool) (ts : Tokens) : Option (Text × Tokens) := do
  let (raw,t) ← textToken (← take [start head] ts)
  let (cooked,t) ← textToken t
  guard (raw = cooked)
  let mark := boundary (if hole then .hole else .final)
  pure (cooked,← take [mark] t)

def evalStart := take [.word "g",.dot,.word "eval",.lp]

def plain (ts : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← sectionText true false (← evalStart ts)
  pure (s,← take [.rp,.semi] t)

structure Substitution where
  before : Text
  after : Text
  deriving DecidableEq, Lean.ToExpr

def Substitution.code (s : Substitution) (e : Element) :=
  s.before ++ ascii e.name ++ s.after

def expand (name : String) (ts : Tokens) : Option (Substitution × Tokens) := do
  let (prefixText,t) ← sectionText true true (← evalStart ts)
  let t ← take [.word name,.dot,.word "name"] t
  let (suffixText,t) ← sectionText false false t
  pure (⟨prefixText,suffixText⟩,← take [.rp,.semi] t)

def literal (arg : String) (ts : Tokens) : Option (List Nat × Tokens) := do
  let t ← take [.word "new",.word arg,.lp,.lb] ts
  let (xs,t) ← SmTypedDetach.items 32 t
  pure (xs,← take [.rp,.semi] t)

def copy := take [.word "let",.word "b",.eq,.word "new",.word "ctor2",.lp,.word "a",.rp,.semi]
def donor := take [.word "let",.word "a",.eq]

def expect (buffer : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "Object",.dot,
    .word "getPrototypeOf",.lp,.word "b"] ts
  let t ← if buffer then take [.dot,.word "buffer"] t else pure t
  take [.rp,.dot,.word "constructor",.comma,
    .word (if buffer then "ArrayBuffer" else "ctor2"),.rp,.semi] t

def close (ts : Tokens) : Option Tokens := do
  take [.rc,.rc] (← expect true (← expect false ts))

def define (saved : Bool) := take [.word "Object",.dot,.word "defineProperty",.lp,
  .word "ArrayBuffer",.comma,.word "Symbol",.dot,.word "species",.comma,
  .word (if saved then "origSpecies" else "modSpecies"),.rp,.semi]

def setup (keyword : String) (ts : Tokens) : Option (Text × Tokens) := do
  let t ← take [.word keyword,.word "origSpecies",.eq,.word "Object",.dot,
    .word "getOwnPropertyDescriptor",.lp,.word "ArrayBuffer",.comma,
    .word "Symbol",.dot,.word "species",.rp,.semi,.word keyword,.word "modSpecies",
    .eq,.lc,.word "get"] ts
  let (msg,t) ← bodyError t
  pure (msg,← take [.rc,.semi] t)

structure Program where
  interpolated : Substitution
  items : List Nat
  message : Text
  vars : Text
  replace : Text
  restore : Text
  deriving Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "let",.word "g",.eq,.word "$262",.dot,.word "createRealm",.lp,
    .rp,.dot,.word "global",.semi] ts
  let (s,t) ← expand "ctor" (← donor (← nativeLoop "ctor" t))
  let t ← close (← copy (← nativeLoop "ctor2" t))
  let (m,t) ← setup "let" t
  let (ns,t) ← literal "ctor" (← donor (← nativeLoop "ctor" t))
  let t ← define false (← nativeLoop "ctor2" t)
  let t ← close (← define true (← copy t))
  let t ← take [.word "g",.dot,.word "otherArrayBuffer",.eq,.word "ArrayBuffer",.semi] t
  let (vars,t) ← plain t
  let (r,t) ← expand "ctor" (← donor (← nativeLoop "ctor" t))
  guard (s = r)
  let (install,t) ← plain (← nativeLoop "ctor2" t)
  let (reset,t) ← plain (← copy t)
  let [] ← close t | none
  pure ⟨s,ns,m,vars,install,reset⟩

end JsProof.Test262.SmTypedWrap
