import Test262SmClassReject
import Test262SmSuperDispatchForward
import ObjectHasInstance
import ObjectClassStatic

/-!
Read class declarations and expressions, direct invocations through assert.throws, static and string-named constructors, and prototype observations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassDirect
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

open SmSuperDispatch (number)

open CallTarget (Frame getNewTarget)

open Proxies
open GeneratorMeta (fn hidden link)
open Assign (lengthKey indexKey)

open SmSuperDispatch (Invoked)
open ClassDefinition (Parent)


abbrev lex := SmSuperSpread.lex

structure Pair where
  name : String
  parentNull : Bool
  staticFirst : Bool
  deriving Lean.ToExpr

inductive Program where
  | denied (parent child third fourth : String)
  | name (first second : String) (result : Text)
  | strings (first second : String) (left right : Bool)
  | statics (rows : List Pair)
  deriving Lean.ToExpr

def accept (xs : List Lexeme) (t : Tokens) := (take xs t).getD t

def declaration (t : Tokens) := do cls (← take [.word "class"] t)
def body := take [.lc,.word "constructor",.lp,.rp,.lc,.rc,.rc]
def same := take [.word "assert",.dot,.word "sameValue",.lp]
def report (t : Tokens) := do finish (← take [.rp] t)
def rejected := SmClassReject.prefixOf

def named (x : String) (t : Tokens) := do report (← take [.word x] (← rejected t))

def expression (parent : Option String) (anonymous : Bool) (t : Tokens) :
    Option (String × Tokens) := do
  let t ← take [.word "class"] (← rejected t)
  let (name,t) ← if anonymous then pure ("",t) else cls t
  let t ← match parent with
    | none => some t
    | some p => do
      guard (p != name)
      take [.word "extends",.word p] t
  pure (name,← report (← body t))

def noCall (a : String) (t : Tokens) : Option Program := do
  let (b,t) ← declaration (← named a t)
  guard (a != b)
  let t ← named b (← body (← take [.word "extends",.word a] t))
  let (_,t) ← expression none true t
  let (_,t) ← expression (some a) true t
  let (c,t) ← expression none false t
  let (d,[]) ← expression (some a) false t | none
  pure (.denied a b c d)

def viaDefault (a : String) (t : Tokens) : Option Program := do
  let (b,t) ← declaration t
  let (obj,t) ← cls (← take [.word "extends",.word a,.lc,.rc,.word "var"] t)
  guard (a != b && a != obj && b != obj)
  let t ← finish (← take [.eq,.word "new",.word b,.lp,.rp] t)
  let (v,t) ← textToken (← take [.word obj,.dot,.word "constructor",.dot,.word "name",.comma]
    (← same t))
  let [] ← report t | none
  pure (.name a b v)

def returned (x : String) (t : Tokens) : Option (Bool × Tokens) := do
  let t ← take [.lc,.str (ascii "constructor"),.lp,.rp,.lc,.word "return"] t
  let t ← finish (← take [.lc,.rc] (← tight t))
  let t ← same (← take [.rc,.rc] t)
  let (expected,t) ← booleanToken (← take [.word "new",.word x,.lp,.rp,.word "instanceof",.word x,.comma] t)
  pure (expected,← report t)

def objectReturn (a : String) (t : Tokens) : Option Program := do
  let (first,t) ← returned a t
  let (b,t) ← declaration t
  guard (a != b)
  let (second,[]) ← returned b (← take [.word "extends",.word "class",.lc,.rc] t) | none
  pure (.strings a b first second)

def constructor (isStatic : Bool) (t : Tokens) : Option Tokens := do
  let t ← if isStatic then take [.word "static"] t else some t
  pure (accept [.semi] (← take [.word "constructor",.lp,.rp,.lc,.rc] t))

def row (x : String) (t : Tokens) : Option (Pair × Tokens) := do
  let parent := take [.word "extends",.word "null"] t
  let t ← take [.lc] (parent.getD t)
  let first := (take [.word "static"] t).isSome
  let t ← constructor (!first) (← constructor first t)
  pure (⟨x,parent.isSome,first⟩,← take [.rc] t)

def rest (seen : List String) : Nat → Tokens → Option (List Pair)
  | _,[] => some []
  | 0,_::_ => none
  | n+1,t => do
    let (x,t) ← declaration t
    guard (!seen.contains x)
    let (r,t) ← row x t
    pure (r::(← rest (x::seen) n t))

def parse (ts : Tokens) : Option Program := do
  let (x,t) ← declaration ts
  if let some u := body t then
    if (rejected u).isSome then noCall x u else viaDefault x u
  else if (take [.lc,.str (ascii "constructor")] t).isSome then
    objectReturn x t
  else do
    let (r,t) ← row x t
    pure (.statics (r::(← rest [x] 12 t)))

end JsProof.Test262.SmClassDirect
