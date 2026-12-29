import Test262TypedFromTruncateRead

/-!
Successful direct-constructor calls in testTypedArray.js. Accept
exactly one passthrough factory list. Preserve the requested values
and the independent expectations at every observed position.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorObject
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take text word datum)
open TypedFromEdit (nat)
open Assignments (ascii)

abbrev Tokens := Lex.Tokens
def lexAll := TypedFromEdit.lexAll

inductive Source where
  | cut (p : TypedFromTruncate.Program)
  | arrayLike (a b : Nat)
  | generator (big : Bool) (x y : Datum)
  | sparse (n : Nat) (s : Text)
  deriving Repr, Lean.ToExpr

def Source.big : Source → Bool
  | .generator b .. => b
  | _ => false

structure Program where
  source : Source
  n : Nat
  expected : List Datum
  deriving Repr, Lean.ToExpr

namespace Read

def head (big : Bool) (formal : String) :=
  take [.word (if big then "testWithBigIntTypedArrayConstructors"
    else "testWithTypedArrayConstructors"),.lp,.word "function",.lp,.word formal,.rp,.lc]

def ending := take [.rc,.comma,.word "null",.comma,.lb,.str (ascii "passthrough"),.rb,.rp,.semi]
def construct (id ctor arg : String) :=
  take [.word "var",.word id,.eq,.word "new",.word ctor,.lp,.word arg,.rp,.semi]
def eq := take [.word "assert",.dot,.word "sameValue",.lp]
def close := take [.rp,.semi]

def size : Reader Nat := fun t => do
  let (n,t) ← nat (← take [.word "typedArray",.dot,.word "length",.comma] (← eq t))
  return (n,← close t)

def observe (k : Nat) : Reader Datum := fun t => do
  let (v,t) ← datum (← take [.word "typedArray",.lb,.decimal k,.rb,.comma] (← eq t))
  return (v,← close t)

def identity (t : Tokens) : Option Tokens := do
  let t ← take [.word "typedArray",.dot,.word "constructor",.comma,.word "TA"] (← eq t)
  let t ← take [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "typedArray",.rp,
    .comma,.word "TA",.dot,.word "prototype"] (← eq (← close t))
  close t

def yieldItem (b : Bool) : Reader Datum := fun t => do
  let t ← take [.word "yield"] t
  let ⟨_,_,false⟩ :: _ := t | none
  let (x,t) ← datum t
  match b,x with
  | true,.big _ | false,.number _ => return (x,← take [.semi] t)
  | _,_ => none

def gen (b : Bool) (t : Tokens) : Option Program := do
  let t ← head b "TA" t
  let t ← take [.word "var",.word "obj",.eq,.lp,.word "function",.word "*",.lp,.rp,.lc] t
  let (x,t) ← yieldItem b t
  let (y,t) ← yieldItem b t
  let t ← take [.rc,.rp,.lp,.rp,.semi] t
  let (n,t) ← size (← construct "typedArray" "TA" "obj" t)
  let (a,t) ← observe 0 t
  let (d,t) ← observe 1 t
  let [] ← ending (← identity t) | none
  return ⟨.generator b x y,n,[a,d]⟩

def like (t : Tokens) : Option Program := do
  let (x,t) ← nat (← take [.word "var",.word "obj",.eq,.lc,.word "length",.colon,.decimal 2,
    .comma,.decimal 0,.colon] t)
  let (y,t) ← nat (← take [.comma,.decimal 1,.colon] t)
  let t ← take [.rc,.semi,.word "obj",.lb,.word "Symbol",.dot,.word "iterator",
    .rb,.eq,.word "null",.semi] t
  let t ← construct "typedArray" "TypedArray" "obj" (← head false "TypedArray" t)
  let t ← take [.word "assert",.lp,.word "typedArray",.word "instanceof",.word "TypedArray",
    .rp,.semi] t
  let (n,t) ← size t
  let (a,t) ← observe 0 t
  let (b,t) ← observe 1 t
  let [] ← ending t | none
  return ⟨.arrayLike x y,n,[a,b]⟩
end Read
end JsProof.Test262.TypedCtorObject
