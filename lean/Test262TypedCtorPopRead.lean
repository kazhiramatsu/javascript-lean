import Test262TypedCtorObjectSyntax

/-!
A capture named values is reassigned a fresh ordinary array for
each helper call. The constructor sees a different array. Its
iterator inherits a replacement next method with a non-local pop.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorPop
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take text word datum)
open TypedFromEdit (nat)
open Assignments (ascii)

abbrev Tokens := Lex.Tokens
def lexAll := TypedFromEdit.lexAll

structure Program where
  values : List Nat
  arg : Nat
  length : Nat
  expected : List Nat
  deriving Repr, Lean.ToExpr

namespace Read
def holder (t : Tokens) : Option Tokens := do
  let t ← take [.word "let",.word "ArrayIteratorPrototype",.eq,.word "Object",.dot,
    .word "getPrototypeOf",.lp,.lb,.rb,.dot,.word "values",.lp,.rp,.rp,.semi] t
  let t ← take [.word "let",.word "values",.semi,.word "ArrayIteratorPrototype",.dot,
    .word "next",.eq,.word "function",.lp,.rp,.lc] t
  let ⟨.equal true false,_,_⟩ :: t ← take [.word "let",.word "done",.eq,
    .word "values",.dot,.word "length"] t | none
  let t ← take [.decimal 0,.semi,.word "let",.word "value",.eq,
    .word "values",.dot,.word "pop",.lp,.rp,.semi,.word "return"] t
  let ⟨.lc,_,false⟩ :: t := t | none
  take [.word "value",.comma,.word "done",.rc,.semi,.rc,.semi] t

def expected : Nat → List Nat → Reader (List Nat)
  | 0,acc,t => some (acc.reverse,t)
  | n+1,acc,t => do
    let (x,t) ← TypedFromTruncate.Read.observe acc.length t
    expected n (x::acc) t
end Read

def parse (t : Tokens) : Option Program := do
  let t ← TypedCtorObject.Read.head false "TypedArray" (← Read.holder t)
  let (values,t) ← TypedFromEdit.Read.entries 5 [] (← take [.word "values",.eq,.lb] t)
  let (arg,t) ← nat (← take [.semi,.word "var",.word "ta",.eq,.word "new",
    .word "TypedArray",.lp,.lb] t)
  let t ← TypedFromTruncate.Read.check (← take [.rb,.rp,.semi] t)
  let (n,t) ← nat (← take [.dot,.word "length",.comma] t)
  guard (n ≤ 5)
  let (expected,t) ← Read.expected n [] (← take [.rp,.semi] t)
  let [] ← TypedCtorObject.Read.ending t | none
  return ⟨values,arg,n,expected⟩
end JsProof.Test262.TypedCtorPop
