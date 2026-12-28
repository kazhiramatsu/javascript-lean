import ObjectArraySetLengthCalls
import Test262IteratorCopyRead

/-!
Length descriptor operations on fresh arrays. A computed property
key must evaluate to the exact UTF-16 text of length. Getter bodies
are restricted to an explicit harness error and can never pass as a
TypeError or RangeError.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text datum word number Reader)
open IteratorCopy.Read (endAssertion endObject)
open Assign (lengthKey)
open Arrays
open Arrays.SetLength (Request Invoked Evaluated Applied)
open Objects.Properties (Fields)
open Assignments (ascii)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
def lexAll := IteratorCopy.lexAll

inductive Expected where
  | typeError | rangeError | refused
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Shape where
  | value (n : Number) (configurable : Bool)
  | configurable (flag : Bool)
  | enumerable (flag : Bool)
  | writable (flag : Bool)
  | getter | setter
  deriving Repr, Lean.ToExpr

structure Attempt where
  locked : Bool
  fields : Shape
  expect : Expected
  deriving Repr, Lean.ToExpr

inductive Program where
  | localCalls (calls : List Attempt)
  | otherRealm (n : Number) (expect : Expected)
  deriving Repr, Lean.ToExpr

namespace Read

def throws : Reader Expected := fun t => do
  let (kind,t) ← word (← take [.word "assert",.dot,.word "throws",.lp] t)
  let result ← if kind = "RangeError" then some Expected.rangeError
    else if kind = "TypeError" then some .typeError else none
  return (result,← take [.comma,.word "function",.lp,.rp,.lc] t)

def named (t : Tokens) : Option Tokens := do
  let (lhs,t) ← text t
  if let some t := take [.plus] t then
    let (rhs,t) ← text t
    guard (decide (lhs ++ rhs = ascii "length"))
    return t
  guard (decide (lhs = ascii "length"))
  return t

theorem concatenated {t : Tokens} {a b i j k l m n} :
    (named (⟨.text a,i,l⟩::⟨.sign false,j,m⟩::⟨.text b,k,n⟩::t)).isSome = true ↔
      a ++ b = ascii "length" := by
  change ((do guard (decide (a ++ b = ascii "length"));pure t) : Option Tokens).isSome = true ↔ _
  by_cases h : a ++ b = ascii "length"
  · rw [decide_eq_true h];exact ⟨fun _ => h,fun _ => rfl⟩
  · rw [decide_eq_false h];exact ⟨fun bad => (by cases bad),fun bad => False.elim (h bad)⟩

def bool : Reader Bool := fun t => do
  let (.flag b,t) ← datum t | none
  return (b,t)

def shape : Reader Shape := fun t => do
  let (name,t) ← word (← take [.lc] t)
  let t ← take [.colon] t
  match name with
  | "value" =>
    let (x,t) ← number t
    let (b,t) ← bool (← take [.comma,.word "configurable",.colon] t)
    return (.value x b,← endObject t)
  | "get" =>
    let ⟨.word "new",_,false⟩::t ← take [.word "function",.lp,.rp,.lc,.word "throw"] t | none
    let (_,t) ← text (← take [.word "Test262Error",.lp] t)
    return (.getter,← endObject (← take [.rp,.semi,.rc] t))
  | "set" =>
    let t ← take [.word "function",.lp,.word "_value",.rp,.lc,.rc] t
    return (.setter,← endObject t)
  | _ =>
    let (b,t) ← bool t
    let t ← endObject t
    match name with
    | "writable" => return (.writable b,t)
    | "enumerable" => return (.enumerable b,t)
    | "configurable" => return (.configurable b,t)
    | _ => none
end Read
end JsProof.Test262.ArraySize
