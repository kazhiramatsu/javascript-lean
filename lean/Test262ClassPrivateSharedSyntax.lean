import Test262ClassPrivateMembers
import Test262ClassGeneratorLaws
import Test262FunctionMetadataHeap

/-!
A class binds one lexical private method shared by its instances.
The source distinguishes an ordinary function, a generator and an
ordinary method called by both public and private field initializers.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateShared
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)
open ClassPrivateMembers (observe Observed observe_iff)
open FunctionMetadata (ascii)
open CompoundPrivate (applyCode)

abbrev Tokens := Runtime.Tokens
abbrev lexAll := ClassPrivateOrder.lexAll
abbrev World := Classes.Store

inductive Kind where
  | ordinary | generator | fields
  deriving Repr, Lean.ToExpr

inductive Observation where
  | ordinary (value title : Datum)
  | generator (value done title : Datum)
  | fields (publicValue hidden : Datum)
  deriving Repr, Lean.ToExpr

structure Script where
  kind : Kind
  body : Datum
  ownThis : Bool
  typeName : Datum
  inside : Observation
  ownProto : Bool
  ownClass : Bool
  ownFirst : Bool
  outside : Observation
  deriving Repr, Lean.ToExpr

inductive Flavor where
  | generator | asyncMethod | asyncGenerator
  deriving Repr, Lean.ToExpr

inductive Case where
  | title (stat : Bool) (kind : Flavor) (expected : Datum)
  | two (script : Script)
  deriving Repr, Lean.ToExpr

structure Program where
  expression : Bool
  subject : Case
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine stringKey)
open ClassDefault.Read (same)
open ObjectBox.Read (assertionEnd)
open ClassPrivateMembers.Read (literal expected returned)

def assertion (what : List Lexeme) (t : Tokens) : Option (Datum × Tokens) := do
  expected (← take what (← same t))

def part (name : String) : List Lexeme := [.word name,.dot]
def self := part "this" ++ [.word "#",.word "m"]
def ref := part "c" ++ [.word "ref"]

def title (t : Tokens) : Option Program := do
  let (expression,t) ← ClassPrivateMembers.Read.start t
  let kw := take [.word "static"] t
  let t := kw.getD t
  let asynchronous := take [.word "async"] t
  if let some following := asynchronous then sameLine following
  let t := asynchronous.getD t
  let star := take [.star] t
  let kind ← match asynchronous,star with
    | none,some _ => some Flavor.generator
    | some _,some _ => some .asyncGenerator
    | some _,none => some .asyncMethod
    | none,none => none
  let t ← take [.word "#",.word "method",.lp,.rp,.lc,.rc,.semi] (star.getD t)
  let t ← if kw.isSome then take [.word "static"] t else some t
  let t ← take [.word "getPrivateMethod",.lp,.rp,.lc,.word "return"] t
  sameLine t
  let t ← take [.word "this",.dot,.word "#",.word "method",.semi,.rc] t
  let t ← ClassPrivateMembers.Read.finish expression t
  let t ← if kw.isSome then some t else
    take [.word "let",.word "c",.eq,.word "new",.word "C",.lp,.rp,.semi] t
  let recv := if kw.isSome then "C" else "c"
  let (want,[]) ← assertion (part recv ++ [.word "getPrivateMethod",.lp,.rp,.dot,.word "name"]) t
    | none
  return ⟨expression,.title kw.isSome kind want⟩

def helper (t : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "hasProp",.lp,.word "obj",.comma,.word "name",.comma,
    .word "expected",.comma,.word "msg",.rp,.lc] t
  let t ← take [.word "var",.word "hasOwnProperty",.eq,.word "Object",.dot,.word "prototype",
    .dot,.word "hasOwnProperty",.dot,.word "call",.lp,.word "obj",.comma,.word "name",.rp,.semi] t
  let check := fun (x : String) (s : Tokens) => do
    take [.word x,.comma,.word "expected",.comma,.word "msg",.rp,.semi] (← same s)
  let t ← check "hasOwnProperty" t
  let t ← take [.word "var",.word "hasProperty",.eq,.word "Reflect",.dot,.word "has",
    .lp,.word "obj",.comma,.word "name",.rp,.semi] t
  take [.rc] (← check "hasProperty" t)

def has (target : List Lexeme) (t : Tokens) : Option (Bool × Tokens) := do
  let t ← take ([.word "hasProp",.lp] ++ target ++ [.comma]) t
  let (.flag want,t) ← literal (← take [.comma] (← ClassPrivateMembers.Read.fixed t)) | none
  let (_,t) ← stringKey (← take [.comma] t)
  return (want,← take [.rp,.semi] t)

def getter (fn label : String) (t : Tokens) : Option Tokens := do
  let t ← take [.word "get",.word fn,.lp,.rp,.lc,.word "return"] t
  sameLine t
  take [.word "this",.dot,.word "#",.word label,.semi,.rc] t

def elements (t : Tokens) : Option (Kind × Datum × Tokens) := do
  let first := take ([.word "a",.eq] ++ self ++ [.lp,.rp,.semi]) t
  let t := first.getD t
  let star := take [.star] t
  guard (!(first.isSome && star.isSome))
  let (d,t) ← returned (← take [.word "#",.word "m",.lp,.rp,.lc] (star.getD t))
  let t ← if first.isSome then do
    let t ← getter "bGetter" "b" t
    take ([.word "#",.word "b",.eq] ++ self ++ [.lp,.rp,.semi]) t
    else some t
  let kind := if first.isSome then Kind.fields else if star.isSome then .generator else .ordinary
  return (kind,d,← getter "ref" "m" t)
end Read
end JsProof.Test262.ClassPrivateShared
