import Test262IteratorMembersRead
import ObjectIteratorIndexedDrain

/-!
ECMA-262 (2025) §23.1.3.41. Each named access is followed by an
own-property helper check on exactly the same name. The alternative
Script uses a three-element array literal and a for-of binding before
checking absence of an own key. The loop body may use ASI before }.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorScope
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (Probe Helpers World ascii)
open KeyedTable.Read (Reader take text word datum)
open IteratorPlan (staticRead static_get)
open IteratorProps.Read (flags boolean)
open IteratorFrom.Read (close)
open IteratorStream.Read (checkStart)
open Assign (lengthKey)
open Iteration
open IteratorMembers (start scope listId scopeKey protoId)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorMembers.lexAll

structure Expected where
  value : Datum
  writable : Bool
  enumerable : Option Bool
  configurable : Bool
  deriving Repr, Lean.ToExpr

structure Check where
  name : Text
  expected : Expected
  deriving Repr, Lean.ToExpr

inductive Program where
  | listed (checkParent : Bool) (checks : List Check)
  | loop (a b c : Text) (expected : Expected) (absent : Text)
  deriving Repr, Lean.ToExpr

namespace Read

def beginScope (t : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word "unscopables",.eq] t
  let t ← IteratorMembers.Read.arrayProto t
  take [.lb,.word "Symbol",.dot,.word "unscopables",.rb,.semi] t

def parent (t : Tokens) : Option Tokens := do
  let t ← take [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "unscopables",.rp,
    .comma,.word "null"] (← checkStart t)
  close t

def verify := take [.word "verifyProperty",.lp,.word "unscopables",.comma]

def named : Reader Check := fun t => do
  let (name,t) ← word (← take [.word "unscopables",.dot] (← checkStart t))
  let (v,t) ← datum (← take [.comma] t)
  let t ← take [.str (ascii name),.comma,.lc,.word "writable",.colon] (← verify (← close t))
  let (w,t) ← boolean t
  let (e,t) ← boolean (← take [.comma,.word "enumerable",.colon] t)
  let (c,t) ← boolean (← take [.comma,.word "configurable",.colon] t)
  let t ← take [.rc,.rp,.semi] ((take [.comma] t).getD t)
  return (⟨ascii name,⟨v,w,some e,c⟩⟩,t)

def rest : Nat → Tokens → Option (List Check)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← named t
    return x::(← rest n t)

def listed (t : Tokens) : Option Program := do
  let proto := parent t
  let (x,t) ← named (proto.getD t)
  return .listed proto.isSome (x::(← rest 15 t))

def loop (t : Tokens) : Option Program := do
  let t ← take [.word "for",.lp,.word "const",.word "unscopable",.word "of",.lb] t
  let (a,t) ← text t
  let (b,t) ← text (← take [.comma] t)
  let (c,t) ← text (← take [.comma] t)
  let t ← verify (← take [.rb,.rp,.lc] t)
  let (v,t) ← datum (← take [.word "unscopable",.comma,.lc,.word "value",.colon] t)
  let (w,t) ← boolean (← take [.comma,.word "writable",.colon] t)
  let (conf,t) ← boolean (← take [.comma,.word "configurable",.colon] t)
  let t ← take [.rc,.rp] ((take [.comma] t).getD t)
  let t ← take [.rc,.semi,.word "assert",.lp,.bang,.word "Object",.dot,.word "prototype",
    .dot,.word "hasOwnProperty",.dot,.word "call",.lp,.word "unscopables",.comma]
    ((take [.semi] t).getD t)
  let (k,t) ← text t
  let [] ← close (← take [.rp] t) | none
  return .loop a b c ⟨v,w,none,conf⟩ k

end Read

def parse (ts : Tokens) : Option Program := do
  let t ← Read.beginScope ts
  Read.listed t <|> Read.loop t
end JsProof.Test262.IteratorScope
