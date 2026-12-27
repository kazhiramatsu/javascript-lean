import ObjectCompoundProperty
import Test262Compound

/-!
Only complete strict Scripts. Determine the target identity and
descriptor fields from the declaration, then check the same property
name at every subsequent read. Keep the two logical success modes
separate from an assertion of a thrown TypeError.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundWrite
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open Objects.Compound (Operator)
open Objects.Compound.Property (Hooks Expression)

abbrev Tokens := Compound.Tokens
abbrev lexAll := Compound.lexAll

inductive Setup where
  | readonly (v : V)
  | getter (v : V)
  | closed
  deriving Repr, Lean.ToExpr

inductive Expect where
  | throws (after : Option V)
  | immediate (v : V)
  | sideEffect (v : V)
  deriving Repr, Lean.ToExpr

structure Program where
  setup : Setup
  property : String
  op : Operator
  rhs : V
  expected : Expect
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine stringKey)
open ObjectBox.Read (literal assertionEnd endStatement)

def define (ts : Tokens) : Option (Setup × Tokens) := do
  if let some t := take [.word "Object",.dot,.word "preventExtensions",.lp,.word "obj",.rp,.semi] ts then
    return (.closed,t)
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "obj",.comma,
    .str (GeneratorMeta.ascii "prop"),.comma,.lc] ts
  let (setup,t) ← if let some rest := take [.word "value",.colon] t then do
    let (v,rest) ← literal rest
    pure (Setup.readonly v,← take [.comma,.word "writable",.colon,.word "false"] rest)
  else do
    let t ← take [.word "get",.colon,.word "function",.lp,.rp,.lc,.word "return"] t
    sameLine t
    let (v,t) ← literal t
    pure (Setup.getter v,← take [.semi,.rc,.comma,.word "set",.colon,.word "undefined"] t)
  let t ← take [.comma,.word "enumerable",.colon,.word "true",.comma,
    .word "configurable",.colon,.word "true",.rc,.rp,.semi] t
  return (setup,t)

def update (s : Setup) (ts : Tokens) : Option ((String × Operator × V) × Tokens) := do
  let (x,t) ← word (← take [.word "obj",.dot] ts)
  match s with
  | .closed => guard (x == "prop" || x == "len")
  | _ => guard (x == "prop")
  let (op,t) ← Compound.Read.operator t
  let (v,t) ← literal t
  return ((x,op,v),t)

def same := take [.word "assert",.dot,.word "sameValue",.lp]

def expected (ts : Tokens) : Option V := do
  let (v,t) ← literal (← take [.comma] ts)
  let [] ← assertionEnd t | none
  return v

def later (x : String) (ts : Tokens) : Option V := do
  expected (← take [.word "obj",.dot,.word x] (← same ts))
end Read

def parse (ts : Tokens) : Option Program := do
  let (s,t) ← Read.define (← ProtoRealm.Read.take [.word "var",.word "obj",.eq,.lc,.rc,.semi] ts)
  if let some t := ProtoRealm.Read.take [.word "assert",.dot,.word "throws",.lp,
      .word "TypeError",.comma,.word "function",.lp,.rp,.lc] t then
    let ((x,op,rhs),t) ← Read.update s t
    let t ← ProtoRealm.Read.take [.semi,.rc,.rp,.semi] t
    if t.isEmpty then return ⟨s,x,op,rhs,.throws none⟩
    return ⟨s,x,op,rhs,.throws (some (← Read.later x t))⟩
  if let some t := Read.same t then
    let ((x,op,rhs),t) ← Read.update s t
    return ⟨s,x,op,rhs,.immediate (← Read.expected t)⟩
  let ((x,op,rhs),t) ← Read.update s t
  return ⟨s,x,op,rhs,.sideEffect (← Read.later x (← ProtoRealm.Read.take [.semi] t))⟩
end JsProof.Test262.CompoundWrite
