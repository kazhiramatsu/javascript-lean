import ObjectAssignmentProperty
import Test262CompoundAccess
import Test262CompoundWriteSetup
import Test262IntrinsicOwnMaterialize
import ObjectArrayDefine

/-!
Read both descriptor snapshots, the array, both for-in heads and every
comparison, including the branch for value and a final getter read.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentDescriptor
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open CompoundAccess (constant require_eq)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Compound.Property (Hooks)

abbrev Tokens := Compound.Tokens
abbrev lexAll := Compound.lexAll

inductive Setup where
  | array
  | data (value : V)
  | accessor (result : V)
  deriving Repr, Lean.ToExpr

inductive Rhs where
  | function
  | literal (value : V)
  deriving Repr, Lean.ToExpr

structure Program where
  setup : Setup
  rhs : Rhs
  different : Bool
  observed : Option V
  deriving Repr, Lean.ToExpr

def reduceKey := key "reduce"

namespace Read
open ProtoRealm.Read (take)
open ProxyOrigin.Read (sameLine)
open ObjectBox.Read (literal assertionEnd)

def field := Lexeme.str (GeneratorMeta.ascii "reduce")
def empty := take [.word "function",.lp,.rp,.lc,.semi,.rc]

def setup (t : Tokens) : Option (Setup × Tokens) := do
  if let some t := take [.word "var",.word "tempObj",.eq,.lc,.rc,.semi] t then
    let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "tempObj",.comma,
      field,.comma,.lc] t
    if let some t := take [.word "value",.colon] t then
      let (v,t) ← literal t
      return (.data v,← take [.comma,.word "enumerable",.colon,.word "false",.comma,
        .word "writable",.colon,.word "true",.rc,.rp,.semi] t)
    let t ← take [.word "get",.colon,.word "function",.lp,.rp,.lc,.word "return"] t
    sameLine t
    let (v,t) ← literal t
    let t ← empty (← take [.semi,.rc,.comma,.word "enumerable",.colon,.word "false",
      .comma,.word "set",.colon] t)
    return (.accessor v,← take [.rc,.rp,.semi] t)
  return (.array,t)

def snapshot (obj : List Lexeme) :=
  take ([.eq,.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp] ++ obj ++
    [.comma,field,.rp,.semi])

def check (name : String) (t : Tokens) : Option Tokens := do
  assertionEnd (← take [.word "assert",.dot,.word name,.lp,.word "origDesc",.lb,.word "i",
    .rb,.comma,.word "newDesc",.lb,.word "i",.rb] t)

def loop (t : Tokens) : Option (Bool × Tokens) := do
  let t ← take [.word "var",.word "descArray",.eq,.lb,.word "origDesc",.comma,.word "newDesc",
    .rb,.semi,.word "for",.lp,.word "var",.word "j",.word "in",.word "descArray",.rp,.lc,
    .word "for",.lp,.word "var",.word "i",.word "in",.word "descArray",.lb,.word "j",.rb,
    .rp,.lc] t
  if let some t := take [.word "if",.lp,.word "i",.same,.str (GeneratorMeta.ascii "value"),
      .rp,.lc] t then
    let t ← check "sameValue" (← take [.rc,.word "else",.lc] (← check "notSameValue" t))
    return (true,← take [.rc,.rc,.rc] t)
  return (false,← take [.rc,.rc] (← check "sameValue" t))

def read (t : Tokens) : Option Program := do
  let (kind,t) ← setup t
  let obj := match kind with
    | .array => [Lexeme.word "Array",.dot,.word "prototype"]
    | _ => [Lexeme.word "tempObj"]
  let t ← snapshot obj (← take [.word "var",.word "origDesc"] t)
  let t ← take ([.word "var",.word "newDesc",.semi] ++ obj ++ [.dot,.word "reduce",.eq]) t
  let (rhs,t) ← if let some t := empty t then pure (Rhs.function,t)
    else do
      let (v,t) ← literal t
      pure (Rhs.literal v,t)
  let t ← snapshot obj (← take [.semi,.word "newDesc"] t)
  let (different,t) ← loop t
  if t.isEmpty then return ⟨kind,rhs,different,none⟩
  let t ← take ([.word "assert",.dot,.word "sameValue",.lp] ++ obj ++
    [.dot,.word "reduce",.comma]) t
  let (v,t) ← literal t
  let [] ← assertionEnd t | none
  return ⟨kind,rhs,different,some v⟩
end Read

abbrev parse := Read.read
end JsProof.Test262.AssignmentDescriptor
