import ObjectDeleteOperator
import Test262AssignmentVariableSteps
import Test262CompoundWriteSetup
import Test262ConstantNumbers

/-!
A single delete operation plus setup and all observations. Separate
syntactic placement from deletion of a binding or a property.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.DeleteOrdinary
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Compound.Property (Expression)
open Objects.Compound.Env (Record)
open CompoundAccess (constant require_eq)
open AssignmentVariable (global scope ctx)

abbrev Tokens := Compound.Tokens
abbrev lexAll := CompoundEnv.lexAll

inductive Setup where
  | plain
  | empty
  | globalObject
  | array (items : List V) (extra : V)
  | named (v : V)
  | func
  | withObject (v : V)
  | descriptor (getter : Bool) (v : V) (configurable : Bool)
  deriving Repr, Lean.ToExpr

inductive Ref where
  | name (x : String)
  | member (base : String) (index : V)
  deriving Repr, Lean.ToExpr

inductive Query where
  | read (ref : Ref)
  | own
  | kind (name : String)
  | array
  deriving Repr, Lean.ToExpr

inductive Placement where
  | direct (expected : V)
  | store
  | eval
  | within
  | throws (reference : Bool)
  deriving Repr, Lean.ToExpr

structure Program where
  setup : Setup
  ref : Ref
  placement : Placement
  checks : List (Query × V)
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take word)
open ObjectBox.Read (literal assertionEnd literals)
open ProxyOrigin.Read (sameLine stringKey)

def boolean : Tokens → Option (Bool × Tokens)
  | ⟨.word "true",_⟩::t => some (true,t)
  | ⟨.word "false",_⟩::t => some (false,t)
  | _ => none

def descriptor (t : Tokens) : Option (Setup × Tokens) := do
  let (isGetter,v,t) ← if let some t := take [.word "var",.word "getter",.eq,.word "function",
      .lp,.rp,.lc,.word "return"] t then do
    sameLine t
    let (v,t) ← literal t
    let t ← take [.semi,.rc,.semi,.word "var",.word "desc",.eq,.lc,
      .word "get",.colon,.word "getter"] t
    pure (true,v,t)
  else do
    let (v,t) ← literal (← take [.word "var",.word "desc",.eq,.lc,.word "value",.colon] t)
    pure (false,v,t)
  let (config,t) ← boolean (← take [.comma,.word "configurable",.colon] t)
  let t := (take [.comma] t).getD t
  let t ← take [.rc,.semi,.word "Object",.dot,.word "defineProperty",.lp,.word "o",.comma,
    .str (GeneratorMeta.ascii "foo"),.comma,.word "desc",.rp,.semi] t
  return (.descriptor isGetter v config,t)

def setup (t : Tokens) : Option (Setup × Tokens) := do
  if let some t := take [.word "var",.word "o",.eq,.lc,.rc,.semi] t then
    return (descriptor t).getD (.empty,t)
  if let some t := take [.word "var",.word "global",.eq,.word "this",.semi] t then
    return (.globalObject,t)
  if let some t := take [.word "var",.word "a",.eq,.lb] t then
    let (items,t) ← literals .rb 12 t
    let (extra,t) ← literal (← take [.semi,.word "a",.dot,.word "x",.eq] t)
    return (.array items extra,← take [.semi] t)
  if let some t := take [.word "var",.word "x",.eq] t then
    let (v,t) ← literal t
    return (.named v,← take [.semi] t)
  if let some t := take [.word "var",.word "foo",.eq,.word "function",.lp,.rp,.lc,.rc,.semi] t then
    return (.func,t)
  if let some t := take [.word "var",.word "o",.eq,.word "new",.word "Object",.lp,.rp,
      .semi,.word "o",.dot,.word "x",.eq] t then
    let (v,t) ← literal t
    return (.withObject v,← take [.semi] t)
  return (.plain,t)
end Read
end JsProof.Test262.DeleteOrdinary
