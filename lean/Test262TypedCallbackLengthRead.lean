import Test262TypedCallbackLengthDescriptor

/-!
The shared accessor changes before the helper call. Require the
explicit passthrough factory filter. Otherwise the helper may itself
observe the replaced prototype while copying an intermediate buffer.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallbackLength
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method ret close binding increment)
open TypedArrayFamily (address shared parentNode holderNode)
open Assign (lengthKey)

abbrev Tokens := Lex.Tokens
abbrev Parts := TypedCallback.Parts
def lexAll := TypedCallback.lexAll

structure Program where
  setup : Shadow
  configurable : Bool
  reads : Nat
  task : TypedCallback.Program
  deriving Repr, Lean.ToExpr

namespace Read

def start (object : Parts) : Parts :=
  [.word "Object",.dot,.word "defineProperty",.lp] ++ object ++
    [.comma,.str (ascii "length"),.comma]
def proto (id : String) : Parts := [.word id,.dot,.word "prototype"]
def view : Parts := [.word "sample"]

def namedDescriptor (object : Parts) : Parts :=
  start object ++ [.word "desc",.rp,.semi]

def counter : Parts :=
  binding "getCalls" ++ [.decimal 0,.semi] ++ binding "desc" ++
  [.lc,.word "get",.colon,.word "function",.word "getLen",.lp,.rp,.lc]

def prologue (t : Tokens) : Option Tokens := do
  let t ← increment "getCalls" (← take counter t)
  take ([.word "return",.decimal 0,.semi,.rc,.rc,.semi] ++
    namedDescriptor (proto "TypedArray")) t

def fixedFactory : Parts :=
  [.rc,.comma,.word "null",.comma,.lb,.str (ascii "passthrough"),.rb,.rp,.semi]

def counted (t : Tokens) : Option Program := do
  let (fam,t) ← family (← prologue t)
  let (cells,t) ← named fam "sample" t
  let t ← take (binding "calls" ++ [.decimal 0,.semi] ++ namedDescriptor (proto "TA") ++
    namedDescriptor view ++ view) t
  let (op,t) ← method t
  let t ← increment "calls" (← take simple t)
  let (answer,t) ← ret false t
  let (arg,t) ← close false t
  let (reads,t) ← TypedCallback.Read.nat (← take (same ++ [.word "getCalls",.comma]) t)
  let (test,t) ← TypedCallback.Read.result "calls" .count (← finish t)
  let [] ← take fixedFactory t | none
  let call : Call := ⟨op,arg,none,.count,answer,.normal,[test]⟩
  return ⟨.counted,false,reads,⟨fam,cells,[call]⟩⟩

def poison (object : Parts) (configurable : Bool) : Parts :=
  start object ++ [.lc,.word "get",.colon] ++ simple ++
    [.word "throw",.word "new",.word "Test262Error",.lp,.rp,.semi,.rc] ++
    (if configurable then [.comma,.word "configurable",.colon,.word "true"] else []) ++
    [.rc,.rp,.semi]

def poisoned (t : Tokens) : Option Program := do
  let (fam,t) ← family (← take (poison (proto "TypedArray") false) t)
  let (cells,t) ← named fam "sample" (← take (poison (proto "TA") false) t)
  let (op,t) ← method (← take (poison view true ++ same ++ view) t)
  let (answer,t) ← ret false (← take simple t)
  let (test,t) ← TypedCallback.Read.expect .result (← take [.rp] t)
  let [] ← take fixedFactory t | none
  let call : Call := ⟨op,none,none,.empty,answer,.normal,[test]⟩
  return ⟨.poisoned,true,0,⟨fam,cells,[call]⟩⟩

end Read

def parse (t : Tokens) := Read.counted t <|> Read.poisoned t
end JsProof.Test262.TypedCallbackLength
