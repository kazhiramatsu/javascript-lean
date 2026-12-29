import Test262TypedCtorBufferRead
import ObjectArrayDenseTable

/-!
Read one ordinary, dense array of argument rows and its forEach
body. The assertion operands are parsed independently of the input.
Object references refer to the two unique pure method declarations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorIndex
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (Layout target targetId bufferId)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding raises simple same finish array nat)
open TypedCtorProto.Read (ending)

open TypedArrays.Region (Fault Constructed)
open DataViews (Error)
open TypedCtorNew (Size)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

structure Backing where
  shared : Bool
  bytes : Nat
  deriving Repr, Lean.ToExpr

inductive Path where
  | count | explicit (b : Backing) | offset (b : Backing)
  deriving Repr, Lean.ToExpr

inductive Operand where
  | literal (d : Datum)
  | object (text : Bool)
  deriving Repr, Lean.ToExpr

structure Hooks where
  value : Nat
  text : Nat
  deriving Repr, Lean.ToExpr

structure Row where
  input : Operand
  expected : Nat
  label : Text
  deriving Repr, Lean.ToExpr

structure Fork where
  width : Nat
  expected : Nat
  error : TypedCtorBuffer.Name
  deriving Repr, Lean.ToExpr

structure Program where
  family : Family
  hooks : Hooks
  path : Path
  rows : List Row
  branch : Option Fork
  deriving Repr, Lean.ToExpr

namespace Read

def object (x f : String) : Reader Nat := fun t => do
  let t ← take (binding x ++ [.lc,.word f,.colon] ++ simple ++ [.word "return"]) t
  let (n,t) ← nat t
  return (n,← take [.semi,.rc,.rc,.semi] t)

def setup : Reader (Option Backing × Hooks) := fun t => do
  let some t := take (binding "buffer" ++ [.word "new"]) t | return ((none,⟨0,0⟩),t)
  let (ctor,t) ← word t
  guard (ctor = "ArrayBuffer" ∨ ctor = "SharedArrayBuffer")
  let (size,t) ← nat (← take [.lp] t)
  let (v,t) ← object "obj1" "valueOf" (← take [.rp,.semi] t)
  let (s,t) ← object "obj2" "toString" t
  return ((some ⟨ctor == "SharedArrayBuffer",size⟩,⟨v,s⟩),t)

def operand (hasObjects : Bool) : Reader Operand := fun t => do
  if hasObjects then
    if let some t := take [.word "obj1"] t then return (.object false,t)
    if let some t := take [.word "obj2"] t then return (.object true,t)
  let (v,t) ← datum t
  if let .text s := v then
    guard (s.length ≤ 15 && s.all (fun c => 48 ≤ c && c ≤ 57))
  return (.literal v,t)

def row (hasObjects : Bool) : Reader Row := fun t => do
  let (x,t) ← operand hasObjects (← take [.lb] t)
  let (n,t) ← nat (← take [.comma] t)
  let (s,t) ← text (← take [.comma] t)
  return (⟨x,n,s⟩,← take [.rb] t)

def rows (hasObjects : Bool) : Nat → Reader (List Row)
  | 0,_ => none
  | k+1,t => do
    let (r,t) ← row hasObjects t
    if let some t := take [.rb,.semi] t then return ([r],t)
    let (rs,t) ← rows hasObjects k (← take [.comma] t)
    return (r::rs,t)

def typed : Parts := binding "typedArray" ++ [.word "new",.word "TA",.lp]
def access (x : String) (n : Nat) : Parts :=
  binding x ++ [.word "item",.lb,.decimal n,.rb,.semi]

def creation (backing : Option Backing) : Reader Path := fun t => do
  let (name,t) ← word (← take [.word "var"] t)
  guard (name = "offset" ∨ name = "len")
  let t ← take ([.eq,.word "item",.lb,.decimal 0,.rb,.semi] ++ access "expected" 1 ++
    access "name" 2 ++ typed) t
  match backing with
  | none =>
    guard (name = "len")
    return (.count,← take [.word "len",.rp,.semi] t)
  | some b =>
    let t ← take [.word "buffer",.comma] t
    if name = "offset" then return (.offset b,← take [.word "offset",.rp,.semi] t)
    return (.explicit b,← take [.decimal 0,.comma,.word "len",.rp,.semi] t)

def close (labelled : Bool) (t : Tokens) : Option Tokens := do
  if !labelled then return ← finish t
  let (_,t) ← text (← take [.comma,.word "name",.plus] t)
  take [.rp,.semi] t

def assertion (field : String) (t : Tokens) :=
  take (same ++ [.word "typedArray",.dot,.word field,.comma]) t

def shape (labelled : Bool) (t : Tokens) : Option Tokens := do
  let t ← close labelled (← take [.word "TA"] (← assertion "constructor" t))
  close labelled (← take (same ++ [.word "Object",.dot,.word "getPrototypeOf",.lp,
    .word "typedArray",.rp,.comma,.word "TA",.dot,.word "prototype"]) t)

def fork : Reader Fork := fun t => do
  let t ← take [.word "if",.lp,.word "TA",.dot,.word "BYTES_PER_ELEMENT"] t
  let ⟨.equal true false,_,_⟩::t := t | none
  let (n,t) ← nat t
  let t ← take ([.rp,.lc] ++ typed ++ [.word "buffer",.comma,.word "true",.rp,.semi]) t
  let (expected,t) ← nat (← assertion "byteOffset" t)
  let t ← shape false (← finish t)
  let ((error,false),t) ← TypedCtorBuffer.Read.begin (← take [.rc,.word "else",.lc] t) | none
  let t ← take [.word "new",.word "TA",.lp,.word "buffer",.comma,.word "true"] t
  return (⟨n,expected,error⟩,← take [.rc] (← TypedCtorBuffer.Read.stop false t))

def loop (b : Option Backing) : Reader (Path × Option Fork) := fun t => do
  let t ← take [.word "items",.dot,.word "forEach",.lp,.word "function",.lp,.word "item",.rp,.lc] t
  let (path,t) ← creation b t
  let field := match path with | .offset _ => "byteOffset" | _ => "length"
  let t ← close true (← take [.word "expected"] (← assertion field t))
  let t ← take [.rc,.rp,.semi] (← shape true t)
  if let .offset _ := path then
    let (arm,t) ← fork t
    return ((path,some arm),t)
  return ((path,none),t)

end Read

def parse (t : Tokens) : Option Program := do
  let ((b,hooks),t) ← Read.setup t
  let (rows,t) ← Read.rows b.isSome 32 (← take (binding "items" ++ [.lb]) t)
  let (family,t) ← TypedCtorProto.Read.family t
  let ((path,branch),t) ← Read.loop b t
  let [] ← take ending t | none
  return ⟨family,hooks,path,rows,branch⟩
end JsProof.Test262.TypedCtorIndex
