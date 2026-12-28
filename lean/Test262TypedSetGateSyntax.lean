import ObjectTypedTransferOrder
import Test262TypedPrimitive
import Test262TypedCtorBufferSyntax

/-!
A closed Script with a pinned mutable target constructor helper.
Calls either retain the initial target or replace both local declarations.
Getter names and conversion hooks retain their original lexical scope.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open TypedArrayIndex (Sample Prepared)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedCtorBuffer.Read (thrower)
open TypedArrays.Transfer (Context End Ops Runs Status Info Phase)
open TypedArrays.Species (number)
open Assign (lengthKey indexKey)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

inductive Setup where
  | bare | symbol | offset | lengthGetter | lengthSymbol | nested
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Origin where
  | sample | other (cells : Column)
  | record (id : ObjectId)
  | array (cells : Column)
  | nullish (null : Bool)
  deriving Repr, Lean.ToExpr

inductive Claim where
  | typeError | rangeError | test
  deriving Repr, Lean.ToExpr

structure Call where
  initial : Column
  source : Origin
  offset : V
  expect : Claim
  deriving Repr, Lean.ToExpr

structure Program where
  family : Family
  setup : Setup
  calls : List Call
  deriving Repr, Lean.ToExpr

namespace Id
def root := 0
def valueOf := 1
def thrower := 2
def obj := 3
def first := 4
def second := 5
def nested1 := 6
def nested2 := 7
def array := 8
def errorProto := 9
def typedSrc := targetId+2
def symbol := Symbols.Constant.toPrimitive.id+128
end Id

namespace Read

def symbol : Parts := [.word "Symbol",.lp,.str (ascii "1"),.rp]

def objects (nested : Bool) (name method : String) : Parts :=
  let outer := if nested then [.word "length",.colon,.lc] else ([] : Parts)
  let close := if nested then [.rc] else ([] : Parts)
  binding name ++ [.lc] ++ outer ++ [.word method,.colon] ++ simple ++ thrower ++
    [.rc] ++ close ++ [.rc,.semi]

def pair (nested : Bool) := objects nested "obj1" "valueOf" ++ objects nested "obj2" "toString"

def getter : Parts :=
  binding "obj" ++ [.lc,.rc,.semi,.word "Object",.dot,.word "defineProperty",.lp,.word "obj",
    .comma,.str (ascii "length"),.comma,.lc,.word "get",.colon] ++ simple ++ thrower ++
    [.rc,.rc,.rp,.semi]

def setup : Reader Setup := fun t => do
  if let some t := take (binding "s" ++ symbol ++ [.semi]) t then return (.symbol,t)
  if let some t := take (pair false) t then return (.offset,t)
  if let some t := take (pair true) t then return (.nested,t)
  if let some t := take getter t then return (.lengthGetter,t)
  if let some t := take (binding "obj" ++ [.lc,.word "length",.colon] ++ symbol ++ [.rc,.semi]) t then
    return (.lengthSymbol,t)
  return (.bare,t)

def classify : Reader Claim := fun t => do
  if let some t := take (raises "TypeError") t then return (.typeError,t)
  if let some t := take (raises "RangeError") t then return (.rangeError,t)
  return (.test,← take (raises "Test262Error") t)

def literal : Nat → Reader Column
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rb] t then return ([],t)
    let (x,t) ← datum t
    if let some t := take [.rb] t then return ([x],t)
    let (xs,t) ← literal n (← take [.comma] t)
    return (x::xs,t)

def origin (cfg : Setup) (src : Option Column) : Reader Origin := fun t => do
  if let some t := take [.lb] t then
    let (xs,t) ← literal 11 t
    return (.array xs,t)
  let (name,t) ← word t
  match name with
  | "sample" => return (.sample,t)
  | "src" => return (.other (← src),t)
  | "null" => return (.nullish true,t)
  | "undefined" => return (.nullish false,t)
  | "obj" =>
    guard (cfg = .lengthSymbol ∨ cfg = .lengthGetter)
    return (.record Id.obj,t)
  | "obj1" | "obj2" =>
    guard (cfg = .nested)
    return (.record (if name = "obj1" then Id.first else Id.second),t)
  | _ => none

def offset (cfg : Setup) : Reader V := fun t => do
  let some t := take [.comma] t | return (.undef,t)
  if let some t := take [.word "s"] t then
    guard (cfg = .symbol)
    return (.symbol Id.symbol,t)
  if cfg = .offset then
    if let some t := take [.word "obj1"] t then return (.object Id.first,t)
    if let some t := take [.word "obj2"] t then return (.object Id.second,t)
  let (.number n,t) ← datum t | none
  return (.primitive (.number n),t)

def create (family : Family) (name : String) : Reader Column := fun t => do
  let (xs,t) ← TypedCallback.Read.create family (← take [.word name,.eq] t)
  guard (xs.length ≤ 10)
  return (xs,← take [.semi] t)

def call (f : Family) (cfg : Setup) (common : Option Column) : Reader Call := fun t => do
  let ((xs,src),t) ← match common with
    | some xs => some ((xs,none),t)
    | none => (create f "sample" t).bind fun (xs,t) =>
      (create f "src" t).map fun (ys,t) => ((xs,some ys),t)
  let (claim,t) ← classify t
  let (input,t) ← origin cfg src (← take [.word "sample",.dot,.word "set",.lp] t)
  guard (src.isNone || match input with | .other _ => true | _ => false)
  let (index,t) ← offset cfg t
  return (⟨xs,input,index,claim⟩,← finish (← take [.rp,.semi,.rc] t))

def endOf : Parts := [.rc,.comma,.word "null",.comma,.word "null",.comma,.lb,
  .str (ascii "immutable"),.rb,.rp,.semi]

def calls (f : Family) (cfg : Setup) (xs : Option Column) : Nat → Tokens → Option (List Call)
  | 0,_ => none
  | n+1,t => do
    if let some [] := take endOf t then return []
    let (c,t) ← call f cfg xs t
    return c::(← calls f cfg xs n t)

end Read

def parse (t : Tokens) : Option Program := do
  let (cfg,t) ← Read.setup t
  let (f,t) ← TypedCallback.Read.family t
  let t ← take [.word "var"] t
  if let some t := take [.word "sample",.comma,.word "src",.semi] t then
    return ⟨f,cfg,← Read.calls f cfg none 7 t⟩
  let (xs,t) ← Read.create f "sample" t
  return ⟨f,cfg,← Read.calls f cfg (some xs) 7 t⟩
end JsProof.Test262.TypedSetGate
