import Test262IteratorZipBasicLayout
import ObjectIteratorZipDensePadding
import ObjectProxyDispatch

/-!
Input modes, actual padding arguments and independent expected-value
callbacks are separate AST nodes. Options are resolved by the same
zip configuration as arbitrary iterables. Fixed IDs are private method
tags inaccessible from the limited callback grammar.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipBasic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)

open Iteration.Zip (Mode atColumn)
open Iteration.Zip.Dense (Column Verdict)

inductive Argument where
  | missing
  | empty
  | explicit (mode : Text)
  deriving Lean.ToExpr, Repr

inductive Padding where
  | missing
  | array (items : List V)
  | fields (items : Cells)
  | fill (v : V)
  | numbers (base : Nat)
  | proxy (front : Text)
  deriving Lean.ToExpr, Repr

inductive Callback where
  | absent
  | constant (v : V)
  | indexed (n : Nat) (v : V)
  | numbers (base : Nat)
  | label (front : Text)
  deriving Lean.ToExpr, Repr

structure Trial where
  options : Argument
  padding : Padding := .missing
  callback : Callback := .absent
  deriving Lean.ToExpr, Repr

structure Program where
  keyed : Bool
  requested : Mode
  trials : List Trial
  deriving Lean.ToExpr, Repr

structure Proxy where
  self : ObjectId
  target : ObjectId
  handler : ObjectId
  label : Text

structure Generator where
  owner : ObjectId
  base : Nat
  self : Option ObjectId := none
  index : Nat := 0
  closed : Bool := false

structure State where
  cursor : Option (ObjectId × Indexed.Cursor) := none
  generator : Option Generator := none
  proxy : Option Proxy := none
  failed : Bool := false

abbrev Memory := Heap State
abbrev Answer := Outcome State V

def methodId := 22
def advanceId := 23
def leaveId := 24
def trapId := 25
def generatorProto := 26

def initial : Memory :=
  let proto : Object := {prototype := some IteratorDraft.base,properties := [
    hidden "next" (.object advanceId) true,hidden "return" (.object leaveId) true]}
  ⟨IteratorZipRows.initial.nodes ++ [routine,routine,routine,routine,proto],{}⟩

def abort {A} (h : Memory) : Outcome State A :=
  (.typeError,{h with extra := {h.extra with failed := true}})

def dense (h : Memory) (values : List V) : Option (ObjectId × Memory) := do
  let obj ← Arrays.literal (some arrayProto) (values.map some)
  return h.allocate obj

def literal (h : Memory) (keys : List Key) (values : List V) : Option (ObjectId × Memory) := do
  let obj ← Zip.fields keys values root
  return h.allocate obj

def makeProxy (h : Memory) (name : Text) : ObjectId × Memory :=
  let (target,h) := h.allocate root
  let (handler,h) := h.allocate (root.put (key "get") (.fresh (.object trapId)))
  let (id,t) := h.allocate root
  (id,{t with extra := {t.extra with proxy := some ⟨id,target,handler,name⟩}})

def makeSeries (h : Memory) (base : Nat) : ObjectId × Memory :=
  let (source,t) := h.allocate (root.put (.symbol symbol) (.fresh (.object methodId)))
  (source,{t with extra := {t.extra with generator := some ⟨source,base,none,0,false⟩}})

def padding (keyed : Bool) (n : Nat) (h : Memory) : Padding → Option (ObjectId × Memory)
  | .missing => none
  | .array xs => if keyed then none else dense h xs
  | .fields xs =>
    if keyed then literal h (xs.map Prod.fst) (xs.map Prod.snd) else none
  | .fill v =>
    if keyed then literal h (rowKeys true n) (List.replicate n v)
    else dense h (List.replicate n v)
  | .numbers base => if keyed then none else some (makeSeries h base)
  | .proxy name => if keyed then some (makeProxy h name) else none

def options (keyed : Bool) (n : Nat) (h : Memory) (trial : Trial) : Option (V × Memory) :=
  match trial.options,trial.padding with
  | .missing,.missing => some (.undef,h)
  | .empty,.missing =>
    let (id,t) := h.allocate root
    some (.object id,t)
  | .explicit mode,.missing =>
    let (id,t) := h.allocate (root.put Zip.modeKey (.fresh (.primitive (.text mode))))
    some (.object id,t)
  | .explicit mode,p => do
    let (i,t) ← padding keyed n h p
    let obj := root.put Zip.modeKey (.fresh (.primitive (.text mode)))
    let (id,t) := t.allocate (obj.put Zip.paddingKey (.fresh (.object i)))
    return (.object id,t)
  | _,_ => none
end JsProof.Test262.IteratorZipBasic
