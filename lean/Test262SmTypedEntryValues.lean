import Test262SmTypedEntryPrimitive
import Test262TypedArrayWriteState
import ObjectTypedInputSim

/-!
Array input and pre-created ArrayIterator input. In the second route the iterator's inherited symbol method returns the iterator itself. A valid trace requires both next steps, a one-element allocation and then the failed conversion. A failed model operation marks the trace invalid.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedEntry
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrayStates (Layout callbackId)
open TypedArrays (Element)
open SmTypedLoop (Visits)
open Objects.Iteration
open TryCatch (World)

open SmTypedShell (Ctor Group roster)
open TypedArrays.ObjectInput (Constructs evaluate)
open TypedArrays.Static (End)


open GeneratorMeta (fn hidden)
inductive Event where
  | values (iterator : Nat)
  | identity (iterator : Nat)
  | step (iterator : Nat) (done : Bool)
  | allocate (target buffer n : Nat)
  | convert (target index : Nat) (x : V)

structure State where
  history : List Event := []
  iterator : Option Nat := none
  cursor : Indexed.Cursor := ⟨none,.value,0⟩
  view : Option (Nat × Nat) := none
  bad : Bool := false
abbrev Memory := Heap State
def failClosed (h : Memory) : Outcome State V := (.typeError,{h with extra:={h.extra with bad:=true}})

def arrayProto : Object := {prototype:=some 0,properties:=[
  (.symbol symbol,.data (.object 16) true false true),hidden "values" (.object 16) true]}
def arrayIteratorProto : Object :=
  {prototype:=some 20,properties:=[hidden "next" (.object 19) true]}
def iteratorProto : Object :=
  {prototype:=some 0,properties:=[(.symbol symbol,.data (.object 18) true false true)]}
def iterator : Object := {prototype:=some 17}
def literal (z : Int) : Object :=
  Arrays.build (some 15) 1 [some (.primitive (.big z))]

-- The wrapper delegates to the corresponding native constructor first.
def world (c : Ctor) (z : Int) : Memory :=
  ⟨(SmTypedShell.realm c.base).nodes ++ [arrayProto,fn 1 "values" 0,arrayIteratorProto,
    fn 1 "[Symbol.iterator]" 0,fn 1 "next" 0,iteratorProto,literal z],{}⟩
def cursorLayout : Indexed.Layout := ⟨0,15⟩
def beginValues (h : Memory) : Memory :=
  let (i,t) := h.allocate iterator
  {t with extra:={h.extra with history:=.values i::h.extra.history,iterator:=some i,cursor:=⟨some 21,.value,0⟩}}

def advance (h : Memory) (i : Nat) : Outcome State V :=
  match Indexed.next (Indexed.plain cursorLayout) ⟨h,h.extra.cursor⟩ with
  | none => failClosed h
  | some (id,w) =>
    let st := {h.extra with cursor:=w.cursor,history:=.step i w.cursor.source.isNone :: h.extra.history}
    (.normal (.object id),{w.heap with extra:=st})

def call : Calls State := fun id receiver args h =>
  match id,receiver,args with
  | 16,.object 21,[] => (.normal (.object h.nodes.length),beginValues h)
  | 18,.object i,[] =>
    if h.extra.iterator = some i then
      (.normal (.object i),{h with extra:={h.extra with history:=.identity i::h.extra.history}})
    else failClosed h
  | 19,.object i,[] =>
    if h.extra.iterator = some i then advance h i else failClosed h
  | _,_,_ => failClosed h

def attach (s : State) (w : TypedArrays.Witness) : Option State := do
  let none := s.view | none
  let some n := w.view.fixed | none
  pure {s with view:=some (w.id,n),history:=.allocate w.id w.view.buffer n::s.history}

def put (h : Memory) (i k : Nat) (x : V) : Option (Outcome State Unit) := do
  let (j,n) ← h.extra.view
  guard (i = j ∧ k < n)
  let .primitive d := x | none
  let .typeError ← TypedArrayWrite.scalar false d | none
  pure (.typeError,{h with extra:={h.extra with history:=.convert i k x::h.extra.history}})

def numbers : TypedArrays.ObjectInput.Ops State where
  hooks := ⟨call,fun _ i => decide (i = 16 ∨ i = 18 ∨ i = 19)⟩
  length _ _ := none
  put := put
  attach := attach

def supplied (c : Ctor) (z : Int) (explicit : Bool) :=
  if explicit then beginValues (world c z) else world c z
def request (explicit : Bool) : TypedArrays.ObjectInput.Request :=
  ⟨10,if explicit then 22 else 21,symbol⟩
-- Address 8 is private and unreachable by the input or native code.
-- The shared class uses that slot to hold its fresh rest array.
def arguments (explicit : Bool) : Object :=
  Arrays.build (some 15) 1 [some (.object (request explicit).arg)]
def begin (c : Ctor) (z : Int) (explicit : Bool) :=
  (supplied c z explicit).setNode 8 (if c.shared then arguments explicit else Arrays.build (some 14) 0 [])
def run (c : Ctor) (z : Int) (explicit : Bool) :=
  evaluate numbers c.element (request explicit) 12 (begin c z explicit)

def events (z : Int) (explicit : Bool) : List Event :=
  let it := if explicit then 22 else 23
  let target := if explicit then 23 else 22
  let base : List Event := [.convert target 0 (.primitive (.big z)), .allocate target 26 1,
    .step it true,.step it false]
  let finish : List Event := if explicit then [.identity it,.values it] else [.values it]
  base ++ finish

theorem routed (c : Ctor) (z : Int) :
    Arrays.literal (some 15) [some (.primitive (.big z))] = some (literal z) ∧
    Get call (world c z) 21 (key "values") (.object 21) 2 (.normal (.object 16),world c z) ∧
    call 16 (.object 21) [] (world c z) = (.normal (.object 22),supplied c z true) := by
  exact ⟨rfl,get_iff.mpr rfl,rfl⟩

end JsProof.Test262.SmTypedEntry
