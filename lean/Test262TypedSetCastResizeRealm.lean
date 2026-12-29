import Test262TypedSetCastResizeRead
import Test262TypedPrimitive
import Test262CompoundNumbers
import ObjectUpdate
import Test262TypedArrayWriteSet
import ObjectTypedTransferLaws

/-!
A numeric coercion can change the authoritative byte block. Carry
the post-resize block across the ordinary ToPrimitive boundary. Only
successful, exact ToIndex and resize operations are supported.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetCastResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Witness View Capacity)
open Resizable (Block)
open KeyedTable.Read (take text word Reader)
open IteratorResize.Read (nat)
open IteratorResizeCallback.Read (compare items)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open TypedArrays.Transfer (Context Ops End Runs)
open Objects.Update (Direction Operation)
open Compound.ArithmeticNumber (sum)
open DataViews (Bytes zeros)
open TypedArrayIndex (Snapshot)

structure State where
  block : Block
  grow : V := num 0
  shrink : V := num 0
  log : List Op := []
  getter : Nat := 0

abbrev Local := Heap State

def Op.id : Op → Nat
  | .grow => 1
  | .shrink => 2

def Op.adjust : Op → Direction
  | .grow => .inc
  | .shrink => .dec

def Op.prefixUpdate : Op → Operation
  | .grow => ⟨.dec,.before⟩
  | .shrink => ⟨.inc,.before⟩

def Op.current (s : State) : Op → V
  | .grow => s.grow
  | .shrink => s.shrink

def Op.commit (s : State) (v : V) : Op → State
  | .grow => {s with grow:=v}
  | .shrink => {s with shrink:=v}

def change (op : Op) (s : State) : Option (V × State) := do
  let logged := {s with log:=op::s.log}
  let x ← sum (.ofNat s.block.size) op.adjust.one
  let .ok n := DataViews.toIndex x | none
  let (true,b) := Resizable.resize 7 s.block n true | none
  let prior := op.current logged
  let value ← Objects.Update.adjust sum op.prefixUpdate.dir prior
  return (op.prefixUpdate.returned prior value,op.commit {logged with block:=b} value)

def Op.body (h : Local) (op : Op) : Outcome State V :=
  match change op h.extra with
  | some (v,s) => (.normal v,{h with extra:=s})
  | none => (.typeError,h)

def Program.calls (p : Program) : Calls State := fun fn self args h =>
  match fn,self,args with
  | 3,.object 1,[] => Op.grow.body h
  | 4,.object 2,[] => Op.shrink.body h
  | 5,.object 0,[] => (.normal (num p.count),{h with extra:={h.extra with getter:=h.extra.getter+1}})
  | _,_,_ => (.typeError,h)

def Program.coercion (p : Program) : Conversion.Operations State where
  get h i k := get p.calls h i k (.object i) h.nodes.length
  callable _ v := decide (v = .object 3 ∨ v = .object 4)
  call h v self args := do
    let .object i := v | none
    return p.calls i self args h

def index (o : Object) : Nat → List Op → Object
  | _,[] => o
  | i,x::xs => index (o.put (indexKey i) (.fresh (.object x.id))) (i+1) xs

def Program.source (p : Program) :=
  index (({} : Object).put lengthKey (.accessor (some 5) none true true)) 0 p.cells

def method (id : Nat) := ({} : Object).put Conversion.valueOfKey (.fresh (.object id))

def Program.heap (p : Program) : Local :=
  ⟨[p.source,method 3,method 4,{},{},{},{},{}],{block:=⟨p.size,p.maximum,zeros⟩}⟩

def active (h : Local) : TypedArrayWrite.State State :=
  ⟨.live h.extra.block.size,h.extra.block.data,h⟩

def Program.primitive (p : Program) : TypedArrayWrite.Primitive State := fun id s => do
  let (answer,h) ← TypedPrimitive.raw p.coercion Symbols.Constant.toPrimitive.id s.heap (.object id)
  return (answer,active h)

def layout : TypedArrayWrite.Layout := ⟨6,⟨.int8,7,0,none⟩,true⟩
def context : Context := ⟨.object 6,.object 0,.undef⟩

def Program.put (p : Program) (h : Local) (id i : Nat) (v : V) :
    Option (Outcome State Unit) := do
  guard (id = layout.id)
  let (.normal true,s) ← TypedArrayWrite.setIndexed p.primitive p.calls layout
    (active h) (indexKey i) v (.object id) | none
  guard (s.capacity = .live s.heap.extra.block.size)
  let last := {s.heap.extra.block with data:=s.bytes}
  return (.normal (),{s.heap with extra:={s.heap.extra with block:=last}})

def slots : TypedArrays.Slots := fun i => if i = layout.id then some layout.view else none

def Program.machine (p : Program) : Ops State where
  has := TypedArrays.Transfer.branded slots
  info h := TypedArrays.Transfer.inspect slots (fun i =>
    if i = 7 then .live h.extra.block.size else .detached)
  calls := p.calls
  toNumber h v := do
    let .primitive d := v | none
    let .normal (.number n) ← TypedArrayWrite.scalar false d | none
    return (.normal n,h)
  box h v := do
    let .object i := v | none
    return (.normal i,h)
  put := p.put
  copy _ _ _ _ _ := none
end JsProof.Test262.TypedSetCastResize
