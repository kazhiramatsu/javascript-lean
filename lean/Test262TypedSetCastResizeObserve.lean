import Test262TypedSetCastResizeRealm
import Test262TypedSpan

/-!
Successful outcomes give actual indexed fetches on the block that
survived the final conversion. All bytes are signed Int8 elements, so
little endian is simply a representative choice for width one.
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
open Compound.BinaryArithmetic (sum)
open DataViews (Bytes zeros)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)

structure Changed (op : Op) (s : State) (v : V) (t : State) : Prop where
  log : t.log = op::s.log
  resize : ∃ size n, sum (.ofNat s.block.size) op.adjust.one = some size ∧
    DataViews.toIndex size = .ok n ∧ Resizable.Resize 7 s.block n true (true,t.block)
  counter : Objects.Update.adjust sum op.prefixUpdate.dir (op.current s) = some v ∧
    op.current t = v
  others : t.getter = s.getter ∧ (∀ other : Op, other ≠ op → other.current t = other.current s)

theorem changed {op : Op} {s t : State} {v : V} (ok : change op s = some (v,t)) :
    Changed op s v t := by
  unfold change at ok
  obtain ⟨x,sumOk,ok⟩ := unpack ok
  cases index : DataViews.toIndex x with
  | error _ => rw [index] at ok;cases ok
  | ok n =>
    rw [index] at ok
    dsimp only at ok
    cases move : Resizable.resize 7 s.block n true with
    | mk yes b =>
      cases yes with
      | false => rw [move] at ok;cases ok
      | true =>
        rw [move] at ok
        obtain ⟨value,adjust,h⟩ := unpack ok
        cases h
        cases op <;>
          exact ⟨rfl,⟨x,n,sumOk,index,Resizable.resize_iff.mp move⟩,⟨adjust,rfl⟩,rfl,
            fun other different => by cases other <;> first | rfl | exact False.elim (different rfl)⟩

theorem converted {p : Program} {id : Nat} {h : Local}
    {d : Datum} {state : TypedArrayWrite.State State}
    (ok : p.primitive id (active h) = some (.normal d,state)) :
    ∃ out t, Conversion.Exotic.Converts p.coercion Symbols.Constant.toPrimitive.id h
        (some .number) (.object id) out ∧
      TypedPrimitive.datum out = some (.normal d,t) ∧ state = active t := by
  unfold Program.primitive at ok
  obtain ⟨⟨completion,t⟩,raw,rest⟩ := unpack ok
  cases rest
  obtain ⟨out,run,value⟩ := TypedPrimitive.raw_iff.mp raw
  exact ⟨out,t,run,value,rfl⟩

theorem indexed {p : Program} {h t : Local} {i : Nat} {x : V}
    (ok : p.put h layout.id i x = some (.normal (),t)) :
    ∃ n after, TypedArrayIndex.Classified (indexKey i) (.numeric n) ∧
      TypedArrayWrite.SetAt p.primitive p.calls layout (active h) (indexKey i)
        n x (.object layout.id) (.normal true,after) ∧
      (active t).bytes = after.bytes ∧ (active t).capacity = after.capacity := by
  unfold Program.put at ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨⟨result,after⟩,actual,rest⟩ := unpack ok
  cases result with
  | typeError | throwValue _ => cases rest
  | normal v =>
    cases v with
    | false => cases rest
    | true =>
      obtain ⟨_,capacity,done⟩ := unpack rest
      cases done
      obtain ⟨n,classify,ran⟩ := TypedArrayWrite.indexed_iff.mp actual
      have same : after.capacity = .live after.heap.extra.block.size := by
        by_cases yes : after.capacity = .live after.heap.extra.block.size
        · exact yes
        · rw [guard,ite_eq_right yes] at capacity;cases capacity
      exact ⟨n,after,classify,ran,rfl,same.symm⟩

def matchAt (a : Snapshot) : Nat → Column → Bool
  | _,[] => true
  | n,x::xs => decide (a.value n = .primitive x) && matchAt a (n+1) xs

theorem observed {a : Snapshot} {xs : Column} {i j : Nat} {x : Datum}
    (ok : matchAt a i xs = true) (hit : atIndex xs j = some x) :
    a.value (i+j) = .primitive x := by
  induction xs generalizing i j with
  | nil => cases hit
  | cons head tail ih =>
    obtain ⟨same,rest⟩ := Bool.and_eq_true_iff.mp ok
    cases j with
    | zero => cases hit;exact of_decide_eq_true same
    | succ n =>
      rw [← Nat.add_assoc,Nat.add_right_comm]
      exact ih rest hit

def state (h : Local) : Snapshot := layout.snapshot (active h)

def label (op : Op) : Datum := .text (ascii op.name)

def Program.accepts (p : Program) (z : End State) :=
  decide (z.phase = .result ∧ z.status = .normal ∧ z.heap.extra.getter = 1 ∧
    z.heap.extra.log.reverse = p.cells ∧ p.cells.map label = p.log ∧
    (state z.heap).record.length = some p.result.length) &&
    matchAt (state z.heap) 0 p.result

def Program.execute (p : Program) := TypedArrays.Transfer.run context p.machine 40 p.heap .start

def Program.valid (p : Program) :=
  decide (p.size ≤ p.maximum ∧ p.maximum ≤ 10 ∧ p.count = p.cells.length ∧
    p.count ≤ p.size ∧ p.result.length ≤ 10)

def verify (p : Program) := p.valid && p.execute.any p.accepts

structure Answer (p : Program) (z : End State) : Prop where
  setup : p.size ≤ p.maximum ∧ p.maximum ≤ 10 ∧ p.count = p.cells.length ∧ p.count ≤ p.size
  flow : Runs context p.machine p.heap .start z
  complete : z.phase = .result ∧ z.status = .normal
  source : z.heap.extra.getter = 1 ∧ z.heap.extra.log.reverse = p.cells
  effects : p.cells.map label = p.log
  size : (state z.heap).record.length = some p.result.length
  values : TypedSpan.Indexed (state z.heap).record true z.heap.extra.block.data p.result

def Passed (p : Program) := ∃ z, Answer p z

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Program.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨size,maximum,count,room,small⟩,ok⟩ := ok
  cases done : p.execute with
  | none => rw [done] at ok;cases ok
  | some z =>
    rw [done] at ok
    change p.accepts z = true at ok
    rw [Program.accepts,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨phase,status,getter,order,effects,len⟩,values⟩ := ok
    refine ⟨z,⟨size,maximum,count,room⟩,TypedArrays.Transfer.sound (n:=40) done,
      ⟨phase,status⟩,⟨getter,order⟩,effects,len,TypedSpan.indexed len small ?_⟩
    intro i x hit
    have got := observed values hit
    rw [Nat.zero_add] at got
    exact got
end JsProof.Test262.TypedSetCastResize
