import Test262TypedSetResizeRead
import ObjectProxyDispatch
import ObjectTypedTransfer
import ObjectArrayIndex

/-!
A fresh empty target with one get trap. Its length is lexically captured.
The array requestedIndices is observed only through its primitive length
immediately after push. This counter records that length, with all the
original requests represented by the proxy transitions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region owner extent span written Fill)
open IteratorResizeCallback (cells)
open KeyedTable.Read (take text Reader)
open IteratorResize.Read (nat width loop)
open IteratorResizeCallback.Read (items compare)
open Assign (lengthKey indexKey)
open ForOf.Resize (scalar conversion)
open DataViews (Bytes zeros)
open TypedArrays (SetRead)
open TypedArrays.Transfer (Phase Status Frame Context Ops Info)

structure State where
  block : Block
  requested : Nat

def heap (b : Block) (n : Nat) : Heap State := ⟨({} : Object) :: List.replicate owner ({} : Object),⟨b,n⟩⟩

theorem separate : 3 < owner := by decide

def calls : Calls State := fun _ _ _ h => (.typeError,h)

def maybeResize (p : Call) (e : Element) (k : Option Nat) (b : Block) :=
  if p.trigger = k then (Resizable.resize 0 b (p.after*e.bytes) true).2 else b

def trap (p : Call) (e : Element) (b : Block) (n : Nat) (k : Key) : Outcome State V :=
  if k = lengthKey then
    (.normal (num p.count),heap (maybeResize p e none b) n)
  else
    (.normal (flag true),heap (maybeResize p e (some (n+1)) b) (n+1))

def hooks (p : Call) (e : Element) : Proxies.Hooks State :=
  { Proxies.inert with
    link := fun _ i => if i = 1 then .live 0 2 else .ordinary
    lookup := fun h i op =>
      if i = 2 ∧ op = .read then (.normal (some 3),h) else (.normal none,h)
    read := fun h fn handler target k receiver =>
      if fn = 3 ∧ handler = 2 ∧ target = 0 ∧ receiver = .object 1 then
        trap p e h.extra.block h.extra.requested k
      else (.typeError,h) }

def readProxy (p : Call) (e : Element) (b : Block) (n : Nat) (k : Key) :=
  Proxies.get (hooks p e) calls (heap b n) 1 k (.object 1)

theorem checked (p : Call) (e : Element) (b : Block) (n : Nat) (k : Key) :
    readProxy p e b n k = some (trap p e b n k) := by
  change Proxies.validate 0 (trap p e b n k) (fun o v => Proxies.honorsRead v (o.own k)) = _
  unfold trap
  split <;> rfl

def change (p : Call) (k : Option Nat) (s : Buffer) :=
  if p.trigger = k then s.after p.after else s

def Changed (p : Call) (e : Element) (k : Option Nat) (b t : Block) : Prop :=
  if p.trigger = k then
    DataViews.toIndex (.ofNat (p.after*e.bytes)) = .ok (p.after*e.bytes) ∧
    Resizable.Resize 0 b (p.after*e.bytes) true (true,t)
  else t = b

variable {p : Call} {e : Element} {le : Bool} {b : Block} {s : Buffer}

theorem changed (image : Image e le s b) (small : p.after ≤ 8) (i : Option Nat) :
    ∃ t, maybeResize p e i b = t ∧ Changed p e i b t ∧ Image e le (change p i s) t := by
  unfold maybeResize Changed change
  by_cases hit : p.trigger = i
  · obtain ⟨t,move,post⟩ := image.change small
    refine ⟨t,?_⟩
    rw [ite_eq_left hit,ite_eq_left hit,ite_eq_left hit,Resizable.resize_iff.mpr move]
    exact ⟨rfl,⟨DataViews.index_natural (Nat.le_trans (Nat.mul_le_mul_right e.bytes small)
      (by cases e <;> decide)),move⟩,post⟩
  · refine ⟨b,?_⟩
    rw [ite_eq_right hit,ite_eq_right hit,ite_eq_right hit]
    exact ⟨rfl,rfl,image⟩

theorem getLength (image : Image e le s b) (small : p.after ≤ 8) :
    ∃ t, readProxy p e b 0 lengthKey = some (.normal (num p.count),heap t 0) ∧
      Changed p e none b t ∧ Image e le (change p none s) t := by
  obtain ⟨t,eq,step,post⟩ := changed image small none
  refine ⟨t,?_,step,post⟩
  rw [checked,trap,ite_eq_left rfl,eq]

theorem getIndex {i : Nat} (image : Image e le s b) (small : p.after ≤ 8) (bound : i < 8) :
    ∃ t, readProxy p e b i (indexKey i) = some (.normal (flag true),heap t (i+1)) ∧
      Changed p e (some (i+1)) b t ∧ Image e le (change p (some (i+1)) s) t := by
  obtain ⟨t,eq,step,post⟩ := changed image small (some (i+1))
  refine ⟨t,?_,step,post⟩
  have different := Arrays.indexKey_not_length (Nat.lt_trans bound (by decide : 8 < Arrays.maxLength))
  rw [checked,trap,ite_eq_right different,eq]
end JsProof.Test262.TypedSetResize
