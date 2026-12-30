import ObjectIntlPartsArray
import ObjectArrayJoinDense
import NumberOrder

/-!
A custom synchronous iterator backed by a private dense array. Its
two assignments create fresh own data properties. Methods come from a
prototype. A ghost natural in Heap.extra mirrors the observed this.i.
The following modules prove that each transition on this ghost agrees
with the ordinary reads and writes in the pinned postincrement body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.StringList.User
open Values (Text Number)
open Assignment.Closing (Hooks)
open Options (field)
open Keyed.Constructor (doneKey valueKey nextKey)
open ArrayJoin (item)

abbrev Memory := Heap Nat
def number (n : Nat) := Value.primitive (.number (.ofNat n))
def text (s : Text) := Value.primitive (.text s)
def countKey := field "i"
def sourceKey := field "array"
def box (i : Nat) : Object := {prototype:=some 1,properties:=[
  (countKey,.fresh (number i)),(sourceKey,.fresh (.object 5))]}
def bare : Object := {prototype:=some 1}
def proto (sym : SymbolId) : Object :=
  (({prototype:=some 0} : Object).put nextKey (.fresh (.object 3))).put
    (.symbol sym) (.fresh (.object 2))
def source (xs : Items) : Object :=
  Arrays.build (some 4) xs.length (xs.map (fun x => some (text x)))
def before (sym : SymbolId) (xs : Items) : Memory :=
  ⟨[{},proto sym,{},{},{},source xs,bare],0⟩
def counted (sym : SymbolId) (xs : Items) :=
  (before sym xs).setNode 6 (bare.put countKey (.fresh (number 0)))
def initial (sym : SymbolId) (xs : Items) : Memory :=
  ⟨[{},proto sym,{},{},{},source xs,box 0],0⟩
def delivered (x : Text) : Object := {prototype:=some 0,properties:=[
  (valueKey,.fresh (text x)),(doneKey,.fresh (.primitive (.flag false)))]}
def complete : Object := {prototype:=some 0,properties:=[
  (doneKey,.fresh (.primitive (.flag true)))]}

def changed (h : Memory) (i : Nat) := h.setNode 6 (box (i+1))
def tick (h : Memory) (i : Nat) := {changed h i with extra:=i+1}
def produce (o : Object) (h : Memory) : Outcome Nat Value :=
  (.normal (.object h.nodes.length),(h.allocate o).2)

def next (xs : Items) (h : Memory) :=
  match item xs h.extra with
  | none => produce complete h
  | some x => produce (delivered x) (tick h h.extra)

def call (xs : Items) : Calls Nat := fun fn self args h =>
  match fn,self,args with
  | 2,.object 6,[] => (.normal (.object 6),h)
  | 3,.object 6,[] => next xs h
  | _,_,_ => (.typeError,h)

def hooks (xs : Items) : Hooks Nat := ⟨call xs,fun _ f => decide (f = 2 ∨ f = 3)⟩
def record : Iteration.Record := ⟨6,.object 3⟩

theorem constructor (sym : SymbolId) (xs : Items) (invoke : Calls Nat) :
    Set invoke (before sym xs) 6 countKey (number 0) (.object 6) 3 (.normal true,counted sym xs) ∧
    Set invoke (counted sym xs) 6 sourceKey (.object 5) (.object 6) 3 (.normal true,initial sym xs) :=
  ⟨set_iff.mpr rfl,set_iff.mpr rfl⟩

theorem acquired (sym : SymbolId) (xs : Items) :
    Spread.acquire (Iteration.operations (hooks xs) true 6 sym) (initial sym xs) =
      .ready record (initial sym xs) := by
  have found : Get (hooks xs).call (initial sym xs) 6 (.symbol sym) (.object 6)
      (initial sym xs).nodes.length (.normal (.object 2),initial sym xs) := by
    exact ⟨_,.parent (o:=box 0) (j:=1) rfl rfl rfl
      (.own (o:=proto sym) rfl (Object.own_put ..)),.data⟩
  unfold Spread.acquire Iteration.operations
  dsimp only
  rw [Iteration.read,get_iff.mp found]
  rfl

structure Cursor (xs : Items) (i : Nat) (h : Memory) : Prop where
  small : xs.length ≤ 8
  counter : h.extra = i
  active : h.node 6 = some (box i)
  buffer : h.node 5 = some (source xs)

variable {xs : Items} {i : Nat} {h : Memory}

theorem start (sym : SymbolId) (xs : Items) (small : xs.length ≤ 8) :
    Cursor xs 0 (initial sym xs) := ⟨small,rfl,rfl,rfl⟩

theorem Cursor.advance (c : Cursor xs i h) (x : Text) :
    Cursor xs (i+1) ((tick h i).allocate (delivered x)).2 := by
  refine ⟨c.small,rfl,Heap.allocate_preserves ?_ _,Heap.allocate_preserves ?_ _⟩
  · exact Heap.node_setNode c.active _
  · exact (Heap.node_setNode_other h (by decide : 5 ≠ 6) _).trans c.buffer

theorem Cursor.endStep (c : Cursor xs i h) :
    Cursor xs i (h.allocate complete).2 :=
  ⟨c.small,c.counter,Heap.allocate_preserves c.active _,Heap.allocate_preserves c.buffer _⟩

end JsProof.Objects.Intl.StringList.User
