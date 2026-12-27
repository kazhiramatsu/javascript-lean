import Test262KeyedEachScript

/-!
A strictness mode is supplied by the Script. Function arguments are
separate from the receiver. The third argument is the live collection,
even if the callback names it thisArg. Arrow functions use lexical this.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedEach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open KeyedTable (Brand Binding Leaf)
open Keyed (Entry)

def global := KeyedTable.realm.nodes.length
def method (k : Brand) := global+1+KeyedTable.ordinal k

def prototype (b : Brand) :=
  (KeyedTable.prototype b).put (key "forEach") (.data (.object (method b)) true false true)

def realm : World :=
  let nodes := KeyedTable.realm.nodes ++ [KeyedTable.object,
    ObjectBox.functionObject 1,ObjectBox.functionObject 1]
  let h : World := ⟨nodes,{}⟩
  let h := h.setNode (KeyedTable.proto .map) (prototype .map)
  h.setNode (KeyedTable.proto .set) (prototype .set)

structure State where
  store : KeyedTable.State := {heap := realm}
  fn : Option Closure := none
  counters : List (String × Nat) := []

def State.get (s : State) (x : String) : Option V := ObjectBox.lookup s.store.heap x
def State.count (s : State) (x : String) := (s.counters.find? fun a => a.1 == x).map Prod.snd
def State.setCount (s : State) (x : String) (n : Nat) : State := {s with counters := (x,n)::s.counters}
def State.increment (s : State) (x : String) : Option State := do
  let n ← s.count x
  guard (decide (n+1 < 2^53))
  return s.setCount x (n+1)
def State.update (s : State) (t : KeyedTable.State) : State := {s with store := t}
def State.heap (s : State) := s.store.heap
def State.withHeap (s : State) (h : World) : State := s.update {s.store with heap := h}
def State.put (s : State) (x : String) (v : V) := s.withHeap (ObjectBox.put s.heap x v)
def State.assign (s : State) (b : Binding) (x : String) (v : V) : Option State := do
  guard (KeyedTable.writable s.store b x)
  return s.update (KeyedTable.assign s.store b x v)
def State.read (s : State) (owner : ObjectId) (b : Brand) : Option Keyed.Table := do
  let table ← s.store.table owner
  guard (decide (table.kind = b))
  return table.entries

structure Site where
  strict : Bool
  owner : ObjectId
  brand : Brand
  fn : Closure
  receiver : V

structure Frame where
  owner : ObjectId
  key : V
  value : V
  self : V
  localValue : Option V := none

def frame (site : Site) (e : Entry) (self : V) : Frame :=
  if site.brand.paired then ⟨site.owner,e.key,e.value,self,none⟩
  else ⟨site.owner,e.key,e.key,self,none⟩

def Frame.args (f : Frame) : List V := [f.value,f.key,.object f.owner]

def Frame.ref (f : Frame) : ValueRef → V
  | .owner => .object f.owner
  | .value => f.value
  | .entry => f.key
  | .receiver => f.self

def noBox : Assign.Boxing ObjectBox.State := fun _ _ => none

def enter (site : Site) (s : State) (e : Entry) : Option (Frame × State) := do
  if site.fn.params = .arrow then
    return (frame site e (.object global),s)
  else
    let (v,h) ← ArrayCallback.bindThis noBox global site.strict s.heap site.receiver
    return (frame site e v,s.withHeap h)

def Entered (site : Site) (s : State) (e : Entry) (f : Frame) (t : State) :=
  if site.fn.params = .arrow then f = frame site e (.object global) ∧ t = s
  else ∃ v h, ArrayCallback.BindsThis noBox global s.heap site.strict site.receiver v h ∧
    f = frame site e v ∧ t = s.withHeap h

theorem frame_order (site : Site) (e : Entry) (v : V) :
    (frame site e v).args = [if site.brand.paired then e.value else e.key,e.key,.object site.owner] := by
  unfold frame
  split <;> rfl

theorem enter_iff {s t : State} {site : Site} {f : Frame} {e : Entry} :
    enter site s e = some (f,t) ↔ Entered site s e f t := by
  unfold enter Entered
  split
  · constructor
    · intro ok;cases ok; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩; rfl
  · constructor
    · intro ok
      obtain ⟨⟨_,_⟩,bound,done⟩ := unpack ok
      cases done
      exact ⟨_,_,ArrayCallback.bindThis_iff.mp bound,rfl,rfl⟩
    · rintro ⟨_,_,bound,rfl,rfl⟩
      exact repack (ArrayCallback.bindThis_iff.mpr bound) rfl
end JsProof.Test262.KeyedEach
