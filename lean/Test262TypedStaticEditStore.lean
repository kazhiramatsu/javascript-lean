import ObjectResizableBuffer
import Test262TypedSearchKey
import Test262TypedArrayWriteSet
import Test262TypedJoinGrowthMemory

/-!
Projection for a mutable destination of either typed static method.
Coercion may resize or detach the block. The same-receiver numeric
[[Set]] commits only after coercion and always tests the updated limit.
The unit replay uses one shared heap with separately indexed byte data.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticEdit
open Values Objects
open TypedArrays (Element Capacity Witness)
open DataViews (zeros Bytes)
open Resizable (Block Resize resized)
open TypedArrayWrite (Layout setIndexed encode)
open TypedArrayIndex (Snapshot)
open Assign (indexKey)


structure Image where
  capacity : Capacity
  maximum : Nat
  data : Bytes

def fresh (n m : Nat) : Image := ⟨.live n,m,zeros⟩

def Image.state (a : Image) {S} (h : Heap S) : TypedArrayWrite.State S :=
  ⟨a.capacity,a.data,h⟩

def Image.snap (a : Image) (c : Layout) : Snapshot :=
  ⟨⟨c.id,c.view,a.capacity⟩,c.little,a.data⟩

def Image.count (a : Image) (c : Layout) := (a.snap c).record.length.getD 0

def Image.edit (a : Image) : Option Nat → Option Image
  | none => do
    let .live _ := a.capacity | none
    return {a with capacity:=.detached}
  | some k => do
    let .live n := a.capacity | none
    guard (decide (k ≤ a.maximum))
    let b := resized 0 ⟨n,a.maximum,a.data⟩ k
    return ⟨.live b.size,b.maximum,b.data⟩

inductive Edited (a : Image) : Option Nat → Image → Prop
  | detach : a.capacity = .live n → Edited a none {a with capacity:=.detached}
  | resize {t : Block} : a.capacity = .live n →
      Resize 0 ⟨n,a.maximum,a.data⟩ k true (true,t) →
      Edited a (some k) ⟨.live t.size,t.maximum,t.data⟩

def Image.paint (a : Image) (c : Layout) (i : Nat) (d : Datum) : Option Image := do
  guard (decide (i < 10))
  if i < a.count c then
    let (word,_) ← encode c d
    return {a with data:=((a.snap c).span i).write word a.data}
  return a

variable {a t : Image} {c : Layout} {i : Nat} {d : Datum} {n : Option Nat}

theorem edited (ok : a.edit n = some t) : Edited a n t := by
  cases n with
  | none =>
    rw [Image.edit] at ok
    cases cap : a.capacity <;> rw [cap] at ok <;> cases ok
    exact .detach cap
  | some k =>
    rw [Image.edit] at ok
    cases cap : a.capacity with
    | detached => rw [cap] at ok;cases ok
    | live size =>
      rw [cap] at ok
      obtain ⟨_,room,done⟩ := GeneratorMeta.unpack ok
      cases done
      exact .resize cap (.transferred (of_decide_eq_true (GeneratorMeta.guarded room)))

structure Painted (a : Image) (c : Layout) (i : Nat) (d : Datum) (t : Image) : Prop where
  maximum : t.maximum = a.maximum
  capacity : t.capacity = a.capacity
  mutation : ∀ {S : Type} (h : Heap S),
    TypedArrayWrite.Mutation c (a.state h) (.ofNat i) d (t.state h)
  canonical : TypedArrayIndex.Classified (indexKey i) (.numeric (.ofNat i))

theorem painted (ok : a.paint c i d = some t) : Painted a c i d t := by
  obtain ⟨_,test,rest⟩ := GeneratorMeta.unpack ok
  have small := of_decide_eq_true (GeneratorMeta.guarded test)
  let key := TypedSearch.key_proof small
  dsimp only at rest
  split at rest
  next valid =>
    obtain ⟨⟨_,_⟩,encoded,last⟩ := GeneratorMeta.unpack rest
    cases last
    refine ⟨rfl,rfl,?_,key.canonical⟩
    intro S h
    rw [Image.count] at valid
    cases size : (a.snap c).record.length with
    | none =>
      rw [size] at valid
      exact False.elim (Nat.not_lt_zero _ valid)
    | some amount =>
      rw [size] at valid
      exact .hit (key.valid _ amount size valid) encoded
  next absent =>
    cases rest
    have no := TypedJoinGrowth.absent (a:=a.snap c) small absent
    exact ⟨rfl,rfl,fun _ => .invalid (TypedArrayIndex.absent_iff.mp no),key.canonical⟩

theorem Painted.indexed {S : Type} {h g : Heap S} {hook : TypedArrayWrite.Primitive S}
    {u : Image} {x : Objects.Value} (saved : Painted a c i d t)
    (coerced : TypedArrayWrite.convert hook c (u.state g) x = some (.normal d,a.state h))
    (call : Calls S) :
    setIndexed hook call c (u.state g) (indexKey i) x (.object c.id) =
      some (.normal true,t.state h) :=
  TypedArrayWrite.indexed_iff.mpr ⟨_,saved.canonical,.same rfl
    (.done (TypedArrayWrite.convert_iff.mp coerced) (saved.mutation h))⟩

theorem outside (miss : a.count c ≤ i) (small : i < 10) :
    a.paint c i d = some a := by
  rw [Image.paint]
  have ok : (guard (decide (i < 10)) : Option Unit) = some () := by
    rw [decide_eq_true small];rfl
  rw [ok]
  dsimp only [Bind.bind,Option.bind]
  rw [ite_eq_right (Nat.not_lt.mpr miss)]
  rfl

end JsProof.Test262.TypedStaticEdit
