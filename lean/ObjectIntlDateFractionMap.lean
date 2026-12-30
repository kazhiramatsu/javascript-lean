import ObjectIntlDateFractionJoin
import ObjectArrayDenseMap

/-!
The map callback reads part.value by the record identity assigned at materialization. Each resulting descriptor is fed to the following join on the same heap and receiver. No assumption about a maximum number of entries or the width of individual locale fields beyond ES representability.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateFraction
open DatePlain (Entry text render heap ids position length)
open ArrayCallback.DenseMap (Mapped)
open ArrayJoin (item)

def pick (xs : List Entry) : Value → Value
  | .object (j+1) =>
    match item xs j with
    | some e => text e.text
    | none => .undef
  | _ => .undef

theorem mappedSlot {xs : List Value} {i : Nat} {v : Value} (f : Value → Value)
    (hit : item xs i = some v) :
    Arrays.slot ((xs.map f).map some) i = some (f v) := by
  induction xs generalizing i with
  | nil => cases hit
  | cons y ys ih =>
    cases i with
    | zero => cases hit; rfl
    | succ i => exact ih hit

def ActualReads (xs : List Entry) := ∀ call i e, item xs i = some e →
  Get call (heap xs) (i+1) (Options.field "value") (.object (i+1)) 1
    (.normal (pick xs (.object (i+1))),heap xs)

theorem reads {xs : List Entry} (small : xs.length ≤ Arrays.maxLength) : ActualReads xs := by
  intro call j e hit
  have got := (((DatePlain.produced small).indexed j e hit).2 call).2
  rw [pick,hit]; exact got

structure Combined (xs : List Entry) (call : Calls Unit) (fn : ObjectId)
    (t : Heap Unit) (o : Object) : Prop where
  accesses : ActualReads xs
  mapped : Mapped call (heap xs) t 0 fn (pick xs) none (ids 1 xs)
  receiver : t.node (heap xs).nodes.length = some o
  length : Arrays.lengthOf o = some (xs.length,true)
  data : Fields o 0 xs
  joined : ArrayJoin.Executes (join o (heap xs).nodes.length) t (.object (heap xs).nodes.length)
    (text []) (.normal (render xs),t) xs.length

theorem combine {xs : List Entry} (small : xs.length ≤ Arrays.maxLength)
    (room : (render xs).length ≤ 9007199254740991) (call : Calls Unit) (fn) :
    ∃ t o, Combined xs call fn t o := by
  have bound : (ids 1 xs).length ≤ Arrays.maxLength := by rw [length];exact small
  have node : (heap xs).node 0 = some (ArrayCallback.Dense.buffer none (ids 1 xs)) := by
    change some (ArrayJoin.Dense.array id (ids 1 xs)) = _
    rw [ArrayJoin.Dense.array]
    rfl
  obtain ⟨t,mapped⟩ := ArrayCallback.DenseMap.execute call fn (pick xs) node bound
  obtain ⟨o,got,_,_,size,_⟩ := mapped.shape
  rw [length] at size
  have visible : Fields o 0 xs := by
    intro i e seen
    have loc := position seen 1
    rw [Nat.add_comm 1 i] at loc
    have cell := mapped.output i _ (mappedSlot (pick xs) loc)
    rw [ArrayCallback.DenseMap.field,got,pick,seen] at cell
    exact cell
  exact ⟨t,o,reads small,mapped,got,size,visible,assembled size visible room⟩

end JsProof.Objects.Intl.DateFraction
