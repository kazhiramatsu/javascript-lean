import Test262IteratorResizeEditRealm

/-!
An ArrayRange action can write more than one cell. The trail relation
keeps their order and links every accepted update to a physical byte
store at the view's absolute offset.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResizeEdit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (emitted cells concrete atIndex)
open IteratorStable (Rule Write Mutation)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)
open IteratorResizeCallback (normalize)
open IteratorResizeCallback.Read (same compare items)
open IteratorRegrow (Views)
open IteratorResize (span)
open IteratorStable (setCell)
open ForOf.Resize (scalar conversion load)
open TypedArrays (SetRead)


inductive Stores (r : Region) (e : Element) (le : Bool) :
    Buffer → Block → Buffer → Block → Prop where
  | stay : Stores r e le s b s b
  | cell : k < cells r s → n < 21 →
      SetRead (span e s.size) (format e) le (r.offset+k) (conversion e n)
        (.primitive (scalar e n)) b.data data →
      Stores r e le s b (setCell s (r.offset+k) n) (extent e s.size data)
  | thenDo : Stores r e le s b t c → Stores r e le t c u d → Stores r e le s b u d

def Changes (r : Region) (big : Bool) (h t : Memory) :=
  ∀ e le b, (format e).big = big → Image e le h.extra b →
    ∃ after, Stores r e le h.extra b t.extra after ∧ Image e le t.extra after

def Preserves {α : Type} (r : Region) (big : Bool) (h : Memory) (result : Option (Outcome Buffer α)) :=
  ∀ {v t}, result = some (.normal v,t) → Changes r big h t

variable {α β : Type} {r : Region} {big : Bool} {h t u : Memory}

theorem Changes.same : Changes r big h h :=
  fun _ _ b _ image => ⟨b,.stay,image⟩

theorem Changes.compose (one : Changes r big h t) (two : Changes r big t u) :
    Changes r big h u := by
  intro e le b correct image
  obtain ⟨next,first,seen⟩ := one e le b correct image
  obtain ⟨last,second,done⟩ := two e le next correct seen
  exact ⟨last,.thenDo first second,done⟩

theorem Preserves.returned (a : α) : Preserves r big h (some (.normal a,h)) := by
  intro _ _ ok
  cases ok
  exact .same

theorem Preserves.reject : Preserves (α:=α) r big h none := by
  intro _ _ ok
  cases ok

theorem Preserves.read (a : Option α) : Preserves r big h (pureResult h a) := by
  cases a with
  | none => exact Preserves.reject (α:=α)
  | some x => exact Preserves.returned x

theorem Preserves.thenDo {out : Option (Outcome Buffer α)}
    {f : α → Memory → Option (Outcome Buffer β)} (start : Preserves r big h out)
    (step : ∀ v t, Preserves r big t (f v t)) :
    Preserves r big h (out.bind fun x => Outcome.bind x f) := by
  intro v z yes
  obtain ⟨⟨reply,middle⟩,run,last⟩ := unpack yes
  cases reply with
  | normal a => exact (start run).compose (step a middle last)
  | _ => cases last

theorem putAddress {id key v} {e : Element} {le b}
    (image : Image e le h.extra b)
    (ok : put r (format e).big h id key v = some (.normal (),t)) :
    ∃ k n data, id = owner ∧ key.arrayIndex = some k ∧
      k < (r.record e b).length.getD 0 ∧ n < 21 ∧ v = .primitive (scalar e n) ∧
      SetRead (span e h.extra.size) (format e) le (r.offset+k) (conversion e n)
        (.primitive (scalar e n)) b.data data ∧
      Image e le t.extra (extent e h.extra.size data) := by
  obtain ⟨_,name,ok⟩ := unpack ok
  obtain ⟨n,_,ok⟩ := unpack ok
  obtain ⟨_,valid,ok⟩ := unpack ok
  obtain ⟨k,address,ok⟩ := unpack ok
  obtain ⟨_,inBounds,ok⟩ := unpack ok
  cases ok
  have live : k < cells r h.extra := of_decide_eq_true (guarded inBounds)
  obtain ⟨small,typed⟩ := of_decide_eq_true (guarded valid)
  obtain ⟨bytes,store,after⟩ := written image (IteratorResizeCallback.in_range live) small
  rw [← IteratorResizeCallback.length_read image] at live
  have same : id = owner := by
    by_cases eq : id = owner
    · exact eq
    · rw [guard,ite_eq_right eq] at name;cases name
  exact ⟨k,n,bytes,same,address,live,small,typed,store,after⟩

theorem putOk (r : Region) (big : Bool) (h : Memory) (id : Nat) (key : Key) (v : V) :
    Preserves r big h (put r big h id key v) := by
  intro _ t ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨n,_,ok⟩ := unpack ok
  obtain ⟨_,valid,ok⟩ := unpack ok
  obtain ⟨k,_,ok⟩ := unpack ok
  obtain ⟨_,inBounds,ok⟩ := unpack ok
  cases ok
  have live : k < cells r h.extra := of_decide_eq_true (guarded inBounds)
  have small : n < 21 := (of_decide_eq_true (guarded valid)).1
  intro e le b _ image
  obtain ⟨_,store,after⟩ := written image (IteratorResizeCallback.in_range live) small
  exact ⟨_,.cell live small store,after⟩
end JsProof.Test262.IteratorResizeEdit
