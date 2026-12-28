import Test262TemporalTypesFields

/-!
Build each data literal in the argument list. Every relevant property
read is stable through allocation of other arguments, conversions and
exception objects. Irrelevant prototype properties remain unconstrained.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalTypes
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

variable {S : Type} {w t : World S} {r : Realm} {s : Site} {e : TypeErrorInfo} {i : ObjectId} {xs : Bag}

def Clean (r : Realm) (w : World S) : Prop :=
  ∃ o, w.heap.node r.objectProto = some o ∧ o.prototype = none ∧ ∀ k : Part, o.own k.key = none

theorem Clean.preserved (clean : Clean r w) (e : w.extendsHeap t) : Clean r t := by
  obtain ⟨o,node,more⟩ := clean
  exact ⟨o,(e.2 _ _ node).1,more⟩

def readValue : Option Atom → V
  | some v => v.value
  | none => .undef

def Seen (w : World S) (i : ObjectId) (k : Part) (v : Option Atom) :=
  ∀ call, Get call w.heap i k.key (.object i) 2 (.normal (readValue v),w.heap)

def Stored (r : Realm) (xs : Bag) (i : ObjectId) (w : World S) :=
  w.heap.node i = some (build r xs) ∧ w.internal i = none

theorem Stored.preserved (h : Stored r xs i w) (e : w.extendsHeap t) : Stored r xs i t :=
  ⟨(e.2 _ _ h.1).1,(e.2 _ _ h.1).2.trans h.2⟩

theorem Stored.read (h : Stored r xs i w) (clean : Clean r w) (k : Part) :
    Seen w i k (lookup k xs) := by
  intro call
  have own := owns r xs k
  cases hit : lookup k xs with
  | some v =>
    rw [hit] at own
    exact ⟨_,Search.own h.1 own,Objects.Read.data⟩
  | none =>
    rw [hit] at own
    obtain ⟨o,base,last,missing⟩ := clean
    exact ⟨_,Search.parent h.1 own (parent r xs) (Search.missing base (missing k) last),
      Objects.Read.absent⟩

def Made (r : Realm) (w : World S) (xs : Bag) (i : ObjectId) (t : World S) :=
  w.heap.node i = none ∧ i = w.heap.nodes.length ∧ t = w.push (build r xs) none

theorem made (r : Realm) (w : World S) (xs : Bag) :
    ∃ i t, Made r w xs i t ∧ Stored r xs i t ∧ w.extendsHeap t := by
  obtain ⟨fresh,node,slot,ext⟩ := World.push_state w (build r xs) none
  exact ⟨_,_,⟨fresh,rfl,rfl⟩,⟨node,slot⟩,ext⟩

end JsProof.Test262.TemporalTypes
