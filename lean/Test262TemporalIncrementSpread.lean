import Test262TemporalIncrementSource

/-!
The ordinary CopyDataProperties interpreter reads the two properties in order and writes fresh data descriptors. Its seven trace events include both own descriptor lookups and the read after the first destination update.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalIncrement
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalOptions (Clean fieldKey)
open Values (Number Text)

variable {S : Type} {r : Realm} {w t : World S}
  {i j d : ObjectId} {p : Program} {l : Layout} {f : Options.Field} {o : Object}
  {v : Objects.Value} {x : Number} {s : Text}

open Objects.Assign (Event ordinary noBox ordinary_keys each copyKey Plan follow)

theorem readOwn (call : Calls S) (node : w.heap.node i = some o)
    (own : o.own (fieldKey f) = some (.fresh v)) :
    Get call w.heap i (fieldKey f) (.object i) w.heap.nodes.length (.normal v,w.heap) := by
  have bound := Heap.node_lt node
  cases size : w.heap.nodes.length with
  | zero => rw [size] at bound; exact False.elim (Nat.not_lt_zero _ bound)
  | succ n => exact ⟨_,Search.own node own,Objects.Read.data⟩

def events (j i : ObjectId) (s : Text) (d : ObjectId) : List Event :=
  let a := fieldKey .smallestUnit
  let b := fieldKey .relativeTo
  let value : Objects.Value := .primitive (.text s)
  [.keys i (.normal [a,b]),
   .own i a (.normal (some (.fresh value))),.read i a (.normal value),.write j a value (.normal true),
   .own i b (.normal (some (.fresh (.object d)))),.read i b (.normal (.object d)),
   .write j b (.object d) (.normal true)]

def Spread (w : World S) (i j : ObjectId) (s : Text) (d : ObjectId) (t : World S) : Prop :=
  (∀ call, Copy.run (ordinary call) w.heap j (.object i) [] =
    some ⟨.normal (),t.heap,events j i s d⟩) ∧ t.internal = w.internal ∧ t.symbol = w.symbol

def copied (r : Realm) (w : World S) (j : ObjectId) (s : Text) (d : ObjectId) : World S :=
  replace (replace w j (small r s)) j (shared r s d)

theorem spread (src : w.heap.node i = some (shared r s d))
    (dst : w.heap.node j = some (plain r)) (ne : i ≠ j) :
    Spread w i j s d (copied r w j s d) ∧
    (copied r w j s d).heap.node j = some (shared r s d) := by
  let t := replace w j (small r s)
  have sa : (shared r s d).own (fieldKey .smallestUnit) =
      some (.fresh (.primitive (.text s))) := rfl
  have sb : (shared r s d).own (fieldKey .relativeTo) = some (.fresh (.object d)) := rfl
  have mid : t.heap.node j = some (small r s) := define_at dst _
  have kept : t.heap.node i = some (shared r s d) := define_other src ne _
  refine ⟨⟨?_,rfl,rfl⟩,define_at mid _⟩
  intro call
  have first := Copy.creates_data src sa rfl (readOwn call src sa) dst rfl
  have second := Copy.creates_data kept sb rfl (readOwn call kept sb) mid rfl
  rw [Copy.snapshot j [] (ordinary_keys src call noBox),shared_order,Copy.retaining]
  simp only [Assign.each,Plan.run_bind,first,follow,Plan.run]
  erw [second]
  rfl

end JsProof.Test262.TemporalIncrement
