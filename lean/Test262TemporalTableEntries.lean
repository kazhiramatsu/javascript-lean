import Test262TemporalTablePairs

/-!
All own properties participate in the snapshot. Every subsequent
destructuring step can reuse the object identities in the array.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.TemporalTable
open Objects Objects.Temporal
open TemporalMonth (Realm Live factory)
open Enumerate (Fields create Rows ordinary namesOf Enumerates)
open GeneratorMeta (key)
variable {S : Type} {r : Realm} {w t : World S} {p : TemporalMonth.Program}
  {i : ObjectId} {o : Object} {xs : Fields}

structure Entries (r : Realm) (i : ObjectId) (xs : Fields) (w : World S)
    (ids : List Objects.Value) (j : ObjectId) (t : World S) : Prop where
  method : ∀ call : Calls S, Objects.Get call w.heap r.objectCtor (key "entries") (.object r.objectCtor)
    1 (.normal (.object r.entries),w.heap)
  events : ∃ u es, Rows (factory r) i w.heap xs ids u es ∧
    create (factory r) u ids = some (j,t.heap) ∧
    ∀ call, Enumerates (ordinary (factory r) call Assign.noBox) w.heap (.enumerable .entries)
      (.object i) ⟨.normal j,t.heap,.effect (.keys i (.normal (namesOf xs))) ::
        (es ++ [.array ids j])⟩
  cells : Pairs r t xs ids
  array : ArrayAt r t j ids
  length : ids.length = xs.length
  preserved : w.extendsHeap t

theorem entries (live : Live r p w) (node : w.heap.node i = some o)
    (order : o.ownKeys = namesOf xs) (data : Enumerate.Visible o xs)
    (small : xs.length ≤ Arrays.maxLength) :
    ∃ ids j t, Entries r i xs w ids j t := by
  obtain ⟨ids,u,es,allocated,cells,pre⟩ := pairs r w i xs
  have bound := Nat.le_trans (Nat.le_of_eq allocated.length) small
  obtain ⟨j,t,result,array,post⟩ := pack (ids:=ids) r u bound
  obtain ⟨_,found,slot⟩ := live.entries
  exact ⟨ids,j,t,fun _ => ⟨_,.own found slot,.data⟩,⟨_,es,allocated,result,fun call =>
    allocated.enumerated call node order data result⟩,cells.keep post,array,
    allocated.length,World.append pre post⟩

abbrev FieldsFor (id : α → Nat) (value : α → Objects.Value) (xs : List α) :=
  Enumerate.Indexed.entries id value xs

def source (r : Realm) (id : α → Nat) (value : α → Objects.Value) (xs : List α) :=
  Enumerate.Indexed.table (some r.objectProto) id value xs

theorem ordered (live : Live r p w) {values : List α} {id : α → Nat}
    {value : α → Objects.Value} (ok : Enumerate.Indexed.increasing id 0 values = true)
    (small : values.length ≤ Arrays.maxLength)
    (atSource : w.heap.node i = some (source r id value values)) :
    ∃ ids j t, Entries r i (FieldsFor id value values) w ids j t := by
  have count : (FieldsFor id value values).length = values.length := List.length_map _
  exact entries live atSource (Enumerate.Indexed.keys _ _ ok) (Enumerate.Indexed.visible _ _ ok)
    (Nat.le_trans (Nat.le_of_eq count) small)

end JsProof.Test262.TemporalTable
