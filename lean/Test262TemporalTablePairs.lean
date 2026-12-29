import ObjectEnumerateIndexed
import Test262TemporalMonthBinding

/-!
Allocate an Object.entries result in the same world as the Temporal
objects. Pair cells carry the original property values by reference.
Each allocation preserves earlier pairs and the source table.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 2600000
namespace JsProof.Test262.TemporalTable
open Objects Objects.Temporal
open Enumerate (Fields create Rows)
open TemporalMonth (Realm Pair factory new_pair)
open ArrayCallback.Dense (buffer)

variable {S : Type} {r : Realm} {w t : World S} {xs : Fields} {ids : List Objects.Value}
  {i : ObjectId}

inductive Pairs (r : Realm) (w : World S) : Fields → List Objects.Value → Prop where
  | nil : Pairs r w [] []
  | cons {key v xs j ids} : Pair r w j (.primitive (.text key)) v →
      Pairs r w xs ids → Pairs r w ((key,v)::xs) (.object j::ids)

theorem Pairs.keep (h : Pairs r w xs ids) (e : w.extendsHeap t) :
    Pairs r t xs ids := by
  induction h with
  | nil => exact .nil
  | cons atPair _ ih => exact .cons (atPair.keep e) ih

theorem pairs (r : Realm) (w : World S) (i : ObjectId) (xs : Fields) :
    ∃ ids t events, Rows (factory r) i w.heap xs ids t.heap events ∧
      Pairs r t xs ids ∧ w.extendsHeap t := by
  induction xs generalizing w with
  | nil => exact ⟨[],w,[],.done,.nil,w.unchanged⟩
  | cons kv xs ih =>
    obtain ⟨key,v⟩ := kv
    obtain ⟨j,u,made,pair,before⟩ := new_pair r w (.primitive (.text key)) v
    obtain ⟨ids,t,events,rest,tail,after⟩ := ih u
    exact ⟨_,t,_,.next made rest,.cons (pair.keep after) tail,World.append before after⟩

def ArrayAt (r : Realm) (w : World S) (i : ObjectId) (ids : List Objects.Value) :=
  w.heap.node i = some (buffer (some r.arrayProto) ids)

theorem ArrayAt.keep (h : ArrayAt r w i ids) (e : w.extendsHeap t) :
    ArrayAt r t i ids := (e.2 _ _ h).1

theorem literal (r : Realm) (small : ids.length ≤ Arrays.maxLength) :
    Arrays.literal (some r.arrayProto) (ids.map some) = some (buffer (some r.arrayProto) ids) := by
  rw [Arrays.literal,List.length_map,ite_eq_left small]
  rfl

theorem pack (r : Realm) (w : World S) (small : ids.length ≤ Arrays.maxLength) :
    ∃ i t, create (factory r) w.heap ids = some (i,t.heap) ∧
      ArrayAt r t i ids ∧ w.extendsHeap t := by
  let obj := buffer (some r.arrayProto) ids
  refine ⟨w.heap.nodes.length,w.push obj none,?_,w.heap.node_allocate obj,w.push_preserves _ _⟩
  unfold create
  rw [show (factory (S:=S) r).prototype = some r.arrayProto from rfl,literal _ small]
  rfl

end JsProof.Test262.TemporalTable
