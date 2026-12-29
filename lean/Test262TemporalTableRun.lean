import Test262TemporalTableTraverse

/-!
An ordinary source object, the complete Object.entries call, a fresh
array iterator on the returned array, and one iteration per pair.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.TemporalTable
open Objects Objects.Temporal
open TemporalMonth (Realm EntryTools iter Opened)
open Enumerate (Fields)
open TopLevel (Env)

def Run (r : Realm) (body : Body S) (i : ObjectId) (xs : Fields)
    (env : Env) (w : World S) (out : Env) (t : World S) :=
  ∃ ids j u v k, Entries r i xs w ids j u ∧ Opened r u j k v ∧
    Traverse r body j 0 xs env v out t ∧ w.extendsHeap t

theorem run {S : Type} {body : Body S} (rule : Rule r body) {xs : List α} {id : α → Nat} {val : α → Objects.Value}
    {w : World S} (live : EntryTools r w) (state : rule.inv env w)
    (inc : Enumerate.Indexed.increasing id 0 xs = true)
    (small : xs.length ≤ Arrays.maxLength)
    (node : w.heap.node i = some (source r id val xs))
    (ready : ∀ x ∈ xs, rule.ready w (Enumerate.Indexed.decimal (id x),val x)) :
    ∃ out t, Run r body i (FieldsFor id val xs) env w out t ∧ rule.inv out t := by
  obtain ⟨ids,j,u,call⟩ := ordered live inc small node
  have width : ids.length ≤ Arrays.maxLength := by
    rw [call.length,FieldsFor,Enumerate.Indexed.entries,List.length_map]
    exact small
  let next := u.push (iter r) none
  have after := u.push_preserves (iter r) none
  have both := World.append call.preserved after
  have each : ∀ x ∈ FieldsFor id val xs, rule.ready next x := by
    intro x member
    obtain ⟨a,ha,rfl⟩ := Enumerate.Indexed.fromMap member
    exact rule.keep (ready a ha) both
  obtain ⟨out,t,all,kept,finish⟩ := traverse rule width ids width [] rfl
    (live.keep both) (call.array.keep after) (call.cells.keep after) (rule.extend state both) each
  exact ⟨out,t,⟨ids,j,u,next,_,call,start (live.keep call.preserved) call.array width,all,
    World.append both kept⟩,finish⟩

end JsProof.Test262.TemporalTable
