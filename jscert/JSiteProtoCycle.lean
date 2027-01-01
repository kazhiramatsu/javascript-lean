import JSiteProtoEntry

/-!
A prototype edge is independent of the ordinary descriptor payloads.
The latter can all pass even when the changed prototype points to the
object itself. Check both sides of that boundary.
-/
namespace JsProof.JSCert.Typed.Invariant.Prototype
open Concrete Total Total.Heap Values Window JsProof.JSCert.Source
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t : State} {l : E .t_object_loc} {p : E .t_value} {i : Nat}
  {o : Objects.Object} {c m : T} {parent : Option Nat} {cfg : Input} {ctx : Typed.Context}

theorem payload_put {before key obj : T}
    (checked : checkTables before = true) (ok : objectPayload obj = true) (width : 0 < before.args.length) :
    checkTables (store before key obj) = true := by
  have changed : (store before key obj).atN 0 = putKey (before.atN 0) key obj := by
    change ((before.args.set 0 _)[0]?).getD _ = _
    rw [List.getElem?_set_self width]
    rfl
  unfold checkTables at checked ⊢
  rw [changed,List.all_eq_true]
  intro row mem
  rcases List.mem_cons.mp mem with rfl | rest
  · exact ok
  · exact (List.all_eq_true.mp checked) row ((remove_member _ _ _).mp rest).1

theorem payloads (r : HeapReplay.Ready s l o c m) (state : StateOK s.val)
    (tables : ES5Tables s.val) (val : p.val = edge parent) :
    checkTables (update r p).val = true := by
  rw [write r val]
  exact payload_put (state.checkTables_iff.mpr tables)
    ((state.es5_iff r.found).mp (tables l.val (bound_record r.found))) r.atHeap

theorem forbidden {u k : T} (ends : Ends u k)
    (loop : slot (getObj u k) "object_proto_" = k) (obj : ∃ n, k = loc n) : False := by
  induction ends with
  | root prev =>
    obtain ⟨n,h⟩ := obj
    have bad := (prev.symm.trans loop).trans h
    cases bad
  | @next l j prev _ ih =>
    have eq : l = loc j := loop.symm.trans prev
    subst l
    exact ih prev ⟨_,rfl⟩

theorem self_cycle (r : HeapReplay.Ready s l o c m) (addr : l.val = loc i) :
    ¬ StateOK (update r (F.value_object_1 l)).val := by
  have cell := (ready (parent:=some i) r (emitted addr)).found
  intro state
  have chain := (state.objects _ (bound_record cell)).chain
  apply forbidden chain _ ⟨i,addr⟩
  rw [cell,addr]
  rfl

end JsProof.JSCert.Typed.Invariant.Prototype
