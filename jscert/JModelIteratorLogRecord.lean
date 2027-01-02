import JModelIteratorLogArray

/-!
Log the second argument and method name. A successful indexed write recovers the length bound omitted from the declarative observation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorAuditLog
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root Response data)
open GeneratorMeta (V key guarded)
open IteratorPlan (staticRead Method)
variable {h t u z : Memory} {i j fn target handler : ObjectId} {v self : V}
  {n : Nat} {xs args : List V} {k : Key} {answer : Response}
open IteratorTrap (entry argument Emitted)
open Iteration.Append (go_iff)
variable {op : String}

def record (log : ObjectId) (op : String) (args : List V) : Code Memory Unit :=
  fetch (argument args) fun label => push log [entry op label]

theorem record_eq (log : ObjectId) (op : String) (args : List V) (h : Memory) :
    store (record log op args) h = IteratorTrap.emit h log op args := by
  rw [record,store_fetch,IteratorTrap.emit]
  exact continue_eq fun _ => push_eq _ _ _

theorem record_iff :
    Ends (record i op args) h () z ↔ IteratorTrap.emit h i op args = some z := by
  rw [relation,store_iff,record_eq]

theorem recorded : Ends (record i op args) h () z ↔ Emitted h i op args z := by
  rw [record_iff]
  refine ⟨IteratorTrap.emitted,?_⟩
  rintro ⟨label,obj,n,first,node,size,ex⟩
  rw [ArrayEnds.push] at ex
  have go := go_iff.mpr ex
  have action : Ends (write i n [entry op label]) h () z :=
    relation.mpr (store_iff.mpr ((write_eq _ _ _ _).trans go))
  obtain ⟨small,_⟩ := singleton action
  rw [IteratorTrap.emit,first]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [Iteration.Append.push,node]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [size]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [decide_eq_true (show n+[entry op label].length ≤ Arrays.maxLength from small)]
  exact go

theorem record_order (ok : Ends (record i op args) h () z) :
    ∃ label obj n t, argument args = some label ∧ h.node i = some obj ∧
      Arrays.lengthOf obj = some (n,true) ∧ n+1 ≤ Arrays.maxLength ∧
      Ends (IteratorCollect.put i n (entry op label)) h () t ∧
      Ends (IteratorCollect.finish i (n+1)) t () z := by
  obtain ⟨label,obj,n,first,node,size,ex⟩ := recorded.mp ok
  rw [ArrayEnds.push] at ex
  have action : Ends (write i n [entry op label]) h () z :=
    relation.mpr (store_iff.mpr ((write_eq _ _ _ _).trans (go_iff.mpr ex)))
  obtain ⟨small,t,item,done⟩ := singleton action
  exact ⟨label,obj,n,t,first,node,size,small,item,done⟩

end JsProof.JSCert.Registered.IteratorAuditLog
