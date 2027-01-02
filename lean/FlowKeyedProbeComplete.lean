import FlowKeyedSchedule
import FlowGeneratorMetaProbe
import Test262GeneratorMetaObserve

/-!
Reverse the generator metadata observations for ordinary worlds.
The relation Probed omits the role guard that excludes a names-only
placeholder. Reconstruct the executable probe when its subject has
any other role, an invariant that holds for empty role tables.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedProbe
open Values Objects Flow.Linear
open GeneratorMeta (World Probe V Store writeCheck deleteCheck TestedWrite TestedDelete
  Probed repack poisonCall)
open GeneratorMetaComposition (probe probe_eq inspect inspect_eq)
open KeyedGate (Trace)
variable {h t : World} {s z : GeneratorMeta.Store} {i : ObjectId} {k : Key}
  {q : Probe} {v : V} {d : Descriptor} {w c : Bool}


theorem write_complete (ok : TestedWrite s i k v w z) : writeCheck s i k v w = some z := by
  obtain ⟨trial,changed,seen,observed,accepted,chosen,ne,put,get,same,last⟩ := ok
  have different : (!Properties.same v trial) = true := by
    cases eq : Properties.same v trial with
    | false => rfl
    | true => exact False.elim (ne ((Properties.same_iff _ _).mp eq))
  refine repack chosen (repack (x := ()) (by rw [different];rfl)
    (repack (set_iff.mp put) (repack (get_iff.mp get) ?_)))
  refine repack (x := ()) (by rw [same];cases w <;> rfl) ?_
  cases w with
  | false =>
    change z = seen at last
    cases last;rfl
  | true => exact repack (set_iff.mp last) rfl

theorem delete_complete (ok : TestedDelete s i k c z) : deleteCheck s i k c = some z := by
  obtain ⟨b,o,del,node,gone⟩ := ok
  exact repack del (repack node
    (repack (x := ()) (by rw [gone];cases c <;> rfl) rfl))

theorem inspect_complete (ok : Probed h i k q d t) : effect (inspect i k q) h = some (d,t) := by
  obtain ⟨_,o,old,w,c,ready,final,node,own,rfl,_,_,agree,write,del,rfl⟩ := ok
  have written : (if q.writes then writeCheck h.heap i k old w else some h.heap)
      = some ready := by
    cases hw : q.writes <;> rw [hw] at write
    · exact congrArg some (Eq.symm write)
    · exact write_complete write
  have deleted : (if q.deletes then deleteCheck ready i k c else some ready)
      = some final := by
    cases hd : q.deletes <;> rw [hd] at del
    · exact congrArg some (Eq.symm del)
    · exact delete_complete del
  rw [inspect_eq]
  refine repack node (repack own (repack (x := ()) (by rw [agree];rfl) ?_))
  cases hw : q.writes <;> rw [hw] at written <;>
    cases hd : q.deletes <;> rw [hd] at deleted <;>
    exact repack written (repack deleted rfl)

theorem probe_complete (ordinary : h.role i ≠ .names) (ok : Probed h i k q d t) :
    Trace (probe i k q) h d t := by
  rw [Trace,trace_iff,probe,effect,ok.1]
  have seen := inspect_complete ok
  cases role : h.role i with
  | names => exact False.elim (ordinary role)
  | _ => exact seen

theorem probe_iff (ordinary : h.role i ≠ .names) :
    Trace (probe i k q) h d t ↔ Probed h i k q d t := by
  refine ⟨?_,probe_complete ordinary⟩
  intro ran
  rw [Trace,trace_iff,probe_eq] at ran
  exact GeneratorMeta.probed ran

theorem ordinary (empty : h.slots = []) (i : ObjectId) : h.role i ≠ .names := by
  rw [GeneratorMeta.World.role,empty,GeneratorMeta.slot]
  unfold GeneratorMeta.intrinsicRole
  split <;> intro bad <;> cases bad

theorem roles_kept (ok : Probed h i k q d t) : t.slots = h.slots := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := ok
  rfl

end JsProof.Test262.KeyedProbe
