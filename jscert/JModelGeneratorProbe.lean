import JModelAsyncMachine
import FlowGeneratorMetaProbe
import Test262GeneratorMetaObserve

/-!
Recover a probe execution from the relational property witness, including
the exact stores after a trial assignment, restoration and deletion. The
helper excludes names-only arrays at entry. Its relational statement
omits that guard, so the reverse direction makes it explicit.
-/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.GeneratorProbe
open Test262 Objects GeneratorMeta AsyncMachine

variable {s t : GeneratorMeta.World} {h u : Store} {i : ObjectId} {k : Key} {v : V}
    {w c : Bool} {q : Probe} {d : Descriptor}

theorem written (hwrite : TestedWrite h i k v w u) : writeCheck h i k v w = some u := by
  obtain ⟨trial,changed,seen,actual,b,chosen,ne,put,get,equal,restore⟩ := hwrite
  have distinct : Properties.same v trial = false := by
    cases eq : Properties.same v trial
    · rfl
    · exact False.elim (ne ((Properties.same_iff _ _).mp eq))
  rw [writeCheck,chosen]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [distinct,set_iff.mp put]
  dsimp only [Bool.not_false,guard,ite_true,Option.bind_eq_bind,Option.bind,pure]
  rw [get_iff.mp get]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [equal]
  cases w with
  | false => cases restore; rfl
  | true =>
    change Set _ _ _ _ _ _ _ _ at restore
    rw [set_iff.mp restore]
    rfl

theorem deleted (hdelete : TestedDelete h i k c u) : deleteCheck h i k c = some u := by
  obtain ⟨b,o,erased,node,checked⟩ := hdelete
  rw [deleteCheck,erased]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [node]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [checked]
  cases c <;> rfl

theorem replay (allowed : s.role i ≠ .names) (witness : Probed s i k q d t) :
    q.run s i k = some (d,t) := by
  obtain ⟨helper,o,old,a,b,ready,last,node,own,rfl,_,_,agree,writing,deleting,rfl⟩ := witness
  have writes : (if q.writes then writeCheck s.heap i k old a else some s.heap) = some ready := by
    split <;> rename_i eq
    · exact written (by rwa [ite_eq_left eq] at writing)
    · rw [ite_eq_right eq] at writing
      rw [writing]
  have deletes : (if q.deletes then deleteCheck ready i k b else some ready) = some last := by
    split <;> rename_i eq
    · exact deleted (by rwa [ite_eq_left eq] at deleting)
    · rw [ite_eq_right eq] at deleting
      rw [deleting]
  have core : Flow.Linear.effect (GeneratorMetaComposition.inspect i k q) s =
      some (.data old a false b,{s with heap:=last}) := by
    rw [GeneratorMetaComposition.inspect_eq,node]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [own]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [agree]
    dsimp only [guard,ite_true,pure]
    cases wx : q.writes <;> rw [wx] at writes
    · change some s.heap = some ready at writes
      cases writes
      rw [ite_eq_right (by decide : false ≠ true)]
      cases dx : q.deletes <;> rw [dx] at deletes
      · change some s.heap = some last at deletes
        cases deletes
        rfl
      · change deleteCheck s.heap i k b = some last at deletes
        rw [deletes]
        rfl
    · change writeCheck s.heap i k old a = some ready at writes
      rw [writes]
      dsimp only [ite_true]
      cases dx : q.deletes <;> rw [dx] at deletes
      · change some ready = some last at deletes
        cases deletes
        rfl
      · change deleteCheck ready i k b = some last at deletes
        rw [deletes]
        rfl
  rw [← GeneratorMetaComposition.probe_eq,GeneratorMetaComposition.probe,Flow.Linear.effect]
  have enabled : (s.helpers == .property) = true := by rw [helper]; rfl
  rw [Flow.Linear.insist,ite_eq_left enabled]
  cases role : s.role i <;> first | exact False.elim (allowed role) | exact core

theorem probe_iff (allowed : s.role i ≠ .names) :
    Ends (GeneratorMetaComposition.probe i k q) s d t ↔ Probed s i k q d t := by
  rw [relation,GeneratorMetaComposition.probe_iff]
  exact ⟨probed,replay allowed⟩

end JsProof.JSCert.Registered.GeneratorProbe
