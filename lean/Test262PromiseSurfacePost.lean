import Test262PromiseSurfaceRun

/-!
Postconditions cover every claim and all heap slots. The withResolvers helpers delete three own fields while preserving all other object slots, in particular the two previously published functions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseSurface
open GeneratorMeta (key)
open Objects (ObjectId Key)

structure File.Post (f : File) (helper : Helpers) (o : Answer) : Prop where
  required : f.required = helper
  installed : o.before.world.helpers = helper
  observed : f.hasTest = true
  queried : ∀ c ∈ f.checks, c.holds o.before = true
  pending : o.final.memory.tasks.queue = []
  handled : o.final.memory.tasks.unhandled = []
  sameMemory : o.final.memory = o.before.memory
  fields : ∀ i k, slot o.after i k =
    if f.probes.any (Probe.atKey o.before i k) then none else slot o.before.world.heap i k
  affected : ∀ i k, f.probes.any (Probe.atKey o.before i k) = true →
    ∃ d, slot o.before.world.heap i k = some d

theorem File.Execution.post {f helper o} (run : File.Execution f helper o) :
    f.Post helper o := by
  have ok := run.accepted
  rw [File.accepts,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,every] at ok
  obtain ⟨⟨⟨⟨⟨⟨required,installed⟩,test⟩,_⟩,checks⟩,queue⟩,handled⟩ := ok
  exact ⟨of_decide_eq_true required,of_decide_eq_true installed,test,checks,
    empty _ queue,empty _ handled,rfl,run.effects.lookup,run.effects.present⟩

def resultChecks (x y z : Spec) : List Probe :=
  [.data .record (key "promise") x,.data .record (fieldName false) y,
   .data .record (fieldName true) z]

theorem published_clean {p : Pending} {x y z : Spec} {t : GeneratorMeta.Store}
    (steps : Steps p.bundle p.publish.2.heap (resultChecks x y z) t) :
    slot t p.publish.1 (key "promise") = none ∧
    slot t p.publish.1 (fieldName false) = none ∧
    slot t p.publish.1 (fieldName true) = none := by
  have all : ∀ k, (resultChecks x y z).any (Probe.atKey p.bundle p.publish.1 k) = true →
      slot t p.publish.1 k = none := by
    intro k h
    rw [steps.lookup,ite_eq_left h]
  have hit : ∀ k a, Probe.atKey p.bundle p.publish.1 k (.data .record k a) = true :=
    fun _ _ => decide_eq_true rfl
  constructor
  · apply all
    rw [resultChecks,List.any_cons,hit]
    rfl
  constructor
  · apply all
    rw [resultChecks,List.any_cons,List.any_cons,hit,Bool.true_or,Bool.or_true]
  · apply all
    rw [resultChecks,List.any_cons,List.any_cons,List.any_cons,hit,Bool.true_or,
      Bool.or_true,Bool.or_true]

theorem untouched_saved_callbacks {p : Pending} {x y z : Spec} {t : GeneratorMeta.Store}
    (steps : Steps p.bundle p.publish.2.heap (resultChecks x y z) t)
    {i : ObjectId} (other : i ≠ p.publish.1) (k : Key) :
    slot t i k = slot p.publish.2.heap i k := by
  have miss : ∀ key a, Probe.atKey p.bundle i k (.data .record key a) = false := by
    intro key a
    apply decide_eq_false
    intro e
    exact other (congrArg Prod.fst (Option.some.inj
      (show some (p.publish.1,key) = some (i,k) from e))).symm
  rw [steps.lookup,resultChecks,List.any_cons,List.any_cons,List.any_cons,miss,miss,miss]
  rfl

end JsProof.Test262.PromiseSurface
