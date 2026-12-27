import Test262ModuleImportSpaceJobs

/-!
The namespace is delivered only after successful evaluation. A
witness contains a complete module run, a continuation that reached
an actual assertion, and notification from the very capability that
received this continuation's result. There is at most one witness value.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleImportSpace
open Values

open Objects
open ModuleTree (allowed)

structure Evidence where
  after : ModuleNamespace.World
  report : Report
  passed : Bool
  deriving Repr

def evaluate (r : Request) : Option Evidence := do
  let before ← r.prefixState
  let graph ← r.load
  guard r.noThen
  let worker ← reach (observer r.program.frame)
  let s ← r.enter before graph
  let (after,passed) ← execute r s r.program.body
  guard (decide (0 < after.checks))
  let done_ ← report worker passed
  return ⟨after,done_,passed⟩

structure Executes (r : Request) (out : Evidence) : Prop where
  notThenable : ModuleNamespace.has r.db r.program.specifier (.name "then") = some false
  continuation : ∃ before graph s, r.prefixState = some before ∧
    ModuleEffects.Evaluated ModuleNamespace.model r.deps r.program.specifier graph ∧
    r.enter before graph = some s ∧
    execute r s r.program.body = some (out.after,out.passed)
  observed : 0 < out.after.checks
  scheduled : settled r.program.frame out.passed = some out.report
  finalState : Protocol out.passed out.report

theorem executed {r out} (h : evaluate r = some out) : Executes r out := by
  unfold evaluate at h
  obtain ⟨before,prepared,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨graph,linked,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨_,absent,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨worker,ready,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨s,entered,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨⟨after,passed⟩,result,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨_,positive,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨done_,notified_,h⟩ := Assign.bind_some_iff.mp h
  cases h
  have run : settled r.program.frame passed = some done_ :=
    Assign.bind_some_iff.mpr ⟨worker,ready,notified_⟩
  exact ⟨no_then (allowed absent),⟨before,graph,s,prepared,loaded linked,entered,result⟩,
    of_decide_eq_true (allowed positive),run,notified run⟩

theorem Executes.unique {r a b} (x : Executes r a) (y : Executes r b) : a = b := by
  obtain ⟨p,w,s,prep,graph,enter,run⟩ := x.continuation
  obtain ⟨q,v,t,prep',graph',enter',run'⟩ := y.continuation
  cases ModuleEffects.Evaluated.unique ModuleNamespace.model graph graph'
  cases Option.some.inj (prep.symm.trans prep')
  cases Option.some.inj (enter.symm.trans enter')
  have eq := Option.some.inj (run.symm.trans run')
  obtain ⟨a1,a2,a3⟩ := a
  obtain ⟨b1,b2,b3⟩ := b
  cases eq
  cases Option.some.inj (x.scheduled.symm.trans y.scheduled)
  rfl

end JsProof.Test262.ModuleImportSpace
