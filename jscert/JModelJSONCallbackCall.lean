import JModelJSONCommands
import Test262JSONCallback

/-!
Evaluate operands in a closure world, run stringify on its live heap
and write the heap back without replacing the closure table. This also
covers abrupt outcomes, including a caught harness exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONCallbackCall
open Test262 JSONCallback Objects
open Values (Text)
open GeneratorMeta (V)
open AsyncMachine (Ends)
open Flow.Linear (Code isolate)

def read (x : JSONCallback.Expr) : Code World V :=
  .action (fun w => evaluate w x) "unknown closure"

def dispatch (v r : V) : Code World (Objects.Completion (Option Text)) :=
  .read fun w =>
    (isolate w.heap (JSONSetupPlan.run (ops w.table w.heap) 64 0 v r .undef)).bind fun out =>
      .write {w with heap := out.2} (.done out.1)

def invoke (a : JSONCallback.Invocation) :=
  (read a.value).bind fun v => (read a.replacer).bind fun r => dispatch v r

theorem read_iff {w x v t} : Ends (read x) w v t ↔ evaluate w x = some (v,t) :=
  ImmutableMachine.action

theorem dispatched {w v r answer t} :
    Ends (dispatch v r) w answer t ↔
      ∃ h, JSONSetup.Run (ops w.table w.heap) 64 0 w.heap v r .undef (answer,h) ∧
        t = {w with heap := h} := by
  rw [AsyncMachine.relation,dispatch,Flow.Runs.read_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨c,h⟩,u,step,done⟩
    obtain ⟨go,rfl⟩ := Flow.Linear.isolate_iff.mp step
    rw [Flow.Runs.write_iff,Flow.Runs.done_iff] at done
    obtain ⟨rfl,rfl⟩ := done
    exact ⟨h,JSONSetupPlan.run_iff.mp (AsyncMachine.relation.mpr go),rfl⟩
  · rintro ⟨h,go,rfl⟩
    exact ⟨(answer,h),w,Flow.Linear.isolate_iff.mpr
      ⟨AsyncMachine.relation.mp (JSONSetupPlan.run_iff.mpr go),rfl⟩,.write .done⟩

theorem table {w v r answer t} (ok : Ends (dispatch v r) w answer t) : t.table = w.table := by
  obtain ⟨_,_,rfl⟩ := dispatched.mp ok
  rfl

theorem called {w a answer t} : Ends (invoke a) w answer t ↔ Called w a (answer,t) := by
  rw [invoke,AsyncMachine.bind]
  constructor
  · rintro ⟨v,s,readV,rest⟩
    obtain ⟨r,u,readR,run⟩ := AsyncMachine.bind.mp rest
    obtain ⟨h,trace,rfl⟩ := dispatched.mp run
    exact ⟨v,s,r,u,answer,h,read_iff.mp readV,read_iff.mp readR,trace,rfl⟩
  · rintro ⟨v,s,r,u,c,h,readV,readR,trace,eq⟩
    cases eq
    exact ⟨v,s,read_iff.mpr readV,
      AsyncMachine.bind.mpr ⟨r,u,read_iff.mpr readR,dispatched.mpr ⟨h,trace,rfl⟩⟩⟩

end JsProof.JSCert.Registered.JSONCallbackCall
