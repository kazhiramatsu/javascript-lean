import JModelModuleCoerceChecks
import JModelModuleAwaitObject
import JModelModuleFailureNotice

/-!
Both awaited imports execute on the same evolving batch. Only after
the second namespace has arrived can the assertions and terminal
asyncTest notification run. Keep the actual final import table in the
reported end state and the final VM state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.CoerceClient
open Test262 Test262.DynamicCoerce
open DynamicActiveComposition (Code)
open Flow (Runs)
open Flow.Linear (machine isolate)
variable {p : DynamicCoerce.Program} {a b : View} {l r : Bool} {u : EndState}

def program (p : DynamicCoerce.Program) (a b : View) (l r : Bool) : Code Unit EndState :=
  (AwaitObject.pair p.firstPath p.secondPath l r).bind fun _ =>
    (CoerceChecks.allFour p a b).bind fun effects =>
      (isolate {} FailureNotice.finish).bind fun (calls,tasks) =>
        .read fun (_,imports) => .done ⟨.scalar .undef,imports,effects,calls,tasks⟩

def Ran (p : DynamicCoerce.Program) (a b : View) (l r : Bool) (u : EndState) :=
  Runs machine (program p a b l r) ((),{}) u ((),u.imports)

theorem stages_iff : Ran p a b l r u ↔
    u.result = .scalar .undef ∧
    Runs machine (AwaitObject.pair p.firstPath p.secondPath l r) ((),{}) () ((),u.imports) ∧
    Runs machine (CoerceChecks.allFour p a b) () u.effects () ∧
    Runs machine FailureNotice.finish {} u.done u.tasks := by
  constructor
  · intro ran
    obtain ⟨_,⟨_,imports⟩,pair,ran⟩ := Runs.bind_iff.mp ran
    obtain ⟨logs,w,audit,ran⟩ := Runs.bind_iff.mp ran
    obtain ⟨⟨calls,tasks⟩,v,notice,ran⟩ := Runs.bind_iff.mp ran
    obtain ⟨checks,rfl⟩ := CoerceChecks.allFour_iff.mp audit
    obtain ⟨done,rfl⟩ := Flow.Linear.isolate_iff.mp notice
    dsimp only at ran
    rw [Runs.read_iff] at ran
    dsimp only at ran
    rw [Runs.done_iff] at ran
    cases ran.1
    exact ⟨rfl,pair,CoerceChecks.allFour_iff.mpr ⟨checks,rfl⟩,done⟩
  · rintro ⟨result,pair,audit,notify⟩
    refine Runs.bind_iff.mpr ⟨_,_,pair,?_⟩
    refine Runs.bind_iff.mpr ⟨u.effects,((),u.imports),CoerceChecks.allFour_iff.mpr
      ⟨(CoerceChecks.allFour_iff.mp audit).1,rfl⟩,?_⟩
    refine Runs.bind_iff.mpr ⟨(u.done,u.tasks),((),u.imports),
      Flow.Linear.isolate_iff.mpr ⟨notify,rfl⟩,?_⟩
    rw [Runs.read_iff,Runs.done_iff]
    exact ⟨by rw [← result],rfl⟩

theorem ran_iff : Ran p a b l r u ↔ client p a b l r = some u := by
  rw [stages_iff,AwaitObject.pair_iff,and_iff_left rfl,CoerceChecks.allFour_iff,and_iff_left rfl,
    FailureNotice.finish_iff,client]
  constructor
  · rintro ⟨res,⟨mid,first,second⟩,checks,done⟩
    refine Objects.Assign.bind_some_iff.mpr ⟨_,first,Objects.Assign.bind_some_iff.mpr
      ⟨_,second,Objects.Assign.bind_some_iff.mpr ⟨_,checks,Objects.Assign.bind_some_iff.mpr
        ⟨_,done,?_⟩⟩⟩⟩
    rw [← res]
    rfl
  · intro ran
    obtain ⟨mid,first,ran⟩ := Objects.Assign.bind_some_iff.mp ran
    obtain ⟨last,second,ran⟩ := Objects.Assign.bind_some_iff.mp ran
    obtain ⟨events,checks,ran⟩ := Objects.Assign.bind_some_iff.mp ran
    obtain ⟨⟨calls,tasks⟩,done,ran⟩ := Objects.Assign.bind_some_iff.mp ran
    cases ran
    exact ⟨rfl,⟨mid,first,second⟩,checks,done⟩

theorem finished_iff (ran : Ran p a b l r u) :
    Finished p l r u ↔ u.effects = logs := by
  constructor
  · intro finished; exact finished.effects
  · intro events
    obtain ⟨res,seq,_,done⟩ := stages_iff.mp ran
    obtain ⟨empty,lookup,quiet,idle⟩ := FailureNotice.notified done
    exact ⟨res,AwaitObject.serial DynamicAwaitLiteral.start seq,events,empty,quiet,idle,lookup⟩

theorem methods (ran : Ran p a b l r u) (ok : u.effects = logs) :
    Observed a .string p.left ∧ Observed b .number p.right := by
  have audit := (stages_iff.mp ran).2.2.1
  rw [ok] at audit
  exact CoerceChecks.observed_iff.mp audit

end JsProof.JSCert.Registered.CoerceClient
