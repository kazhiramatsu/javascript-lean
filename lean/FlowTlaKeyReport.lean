import FlowModuleAsyncCode
import Test262ModuleAwaitKeys

/-! A host report uses the ordinary module catch and sequential call
rules. A mismatch reaches the catch before the final empty call. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TlaKeyComposition
open ModuleAwaitKeys (number event result Awaited Suspensions)
open ModuleAwait (Clock)
open Flow (Runs)
open ModuleAsyncComposition (Term compile proceed recover)
open Flow.Linear (effect expansion)

def report (name : String) (ok : Bool) (err : Async.Value) : Term :=
  let outcome := if ok then ModuleAsync.normal else Async.Outcome.rejected err
  let caught := recover (.done outcome) name (compile (.done (some [])))
  proceed caught (fun _ => compile (.done none))

def Notification (name : String) (n : Nat) (ok : Bool) (err : Async.Value)
    (s : ModuleAsync.World) : Prop :=
  Flow.VM.Trace expansion
    (Flow.VM.start (report name ok err) (ModuleAwaitKeys.observation n ok))
    (Flow.VM.start (.done ModuleAsync.normal) s)

theorem notification_iff {name : String} {n : Nat} {ok : Bool} {err : Async.Value}
    {s : ModuleAsync.World} :
    Notification name n ok err s ↔
      ModuleAwaitKeys.deliver name n ok err = some (ModuleAsync.normal,s) := by
  have endCall : ∀ _ : Async.Value, ∀ w,
      effect (compile (.done none)) w = ModuleAsync.run (.done none) w :=
    fun _ => ModuleAsyncComposition.compile_eq _
  rw [Notification,Flow.Linear.trace_iff,report,ModuleAwaitKeys.deliver]
  dsimp only
  rw [ModuleAsyncComposition.proceed_eq (src := fun _ => ModuleAsync.run (.done none)) endCall,
    ModuleAsyncComposition.recover_eq _ _ _ (ModuleAsyncComposition.compile_eq _),effect]

def Reports (n : Nat) (ok : Bool) : Prop :=
  ∀ name err, ∃ s, Notification name n ok err s ∧
    s.assertions = n ∧ s.failures = (if ok then 0 else 1) ∧
      s.reports.reverse = (if ok then [false] else [true,false])

theorem reports_iff {n : Nat} {ok : Bool} : Reports n ok ↔ ModuleAwaitKeys.Reported n ok := by
  constructor
  · intro h name err
    obtain ⟨s,run,obs⟩ := h name err
    exact ⟨s,notification_iff.mp run,obs⟩
  · intro h name err
    obtain ⟨s,run,obs⟩ := h name err
    exact ⟨s,notification_iff.mpr run,obs⟩

end JsProof.Test262.TlaKeyComposition
