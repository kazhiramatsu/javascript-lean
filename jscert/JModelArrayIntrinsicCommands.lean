import JModelArrayIntrinsicHandle
import JModelArrayIntrinsicIncident

/-!
Invoke on the evaluated receiver and retain the completion and its heap.
The invalid flag is checked separately from the exception identity. The
edit instructions reuse the same VM as Object.prototype.toString.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayIntrinsicVM
open Objects Test262
open GeneratorMeta (flag)
open Test262.ObjectTag (World)
open Test262.ObjectTag.TagFlow (Code Answer save saved instruction)
open Test262.ArrayIntrinsic (Expect Invoked Matches Command)
open Flow.Linear (machine require require_iff)
open Flow.ObjectEffect (inspect inspect_iff)
open Flow (Runs)
variable {h t : World} {r : Answer} {a : ArrayIntrinsic.Source} {e : Expect} {x : Command}

def confirm (r : Answer) : Expect → Code Unit
  | .same s => require (r = .normal (.primitive (.text s))) (.done ())
  | .throws test => inspect fun t => ObjectTag.matchesError test t r

theorem confirm_iff : Runs machine (confirm r e) h () t ↔ Matches e (r,h) ∧ h = t := by
  constructor
  · intro done
    cases e with
    | same =>
      obtain ⟨rfl,last⟩ := require_iff.mp done
      exact ⟨.same,(Flow.Runs.done_iff.mp last).2⟩
    | throws =>
      obtain ⟨raised,last⟩ := inspect_iff.mp done
      exact ⟨.throws (ObjectTag.matches_iff.mp raised),last⟩
  · rintro ⟨expected,rfl⟩
    cases expected with
    | same => exact require_iff.mpr ⟨rfl,.done⟩
    | throws raised => exact inspect_iff.mpr ⟨ObjectTag.matches_iff.mpr raised,rfl⟩

def invoke (a : ArrayIntrinsic.Source) (e : Expect) : Code Unit :=
  resolve.bind fun _ =>
  (receiver a).bind fun
    | .object i =>
      (fallback i e).bind fun r =>
      (confirm r e).bind fun _ =>
        inspect fun t => decide (t.extra.invalid = false)
    | _ => .blocked "expected an object receiver"

theorem invoked : Runs machine (invoke a e) h () t ↔
    Runs machine resolve h () h ∧ ∃ i u r,
      Runs machine (receiver a) h (.object i) u ∧
      Run (fallback i e) u (r,t) ∧ Matches e (r,t) ∧ t.extra.invalid = false := by
  rw [invoke,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,u,reads,rest⟩
    obtain ⟨_,_,_,rfl⟩ := resolved.mp reads
    obtain ⟨value,before,arg,next⟩ := Flow.Runs.bind_iff.mp rest
    cases value with
    | object i =>
      obtain ⟨r,after,ran,last⟩ := Flow.Runs.bind_iff.mp next
      obtain ⟨⟨⟩,_,check,valid⟩ := Flow.Runs.bind_iff.mp last
      obtain ⟨seen,rfl⟩ := confirm_iff.mp check
      obtain ⟨pass,rfl⟩ := inspect_iff.mp valid
      exact ⟨reads,i,before,r,arg,Flow.VM.execution_iff.mpr ran,seen,of_decide_eq_true pass⟩
    | _ => cases next
  · rintro ⟨reads,i,before,r,arg,ran,seen,pass⟩
    exact ⟨(),h,reads,Flow.Runs.bind_iff.mpr ⟨.object i,before,arg,
      Flow.Runs.bind_iff.mpr ⟨r,t,Flow.VM.execution_iff.mp ran,
      Flow.Runs.bind_iff.mpr ⟨(),t,confirm_iff.mpr ⟨seen,rfl⟩,
        inspect_iff.mpr ⟨decide_eq_true pass,rfl⟩⟩⟩⟩⟩

theorem invoke_iff : Runs machine (invoke a e) h () t ↔ Invoked h a e t := by
  rw [invoked,resolved]
  constructor
  · rintro ⟨⟨method,call,absent,_⟩,i,u,r,arg,ran,seen,valid⟩
    obtain ⟨result,cause⟩ := fallback_iff.mp ran
    exact ⟨method,call,absent,⟨i,u,r,receiver_iff.mp arg,result,seen,cause⟩,valid⟩
  · rintro ⟨method,call,absent,⟨i,u,r,arg,result,seen,cause⟩,valid⟩
    exact ⟨⟨method,call,absent,rfl⟩,i,u,r,receiver_iff.mpr arg,
      fallback_iff.mpr ⟨result,cause⟩,seen,valid⟩

def command : Command → Code Unit
  | .start => setup
  | .arm => save "revokeOnGet" (flag true)
  | .edit e => instruction e.command
  | .invoke a e => invoke a e

theorem command_iff : Runs machine (command x) h () t ↔ ArrayIntrinsic.Step h x t := by
  cases x with
  | start => exact setup_iff
  | arm => exact Flow.Linear.Commands.exact_run (saved "revokeOnGet" (flag true) false h)
  | edit e =>
    exact Flow.VM.execution_iff.symm.trans (ObjectTag.TagFlow.stepped (c:=e.command))
  | invoke => exact invoke_iff

theorem failure (ran : Runs machine (command (.invoke a (.throws false))) h () t) :
    Runs machine resolve h () h ∧ ∃ i u,
      Runs machine (receiver a) h (.object i) u ∧
      Incident u i t ∧ t.extra.invalid = false := by
  obtain ⟨names,i,u,_,arg,dispatch,_,valid⟩ := invoked.mp ran
  exact ⟨names,i,u,arg,(incident dispatch).2,valid⟩

end JsProof.JSCert.Registered.ArrayIntrinsicVM
