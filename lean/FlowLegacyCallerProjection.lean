import FlowLegacyCallerRun

/-!
The original option only observes a normal completion. The VM
also distinguishes the rejected accessor from a pending recursive
call. A resumable pending call makes the same two reads again and
keeps the binding unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LegacyCallerComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ArgumentProbes (activation arg fn invoke)
open LegacyCaller (Host Form Answer Role Receiver parseProgram check)
variable {host : Host} {strict helper : Bool} {p : Script} {s t : World}

def normal : Status × World → Option World
  | (.returned,t) => some t
  | _ => none

theorem projection (host strict p) :
    (effect (run host strict p) (initial p)).bind normal = LegacyCaller.run host strict p := by
  cases strict with
  | true => rw [trace_iff.mp (strict_failure host p),LegacyCaller.strict_stack]; rfl
  | false =>
    cases host with
    | restricted => rw [trace_iff.mp (restricted p),LegacyCaller.restricted_stack]; rfl
    | missing => rw [trace_iff.mp (missing p),LegacyCaller.absent_stack]; rfl
    | active =>
      rw [active,LegacyCaller.direct_stack,LegacyCaller.reenter]
      cases p.supplied <;> rfl

theorem returned_iff :
    Trace (run host strict p) (initial p) .returned t ↔ LegacyCaller.run host strict p = some t := by
  rw [Trace,trace_iff,← projection]
  constructor
  · intro ok;rw [ok];rfl
  · cases effect (run host strict p) (initial p) with
    | none => intro bad;cases bad
    | some pair =>
      obtain ⟨why,s⟩ := pair
      cases why with
      | returned =>
        intro ok
        have eq : some s = some t := ok
        rw [Option.some.inj eq]
      | _ => intro bad;cases bad

theorem repeats {tail : List Role} (inside : s.stack = .outer::tail) (again : p.supplied = false) :
    Trace (enter .active false p) s .pending
      ⟨s.reads + 2,some p.form.receiver,.outer::.inner::.outer::tail,s.called⟩ := by
  rw [Trace,trace_iff,enter_active p s tail inside,again]; rfl

theorem blocked_iff :
    (∃ t, Trace (run .restricted strict p) (initial p) .typeError t) ↔
      LegacyCaller.run .restricted strict p = none := by
  cases strict with
  | false => exact ⟨fun _ => LegacyCaller.restricted_stack p,fun _ => ⟨_,restricted p⟩⟩
  | true => exact ⟨fun _ => LegacyCaller.strict_stack ..,fun _ => ⟨_,strict_failure ..⟩⟩

end JsProof.Test262.LegacyCallerComposition
