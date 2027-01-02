import FlowTypedImmutablePause
import FlowTypedImmutableAccess

/-! Validate the result on the heap produced by the constructor. The
locked path exits before the first poll, mapping call or byte store. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.TypedPause
open Objects (Heap)
open Objects.TypedArrays.Static (Ops Frame Context Route)
open Objects.TypedArrays.Immutable (Protection)
open Objects.TypedArrays.Immutable.Machine (Pending Reaches active Ends)
open TypedSequence (Port Models tick tick_iff)
open Linear (Code machine effect)
variable {S : Type} {ctx : Context} {h t : Heap S} {p q : Frame}
  {ops : Ops S} {port : Port S} {out : Pending S} {lock : Heap S → Protection}
open Objects.TypedArrays.Static (inspected)
open Objects.TypedArrays.Immutable.Machine (next)

def resume (ops : Ops S) (lock : Heap S → Protection) (out : Pending S) : Code (Heap S) Frame :=
  (TypedLocks.inspect ⟨ops.slots,ops.load,lock⟩ .write out.value).bind fun
    | .valid w => .done <| match inspected out.route.size (.normal w) with
      | .normal v => .poll v.id 0 out.route
      | .typeError => .stop .validate .typeError
      | .throwValue e => .stop .validate (.throwValue e)
    | _ => .done (.stop .validate .typeError)

theorem resumed : Runs machine (resume ops lock out) h q t ↔
    next ops (lock h) h out.route out.value = q ∧ h = t := by
  rw [Linear.runs_iff,resume,Linear.sequence,TypedLocks.inspect_effect,next]
  dsimp only [Option.bind_eq_bind,Option.bind]
  cases Objects.TypedArrays.Immutable.check (ops.slots h) (ops.load h) (lock h) .write out.value <;>
    exact Option.some.injEq _ _ |>.to_iff.trans (Prod.mk.injEq _ _ _ _).to_iff

def run (port : Port S) (ctx : Context) (ops : Ops S) (lock : Heap S → Protection) (n : Nat) :=
  (pause port ctx ops n .start).bind (resume ops lock)

theorem ends_iff (ok : Models port ops) :
    (∃ n, VM.Trace Linear.expansion (VM.start (run port ctx ops lock n) h)
      (VM.start (.done q) t)) ↔ Ends ctx ops lock h t q := by
  constructor
  · rintro ⟨n,trace⟩
    obtain ⟨out,u,first,rest⟩ := Runs.bind_iff.mp (VM.execution_iff.mp trace)
    obtain ⟨reach,rfl⟩ := pause_sound ok first
    obtain ⟨eq,rfl⟩ := resumed.mp rest
    exact ⟨out,reach,rfl,eq⟩
  · rintro ⟨out,reach,rfl,eq⟩
    obtain ⟨n,first⟩ := pause_complete ok reach
    exact ⟨n,VM.execution_iff.mpr (Runs.bind_iff.mpr
      ⟨out,out.heap,first,resumed.mpr ⟨eq,rfl⟩⟩)⟩

end JsProof.Flow.TypedPause
