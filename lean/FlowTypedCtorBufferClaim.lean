import FlowTypedCtorBufferGet

/-!
A rejection consumes the exact fault, including exceptions raised
during argument evaluation. Identity, length, and offset observations
require a constructed view and a completed property read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedCtorBufferComposition
open Objects TypedArrays Flow.Linear TypedCtorBuffer
open TypedArrayFamily (Features Factory Visits address)
open TypedArrayStates (bufferId targetId)
open TypedArrays.Region (Fault Constructed)
open TypedRegionComposition (Answer)
open DataViewFlow (Trace)
variable {host : Bool} {s t u : State} {e : Element} {b : Backing} {c : Call}
  {q : Claim} {out : Answer} {x : Check} {xs ys : List Check} {p : TypedCtorBuffer.Program}
  {strict : Bool}


def compare (q : Claim) (out : Answer) : Code State Unit :=
  match q,out with
  | .rejects n,.error f => Flow.Linear.require (f.error = n.cause) (.done ())
  | .length n,.ok w => (getter w .length (TypedArrayBrands.number (w.length.getD 0))).bind fun _ =>
      Flow.Linear.require (w.length = some n) (.done ())
  | .offset x,.ok w => (getter w .byteOffset (TypedArrayBrands.number w.byteOffset)).bind fun _ =>
      Flow.Linear.require (Values.Number.ofNat w.byteOffset = x) (.done ())
  | .buffer,.ok w => getter w .buffer (.object bufferId)
  | _,_ => .blocked "unexpected constructor result"

theorem require_done {a : Prop} [Decidable a] :
    Trace (Flow.Linear.require a (.done ())) s () t ↔ s = t ∧ a := by
  rw [Trace,Flow.VM.execution_iff,require_iff,Flow.Runs.done_iff,and_iff_right rfl,and_comm]

theorem compare_iff (made : Constructed (c.input e b) targetId s (out,t)) :
    Trace (compare q out) t () u ↔ t = u ∧ Satisfied e t q out := by
  cases out with
  | error fault =>
    cases q with
    | rejects => exact require_done
    | _ =>
      constructor
      · intro hit; cases Flow.VM.execution_iff.mp hit
      · rintro ⟨_,bad⟩; cases bad
  | ok w =>
    have live := observable made
    cases q with
    | rejects =>
      constructor
      · intro hit; cases Flow.VM.execution_iff.mp hit
      · rintro ⟨_,bad⟩; cases bad
    | length | offset =>
      rw [compare,Trace,trace_iff,Flow.Linear.sequence]
      first | rw [length_eq live] | rw [offset_eq live]
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [Satisfied,and_iff_left live]
      exact trace_iff.symm.trans require_done
    | buffer =>
      rw [compare,Trace,trace_iff,buffer_eq live,Satisfied,and_iff_left live,Option.some.injEq,
        Prod.mk.injEq,and_iff_right rfl]

end JsProof.Test262.TypedCtorBufferComposition
