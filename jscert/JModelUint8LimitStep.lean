import JModelUint8DecodeFile
import Test262Uint8Limit

/-!
Feed the next command the bytes actually returned by the decoder,
including the committed prefix when the returned result is a syntax
error. The expected image is used only in the assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.Uint8LimitStep
open Test262 Objects Objects.Uint8Text Test262.Uint8Store
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open Test262.Uint8Limit
open Uint8DecodeEntry (separate separate_iff)
variable {xs ys : List Nat} {cmd : Uint8Limit.Command} {out : Output}

def image : Output → Option (List Nat)
  | .stored b _ | .syntax (some b) => some b.view
  | _ => none

theorem image_eq (call : Uint8Decode.Called (cmd.request xs) out)
    (seen : Observed (cmd.claim xs) out) : image out = some (cmd.post xs) := by
  obtain ⟨_,_,r,_,_,delivered⟩ := call
  change Uint8Decode.Delivered r (some (.full (cmd.pre xs))) out at delivered
  cases delivered with
  | stored done =>
    rw [observed_image cmd xs _ seen done]
    cases done.finish <;> rfl

def finish (claim : Claim) (out : Output) : Code (List Nat) Unit :=
  Flow.Linear.insist (claim.check out) (ImmutableMachine.put fun _ => image out)

def step (cmd : Uint8Limit.Command) : Code (List Nat) Unit :=
  .read fun xs =>
    (separate [] (Uint8DecodeFile.program (cmd.request xs))).bind fun pair =>
      finish (cmd.claim xs) pair.1

theorem done_iff {c : Claim} :
    Ends (finish c out) xs () ys ↔ Observed c out ∧ image out = some ys := by
  rw [finish,AsyncMachine.checked,ImmutableMachine.update,observed_iff]

theorem at_start :
    Ends (step cmd) xs () ys ↔
      ∃ out, Uint8Decode.Called (cmd.request xs) out ∧ Observed (cmd.claim xs) out ∧
        image out = some ys := by
  have read : ∀ k : List Nat → Code (List Nat) Unit,
      Ends (.read k) xs () ys ↔ Ends (k xs) xs () ys := by
    intro k
    rw [AsyncMachine.relation,Flow.Linear.runs_iff,AsyncMachine.relation,
      Flow.Linear.runs_iff,effect]
  rw [step,read,AsyncMachine.bind]
  constructor
  · rintro ⟨⟨v,log⟩,u,ran,done⟩
    obtain ⟨op,rfl⟩ := separate_iff.mp ran
    exact ⟨v,(Uint8DecodeFile.models.mp op).1,done_iff.mp done⟩
  · rintro ⟨v,called,done⟩
    exact ⟨(v,[]),xs,separate_iff.mpr ⟨Uint8DecodeFile.models.mpr ⟨called,rfl⟩,rfl⟩,
      done_iff.mpr done⟩

theorem step_iff : Ends (step cmd) xs () ys ↔ Checked cmd xs ∧ cmd.post xs = ys := by
  rw [at_start]
  constructor
  · rintro ⟨v,call,seen,actual⟩
    exact ⟨⟨v,call,seen⟩,Option.some.inj ((image_eq call seen).symm.trans actual)⟩
  · rintro ⟨⟨v,call,seen⟩,rfl⟩
    exact ⟨v,call,seen,image_eq call seen⟩

end JsProof.JSCert.Registered.Uint8LimitStep
