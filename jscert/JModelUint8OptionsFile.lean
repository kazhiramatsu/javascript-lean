import JModelUint8DecodeFile
import Test262Uint8Options

/-!
Two wrong kinds of option values must refuse with the initial heap.
Accepted accessors leave a one-element call log, select the decoder
configuration, and account for the claimed output.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.Uint8OptionsFile
open Test262 Objects Objects.Uint8Text Test262.Uint8Store
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open Uint8Options (Refusal Slot Allowed)
open Uint8DecodeEntry (prepare)
variable {b : Refusal} {a : Allowed} {k : Slot} {p : Uint8Options.Program}

def Rejected (b : Refusal) (k : Slot) :=
  let q := k.request b.target b.input b.value
  Ready q.window ∧ q.input.length < 2^53 ∧
  Ends (prepare q) q.initial .typeError q.initial ∧
  Ends (Uint8Fields.both q.method q.env.call 1 0) q.initial .typeError q.initial

theorem rejected_iff : Rejected b k ↔ b.Outcome k :=
  and_congr Iff.rfl (and_congr Iff.rfl (and_congr Uint8Gate.prepared Uint8Fields.reads))

def Logged (a : Allowed) (k : Slot) :=
  let q := (a.probe k).input
  a.accesses = 1 ∧ ∃ out, Ends (Uint8DecodeFile.program q) [] out [] ∧ Observed a.claim out

theorem logged_iff : Logged a k ↔ a.Outcome k := by
  constructor
  · rintro ⟨calls,out,done,check⟩
    exact ⟨calls,out,(Uint8DecodeFile.models.mp done).1,check⟩
  · rintro ⟨calls,out,done,check⟩
    exact ⟨calls,out,Uint8DecodeFile.models.mpr ⟨done,rfl⟩,check⟩

theorem once (ok : Logged a k) :
    let q := (a.probe k).input
    ∃ c h, Ends (prepare q) q.initial (.normal ⟨c,q.view⟩) h ∧
      h.extra = Uint8Encode.Memory.mk q.data [k.index] := by
  obtain ⟨c,h,done,log⟩ := (logged_iff.mp ok).effect
  exact ⟨c,h,Uint8Gate.prepared.mpr done,log⟩

def Evidence (p : Uint8Options.Program) :=
  Rejected p.boxedA .alphabet ∧ Rejected p.boxedB .last ∧
  Rejected p.poisonA .alphabet ∧ Rejected p.poisonB .last ∧
  p.seenA = 0 ∧ p.seenB = 0 ∧ Logged p.alphabet .alphabet ∧ Logged p.handling .last

theorem evidence_iff : Evidence p ↔ Uint8Options.Runs p := by
  rw [Evidence,rejected_iff,rejected_iff,rejected_iff,rejected_iff,logged_iff,logged_iff]; rfl

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {strict : Bool} {src : String} :
    Uint8Options.Pass strict src ↔ Accepted sys s Uint8Options.lex Uint8Options.parse
      strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,p,l,r,h⟩ => ⟨ts,p,l,r,evidence_iff.mpr h⟩,
    fun ⟨ts,p,l,r,h⟩ => ⟨ts,p,l,r,evidence_iff.mp h⟩⟩

end JsProof.JSCert.Registered.Uint8OptionsFile
