import JModelUint8EncodeProbe
import JModelUint8Delivery

/-!
Close the encoder traces over the script probes. The final mutation
has a concrete byte transition and an encoding of the updated byte.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.Uint8EncodeFile
open Test262 Objects Objects.Uint8Text Test262.Uint8Encode
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open Values (Text)
open Uint8EncodeProbe (Trial trial_iff initialState)
open Uint8EncodeBlocks (emit)
variable {p : Uint8Encode.Program} {ps : List Uint8Encode.Probe}

def Sequence : List Uint8Encode.Probe → Prop
  | [] => True
  | q :: qs => Trial q ∧ Sequence qs

theorem sequence_iff : Sequence ps ↔ Executed ps := by
  induction ps with
  | nil => exact ⟨fun _ => .nil,fun _ => trivial⟩
  | cons p ps ih =>
    rw [Sequence,trial_iff,ih]
    exact ⟨fun ⟨q,r⟩ => .next q r,fun h => by cases h with | next q r => exact ⟨q,r⟩⟩

def Evidence (p : Uint8Encode.Program) := Guarded p ∧ Sequence p.probes

theorem evidence_iff : Evidence p ↔ Uint8Encode.Runs p :=
  and_congr_right fun _ => sequence_iff

theorem mutation {q : Uint8Encode.Effects} (ok : Evidence (.effects q)) (id : Nat) :
    q.inspected = q.changed ∧
    (∃ h t, Uint8Delivery.Update (.full [q.initial]) ⟨0,[q.inspected],false⟩ id h t) ∧
    ∃ (c : Uint8Guard.Config) (h : Heap Uint8Encode.Memory),
      Ends (Uint8EncodeProbe.enter q.last) (initialState q.last)
        (.normal ⟨c,some (witness [q.inspected])⟩) h ∧
      h.extra = Uint8Encode.Memory.mk [q.inspected] [2] ∧
      Ends (emit (url c) c.omitPadding [q.inspected]) h q.finalText h := by
  have done := evidence_iff.mp ok
  obtain ⟨eq,⟨pre,post,copy⟩,c,h,read,wrote,text⟩ := done.mutation id
  have observed : Recorded q.last :=
    done.2.each (.tail _ (.tail _ (.tail _ (.head _))))
  have bytes : Octets [q.inspected] := valid_bytes observed.2.1
  exact ⟨eq,⟨pre,post,Uint8Delivery.update_iff.mpr copy⟩,c,h,
    Uint8Gate.prepared.mpr read,wrote,(Uint8EncodeBlocks.exact_iff bytes).mpr ⟨text,rfl⟩⟩

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {strict : Bool} {src : String} :
    Uint8Encode.Pass strict src ↔ Accepted sys s Uint8Encode.lex Uint8Encode.parse
      strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,p,l,r,h⟩ => ⟨ts,p,l,r,evidence_iff.mpr h⟩,
    fun ⟨ts,p,l,r,h⟩ => ⟨ts,p,l,r,evidence_iff.mp h⟩⟩

end JsProof.JSCert.Registered.Uint8EncodeFile
