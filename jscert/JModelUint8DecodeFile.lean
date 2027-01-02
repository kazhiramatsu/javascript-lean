import JModelUint8DecodeScan
import JModelUint8SuiteFile
import JModelUint8Delivery

/-!
Bind option preparation to the decoder, then to allocation or a
capacity-limited update. The output log preserves the sequence of
script observations. Error does not imply rollback of completed bytes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.Uint8DecodeFile
open Test262 Objects Objects.Uint8Text Test262.Uint8Store
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open Uint8Suite (Log)
open Uint8Decode (mode cap)
variable {q : Uint8Decode.Request} {s t : Log} {after : Target} {report : Report}

def deliver (dst : Option Target) (r : Decoded) : Code Log Output :=
  match dst with
  | none => Uint8Delivery.allocate r
  | some b => if ready b then Uint8Delivery.store b r else .blocked "invalid destination"

theorem deliver_eq (dst : Option Target) (r : Decoded) :
    effect (deliver dst r) s = (Uint8Decode.deliver r dst).map fun out => (out,s) := by
  cases dst with
  | none => exact Uint8Delivery.allocate_eq s
  | some b =>
    rw [deliver,Uint8Decode.deliver]
    cases ready b with
    | false => rfl
    | true => exact Uint8Delivery.store_eq s

def program (q : Uint8Decode.Request) : Code Log Output :=
  if q.input.length < 2^53 then
    (Uint8DecodeEntry.setup q).bind fun c =>
      (Uint8DecodeScan.decode (Uint8Encode.url c) (mode c) q.input (cap q.target)).bind (deliver q.target)
  else .blocked "input size"

theorem program_eq (q : Uint8Decode.Request) (s : Log) :
    effect (program q) s = (Uint8Decode.run q).map (fun out => (out,s)) := by
  rw [program,Uint8Decode.run]
  by_cases small : q.input.length < 2^53
  · rw [ite_eq_left small,ite_eq_left small,Flow.Linear.sequence,Uint8DecodeEntry.setup_eq]
    cases Uint8Decode.setup q with
    | none => rfl
    | some c =>
      simp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
      rw [Flow.Linear.sequence,Uint8DecodeScan.decode,Uint8DecodeScan.scan_eq]
      exact deliver_eq _ _
  · rw [ite_eq_right small,ite_eq_right small]; rfl

theorem models : Uint8Suite.Implements program Uint8Decode.Called :=
  Uint8SuiteFile.models program_eq Uint8Decode.call_iff

theorem prefix_error (failed : Ends (program q) s (.syntax (some after)) t) :
    ∃ b c r, q.target = some b ∧ Uint8Decode.Accepted q c ∧
      Ends (Uint8DecodeScan.decode (Uint8Encode.url c) (mode c) q.input (cap q.target)) s r s ∧
      r.syntaxError = true ∧ after = b.put r.bytes ∧
      ∀ id, ∃ h u, Uint8Delivery.Update b r id h u := by
  obtain ⟨b,c,r,dst,opts,ran,bad,same,writes⟩ := (models.mp failed).1.abrupt
  refine ⟨b,c,r,dst,opts,Uint8DecodeScan.decode_iff.mpr ⟨ran,rfl⟩,bad,same,fun id => ?_⟩
  obtain ⟨h,u,copy⟩ := writes id
  exact ⟨h,u,Uint8Delivery.update_iff.mpr copy⟩

theorem counts (ok : Ends (program q) s (.stored after report) t) :
    ∃ b c r, q.target = some b ∧ Uint8Decode.Accepted q c ∧
      Ends (Uint8DecodeScan.decode (Uint8Encode.url c) (mode c) q.input (cap q.target)) s r s ∧
      r.syntaxError = false ∧ after = b.put r.bytes ∧ report = ⟨r.read,r.written⟩ ∧
      report.read ≤ q.input.length ∧ report.written ≤ b.view.length ∧
      after.view.length = b.view.length ∧ after.bytes.length = b.bytes.length := by
  obtain ⟨b,c,r,dst,opts,ran,rest⟩ := (models.mp ok).1.success
  exact ⟨b,c,r,dst,opts,Uint8DecodeScan.decode_iff.mpr ⟨ran,rfl⟩,rest⟩

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {array strict : Bool} {src : String} :
    Uint8Decode.Pass array strict src ↔ Accepted sys s Uint8Decode.lex Uint8Decode.parse strict src
      (Uint8SuiteFile.Evidence program array) :=
  Uint8SuiteFile.file models

end JsProof.JSCert.Registered.Uint8DecodeFile
