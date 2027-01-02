import JModelUint8HexScan
import JModelUint8SuiteFile

/-!
Decode into new and existing arrays, or encode a view. An odd-length
input reaches syntax failure without touching the existing bytes.
Other failures may already have changed the destination.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.Uint8HexFile
open Test262 Objects Objects.Uint8Text Test262.Uint8Store
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open Uint8Hex (Request)
open Uint8HexScan (decode encode decode_eq encode_eq)
open Uint8Delivery (store allocate store_eq allocate_eq Update)
open Uint8Suite (Log)

def program : Uint8Suite.Method Request
  | .fromHex text =>
    if text.length < 2^53 then (Uint8HexScan.decode text (2^53-1)).bind allocate
    else .blocked "input size"
  | .setFromHex b text =>
    if text.length < 2^53 ∧ ready b = true then (Uint8HexScan.decode text b.view.length).bind (store b)
    else .blocked "invalid view or input size"
  | .toHex b =>
    if ready b = true ∧ 2*b.view.length < 2^53 then
      (encode b.view).bind fun s => .done (.string s)
    else .blocked "invalid view or output size"

theorem program_eq (q : Request) (s : Log) :
    effect (program q) s = (Uint8Hex.run q).map (fun out => (out,s)) := by
  cases q with
  | fromHex text =>
    rw [program,Uint8Hex.run]
    by_cases fit : text.length < 2^53
    · rw [ite_eq_left fit,ite_eq_left fit,Flow.Linear.sequence,decode_eq]
      exact allocate_eq _
    · rw [ite_eq_right fit,ite_eq_right fit]; rfl
  | setFromHex b text =>
    rw [program,Uint8Hex.run]
    by_cases fit : text.length < 2^53 ∧ ready b = true
    · rw [ite_eq_left fit,ite_eq_left fit,Flow.Linear.sequence,decode_eq]
      exact store_eq _
    · rw [ite_eq_right fit,ite_eq_right fit]; rfl
  | toHex b =>
    rw [program,Uint8Hex.run]
    by_cases fit : ready b = true ∧ 2*b.view.length < 2^53
    · rw [ite_eq_left fit,ite_eq_left fit,Flow.Linear.sequence,encode_eq]; rfl
    · rw [ite_eq_right fit,ite_eq_right fit]; rfl

theorem models : Uint8Suite.Implements program Uint8Hex.Called :=
  Uint8SuiteFile.models program_eq Uint8Hex.call_iff

theorem prefix_error {b after : Target} {input : Values.Text} {s t : Log}
    (failed : Ends (program (.setFromHex b input)) s (.syntax (some after)) t) :
    ∃ r, Hex.Decodes input b.view.length r ∧ r.syntaxError = true ∧
      after = b.put r.bytes ∧ ∀ id, ∃ h u, Update b r id h u := by
  cases (models.mp failed).1 with
  | store _ decoded copied => exact ⟨_,decoded,Uint8Delivery.abrupt copied⟩

theorem odd {b : Target} {text : Values.Text} (s : Log)
    (ok : Ready b) (small : text.length < 2^53) (miss : text.length % 2 ≠ 0) :
    Ends (program (.setFromHex b text)) s (.syntax (some b)) s :=
  models.mpr ⟨Uint8Hex.odd_writes_nothing ok small miss,rfl⟩

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {array strict : Bool} {src : String} :
    Uint8Hex.Pass array strict src ↔ Accepted sys s Uint8Hex.lex Uint8Hex.parse strict src
      (Uint8SuiteFile.Evidence program array) :=
  Uint8SuiteFile.file models

end JsProof.JSCert.Registered.Uint8HexFile
