import Test262UriReject
import FlowLinearGuard

/-!
Decode an already primitive string. A malformed encoding allocates
a fresh URIError. A well-formed input returns its text. Missing results
block the plan. The assertion catches only the right prototype chain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.UriFailure
open Objects Test262 Test262.UriReject
open Test262.ErrorFamily (World Message)
open Values (Text)
open Flow.Linear (Code machine require require_iff)
open Flow (Runs)
variable {h t u : World} {s : Text} {m : UriCodec.Mode} {msg : Message}
  {a : UriReject.Program} {i n : Nat}

theorem allowed : Strings.allowed s = true ↔ Converts s := by
  constructor
  · exact fun valid => convert (Strings.allowed_iff.mp valid)
  · intro valid
    have read := Strings.coerce_iff.mpr valid
    change (if Strings.allowed s then some (Completion.normal s) else none).map
      (fun r => (r,NumericPrefix.empty)) = some _ at read
    cases e : Strings.allowed s with
    | true => rfl
    | false => rw [e] at read; cases read

def applyCodec (mode : UriCodec.Mode) (input : Text) (message : Message) :
    Code World (Except Objects.Value Text) :=
  require (Strings.allowed input) <|
    match UriCodec.decode mode input with
    | none => .blocked "unsupported decoder input"
    | some (.normal txt) => .done (.ok txt)
    | some .uriError => .read fun w =>
      let (value,next) := w.build native.proto message
      .write next (.done (.error value))

theorem returns {v : Text} :
    Runs machine (applyCodec m s msg) h (.ok v) t ↔
      Converts s ∧ UriCodec.Decodes m s (.normal v) ∧ h = t := by
  rw [applyCodec,require_iff,allowed,← UriCodec.decode_iff]
  apply and_congr_right
  intro _
  cases UriCodec.decode m s with
  | none => exact ⟨(fun r => by cases r),fun r => nomatch r.1⟩
  | some answer =>
    cases answer with
    | normal text =>
      rw [Runs.done_iff]
      constructor <;> rintro ⟨eq,same⟩ <;> cases eq <;> exact ⟨rfl,same⟩
    | uriError =>
      rw [Runs.read_iff,Runs.write_iff,Runs.done_iff]
      exact ⟨(fun r => nomatch r.1),fun r => nomatch r.1⟩

theorem throws {v : Objects.Value} :
    Runs machine (applyCodec m s msg) h (.error v) t ↔
      Reject m s ∧ h.build native.proto msg = (v,t) := by
  rw [applyCodec,require_iff,allowed,Reject,← UriCodec.decode_iff,and_assoc]
  apply and_congr_right
  intro _
  cases UriCodec.decode m s with
  | none => exact ⟨(fun r => by cases r),fun r => nomatch r.1⟩
  | some answer =>
    cases answer with
    | normal =>
      rw [Runs.done_iff]
      exact ⟨(fun r => nomatch r.1),fun r => nomatch r.1⟩
    | uriError =>
      rw [Runs.read_iff,Runs.write_iff,Runs.done_iff]
      constructor
      · rintro ⟨eq,rfl⟩; cases eq; exact ⟨rfl,rfl⟩
      · rintro ⟨_,eq⟩; cases eq; exact ⟨rfl,rfl⟩

def testBrand (v : Objects.Value) : Code World Unit := .read fun w =>
  match HasInstance.run (ops w) w.heap (.object native.ctor) v with
  | some (.normal true,heap) => .write {w with heap} (.done ())
  | _ => .blocked "expected an instance of URIError"

theorem brand {v : Objects.Value} (ok : instanceOf h v) :
    Runs machine (testBrand v) h () t ↔ h = t := by
  rw [testBrand,Runs.read_iff,HasInstance.run_iff.mpr ok]
  exact Runs.write_iff.trans (Runs.done_iff.trans (and_iff_right rfl))

def attempt (mode : UriCodec.Mode) (input : Text) (message : Message) : Code World Unit :=
  (applyCodec mode input message).bind fun
    | .ok _ => .blocked "expected a decoding exception"
    | .error value => testBrand value

end JsProof.JSCert.Registered.UriFailure
