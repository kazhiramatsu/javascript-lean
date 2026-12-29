import Test262UriBinding
import Test262UriReject
import Test262UriEncode

/-!
Primitive strings are representable on entry and exit. The source selects one of four standard global functions. The exception checker obtains the exact constructor by following the actual fresh error's prototype chain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriLiteral
open JsProof.Values JsProof.Objects
open UriBinding (Native)
open UriReject (Ready native)
open ErrorFamily (World Message)

def invoke (k : Native) (s : Text) : Option UriCodec.Result :=
  match k with
  | .decode => UriCodec.decode .uri s
  | .decodePart => UriCodec.decode .component s
  | .encode => some (UriEncode.encode .uri s)
  | .encodePart => some (UriEncode.encode .component s)

def Algorithm (k : Native) (s : Text) (r : UriCodec.Result) : Prop :=
  match k with
  | .decode => UriCodec.Decodes .uri s r
  | .decodePart => UriCodec.Decodes .component s r
  | .encode => UriEncode.Encodes .uri s r
  | .encodePart => UriEncode.Encodes .component s r

theorem invoke_iff (valid : Text.Valid s) :
    invoke k s = some r ↔ Algorithm k s r := by
  cases k
  · exact UriCodec.decode_iff
  · exact UriCodec.decode_iff
  · exact ⟨fun h => UriEncode.encode_iff.mp ⟨valid,Option.some.inj h⟩,
      fun x => congrArg some (UriEncode.Encodes.output x)⟩
  · exact ⟨fun h => UriEncode.encode_iff.mp ⟨valid,Option.some.inj h⟩,
      fun x => congrArg some (UriEncode.Encodes.output x)⟩

def fits : UriCodec.Result → Bool
  | .normal t => Strings.allowed t
  | .uriError => true

def Fits : UriCodec.Result → Prop
  | .normal t => Text.Representable t
  | .uriError => True

theorem fits_iff : fits r = true ↔ Fits r := by
  cases r
  · exact Strings.allowed_iff
  · exact ⟨fun _ => trivial,fun _ => rfl⟩

def checked (k : Native) (s : Text) (r : UriCodec.Result) : Bool :=
  Strings.allowed s && fits r && decide (invoke k s = some r)

structure Call (k : Native) (s : Text) (r : UriCodec.Result) : Prop where
  selected : UriBinding.Signature k
  input : Text.Representable s
  converted : UriReject.Converts s
  algorithm : Algorithm k s r
  result : Fits r

theorem checked_iff : checked k s r = true ↔ Call k s r := by
  rw [checked,Bool.and_eq_true,Bool.and_eq_true,Strings.allowed_iff,fits_iff,decide_eq_true_eq]
  refine ⟨fun h => ⟨UriBinding.signature _,h.1.1,UriReject.convert h.1.1,
    (invoke_iff h.1.1.1).mp h.2,h.1.2⟩,?_⟩
  exact fun h => ⟨⟨h.input,h.result⟩,(invoke_iff h.input.1).mpr h.algorithm⟩

theorem Call.unique (a : Call k s r) (b : Call k s t) : r = t :=
  Option.some.inj (((invoke_iff a.input.1).mpr a.algorithm).symm.trans
    ((invoke_iff b.input.1).mpr b.algorithm))

/-- assert.throws tests the actual constructor in addition to objecthood. -/
theorem constructor_read (ready : Ready t)
    (atNode : t.heap.node i = some (ErrorFamily.errorObject native.proto msg)) (call : Calls Unit) :
    Get call t.heap i (GeneratorMeta.key "constructor") (.object i) 12
      (.normal (.object native.ctor),t.heap) := by
  apply ErrorFamily.data_get (h := t)
  change (do
    let some ⟨_,.data v _ _ _⟩ ← search t.heap i (GeneratorMeta.key "constructor") 12 | none
    return v) = _
  rw [search,atNode]
  have second : search t.heap native.proto (GeneratorMeta.key "constructor") 11 =
      some (some ⟨native.proto,.data (.object native.ctor) true false true⟩) := by
    rw [search,ready.proto]
    rfl
  cases msg <;> exact (congrArg (fun found => do
    let some ⟨_,.data v _ _ _⟩ ← found | none
    return v) second)

end JsProof.Test262.UriLiteral
