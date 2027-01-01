import JPreservationBridgeMutableWorld

/-!
The name representation used by the restricted Test262 parser is
injective. Unlike a UTF-16 encoder it maps individual UTF-8 bytes to
code units. The source reader checks the accepted identifiers.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Persistent
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar Assertion Observation World Completion Event returned)
open JsProof.Test262.Completions.Flow (Statement evaluate Listed driver)
open JsProof.Test262.Runtime (Lexeme)
open Cases
open Switch (Exact)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post : St} {cx : Ctx} {strict : Bool} {a : Assertion}

open Total.Heap

private theorem byte_roundtrip (b : UInt8) :
    UInt8.ofNat (Char.ofNat b.toNat).toNat = b := by
  have bound := b.toNat_lt
  have ok : b.toNat.isValidChar := by unfold Nat.isValidChar; omega
  rw [Char.ofNat,dite_eq_left ok]
  exact UInt8.ofNat_toNat

theorem label_roundtrip (s : String) :
    (GeneratorMeta.ascii s).map UInt8.ofNat = s.toByteArray.data.toList := by
  unfold GeneratorMeta.ascii bytes
  rw [List.map_map,List.map_map]
  generalize s.toByteArray.data.toList = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,ih]
    exact congrArg (fun y => y :: xs) (byte_roundtrip x)

theorem label_injective {x y : String} (same : GeneratorMeta.ascii x = GeneratorMeta.ascii y) :
    x = y := by
  apply String.toByteArray_inj.mp
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [← label_roundtrip,← label_roundtrip,same]

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Persistent
