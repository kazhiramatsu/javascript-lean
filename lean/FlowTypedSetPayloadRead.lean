import FlowTypedTransferRaw
import FlowTypedSetGateLookup
import FlowTypedCtorNewData
import Test262TypedSetPayload

/-! Uint8Array observations compare the decoded values at every
position, for either byte order. No particular NaN encoding is fixed. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetPayloadComposition
open TypedSetPayload
open TypedSetCopy (EqualKind EqualBytes Payload srcBytes dstBytes source destination slots load)
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Transfer (rawCopy rawOps remote End)
open Objects.DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayFamily (Family Factory Features floats Visits)
open Flow.Linear (Code machine expansion effect sequence fetch require)
open DataViewFlow (Trace)
open GeneratorMeta (V)
open TypedCtorNewComposition (expect expect_iff)
open TypedArrayFactoryComposition (followed)
variable {h t : Bytes} {p : TypedSetPayload.Program} {n : Nat}
  {f : Factory} {e : Element} {z : End Bytes} {le : Bool}

def byte (a b : Snapshot) (i : Nat) : Code Unit Unit :=
  expect (a.value i = b.value i)

def through (a b : Snapshot) : Nat → Code Unit Unit
  | 0 => .done ()
  | n+1 => (through a b n).bind fun _ => byte a b n

theorem through_iff {a b : Snapshot} :
    Trace (through a b n) () () () ↔ ∀ i, i < n → a.value i = b.value i := by
  induction n with
  | zero => exact ⟨fun _ i bad => (nomatch bad),fun _ => .refl⟩
  | succ n ih =>
    rw [through,followed,ih,byte,expect_iff]
    constructor
    · rintro ⟨all,last⟩ i small
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ small) with
      | inl eq => cases eq; exact last
      | inr prior => exact all i prior
    · intro ok
      exact ⟨fun i prior => ok i (Nat.lt_succ_of_lt prior),ok n (Nat.lt_succ_self n)⟩

def compare (n : Nat) (e : Element) (f : Factory) (t : Bytes) (le : Bool) :=
  through ⟨srcBytes n e f,le,t⟩ ⟨dstBytes n e,le,t⟩ (n*e.bytes)

theorem compare_iff : Trace (compare n e f t le) () () () ↔
    ∀ i, i < n*e.bytes →
      (Snapshot.mk (srcBytes n e f) le t).value i = (Snapshot.mk (dstBytes n e) le t).value i :=
  through_iff

def inspect (n : Nat) (e : Element) (f : Factory) (t : Bytes) :=
  (expect ((srcBytes n e f).length = some (n*e.bytes))).bind fun _ =>
  (expect ((dstBytes n e).length = some (n*e.bytes))).bind fun _ =>
  (compare n e f t false).bind fun _ => compare n e f t true

theorem inspect_iff : Trace (inspect n e f t) () () () ↔ EqualBytes n e f t := by
  rw [inspect,followed,expect_iff,followed,expect_iff,followed,compare_iff,compare_iff]
  constructor
  · rintro ⟨a,b,left,right⟩
    exact ⟨a,b,fun le => by cases le with | false => exact left | true => exact right⟩
  · intro ok; exact ⟨ok.left,ok.right,ok.all false,ok.all true⟩

end JsProof.Test262.TypedSetPayloadComposition
