import Test262DateJSONSequenceInvalid
import Test262JSONReviverHeap

/-! JSON.stringify with no replacer or gap. The outer object, the
date and the wrapper have three distinct identities. SerializeJSONProperty
passes the actual key to the inherited toJSON method. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DateJSONSequence
open Objects Objects.Dates
open Values (Number Text Datum)
open GeneratorMeta (key V str flag num ascii)
open Dates.CallNow (Reading)

def serializer : JSONWrite.Ops Locals where
  getV h obj k := match obj with
    | .object i => Objects.get inert h i (.string k) obj 3
    | _ => none
  callable := realm.calls
  call h f self args :=
    match f,self,args with
    | 11,.object 27,[.primitive (.text [112])] => ToJSON.run dateOps h self
    | _,_,_ => none
  unbox h i := if i = 28 then some (.normal (.value (.object i)),h) else none
  isArray h i := if i = 28 then some (.normal false,h) else none
  length _ _ := none
  keys := JSONReviver.objectKeys
  number _ := none

def encoded : Text := [123,34,112,34,58,110,117,108,108,125]

structure Stringified : Prop where
  allocated : input.node 28 = some holder
  value : IntrinsicOwn.Reads output 28 (key "p") (.object 27)
  enumeration : JSONReviver.objectKeys output 28 = some (.normal [[112]],output)
  hook : JSONWrite.hook serializer [112] (.object 27) output =
    some (.normal (.primitive .null),output)
  serialized : JSONWrite.Starts serializer 2 {} 7 input (.object 28)
    (.normal (some encoded),output)

theorem stringified : Stringified :=
  ⟨rfl,fun _ => get_iff.mpr rfl,rfl,rfl,JSONWrite.start_iff.mp rfl⟩

structure Header where
  own : Bool
  kind : Text
  rendering : Text
  arity : Nat
  deriving Lean.ToExpr

def Header.check (p : Header) :=
  (same (.flag true) (.flag p.own) && same (.text (ascii "function")) (.text p.kind)) &&
  (same (.text encoded) (.text p.rendering) &&
    same (.number (.ofNat 1)) (.number (.ofNat p.arity)))

structure Compared (p : Header) : Prop where
  capture : Captured
  date : ∀ now, Reset now ∧ ∀ i, (world output).internal i = (reset now).internal i
  invalid : InvalidJSON
  json : Stringified
  own : Harness.Returns (some true) (.flag true) (.flag p.own)
  kind : Harness.Returns (some true) (.text (ascii "function")) (.text p.kind)
  spelling : Harness.Returns (some true) (.text encoded) (.text p.rendering)
  length : Harness.Returns (some true) (.number (.ofNat 1)) (.number (.ofNat p.arity))

theorem header {p : Header} (ok : p.check = true) : Compared p := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨j,a⟩ := Bool.and_eq_true_iff.mp right
  exact ⟨captured,fun now => ⟨reset_all now,slot now⟩,invalidJSON,stringified,
    compared l,compared r,compared j,compared a⟩

end JsProof.Test262.DateJSONSequence
