import JSourceGetReplay

/-! On the String wrapper with its real prototype, each present
    length or unit returns directly. There is no assumption about
    other fields or about the behavior of the prototype. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 17000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete Typed Objects Values
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m : T}
  {v : Objects.Value} {w e f : Bool} {str word : Text}

open JsProof.Test262
variable {k : TypedArrayFamily.Family} {a : TypedSetPrimitive.Task}
  {seen : Text} {d : StringCopy.Plan} {start : Nat} {z : TypedSetPrimitive.Memory}
  {xs : ByteConversions.Column}

def DataGet.Boxed (cfg : Input) (cx : E .t_execution_ctx) (good : Text.Valid str)
    (seen : Text) :=
  let state := StringBox.final good
  let pointer := StringBox.pointer good
  DataGet.Read cfg state cx pointer StringBox.name (some (StringBox.length str))
    (.primitive (.number (.ofNat seen.length))) ∧
  ∀ j (hit : j < seen.length), DataGet.Read cfg state cx pointer (ByteIndex.digits j)
    (some (StringIndex.data seen[j])) (.primitive (.text [seen[j]]))

theorem DataGet.receipt (receipt : StringCopy.Receipt cfg cx k a str seen d o start z xs) :
    DataGet.Boxed cfg cx (StringBox.domain receipt.view.box).valid seen := by
  constructor
  · have length := receipt.length.1
    rw [receipt.count]
    exact DataGet.from_common _ StringBox.name_valid
      (w:=false) (e:=false) (f:=false) length
  intro j hit
  exact DataGet.from_common _ (NumberInput.valid j)
    (w:=false) (e:=true) (f:=false) (receipt.unit j hit).1

theorem DataGet.position {front back : List TypedSetPrimitive.Task} {lines : List Text}
    (walk : StringCopy.Rows cfg cx k (front ++ a::back) lines)
    (src : a.source = .primitive (.text str)) :
    ∃ seen d o start z xs,
      lines[(StringCopy.strings front).length]? = some seen ∧
      StringCopy.Receipt cfg cx k a str seen d o start z xs ∧
      ∃ good : Text.Valid str, DataGet.Boxed cfg cx good seen := by
  obtain ⟨_,_,_,_,_,_,whereAt,receipt⟩ := walk.position src
  exact ⟨_,_,_,_,_,_,whereAt,receipt,_,DataGet.receipt receipt⟩

theorem DataGet.copy {ts : TypedSetPrimitive.Tokens} {p : TypedSetPrimitive.Program}
    {source : String} {strict : Bool} {lines : List Text}
    (file : StringCopy.File cfg cx strict source ts p lines)
    (input : str ∈ lines) :
    ∃ good : Text.Valid str, DataGet.Boxed cfg cx good str := by
  have member := input
  rw [file.rows.identify,StringCopy.strings,List.mem_filterMap] at member
  obtain ⟨a,hit,key⟩ := member
  have observed := file.passed.2.2 a hit
  obtain ⟨_,_,_,_,_,receipt⟩ := StringCopy.receipt cfg cx (StringCopy.text_iff.mp key)
    (StringCopy.bound file.parsed hit) observed
  exact ⟨_,DataGet.receipt receipt⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.DataGet.receipt
#print axioms JsProof.JSCert.Source.DataGet.position
#print axioms JsProof.JSCert.Source.DataGet.copy
