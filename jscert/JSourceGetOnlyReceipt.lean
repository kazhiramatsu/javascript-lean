import JSourceGetOnlySequence

/-! Keep the real prototype on the ToObject heap. All of these reads
    have an own entry. No assumption on the contents of object 70, or on
    inherited accessors elsewhere in the heap, is needed. -/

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

def UniqueGet.Boxed (cfg : Input) (cx : E .t_execution_ctx) (good : Text.Valid str)
    (seen : Text) :=
  let state := StringBox.final good
  let pointer := StringBox.pointer good
  UniqueGet.Exact cfg state cx pointer StringBox.name (some (StringBox.length str))
    (.primitive (.number (.ofNat seen.length))) ∧
  ∀ j (hit : j < seen.length), UniqueGet.Exact cfg state cx pointer (ByteIndex.digits j)
    (some (StringIndex.data seen[j])) (.primitive (.text [seen[j]]))

theorem UniqueGet.boxed {valid : Text.Valid str} (size : str.length ≤ Arrays.maxLength)
    (witness : DataGet.Boxed cfg cx valid str) : UniqueGet.Boxed cfg cx valid str := by
  have layout := StringBox.layout valid size
  constructor
  · exact UniqueGet.upgrade layout StringBox.name_valid (by intro h; cases h) .data witness.1
  intro j hit
  exact UniqueGet.upgrade layout (NumberInput.valid j) (by intro h; cases h) .data (witness.2 j hit)

theorem UniqueGet.receipt (receipt : StringCopy.Receipt cfg cx k a str seen d o start z xs) :
    UniqueGet.Boxed cfg cx (StringBox.domain receipt.view.box).valid seen := by
  have eq := receipt.same
  subst seen
  exact UniqueGet.boxed (StringBox.domain receipt.view.box).size (DataGet.receipt receipt)

theorem UniqueGet.position {front back : List TypedSetPrimitive.Task} {lines : List Text}
    (walk : StringCopy.Rows cfg cx k (front ++ a::back) lines)
    (src : a.source = .primitive (.text str)) :
    ∃ seen d o start z xs,
      lines[(StringCopy.strings front).length]? = some seen ∧
      StringCopy.Receipt cfg cx k a str seen d o start z xs ∧
      ∃ good : Text.Valid str, UniqueGet.Boxed cfg cx good seen := by
  obtain ⟨_,_,_,_,_,_,whereAt,receipt⟩ := walk.position src
  exact ⟨_,_,_,_,_,_,whereAt,receipt,_,UniqueGet.receipt receipt⟩

theorem UniqueGet.copy {ts : TypedSetPrimitive.Tokens} {p : TypedSetPrimitive.Program}
    {source : String} {strict : Bool} {lines : List Text}
    (file : StringCopy.File cfg cx strict source ts p lines)
    (input : str ∈ lines) :
    ∃ good : Text.Valid str, UniqueGet.Boxed cfg cx good str := by
  have member := input
  rw [file.rows.identify,StringCopy.strings,List.mem_filterMap] at member
  obtain ⟨a,hit,key⟩ := member
  have observed := file.passed.2.2 a hit
  obtain ⟨_,_,_,_,_,receipt⟩ := StringCopy.receipt cfg cx (StringCopy.text_iff.mp key)
    (StringCopy.bound file.parsed hit) observed
  exact ⟨_,UniqueGet.receipt receipt⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.UniqueGet.boxed
#print axioms JsProof.JSCert.Source.UniqueGet.receipt
#print axioms JsProof.JSCert.Source.UniqueGet.position
#print axioms JsProof.JSCert.Source.UniqueGet.copy
