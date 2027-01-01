import JSourcePutString

/-! Compare the object's actual false CanPut and its Put completion to
    the modern false Set. Only the strict mode carries an error result.
    The non-strict ES5 internal completion is empty. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 19000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global hiding Key
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor sampleClass methodEntry)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m t : T}
  {v : Objects.Value} {str word : Text} {r : Getter}
  {out : E .t_out} {d : Option Descriptor}

open JsProof.Test262
open JsProof.Test262.StringExotic (Setup Assertion Subscript Program)
open JsProof.Test262.BoxedBrand (Receiver Family freshId World State)
variable {p : Setup} {a : Assertion} {x : Datum} {program : StringExotic.Program} {helpers : Bool}

variable {mode : Bool} {post : E .t_state}

variable {old : Descriptor} {i : Nat}


def StringPut.matches (mode : Bool) (call : Calls BoxedBrand.State)
    (str word : Text) (value : Objects.Value) (out : T) (st : E .t_state) : Prop :=
  let world := StringExotic.heap str
  if mode then
    strictSet call world freshId (.string word) value (.object freshId) 3 =
      some (.typeError,world) ∧
    out = done (TypeErrorBox.outHeap st 2) (Concrete.result "throw" (Total.Heap.address 2))
  else
    Objects.Set call world freshId (.string word) value (.object freshId) 3 (.normal false,world) ∧
    out = normalOut st.val emptyRV

theorem StringPut.output (valid : Text.Valid str) (size : str.length ≤ Arrays.maxLength)
    (hit : StringIndex.own str (StringIndex.base (some 70) str) (.string word) = some old)
    (call : Calls BoxedBrand.State) :
    StringPut.matches mode call str word v out.val (StringBox.final valid) ↔
      out = StringPut.result (StringGet.allocate valid size) mode := by
  cases mode with
  | true => exact StringReject.matching (mode:=true) valid size hit call
  | false =>
    have model := StringDefine.readonly (StringReject.created valid size) hit call v (.object freshId)
    change (_ ∧ out.val = normalOut (StringBox.final valid).val emptyRV) ↔
      out = F.out_void_1 (StringBox.final valid)
    rw [and_iff_right ((model.1 _).mpr rfl),←void_result (StringGet.allocate valid size).state]
    exact ⟨Subtype.ext,congrArg Subtype.val⟩

theorem StringPut.closed (valid : Text.Valid str) (size : str.length ≤ Arrays.maxLength)
    (name : Text.Valid word)
    (hit : StringIndex.own str (StringIndex.base (some 70) str) (.string word) = some old) :
    StringPut.Run cfg (StringBox.final valid) cx (StringBox.pointer valid)
      (HeapReplay.key name) v mode out ↔
      out = StringPut.result (StringGet.allocate valid size) mode := by
  obtain ⟨_,_,rfl⟩ := (StringReject.fixed (StringReject.created valid size) hit).2
  exact StringPut.readonly (StringGet.allocate valid size) name hit

theorem StringPut.compare (valid : Text.Valid str) (size : str.length ≤ Arrays.maxLength)
    (name : Text.Valid word)
    (hit : StringIndex.own str (StringIndex.base (some 70) str) (.string word) = some old)
    (call : Calls BoxedBrand.State) :
    StringPut.Run cfg (StringBox.final valid) cx (StringBox.pointer valid)
      (HeapReplay.key name) v mode out ↔
      StringPut.matches mode call str word v out.val (StringBox.final valid) :=
  (StringPut.closed valid size name hit).trans (StringPut.output valid size hit call).symm

theorem StringPut.query (valid : Text.Valid str) (size : str.length ≤ Arrays.maxLength)
    (name : Text.Valid word)
    (hit : StringIndex.own str (StringIndex.base (some 70) str) (.string word) = some old) :
    PutAttempt.Can cfg (StringBox.final valid) cx (StringBox.pointer valid) (HeapReplay.key name)
      (StringOwn.Derives cfg (StringBox.final valid) cx (StringBox.pointer valid)
        (HeapReplay.key name)) out ↔ out = F.out_ter_2 (StringBox.final valid) F.false_0 := by
  obtain ⟨_,_,rfl⟩ := (StringReject.fixed (StringReject.created valid size) hit).2
  exact StringPut.can (StringGet.allocate valid size) name hit

theorem StringPut.length (valid : Text.Valid str) (size : str.length ≤ Arrays.maxLength)
    (call : Calls BoxedBrand.State) :
    let st := StringBox.final valid
    let ptr := StringBox.pointer valid
    let key := HeapReplay.key StringBox.name_valid
    StringPut.Original cfg st cx ptr key v mode out ↔
      StringPut.matches mode call str StringBox.name v out.val st :=
  (StringPut.previous (base:=.primitive (.number (Number.ofNat str.length)))
    (enum:=false) (conf:=false) (StringGet.allocate valid size)
      StringBox.name_valid rfl).trans
        (StringPut.output (old:=StringBox.length str) valid size rfl call).symm

theorem StringPut.prior (size : str.length ≤ Arrays.maxLength)
    (inside : i < str.length) (low : i < 2147483648) :
    UniqueGet.answerAt (StringIndex.base (some 70) str) str (ByteIndex.digits i) =
      some (some (StringIndex.data str[i])) := by
  rw [UniqueGet.answerAt]
  change (match (StringIndex.base (some 70) str).own (Assign.indexKey i) with
    | some d => some (some d)
    | none => IndexReport.answer str (ByteIndex.digits i)) = _
  rw [StringIndex.base_separate size _ i inside]
  exact (IndexReport.within str low).trans (congrArg some
    ((StringIndex.property_iff size).mpr ⟨i,inside,rfl,rfl⟩))

theorem StringPut.index (valid : Text.Valid str) (size : str.length ≤ Arrays.maxLength)
    (inside : i < str.length) (low : i < 2147483648)
    (call : Calls BoxedBrand.State) :
    let st := StringBox.final valid
    let ptr := StringBox.pointer valid
    let key := HeapReplay.key (NumberInput.valid i)
    StringPut.Original cfg st cx ptr key v mode out ↔
      StringPut.matches mode call str (ByteIndex.digits i) v out.val st := by
  have prior := StringPut.prior size inside low
  exact (StringPut.previous (StringGet.allocate valid size) (NumberInput.valid i) prior).trans
    (StringPut.output valid size (StringDefine.index size inside) call).symm

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringPut.output
#print axioms JsProof.JSCert.Source.StringPut.closed
#print axioms JsProof.JSCert.Source.StringPut.compare
#print axioms JsProof.JSCert.Source.StringPut.query
#print axioms JsProof.JSCert.Source.StringPut.length
#print axioms JsProof.JSCert.Source.StringPut.prior
#print axioms JsProof.JSCert.Source.StringPut.index
