import JSourcePutAfter
import JSourceRejectTests

/-! The same parsed writes through both internal object methods.
    An ignored write must preserve the original code unit. -/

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


theorem StringPut.compatible (cfg : Input) (cx : E .t_execution_ctx) (mode : Bool) :
    let st := StringBox.final StringReject.ab
    let l := StringBox.pointer StringReject.ab
    let item := Objects.Value.primitive (.text [120])
    let out := StringPut.result (StringGet.allocate StringReject.ab (by decide)) mode
    let index := HeapReplay.key (NumberInput.valid 0)
    let name := HeapReplay.key StringBox.name_valid
    StringPut.Original cfg st cx l index item mode out ∧
    StringPut.Run cfg st cx l index item mode out ∧
    StringPut.Original cfg st cx l name item mode out ∧
    StringPut.Run cfg st cx l name item mode out := by
  intro st l item out index name
  have size : [97,98].length ≤ Arrays.maxLength := by decide
  have heap := StringGet.allocate StringReject.ab size
  obtain ⟨zero,length⟩ := StringReject.both cfg cx mode
  have key := StringPut.continuation (StringDefine.index (i:=0) size (by decide)) zero
  have len := StringPut.continuation (old:=StringBox.length [97,98]) rfl length
  have prior := StringPut.prior (i:=0) size (by decide) (by decide)
  exact ⟨(StringPut.previous heap (NumberInput.valid 0) prior).mpr rfl,
    (key.2.1 _).mpr rfl,
    (StringPut.previous (base:=.primitive (.number (Number.ofNat 2))) (enum:=false)
      (conf:=false) heap StringBox.name_valid rfl).mpr rfl,(len.2.1 _).mpr rfl⟩

theorem StringPut.did_not_replace (cfg : Input) (cx : E .t_execution_ctx) :
    let st := StringBox.final StringReject.ab
    let l := StringBox.pointer StringReject.ab
    let key := HeapReplay.key (NumberInput.valid 0)
    let expr := F.spec_object_get_2 l key
    StringPut.Run cfg st cx l key (.primitive (.text [120])) false (F.out_void_1 st) ∧
    StringGet.Call cfg (.expr st cx expr (StringGet.done st (.primitive (.text [97])))) ∧
    ¬ ∃ out, StringGet.Call cfg (.expr st cx expr out) ∧ out.val = normalOut st.val (units [120]) := by
  intro st l key expr
  have size : [97,98].length ≤ Arrays.maxLength := by decide
  have found := StringDefine.index (str:=[97,98]) (i:=0) size (by decide)
  have absent := StringPut.later StringReject.ab size (NumberInput.valid 0) found
    (.primitive (.text [120])) cfg cx
  refine ⟨absent.1,absent.2.1,?_⟩
  rintro ⟨_,call,eq⟩
  have answer := (StringGet.iff (StringGet.allocate StringReject.ab size)
    (NumberInput.valid 0) found (fun h => nomatch h) .data).mp call
  have disagree : Objects.Value.primitive (.text [97]) = .primitive (.text [120]) :=
    (StringGet.determined (answer.symm.trans eq)).2
  contradiction

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringPut.compatible
#print axioms JsProof.JSCert.Source.StringPut.did_not_replace
