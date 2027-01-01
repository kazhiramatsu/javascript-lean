import JSourceWriteSource
import JSourceReadTests

/-! Exercise an earlier Get failure, an earlier Put failure with
    successful Get on the corrected state, and a previously excluded
    script where the earlier method actually succeeds. -/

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

variable {cfg : Input} {cx : E .t_execution_ctx} {out : E .t_out}

open JsProof.Test262
open JsProof.Test262.StringExotic (Setup Assertion Subscript Program)
open JsProof.Test262.BoxedBrand (Receiver Family freshId World State)
variable {mode : Bool} {post : E .t_state}

variable {enabled : Bool} {call : Calls BoxedBrand.State} {old : Descriptor} {i : Nat}

variable {str word : Text} {p : Setup} {a : Assertion} {x : Datum}
  {program : StringExotic.Program} {helpers : Bool} {l : E .t_object_loc}


theorem StringWrite.classify (checked : StringGet.Verified cfg cx helpers program)
    (mode : Bool) : StringAdd.Comparison cfg cx mode helpers program := by
  have ok : StringAdd.Verified cfg cx mode helpers program :=
    StringAdd.verified_iff.mpr (StringDefine.verified_iff.mpr checked)
  obtain ⟨s,ptr,f,every⟩ := StringDefine.at_index (StringAdd.verified_iff.mp ok)
  exact ⟨ok,s,ptr,StringAdd.frame_iff.mpr f,fun _ _ => StringAdd.assignment (StringAdd.frame_iff.mpr f),
    every⟩

theorem StringWrite.no_old_read (cfg : Input) (cx : E .t_execution_ctx) (mode : Bool) :
    StringGet.parseCut ByteIndex.box StringGet.edgeText = some StringGet.edge ∧
    StringAdd.Comparison cfg cx mode false StringGet.edge ∧
    StringWrite.start StringGet.edge.setup = none ∧ StringWrite.reads StringGet.edge = [false] ∧
    ¬ StringWrite.Earlier cfg cx mode false StringGet.edge := by
  have compared := StringWrite.classify (StringGet.edge_replay cfg cx mode).2.2 mode
  refine ⟨StringGet.edge_parse,compared,rfl,by decide +kernel,?_⟩
  rw [←StringWrite.aligned_iff compared,StringWrite.Aligned]
  decide +kernel

theorem StringWrite.no_old_write (cfg : Input) (cx : E .t_execution_ctx) (mode : Bool) :
    StringGet.parseCut ByteIndex.box StringGet.shadowText = some StringGet.shadow ∧
    StringAdd.Comparison cfg cx mode false StringGet.shadow ∧
    StringWrite.start StringGet.shadow.setup = some false ∧ StringWrite.reads StringGet.shadow = [true] ∧
    ¬ StringWrite.Earlier cfg cx mode false StringGet.shadow := by
  have compared := StringWrite.classify (StringGet.shadow_returns cfg cx).1 mode
  refine ⟨StringGet.shadow_parse,compared,by decide +kernel,by decide +kernel,?_⟩
  rw [←StringWrite.aligned_iff compared,StringWrite.Aligned]
  decide +kernel

def StringWrite.higher := "\nv['2147483649']='y';assert.sameValue(v['2147483649'],'y');"

def StringWrite.higherProgram : StringExotic.Program :=
  let key := ByteIndex.digits 2147483649
  ⟨⟨true,[97,98],some (key,.text [121])⟩,[.same (.literal (.text key)) (.text [121])]⟩

set_option exponentiation.threshold 1024 in
theorem StringWrite.higher_agrees (cfg : Input) (cx : E .t_execution_ctx) (mode : Bool) :
    let program := StringWrite.higherProgram
    StringGet.parseCut ByteIndex.box StringWrite.higher = some program ∧
    StringReplay.gate program = false ∧
    StringWrite.start program.setup = some true ∧ StringWrite.reads program = [true] ∧
    StringWrite.Earlier cfg cx mode false program := by
  intro program
  have parsed : StringGet.parseCut ByteIndex.box StringWrite.higher = some program := by rfl'
  have verified : StringGet.Verified cfg cx false program :=
    (StringGet.parsed_iff (powers:=[]) cfg cx parsed rfl).mp (by decide +kernel)
  refine ⟨parsed,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  apply (StringWrite.aligned_iff (StringWrite.classify verified mode)).mp
  rw [StringWrite.Aligned]
  decide +kernel

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringWrite.classify
#print axioms JsProof.JSCert.Source.StringWrite.no_old_read
#print axioms JsProof.JSCert.Source.StringWrite.no_old_write
#print axioms JsProof.JSCert.Source.StringWrite.higher_agrees
