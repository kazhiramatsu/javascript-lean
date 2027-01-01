import JSourcePutOrdinary
import JSourceRejectDifference

/-! Keep dispatch, CanPut continuation and the complete Put tail.
    The repaired read-only path substitutes exactly one operation,
    the own-child judgment under CanPut. -/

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

open Typed.Invariant.Script.PutSteps
variable {n : Nat} {expr : E .t_ext_expr} {post : E .t_state}

variable {a : T} {mode w enum conf : Bool} {base : Objects.Value}
  {b : E .t_bool} {val : E .t_value} {own : Getter → Prop}


theorem StringPut.methods (heap : StringGet.Heap st l o str) : Property.Methods st l := by
  constructor <;> rw [heap.layout.ready.found] <;> rfl

def StringPut.item (v : Objects.Value) : E .t_value := DataGet.value v true true true

theorem StringPut.value (v : Objects.Value) : (StringPut.item v).val = .val v :=
  DataGet.read v true true true

theorem StringPut.clean (v : Objects.Value) : (StringPut.item v).val.ok = true := by
  rw [StringPut.value]
  simp [T.ok]

def StringPut.Original (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (key : E .t_string) (v : Objects.Value)
    (mode : Bool) (out : E .t_out) :=
  Execution.Derives cfg (.expr st cx (F.spec_object_put_4 l key
    (StringPut.item v) (StringDefine.throwing mode)) out)

def StringPut.Run (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (key : E .t_string) (v : Objects.Value)
    (mode : Bool) (out : E .t_out) :=
  PutAttempt.Run cfg st cx l key (StringPut.item v) (StringDefine.throwing mode)
    (StringOwn.Derives cfg st cx l key) out

def StringPut.result (heap : StringGet.Heap st l o str) (mode : Bool) :=
  PutAttempt.last heap.state (StringReject.next_slot heap) mode

theorem StringPut.can (heap : StringGet.Heap st l o str) (valid : Text.Valid word)
    (hit : StringIndex.own str o (.string word) = some (.data base w enum conf)) :
    PutAttempt.Can cfg st cx l (HeapReplay.key valid)
      (StringOwn.Derives cfg st cx l (HeapReplay.key valid)) out ↔
      out = F.out_ter_2 st (StringDefine.throwing w) := by
  apply PutAttempt.data (base:=base) (enum:=enum) (conf:=conf) heap.state
    heap.layout.ready.pointer (text_clean word) (StringPut.methods heap)
  intro prior
  rw [StringOwn.iff heap.layout valid,hit]
  rfl

theorem StringPut.previous_can (heap : StringGet.Heap st l o str) (valid : Text.Valid word)
    (hit : UniqueGet.answerAt o str word = some (some (.data base w enum conf))) :
    Execution.Derives cfg (.expr st cx (F.spec_object_can_put_2 l (HeapReplay.key valid)) out) ↔
      out = F.out_ter_2 st (StringDefine.throwing w) := by
  rw [PutAttempt.dispatch_can heap.state heap.layout.ready.pointer (text_clean word)
    (StringPut.methods heap)]
  exact PutAttempt.data (base:=base) (enum:=enum) (conf:=conf) heap.state
    heap.layout.ready.pointer (text_clean word) (StringPut.methods heap)
    (fun _ => StringGet.prior_own heap valid hit)

theorem StringPut.readonly (heap : StringGet.Heap st l o str) (valid : Text.Valid word)
    (hit : StringIndex.own str o (.string word) = some (.data base false enum conf)) :
    StringPut.Run cfg st cx l (HeapReplay.key valid) v mode out ↔
      out = StringPut.result heap mode := by
  apply PutAttempt.refused (base:=base) (enum:=enum) (conf:=conf) heap.state
    (StringReject.next_slot heap) heap.layout.ready.pointer (text_clean word)
    (StringPut.methods heap) (StringPut.clean v)
  intro prior
  rw [StringOwn.iff heap.layout valid,hit]
  rfl

theorem StringPut.previous (heap : StringGet.Heap st l o str) (valid : Text.Valid word)
    (hit : UniqueGet.answerAt o str word = some (some (.data base false enum conf))) :
    StringPut.Original cfg st cx l (HeapReplay.key valid) v mode out ↔
      out = StringPut.result heap mode :=
  PutAttempt.raw (base:=base) (enum:=enum) (conf:=conf) heap.state (StringReject.next_slot heap)
    heap.layout.ready.pointer (text_clean word) (StringPut.methods heap)
    (StringPut.clean v) (fun _ => StringGet.prior_own heap valid hit)

theorem StringPut.stuck (heap : StringGet.Heap st l o str)
    (miss : o.own (.string Restore.decimalUnits) = none) :
    ¬ StringPut.Original cfg st cx l (HeapReplay.key (NumberInput.valid 2147483648))
      v mode out := by
  intro run
  obtain ⟨_,_,⟨_,prior,own,_⟩,_⟩ := (PutAttempt.dispatch heap.state heap.layout.ready.pointer
    (text_clean Restore.decimalUnits) (StringPut.methods heap)
    (StringPut.clean v) (StringDefine.clean mode)).mp run
  obtain ⟨_,seen,_⟩ := UniqueGet.forced heap.layout (NumberInput.valid 2147483648) own
    (node_eq r832 (both_ok heap.layout.ready.pointer (text_clean _)))
  change UniqueGet.answerAt o str Restore.decimalUnits = _ at seen
  rw [UniqueGet.answerAt,miss] at seen
  cases ((IndexReport.excluded str _).mpr rfl).symm.trans seen

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringPut.methods
#print axioms JsProof.JSCert.Source.StringPut.value
#print axioms JsProof.JSCert.Source.StringPut.clean
#print axioms JsProof.JSCert.Source.StringPut.can
#print axioms JsProof.JSCert.Source.StringPut.previous_can
#print axioms JsProof.JSCert.Source.StringPut.readonly
#print axioms JsProof.JSCert.Source.StringPut.previous
#print axioms JsProof.JSCert.Source.StringPut.stuck
