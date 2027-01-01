import JSourceRejectUnique

/-! Complete the rejected define operation at an existing
    non-configurable descriptor. An allocation can only happen in the
    throwing branch. The other branch preserves the complete state. -/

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


variable {old : Descriptor}

theorem StringReject.next_slot (heap : StringGet.Heap st l o str) : Allocation st.val 2 := by
  rw [heap.contents]
  exact allocation_start.object_step _

def StringReject.ending (heap : StringGet.Heap st l o str) (mode : Bool) : E .t_out :=
  if mode then TypeErrorBox.thrown heap.state (StringReject.next_slot heap)
  else F.out_ter_2 st F.false_0

theorem StringReject.sloppy (heap : StringGet.Heap st l o str) :
    (StringReject.ending heap false).val = normalOut st.val no := by
  change op {} "out_ter" [st.val,op {} "res_normal"
    [op {} "resvalue_value" [StringReject.falseValue.val]]] = _
  rw [StringReject.no_value]
  exact emit_value heap.state (.primitive (.boolean false))

theorem StringReject.strict (heap : StringGet.Heap st l o str) :
    (StringReject.ending heap true).val = done (TypeErrorBox.outHeap st 2)
      (Concrete.result "throw" (Total.Heap.address 2)) :=
  TypeErrorBox.abrupt heap.state (StringReject.next_slot heap)

theorem StringReject.untouched (heap : StringGet.Heap st l o str) :
    let final := TypeErrorBox.outHeap st 2
    getObj final l.val = getObj st.val l.val ∧ final.atN 1 = st.val.atN 1 ∧
      getObj final (Total.Heap.address 2) = TypeErrorBox.raw ∧ StateOK final := by
  obtain ⟨ok,new,earlier,env⟩ := TypeErrorBox.written heap.state (StringReject.next_slot heap)
  refine ⟨earlier l.val ?_,env,new,ok⟩
  rw [heap.addressEq]
  change Total.Heap.address 1 ≠ Total.Heap.address 2
  exact fun eq => (by decide : (1:Nat) ≠ 2) (address_inj.mp eq)

theorem StringReject.exact_out (heap : StringGet.Heap st l o str) :
    StringReject.Outcome cfg st cx mode out ↔ out = StringReject.ending heap mode := by
  cases mode with
  | false => rfl
  | true => exact TypeErrorBox.iff heap.state (StringReject.next_slot heap)

theorem StringReject.define (heap : StringGet.Heap st l o str)
    (openObj : o.extensible = true) (valid : Text.Valid word)
    (fixed : old.configurable = false)
    (hit : StringIndex.own str o (.string word) = some old) :
    StringDefine.Run cfg st cx l (HeapReplay.key valid) v (StringDefine.throwing mode) out ↔
      out = StringReject.ending heap mode :=
  (StringReject.corrected heap openObj valid fixed hit).trans (StringReject.exact_out heap)

theorem StringReject.define_previous (heap : StringGet.Heap st l o str)
    (openObj : o.extensible = true) (valid : Text.Valid word)
    (fixed : old.configurable = false)
    (hit : UniqueGet.answerAt o str word = some (some old)) :
    FreshDefine.Defines cfg st cx l (HeapReplay.key valid) v (StringDefine.throwing mode) out ↔
      out = StringReject.ending heap mode :=
  (StringReject.history heap openObj valid fixed hit).trans (StringReject.exact_out heap)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringReject.next_slot
#print axioms JsProof.JSCert.Source.StringReject.sloppy
#print axioms JsProof.JSCert.Source.StringReject.strict
#print axioms JsProof.JSCert.Source.StringReject.untouched
#print axioms JsProof.JSCert.Source.StringReject.exact_out
#print axioms JsProof.JSCert.Source.StringReject.define
#print axioms JsProof.JSCert.Source.StringReject.define_previous
