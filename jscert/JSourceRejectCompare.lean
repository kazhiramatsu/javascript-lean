import JSourceRejectClosed
import JSourceDefineReadonly

/-! At a freshly created string, relate the define attempt to the
    Test262 object engine. Both use the same receiver, key, right-hand
    value, and mode. Observe the internal false result before the
    assignment expression returns its right-hand value. -/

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

theorem StringReject.created (valid : Text.Valid str) (size : str.length ≤ Arrays.maxLength) :
    StringExotic.Created str :=
  StringExotic.created (StringDefine.receiver (p:=⟨true,str,none⟩) valid size)

theorem StringReject.fixed (made : StringExotic.Created str)
    (hit : StringIndex.own str (StringIndex.base (some 70) str) (.string word) = some old) :
    old.configurable = false ∧ (∃ v enum, old = Descriptor.data v false enum false) := by
  have entry : (Receiver.string str).node.own (.string word) = some old :=
    (made.exotic _).trans hit
  rcases StringGet.intact made entry with rfl | ⟨_,rfl⟩ <;> exact ⟨rfl,_,_,rfl⟩

def StringReject.observed (strict : Bool) (call : Calls BoxedBrand.State)
    (str word : Text) (value : Objects.Value) (out : T) (st : E .t_state) : Prop :=
  let world := StringExotic.heap str
  if strict then
    strictSet call world freshId (.string word) value (.object freshId) 3 =
      some (.typeError,world) ∧
    out = done (TypeErrorBox.outHeap st 2) (Concrete.result "throw" (Total.Heap.address 2))
  else
    Objects.Set call world freshId (.string word) value (.object freshId) 3 (.normal false,world) ∧
    out = normalOut st.val no

theorem StringReject.matching (valid : Text.Valid str) (size : str.length ≤ Arrays.maxLength)
    (hit : StringIndex.own str (StringIndex.base (some 70) str) (.string word) = some old)
    (call : Calls BoxedBrand.State) :
    StringReject.observed mode call str word v out.val (StringBox.final valid) ↔
      out = StringReject.ending (StringGet.allocate valid size) mode := by
  have model := StringDefine.readonly (StringReject.created valid size) hit call v (.object freshId)
  cases mode with
  | false =>
    change (_ ∧ out.val = normalOut (StringBox.final valid).val no) ↔ _
    rw [and_iff_right ((model.1 _).mpr rfl),←StringReject.sloppy (StringGet.allocate valid size)]
    exact ⟨Subtype.ext,congrArg Subtype.val⟩
  | true =>
    change (_ ∧ out.val = done (TypeErrorBox.outHeap (StringBox.final valid) 2)
      (Concrete.result "throw" (Total.Heap.address 2))) ↔ _
    rw [and_iff_right model.2,←StringReject.strict (StringGet.allocate valid size)]
    exact ⟨Subtype.ext,congrArg Subtype.val⟩

theorem StringReject.compare (valid : Text.Valid str) (size : str.length ≤ Arrays.maxLength)
    (name : Text.Valid word)
    (hit : StringIndex.own str (StringIndex.base (some 70) str) (.string word) = some old)
    (call : Calls BoxedBrand.State) :
    StringDefine.Run cfg (StringBox.final valid) cx (StringBox.pointer valid)
      (HeapReplay.key name) v (StringDefine.throwing mode) out ↔
    StringReject.observed mode call str word v out.val (StringBox.final valid) :=
  (StringReject.define (StringGet.allocate valid size) rfl name
    (StringReject.fixed (StringReject.created valid size) hit).1 hit).trans
      (StringReject.matching valid size hit call).symm

theorem StringReject.complete (valid : Text.Valid str) (size : str.length ≤ Arrays.maxLength)
    (name : Text.Valid word)
    (hit : StringIndex.own str (StringIndex.base (some 70) str) (.string word) = some old)
    (mode : Bool) (v : Objects.Value) (cfg : Input) (cx : E .t_execution_ctx) :
    ∃ out, StringDefine.Run cfg (StringBox.final valid) cx (StringBox.pointer valid)
      (HeapReplay.key name) v (StringDefine.throwing mode) out ∧
      (∀ call, StringReject.observed mode call str word v out.val (StringBox.final valid)) ∧
      (∀ other, StringDefine.Run cfg (StringBox.final valid) cx (StringBox.pointer valid)
        (HeapReplay.key name) v (StringDefine.throwing mode) other → other = out) := by
  have run := fun out => StringReject.define (mode:=mode) (v:=v) (out:=out)
    (cfg:=cfg) (cx:=cx) (StringGet.allocate valid size) rfl name
    (StringReject.fixed (StringReject.created valid size) hit).1 hit
  exact ⟨_, (run _).mpr rfl,fun call => (StringReject.matching valid size hit call).mpr rfl,
    fun other => (run other).mp⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringReject.created
#print axioms JsProof.JSCert.Source.StringReject.fixed
#print axioms JsProof.JSCert.Source.StringReject.matching
#print axioms JsProof.JSCert.Source.StringReject.compare
#print axioms JsProof.JSCert.Source.StringReject.complete
