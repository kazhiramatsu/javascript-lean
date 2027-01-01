import JSourceAddSource
import JSourcePutAfter

/-! A single permission-indexed Put relation on the newly created
    String object. The choice between fresh and refused writes must
    follow from an actual CanPut derivation in either mode. -/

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


structure StringWrite where
  text : Text
  word : Text
  value : Datum
  valid : Text.Valid text
  size : text.length ≤ Arrays.maxLength
  name : Text.Valid word
  licensed : StringExotic.available word = true

def StringWrite.ptr (j : StringWrite) := StringBox.pointer j.valid
def StringWrite.key (j : StringWrite) := HeapReplay.key j.name
def StringWrite.before (j : StringWrite) := StringBox.final j.valid
theorem StringWrite.heap (j : StringWrite) :
    StringGet.Heap j.before j.ptr (StringIndex.base (some 70) j.text) j.text :=
  StringGet.allocate j.valid j.size

def StringWrite.commit (j : StringWrite) :=
  j.heap.layout.ready.put j.name (.fresh (.primitive j.value))

def StringWrite.current (j : StringWrite) :=
  StringIndex.own j.text (StringIndex.base (some 70) j.text) (.string j.word)

def StringWrite.Can (j : StringWrite) (cfg : Input) (cx : E .t_execution_ctx) (out : E .t_out) :=
  PutAttempt.Can cfg j.before cx j.ptr j.key
    (StringOwn.Derives cfg j.before cx j.ptr j.key) out

def StringWrite.Run (j : StringWrite) (cfg : Input) (cx : E .t_execution_ctx)
    (mode enabled : Bool) (out : E .t_out) : Prop :=
  if enabled then
    StringAdd.Run cfg j.before cx j.ptr j.key j.value mode out
  else
    holds (F.object_method_4 F.object_put__0 j.before j.ptr F.builtin_put_default_0) ∧
    j.Can cfg cx (F.out_ter_2 j.before F.false_0) ∧
    Execution.Derives cfg (.expr j.before cx (F.spec_object_put_2_6 (F.value_object_1 j.ptr)
      j.ptr j.key (StringPut.item (.primitive j.value)) (StringDefine.throwing mode)
      (F.out_ter_2 j.before F.false_0)) out)

def StringWrite.reply (j : StringWrite) (mode enabled : Bool) :=
  if enabled then F.out_void_1 j.commit else StringPut.result j.heap mode

theorem StringWrite.can_iff (j : StringWrite) :
    j.Can cfg cx out ↔ out = F.out_ter_2 j.before (StringDefine.throwing j.current.isNone) := by
  cases seen : j.current with
  | some d => exact StringPut.query j.valid j.size j.name seen
  | none =>
    exact StringAdd.can_put j.heap rfl (word:=j.word) rfl j.licensed
      (fun _ => StringDefine.query_iff j.heap j.name seen)

theorem StringWrite.refused (j : StringWrite) :
    j.Run cfg cx mode false out ↔ j.current.isNone = false ∧
      StringPut.Run cfg j.before cx j.ptr j.key (.primitive j.value) mode out := by
  constructor
  · rintro ⟨dispatch,can,next⟩
    refine ⟨?_,dispatch,_,can,next⟩
    have eq := (j.can_iff).mp can
    cases h : j.current.isNone with
    | false => rfl
    | true =>
      rw [h] at eq
      exact (Property.off_rejected (st:=j.before)
        ((congrArg Subtype.val eq).trans (FreshDefine.success j.heap.state.clean))).elim
  · rintro ⟨no,dispatch,prior,can,next⟩
    have same : prior = F.out_ter_2 j.before F.false_0 := by
      have eq := j.can_iff.mp can
      rw [no] at eq
      exact eq
    subst prior
    exact ⟨dispatch,can,next⟩

theorem StringWrite.run_iff (j : StringWrite) :
    j.Run cfg cx mode enabled out ↔
      enabled = j.current.isNone ∧ out = j.reply mode enabled := by
  cases enabled with
  | false =>
    rw [j.refused,eq_comm (a:=false)]
    apply and_congr_right
    intro disabled
    cases seen : j.current with
    | none => rw [seen] at disabled; cases disabled
    | some d => exact StringPut.closed j.valid j.size j.name seen
  | true =>
    change StringAdd.Run cfg j.before cx j.ptr j.key j.value mode out ↔ _
    rw [StringWrite.key,StringAdd.run_iff j.heap rfl j.name j.licensed]
    exact and_congr_left' (by simp [StringWrite.current])

theorem StringWrite.total (j : StringWrite) (cfg : Input) (cx : E .t_execution_ctx) (mode : Bool) :
    j.Run cfg cx mode j.current.isNone (j.reply mode j.current.isNone) :=
  j.run_iff.mpr ⟨rfl,rfl⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringWrite.heap
#print axioms JsProof.JSCert.Source.StringWrite.can_iff
#print axioms JsProof.JSCert.Source.StringWrite.refused
#print axioms JsProof.JSCert.Source.StringWrite.run_iff
#print axioms JsProof.JSCert.Source.StringWrite.total
