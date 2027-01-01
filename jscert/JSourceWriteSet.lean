import JSourceWriteStep

/-! The predicted result can be tested against either Set on its
    own or strict assignment. Both directions retain the whole
    state, and the callback implementation is arbitrary. -/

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


def StringWrite.setup (j : StringWrite) (enabled : Bool) : Setup :=
  ⟨true,j.text,if enabled then some (j.word,j.value) else none⟩

def StringWrite.world (j : StringWrite) (enabled : Bool) := (j.setup enabled).after

def StringWrite.assigned (j : StringWrite) (enabled : Bool) : Objects.Completion Objects.Value :=
  if enabled then .normal (.primitive j.value) else .typeError

theorem StringWrite.fresh (j : StringWrite) (absent : j.current = none) :
    DescriptorScripts.freshField j.word = true := by
  have licensed := j.licensed
  rw [StringExotic.available,Bool.or_eq_true,decide_eq_true_eq] at licensed
  rcases licensed with length | ok
  · unfold StringWrite.current at absent
    rw [length] at absent
    cases absent
  exact ok

theorem StringWrite.created (j : StringWrite) (absent : j.current = none)
    (cfg : Input) (cx : E .t_execution_ctx) (mode : Bool) :
    StringAdd.Frame cfg cx mode (j.setup true) j.commit j.ptr := by
  refine ⟨j.valid,j.size,StringGet.invoked cfg cx j.valid,StringGet.starts cfg cx j.valid,
    rfl,(fun h => nomatch h),?_⟩
  intro word x eq
  change some (j.word,j.value) = some (word,x) at eq
  cases eq
  exact ⟨rfl,j.fresh absent,j.name,(StringAdd.run_iff j.heap rfl j.name j.licensed).mpr ⟨absent,rfl⟩⟩

theorem StringWrite.set (j : StringWrite) (call : Calls BoxedBrand.State) :
    let initial := StringExotic.heap j.text
    let accepted := j.current.isNone
    (∀ result, Objects.Set call initial freshId (.string j.word) (.primitive j.value)
      (.object freshId) 3 result ↔ result = (.normal accepted,j.world accepted)) ∧
    strictSet call initial freshId (.string j.word) (.primitive j.value) (.object freshId) 3 =
      some (j.assigned accepted,j.world accepted) := by
  intro initial accepted
  unfold accepted
  cases seen : j.current with
  | some d =>
    exact StringDefine.readonly (StringReject.created j.valid j.size) seen call
      (.primitive j.value) (.object freshId)
  | none =>
    have defn := StringAdd.frame_iff.mp (j.created seen {} (F.execution_ctx_initial_1 F.false_0) false)
    have model := StringDefine.set_all defn (word:=j.word) (x:=j.value) rfl call
    exact ⟨model.1,model.2.1⟩

theorem StringWrite.set_iff (j : StringWrite) (call : Calls BoxedBrand.State) :
    j.Run cfg cx mode enabled out ↔
      Objects.Set call (StringExotic.heap j.text) freshId (.string j.word) (.primitive j.value)
        (.object freshId) 3 (.normal enabled,j.world enabled) ∧ out = j.reply mode enabled := by
  rw [j.run_iff,(j.set call).1]
  simp [Prod.mk.injEq]
  exact fun _ eq => congrArg j.world eq

theorem StringWrite.strict_iff (j : StringWrite) (call : Calls BoxedBrand.State) :
    j.Run cfg cx true enabled out ↔
      strictSet call (StringExotic.heap j.text) freshId (.string j.word) (.primitive j.value)
        (.object freshId) 3 = some (j.assigned enabled,j.world enabled) ∧
      out = j.reply true enabled := by
  rw [j.run_iff,(j.set call).2]
  apply and_congr_left'
  cases enabled <;> cases j.current.isNone <;> simp [StringWrite.assigned]

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringWrite.fresh
#print axioms JsProof.JSCert.Source.StringWrite.created
#print axioms JsProof.JSCert.Source.StringWrite.set
#print axioms JsProof.JSCert.Source.StringWrite.set_iff
#print axioms JsProof.JSCert.Source.StringWrite.strict_iff
