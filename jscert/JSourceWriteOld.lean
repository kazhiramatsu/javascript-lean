import JSourceWriteStep

/-! Evaluate the earlier typed method on the same inputs. The outer
    option records whether the earlier own query can return at all.
    A successful earlier hit always names the modern descriptor. -/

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


def StringWrite.prior (j : StringWrite) :=
  UniqueGet.answerAt (StringIndex.base (some 70) j.text) j.text j.word

def StringWrite.Original (j : StringWrite) (cfg : Input) (cx : E .t_execution_ctx)
    (mode : Bool) (out : E .t_out) :=
  StringPut.Original cfg j.before cx j.ptr j.key (.primitive j.value) mode out

theorem StringWrite.hit (j : StringWrite) (older : j.prior = some (some old)) :
    j.current = some old := by
  rw [StringWrite.prior,UniqueGet.answerAt] at older
  rw [StringWrite.current,StringIndex.own]
  split at older <;> rename_i eq
  · rw [eq]
    exact Option.some.inj older
  rw [eq]
  rw [IndexReport.answer] at older
  split at older
  · cases older
  split at older
  · cases older
  exact Option.some.inj older

theorem StringWrite.miss (j : StringWrite) (older : j.prior = some none) :
    (StringIndex.base (some 70) j.text).own (.string j.word) = none := by
  rw [StringWrite.prior,UniqueGet.answerAt] at older
  split at older
  · cases older
  assumption

theorem StringWrite.resolved (j : StringWrite) (run : j.Original cfg cx mode out) :
    ∃ d, j.prior = some d := by
  obtain ⟨_,_,⟨_,prior,own,_⟩,_⟩ := (PutAttempt.dispatch j.heap.state
    j.heap.layout.ready.pointer (text_clean j.word) (StringPut.methods j.heap)
    (StringPut.clean (.primitive j.value)) (StringDefine.clean mode)).mp run
  obtain ⟨d,seen,_⟩ := UniqueGet.forced j.heap.layout j.name own
    (node_eq r832 (both_ok j.heap.layout.ready.pointer (text_clean _)))
  exact ⟨d,seen⟩

theorem StringWrite.previous (j : StringWrite) {d : Option Descriptor}
    (seen : j.prior = some d) :
    j.Original cfg cx mode out ↔ out = j.reply mode d.isNone := by
  cases d with
  | none => exact StringAdd.original j.heap rfl j.name j.licensed seen
  | some desc =>
    have present := j.hit seen
    obtain ⟨_,_,rfl⟩ := (StringReject.fixed (StringReject.created j.valid j.size) present).2
    exact StringPut.previous j.heap j.name seen

theorem StringWrite.original_iff (j : StringWrite) :
    j.Original cfg cx mode out ↔
      ∃ d, j.prior = some d ∧ out = j.reply mode d.isNone := by
  constructor
  · intro run
    obtain ⟨d,seen⟩ := j.resolved run
    exact ⟨d,seen,(j.previous seen).mp run⟩
  · rintro ⟨d,seen,eq⟩
    exact (j.previous seen).mpr eq

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringWrite.hit
#print axioms JsProof.JSCert.Source.StringWrite.miss
#print axioms JsProof.JSCert.Source.StringWrite.resolved
#print axioms JsProof.JSCert.Source.StringWrite.previous
#print axioms JsProof.JSCert.Source.StringWrite.original_iff
