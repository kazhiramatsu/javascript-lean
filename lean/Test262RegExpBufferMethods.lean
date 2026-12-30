import Test262RegExpBufferView
import ObjectRegExpBufferEntry

/-! Resolve inherited exec and test before running the primitive
observation. On pristine receivers the getter lookup and the internal
RegExpExec both reach the original exec intrinsic. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpBufferCall
open Objects RegExpBuffer
open Values (Text Number)
open RegExpExec (lastKey)
open StringScripts (World getter)
open RegExpSteps (ops)
open RegExpTemplate (path text)
open RegExpMatch (Resolved)
open RegExpCore (AnswerId Materialized Hit Result last)
open StringFlags (prototype)
open RegExpCursor (Method)
open StringMatchIterator (builtinExec)
open RegExpIterator (functionPrototype)
open RegExpExec (execKey)
open Objects.RegExpUnit (test)
open Outcome (after)

def parent := (RegExpTemplate.initial.node prototype).getD {}
def Pristine (h : World) := h.node prototype = some parent

theorem preserved {h t : World} {i} (same : Frame h i t)
    (ok : Pristine h) (apart : prototype ≠ i) : Pristine t := same apart ok

theorem fresh_proto :
    Pristine (RegExpTemplate.initial.allocate (holder 0)).2 ∧
    prototype ≠ RegExpTemplate.initial.nodes.length :=
  ⟨Heap.allocate_preserves (h := RegExpTemplate.initial)
    (i := prototype) (o := parent) rfl _,by decide⟩

theorem lookup {h : World} {i : ObjectId} {n : Nat}
    (old : h.node i = some (holder n)) (proto : Pristine h) (m : Method) :
    (m.lookup i).Read h := by
  unfold Pristine at proto
  apply get_iff.mpr
  change get getter h i m.target.1 (.object i) 3 = some (.normal (.object m.target.2),h)
  cases m <;> rw [Objects.get,Objects.search,old]
  · change get getter h prototype execKey (.object i) 2 = _
    rw [Objects.get,Objects.search,proto];rfl
  · change get getter h prototype (PrimitiveHome.key "test") (.object i) 2 = _
    rw [Objects.get,Objects.search,proto];rfl

def slots (i : ObjectId) (p : Rule) : RegExpBuffer.Slots :=
  fun j => if j = i then some p else none

theorem invoked {s : Text} {p n e m} (ok : Called p s n e m) {h : World} {i : ObjectId}
    (old : h.node i = some (holder n)) (proto : Pristine h) :
    (Method.test.lookup i).Read h ∧ (Method.exec.lookup i).Read h ∧
    ∃ a t, RegExpBuffer.exec ops (slots i p) h (.object i) (text s) = some (.normal a,t) ∧
      test (RegExpBuffer.dispatch ops (slots i p) builtinExec) h (.object i) (text s) =
        some (.normal a.isSome,t) ∧ t.node i = some (holder m) ∧ Frame h i t ∧ Observed t a e := by
  obtain ⟨a,t,ran,rest⟩ := ok old
  have valid : Text.Representable s :=
    ⟨RegExpUnicode.valid (Bool.and_eq_true_iff.mp ran.1).1,
      (of_decide_eq_true (Bool.and_eq_true_iff.mp ran.1).2).1⟩
  have branded : slots i p i = some p := by rw [slots,ite_eq_left rfl]
  have brand := lookup old proto .exec
  have same := RegExpBuffer.test_agrees (ops := ops) (fn := builtinExec) valid branded brand
  have primary : RegExpBuffer.exec ops (slots i p) h (.object i) (Strings.Composition.text s) =
      some (.normal a,t) := by
    rw [RegExpBuffer.exec,branded,Strings.Composition.as_text valid]
    exact run_iff.mpr ran
  rw [primary] at same
  exact ⟨lookup old proto .test,brand,a,t,primary,same,rest⟩

end JsProof.Test262.RegExpBufferCall
