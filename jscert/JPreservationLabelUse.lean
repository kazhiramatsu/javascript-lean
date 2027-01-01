import JPreservationLabelExample
import JPreservationCatchInitial
import JPreservationEquivalence

/-!
End-to-end break regressions. The nested throwing try would allocate
two environments when reached. Behind the labelled break the only
possible final heap is the original one.
-/
namespace JsProof.JSCert.Typed.Invariant.Labeled
open Concrete Total Window Control Sequence
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

theorem skip_suffix (cfg : Input) {st : St} {cx : Ctx} {outer inner : E .t_string}
    (state : StateOK st.val) (context : Context st.val cx.val)
    (a : Name outer.val) (b : Name inner.val) (ne : inner.val ≠ outer.val)
    (tail : List Stmt) (source : ∀ item ∈ tail, Source .t_stat item.val) :
    Effect cfg st.val cx.val (bypass outer inner tail) st.val (result "normal" (cx.val.atN 2)) :=
  bypass_effect (st := st) (cx := cx) (outer := outer) (inner := inner)
    (execution_projects cfg) state context a b ne tail source

def y : E .t_string := ⟨units [121],.utf16 _ (by simp)⟩
def skipProgram (abrupt : Bool) := bypass Catch.x y [Catch.nested Catch.x abrupt]

theorem skipped_effect (cfg : Input) (abrupt : Bool) :
    Effect cfg initial Catch.initialCtx.val (skipProgram abrupt) initial
      (result "normal" (loc 21)) := by
  have active := Catch.trial_effect (execution_projects cfg) abrupt
  have inner : Name y.val := ⟨[121],rfl,by simp [Values.Text.Valid],by decide⟩
  have different : y.val ≠ Catch.x.val := by
    intro eq
    change units [121] = units [120] at eq
    cases eq
  have inactive := skip_suffix (st := F.state_initial_0) (cx := Catch.initialCtx)
    (outer := Catch.x) (inner := y) cfg initial_typed_state active.context
    Catch.x_valid inner different [Catch.nested Catch.x abrupt]
    (by intro stmt mem; rw [List.mem_singleton.mp mem]; exact active.source)
  rw [state_projection,Catch.initial_receiver] at inactive
  exact inactive

theorem not_allocated (cfg : Input) (abrupt : Bool) :
    (∃ o, Runs cfg initial Catch.initialCtx.val (skipProgram abrupt) o) ∧
    (∀ o, Runs cfg initial Catch.initialCtx.val (skipProgram abrupt) o →
       o = normalOut initial (loc 21) ∧ o.atN 0 ≠ Catch.twice) := by
  have eff := skipped_effect cfg abrupt
  refine ⟨⟨_,eff.witness⟩,?_⟩
  intro o run
  have exact := eff.force run
  refine ⟨exact,?_⟩
  rw [exact]
  exact ((Catch.observed Heap.allocation_start Catch.x.val).changed Heap.allocation_start).symm

end JsProof.JSCert.Typed.Invariant.Labeled
