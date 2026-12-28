import Test262AsyncYieldMethodAwaitRules

/-!
The delegate produces one of five distinct outcomes. An absent
return method still awaits the argument before completing. A caught
exception resumes through the explicit return continuation.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncYieldMethod
open Async (Outcome unitResult)

inductive Send (s : State) (f i : Nat) : Transfer → State → Ops → Prop
  | record {id t ops} : Wait s f (.record i id) (.object id) t ops →
      Send s f i (.record id) t ops
  | recovered {e t ops} : Wait s f (.explicit i) e t ops → Send s f i (.recovered e) t ops
  | absent {v t ops} : Wait s f (.missing i) v t ops → Send s f i (.absent v) t ops
  | yield {v t ops} : Delivery s i v false t ops → Send s f i (.yielded v) t ops
  | reject {e t ops} : Rejection s i e t ops → Send s f i (.reject e) t ops

inductive TransferJob (s : State) (f i : Nat) : Transition → State → Ops → Prop
  | send {c h t ops} : Send {s with heap := h} f i c t ops →
      TransferJob s f i (some (c,h)) t ops

theorem transfer_iff {s f i tr t ops} :
    transfer s f i tr = some (t,ops) ↔ TransferJob s f i tr t ops := by
  constructor
  · intro h
    obtain ⟨⟨c,heap⟩,ok,h⟩ := AsyncEdge.bind_some h
    subst tr
    apply TransferJob.send
    cases c with
    | record => exact .record (wait_iff.mp h)
    | recovered => exact .recovered (wait_iff.mp h)
    | absent => exact .absent (wait_iff.mp h)
    | yielded => exact .yield (resolve_iff.mp h)
    | reject => exact .reject (reject_iff.mp h)
  · rintro ⟨step⟩
    cases step with
    | record h | recovered h | absent h => exact wait_iff.mpr h
    | yield h => exact resolve_iff.mpr h
    | reject h => exact reject_iff.mpr h

inductive ResumeRecord (form : Form) (s : State) (f i id : Nat) : Async.Value → State → Ops → Prop
  | resume {t ops} : TransferJob s f i (afterRecord form s.heap id) t ops →
      ResumeRecord form s f i id (.object id) t ops

theorem record_iff {form s f i id v t ops} :
    resumeRecord form s f i id v = some (t,ops) ↔ ResumeRecord form s f i id v t ops := by
  constructor
  · intro h
    obtain ⟨_,ok,h⟩ := AsyncEdge.bind_some h
    rw [(Async.Value.same_iff ..).mp (AsyncEdge.guard_true ok)]
    exact .resume (transfer_iff.mp h)
  · rintro ⟨step⟩
    rw [resumeRecord,AsyncEdge.allowed ((Async.Value.same_iff ..).mpr rfl)]
    exact transfer_iff.mpr step

inductive Unwrap (s : State) (f i : Nat) (v : Async.Value) : State → Ops → Prop
  | issueReturn {x t ops} : argument v = some x →
      TransferJob s f i (issue s.heap .leave x) t ops → Unwrap s f i v t ops

theorem unwrap_iff {s f i v t ops} : resumeReturn s f i v = some (t,ops) ↔ Unwrap s f i v t ops := by
  constructor
  · intro h
    obtain ⟨_,arg,h⟩ := AsyncEdge.bind_some h
    exact .issueReturn arg (transfer_iff.mp h)
  · rintro ⟨arg,step⟩
    rw [resumeReturn,arg]
    exact transfer_iff.mpr step

inductive Finish (s : State) (i : Nat) (v : Async.Value) : State → Ops → Prop
  | complete {x t ops} : argument v = some x → Delivery s i x true t ops → Finish s i v t ops

theorem finish_iff {s i v t ops} : finishReturn s i v = some (t,ops) ↔ Finish s i v t ops := by
  constructor
  · intro h
    obtain ⟨_,arg,h⟩ := AsyncEdge.bind_some h
    exact .complete arg (resolve_iff.mp h)
  · rintro ⟨arg,step⟩
    rw [finishReturn,arg]
    exact resolve_iff.mpr step

end JsProof.Test262.AsyncYieldMethod
