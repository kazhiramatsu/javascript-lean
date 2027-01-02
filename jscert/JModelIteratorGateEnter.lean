import JModelIteratorGateConvert
import JModelIteratorDispose

/-!
A primitive receiver never evaluates a conversion. On an object, next can be captured only after successful validation. Failure instead gives the close path the original exception and post-conversion heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorGate
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
variable {S : Type}
open Iteration.Guard (Edition Need Limit)
open Assignment.Closing (returnKey)
open IteratorConversion (V)
variable {c : Iteration.Guard.Context S} {ed : Edition} {need : Need}
  {h t : Heap S} {arg : V} {i : ObjectId}

abbrev Checked := Objects.Completion (Option Limit × Record)

def after (context : Iteration.Guard.Context S) (i : ObjectId) :
    Objects.Completion (Option Limit) → Code (Heap S) Checked
  | .normal k => (Flow.TypedSequence.capture context.hooks i).bind fun reply =>
    .done (reply.map fun r => (k,r))
  | .typeError => IteratorReturn.close context.hooks i .typeError
  | .throwValue e => IteratorReturn.close context.hooks i (.throwValue e)

theorem after_eq (context : Iteration.Guard.Context S) (i : ObjectId)
    (exit : Objects.Completion (Option Limit)) (t : Heap S) :
    effect (after context i exit) t = Iteration.Guard.after context i (exit,t) := by
  cases exit with
  | normal k =>
    rw [after,sequence,Flow.TypedSequence.capture_effect,Iteration.Guard.after]
    cases Iteration.direct context.hooks t i <;> rfl
  | _ => exact IteratorReturn.close_eq _ _ _ _

def enter (context : Iteration.Guard.Context S) (ed : Edition) (need : Need) (arg : V) :
    V → Code (Heap S) Checked
  | .object i => (validate context ed arg need).bind (after context i)
  | _ => .done .typeError

theorem enter_eq (context : Iteration.Guard.Context S) (ed : Edition)
    (need : Need) (arg self : V) (h : Heap S) :
    effect (enter context ed need arg self) h =
      Iteration.Guard.enter context ed need h arg self := by
  cases self with
  | object i =>
    rw [enter,sequence,validate_eq,Iteration.Guard.enter]
    apply continue_eq
    rintro ⟨r,t⟩
    exact after_eq context i r t
  | _ => rfl

theorem enter_iff {self : V} {out : Checked} :
    Ends (enter c ed need arg self) h out t ↔
      Iteration.Guard.Entered c ed need h arg self (out,t) := by
  rw [relation,Flow.Linear.runs_iff,enter_eq,Iteration.Guard.enter_iff]

theorem successful {r : Record} {k : Option Limit} :
    Ends (enter c ed need arg (.object i)) h (.normal (k,r)) t ↔
      ∃ u, Ends (validate c ed arg need) h (.normal k) u ∧
        Ends (Flow.TypedSequence.capture c.hooks i) u (.normal r) t := by
  rw [enter_iff]
  constructor
  · intro ok
    obtain ⟨u,valid,got⟩ := Iteration.Guard.captured_only_after_success ok
    exact ⟨u,validate_iff.mpr valid,Flow.Linear.trace_iff.mpr
      ((Flow.TypedSequence.capture_effect _ _ _).trans (Iteration.direct_iff.mpr got))⟩
  · rintro ⟨u,valid,got⟩
    exact .object (validate_iff.mp valid) (.captured (Iteration.direct_iff.mp
      ((Flow.TypedSequence.capture_effect _ _ _).symm.trans (Flow.Linear.trace_iff.mp got))))

theorem large {n err u} {got : Outcome S V}
    (largeNumber : Iteration.Guard.tooLarge n = true)
    (coerce : Strings.Coerced c.numeric h arg .number c.numeric.codec.asNumber (.normal n,t))
    (alloc : c.rangeError t = (err,u))
    (read : Get c.hooks.call u i returnKey (.object i) u.nodes.length got) :
    Ends (enter c .draft .limit arg (.object i)) h (.throwValue err)
      (Assignment.Closing.invoke c.hooks i got).2 :=
  Flow.Linear.trace_iff.mpr ((enter_eq _ _ _ _ _ _).trans
    (Iteration.Guard.large_limit_closes largeNumber coerce alloc read))

end JsProof.JSCert.Registered.IteratorGate
