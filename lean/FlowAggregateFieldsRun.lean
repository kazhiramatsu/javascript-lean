import FlowAggregateFieldsBuild
import FlowSeries

/-!
For an absent message the own-property check is read-only. A supplied
message runs the descriptor helper, including restoration and deletion.
Every trace determines the exact receiver and final heap, and preserves
the old inputs so the next constructor may run on the same heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AggregateFieldsComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key)
open Values (Text)
open ErrorBrandComposition (place place_iff)
open ErrorRender (text noGetters)
open ErrorRenderComposition (normal normal_iff read read_iff)
open ErrorIdentity (seed Ready)
open ErrorCauseComposition (define define_iff probe probe_iff slot slot_iff)
open ErrorCause (Changed hidden errorsKey)
open AggregateFields (V Message Store Test Copied Expected Field ctor empty)
open Objects.ErrorText (messageKey)
open GlobalVisibility (ascii)
variable {h t : Store} {i j : ObjectId} {m : Message} {x : Test}
  {xs ys : List Test} {e : Expected} {k : Field}

open AggregateFields (result resultObject Ran)

theorem gated {A : Type} {b : Bool} {plan : Code Store A} {a : A} :
    Trace (require (b = true) plan) h a t ↔ b = true ∧ Trace plan h a t := by
  rw [Trace,Flow.VM.execution_iff,require_iff,Trace,Flow.VM.execution_iff]

theorem frame {s : Text} {v : V} (ok : Trace (probe i s v) h () t) : Changed h t i := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,same⟩ := probe_iff.mp ok
  exact same

def verify (i : ObjectId) : Option Expected → Code Store Unit
  | none => slot i messageKey none
  | some exp => require (exp.flags.valid = true) (probe i (ascii "message") (text exp.value))

theorem verify_iff (made : Copied h x.msg) :
    Trace (verify (AggregateFields.id h x.msg) x.expectation) (result h x.msg) () t ↔
      x.observed h t ∧ Changed (result h x.msg) t (AggregateFields.id h x.msg) := by
  obtain ⟨msg,expectation⟩ := x
  cases expectation with
  | none =>
    rw [verify,slot_iff]
    constructor
    · rintro ⟨⟨o,node,absent⟩,rfl⟩
      cases Option.some.inj (node.symm.trans made.node)
      exact ⟨⟨rfl,absent⟩,.refl _ _⟩
    · rintro ⟨⟨rfl,absent⟩,_⟩; exact ⟨⟨_,made.node,absent⟩,rfl⟩
  | some exp =>
    rw [verify,gated,ErrorCause.matches_iff]
    constructor
    · rintro ⟨attr,path⟩
      have done := probe_iff.mp path
      obtain ⟨o,node,present⟩ := done.1
      cases Option.some.inj (node.symm.trans made.node)
      exact ⟨⟨attr,present,done⟩,frame path⟩
    · rintro ⟨⟨attr,_,done⟩,_⟩; exact ⟨attr,probe_iff.mpr done⟩

def execute (x : Test) : Code Store Unit :=
  require (x.msg.good = true) <| (build x.msg).bind fun id => verify id x.expectation

theorem execute_iff (ok : Ready h) : Trace (execute x) h () t ↔ Ran h x t := by
  rw [execute,gated,bind_iff]
  constructor
  · rintro ⟨allowed,_,_,path,seen⟩
    obtain ⟨rfl,rfl⟩ := (build_iff ok allowed).mp path
    have made := AggregateFields.copy ok allowed
    obtain ⟨observed,only⟩ := (verify_iff made).mp seen
    exact ⟨allowed,made,observed,only⟩
  · intro run
    exact ⟨run.allowed,_,_,built run.built,
      (verify_iff run.built).mpr ⟨run.observed,run.unchanged⟩⟩

theorem ready (r : Ran h x t) : Ready t :=
  ErrorCause.after_edit r.built.valid r.built.began.setup.length r.unchanged

def run (xs : List Test) : Code Store Unit := Flow.Series.compile execute xs

theorem append : Trace (run (xs ++ ys)) h () t ↔
    ∃ mid, Trace (run xs) h () mid ∧ Trace (run ys) mid () t := Flow.Series.trace_append

theorem run_iff (ok : Ready h) : Trace (run xs) h () t ↔ AggregateFields.Sequence h xs t := by
  induction xs generalizing h with
  | nil => exact ⟨fun path => by cases (done_iff.mp path).2; exact .nil,
      fun ran => by cases ran; exact done_iff.mpr ⟨rfl,rfl⟩⟩
  | cons x xs ih =>
    constructor
    · intro path
      obtain ⟨_,first,tail⟩ := then_iff.mp path
      have ran := (execute_iff ok).mp first
      exact .cons ran ((ih (ready ran)).mp tail)
    · intro done
      cases done with
      | cons first tail =>
        exact then_iff.mpr ⟨_,(execute_iff ok).mpr first,(ih (ready first)).mpr tail⟩

theorem preserves (start : Ready h) (path : Trace (run xs) h () t) :
    Ready t ∧ ErrorCause.Extension h t := by
  have ran := (run_iff start).mp path
  refine ⟨?_,ran.ext⟩
  clear path
  induction ran with
  | nil => exact start
  | cons first _ ih => exact ih (ready first)

end JsProof.Test262.AggregateFieldsComposition
