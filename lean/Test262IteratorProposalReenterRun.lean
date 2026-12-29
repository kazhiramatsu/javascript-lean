import Test262IteratorProposalReenterRealm

set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.IteratorProposalReenter
open Objects
open IteratorTrace (data)
open IteratorProposalGetter (receiver record helper callback)
open IteratorProposalDirect (Actual Arguments context Invoked)
open IteratorProposal (Method)
open IteratorProposalCall (bound linked)
open Iteration.Proposal (Started beginAt validate Fault Plan)

structure Program where
  method : Method
  size : Nat
  error : Fault
  count : Nat
  deriving Repr, Lean.ToExpr

def Program.actual (p : Program) : Actual := ⟨.primitive (.number (.ofNat p.size)),none⟩

def Program.args (p : Program) : Arguments :=
  ⟨p.method,.constant (.whole false p.size),none⟩

def Program.request (p : Program) := p.actual.args p.method

def group : Plan → Bool
  | .chunks _ | .windows .. => true
  | .search .. => false

def check (p : Program) : Bool :=
  match validate p.request with
  | .reject _ => false
  | .accept plan => group plan && decide (p.error = .typeError) && decide (p.count = 1)

theorem started {p : Program} {plan : Plan}
    (valid : validate p.request = .accept plan) (ok : group plan = true) :
    Invoked ops home (.object receiver) true p.args (.normal (.object helper),waiting) ∧
    Started (context ops) home p.request (.object receiver)
      (.normal (some plan.limit,record),ready) := by
  have capture : Iteration.Captured (context ops).hooks home receiver (.normal record,ready) :=
    captured.2
  have opened := Iteration.Proposal.start_iff.mp (Iteration.Proposal.captured valid capture)
  have resolved : bound home p.method = true := by cases p.method <;> rfl
  refine ⟨⟨p.actual,_,rfl,fun _ => linked resolved,opened,?_⟩,opened⟩
  change IteratorProposalDirect.Continued ops (validate p.request)
    (.normal (some plan.limit,record),ready) _
  rw [valid]
  cases plan with
  | search => cases ok
  | chunks => exact .chunks
  | windows => exact .windows

def Verified (p : Program) :=
  ∃ plan, validate p.request = .accept plan ∧
    Invoked ops home (.object receiver) true p.args (.normal (.object helper),waiting) ∧
    home.node callback = none ∧ ready.node helper = none ∧
    Started (context ops) home p.request (.object receiver)
      (.normal (some plan.limit,record),ready) ∧
    Lookup waiting ∧ Lookup counted ∧
    Iteration.Proposal.Group.Resumed machine counted (some (beginAt plan)) .next
      (some (beginAt plan),.typeError,counted) ∧
    Iteration.Proposal.Group.Resumed machine waiting (some (beginAt plan)) .next
      (none,.typeError,finished) ∧
    p.error = .typeError ∧
    (data finished).locals = [("calls",true,.primitive (.number (.ofNat p.count)))] ∧
    (data finished).invalid = false ∧ finished.extra.phase = .completed

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases valid : validate p.request with
  | reject => rw [valid] at ok; cases ok
  | accept plan =>
    rw [valid] at ok
    obtain ⟨first,count⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨grouped,err⟩ := Bool.and_eq_true_iff.mp first
    obtain ⟨creation,capture⟩ := started valid grouped
    obtain ⟨lookup,_,inner⟩ := nested (some (beginAt plan))
    obtain ⟨read,ran,calls,sound,ended⟩ := outer (beginAt plan)
    refine ⟨plan,valid,creation,captured.1,rfl,capture,read,lookup,inner,ran,
      of_decide_eq_true err,?_,sound,ended⟩
    rw [of_decide_eq_true count]
    exact calls

end JsProof.Test262.IteratorProposalReenter
