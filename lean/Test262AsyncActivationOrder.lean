import Test262AsyncActivationPost

/-!
The relative order of capability creation, parameter instantiation,
body entry and failure. Separate failure of the awaited operand from
suspension, and preserve the value of the outer binding on abrupt exit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncActivation
inductive Operation where
  | capability
  | initialize
  | invoke (callee : V)
  | body
  | assign (value : Bool)
  | construct (executor : V)
  | reject (reason : Async.Value)
  | awaitSuspend
  deriving DecidableEq

inductive Site where
  | parameter
  | operand (value : Bool)
  deriving DecidableEq

structure Snapshot where
  called : V
  log : List Operation
  result : Async.Outcome
  deriving DecidableEq

def failCall (s : Snapshot) (op : Operation) (target : V) : Option Snapshot :=
  if primitiveFailure target then
    some {s with log := s.log ++ [op,.reject typeError], result := .rejected typeError}
  else none

/-- The two entry points share the fresh capability. Initializer
failure returns without body entry. Operand construction evaluates
the executor check after assigning the outer lexical binding. -/
def evaluate (site : Site) (old : V) : Option Snapshot :=
  let s : Snapshot := ⟨old,[.capability,.initialize],normal⟩
  match site with
  | .parameter =>
    let y := operand .null
    failCall s (.invoke y) y
  | .operand b =>
    let changed := {s with called := .primitive (.flag b), log := s.log ++ [.body,.assign b]}
    let e := operand .missing
    failCall changed (.construct e) e

theorem parameter_fails (strict : Bool) (old : V) :
    evaluate .parameter old = some ⟨old,[.capability,.initialize,.invoke (.primitive .null),
      .reject typeError],(Program.client strict .expectRejection).returned⟩ ∧
    (Program.client strict .expectRejection).returned = .rejected typeError ∧
    (Program.client strict .expectRejection).jobs = [(.expectRejection,.rejected typeError)] :=
  ⟨rfl,rfl,rfl⟩

theorem operand_fails (b : Bool) (old : V) :
    evaluate (.operand b) old = some ⟨.primitive (.flag b),
      [.capability,.initialize,.body,.assign b,.construct .undef,.reject typeError],
      .rejected typeError⟩ := rfl

theorem no_await {site old s} (h : evaluate site old = some s) :
    Operation.awaitSuspend ∉ s.log ∧ s.result = .rejected typeError := by
  cases site
  · rw [(parameter_fails true old).1] at h
    cases h
    refine ⟨?_,rfl⟩
    simp
  · rw [operand_fails] at h
    cases h
    refine ⟨?_,rfl⟩
    simp

def reportFault (b : Bool) : Option Client := do
  let s ← evaluate (.operand b) .undef
  return .orphan (decide (s.called = .primitive (.flag true))) s.result.isRejection

theorem from_body (b : Bool) :
    reportFault b = some (.orphan b true) ∧
    (Client.orphan b true).jobs = [] ∧ (Client.orphan b true).unhandled = [0] := by
  cases b <;> exact ⟨rfl,rfl,rfl⟩

end JsProof.Test262.AsyncActivation
