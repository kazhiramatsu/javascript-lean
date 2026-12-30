import Test262SmDispatchMachine

/-!
Lookup of the outer throw is distinct from a saved builtin bound to a specific receiver. Removing the inherited delegate method triggers return with no arguments, then TypeError. A second throw on the closed outer generator bypasses delegation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmDispatch
open Objects YieldDelegate
open GeneratorMeta (flag)

def noMethod (s : Inner) := {s with ownThrow := false, prototype := Slot.absent}
def shut (s : Inner) : Inner :=
  {s with point := .closed, done := flag true, last := .undef, counter := s.counter+1}

theorem missing_closes (s : Inner) (captured v : V) :
    Trace dispatch (noMethod s) (resume ⟨0,captured⟩ ⟨.raise,v⟩)
      ⟨.abrupt (.typeError .missingThrow),shut (noMethod s),
        [⟨.get 0 .raise,.ok .undef⟩,
         ⟨.get 0 .leave,.ok (.object 6)⟩,
         ⟨.call .close 0 (.object 6) [],.ok (.object (s.counter+7))⟩]⟩ := by
  apply transact_iff.mp
  rfl

inductive Suspension where
  | start | waiting (record : Record) | closed

structure State where
  inner : Inner
  outer : Suspension := .start
  bound : Option Nat := none

inductive Action where
  | next | direct (n : Nat) | bound
  deriving Lean.ToExpr

inductive Outcome where
  | result (v done : V)
  | error (e : Fault)

inductive Plan where
  | bypass (outcome : Outcome)
  | live (p : Phase)

def prepare (s : State) (cmd : Action) : Option Plan := do
  let sent ← match cmd with
    | .next => pure none
    | .direct n => do
      let .builtin := s.inner.prototype | none
      pure (some n)
    | .bound => do pure (some (← s.bound))
  match s.outer,sent with
  | .start,none => pure (.live (.method 0))
  | .closed,none => pure (.bypass (.result .undef (flag true)))
  | .closed,some n | .start,some n => pure (.bypass (.error (.user (natural n))))
  | .waiting r,none => pure (.live (resume r ⟨.next,.undef⟩))
  | .waiting r,some n => pure (.live (resume r ⟨.raise,natural n⟩))

def deliver (s : State) (r : Receipt Inner) : Option (Outcome × State) := do
  match r.outcome with
  | .yield saved i =>
    guard (i = r.state.counter+6)
    pure (.result r.state.last r.state.done,{s with inner := r.state, outer := .waiting saved})
  | .normal v | .returned v =>
    pure (.result v (flag true),{s with inner := r.state,outer := .closed})
  | .abrupt e => pure (.error e,{s with inner := r.state,outer := .closed})

def request (s : State) (cmd : Action) : Option (Outcome × State) := do
  match ← prepare s cmd with
  | .bypass out => pure (out,{s with outer := .closed})
  | .live p => deliver s (← transact dispatch s.inner p)

inductive Requested (s : State) (cmd : Action) : Outcome × State → Prop where
  | bypass (prep : prepare s cmd = some (.bypass out)) :
    Requested s cmd (out,{s with outer := .closed})
  | delegated (prep : prepare s cmd = some (.live p))
      (work : Trace dispatch s.inner p r) (done : deliver s r = some ans) :
    Requested s cmd ans

theorem requested_iff {s cmd ans} : request s cmd = some ans ↔ Requested s cmd ans := by
  constructor
  · intro ok
    obtain ⟨plan,prep,next⟩ := unpack ok
    cases plan with
    | bypass out => cases next;exact .bypass prep
    | live p =>
      obtain ⟨receipt,ran,done⟩ := unpack next
      exact .delegated prep (transact_iff.mp ran) done
  · intro evidence
    cases evidence with
    | bypass prep => rw [request,prep];rfl
    | delegated prep ran done =>
      rw [request,prep]
      change (transact dispatch s.inner _ >>= deliver s) = _
      rw [transact_iff.mpr ran];exact done

theorem closed_again (s : State) (n : Nat) :
    request {s with outer := .closed,bound := some n} .bound =
      some (.error (.user (natural n)),{s with outer := .closed,bound := some n}) := rfl

theorem removed (s : State) (captured : V) (n : Nat) :
    request ⟨noMethod s.inner,.waiting ⟨0,captured⟩,some n⟩ .bound =
      some (.error (.typeError .missingThrow),⟨shut (noMethod s.inner),.closed,some n⟩) :=
  requested_iff.mpr (.delegated rfl (missing_closes s.inner captured (natural n)) rfl)

end JsProof.Test262.SmDispatch
