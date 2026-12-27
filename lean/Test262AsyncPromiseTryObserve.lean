import Test262AsyncPromiseTrySynchronous

/-!
asyncTest observes fulfillment by calling $DONE without an argument. Rejection passes the original reason. throwsAsync requires a rejection carrying the expected constructor, even if an unrelated value is truthy.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseTry
open PromiseMethod (World Pair Segment)
open Async (Outcome)

def isTestError : Outcome → Bool
  | .rejected (.testError _) => true
  | _ => false

theorem isTestError_iff (r : Outcome) :
    isTestError r = true ↔ ∃ n, r = .rejected (.testError n) := by
  constructor
  · intro ok
    cases r with
    | fulfilled => cases ok
    | rejected v =>
      cases v with
      | testError id => exact ⟨id,rfl⟩
      | _ => cases ok
  · rintro ⟨_,rfl⟩; rfl

def matchResult (c : Client) (r : Outcome) : Bool :=
  match c with
  | .direct => decide (r = Async.unitResult)
  | .same v => decide (r = .fulfilled v)
  | .caught _ v => decide (r = .rejected v)
  | .throws => isTestError r

def Matches (c : Client) (r : Outcome) : Prop :=
  match c with
  | .direct => r = Async.unitResult
  | .same v => r = .fulfilled v
  | .caught _ v => r = .rejected v
  | .throws => ∃ n, r = .rejected (.testError n)

theorem matchResult_iff (c : Client) (r : Outcome) : matchResult c r = true ↔ Matches c r := by
  cases c with
  | throws => exact isTestError_iff _
  | _ => rw [matchResult,Matches,decide_eq_true_eq]

def check (c : Client) (s : World) (r : Outcome) : Outcome × World :=
  match c,r with
  | .same _,.rejected _ => (r,s)
  | .caught ..,.fulfilled _ => callback (s.log (.argumentCount 1)) [] .raiseTest
  | _,_ => test (s.log (.argumentCount 1)) (matchResult c r)

theorem check_segment (c : Client) (s : World) (r : Outcome) :
    Segment s (check c s r).2 := by
  have event := Segment.log s (.argumentCount 1) rfl (fun _ => rfl)
  cases c <;> cases r <;> first
    | exact Segment.refl _
    | exact event.trans (Segment.object _)
    | exact event.trans (test_segment _ _)

def hostArgument : Outcome → Async.Value
  | .fulfilled _ => Async.undef
  | .rejected v => v

def report (s : World) (r : Outcome) : World :=
  (s.log (.argumentCount 1)).report (hostArgument r)

theorem report_segment (s : World) (r : Outcome) : Segment s (report s r) :=
  (Segment.log s (.argumentCount 1) rfl (fun _ => rfl)).trans (Segment.report _ _)

theorem normal_report (s : World) (v : Async.Value) :
    (report s (.fulfilled v)).host.reports = s.host.reports ++ [Async.undef] := rfl

theorem abrupt_report (s : World) (v : Async.Value) :
    (report s (.rejected v)).host.reports = s.host.reports ++ [v] := rfl

end JsProof.Test262.AsyncPromiseTry
