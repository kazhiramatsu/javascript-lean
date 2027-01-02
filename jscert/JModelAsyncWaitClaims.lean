import JModelAsyncWaitDrain

/-!
Run SameValue checks in source order. A missing element and a wrong
value both reject the assertion promise. A failed comparison skips
all later claims and still feeds the signal reaction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitClaims
open Test262 Test262.AsyncAtomicImmediate
open Values (Datum)
open Flow.Linear (Code machine effect)
variable {xs : List Datum} {claims : List Assertion} {s t : Ledger}
  {r : Async.Outcome} {out : ResultLog}

def check (xs : List Datum) : List Assertion → Code Ledger Async.Outcome
  | [] => .done unitResult
  | a :: more =>
    .read fun _ => match atIndex xs a.index with
      | none => .done failedResult
      | some value =>
        if Harness.same value a.expected then check xs more else .done failedResult

theorem check_eq (xs : List Datum) (claims : List Assertion) (s : Ledger) :
    effect (check xs claims) s = some (asserted xs claims,s) := by
  induction claims with
  | nil => rfl
  | cons a claims ih =>
    rw [check,effect,asserted,List.all_cons,Assertion.check]
    cases atIndex xs a.index with
    | none => rfl
    | some v =>
      change effect (if Harness.same v a.expected then check xs claims else .done failedResult) s =
        some ((if (Harness.same v a.expected && claims.all (Assertion.check xs)) then
          unitResult else failedResult),s)
      cases Harness.same v a.expected with
      | false => rfl
      | true => exact ih

theorem check_iff : Flow.Runs machine (check xs claims) s r t ↔ asserted xs claims = r ∧ s = t := by
  rw [Flow.Linear.runs_iff,check_eq,Option.some.injEq,Prod.mk.injEq]

theorem passed : Flow.Runs machine (check xs claims) s unitResult s ↔ Verified xs claims := by
  rw [check_iff,and_iff_left rfl,asserted_iff]

theorem stopped {a : Assertion} (failed : atIndex xs a.index ≠ some a.expected) :
    Flow.Runs machine (check xs (a :: claims)) s failedResult s := by
  rw [check_iff,and_iff_left rfl,asserted,List.all_cons]
  have bad : Assertion.check xs a = false := by
    unfold Assertion.check
    cases read : atIndex xs a.index with
    | none => rfl
    | some v =>
      cases same : Harness.same v a.expected with
      | false => exact same
      | true =>
        have eq := (Harness.same_iff _ _).mp same
        exact False.elim (failed (read.trans (congrArg some eq)))
  rw [bad]
  rfl

def analyze (xs : List Datum) (claims : List Assertion) : Code Ledger Unit :=
  .read fun s => match s.queue with
    | (.examine,.fulfilled (.object 0)) :: tail =>
      .write (shift s tail) ((check xs claims).bind fun r =>
        SourceQueue.update (fun u => u.settle 1 r))
    | _ => .blocked "missing array reaction"

theorem analyze_iff :
    Flow.Runs machine (analyze xs claims) s () t ↔ examine s xs claims = some t := by
  rw [analyze,Flow.Runs.read_iff,examine]
  cases s.queue with
  | nil => exact ⟨fun h => (by cases h),fun h => nomatch h⟩
  | cons j tail =>
    rcases j with ⟨work,r⟩
    cases work
    case examine =>
      cases r
      case fulfilled v =>
        cases v
        case object n =>
          cases n
          case zero =>
            rw [Flow.Linear.runs_iff]
            change effect (.write _ _) _ = some ((),t) ↔ _
            rw [effect,Flow.Linear.sequence,check_eq]
            dsimp only [Option.bind_eq_bind,Option.bind_some]
            exact Flow.Linear.runs_iff.symm.trans SourceQueue.update_iff
          all_goals exact ⟨fun h => (by cases h),fun h => nomatch h⟩
        all_goals exact ⟨fun h => (by cases h),fun h => nomatch h⟩
      all_goals exact ⟨fun h => (by cases h),fun h => nomatch h⟩
    all_goals exact ⟨fun h => (by cases h),fun h => nomatch h⟩

end JsProof.JSCert.Registered.AsyncWaitClaims
