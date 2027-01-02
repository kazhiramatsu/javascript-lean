import JModelAsyncWaitEnroll

/-!
Use only local async resolutions for these jobs. A synchronous wake
or an inter-agent send stops this plan at the offending effect.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitResolve
open Test262 Test262.AsyncAtomicNotify
open AsyncAtomicImmediate (Ledger Assertion ResultLog shift)
open AtomicNotify (Effect)
open Flow.Linear (Code machine)
open SourceQueue (update update_iff)
open Objects.Assign (bind_some_iff)
variable {s t : Ledger} {xs : List Effect} {claims : List Assertion} {out : ResultLog}

def settle : Effect → Code Ledger Unit
  | .resolve j value => update fun s => s.settle j (.fulfilled (.scalar (.text value)))
  | .wake _ => .blocked "unexpected synchronous wake"
  | .send _ _ _ => .blocked "unexpected inter-agent send"

def route (xs : List Effect) := Flow.Series.compile settle xs

theorem route_iff : Flow.Runs machine (route xs) s () t ↔ deliver s xs = some t := by
  induction xs generalizing s with
  | nil => rw [route,Flow.Series.empty,deliver,Option.some.injEq]
  | cons x xs ih =>
    rw [route,Flow.Series.cons]
    cases x with
    | resolve j value =>
      rw [deliver]
      constructor
      · rintro ⟨u,one,more⟩
        exact bind_some_iff.mpr ⟨u,update_iff.mp one,ih.mp more⟩
      · intro h
        obtain ⟨u,one,more⟩ := bind_some_iff.mp h
        exact ⟨u,update_iff.mpr one,ih.mpr more⟩
    | _ => exact ⟨fun ⟨_,bad,_⟩ => (by cases bad),fun h => nomatch h⟩

def inspect (claims : List Assertion) : Code Ledger Unit :=
  .read fun s => match s.queue with
    | (.examine,.fulfilled (.scalar x)) :: tail =>
      .write (shift s tail) ((AsyncWaitClaims.check [x] claims).bind fun r =>
        update fun u => u.settle 1 r)
    | _ => .blocked "expected a primitive wait result"

theorem inspect_iff :
    Flow.Runs machine (inspect claims) s () t ↔ direct s claims = some t := by
  rw [inspect,Flow.Runs.read_iff,direct]
  cases s.queue with
  | nil => exact ⟨fun h => (by cases h),fun h => nomatch h⟩
  | cons j tail =>
    rcases j with ⟨work,r⟩
    cases work
    case examine =>
      cases r
      case fulfilled v =>
        cases v
        case scalar x =>
          rw [Flow.Runs.write_iff,Flow.Runs.bind_iff]
          constructor
          · rintro ⟨a,u,read,done⟩
            obtain ⟨rfl,rfl⟩ := AsyncWaitClaims.check_iff.mp read
            exact update_iff.mp done
          · intro h
            exact ⟨_,_,AsyncWaitClaims.check_iff.mpr ⟨rfl,rfl⟩,update_iff.mpr h⟩
        all_goals exact ⟨fun h => (by cases h),fun h => nomatch h⟩
      all_goals exact ⟨fun h => (by cases h),fun h => nomatch h⟩
    all_goals exact ⟨fun h => (by cases h),fun h => nomatch h⟩

end JsProof.JSCert.Registered.AsyncWaitResolve
