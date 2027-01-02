import JModelAsyncWaitFeed
import JModelModuleLogic

/-!
Each reaction must provide the next array index. Resolve the aggregate
only on the last input. A wrong index, a rejection or a spurious job
cannot be skipped in favor of a later event.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitDrain
open Test262 Test262.AsyncAtomicImmediate
open Values (Datum)
open Flow.Linear (Code effect machine)
open Objects.Assign (bind_some_iff)
variable {s t : Ledger} {done values : List Datum} {n : Nat}

def take (remaining index : Nat) (s : Ledger) : Option (Datum × Ledger) := do
  let (.slot i ignored,.fulfilled (.scalar x)) :: tail := s.queue | none
  guard (i = index)
  let rest := shift s tail
  let t ← if remaining = 0 then rest.settle 0 arrayResult else some rest
  let last ← t.settle ignored unitResult
  pure (x,last)

def drain : Nat → List Datum → Code Ledger (List Datum)
  | 0,done => .done done
  | n+1,done =>
    (Flow.Plan.action (take n done.length) "unexpected input job").bind fun x =>
      drain n (done ++ [x])

theorem collect_step (s : Ledger) (n : Nat) (done : List Datum) :
    collect (n+1) s done =
      (take n done.length s >>= fun r => collect n r.2 (done ++ [r.1])) := by
  rw [collect,take]
  cases s.queue with
  | nil => rfl
  | cons first tail =>
    obtain ⟨a,y⟩ := first
    cases a with
    | slot i ignored =>
      cases y with
      | rejected => rfl
      | fulfilled v =>
        cases v with
        | scalar x =>
          dsimp only
          rw [ModuleLogic.assoc]
          refine ModuleLogic.transition rfl ?_
          intro _
          split
          all_goals
            rw [ModuleLogic.assoc]
            refine ModuleLogic.transition rfl ?_
            intro _
            rw [ModuleLogic.assoc]
            exact ModuleLogic.transition rfl (fun _ => rfl)
        | _ => rfl
    | _ => rfl

theorem drain_iff : Flow.Runs machine (drain n done) s values t ↔
    collect n s done = some (t,values) := by
  induction n generalizing s done with
  | zero =>
    rw [drain,Flow.Runs.done_iff,collect,Option.some.injEq,Prod.mk.injEq,and_comm]
  | succ n ih =>
    rw [drain,Flow.Runs.bind_iff,collect_step]
    constructor
    · rintro ⟨v,u,one,more⟩
      exact bind_some_iff.mpr ⟨(v,u),Flow.Runs.action_iff.mp one,ih.mp more⟩
    · intro h
      obtain ⟨⟨x,u⟩,one,more⟩ := bind_some_iff.mp h
      exact ⟨x,u,Flow.Runs.action_iff.mpr one,ih.mpr more⟩

def all (xs : List Datum) : Code Ledger (List Datum) :=
  (AsyncWaitFeed.opening xs).bind fun _ => drain xs.length []

theorem all_iff {xs : List Datum} : Flow.Runs machine (all xs) reserved values t ↔
    aggregate xs = some (t,values) := by
  rw [all,Flow.Runs.bind_iff,aggregate]
  constructor
  · rintro ⟨_,u,start,tail⟩
    exact bind_some_iff.mpr ⟨u,AsyncWaitFeed.opening_iff.mp start,drain_iff.mp tail⟩
  · intro h
    obtain ⟨u,start,tail⟩ := bind_some_iff.mp h
    exact ⟨(),u,AsyncWaitFeed.opening_iff.mpr start,drain_iff.mpr tail⟩

theorem ordered {xs : List Datum} (h : Flow.Runs machine (all xs) reserved values t) :
    values = xs ∧ Collected t := by
  have ok := all_iff.mp h
  have got := ok
  obtain ⟨u,started,_⟩ := bind_some_iff.mp got
  obtain ⟨v,run,post⟩ := aggregate_order (launched started).inputs
  cases Option.some.inj (ok.symm.trans run)
  exact ⟨rfl,post⟩

end JsProof.JSCert.Registered.AsyncWaitDrain
