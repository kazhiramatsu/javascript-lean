import Test262AsyncPromiseTryCall

/-!
For non-thenable results a newly constructed capability settles synchronously. The body and settlement preserve the pre-existing job queue. A returned Promise needs separate assimilation jobs and is excluded from this theorem.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseTry
open PromiseMethod (World Segment Pair)
open Async (Outcome)

theorem callback_data (s : World) (args : List Async.Value) (code : Body) :
    let t := (call s args code).2
    t.tasks = s.tasks ∧ t.methods = s.methods ∧ t.claimed = s.claimed := by
  intro t
  cases code with
  | arguments expected =>
    unfold t
    rw [call,callback]
    cases checkArgs args expected <;> exact ⟨rfl,rfl,rfl⟩
  | _ => exact ⟨rfl,rfl,rfl⟩

theorem clean_read {s u : World} {id : Nat} {v : Async.Value}
    (pending : s.tasks.lookup id = some (.pending []))
    (clean : s.methods = []) (ok : (Outcome.fulfilled v).supported = true)
    (done : s.readThen id v = some u) :
    u.tasks = s.tasks.notify id [] (.fulfilled v) ∧ u.host = s.host := by
  have noGetter : s.getThen v = .none := by
    unfold World.getThen
    rw [clean]
    cases v <;> first | rfl | cases ok
  rw [World.readThen,noGetter] at done
  dsimp only at done
  rw [PromiseMethod.settled_now (s := s.log (.get v)) pending ok] at done
  cases done
  exact ⟨rfl,rfl⟩

theorem clean_settled {s u : World} {cap : Pair} {r : Outcome}
    (available : s.claimed.contains cap.token = false)
    (pending : s.tasks.lookup cap.dest = some (.pending []))
    (clean : s.methods = []) (ok : r.supported = true)
    (done : s.attempt cap r = some u) :
    u.tasks = s.tasks.notify cap.dest [] r ∧ u.host = s.host := by
  rw [World.attempt,available] at done
  cases r with
  | rejected v =>
    change (s.claim cap (.rejected v)).settle cap.dest (.rejected v) = _ at done
    rw [PromiseMethod.settled_now (s := s.claim cap (.rejected v)) pending ok] at done
    cases done
    exact ⟨rfl,rfl⟩
  | fulfilled v =>
    cases v with
    | promise => cases ok
    | scalar d =>
      change (s.claim cap (.fulfilled (.scalar d))).settle cap.dest (.fulfilled (.scalar d)) = _ at done
      rw [PromiseMethod.settled_now (s := s.claim cap (.fulfilled (.scalar d))) pending ok] at done
      cases done
      exact ⟨rfl,rfl⟩
    | object id =>
      exact clean_read (s := s.claim cap (.fulfilled (.object id))) pending clean ok done
    | testError id =>
      exact clean_read (s := s.claim cap (.fulfilled (.testError id))) pending clean ok done

variable {s u : World} {family : Family} {args : List Async.Value} {body : Body} {x : Invocation}

theorem Performed.immediate (done : Performed s family args body x u)
    (fresh : s.claimed.contains s.nextPair = false) (clean : s.methods = [])
    (ready : x.returned.supported = true) :
    u.tasks.lookup x.cap.dest = some (.settled x.returned) ∧
    u.tasks.queue = s.tasks.queue ∧ u.host = (call s.allocate args body).2.host := by
  obtain ⟨t,called,cap,_,_,_,result⟩ := done
  have data := callback_data s.allocate args body
  rw [called] at data
  obtain ⟨tasks,methods,claims⟩ := data
  change t.tasks = s.tasks.alloc at tasks
  change t.methods = s.methods at methods
  change t.claimed = s.claimed at claims
  have pending : t.tasks.lookup x.cap.dest = some (.pending []) := by
    rw [tasks,cap]
    exact s.tasks.allocated
  have available : t.claimed.contains x.cap.token = false := by
    rw [claims,cap]
    exact fresh
  obtain ⟨effect,host⟩ := clean_settled available pending (methods.trans clean) ready result
  rw [effect,called]
  refine ⟨t.tasks.put_here _ _,?_,host⟩
  change t.tasks.queue ++ [] = _
  rw [tasks,List.append_nil]
  rfl

end JsProof.Test262.AsyncPromiseTry
