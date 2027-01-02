import JModelAsyncStatements

/-!
Script fragments compose before the job checkpoint. A normal prefix
forwards the current store including its pending reactions. An abrupt
prefix forwards its reason and store without executing the suffix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AsyncScript
open Test262 Flow.Linear AsyncMachine

variable {s t : Store} {a b : Nat} {m : Async.Main}

theorem chain_append (xs ys : List Async.Pair) (id : Nat) (s : Store) :
    Async.chain s id (xs ++ ys) =
      (Async.chain s id xs >>= fun u => Async.chain u.2 u.1 ys) := by
  induction xs generalizing s id with
  | nil => rfl
  | cons link rest ih =>
    rw [List.cons_append,Async.chain,Async.chain]
    dsimp only
    rcases s.alloc.subscribe id (.link s.promises.fresh link) with _ | u
    · rfl
    exact ih _ u

theorem attached {xs ys : List Async.Pair} : Ends (attach a (xs ++ ys)) s b t ↔
    ∃ id u, Ends (attach a xs) s id u ∧ Ends (attach id ys) u b t := by
  rw [← AsyncMachine.bind,relation,runs_iff,relation,runs_iff,attach_eq,sequence,
    attach_eq,chain_append]
  rcases Async.chain s a xs with _ | ⟨id,u⟩
  · rfl
  rw [Option.bind_eq_bind,Option.bind_some,Option.bind_some,attach_eq]

def next (xs : List Async.Statement) : Async.Main → Op Async.Main
  | .normal => statements xs
  | .abrupt e => .done (.abrupt e)

theorem append_eq (xs ys : List Async.Statement) (s : Store) :
    Async.scriptRun s (xs ++ ys) =
      (Async.scriptRun s xs >>= fun r => effect (next ys r.1) r.2) := by
  induction xs generalizing s with
  | nil => exact (statements_eq ys s).symm
  | cons stmt rest ih =>
    rw [List.cons_append]
    cases stmt with
    | init name x =>
      rw [Async.scriptRun,Async.scriptRun]
      rcases s.eval Async.undef x with _ | ⟨v,u⟩
      · rfl
      exact ih (u.bindVar name v)
    | effect op =>
      rw [Async.scriptRun,Async.scriptRun]
      rcases s.effect Async.undef op with _ | ⟨r,u⟩
      · rfl
      cases r with
      | none => exact ih u
      | some => rfl
    | raise x =>
      rw [Async.scriptRun,Async.scriptRun]
      rcases s.eval Async.undef x with _ | ⟨_,_⟩ <;> rfl
    | chain head links name =>
      rw [Async.scriptRun,Async.scriptRun]
      rcases Async.invoke s head with _ | ⟨first,u⟩
      · rfl
      dsimp only [Bind.bind,Option.bind]
      rcases Async.chain u first links with _ | ⟨id,v⟩
      · rfl
      exact ih (save name id v)

theorem compose {xs ys : List Async.Statement} : Ends (statements (xs ++ ys)) s m t ↔
    ∃ prior u, Ends (statements xs) s prior u ∧ Ends (next ys prior) u m t := by
  rw [← AsyncMachine.bind,relation,runs_iff,relation,runs_iff,statements_eq,
    append_eq,sequence,statements_eq]

theorem interrupted {xs : List Async.Statement} {e : Async.Value}
    (stop : Ends (statements xs) s (.abrupt e) t) (ys : List Async.Statement) :
    Ends (statements (xs ++ ys)) s (.abrupt e) t :=
  compose.mpr ⟨_,_,stop,relation.mpr .done⟩

end JsProof.JSCert.Registered.AsyncScript
