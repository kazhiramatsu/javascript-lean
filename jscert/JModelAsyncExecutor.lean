import JModelAsyncRuntime

/-!
Promise executor statements run synchronously. A resolver may return
undefined into an existing slot, an executor throw discards its suffix,
and resolving an existing same-realm promise reuses its identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AsyncScript
open Test262 Flow.Linear

def settle (id : Nat) (r : Async.Outcome) : Op Unit := update fun s => s.settle id r

def saveResult (save : Option String) (s : Store) : Option Store :=
  match save with
  | none => some s
  | some name => s.store name Async.undef

def executor (id : Nat) (arg : Async.Value) : List Async.Executor → Op Unit
  | [] => .done ()
  | .raise x :: _ => (evaluate arg x).bind fun v => settle id (.rejected v)
  | .call reject x save :: rest =>
    (evaluate arg x).bind fun v =>
    (settle id (Async.outcome reject v)).bind fun _ =>
    (update (saveResult save)).bind fun _ => executor id arg rest

theorem executor_eq (id : Nat) (arg : Async.Value) (code : List Async.Executor) (s : Store) :
    effect (executor id arg code) s = (Async.executor id arg s code).map (Prod.mk ()) := by
  induction code generalizing s with
  | nil => rfl
  | cons step rest ih =>
    cases step with
    | raise x =>
      rw [executor,sequence,eval_eq,Async.executor]
      rcases s.eval arg x with _ | ⟨v,t⟩
      · rfl
      exact update_eq (fun t => t.settle id (.rejected v)) t
    | call reject x save =>
      rw [executor,sequence,eval_eq,Async.executor]
      rcases s.eval arg x with _ | ⟨v,t⟩
      · rfl
      dsimp only [Bind.bind,Option.bind]
      rw [sequence,settle,update_eq]
      rcases t.settle id (Async.outcome reject v) with _ | u
      · rfl
      dsimp only [Bind.bind,Option.bind,Option.map]
      rw [sequence,update_eq]
      cases save with
      | none => exact ih u
      | some name =>
        rw [saveResult]
        dsimp only
        rcases u.store name Async.undef with _ | w
        · rfl
        exact ih w

def create (r : Async.Outcome) : Op Nat :=
  .read fun s => .write s.alloc ((settle s.promises.fresh r).bind fun _ =>
    .done s.promises.fresh)

theorem create_eq (r : Async.Outcome) (s : Store) :
    effect (create r) s = (do
      let t ← s.alloc.settle s.promises.fresh r
      pure (s.promises.fresh,t)) := by
  rw [create,effect,effect,sequence,settle,update_eq]
  cases s.alloc.settle s.promises.fresh r <;> rfl

def start (arg : Async.Value) : Async.Start → Op Nat
  | .existing name => .read fun s => fetch (s.read name) fun v =>
    match v with
    | .promise id => .done id
    | _ => .blocked "expected a promise reference"
  | .resolve x => (evaluate arg x).bind fun v =>
    match v with
    | .promise id => .done id
    | _ => create (.fulfilled v)
  | .reject x => (evaluate arg x).bind fun v => create (.rejected v)
  | .construct body => .read fun s => .write s.alloc
    ((executor s.promises.fresh arg body).bind fun _ => .done s.promises.fresh)

theorem start_eq (arg : Async.Value) (input : Async.Start) (s : Store) :
    effect (start arg input) s = Async.start s arg input := by
  cases input with
  | existing name =>
    rw [start,effect,Flow.Linear.lookup,Async.start]
    rcases s.read name with _ | v
    · rfl
    cases v <;> rfl
  | resolve x =>
    rw [start,sequence,eval_eq,Async.start]
    rcases s.eval arg x with _ | ⟨v,t⟩
    · rfl
    dsimp only [Bind.bind,Option.bind]
    cases v with
    | promise => rfl
    | _ => rw [create_eq]; rfl
  | reject x =>
    rw [start,sequence,eval_eq,Async.start]
    rcases s.eval arg x with _ | ⟨v,t⟩
    · rfl
    dsimp only [Bind.bind,Option.bind]
    rw [create_eq]
    rfl
  | construct body =>
    rw [start,effect,effect,sequence,executor_eq,Async.start]
    dsimp only
    cases Async.executor s.promises.fresh arg s.alloc body <;> rfl

theorem reused {arg : Async.Value} {x : Async.Expr} {s t : Store} {id : Nat}
    (eval : s.eval arg x = some (.promise id,t)) :
    AsyncMachine.Ends (start arg (.resolve x)) s id t := by
  apply trace_iff.mpr
  rw [start,sequence,eval_eq,eval]
  rfl

end JsProof.JSCert.Registered.AsyncScript
