import FlowModuleAsyncTerm

/-! Compile each expression. The awaited object survives allocation and
a queue turn before its built-in member is inspected. An abrupt result
bypasses subsequent operations in a chain. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleAsyncComposition
open ModuleAsync (World V Outcome Reaction Job normal)
open Flow.Linear (Code effect store store_bind store_then store_read store_write store_fetch
  store_test fetch insist update_eq)

def inspect (ctor name : String) : Term :=
  .read fun s =>
    let (ref,t) := ModuleAsync.fresh s (.builtin ctor)
    .write t ((wait ref).bind fun
      | .rejected _ => .blocked "constructor rejected"
      | .fulfilled f => .read fun u =>
        match ModuleAsync.entity u f with
        | some (.builtin key) => fetch (ModuleAsync.inspectMember key name)
          fun d => .done (.fulfilled (.scalar d))
        | _ => .blocked "constructor expected")

theorem inspect_eq (ctor name : String) (s : World) :
    effect (inspect ctor name) s = ModuleAsync.inspect s ctor name := by
  rw [inspect,effect,effect,Flow.Linear.sequence,wait_eq,ModuleAsync.inspect]
  dsimp only
  let pair := ModuleAsync.fresh s (.builtin ctor)
  rcases ModuleAsync.wait pair.2 pair.1 with _|⟨r,u⟩
  · rfl
  · cases r with
    | rejected => rfl
    | fulfilled v =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [effect]
      rcases ModuleAsync.entity u v with _|e
      · rfl
      · cases e <;> try rfl
        rename_i key
        dsimp only
        rw [Flow.Linear.lookup]
        cases ModuleAsync.inspectMember key name <;> rfl

def chain (factor : Nat) : V → Term
  | .promise id => promise (attach id (fun child => .multiply child factor))
  | _ => .blocked "promise receiver expected"

def evaluate : ModuleAsync.Expr → Term
  | .value i => .read fun s => fetch (ModuleAsync.readInput s i) fun v => .done (.fulfilled v)
  | .allocate entity => .read fun s =>
    let (v,t) := ModuleAsync.fresh s entity
    insist (ModuleAsync.captured s entity) (.write t (.done (.fulfilled v)))
  | .invoke x => .read fun s => fetch (ModuleAwait.lookup x s.env) fun v =>
    .read fun t => fetch (ModuleAsync.entity t v) fun
      | .function d => .done (.fulfilled (.scalar d))
      | _ => .blocked "function expected"
  | .read x key => getter x key
  | .promise reject i => .read fun s => fetch (ModuleAsync.readInput s i) fun v =>
    promise (if reject then started (.rejected v) else resolve v)
  | .construct reject d =>
    promise (started (if reject then .rejected (.scalar d) else .fulfilled (.scalar d)))
  | .chain x factor => proceed (evaluate x) (chain factor)
  | .wait x => proceed (evaluate x) wait
  | .discard x => proceed (evaluate x) (fun _ => .done normal)
  | .inspect ctor memberName => inspect ctor memberName

theorem evaluate_eq (e : ModuleAsync.Expr) (s : World) :
    effect (evaluate e) s = ModuleAsync.evaluate s e := by
  induction e generalizing s with
  | value i =>
    rw [evaluate,effect,Flow.Linear.lookup,ModuleAsync.evaluate]
    cases ModuleAsync.readInput s i <;> rfl
  | allocate entity =>
    rw [evaluate,effect,ModuleAsync.evaluate]
    cases ModuleAsync.captured s entity <;> rfl
  | invoke x =>
    rw [evaluate,effect,Flow.Linear.lookup,ModuleAsync.evaluate]
    cases ModuleAwait.lookup x s.env with
    | none => rfl
    | some v =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [effect,Flow.Linear.lookup]
      rcases ModuleAsync.entity s v with _|e
      · rfl
      · cases e <;> rfl
  | read => exact getter_eq ..
  | promise reject i =>
    rw [evaluate,effect,Flow.Linear.lookup,ModuleAsync.evaluate]
    cases ModuleAsync.readInput s i with
    | none => rfl
    | some v =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [promise_eq]
      cases reject with
      | false => exact congrArg ModuleAsync.asPromise (resolve_eq v s)
      | true => exact congrArg ModuleAsync.asPromise (started_eq _ s)
  | construct => rw [evaluate,promise_eq,started_eq,ModuleAsync.evaluate]
  | chain x factor ih =>
    rw [evaluate,ModuleAsync.evaluate,← ih]
    apply proceed_eq
    intro v t
    cases v <;> try rfl
    rw [chain,promise_eq,attach_eq]
    rfl
  | wait _ ih => rw [evaluate,proceed_eq wait_eq,ih,ModuleAsync.evaluate]
  | discard _ ih =>
    rw [evaluate,ModuleAsync.evaluate,← ih]
    exact proceed_eq (fun _ _ => rfl) _
  | inspect => exact inspect_eq ..

end JsProof.Test262.ModuleAsyncComposition
