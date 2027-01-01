import FlowTlaQueue

/-! Operand effects precede all nested waits. Rejection stops the
nesting immediately. Every clock update preserves the environment
and object store in which evaluation resumes. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TlaComposition
open ModuleAwait (Clock World Program Decl Expr Operand Iteration LoopHead V Outcome normal)
open Flow.Linear (Code effect store expansion machine fetch insist lookup sequence test
  store_read store_write store_test store_bind store_then store_fetch)

abbrev Task := Code World
abbrev Action := Task Outcome
abbrev change := @Flow.Linear.update World

def clock : Flow.Linear.Projection Clock World :=
  Flow.Linear.projection World.clock (fun s t => {s with clock := t})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def integrated : Flow.Linear.Projection ModuleAwait.Queue World :=
  Flow.Linear.projection (fun w => w.clock.engine)
    (fun s t => {s with clock := {s.clock with engine := t}})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def nested : Nat → V → Timed Outcome
  | 0,v => .done (.fulfilled v)
  | n+1,v => (wait .expression v).bind fun
    | .fulfilled u => nested n u
    | .rejected e => .done (.rejected e)

theorem nested_eq (c : Clock) (n : Nat) (v : V) :
    effect (nested n v) c = ModuleAwait.nested c v n := by
  induction n generalizing c v with
  | zero => rfl
  | succ n ih =>
    rw [nested,sequence,wait_eq,ModuleAwait.nested]
    rcases ModuleAwait.wait c .expression v with _|⟨⟨u⟩|⟨e⟩,t⟩
    · rfl
    · exact ih t u
    · rfl

def operand : Operand → Task V
  | .constant v => .done (.scalar v)
  | .receiver => .done ModuleAwait.undef
  | .name x => .read fun w => fetch (ModuleAwait.lookup x w.env) .done
  | .allocate k => .read fun w =>
    let (v,t) := w.ref (.fresh k)
    .write t (.done v)
  | .promise bad v =>
    let r := if bad then Async.Outcome.rejected (.scalar v) else .fulfilled (.scalar v)
    integrated.lift Async.Value.promise (issue r)

theorem operand_eq (w : World) (op : Operand) :
    effect (operand op) w = ModuleAwait.operand w op := by
  cases op with
  | constant | receiver | allocate => rfl
  | name x =>
    rw [operand,effect,Flow.Linear.lookup,ModuleAwait.operand]; rfl
  | promise bad v =>
    rw [operand,ModuleAwait.operand]
    dsimp only
    rw [Flow.Linear.lift_eq,issue_eq]
    dsimp only [integrated,Flow.Linear.projection]
    generalize ModuleAwait.issued _ _ = slot
    cases slot <;> rfl

def evaluate (e : ModuleAwait.Expr) : Action :=
  (operand e.operand).bind fun v => clock.lift id (nested e.depth v)

theorem evaluate_eq (w : World) (e : ModuleAwait.Expr) :
    effect (evaluate e) w = ModuleAwait.evaluate w e := by
  rw [evaluate,sequence,operand_eq,ModuleAwait.evaluate]
  cases ModuleAwait.operand w e.operand with
  | none => rfl
  | some p =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.lift_eq,nested_eq]
    dsimp only [clock,Flow.Linear.projection,id]
    cases ModuleAwait.nested p.2.clock p.1 e.depth <;> rfl

theorem reject {c t : Clock} {v reason : V} (n : Nat)
    (hit : ModuleAwait.wait c .expression v = some (.rejected reason,t)) :
    Flow.Runs machine (nested (n+1) v) c (.rejected reason) t := by
  rw [Flow.Linear.runs_iff,nested,sequence,wait_eq,hit]; rfl

end JsProof.Test262.TlaComposition
