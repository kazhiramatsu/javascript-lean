import FlowDynamicArgumentQueue
import Test262DynamicArgumentAdvance

/-!
Initializers are ordered. Each subsequent dynamic import first patches
the environment, evaluates the specified expression, and resumes an
awaited text if necessary. Only then does it allocate an import promise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.DynamicArgumentComposition
open DynamicArgument
open ModuleLocals (query commit record query_eq commit_eq after_query)
open Flow.Linear (Code effect fetch insist machine expansion)
open Flow (Runs)

def introduction (d : Intro) := commit fun s => State.introOne s d

def Setup (pre : List Intro) (s : State) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start (Flow.Series.compile introduction pre) {})
    (Flow.VM.start (.done ()) s)

theorem setup_iff {pre : List Intro} {s : State} : Setup pre s ↔ initial pre = some s :=
  Flow.VM.execution_iff.trans <| Flow.Series.execute (run := State.introOne)
    fun {d st _} => ModuleLocals.exact_step (commit_eq (fun s => State.introOne s d) st)

def env : Flow.Linear.Projection State Context :=
  Flow.Linear.projection Context.env (fun c s => {c with env := s})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def jobs : Flow.Linear.Projection Machine Context :=
  Flow.Linear.projection Context.jobs (fun c m => {c with jobs := m})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def evaluate (strict : Bool) (seg : Segment) : Code State Pending :=
  (record fun s => patch s seg.patch).bind fun _ =>
    .action (fun s => seg.query.prepare s strict) "unsupported import argument"

theorem evaluate_eq (strict : Bool) (seg : Segment) (s : State) :
    effect (evaluate strict seg) s = seg.query.prepare (patch s seg.patch) strict := by
  rw [evaluate,Flow.Linear.sequence,ModuleLocals.record_eq]
  exact Flow.Linear.action (fun env => seg.query.prepare env strict) _ (patch s seg.patch)

theorem yielded {strict : Bool} {s t : State} {seg : Segment} {g : Resume} {p : Pending}
    (kind : seg.query = .resume g) (run : Runs machine (evaluate strict seg) s p t) :
    ∃ sent text,
      next [] (.start sent) = (.pause (sentValue sent),.suspended) ∧
      (∀ n, g.expected = some n → sentValue sent = .number (Values.Number.ofNat n)) ∧
      (patch s seg.patch).text g.arg = some text ∧
      next text .suspended = (.request text,.complete) ∧
      p = .ready (.text text) ∧ t = {(patch s seg.patch) with iterator := some g.iter} := by
  rw [Flow.Linear.runs_iff,evaluate_eq,kind,Query.prepare] at run
  obtain ⟨_,sent,text,_,expected,read,pending,after⟩ := resumed run
  exact ⟨sent,text,rfl,expected,read,rfl,pending,after⟩

def acquire (strict : Bool) (seg : Segment) : Code Context (Operand × Nat) :=
  (env.lift id (evaluate strict seg)).bind fun p =>
    (jobs.lift id (prepareOperand p)).bind fun raw =>
      .read fun c => .write {c with jobs := allocate c.jobs} (.done (raw,c.jobs.pool.fresh))

theorem acquire_eq (strict : Bool) (seg : Segment) (s : Context) :
    effect (acquire strict seg) s = (do
      let (p,after) ← seg.query.prepare (patch s.env seg.patch) strict
      let (raw,m) ← operand s.jobs p
      return ((raw,m.pool.fresh),Context.mk after (allocate m))) := by
  rw [acquire,Flow.Linear.sequence,Flow.Linear.lift_eq,evaluate_eq]
  change (Option.map _ (seg.query.prepare (patch s.env seg.patch) strict) >>= _) = _
  rcases seg.query.prepare (patch s.env seg.patch) strict with _|⟨p,after⟩
  · rfl
  · dsimp only [Option.map,Bind.bind,Option.bind,id]
    rw [Flow.Linear.sequence,Flow.Linear.lift_eq,operand_eq]
    change (Option.map _ (operand s.jobs p) >>= _) = _
    rcases operand s.jobs p with _|⟨raw,m⟩ <;> rfl

theorem allocated {strict : Bool} {seg : Segment} {s t : Context} {raw : Operand} {id : Nat}
    (run : Runs machine (acquire strict seg) s (raw,id) t) :
    t.jobs.pool.lookup id = some (.pending []) ∧
      ∃ p m, seg.query.prepare (patch s.env seg.patch) strict = some (p,t.env) ∧
        operand s.jobs p = some (raw,m) ∧ id = m.pool.fresh ∧ t.jobs = allocate m := by
  rw [Flow.Linear.runs_iff,acquire_eq] at run
  obtain ⟨⟨p,after⟩,eval,run⟩ := Objects.Assign.bind_some_iff.mp run
  obtain ⟨⟨_,m⟩,ready,run⟩ := Objects.Assign.bind_some_iff.mp run
  cases run
  exact ⟨m.pool.allocated,p,m,eval,ready,rfl,rfl⟩

end JsProof.Test262.DynamicArgumentComposition
