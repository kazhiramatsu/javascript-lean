import FlowAsyncYieldStarDispatch
import FlowAsyncYieldStarInitial

/-! Commands are individual machine actions. In particular a direct
    thenable post enqueues one job without allocating an additional promise.
    Command composition preserves all generator and getter effects. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncYieldStarComposition
open AsyncYieldStar (World Data Heap Tasks Job Op Tag Transition Setup Reply Request Round Binding)
open Flow (Runs)


def command (op : AsyncYieldStar.Op) : Code Unit :=
  .read fun w => fetch (op.apply w.tasks) fun tasks => .write {w with tasks} (.done ())

def issue : Commands → Code Unit := Flow.Series.compile command

def send (action : Code Commands) : Code Unit := action.bind issue

def handleJob (p : AsyncYieldStar.Program) (j : Job) : Code Unit :=
  .read fun w => send (dispatch p w.tasks.fresh j)

def launch (p : AsyncYieldStar.Program) : Code Unit :=
  .read fun w => .write {w with tasks := {}} (send (initial p))

variable {m : System} {s t : World} {p : AsyncYieldStar.Program} {j : Job}

theorem command_iff {op : AsyncYieldStar.Op} :
    Runs m (command op) s () t ↔ op.apply s.tasks = some t.tasks ∧ t.data = s.data := by
  rw [command,Runs.read_iff]
  cases op.apply s.tasks with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨bad,_⟩; cases bad
  | some q =>
    rw [fetch,Runs.write_iff]
    constructor
    · intro h; cases h; exact ⟨rfl,rfl⟩
    · obtain ⟨d,tasks⟩ := t
      rintro ⟨eq,h⟩
      change d = s.data at h
      cases h
      cases eq
      exact .done

theorem issue_iff {ops : Commands} :
    Runs m (issue ops) s () t ↔ AsyncYieldStar.issue s.tasks ops = some t.tasks ∧
      t.data = s.data := by
  induction ops generalizing s with
  | nil =>
    rw [issue,Flow.Series.empty,AsyncYieldStar.issue]
    cases s
    cases t
    constructor
    · intro h; cases h; exact ⟨rfl,rfl⟩
    · rintro ⟨eq,same⟩; cases eq; cases same; rfl
  | cons op ops ih =>
    rw [issue,Flow.Series.cons,AsyncYieldStar.issue]
    constructor
    · rintro ⟨u,one,many⟩
      obtain ⟨step,first⟩ := command_iff.mp one
      obtain ⟨rest,tail⟩ := ih.mp many
      rw [step]
      exact ⟨rest,tail.trans first⟩
    · rintro ⟨h,same⟩
      obtain ⟨q,one,many⟩ := AsyncEdge.bind_some h
      exact ⟨{s with tasks := q},command_iff.mpr ⟨one,rfl⟩,ih.mpr ⟨many,same⟩⟩

theorem issue_append {xs ys : Commands} :
    Runs m (issue (xs ++ ys)) s () t ↔
      ∃ u, Runs m (issue xs) s () u ∧ Runs m (issue ys) u () t :=
  Flow.Series.append

theorem then_job {cap id fn index : Nat} :
    Runs m (command (.post cap id fn index)) s () t →
      t.tasks.queue = s.tasks.queue ++ [(.assimilate cap id fn index,Async.unitResult)] ∧
        t.tasks.fresh = s.tasks.fresh := by
  intro ran
  obtain ⟨op,_⟩ := command_iff.mp ran
  have eq : t.tasks = AsyncYieldStar.enqueue s.tasks cap id fn index := (Option.some.inj op).symm
  rw [eq]
  exact ⟨rfl,rfl⟩

theorem send_iff {action : Code Commands} {out : Transition}
    (ok : Yields m action s.data out) :
    Runs m (send action) s () t ↔ AsyncYieldStar.send s.tasks out = some t := by
  rw [send,Runs.bind_iff,AsyncYieldStar.send]
  constructor
  · rintro ⟨ops,u,run,issued⟩
    obtain ⟨eq,unchanged⟩ := ok.mp run
    obtain ⟨steps,data⟩ := issue_iff.mp issued
    rw [unchanged] at steps
    rw [eq]
    dsimp only [Bind.bind,Option.bind]
    rw [steps,← data]
    rfl
  · intro h
    obtain ⟨⟨d,ops⟩,run,h⟩ := AsyncEdge.bind_some h
    obtain ⟨q,issued,h⟩ := AsyncEdge.bind_some h
    cases h
    exact ⟨ops,⟨d,s.tasks⟩,ok.mpr ⟨run,rfl⟩,issue_iff.mpr ⟨issued,rfl⟩⟩

theorem launch_iff : Runs m (launch p) s () t ↔ p.launch = some t := by
  rw [launch,Runs.read_iff,Runs.write_iff]
  exact send_iff initial_exact

theorem job_iff : Runs m (handleJob p j) s () t ↔ p.engine.handle s j = some t := by
  rw [handleJob,Runs.read_iff]
  exact send_iff (dispatch_exact _ _)

end JsProof.Test262.AsyncYieldStarComposition
