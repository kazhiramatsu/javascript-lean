import JModelAsyncBatch
import Test262AsyncInterleaved

/-!
Native promise operations are issued in order. The adoption event
is appended only after those operations, then the monitor checks
the pair of stores without changing the resulting task list.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.MixedJobs
open Test262 Interleaved Flow.Linear
open AsyncEdgeComposition (send send_eq)
open AsyncMachine (Ends relation)

def setup (p : Interleaved.Program) : AsyncEdge.Transition Reaction Interleaved.State :=
  match p.flavor with
  | .pair | .generator => some (⟨.once,first p.flavor,[],[]⟩,
      [.alloc,.alloc,.settle 1 success,.on 1 .first,
        .alloc,.settle 2 success,.alloc,.on 2 .second,
        .alloc,.on 3 .compare,.alloc,.on 4 (.report 5)])
  | .walk n =>
    let (stage,next) := request n 1
    let xs := first p.flavor
    let data : Interleaved.State := ⟨stage,xs,if n = 0 then [xs] else [],[]⟩
    let jobs := if n = 0 then notifyOps (decide (xs = p.expected)) 2 else timerOps (n*2-1) 3
    some (data,.alloc :: next ++ jobs)

theorem start (p : Interleaved.Program) (seed : Interleaved.State) :
    effect (send (setup p)) ⟨seed,{}⟩ = (launch p).map (Prod.mk ()) := by
  rw [send_eq]
  cases p with
  | mk flavor expected => cases flavor <;> rfl

def issue (p : Interleaved.Program) (j : Interleaved.Job) : Code Interleaved.World Unit :=
  .read fun s => fetch (instructions p s.data s.tasks.fresh j) fun cmd =>
    (send (some (cmd.state,cmd.jobs))).bind fun _ =>
    .read fun t => .write (appendAdoption t cmd.adoption) (.done ())

theorem issue_eq (p : Interleaved.Program) (j : Interleaved.Job) (s : Interleaved.World) :
    effect (issue p j) s = (fire p s j).map (Prod.mk ()) := by
  rw [issue,effect,Flow.Linear.lookup,fire]
  cases instructions p s.data s.tasks.fresh j with
  | none => rfl
  | some cmd =>
    dsimp only [Bind.bind,Option.bind]
    rw [sequence,send_eq]
    cases AsyncEdge.send s.tasks (some (cmd.state,cmd.jobs)) <;> rfl

def watched (p : Interleaved.Program) (j : Interleaved.Job) : Code Interleaved.World Unit :=
  .read fun s => (issue p j).bind fun _ => .read fun t => insist (monitor p s j t) (.done ())

theorem watched_eq (p : Interleaved.Program) (j : Interleaved.Job) (s : Interleaved.World) :
    effect (watched p j) s = (Interleaved.handle p s j).map (Prod.mk ()) := by
  rw [watched,effect,sequence,issue_eq,Interleaved.handle]
  cases fire p s j with
  | none => rfl
  | some t =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [effect,insist,guard]
    cases monitor p s j t <;> rfl

def processor (p : Interleaved.Program) : LinearJobs.Processor Interleaved.World Interleaved.Job :=
  AsyncBatch.processor (instrumented p) (watched p) (watched_eq p)

def native (p : Interleaved.Program) : LinearJobs.Processor Interleaved.World Interleaved.Job :=
  AsyncBatch.processor (concrete p) (issue p) (issue_eq p)

theorem transition {p : Interleaved.Program} {j : Interleaved.Job} {s t : Interleaved.World} :
    Ends (watched p j) s () t ↔ Ends (issue p j) s () t ∧ monitor p s j t = true := by
  rw [relation,runs_iff,watched,effect,sequence,relation,runs_iff]
  cases effect (issue p j) s with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨h,_⟩; cases h
  | some v =>
    obtain ⟨⟨⟩,u⟩ := v
    dsimp only [Bind.bind,Option.bind]
    rw [effect,insist]
    cases value : monitor p s j u with
    | false =>
      constructor
      · intro h; cases h
      · rintro ⟨h,bad⟩; cases h; rw [value] at bad; cases bad
    | true =>
      constructor
      · intro h; cases h; exact ⟨rfl,value⟩
      · rintro ⟨h,_⟩; cases h; rfl

end JsProof.JSCert.Registered.MixedJobs
