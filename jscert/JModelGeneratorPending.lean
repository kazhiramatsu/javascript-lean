import JModelGeneratorDisposal

/-!
A finite generator run ending with no pending jobs gives a complete
drain. The history tags observed by the resource client are exactly the
projection of jobs removed by the scheduler, including jobs added later.
-/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.GeneratorRelease
open Test262 GeneratorResource
open ModuleResource (Mode)

def pop (s : Actor) (job : Job) (rest : List Job) : Actor :=
  { s with tasks:={s.tasks with queue:=rest},history:=s.history ++ [job.1] }

def fifo (m : Mode) (v : Bool) :=
  AsyncDelivery.engine (fun s : Actor => s.tasks.queue) pop (fire m v)

def processor (m : Mode) (v : Bool) : LinearJobs.Processor Actor Job :=
  AsyncBatch.processor (fifo m v) (react m v) (reacted m v)

variable {m : Mode} {v : Bool} {s t : Actor} {n : Nat} {js : List Job}

theorem receipt (run : Run m v s n t) (quiet : t.tasks.queue = []) :
    ∃ jobs, Reactions.Runs (fifo m v) s jobs t ∧ jobs.length = n := by
  induction run with
  | nil => exact ⟨[],.idle quiet,rfl⟩
  | cons head _ ih =>
    obtain ⟨j,rest,first,handler⟩ := step_defined head
    obtain ⟨jobs,tail,length⟩ := ih quiet
    refine ⟨j::jobs,AsyncDelivery.received first handler tail,?_⟩
    rw [List.length_cons,length]

theorem counted (h : Reactions.Runs (fifo m v) s js t) : Run m v s js.length t := by
  induction h with
  | idle => exact .nil
  | next first handler _ ih =>
    obtain ⟨q,fired⟩ := AsyncDelivery.unpack first handler
    refine .cons ?_ ih
    unfold step
    rw [q]
    exact fired

def deliveries (m : Mode) : List Job :=
  [(.yielded,undefined),(.first 2,(answer false).result 2),(.released,undefined)] ++
  (if m.kind = .sync then [] else [(.disposed,undefined)]) ++
  [(.last 5,(answer true).result 5),(.report 4,undefined)]

def played (m : Mode) (v : Bool) : Nat → Actor → Option (List Job)
  | 0, _ => some []
  | n+1, a => do
    let j ← a.tasks.queue.head?
    let next ← step m v a
    return j :: (← played m v n next)

theorem replay (h : Reactions.Runs (fifo m v) s js t) :
    played m v js.length s = some js := by
  induction h with
  | idle => rfl
  | next first handler _ ih =>
    obtain ⟨q,fired⟩ := AsyncDelivery.unpack first handler
    rw [List.length_cons,played,step,q]
    simp only [List.head?_cons,Option.bind_eq_bind,Option.bind_some]
    change Option.bind ((fire _ _ (pop _ _ _) _)) _ = _
    rw [fired]
    simp only [Option.bind_some,ih]
    rfl

theorem payloads (m : Mode) (b v : Bool) :
    (GeneratorResource.begin m b).bind (played m v (duration m)) = some (deliveries m) := by
  cases m <;> rfl

theorem tags {b : Bool} (init : GeneratorResource.begin m b = some s)
    (h : Reactions.Runs (fifo m v) s js t) :
    js = deliveries m ∧ t.history = js.map Prod.fst ∧ js.length = duration m := by
  obtain ⟨a,c,launched,history,closed⟩ := executed m b v
  cases Option.some.inj (launched.symm.trans init)
  obtain ⟨jobs,steps,length⟩ := receipt history closed.2.2.1
  obtain ⟨rfl,rfl⟩ := h.deterministic steps
  have which := payloads m b v
  rw [launched,Option.bind_some,← length,replay h] at which
  obtain rfl := Option.some.inj which
  refine ⟨rfl,?_,length⟩
  rw [closed.2.2.2.2.2.2.2.2.2.1]
  cases m <;> rfl

end JsProof.JSCert.Registered.GeneratorRelease
