import FlowAsyncEdgeDriver

/-!
Build the synchronous part of a launch or reaction as a plan that
returns the updated program data and the exact command stream. Commit
the data and run the commands separately in the shared VM.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncEdgeComposition
open AsyncEdge (Driver Transition World)
open Flow.Linear (Code machine effect fetch)
open Flow (Runs)

variable {K D : Type}
abbrev Output (K D : Type) := D × List (AsyncEdge.Op K)

def install (c : Code (World K D) (Output K D)) : Code (World K D) Unit :=
  c.bind fun emitted => send (some emitted)

theorem install_eq {s : World K D} {out : Transition K D}
    {c : Code (World K D) (Output K D)}
    (run : effect c s = out.map (fun x => (x,s))) :
    effect (install c) s = effect (send out) s := by
  rw [install,Flow.Linear.sequence,run]
  cases out <;> rfl

structure Plans (d : Driver K D) where
  start : Code (World K D) (Output K D)
  next : Nat → D → Async.Job K → Code (World K D) (Output K D)
  start_eq : ∀ s, effect start s = d.start.map (fun x => (x,s))
  next_eq : ∀ fresh data j s, effect (next fresh data j) s =
    (d.next fresh data j).map (fun x => (x,s))

variable {d : Driver K D}

def Plans.implementation (p : Plans d) : Implementation d where
  start := install p.start
  next j := .read fun w => install (p.next w.tasks.fresh w.data j)
  launch seed t := by
    rw [install_eq (p.start_eq _)]
    exact send_iff
  react j s t := by
    rw [effect,install_eq (p.next_eq _ _ _ _)]
    exact send_iff (s := s) (change := d.next s.tasks.fresh s.data j)

theorem installed {c : Code (World K D) (Output K D)} {s t : World K D}
    (run : Runs machine (install c) s () t) :
    ∃ data ops mid, Runs machine c s (data,ops) mid ∧
      Runs machine (issue ops) {mid with data} () t ∧
      t.data = data ∧ Async.Local mid.tasks t.tasks := by
  obtain ⟨⟨data,ops⟩,mid,step,apply⟩ := Flow.Runs.bind_iff.mp run
  have preserved := (local_effect apply).2
  change Runs machine (.read fun state => .write {state with data} (issue ops)) mid () t at apply
  rw [Flow.Runs.read_iff,Flow.Runs.write_iff] at apply
  exact ⟨data,ops,mid,step,apply,(issue_iff.mp apply).2.symm,preserved⟩

end JsProof.Test262.AsyncEdgeComposition
