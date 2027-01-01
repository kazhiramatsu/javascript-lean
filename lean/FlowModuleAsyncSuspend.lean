import FlowModuleAsyncWait

/-! A finite wait with no fixed global bound. The bounded call made by an
expression uses the same plan with fuel 128. Await clients with a relational
resumption premise may pick any sufficient fuel. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleAsyncComposition
open ModuleAsync (World V Outcome Reaction Job normal)
open Flow.Linear (Code effect store store_bind store_then store_read store_write store_fetch
  store_test fetch insist update_eq)

def suspend (n : Nat) (v : V) : Task Outcome :=
  (resolve v).bind fun id =>
    (listen id (.wake id)).bind fun _ => (pump n).bind fun
      | some out => .done out
      | none => .blocked "missing wakeup"

def Resume (s : World) (v : V) (r : Outcome) (t : World) :=
  ∃ n, Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (suspend n v) s)
    (Flow.VM.start (.done r) t)

variable {s t : World} {v : V} {r : Outcome} {n k : Nat}

theorem same_wait (v : V) : suspend 128 v = wait v := rfl

theorem suspend_iff :
    effect (suspend n v) s = some (r,t) ↔
      ∃ id u parked, ModuleAsync.resolve s v = some (id,u) ∧
        ModuleAsync.listen u id (.wake id) = some parked ∧
        effect (pump n) parked = some (some r,t) := by
  rw [suspend,Flow.Linear.sequence,resolve_eq]
  constructor
  · intro h
    obtain ⟨⟨id,u⟩,found,h⟩ := Objects.Assign.bind_some_iff.mp h
    rw [Flow.Linear.resume,listen_eq] at h
    obtain ⟨parked,listen,h⟩ := Objects.Assign.bind_some_iff.mp h
    rw [Flow.Linear.sequence] at h
    obtain ⟨⟨_|out,last⟩,run,h⟩ := Objects.Assign.bind_some_iff.mp h
    · cases h
    · cases h; exact ⟨id,u,parked,found,listen,run⟩
  · rintro ⟨id,u,parked,found,listen,run⟩
    rw [found]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.resume,listen_eq,listen]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.sequence,run]; rfl

theorem suspend_more (h : effect (suspend n v) s = some (r,t)) (le : n ≤ k) :
    effect (suspend k v) s = some (r,t) := by
  obtain ⟨id,u,parked,hit,sub,run⟩ := suspend_iff.mp h
  obtain ⟨_,path,enough⟩ := Flow.Linear.Until.bounded.mp run
  exact suspend_iff.mpr ⟨id,u,parked,hit,sub,path.complete (Nat.le_trans enough le)⟩

theorem resume_iff : Resume s v r t ↔ ModuleAsync.Resumed s v r t := by
  constructor
  · rintro ⟨n,run⟩
    obtain ⟨id,u,parked,hit,sub,steps⟩ := suspend_iff.mp (Flow.Linear.trace_iff.mp run)
    exact ⟨id,u,parked,hit,sub,turns_iff.mp ⟨n,Flow.Linear.trace_iff.mpr steps⟩⟩
  · rintro ⟨id,u,parked,hit,sub,steps⟩
    obtain ⟨n,h⟩ := turns_iff.mpr steps
    exact ⟨n,Flow.Linear.trace_iff.mpr
      (suspend_iff.mpr ⟨id,u,parked,hit,sub,Flow.Linear.trace_iff.mp h⟩)⟩

end JsProof.Test262.ModuleAsyncComposition
