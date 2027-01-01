import FlowModuleAsyncDispatch

/-! The bounded wait used by expressions and the unrestricted drain
used by the certificate share the same VM turns. The bound is charged
for a wakeup or the test that the queue is empty. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleAsyncComposition
open ModuleAsync (World V Outcome Reaction Job normal)
open Flow.Linear (Code effect store store_bind store_then store_read store_write store_fetch
  store_test fetch insist update_eq)

def Turns (s : World) (r : Option Outcome) (t : World) :=
  Flow.Linear.Until.Trace turn s r t

abbrev Pause := Flow.Linear.Until.Cut turn
abbrev Path := Flow.Linear.Until.Path turn

variable {s t u : World} {r : Option Outcome} {n k : Nat}

theorem turns_iff : Turns s r t ↔ ModuleAsync.Runs s r t := by
  constructor
  · rintro ⟨fuel,run⟩
    have eq := Flow.Linear.trace_iff.mp run
    rw [← pump,pump_eq] at eq
    exact ModuleAsync.pump_sound eq
  · intro h
    obtain ⟨fuel,large⟩ := h.equivalent
    exact ⟨fuel,Flow.Linear.trace_iff.mpr ((pump_eq ..).trans (large fuel (Nat.le_refl _)))⟩

theorem cost (h : Path s n r t) (fuel : Nat) :
    ModuleAsync.pump fuel s = some (r,t) ↔ n ≤ fuel := by
  rw [← pump_eq]; exact h.cost _

theorem pause (h : Path s n r t) : (∃ v, Pause s k v) ↔ k < n := by
  constructor
  · rintro ⟨v,cut⟩; exact (cut.remaining h).1
  · intro lt
    obtain ⟨v,cut,_⟩ := h.split lt
    exact ⟨v,cut⟩

theorem remaining (h : Path s n r t) (cut : Pause s k u) (fuel : Nat) :
    ModuleAsync.pump fuel u = some (r,t) ↔ n - k ≤ fuel :=
  cost (cut.remaining h).2 fuel

def wait (v : V) : Task Outcome :=
  (resolve v).bind fun id =>
    (listen id (.wake id)).bind fun _ => (pump 128).bind fun
      | some out => .done out
      | none => .blocked "missing wakeup"

theorem wait_eq (v : V) (s : World) : effect (wait v) s = ModuleAsync.wait s v := by
  rw [wait,Flow.Linear.sequence,resolve_eq,ModuleAsync.wait]
  rcases ModuleAsync.resolve s v with _|⟨id,t⟩
  · rfl
  · dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.resume,listen_eq]
    cases ModuleAsync.listen t id (.wake id) with
    | none => rfl
    | some parked =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [Flow.Linear.sequence,pump_eq]
      rcases ModuleAsync.pump 128 parked with _|⟨_|out,u⟩ <;> rfl

theorem resumed {v : V} {out : Outcome}
    (run : Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (wait v) s)
      (Flow.VM.start (.done out) t)) :
    ∃ id mid parked amount, effect (resolve v) s = some (id,mid) ∧
      store (listen id (.wake id)) mid = some parked ∧
      Path parked amount (some out) t ∧ amount ≤ 128 := by
  rw [Flow.Linear.trace_iff,wait_eq,ModuleAsync.wait] at run
  obtain ⟨⟨id,mid⟩,hit,run⟩ := Objects.Assign.bind_some_iff.mp run
  obtain ⟨parked,listen,run⟩ := Objects.Assign.bind_some_iff.mp run
  obtain ⟨⟨_|r,u⟩,pumpRun,last⟩ := Objects.Assign.bind_some_iff.mp run
  · cases last
  · cases last
    rw [← pump_eq] at pumpRun
    obtain ⟨n,path,le⟩ := Flow.Linear.Until.bounded.mp pumpRun
    exact ⟨id,mid,parked,n,(resolve_eq ..).trans hit,(listen_eq ..).trans listen,path,le⟩

end JsProof.Test262.ModuleAsyncComposition
