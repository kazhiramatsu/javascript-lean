import Test262GeneratorMethodResume

/-!
A body assignment can update ordinary captured values only. A running
request consequently keeps its executing marker until completion.
In a clean driver the only possible re-entrance is on the very
iterator whose request is currently being fulfilled.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorMethod
open Values Objects

def Memory.Clean (h : Memory) : Prop := ∀ x, h.iterator x ≠ some .executing

def Stable (h t : Memory) : Prop := ∀ x, t.iterator x = h.iterator x

theorem Memory.slot_install (h : Memory) (x : String) (v : Slot) :
    (h.install x v).slot x = some v := by
  change ((x,v)::h.variables).lookup x = some v
  have same : (x == x) = true := by
    change decide (x = x) = true
    exact decide_eq_true rfl
  rw [List.lookup_cons,same]

theorem Memory.slot_other (h : Memory) {x y : String} (v : Slot) (ne : y ≠ x) :
    (h.install x v).slot y = h.slot y := by
  change ((x,v)::h.variables).lookup y = h.variables.lookup y
  have diff : (y == x) = false := by
    change decide (y = x) = false
    exact decide_eq_false ne
  rw [List.lookup_cons,diff]

theorem Memory.iterator_install (h : Memory) (x : String) (s : Status) :
    (h.install x (.iterator s)).iterator x = some s := by
  rw [Memory.iterator,Memory.slot_install]
  rfl

theorem Memory.iterator_other (h : Memory) {x y : String} (v : Slot) (ne : y ≠ x) :
    (h.install x v).iterator y = h.iterator y := by
  rw [Memory.iterator,Memory.slot_other _ _ ne]
  rfl

theorem assignment_stable {h x v t} (ok : Memory.assign h x v = some t) : Stable h t := by
  rw [Memory.assign] at ok
  obtain ⟨_,data,ok⟩ := Defaults.splitBind ok
  cases ok
  rw [Memory.data] at data
  obtain ⟨slot,found,data⟩ := Defaults.splitBind data
  cases slot <;> cases data
  intro y
  by_cases eq : y = x
  · cases eq
    rw [Memory.iterator,Memory.iterator,Memory.slot_install,found]
    rfl
  · exact Memory.iterator_other _ _ eq

def Move.memory : Move → Memory
  | .more s => s.memory
  | .exit r => r.memory

theorem leave_stable (h v ps) : Stable h (leave h v ps).memory := by
  cases ps <;> exact fun _ => rfl

theorem Fire.stable {h f ps op out} (step : Fire h f ps op out) : Stable h out.memory := by
  cases step with
  | finish => exact leave_stable _ _ _
  | store _ _ write => exact assignment_stable write
  | _ => exact fun _ => rfl

theorem Tick.stable {s out} (step : Tick s out) : Stable s.memory out.memory := by
  cases step with
  | falloff => exact leave_stable _ _ _
  | run _ fired => exact fired.stable

theorem Journey.stable {s r} (ran : Journey s r) : Stable s.memory r.memory := by
  induction ran with
  | stop step => exact step.stable
  | step step _ ih => exact fun x => (ih x).trans (step.stable x)

theorem Resumed.stable {h v s r} (run : Resumed h v s r) : Stable h r.memory := by
  cases run with
  | start ran | proceed ran => exact ran.stable
  | _ => exact fun _ => rfl

theorem Terminal.available {r} (done : Terminal r) : r.state.available = true := by
  cases done <;> rfl

theorem Terminal.error {r} (done : Terminal r) (bad : r.result = .typeError) :
    r.state = .completed ∧ ∃ x, r.memory.iterator x = some .executing := by
  cases done with
  | reentrant hit => exact ⟨rfl,_,hit⟩
  | _ => cases bad

theorem unique_active {h receiver x} (clean : Memory.Clean h)
    (hit : (Origin.mark h .executing receiver).iterator x = some .executing) :
    receiver = .variable x := by
  cases receiver with
  | direct => exact False.elim (clean x hit)
  | «variable» y =>
    by_cases eq : x = y
    · cases eq; rfl
    · change (h.install y (.iterator .executing)).iterator x = _ at hit
      rw [Memory.iterator_other _ _ eq] at hit
      exact False.elim (clean x hit)

theorem Invoked.reentered_self {h n r} (inv : Invoked h n r) (clean : h.Clean)
    (bad : r.result = .typeError) :
    ∃ x, n.receiver = .variable x ∧ r.memory.iterator x = some .completed := by
  cases inv with
  | @delivered state arg final _ ready _ run =>
    obtain ⟨closed,x,hit⟩ := (run.terminal ready).error bad
    rw [run.stable x] at hit
    have self := unique_active clean hit
    refine ⟨x,self,?_⟩
    change (n.receiver.mark final.memory final.state).iterator x = _
    rw [self,closed]
    exact Memory.iterator_install ..

theorem Invoked.clean {h n r} (inv : Invoked h n r) (pre : h.Clean) : r.memory.Clean := by
  cases inv with
  | @delivered state arg final _ ready _ run =>
    intro x hit
    change (n.receiver.mark final.memory final.state).iterator x = some .executing at hit
    have during := run.stable x
    cases origin : n.receiver with
    | direct =>
      rw [origin] at hit during
      exact pre x (during.symm.trans hit)
    | «variable» y =>
      rw [origin] at hit during
      change (final.memory.install y (.iterator final.state)).iterator x = _ at hit
      by_cases eq : x = y
      · cases eq
        rw [Memory.iterator_install] at hit
        have ok := (run.terminal ready).available
        rw [Option.some.inj hit] at ok
        cases ok
      · rw [Memory.iterator_other _ _ eq] at hit
        change final.memory.iterator x = (h.install y (.iterator .executing)).iterator x at during
        rw [Memory.iterator_other _ _ eq] at during
        exact pre x (during.symm.trans hit)
end JsProof.Test262.GeneratorMethod
