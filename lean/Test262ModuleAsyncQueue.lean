import Test262ModuleAsyncCallbacks

/-!
ECMA-262 (2025) §§27.2.2 and 27.7.5.3. A queued call of a thenable
precedes the reaction that resumes an await. A pending promise with no
runnable jobs cannot resume. Runs gives a bound-independent FIFO derivation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleAsync
open Values

open Objects

-- Only a primitive or a value without a callable then can be resolved
-- from the admitted thenable method. Rejecting a promise as a reason
-- does not assimilate it. Unhandled rejections remain independently visible.
def invokeThen (s : World) (id : Nat) : Method → Option World
  | .fulfill i => do
    let v ← readInput s i
    if let some (.callable _) := entity s v then none else settle s id (.fulfilled v)
  | .reject i | .raise i => do settle s id (.rejected (← readInput s i))

def multiply (s : World) (id factor : Nat) : Outcome → Option World
  | .fulfilled v => do settle s id (.fulfilled (← exactNumber ((← natural v) * factor)))
  | .rejected reason => settle s id (.rejected reason)

abbrev Delivery := Option Outcome × World

def react (s : World) : Job → Option Delivery
  | (.callThen id method,.fulfilled _) => do return (none,← invokeThen s id method)
  | (.callThen ..,.rejected _) => none
  | (.multiply child factor,r) => do return (none,← multiply s child factor r)
  | (.push child v,r) => do return (none,← pushJob s child v r)
  | (.compare child expected,r) => do return (none,← compareJob s child expected r)
  | (.notify child,r) => do return (none,← notifyJob s child r)
  | (.replace child name edits,r) => do return (none,← replaceJob s child name edits r)
  | (.wake _,r) => some (some r,s)
  | (.moduleDone,r) => some (none,{s with delivered := r :: s.delivered})

def popped (s : World) (j : Job) (tail : List Job) : World :=
  {s with engine := {s.engine with queue := tail}, reverse := j :: s.reverse}

-- Stop at the first resumption. Running out of steps cannot supply a
-- resume value and cannot certify an unfinished queue as drained.
def pump : Nat → World → Option Delivery
  | 0,_ => none
  | n+1,s => do
    match s.engine.queue with
    | [] => return (none,s)
    | j :: tail =>
      let (r,t) ← react (popped s j tail) j
      match r with
      | some v => return (some v,t)
      | none => pump n t

inductive Runs : World → Option Outcome → World → Prop where
  | drained : s.engine.queue = [] → Runs s none s
  | resume : s.engine.queue = j :: js →
      react (popped s j js) j = some (some r,t) → Runs s (some r) t
  | next : s.engine.queue = j :: js →
      react (popped s j js) j = some (none,t) → Runs t r last → Runs s r last

theorem pump_sound {fuel s r t} (h : pump fuel s = some (r,t)) : Runs s r t := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ fuel ih =>
    rw [pump] at h
    cases eq : s.engine.queue with
    | nil =>
      rw [eq] at h
      cases h
      exact .drained eq
    | cons j tail =>
      rw [eq] at h
      obtain ⟨⟨out,u⟩,step,rest⟩ := Assign.bind_some_iff.mp h
      cases out with
      | none => exact .next eq step (ih rest)
      | some v =>
        change some (some v,u) = some (r,t) at rest
        cases rest
        exact .resume eq step

theorem Runs.equivalent {s r t} (steps : Runs s r t) :
    ∃ n, ∀ k ≥ n, pump k s = some (r,t) := by
  induction steps with
  | drained empty =>
    refine ⟨1,?_⟩
    intro n ge
    cases n with
    | zero => contradiction
    | succ n => rw [pump,empty]; rfl
  | resume queued step =>
    refine ⟨1,?_⟩
    intro n ge
    cases n with
    | zero => contradiction
    | succ n => simp only [pump,queued,step,Option.bind_eq_bind,Option.bind_some,pure]
  | next queued step _ ih =>
    obtain ⟨n,large⟩ := ih
    refine ⟨n+1,?_⟩
    intro k ge
    cases k with
    | zero => contradiction
    | succ k =>
      simp only [pump,queued,step,Option.bind_eq_bind,Option.bind_some]
      exact large k (Nat.le_of_succ_le_succ ge)

theorem Runs.unique {s r t q u} (a : Runs s r t) (b : Runs s q u) : r = q ∧ t = u := by
  obtain ⟨n,hn⟩ := a.equivalent
  obtain ⟨m,hm⟩ := b.equivalent
  have eq := Option.some.inj ((hn _ (Nat.le_max_left n m)).symm.trans (hm _ (Nat.le_max_right n m)))
  exact Prod.mk.inj eq

def wait (s : World) (v : V) : Option (Outcome × World) := do
  let (id,t) ← resolve s v
  let parked ← listen t id (.wake id)
  let (some r,last) ← pump 128 parked | none
  return (r,last)

def Resumed (s : World) (v : V) (r : Outcome) (last : World) : Prop :=
  ∃ id t parked, resolve s v = some (id,t) ∧ listen t id (.wake id) = some parked ∧
    Runs parked (some r) last

theorem resumed {s v r last} (ok : wait s v = some (r,last)) : Resumed s v r last := by
  unfold wait at ok
  obtain ⟨⟨id,t⟩,a,h⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨parked,b,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨⟨out,u⟩,c,h⟩ := Assign.bind_some_iff.mp h
  cases out with
  | none => contradiction
  | some v =>
    change some (v,u) = some (r,last) at h
    cases h
    exact ⟨id,t,parked,a,b,pump_sound c⟩

end JsProof.Test262.ModuleAsync
