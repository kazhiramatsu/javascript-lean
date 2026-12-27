import ObjectArrayCallbackStep

/-! Fuel counts visited positions, including skipped holes. A missing
budget cannot manufacture a completion. Trace entries record each
observation and the exact callback arguments if it was invoked. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArrayCallback

structure Trail (S : Type) where
  result : Completion Value
  heap : Heap S
  events : List Event
  deriving DecidableEq, Repr

variable {S : Type}

def Trail.prepend (event : Event) (tail : Trail S) : Trail S :=
  {tail with events := event :: tail.events}

def Loop.scan (q : Loop S) (h : Heap S) (s : Progress) (pos : Nat) : Nat → Option (Trail S)
  | 0 => if pos < q.length then none else some ⟨q.finish s,h,[]⟩
  | fuel+1 =>
    if pos < q.length then
      (q.tick h s pos).bind fun step =>
        match nextStep step.result with
        | .finish result => some ⟨result,step.heap,[step.event]⟩
        | .advance u => (q.scan step.heap u (pos+1) fuel).map (Trail.prepend step.event)
    else some ⟨q.finish s,h,[]⟩

inductive Visits (q : Loop S) : Heap S → Progress → Nat → Trail S → Prop where
  | done : ¬ p < q.length → Visits q h s p ⟨q.finish s,h,[]⟩
  | stop : p < q.length → q.tick h s p = some step → nextStep step.result = .finish result →
      Visits q h s p ⟨result,step.heap,[step.event]⟩
  | more : p < q.length → q.tick h s p = some step → nextStep step.result = .advance u →
      Visits q step.heap u (p+1) tail → Visits q h s p (tail.prepend step.event)

variable {q : Loop S} {h : Heap S} {s : Progress} {p fuel : Nat} {out other : Trail S}

theorem Visits.run (steps : Visits q h s p out) (room : out.events.length ≤ fuel) :
    q.scan h s p fuel = some out := by
  induction steps generalizing fuel with
  | done endPos => cases fuel <;> rw [Loop.scan,ite_eq_right endPos]
  | stop valid observed stop =>
    cases fuel with
    | zero => cases room
    | succ n =>
      rw [Loop.scan,ite_eq_left valid,observed]
      dsimp only [Option.bind]
      rw [stop]
  | more valid observed next _ ih =>
    cases fuel with
    | zero => cases room
    | succ n =>
      rw [Loop.scan,ite_eq_left valid,observed]
      dsimp only [Option.bind]
      rw [next]
      dsimp only
      rw [ih (Nat.le_of_succ_le_succ room)]
      rfl

theorem scan_iff :
    q.scan h s p fuel = some out ↔ Visits q h s p out ∧ out.events.length ≤ fuel := by
  refine ⟨?_,fun pair => pair.1.run pair.2⟩
  intro ok
  induction fuel generalizing h s p out with
  | zero =>
    rw [Loop.scan] at ok
    split at ok
    · cases ok
    · next finished => cases ok; exact ⟨.done finished,Nat.zero_le _⟩
  | succ n ih =>
    rw [Loop.scan] at ok
    split at ok
    · next active =>
      obtain ⟨step,tick,rest⟩ := Assign.bind_some_iff.mp ok
      cases hit : nextStep step.result with
      | finish result =>
        rw [hit] at rest
        cases rest
        exact ⟨.stop active tick hit,Nat.succ_le_succ (Nat.zero_le _)⟩
      | advance u =>
        rw [hit] at rest
        obtain ⟨tail,ran,eq⟩ := Assign.map_some rest
        cases eq
        obtain ⟨steps,room⟩ := ih ran
        exact ⟨.more active tick hit steps,Nat.succ_le_succ room⟩
    · next finished => cases ok; exact ⟨.done finished,Nat.zero_le _⟩

theorem Visits.deterministic (a : Visits q h s p out) (b : Visits q h s p other) : out = other :=
  Option.some.inj ((a.run (Nat.le_add_right _ other.events.length)).symm.trans
    (b.run (Nat.le_add_left _ out.events.length)))

theorem Visits.bound (steps : Visits q h s p out) : out.events.length ≤ q.length - p := by
  induction steps with
  | done => exact Nat.zero_le _
  | stop valid _ _ => exact Nat.lt_sub_iff_add_lt.mpr (by rw [List.length_nil,Nat.zero_add]; exact valid)
  | @more p _ _ _ _ tail valid _ _ _ ih =>
    have inside : tail.events.length + p < q.length := by
      have room : tail.events.length + (p+1) ≤ q.length := Nat.add_le_of_le_sub valid ih
      rw [Nat.add_succ] at room
      exact room
    exact Nat.lt_sub_iff_add_lt.mpr inside

theorem Visits.schedule (steps : Visits q h s p out) :
    out.events.map Event.index = ArraySearch.schedule q.window p out.events.length := by
  induction steps with
  | done => rfl
  | stop _ ok _ =>
    exact congrArg (fun k => [k]) (tick_index ok)
  | more _ ok _ _ ih =>
    rw [Trail.prepend,List.map_cons,List.length_cons,ArraySearch.schedule]
    rw [tick_index ok,ih]

theorem Visits.full (steps : Visits q h s 0 out) :
    q.scan h s 0 q.length = some out := steps.run steps.bound

theorem scan_mono {extra : Nat} (ok : q.scan h s p fuel = some out) (room : fuel ≤ extra) :
    q.scan h s p extra = some out := by
  obtain ⟨steps,bound⟩ := scan_iff.mp ok
  exact steps.run (Nat.le_trans bound room)

end JsProof.Objects.ArrayCallback
