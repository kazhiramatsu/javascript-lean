import Test262YieldPause

set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring.Yielding
open Write

/-!
IteratorClose over nested assignments. Each cleanup consumes the actual
post-state of the preceding operation. An incoming return is a normal
completion for the close-result check, while an incoming throw takes
priority over any new exception.
-/

def unwind : List Cursor → Except Error Unit → Action Unit
  | [], prior => ⟨fun s => some (prior,s)⟩
  | it :: rest, prior =>
    ⟨fun s => match (settle it prior).run s with
      | none => none
      | some (outcome,t) => (unwind rest outcome).run t⟩

def within (stack : List Cursor) (a : Action Unit) : Action Unit :=
  ⟨fun s => match a.run s with
    | none => none
    | some (result,t) => (unwind stack result).run t⟩

def Pause.active (pause : Pause) : List Cursor :=
  match pause.saved with
  | .property _ slot => slot.pending ++ pause.enclosing
  | .defaultValue _ => pause.enclosing

def completeKey (strict : Bool) (base : Value) (slot : Slot) (v : Value) : Action Unit :=
  ⟨fun s => match (convertedKey v).run s with
    | none => none
    | some (.error e,t) => (unwind slot.pending (.error e)).run t
    | some (.ok key,t) =>
      (do
        let (value,more) ← slot.read
        within more (put value (.member base key strict)) : Action Unit).run t⟩

def continueWith (strict : Bool) (pause : Pause) (v : Value) : Action Unit :=
  within pause.enclosing <| match pause.saved with
    | .property base slot => completeKey strict base slot v
    | .defaultValue dest => deliver (pattern strict) v dest

def returning (pause : Pause) (v : Value) : Action Value := do
  unwind pause.active (.ok ())
  pure v

inductive Closed : List Cursor → State → Except Error Unit → State → Except Error Unit → Prop
  | nil : Closed [] s prior s prior
  | cons : (cleanup it).run s = some (result,t) →
      Closed tail t (closeResult prior result) u final →
      Closed (it :: tail) s prior u final

theorem unwind_iff {stack s prior t result} :
    (unwind stack prior).run s = some (result,t) ↔ Closed stack s prior t result := by
  induction stack generalizing s prior with
  | nil =>
    constructor
    · intro h
      change some (prior,s) = some (result,t) at h
      cases h
      exact .nil
    · intro h; cases h; rfl
  | cons it rest ih =>
    constructor
    · intro h
      cases step : (cleanup it).run s with
      | none => simp [unwind,settle,step] at h
      | some out =>
        obtain ⟨r,u⟩ := out
        simp only [unwind,settle,step] at h
        exact .cons step (ih.mp h)
    · intro h
      cases h with
      | cons step more =>
        simp only [unwind,settle,step]
        exact ih.mpr more

theorem Closed.prioritized {stack s t e result}
    (h : Closed stack s (.error e) t result) : result = .error e := by
  induction stack generalizing s with
  | nil => cases h; rfl
  | cons _ _ ih =>
    cases h with
    | cons _ more => exact ih more

theorem Closed.unique {stack a b s prior t u}
    (x : Closed stack s prior t a) (y : Closed stack s prior u b) : a = b ∧ t = u := by
  have eq := (unwind_iff.mpr x).symm.trans (unwind_iff.mpr y)
  cases eq
  exact ⟨rfl,rfl⟩

theorem returning_iff {pause v s t w} :
    (returning pause v).run s = some (.ok w,t) ↔
      Closed pause.active s (.ok ()) t (.ok ()) ∧ w = v := by
  unfold returning
  constructor
  · intro h
    cases closed : (unwind pause.active (.ok ())).run s with
    | none => rw [unknown_bind closed] at h; cases h
    | some state =>
      obtain ⟨endState,u⟩ := state
      cases endState with
      | error e => rw [abrupt_bind closed] at h; cases h
      | ok z =>
        cases z
        rw [normal_bind closed] at h
        change some (Except.ok v,u) = some (Except.ok w,t) at h
        cases h
        exact ⟨unwind_iff.mp closed,rfl⟩
  · rintro ⟨closed,rfl⟩
    rw [normal_bind (unwind_iff.mpr closed)]
    rfl

theorem failed_cleanup {pause v s t e}
    (h : Closed pause.active s (.ok ()) t (.error e)) :
    (returning pause v).run s = some (.error e,t) :=
  abrupt_bind (unwind_iff.mpr h) _

theorem no_return_step (it : Cursor) (base : Value) (v : Value) (s : State) :
    (returning ⟨.property base (.item it),[]⟩ v).run s =
      (returning ⟨.property base (.rest it),[]⟩ v).run s := rfl

end JsProof.Test262.Destructuring.Yielding
