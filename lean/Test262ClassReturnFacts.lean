import Test262ClassReturn

/-!
Independent laws for effects and exception provenance of the constructor machine.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Derived
open Values Objects

theorem State.increment_self {s : State} {name n after}
    (ok : s.increment name = some (n,after)) : after.self = s.self := by
  unfold State.increment at ok
  cases v : s.variable name with
  | none => rw [v] at ok; cases ok
  | some c =>
    rw [v] at ok
    cases c with
    | counter n =>
      obtain ⟨_,_,ok⟩ := splitBind ok
      cases ok
      rfl
    | _ => cases ok

theorem base_self {p id s after}
    (ran : baseEffect p id s = some after) : after.self = s.self := by
  let start := if p.name.isSome then s.note .base else s
  have first : start.self = s.self := by unfold start; split <;> rfl
  unfold baseEffect at ran
  cases write : p.writes with
  | none =>
    rw [write] at ran
    cases inc : p.increments with
    | none => rw [inc] at ran; cases ran; exact first
    | some name =>
      rw [inc] at ran
      change (do return (← start.increment name).2) = some after at ran
      obtain ⟨⟨_,_⟩,step,ran⟩ := splitBind ran
      cases ran
      exact (State.increment_self step).trans first
  | some n =>
    rw [write] at ran
    obtain ⟨h,_,ran⟩ := splitBind ran
    cases inc : p.increments with
    | none => rw [inc] at ran; cases ran; exact first
    | some name =>
      rw [inc] at ran
      let mid := (start.withHeap h).note (.writeProp n)
      change (do return (← mid.increment name).2) = some after at ran
      obtain ⟨⟨_,_⟩,step,ran⟩ := splitBind ran
      cases ran
      exact (State.increment_self step).trans first

-- The second base call still allocates a fresh object and runs its effects.
-- Its receiver never replaces the previously initialized derived receiver.
theorem double_super {d : Definition} {s : State} {parent id after first}
    (present : d.parent = some parent) (already : s.self = some first)
    (ran : runBase parent (s.note .superCall) = some (id,after)) :
    s.env.h.node id = none ∧ after.self = some first ∧
      superCall d s = some (.raised .repeated,after) := by
  obtain ⟨fresh,_,_,_,effects⟩ := base_runs ran
  have still : after.self = some first := (base_self effects).trans already
  exact ⟨fresh,still,super_after_base present ran still⟩

theorem iterator_error {h v} :
    Why.kind h (.iterator v) = some .harness ↔ HarnessException h (.throwValue v) := by
  rw [← recognized_iff,Why.kind]
  cases isHarnessError h (.throwValue v) <;> simp

theorem missing_before_entry {d : Definition} {s name answer next}
    (other : name ≠ d.name) (ok : construct d s name = some (answer,next)) :
    answer = .exception (.absent name) ∧ next = s ∧
    Realm.scriptNames.contains name = false ∧ lookup name s.env.h.extra.classes = none := by
  cases constructed ok with
  | absent _ globalMissing notInstalled => exact ⟨rfl,rfl,globalMissing,notInstalled⟩
  | body same _ _ _ => exact False.elim (other same)

theorem finally_binds {d body handler block s middle after id}
    (returned : executeAll d s body = some (.returned .undef,middle))
    (cleanup : executeAll d (middle.note .finallyBody) block = some (.normal,after))
    (bound : after.self = some id) :
    attempt d s ⟨body,handler,some block⟩ = some (.returned .undef,after) ∧
      finish after.self (.returned .undef) = .object id := by
  constructor
  · unfold attempt
    change (do
      let prior ← executeAll d s body
      let handled ← handle d prior handler
      finalize d handled (some block)) = _
    rw [returned]
    change (do
      let handled ← handle d (.returned .undef,middle) handler
      finalize d handled (some block)) = _
    rw [returns_bypass_catch]
    exact finally_returns cleanup
  · rw [bound]
    rfl

theorem primitive_before_receiver (receiver : Option ObjectId)
    {v : JSVal} (notUndef : v ≠ .undef)
    (notObject : ∀ i, v ≠ .object i) :
    finish receiver (.returned v) = .exception .primitive := by
  cases v with
  | primitive value =>
    cases value <;> first | rfl | exact False.elim (notUndef rfl)
  | object id => exact False.elim (notObject id rfl)
  | symbol => rfl

theorem cleanup_error (receiver : Option ObjectId) (v : JSVal) (cause : Why) (after : State) :
    finish receiver (combineClose (.returned v) (.raised cause,after)).1 =
      .exception cause := rfl
end JsProof.Test262.Classes.Derived
