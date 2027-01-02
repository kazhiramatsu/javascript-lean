import JModelAsyncNameCall

/-!
Two native promises precede the first subscription. After settling
the awaited argument, install the continuation and then subscribe
the final helper to the enclosing promise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AsyncName
open Test262 Flow.Linear AsyncMachine
open AsyncNamedScope (Machine World Event Report outcome generatorObject prepare)

def launch (g : Bool) (r : Report) : Code World Event :=
  (emit fun w => ((),w.alloc.alloc)).bind fun _ =>
  fetch (if g then some (.fulfilled generatorObject) else outcome r.2) fun first =>
  (AsyncMachine.modify fun w => w.settle 1 first).bind fun _ =>
  (AsyncMachine.modify fun w => w.subscribe 1 (if g then .start else .resume)).bind fun _ =>
  (emit fun w => ((),w.alloc)).bind fun _ =>
  (AsyncMachine.modify fun w => w.subscribe 0 .done).bind fun _ =>
  .done (if g then .suspendedStart else .enter)

theorem launch_eq (g : Bool) (r : Report) (s : World) :
    effect (launch g r) s = (do
      let first ← (if g then some (.fulfilled generatorObject) else outcome r.2)
      let w ← s.alloc.alloc.settle 1 first
      let w ← w.subscribe 1 (if g then .start else .resume)
      let w ← w.alloc.subscribe 0 .done
      pure ((if g then .suspendedStart else .enter),w)) := by
  rw [launch,sequence,emit_effect,Option.bind_eq_bind,Option.bind_some,Flow.Linear.lookup]
  cases (if g then some (.fulfilled generatorObject) else outcome r.2) with
  | none => rfl
  | some initial =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [sequence,AsyncMachine.modify,effect,Flow.Linear.lookup]
    cases s.alloc.alloc.settle 1 initial with
    | none => rfl
    | some a =>
      dsimp only [Option.bind_eq_bind,Option.bind,effect]
      rw [sequence,AsyncMachine.modify,effect,Flow.Linear.lookup]
      cases a.subscribe 1 (if g then .start else .resume) with
      | none => rfl
      | some b =>
        dsimp only [Option.bind_eq_bind,Option.bind,effect]
        rw [sequence,emit_effect,Option.bind_eq_bind,Option.bind_some,
          sequence,AsyncMachine.modify,effect,Flow.Linear.lookup]
        cases b.alloc.subscribe 0 .done <;> rfl

def Started {W : Type} (w : W) (g : Bool) (r : Report) (m : Machine) :=
  ∃ e, Ends (Cell.right.embed (launch g r)) (w,{}) e (w,m.world) ∧ m.events = [e]

theorem started {W : Type} {w : W} {g : Bool} {r : Report} {m : Machine} :
    Started w g r m ↔ prepare g r = some m := by
  have eq : (effect (launch g r) {}).map (fun pair => Machine.mk pair.2 [pair.1]) =
      prepare g r := by
    rw [launch_eq,prepare]
    cases g <;> obtain ⟨n,x⟩ := r <;> cases x with
    | returned a => cases a <;> rfl
    | threwTypeError => rfl
  rw [← eq]
  unfold Started
  refine Iff.trans (b := ∃ e, effect (launch g r) {} = some (e,m.world) ∧ m.events = [e]) ?_ ?_
  · exact exists_congr fun _ => and_congr
      (preserved.trans ((and_iff_right rfl).trans trace_iff)) Iff.rfl
  cases effect (launch g r) {} with
  | none =>
    constructor
    · rintro ⟨_,bad,_⟩; cases bad
    · intro bad; cases bad
  | some pair =>
    obtain ⟨event,t⟩ := pair
    obtain ⟨world,es⟩ := m
    constructor
    · rintro ⟨_,same,events⟩
      cases same; cases events; rfl
    · intro h; cases h; exact ⟨_,rfl,rfl⟩

end JsProof.JSCert.Registered.AsyncName
