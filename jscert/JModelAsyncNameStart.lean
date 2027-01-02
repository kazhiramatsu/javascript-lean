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
  simp only [launch,sequence,emit_effect,Option.bind_eq_bind,Option.bind_some,
    AsyncMachine.modify,effect,Flow.Linear.lookup]
  cases (if g then some (.fulfilled generatorObject) else outcome r.2) with
  | none => rfl
  | some initial =>
    simp only [Option.bind_some]
    cases s.alloc.alloc.settle 1 initial with
    | none => rfl
    | some a =>
      simp only [Option.bind_some]
      cases a.subscribe 1 (if g then .start else .resume) with
      | none => rfl
      | some b =>
        simp only [Option.bind_some]
        cases b.alloc.subscribe 0 .done <;> rfl

def Started {W : Type} (w : W) (g : Bool) (r : Report) (m : Machine) :=
  ∃ e, Ends (Cell.right.embed (launch g r)) (w,{}) e (w,m.world) ∧ m.events = [e]

theorem started {W : Type} {w : W} {g : Bool} {r : Report} {m : Machine} :
    Started w g r m ↔ prepare g r = some m := by
  have eq : (effect (launch g r) {}).map (fun pair => Machine.mk pair.2 [pair.1]) =
      prepare g r := by
    rw [launch_eq,prepare]
    cases g <;> simp only [Option.bind_eq_bind,Option.map_bind,Function.comp_def] <;> rfl
  rw [← eq]
  simp only [Started,preserved,true_and]
  simp only [relation,runs_iff]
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
