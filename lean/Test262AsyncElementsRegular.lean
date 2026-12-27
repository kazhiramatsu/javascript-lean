import Test262AsyncElementsCore
import Test262AsyncElementsRead

/-!
The ordinary and private members are installed by the existing class
semantics. Preflight assertions inspect the freshly constructed instance.
Control then transfers through the shared async observer to the callback.
-/
set_option backward.match.sparseCases false
set_option Elab.async false

namespace JsProof.Test262.AsyncElements
open Values Classes Classes.WithProperties

def Program.run (p : Program) (f : Apply) : Option Store := do
  let (.normal (),declared) ← declare f empty p.subject | none
  let made ← execute f declared (p.method.setup.take 1)
  p.method.observe f made p.expected (fun h => execute f h p.assertions)

def Program.Success (p : Program) (f : Apply) (last : Store) : Prop :=
  ∃ declared made,
    declare f empty p.subject = some (.normal (),declared) ∧
    execute f declared (p.method.setup.take 1) = some made ∧
    p.method.Trace f made p.expected (fun h => execute f h p.assertions) last

theorem Program.run_iff (p : Program) (f : Apply) (last : Store) :
    p.run f = some last ↔ p.Success f last := by
  unfold run
  constructor
  · intro ok
    obtain ⟨⟨c,declared⟩,decl,ok⟩ := bindSome ok
    cases c with
    | typeError | throwValue => cases ok
    | normal u =>
      cases u
      obtain ⟨made,new,done⟩ := bindSome ok
      exact ⟨declared,made,decl,new,(Entry.observe_iff _ _ _ _ _ _).mp done⟩
  · rintro ⟨declared,made,decl,new,done⟩
    simp only [decl,Option.bind_eq_bind,Option.bind_some,new]
    exact (Entry.observe_iff _ _ _ _ _ _).mpr done

theorem Program.Success.effects {p : Program} {f : Apply} {last : Store}
    (run : p.Success f last) :
    ∃ declared made seen restored r,
      declare f empty p.subject = some (.normal (),declared) ∧
      Completes f declared (p.method.setup.take 1) made ∧
      Completes f made p.method.setup.tail seen ∧ p.method.Recovered seen restored ∧
      p.method.Entered f restored r ∧ r.value = p.expected ∧
      Delivery (inspect p.expected (fun h => execute f h p.assertions)) p.method.generator
        r.value r.now r.whenReady last ∧ Completes f r.whenReady p.assertions last := by
  obtain ⟨declared,made,decl,new,trace⟩ := run
  obtain ⟨seen,restored,r,first,probe,call,eq,done,checks⟩ := trace.effects
  exact ⟨declared,made,seen,restored,r,decl,execute_sound new,first,probe,call,
    eq,done,execute_sound checks⟩

def Program.check (p : Program) : Bool := (p.run (applyCode 12)).isSome

theorem Program.check_iff (p : Program) :
    p.check = true ↔ ∃ last, p.Success (applyCode 12) last := by
  unfold check
  constructor
  · intro ok
    cases run : p.run (applyCode 12) with
    | none => rw [run] at ok; cases ok
    | some last => exact ⟨last,(run_iff _ _ _).mp run⟩
  · rintro ⟨last,done⟩
    rw [(run_iff _ _ _).mpr done]
    rfl

end JsProof.Test262.AsyncElements
