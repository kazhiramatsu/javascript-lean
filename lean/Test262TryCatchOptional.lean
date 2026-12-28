import Test262TryCatchVisibility

/-!
An omitted catch binding still evaluates the block in a fresh lexical environment. A throw from that block crosses the call boundary. The final Test262 checks distinguish ReferenceError for a missing identifier from Test262Error explicitly thrown by the handler.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryCatch
open JsProof.Values (Datum)
open GeneratorMeta (unpack repack)

structure Block where
  initial : Datum
  changed : Datum
  mask : Datum
  expected : Datum
  deriving Lean.ToExpr

def Block.begin (b : Block) : World :=
  realm [] [("x",.primitive b.initial),("ranCatch",flag false)] {}

def Block.attempt (b : Block) (strict : Bool) : Action := fun s => do
  let t ← write strict "x" (.primitive b.changed) s
  pure (.thrown (.object 3),t)

/-- Both local declarations have evaluated their inert initializers before
    the only reference in the block. No catch parameter is installed. -/
def Block.handler (b : Block) (strict : Bool) : Handler := fun _ =>
  localBlock [("y",flag true),("x",.primitive b.mask)] (assign strict "ranCatch" (flag true))

def Block.finalState (b : Block) : World :=
  realm [] [("ranCatch",flag true),("x",.primitive b.changed),
    ("x",.primitive b.initial),("ranCatch",flag false)] {}

theorem lexical (b : Block) (strict : Bool) :
    Accepted (b.attempt strict) (b.handler strict) b.begin b.finalState ∧
    fetch strict "ranCatch" b.finalState = some (flag true) ∧
    fetch strict "x" b.finalState = some (.primitive b.changed) ∧
    TryFlow.Called .undef .undef (read strict "y") none none b.finalState
      (.error (.object 5)) b.finalState := by
  refine ⟨accept_iff.mp ?_,?_,?_,TryFlow.call_iff.mp ?_⟩
  all_goals cases strict <;> rfl

def Block.observe (b : Block) (strict : Bool) : Option V := do
  let t ← accept (b.attempt strict) (b.handler strict) b.begin
  let .primitive (.flag true) ← fetch strict "ranCatch" t | none
  let .primitive x ← fetch strict "x" t | none
  guard (Harness.same x b.expected)
  let (answer,_) ← TryFlow.call .undef .undef (read strict "y") none none t
  let .error err := answer | none
  pure err

def Block.Passed (b : Block) (strict : Bool) : Prop :=
  Accepted (b.attempt strict) (b.handler strict) b.begin b.finalState ∧
    fetch strict "ranCatch" b.finalState = some (flag true) ∧
    fetch strict "x" b.finalState = some (.primitive b.expected) ∧
    TryFlow.Called .undef .undef (read strict "y") none none b.finalState
      (.error (.object 5)) b.finalState

theorem lexical_iff {b : Block} {strict} :
    b.observe strict = some (.object 5) ↔ b.Passed strict := by
  obtain ⟨flow,ran,x,err⟩ := lexical b strict
  have observed : b.observe strict =
      (if Harness.same b.changed b.expected then some (.object 5) else none) := by
    unfold Block.observe
    rw [accept_iff.mpr flow]
    dsimp only [Option.bind_eq_bind,bind,Option.bind]
    rw [ran,x]
    dsimp only [flag]
    rw [TryFlow.call_iff.mpr err]
    cases eq : Harness.same b.changed b.expected <;> rfl
  rw [observed]
  constructor
  · intro h
    cases check : Harness.same b.changed b.expected with
    | false => rw [check] at h;cases h
    | true =>
      rw [(Harness.same_iff _ _).mp check] at x
      exact ⟨flow,ran,x,err⟩
  · rintro ⟨_,_,answer,_⟩
    have eq : b.changed = b.expected := Objects.Value.primitive.inj
      (Option.some.inj (x.symm.trans answer))
    rw [(Harness.same_iff _ _).mpr eq]
    rfl

def replacement : Handler := fun _ => localBlock [] (TryFlow.raise (.object 4))
def tester (s : World) := TryFlow.call .undef .undef (TryFlow.raise (.object 3))
  (some replacement) none s

theorem replacement_throws (s : World) :
    TryFlow.Called .undef .undef (TryFlow.raise (.object 3)) (some replacement)
      none s (.error (.object 4)) s := TryFlow.call_iff.mp rfl

end JsProof.Test262.TryCatch
