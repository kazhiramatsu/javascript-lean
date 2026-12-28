import Test262JumpLineLoop

/-!
For every incoming counter state the newline case retains no target and reaches the inner update. An inline target propagates through the inner statement to the distinct outer label. No unreachable identifier is read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpLine
def current (again : Bool) (s : State) := if again then s.j else some s.i

def finalState (again newline : Bool) (s : State) :=
  if again then {s with i := 2, j := some (if newline then 2 else 1)}
  else {s with i := if newline then 2 else 1}

theorem inner_newline (again : Bool) (site : Site) (s : State) :
    nested again site true s = some (.normal (some .undef),
      if again then {s with j := some 2} else s) := by
  cases site <;> cases again <;> rfl

theorem inner_inline (again : Bool) (site : Site) (s : State) :
    nested again site false s =
      some ((transfer again (some site.outer)).fill .undef,
        if again then {s with j := some 1} else s) := by
  cases site <;> cases again <;> rfl

theorem execution (again : Bool) (site : Site) (newline : Bool) (s : State) :
    run again site newline s = some (.normal (some .undef),finalState again newline s) := by
  cases site <;> cases again <;> cases newline <;> rfl

theorem observed_counter (again newline : Bool) (s : State) :
    current again (finalState again newline s) = some (if newline then 2 else 1) ∧
    (finalState again newline s).reads = s.reads := by
  cases again <;> exact ⟨rfl,rfl⟩

theorem separated (again : Bool) (site : Site) (s : State) :
    run again site true s ≠ run again site false s := by
  rw [execution,execution]
  intro eq
  have same := congrArg (current again) (Prod.mk.inj (Option.some.inj eq)).2
  rw [(observed_counter _ _ _).1,(observed_counter _ _ _).1] at same
  cases same

end JsProof.Test262.JumpLine
