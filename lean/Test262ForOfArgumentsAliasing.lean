import Test262ForOfArgumentsRun

/-!
For arbitrary input values and right-hand sides, shifting three
formals changes subsequent reads only for the mapped arguments object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Arguments
def exampleCall (strict : Bool) (a b c x y z : Atom) : Program :=
  ⟨strict,.aliasing a b c [x,y,z],3⟩

def finalFrame (strict : Bool) (a b c : Atom) : Frame :=
  let o := Objects.Arguments.visible 0 [a,b,c]
  let o0 := (rotate o (triple strict a b c) 0).args
  let o1 := (rotate o0 (triple strict b c (num 0)) 1).args
  rotate o1 (triple strict c (num 0) (num 1)) 2

/-- Distinct simple formals and three supplied values induce a
fully linked argument map if the function is sloppy. -/
theorem aliasing_sloppy (a b c x y z : Atom) :
    History (exampleCall false a b c x y z) [⟨a,x⟩,⟨c,y⟩,⟨num 1,z⟩]
      (finalFrame false a b c) := history_iff.mp rfl

/-- Strict formals receive the same writes but the iterator keeps
reading the three original arguments. -/
theorem aliasing_strict (a b c x y z : Atom) :
    History (exampleCall true a b c x y z) [⟨a,x⟩,⟨b,y⟩,⟨c,z⟩]
      (finalFrame true a b c) := history_iff.mp rfl

theorem final_parameters (strict a b c) :
    (finalFrame strict a b c).params = some (triple strict (num 0) (num 1) (num 2)) := rfl

theorem initial_preserved (a b c) :
    (finalFrame true a b c).args = Objects.Arguments.visible 0 [a,b,c] := rfl

theorem indices_mapped (a b c) :
    lookup (finalFrame false a b c).args 0 = some (num 0) ∧
    lookup (finalFrame false a b c).args 1 = some (num 1) ∧
    lookup (finalFrame false a b c).args 2 = some (num 2) := ⟨rfl,rfl,rfl⟩

end JsProof.Test262.ForOf.Arguments
