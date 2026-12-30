import Test262HarnessSelfCatch

/-!
The caller resets the only live reference to null before every try block. This local error projection is independent of Date slots and representation choices in the unobserved diagnostic string.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessRelative
open Objects
open Values (Text)
open GeneratorMeta (V unpack guarded)
open TryCatch (fetch write property catchAs)
namespace Error

def copy (strict : Bool) : TryCatch.Action := fun h => do
  let e ← fetch strict "err" h
  TryCatch.assign strict "thrown" e h

def reset (strict : Bool) := HarnessSelf.declare strict "thrown" (.primitive .null) HarnessSelf.initial

def caught (strict : Bool) (text : Text) : Option Unit := do
  let h ← reset strict
  let (.thrown e,t) ← HarnessSelf.failWith text h | none
  let (.normal (some v),u) ← catchAs "err" (copy strict) e t | none
  guard (decide (v = e))
  guard (decide (fetch strict "thrown" u = some e))
  guard (decide (property u e "constructor" = some (.object 2)))
  guard (decide (fetch strict "Test262Error" u = some (.object 2)))

def Caught (strict : Bool) (text : Text) :=
  ∃ h e t u, reset strict = some h ∧
    HarnessSelf.failWith text h = some (.thrown e,t) ∧
    catchAs "err" (copy strict) e t = some (.normal (some e),u) ∧
    TryFlow.Execution .undef (HarnessSelf.failWith text) (some (catchAs "err" (copy strict))) none h
      (.normal (some e),u) ∧
    fetch strict "thrown" u = some e ∧ property u e "constructor" = some (.object 2) ∧
    fetch strict "Test262Error" u = some (.object 2)

theorem sound {strict text} (ok : caught strict text = some ()) : Caught strict text := by
  obtain ⟨h,init,rest⟩ := unpack ok
  obtain ⟨⟨r,t⟩,raised,rest⟩ := unpack rest
  cases r <;> try cases rest;done
  obtain ⟨⟨r,u⟩,handled,rest⟩ := unpack rest
  cases r <;> try cases rest;done
  rename_i value
  cases value <;> try cases rest;done
  obtain ⟨_,same,rest⟩ := unpack rest
  obtain ⟨_,visible,rest⟩ := unpack rest
  obtain ⟨_,found,ctor⟩ := unpack rest
  cases of_decide_eq_true (guarded same)
  exact ⟨h,_,t,u,init,raised,handled,TryFlow.caught raised handled,of_decide_eq_true (guarded visible),
    of_decide_eq_true (guarded found),of_decide_eq_true (guarded ctor)⟩

set_option maxHeartbeats 1200000 in
theorem captures (strict : Bool) (text : Text) : Caught strict text := by
  apply sound
  cases strict <;> rfl
end Error

end JsProof.Test262.HarnessRelative
