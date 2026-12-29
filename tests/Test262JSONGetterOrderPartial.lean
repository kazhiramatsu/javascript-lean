import ObjectPartialSet

/-! A missing callback cannot masquerade as an accessor that always
throws. A modeled setter retains its write even on abrupt completion. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.PartialAccess.Tests

def state : Heap Nat :=
  ⟨[{prototype := some 1},
    {properties := [(.string [],.accessor (some 2) (some 3) true true)]},{},{}],0⟩
def unknown : Calls? Nat := fun _ _ _ _ => none
def setterEffect : Calls? Nat
  | 3,.object 0,[v],s => some (.throwValue v,{s with extra := s.extra + 1})
  | _,_,_,_ => none

theorem missingGet : get unknown state 0 (.string []) (.object 0) 2 = none := by rfl

theorem missingSet : set unknown state 0 (.string []) .undef (.object 0) 2 = none := by rfl

theorem disagree (out : Outcome Nat Value) :
    ¬ (∀ f, Get (complete unknown f) state 0 (.string []) (.object 0) 2 out) := by
  intro all
  have hit := get_iff.mpr all
  rw [missingGet] at hit
  cases hit

theorem partial_write (v : Value) (f : Calls Nat) :
    Set (complete setterEffect f) state 0 (.string []) v (.object 0) 2
      (.throwValue v,{state with extra := 1}) :=
  set_iff.mp (by rfl) f

#print axioms JsProof.Objects.PartialAccess.Tests.missingGet
#print axioms JsProof.Objects.PartialAccess.Tests.missingSet
#print axioms JsProof.Objects.PartialAccess.Tests.disagree
#print axioms JsProof.Objects.PartialAccess.Tests.partial_write

end JsProof.Objects.PartialAccess.Tests
