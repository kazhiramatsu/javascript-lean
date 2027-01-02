import FlowClassicForRun

/-!
Partial phase implementations can reject unsupported operations. At
a fixed starting state any two complete paths through the same VM
still have identical length, endpoint, completion and final store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForComposition
variable {S I O : Type}
open Flow.LinearRecurrence (Decision)


theorem path_unique {next : Flow.LinearRecurrence.Step S I O} {q : Decision O I}
    {s t u : S} {n m : Nat} {x y : O} (a : Flow.LinearRecurrence.Path next q s n x t)
    (b : Flow.LinearRecurrence.Path next q s m y u) :
    n = m ∧ x = y ∧ t = u := by
  induction a generalizing m with
  | done => cases b; exact ⟨rfl,rfl,rfl⟩
  | next hit _ ih =>
    cases b with
    | next got tail =>
      cases Option.some.inj (hit.symm.trans got)
      obtain ⟨rfl,rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl,rfl⟩

theorem deterministic {a : Actions S} {s : S} {n m : Nat} {labels : List String}
    {x y : ClassicFor.Final S} (first : Execution a labels n s x)
    (second : Execution a labels m s y) : n = m ∧ x = y := by
  obtain ⟨_,_,left,one⟩ := Flow.LinearRecurrence.start_iff.mp first
  obtain ⟨_,_,right,two⟩ := Flow.LinearRecurrence.start_iff.mp second
  cases Option.some.inj (left.symm.trans right)
  obtain ⟨count,pair,endState⟩ := path_unique one two
  obtain ⟨_,_,_⟩ := x
  obtain ⟨_,_,_⟩ := y
  cases pair
  cases endState
  exact ⟨count,rfl⟩

end JsProof.Test262.ClassicForComposition
