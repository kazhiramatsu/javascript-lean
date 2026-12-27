import Test262AsyncDelegatePlan

/-!
A normal form immediately before the first user reaction.
The store is a log. The first record for each ID is its current state.
Inactive entries are retained to give exact equalities for launch,
settlement, and activation of the original reaction.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncDelegate
open Async.Promise (pending settled)

abbrev Log := List (Nat × Async.Promise Tag)

def waiting (tag : Tag) : Log :=
  [(2,pending [tag]),(3,pending []),(0,pending [.first]),(2,pending [])]

def arrivals (d : Delay) (a : Answer) (tag : Tag) : Log :=
  match d with
  | .none => [(1,pending [tag]),(2,pending []),(1,pending []),
    (0,settled a.outcome),(0,pending [])]
  | .awaiting r => (0,settled a.outcome) :: waiting tag ++
    [(1,settled r.outcome),(1,pending []),(0,pending [])]
  | .assimilating _ r => (0,settled a.outcome) :: (1,settled r.outcome) ::
    waiting tag ++ [(1,pending [.resume]),(1,pending []),(0,pending [])]

def readyClient (d : Delay) (a : Answer) (tag : Tag) : Machine :=
  ⟨none,⟨d.base+2,arrivals d a tag,[(.first,a.outcome)],[]⟩⟩

theorem arrival (d : Delay) (a : Answer) (tag : Tag) :
    ∃ s, launch d a tag = some s ∧
      Runs s (d.steps a) (readyClient d a tag) := by
  cases d with
  | none => cases a <;> exact ⟨_,rfl,.idle⟩
  | awaiting r =>
    cases a <;> cases r <;>
      exact ⟨_,rfl,.next (.reaction rfl rfl rfl) .idle⟩
  | assimilating _ r =>
    cases a <;> cases r <;>
      exact ⟨_,rfl,.next (.host rfl rfl rfl) (.next (.reaction rfl rfl rfl) .idle)⟩

theorem arrival_lookup (d : Delay) (a : Answer) (tag : Tag) :
    let s := (readyClient d a tag).tasks
    s.lookup 0 = some (.settled a.outcome) ∧
    s.lookup d.base = some (.pending [tag]) ∧
    s.lookup (d.base+1) = some (.pending []) := by
  cases d <;> exact ⟨rfl,rfl,rfl⟩

theorem Runs.join {s u t : Machine} {first rest : List Step}
    (a : Runs s first u) (b : Runs u rest t) : Runs s (first ++ rest) t := by
  induction a with
  | idle => exact b
  | next one _ ih => exact .next one (ih b)

end JsProof.Test262.AsyncDelegate
