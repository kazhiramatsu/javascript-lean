import FlowAggregateIterFailure
import Test262AggregateIterPieces

/-!
The failure harness authenticates a tree of complete source sections.
At each pairing the spelling retains the exact line feed and the right
subtree resumes at the first unused label of the left subtree.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AggregateIterComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key)
open Values (Text)
open ErrorTextComposition (Operation)
open Objects.Assignment.Closing (Hooks)
open Objects.Keyed.Constructor (Reason)
open AggregateIter (V Receipt)
open AggregateIter (Mode Memory Scenario initial firstId arrayRoot ctor ops dispatch
  hooks root symbol Store Actions Check Failure Reading)
open GlobalVisibility (varKey)
open ErrorSequenceComposition (invoke invoke_eq)
variable {h t : Store} {i j n fuel : Nat} {v : V} {c : Objects.Completion V}
  {act : Actions} {sc : Scenario} {f : Failure} {e : Bool} {xs ys : List Check}

open AggregateIter (ScriptTree Sections approved)
variable {strict : Bool} {effective : String}

def FailurePass (strict : Bool) (effective : String) :=
  ∃ header body cases, effective = script strict (header ++ body) ∧ headerOK header = true ∧
    Sections body cases ∧ Series cases 1

theorem failure_pass_iff : FailurePass strict effective ↔ AggregateIter.FailurePass strict effective :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl series_iff))

theorem pair_iff (a b : ScriptTree) (i : Nat) :
    Sections (a.body ++ "\n" ++ b.body) (AggregateIter.pair a b).statements ∧
    (Series (AggregateIter.pair a b).statements i ↔
      Series a.statements i ∧ Series b.statements (i+a.statements.length)) :=
  ⟨.pair a.syntaxProof b.syntaxProof,append⟩

theorem failures {raw header : String} (tree : ScriptTree)
    (bind : raw = header ++ tree.body) (comment : headerOK header = true)
    (checked : approved .failures (.failures tree.statements) = true) (strict : Bool) :
    FailurePass strict (script strict raw) :=
  ⟨header,tree.body,tree.statements,congrArg (script strict) bind,comment,tree.syntaxProof,
    series_iff.mpr (AggregateIter.approved_iff.mp checked).2⟩

theorem FailurePass.replay (pass : FailurePass strict effective) :
    ∃ tree : ScriptTree, ∃ header, effective = script strict (header ++ tree.body) ∧
      headerOK header = true ∧ approved .failures (.failures tree.statements) = true :=
  AggregateIter.FailurePass.replay (failure_pass_iff.mp pass)

end JsProof.Test262.AggregateIterComposition
