import Test262LiveRun

/-!
A replayable certificate for a closed synchronous graph. The count
covers top-level Test262 assertions in all evaluated module bodies.
The graph language has no conditional assertion or partial body.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleLive

abbrev Detail := List String × Nat

def observations : Code → Nat
  | [] => 0
  | .observe .. :: tail
  | .throws .. :: tail => observations tail + 1
  | _ :: tail => observations tail

def describe (sorted : Graph) : Detail :=
  (sorted.map UnitSource.name,(sorted.map fun src => observations src.code).sum)

def details (files : List Modules.File) : Option Detail := do
  let first :: _ := files | none
  let graph ← Parse.graph files
  let sorted ← plan graph first.name
  return describe sorted

-- The certificate binds the reported order and observation count to
-- every derivation of this graph's execution order, including cycles.
def Claim (files : List Modules.File) (observed : Detail) : Prop :=
  Pass files ∧ ∀ first rest graph sorted, files = first :: rest →
    Parse.graph files = some graph →
    Orders graph [] [.visit first.name] sorted → describe sorted = observed

theorem claim {files observed} (accepted : check files = true)
    (reported : details files = some observed) : Claim files observed := by
  refine ⟨sound accepted,?_⟩
  intro first rest graph sorted structureEq parsed ordered
  subst files
  unfold details at reported
  obtain ⟨other,readOther,next⟩ := Objects.Assign.bind_some_iff.mp reported
  rw [parsed] at readOther
  cases readOther
  obtain ⟨chosen,planned,shown⟩ := Objects.Assign.bind_some_iff.mp next
  rw [ordered.unique (plan_ok planned).1]
  exact Option.some.inj shown

theorem Claim.executed {files observed} (h : Claim files observed) :
    ∃ graph start sorted last,
      Parse.graph files = some graph ∧
      instantiate (database graph) graph = some start ∧
      Runs (database graph) start sorted last ∧ describe sorted = observed ∧
      exactOrder graph sorted = true := by
  obtain ⟨first,rest,g,start,sorted,last,entry,parsed,_,init,order,exactly,ran⟩ := h.1
  exact ⟨g,start,sorted,last,parsed,init,ran,h.2 first rest g sorted entry parsed order,exactly⟩

end JsProof.Test262.ModuleLive
