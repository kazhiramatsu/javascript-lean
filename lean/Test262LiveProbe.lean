import Test262LiveRun

/-!
Paired controls require a completed assertion and a matching outcome
from the production checker. A failed parse or link cannot count as a
counterexample.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleLive

-- Return an explicit mismatch only when the last assertion was
-- reached and the operands (or the asserted throw) finished.
def compare (db : Modules.Table) (owner : String) (s : Env) : Cmd → Option Bool
  | .observe equal a b => do
    let (.value left,mid) ← eval db owner s a | none
    let (.value right,_) ← eval db owner mid b | none
    return left.same right == equal
  | .throws expected op => do
    match ← perform db owner s op with
    | (.value _,_) => return false
    | (.raised err,_) => return err == expected
  | _ => none

def probe (files : List Modules.File) : Option Bool := do
  let entry :: _ := files | none
  let graph ← Parse.graph files
  let db := database graph
  let .ready ← Modules.link db entry.name | none
  let start ← instantiate db graph
  let sorted ← plan graph entry.name
  let src :: prior := sorted.reverse | none
  guard (src.name == entry.name)
  let obs :: previous := src.code.reverse | none
  let before ← run db start prior.reverse
  let mid ← previous.reverse.foldlM (step db entry.name) before
  let result ← compare db entry.name mid obs
  guard (check files == result)
  return result

theorem probe_agrees {files result} (ok : probe files = some result) : check files = result := by
  cases files with
  | nil => cases ok
  | cons entry rest =>
    unfold probe at ok
    obtain ⟨g,_,a⟩ := Objects.Assign.bind_some_iff.mp ok
    dsimp only at a
    obtain ⟨status,_,b⟩ := Objects.Assign.bind_some_iff.mp a
    cases status with
    | invalid | missing | ambiguous => cases b
    | ready =>
      obtain ⟨start,_,c⟩ := Objects.Assign.bind_some_iff.mp b
      obtain ⟨sorted,_,d⟩ := Objects.Assign.bind_some_iff.mp c
      cases orderEq : sorted.reverse with
      | nil => rw [orderEq] at d; cases d
      | cons src prior =>
        rw [orderEq] at d
        obtain ⟨_,_,e⟩ := Objects.Assign.bind_some_iff.mp d
        cases cmdEq : src.code.reverse with
        | nil => rw [cmdEq] at e; cases e
        | cons obs previous =>
          rw [cmdEq] at e
          obtain ⟨before,_,f⟩ := Objects.Assign.bind_some_iff.mp e
          obtain ⟨mid,_,h⟩ := Objects.Assign.bind_some_iff.mp f
          obtain ⟨value,_,j⟩ := Objects.Assign.bind_some_iff.mp h
          cases agree : check (entry :: rest) == value with
          | false => rw [agree] at j; cases j
          | true =>
            rw [agree] at j
            cases j
            cases w : check (entry :: rest) <;> cases result <;> rw [w] at agree <;>
              first | rfl | cases agree

end JsProof.Test262.ModuleLive
