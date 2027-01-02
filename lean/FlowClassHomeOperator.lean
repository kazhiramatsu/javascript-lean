import FlowClassHomeArgument

/-! Execute independently of the expected value. A copied method in an ordinary operand does not copy the source's internal StringData slot. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringMethod.HomeFlow
open Objects
open StringHome
open Values (Datum Text)
open PrimitiveHome (key)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms isolate)
open BoxedMethod.MethodFlow (fire dispatches)
open BoxedBrand (Slots)
variable {h t : StringHome.World} {i j f : Nat} {r : Ref} {s : Text}

def runUse (r : Ref) (i : SymbolId) : Use → Code Output
  | .direct m b s => direct m b s
  | .apply x => borrow r i x
  | .op mode s x => combinePlan r mode s x

theorem use_iff {x out} :
    Runs machine (runUse r i x) (subject r x) out t ↔ Executes r x (out,t) := by
  cases x with
  | direct => exact direct_iff
  | apply arg =>
    rw [Flow.Linear.runs_iff,runUse,subject,borrow_effect]
    exact executed_iff
  | op mode left right =>
    rw [Flow.Linear.runs_iff,runUse,subject,combine_effect]
    exact (executed_iff (i := i) (x := .op mode left right))

theorem same_symbol {x out} :
    Runs machine (runUse r i x) (subject r x) out t ↔
    Runs machine (runUse r j x) (subject r x) out t := use_iff.trans use_iff.symm

theorem copied_throws (r i op s) :
    let h := world (replacement op r)
    Runs machine (runUse r i (.op op s .copied)) h
      (.throwValue (.object h.nodes.length)) (h.allocate (errorNode r.origin)).2 := by
  rw [Flow.Linear.runs_iff]
  exact (combine_effect r op s .copied).trans (borrowed_throws r op s)

end JsProof.Test262.StringMethod.HomeFlow
