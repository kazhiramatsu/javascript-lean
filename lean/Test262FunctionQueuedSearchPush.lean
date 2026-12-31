import Test262FunctionQueuedSearchTimer
import Test262JSONForwardWrite

/-! Use the generic array descriptor update for push. Confirm the empty index has no inherited property and check the appended element, length, and preservation of the lookup prototype. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionQueuedSearch
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionReturn (Env Frame enter)
open FunctionHeritage (take tight startOf assertion Picked Written project put)

def singletonQueue := (Arrays.writeElement empty 0 true (Assign.indexKey 0) (.object 17)).2
def waiting (expose : Bool) (q : Text) := (enqueuing expose q).setNode queue singletonQueue

def Pending (expose : Bool) (q : Text) :=
  let h := enqueuing expose q
  let u := waiting expose q
  Search h queue (Assign.indexKey 0) 3 none ∧
  JSONForwardWrite.Pushed h queue (.object 17) u ∧
  Picked u timer (key "q") queue ∧ Picked u queue (Assign.indexKey 0) 17 ∧
  Get FunctionSurface.call u queue Assign.lengthKey (.object queue) 4 (.normal (num 1),u) ∧
  Picked u 17 (key "notify") 18

theorem pending (expose q) : Pending expose q :=
  ⟨search_iff.mpr rfl,JSONForwardWrite.pushed rfl,get_iff.mpr rfl,get_iff.mpr rfl,
    get_iff.mpr rfl,get_iff.mpr rfl⟩

end JsProof.Test262.FunctionQueuedSearch
