import Test262FunctionQueuedSearchPush
import ObjectForInExact

/-! The queued notification is invoked as a method. It calls the captured function with the captured slice. The replacement event is fresh and its listener is not invoked by startSearch. -/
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

def fire (strict expose : Bool) (q : Text) (pos : Nat) : Objects.ForIn.Body Unit :=
  fun index h => do
    let a ← project h timer (key "q")
    let n ← project h a (.string index)
    let m ← project h n (key "notify")
    guard (m = 18)
    let f := notification strict q pos
    let .object name ← f.get "doSearch" | none
    guard (name = searchFn)
    let .primitive (.text v) ← f.get "next" | none
    guard (project h ac (key "startSearch") = some 10)
    return posted h expose v

def finalState (expose : Bool) (q : Text) (pos : Nat) :=
  posted (waiting expose q) expose (tail q pos)

theorem moved (strict expose q pos) :
    fire strict expose q pos (ascii "0") (waiting expose q) = some (finalState expose q pos) :=
  by rfl'

theorem second_post (expose q pos) : Posted (waiting expose q) expose (tail q pos) 19 :=
  ⟨rfl,rfl,get_iff.mpr rfl,fun _ => rfl,set_iff.mpr rfl,get_iff.mpr rfl,rfl,rfl⟩

theorem next_result (q pos) :
    let h := finalState true q pos
    Picked h globalId (key "later") 19 ∧
      Get FunctionSurface.call h 19 (key "query") (.object 19) 4 (.normal (boxed (tail q pos)),h) :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl⟩

end JsProof.Test262.FunctionQueuedSearch
