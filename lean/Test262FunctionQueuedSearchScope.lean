import Test262FunctionQueuedSearchSetup

/-! The named search function retains its private name and the tag array. onSearchResult captures the current query binding. notify uses next from this activation when it calls doSearch again. -/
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

def tail (q : Text) (pos : Nat) :=
  Strings.Segment.slice.answer q (.natural pos) none

def outer : Env := [("doSearch",.object searchFn),("tagIds",.object tags)]

def frame (strict : Bool) (q : Text) := enter strict ["query"] [boxed q] outer

def listener (strict : Bool) (q : Text) :=
  let f := frame strict q
  enter strict [] [] (f.localNames ++ f.captured)

def notification (strict : Bool) (q : Text) (pos : Nat) :=
  let f := (listener strict q).assign "next" (boxed (tail q pos))
  enter strict [] [] (f.localNames ++ f.captured)

def Captured (strict : Bool) (q : Text) (pos : Nat) : Prop :=
    (frame strict q).get "query" = some (boxed q) ∧
    (listener strict q).get "query" = some (boxed q) ∧
    (listener strict q).get "tagIds" = some (.object tags) ∧
    (notification strict q pos).get "doSearch" = some (.object searchFn) ∧
    (notification strict q pos).get "next" = some (boxed (tail q pos)) ∧
    (listener strict (tail q pos)).get "query" = some (boxed (tail q pos))

theorem captured (strict q pos) : Captured strict q pos :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.FunctionQueuedSearch
