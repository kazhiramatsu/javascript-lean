import Test262FunctionQueuedSearchPost

/-! The first callback reads the captured tag-array length, constructs a fresh receiver, finds initWithCallback on the replacement prototype, and creates a notifier. -/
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

def constructed (expose : Bool) (q : Text) :=
  ((initial expose q).allocate {prototype := some prototypeId}).2

def notifier := plain [data "notify" (.object 18)]
def enqueuing (expose : Bool) (q : Text) :=
  (((constructed expose q).allocate notifier).2.allocate fn).2

def Scheduled (expose : Bool) (q : Text) :=
  let h := initial expose q
  let t := constructed expose q
  let u := enqueuing expose q
  Picked h 14 (key "onSearchResult") 15 ∧
  Get FunctionSurface.call h tags Assign.lengthKey (.object tags) 4 (.normal (num 0),h) ∧
  FunctionNew.Base.Constructed FunctionSurface.call FunctionHeritage.emptyBody 0 timer 4 h
    (.normal (.object 16),t) ∧
  Picked t 16 (key "initWithCallback") 7 ∧
  u.node 17 = some notifier ∧ u.node 18 = some fn ∧
  (∀ strict, (enter strict ["o"] [.object 17]).get "o" = some (.object 17)) ∧
  Picked u timer (key "q") queue ∧ Picked u queue (key "push") 3

theorem scheduled (expose q) : Scheduled expose q := by
  cases expose <;>
    exact ⟨get_iff.mpr rfl,get_iff.mpr rfl,FunctionNew.Base.construct_iff.mp rfl,
      get_iff.mpr rfl,rfl,rfl,fun _ => rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩

end JsProof.Test262.FunctionQueuedSearch
