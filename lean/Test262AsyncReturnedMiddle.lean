import Test262AsyncReturnedSite

/-!
Returning the promise has already incremented the counter. The implementation's promise is settled while the handler's result is still pending. Its subscriber receives exactly that earlier value after two native jobs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncReturned
open Values

def result (v : Datum) := Async.Outcome.fulfilled (.scalar v)

def callTable (relay : Bool) (v : Datum) : Table :=
  let id := (callbackAdoption relay).source
  (id,.settled (result v)) :: (id,.pending []) :: queued relay

def firstClaims (relay : Bool) : List Nat :=
  target relay :: (if relay then 7 else 4) :: prevClaims relay

def beforeAdoption (relay : Bool) (fn : Closure) (v : Datum) : State :=
  snapshot (called relay fn v) (if relay then 7 else 5) (if relay then 8 else 5)
    (firstClaims relay) (callTable relay v) [(callbackAdoption relay).dispatch] 1

theorem after_call (relay : Bool) (fn : Closure) (v : Datum) :
    called relay fn v = beforeAdoption relay fn v := by cases relay <;> rfl

theorem pending (relay : Bool) (fn : Closure) (v : Datum) :
    let s := called relay fn v
    let stage := callbackAdoption relay
    s.count = 1 ∧ s.result = none ∧ s.world.tasks.queue = [stage.dispatch] ∧
    s.world.tasks.lookup stage.source = some (.settled (result v)) ∧
    s.world.tasks.lookup stage.destination.dest =
      some (.pending [.reaction ⟨target relay + 1,target relay + 1⟩ continuation]) := by
  rw [after_call]
  cases relay <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem adoption (relay : Bool) (fn : Closure) (expected count v : Datum) :
    (callbackAdoption relay).Valid (make relay fn expected count)
      (beforeAdoption relay fn v) (result v) := by
  cases relay <;> exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

def forwardedTable (relay : Bool) (v : Datum) : Table :=
  let a := callbackAdoption relay
  (a.ignored.dest,.settled Async.unitResult) :: (a.destination.dest,.settled (result v)) ::
    (a.ignored.dest,.pending []) :: callTable relay v

def forwardedClaims (relay : Bool) : List Nat :=
  let a := callbackAdoption relay
  a.ignored.token :: a.destination.token :: firstClaims relay

def readyForCheck (relay : Bool) (fn : Closure) (v : Datum) : State :=
  let s := (callbackAdoption relay).delivered (beforeAdoption relay fn v) (result v)
  snapshot s (if relay then 8 else 6) (if relay then 10 else 7) (forwardedClaims relay)
    (forwardedTable relay v) [secondJob relay v] 1

theorem after_adoption (relay : Bool) (fn : Closure) (v : Datum) :
    (callbackAdoption relay).delivered (beforeAdoption relay fn v) (result v) =
      readyForCheck relay fn v := by cases relay <;> rfl

end JsProof.Test262.AsyncReturned
