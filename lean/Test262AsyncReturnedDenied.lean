import Test262AsyncReturnedTerminal

/-!
A detached or wrongly bound private wrapper rejects its own promise. Neither success callback is called. The two missing handlers propagate the same TypeError before $DONE reports it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncReturned
open Values

def failedAt (i : Nat) := reaction i (if i = 3 then notify else continuation) brandFailure
def failedFirst := Seed.denied.ready.native (failedAt 1)
def failedSecond := failedFirst.native (failedAt 2)
def failedEnd := failedSecond.native (failedAt 3)
def rejected := [failedAt 1,failedAt 2,failedAt 3]

structure Denied (s : State) : Prop where
  idle : s.world.tasks.queue = []
  handled : s.world.tasks.unhandled = []
  calls : s.count = 0
  skipped : s.result = none
  reason : s.world.typeErrors = [0]
  reports : s.world.host.reports = [.object 0]
  observed : s.world.host.trace = [.done (.object 0)]
  status : s.world.verdict = .failure
  outer : s.world.tasks.lookup 0 = some (.settled brandFailure)
  terminal : s.world.tasks.lookup 3 = some (.settled Async.unitResult)
  allocated : s.world.tasks.fresh = 4
  settled : settledAll s.world.tasks s.world.tasks.fresh = true

theorem denied_first (x y : Datum) :
    Step ⟨.denied,x,y⟩ Seed.denied.ready (failedAt 1) failedFirst := ⟨rfl,rfl⟩

theorem denied_second (x y : Datum) :
    Step ⟨.denied,x,y⟩ failedFirst (failedAt 2) failedSecond := ⟨rfl,rfl⟩

theorem denied_report (x y : Datum) :
    Step ⟨.denied,x,y⟩ failedSecond (failedAt 3) failedEnd := ⟨rfl,rfl⟩

theorem denied : Denied failedEnd := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem wrong_brand (x y : Datum) : Client.Execution ⟨.denied,x,y⟩ rejected failedEnd :=
  ⟨_,Seed.denied.launched,(denied_first x y).join ((denied_second x y).join
    ((denied_report x y).join (.idle denied.idle)))⟩

end JsProof.Test262.AsyncReturned
