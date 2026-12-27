import Test262AsyncGeneratorGetterAdoption

/-!
A promise listener is scheduled only once unblocking completes request 2. The subsequent rejection belongs to request 4, and listener 5 removes its temporary unhandled status. These two cached states are checked in full.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorGetter
open Values
open PromiseMethod (Job)

def active (src : Poison) (msg : Text) : State :=
  let p := blocked src firstExpected msg
  saved (leap p p.first wake) 4 4 [2,0,1] ((2,.settled (nextResult 2)) :: p.first.world.tasks.table)
    [woke] {heap := installed,marked := true,result := some firstOutput}

def issued (src : Poison) (msg : Text) : State :=
  let p := blocked src firstExpected msg
  let previous := active src msg
  let thrown := Async.Outcome.rejected (.object 5)
  let table : Table := [(3,.settled Async.unitResult),(5,.pending [.reaction (pair 6) terminal]),
    (6,.pending []),(5,.pending []),(4,.settled thrown),(4,.pending [])]
  let client := Client.mk (invoked src.message) true none none (firstOutput.tests firstExpected)
  let t := saved (leap p previous woke) 7 7 [3,4,2,0,1] (table ++ previous.world.tasks.table)
    [reaction 5 thrown] client
  {t with world := {t.world with host := {trace := [.check true,.check true]}}}

theorem awakened (src : Poison) (msg : Text) :
    let p := blocked src firstExpected msg
    handle p (pop p.first) wake = some (active src msg) := rfl

theorem issued_after (src : Poison) (msg : Text) :
    let p := blocked src firstExpected msg
    handle p (pop (active src msg)) woke = some (issued src msg) := rfl

theorem late_path (src : Poison) (msg : Text) :
    let p := blocked src firstExpected msg
    Path p p.first [wake,woke] (issued src msg) :=
  .step ⟨[],rfl⟩ (awakened src msg) (.step ⟨[],rfl⟩ (issued_after src msg) .empty)

end JsProof.Test262.AsyncGeneratorGetter
