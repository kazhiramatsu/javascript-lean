import Test262AsyncGeneratorGetterSnapshot

/-!
A client of the initially blocked generator cannot reach the faulty constructor until the await has resumed, written unblocked and delivered its done result. If either first assertion fails, the sole listener rejects without any observer. In this case no constructor read occurs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorGetter
open Values
open PromiseMethod (Job)

def firstOutput : Output := ⟨2,.undef,true⟩
def firstExpected : Expected := ⟨.undef,true⟩

theorem initial_ok (x : Expected) :
    passes (firstOutput.tests x) = true ↔ x = firstExpected := by
  obtain ⟨v,d⟩ := x
  change passes [⟨.undef,v⟩,⟨.flag true,.flag d⟩] = true ↔ _
  rw [passes,passes,passes,Bool.and_eq_true,Bool.and_eq_true,Test.ok_iff,Test.ok_iff]
  constructor
  · rintro ⟨eq,h,_⟩
    cases eq; cases h; rfl
  · intro h; cases h; exact ⟨rfl,rfl,rfl⟩

def blocked (src : Poison) (x : Expected) (msg : Text) : Program := ⟨src,.completed x,msg⟩

def wake := reaction 2 Async.unitResult
def woke := reaction 3 (nextResult 2)

def ready (src : Poison) (x : Expected) (msg : Text) :=
  let p := blocked src x msg
  leap p p.first wake

theorem unblocked (src : Poison) (x : Expected) (msg : Text) :
    let p := blocked src x msg
    let t := ready src x msg
    Path p p.first [wake] t ∧ t.world.tasks.queue = [woke] ∧
    t.client.marked = true ∧ t.client.heap = installed ∧
    t.client.result = some firstOutput := by
  exact ⟨.step ⟨[],rfl⟩ (v := ready src x msg) (checkedState rfl) .empty,rfl,rfl,rfl,rfl⟩

def denied (src : Poison) (x : Expected) (msg : Text) : Option State :=
  let s := pop (ready src x msg)
  let ts := firstOutput.tests x
  enact (note s.world ts) (s.client.record ts,[rejectWith 3 (.testError 3)])

theorem denied_step (src : Poison) (x : Expected) (msg : Text)
    (bad : passes (firstOutput.tests x) = false) :
    handle (blocked src x msg) (pop (ready src x msg)) woke = denied src x msg := by
  let c := (ready src x msg).client
  let s := pop (ready src x msg)
  let ts := firstOutput.tests x
  change ((if !passes (firstOutput.tests x) then some (c.failure 3 ts)
    else (do
      let (next,ops) ← close (c.record ts) src.message 4
      return (next,assertions ts ++ ops ++ [fulfil 3 Async.undef]))) >>= enact s.world) = _
  rw [bad]
  change enact s.world (c.failure 3 ts) = _
  unfold enact Client.failure
  dsimp only
  rw [asserted]
  rfl

theorem denied_run (src : Poison) (x : Expected) (msg : Text)
    (bad : passes (firstOutput.tests x) = false) :
    let p := blocked src x msg
    let t := stateOf (denied src x msg)
    p.Execution [wake,woke] t ∧ t.world.verdict = .unhandled ∧
      t.client.heap = installed ∧ t.world.tasks.unhandled = [3] ∧
      t.world.host.reports = [] := by
  intro p t
  have step : handle p (pop (ready src x msg)) woke = some t :=
    (denied_step src x msg bad).trans (checkedState rfl)
  refine ⟨⟨p.first,p.started,?_⟩,rfl,rfl,rfl,rfl⟩
  exact .next rfl (checkedState rfl) (.next rfl step (.idle rfl))

end JsProof.Test262.AsyncGeneratorGetter
