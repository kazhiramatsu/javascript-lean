import Test262AsyncGeneratorDrainGetter
import Test262AsyncGeneratorDrainReentry

/-!
Small executable traces for both phases of an outstanding return.
The examples use an explicit callback boundary. They make no
assumption that an arbitrary thenable resolves or calls the supplied
callback at all.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncGeneratorDrain
open Async (Outcome unitResult)

open AsyncGeneratorRequests (Record ended)

def released (v e : Async.Value) (r : Outcome) : List Input :=
  [.call (.leave 0 v),.register 0 8,.call (.next 1 v),.call (.raise 2 e),.resume 0 8 r]

theorem value (v e x : Async.Value) :
    run {} (released v e (.fulfilled x)) =
      some ({},[(0,.item x true),(1,ended),(2,.reject e)]) := rfl

theorem reason (v e error : Async.Value) :
    run {} (released v e (.rejected error)) =
      some ({},[(0,.reject error),(1,ended),(2,.reject e)]) := rfl

/-- Get then enqueues one next. The caller later enqueues another. -/
theorem getter (v x : Async.Value) :
    run {} [.call (.leave 0 v),.call (.next 1 Async.undef),.register 0 8,
      .call (.next 2 Async.undef),.resume 0 8 (.fulfilled x)] =
      some ({},[(0,.item x true),(1,ended),(2,ended)]) := rfl

/-- A second return suppresses immediate completion of the last next. -/
theorem second_return (v x y : Async.Value) :
    run {} [.call (.leave 0 v),.register 0 9,.call (.next 1 x),.call (.leave 2 y),
      .call (.next 3 x),.resume 0 9 (.fulfilled x)] =
      some (⟨.waiting 2 y [.next 3 x] [],none⟩,[(0,.item x true),(1,ended)]) := rfl

theorem old_callback (v x y : Async.Value) :
    run {} [.call (.leave 0 v),.register 0 9,.call (.leave 1 y),
      .resume 0 9 (.fulfilled x),.register 1 9,.resume 0 9 (.fulfilled x)] = none := rfl

theorem before_registration (v x : Async.Value) :
    run {} [.call (.leave 0 v),.resume 0 9 (.fulfilled x)] = none := rfl

theorem late_abrupt (v x : Async.Value) :
    run {} [.call (.leave 0 v),.register 0 8,.abrupt 0 x] = none := rfl

theorem constructor_error (v e : Async.Value) :
    run {} [.call (.leave 0 v),.call (.next 1 Async.undef),.abrupt 0 e] =
      some ({},[(0,.reject e),(1,ended)]) := rfl

/-- The result order in constructor_error and the queue delivered
to observers have different heads. The original reason survives. -/
theorem inside_first {K : Type} {s : Async.State K} {m : PromiseSpec.Machine K}
    (rep : PromiseSpec.Represents s m) (first : m.slot 0 = some (.pending []))
    (inner late : K) (second : m.slot 1 = some (.pending [inner])) (e : Async.Value) :
    ∃ t, AsyncEdge.issue s (abruptOps 0 e 1 late) = some t ∧
      t.queue = s.queue ++ [(inner,ended.result 1),(late,.rejected e)] ∧ 0 ∉ t.unhandled := by
  obtain ⟨t,run,q,_,_,ok⟩ := observed_later rep (by decide) first second e late
  refine ⟨t,run,?_,ok⟩
  rw [q,List.append_assoc]
  rfl

end JsProof.Test262.AsyncGeneratorDrain
